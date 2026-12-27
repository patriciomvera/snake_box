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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925315) (lf 57349) (lf 57349)) (lf 1925295) (lf 8781650092566125265038) (lf 8892402629997261095088)) (node (lf 92918464454789) (lf 3959857203) (lf 16711950553) (lf 16980582641)) (node (lf 963870385950048390) (lf 8389107765) (lf 53332622934048) (lf 3260747)) (node (lf 125905424130181) (lf 127007486173319) (lf 876643) (lf 15302156388))) (node (node (node (lf 1089541) (lf 138552827412566) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 132506252353741) (lf 16712016089)) (node (lf 13892968591) (lf 29140413874196) (lf 9224371956933029675162) (lf 3293443)) (node (lf 4093911067) (lf 1564859) (lf 59930162520101) (lf 3309923)) (node (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 110016824881924623630434348) (lf 11274838056))) (node (node (node (lf 13221798021) (lf 139653278580836) (lf 13221798021) (lf 13221798021)) (lf 4058562945784431820814) (lf 14430134419) (lf 2072701)) (node (lf 10403094675) (lf 34088551858198) (lf 53332690034775) (lf 3309863)) (node (lf 270353) (lf 1548449) (lf 1062977070777794724) (lf 3342715)) (node (lf 22542605918217) (lf 7315497029) (lf 69826438291535) (lf 123157382692916))) (node (node (node (lf 11208417415) (lf 138554572243056) (lf 11208417415) (lf 11208417415)) (lf 11879702697) (lf 51682885648454) (lf 69827176546366)) (node (lf 1237015) (lf 8254906427) (lf 17114603743) (lf 3244351)) (node (lf 1351717) (lf 15369609413) (lf 132506789404901) (lf 139647641436176)) (node (lf 1044928033423917192) (lf 7449747535) (lf 9372022478413690945710) (lf 15772074038)))) (node (node (node (node (lf 286739) (lf 16644595832) (lf 286739) (lf 286739)) (lf 1417261) (lf 62128917192783) (lf 811091)) (node (lf 95117487743109) (lf 92484965266054652776169490) (lf 6241869907) (lf 2072801)) (node (lf 2214764553) (lf 139100906021045) (lf 15101305049) (lf 3211601)) (node (lf 6641602578041397330052) (lf 5436399685) (lf 1925347) (lf 1925155))) (node (node (node (lf 2483200005) (lf 15033262176) (lf 2483200005) (lf 2483200005)) (lf 15906349229) (lf 1080987069898670284) (lf 8389615707)) (node (lf 6493974569610265067656) (lf 103915996881045) (lf 8389369947) (lf 3211535)) (node (lf 6241624097) (lf 1564847) (lf 59380406698020) (lf 3309933)) (node (lf 127005338443943) (lf 1925325) (lf 132507057823917) (lf 125355600674856))) (node (node (node (lf 4764803079) (lf 136354877866086) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 14832836757) (lf 68727664902204)) (node (lf 12013756563) (lf 105015642742935) (lf 69825498701903) (lf 3244331)) (node (lf 15100813457) (lf 581699) (lf 60480052543558) (lf 98965710602256)) (node (lf 22542538801160) (lf 15906513101) (lf 110621361578709332567638062) (lf 15772057652))) (node (node (node (lf 1122313) (lf 139654889193596) (lf 1122313) (lf 1122313)) (lf 132503030849681) (lf 122610110881991) (lf 17114816703)) (node (lf 5838659591) (lf 16845873339) (lf 140202699579599) (lf 3350935)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 132506789404841) (lf 12080930868)) (node (lf 483373) (lf 7449862223) (lf 62129856716849) (lf 139650191573046)))) (node (node (node (node (lf 1335429) (lf 17047249022) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 62128917192781) (lf 2056419)) (node (lf 112161729912964) (lf 12550856883) (lf 4501428942933745877018) (lf 1974497)) (node (lf 2147663880) (lf 139100905971885) (lf 8302034753247350751392) (lf 3211615)) (node (lf 30239724216359) (lf 5369282628) (lf 62129722662989) (lf 16107462768))) (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 6107619411) (lf 114248139091603012690067514)) (node (lf 7674638256168252850312) (lf 846776247694688404) (lf 8389369933) (lf 3326231)) (node (lf 414364153214615564) (lf 140200551866551) (lf 125909316706469) (lf 3244399)) (node (lf 100617059360903) (lf 1794243) (lf 139104127393965) (lf 131952670539816))) (node (node (node (lf 4765048839) (lf 16108052592) (lf 4765048839) (lf 4765048839)) (lf 8781505959783715618958) (lf 120960776290452) (lf 16980484317)) (node (lf 172051) (lf 104465886920854) (lf 12913288357932669026382) (lf 3178801)) (node (lf 303139) (lf 1630403) (lf 128108608413863) (lf 117657408552976)) (node (lf 92919941079177) (lf 13758931085) (lf 132507192058031) (lf 139650057355316))) (node (node (lf 2751537157) (lf 11879686289) (lf 999917878962176198) (lf 17114833145)) (node (lf 10256777044238822162438) (lf 16845856923) (lf 9371954918371161194702) (lf 3342661)) (node (lf 88253503491431971867082756) (lf 6912925767) (lf 136904835899561) (lf 1597475)) (node (lf 876603) (lf 14966989007) (lf 62129789599792) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 14362173526) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 62128917192721) (lf 1859763)) (node (lf 96216999387271) (lf 1482805) (lf 16846151899) (lf 3195139)) (node (lf 12550627475) (lf 69823216672815) (lf 15504023779) (lf 3318163)) (node (lf 56627600613383) (lf 647245) (lf 62129722466349) (lf 17046683683))) (node (node (node (lf 11074117765) (lf 15772450916) (lf 11074117765) (lf 11074117765)) (lf 3154436111) (lf 1761491) (lf 17114816731)) (node (lf 3422724115) (lf 34638307680279) (lf 16980386013) (lf 3326245)) (node (lf 999903581619568790) (lf 17114325167) (lf 1062977070778040516) (lf 3342703)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 62129856897103) (lf 100067638165556))) (node (node (node (lf 13355786375) (lf 16913358972) (lf 13355786375) (lf 13355786375)) (lf 62125695639569) (lf 1761367) (lf 69827243663423)) (node (lf 3556941829) (lf 4094124083) (lf 123710025162959) (lf 3326257)) (node (lf 1351843) (lf 6778626117) (lf 1071984270166999206) (lf 15771762704)) (node (lf 128104447385737) (lf 8707854109071898083468) (lf 140203773255855) (lf 123157516910646))) (node (node (lf 139273) (lf 132503030800529) (lf 999917328870719638) (lf 2089209)) (node (lf 12282159239) (lf 68723570860085) (lf 53332689952801) (lf 3342663)) (node (lf 95119098552453) (lf 56630687883271) (lf 1117024664621449384) (lf 14362632278)) (node (lf 1532077) (lf 16040714439) (lf 16175194289) (lf 15436636262))))) (node (node (node (node (node (lf 155653) (lf 16107044931) (lf 155653) (lf 155653)) (lf 1532067) (lf 1712209) (lf 1007715)) (node (lf 79174032212100) (lf 3557187603) (lf 136354476007638) (lf 16980582625)) (node (lf 2214780949) (lf 8389107757) (lf 53332622835744) (lf 3293515)) (node (lf 125906229502117) (lf 127008023044231) (lf 1007723) (lf 15435874339))) (node (node (node (lf 1409359877) (lf 139652339056726) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 123709085556881) (lf 16712007896)) (node (lf 26940249612297) (lf 32988905898004) (lf 1810525) (lf 3326211)) (node (lf 4093911061) (lf 12819292335) (lf 55531981545509) (lf 3178861)) (node (lf 88859811120685952352403462) (lf 1695949) (lf 110016824868412175078228012) (lf 13087604776))) (node (node (node (lf 1105927) (lf 15435915366) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 14832787653) (lf 68727732019293)) (node (lf 12013707411) (lf 30239925518358) (lf 69825498701915) (lf 3326247)) (node (lf 794657) (lf 104466222547104) (lf 1892455) (lf 9663963152)) (node (lf 26940786663433) (lf 7315628109) (lf 69826438291503) (lf 125356405981236))) (node (node (node (lf 13355901063) (lf 139654083887216) (lf 13355901063) (lf 13355901063)) (lf 97318524493969) (lf 51682885648406) (lf 69827176415294)) (node (lf 3691175955) (lf 4501284810151336230938) (lf 140202699612375) (lf 3277119)) (node (lf 29140078370853) (lf 13758931077) (lf 136904835916005) (lf 11274616867)) (node (lf 1044931881915957384) (lf 6375989319) (lf 1974385) (lf 131953610063926)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 53331750412305) (lf 811059)) (node (lf 112709673787525) (lf 12282405043) (lf 6376087635) (lf 16712081633)) (node (lf 17593662603272) (lf 12685058221) (lf 15101305041) (lf 3162451)) (node (lf 8412490009117514285188) (lf 4765294601) (lf 2056427) (lf 1335403))) (node (node (node (lf 4630683653) (lf 15772418144) (lf 4630683653) (lf 4630683653)) (lf 15906218125) (lf 1080987069898670224) (lf 8389615675)) (node (lf 7674566190327676371080) (lf 103366241173668) (lf 68725987057741) (lf 3244303)) (node (lf 6241296397) (lf 17114325167) (lf 55531914428452) (lf 3342701)) (node (lf 100616656707719) (lf 1695939) (lf 139104127590605) (lf 126455112319016))) (node (node (node (lf 1543626759) (lf 138553901154406) (lf 1543626759) (lf 1543626759)) (lf 16040452263) (lf 14564237461) (lf 68727664771132)) (node (lf 14161240211) (lf 104465887019174) (lf 69825364451415) (lf 3260715)) (node (lf 1843361) (lf 680003) (lf 60480052543526) (lf 100065222246416)) (node (lf 26391030841352) (lf 14027432077) (lf 110621361574202983892762670) (lf 131953475846196))) (node (node (lf 2751537159) (lf 11879686313) (lf 119311441649815) (lf 17114718399)) (node (lf 5838921751) (lf 12819325083) (lf 14967038159) (lf 3178821)) (node (lf 55528088969221) (lf 1630279) (lf 136904835915945) (lf 12214255651)) (node (lf 876589) (lf 7449731087) (lf 62129722499121) (lf 14362001475)))) (node (node (node (node (lf 1597573) (lf 123159664394326) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 7584096337) (lf 2056403)) (node (lf 1216014781417381894) (lf 12282388627) (lf 14967087323) (lf 1144052860462170336)) (node (lf 2147647496) (lf 1135011022429913260) (lf 1859683) (lf 3244383)) (node (lf 56628003282983) (lf 4698177544) (lf 62129722662957) (lf 16644333688))) (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 5839151123) (lf 17114833147)) (node (lf 7674638256168252833928) (lf 103366241058964) (lf 15101305051) (lf 3178789)) (node (lf 14966595727) (lf 12819292335) (lf 130307766132901) (lf 3260783)) (node (lf 127005875364007) (lf 1925339) (lf 9298240007368015970476) (lf 136350717116456))) (node (node (node (lf 9597689991) (lf 16643981419) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 118761350267028) (lf 1139548160517701820)) (node (lf 3556941843) (lf 855784546461073558) (lf 12913288357382577635406) (lf 3211569)) (node (lf 319523) (lf 1728707) (lf 127008828350631) (lf 123154966773776)) (node (lf 128104447402149) (lf 15906611405) (lf 140203773452495) (lf 12214362166))) (node (node (lf 73733) (lf 132503030833297) (lf 999917878962176150) (lf 2089213)) (node (lf 12282159251) (lf 9224227824150620029082) (lf 1843297) (lf 3162439)) (node (lf 88255274378863047984037892) (lf 5839052807) (lf 1117024664621465828) (lf 1335363)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 62129655382064) (lf 15301640259)))) (node (node (node (node (lf 1335443) (lf 15772336214) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 101553901350691461298487312) (lf 1728691)) (node (lf 11745239183) (lf 33538661720085) (lf 14967070875) (lf 3227907)) (node (lf 14698111123) (lf 1432179320012849198) (lf 8634112179769926238370) (lf 3162467)) (node (lf 56628540203047) (lf 745549) (lf 68726792429645) (lf 17046986878))) (node (node (node (lf 13221601413) (lf 131956697071716) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 1794259) (lf 17114816699)) (node (lf 5570207763) (lf 30239992635415) (lf 16980353229) (lf 3211559)) (node (lf 999903581619568782) (lf 1564861) (lf 1062977070778040484) (lf 3252619)) (node (lf 8486322024707295297670) (lf 6241787981) (lf 62129856897071) (lf 12080144436))) (node (node (node (lf 10134610055) (lf 17046683755) (lf 10134610055) (lf 10134610055)) (lf 11215841098488869093392) (lf 52232641470535) (lf 69827243532351)) (node (lf 12147925139) (lf 8254890043) (lf 140202833862871) (lf 3227955)) (node (lf 1368227) (lf 5167947781) (lf 1044962122311188646) (lf 131951059927056)) (node (lf 792726454291169416) (lf 1695823) (lf 9372026984762366017710) (lf 125356540198966))) (node (node (lf 2751602697) (lf 16174686353) (lf 15101272279) (lf 17114734817)) (node (lf 14429642887) (lf 8389107771) (lf 53332555735073) (lf 3162443)) (node (lf 125905692598437) (lf 98531217821735768159698950) (lf 1925227) (lf 15033172003)) (node (lf 1925293) (lf 13893165199) (lf 16175177961) (lf 876611))))) (node (node (node (node (node (lf 155655) (lf 16107724912) (lf 155655) (lf 155655)) (lf 1925307) (lf 6510223439) (lf 1007699)) (node (lf 92368171745412) (lf 3959873587) (lf 1794139) (lf 2072825)) (node (lf 1543675913) (lf 12685107381) (lf 53332488618016) (lf 3342667)) (node (lf 125905692565637) (lf 963883583311200390) (lf 1941739) (lf 15436374118))) (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 132505178579089) (lf 2056315)) (node (lf 44533509529617) (lf 103915996995749) (lf 68725987057755) (lf 3350935)) (node (lf 6241394709) (lf 1564855) (lf 59930162274341) (lf 3195245)) (node (lf 100617059377319) (lf 1679555) (lf 139104396091621) (lf 117659019165736))) (node (node (node (lf 1543577607) (lf 15772467302) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 14161584277) (lf 68726792364093)) (node (lf 10403111059) (lf 34088551759894) (lf 53332690001999) (lf 3162411)) (node (lf 6509830161) (lf 1597507) (lf 56631493189671) (lf 10939924496)) (node (lf 26940786647049) (lf 3984911095072614285324) (lf 110621361578709332567834702) (lf 126455917625396))) (node (node (node (lf 13356032135) (lf 138555109113976) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 47834259308566) (lf 69826371108926)) (node (lf 5838659603) (lf 12819341499) (lf 14967070935) (lf 3309887)) (node (lf 55528357437477) (lf 125907840311429) (lf 128108608659625) (lf 11275624488)) (node (lf 1044931881915941000) (lf 7449731143) (lf 62129856946257) (lf 136351656640566)))) (node (node (node (node (lf 1106053) (lf 16913031292) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 6510223437) (lf 679987)) (node (lf 112711552868493) (lf 12550840499) (lf 8255168603) (lf 2040049)) (node (lf 2147663892) (lf 16980091061) (lf 15101272273) (lf 3227987)) (node (lf 8412526037914533249156) (lf 5436399625) (lf 1941613) (lf 1925283))) (node (node (node (lf 4630814725) (lf 131956428636256) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 1080987069898653840) (lf 8523833435)) (node (lf 7674638247921714299016) (lf 103366241173652) (lf 6510321741) (lf 3227927)) (node (lf 6241624085) (lf 2089151) (lf 59380406452260) (lf 3162479)) (node (lf 127005875314855) (lf 1794255) (lf 139104127590573) (lf 11275165736))) (node (node (node (lf 2617434119) (lf 139653412798566) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 14832672917) (lf 68726725247036)) (node (lf 7748434236364146507923) (lf 104465887019158) (lf 69825364418639) (lf 3309867)) (node (lf 15100813457) (lf 811075) (lf 56631426072614) (lf 9664225296)) (node (lf 26391030824968) (lf 14832738501) (lf 140203907735783) (lf 136351522422836))) (node (node (lf 73735) (lf 97318390276241) (lf 118211661586583) (lf 140204578824383)) (node (lf 47832446984211) (lf 16845889723) (lf 17114587351) (lf 3227973)) (node (lf 55528894341157) (lf 5839118407) (lf 136905372803301) (lf 12215148598)) (node (lf 385059) (lf 4058707078566841466894) (lf 62129789829200) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 125358687682646) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 6510223377) (lf 2056371)) (node (lf 1216014783430647814) (lf 12550824083) (lf 16846135515) (lf 3162371)) (node (lf 1269787) (lf 1564735) (lf 6913040483) (lf 3277151)) (node (lf 30239321546759) (lf 5369282568) (lf 68727060930637) (lf 16912449571))) (node (node (node (lf 13221568645) (lf 126459138850916) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 6107586579) (lf 16980599003)) (node (lf 1204243) (lf 1499191) (lf 16980353243) (lf 3227941)) (node (lf 855771900466610318) (lf 140200551833775) (lf 128108474179749) (lf 3285391)) (node (lf 127005875298439) (lf 1053962173398220994) (lf 1957999) (lf 138549740404776))) (node (node (node (lf 10134560903) (lf 16644923512) (lf 10134560903) (lf 10134560903)) (lf 62125695688745) (lf 120960373522580) (lf 2089087)) (node (lf 172037) (lf 1531963) (lf 123710025195735) (lf 3244337)) (node (lf 417827) (lf 1859779) (lf 131407143297191) (lf 126453501706256)) (node (lf 128104984289447) (lf 14832738445) (lf 140203773452463) (lf 13087719478))) (node (node (lf 2751537157) (lf 11879653521) (lf 972895731106496662) (lf 17114800369)) (node (lf 14429642899) (lf 1548349) (lf 53332690051153) (lf 3211591)) (node (lf 88255274414894044026257412) (lf 6912794631) (lf 1117020816129425576) (lf 1597603)) (node (lf 1433773) (lf 14027448463) (lf 16175194349) (lf 15302418532)))) (node (node (node (node (lf 1597587) (lf 131955757547606) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 123709085573265) (lf 137454121795762)) (node (lf 13892722831) (lf 32988906012708) (lf 14698569883) (lf 3252619)) (node (lf 119859250946194) (lf 1432213954964701230) (lf 1876069) (lf 3195235)) (node (lf 56628540137479) (lf 647235) (lf 68726792429613) (lf 98967321215016))) (node (node (node (lf 11074183301) (lf 136354743648356) (lf 11074183301) (lf 11074183301)) (lf 4228243471) (lf 1728659) (lf 16846119099)) (node (lf 3025491222364862709779) (lf 34638307581975) (lf 1135030266232520908) (lf 3227943)) (node (lf 999903581619536014) (lf 1564849) (lf 1044961022799544484) (lf 3187075)) (node (lf 1384489) (lf 7315529805) (lf 69826572574799) (lf 13087703092))) (node (node (node (lf 11208351879) (lf 17047576702) (lf 11208351879) (lf 11208351879)) (lf 11216124826914795126800) (lf 52232641470487) (lf 69826438225983)) (node (lf 12147925125) (lf 4228341811) (lf 15101321431) (lf 3309875)) (node (lf 1466531) (lf 6778560517) (lf 1071984270166769830) (lf 136349106503696)) (node (lf 1044931881915957412) (lf 5436465223) (lf 8855513644349823500462) (lf 126456051843126))) (node (node (lf 335881) (lf 1466419) (lf 16711885015) (lf 2089201)) (node (lf 14429905047) (lf 4094074925) (lf 53332622934096) (lf 3195211)) (node (lf 99517145063557) (lf 127008023109831) (lf 893035) (lf 15033720928)) (node (lf 1433763) (lf 16040845519) (lf 16175145169) (lf 1925187))))) (node (node (node (node (node (lf 548871) (lf 16643981379) (lf 548871) (lf 548871)) (lf 1053944579064430754) (lf 7583965263) (lf 1007667)) (node (lf 9887797121270329483268) (lf 3691405331) (lf 6376104027) (lf 2072817)) (node (lf 2214780937) (lf 16980091067) (lf 15101321433) (lf 3178833)) (node (lf 125906229436549) (lf 1035941177349128326) (lf 1958123) (lf 876579))) (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 132506252353681) (lf 8523849851)) (node (lf 2951623176328392572936) (lf 99517816152213) (lf 6510321755) (lf 3244301)) (node (lf 4093911053) (lf 17114325175) (lf 59380406698052) (lf 3244397)) (node (lf 96218610196615) (lf 1794253) (lf 132507057823949) (lf 123156577386536))) (node (node (node (lf 2617319431) (lf 131956831289446) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 14832836805) (lf 68727664902236)) (node (lf 12013723795) (lf 100617327796375) (lf 69825498701911) (lf 3195179)) (node (lf 1319057) (lf 565315) (lf 61029808136231) (lf 92368640737296)) (node (lf 26391030841380) (lf 14027432133) (lf 110620845065368920025317422) (lf 12080472116))) (node (node (node (lf 7305658333200028598407) (lf 139654620758136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702673) (lf 51682885550102) (lf 17114816751)) (node (lf 3691175943) (lf 12685107355) (lf 17114587355) (lf 3326271)) (node (lf 29139809902597) (lf 15369543813) (lf 136905372803303) (lf 12080021539)) (node (lf 385069) (lf 5302181903) (lf 62129856946225) (lf 138550679928886)))) (node (node (node (node (lf 1204357) (lf 17046683715) (lf 1204357) (lf 1204357)) (lf 3288702989) (lf 7583965261) (lf 67076786634802)) (node (lf 94567664820356) (lf 12148170899) (lf 6376087579) (lf 2040033)) (node (lf 1476558856) (lf 16980091053) (lf 15101272225) (lf 3277139)) (node (lf 1368103) (lf 5436383241) (lf 68727060930661) (lf 16107044899))) (node (node (node (lf 9463472261) (lf 136354475212896) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 1728595) (lf 8523833403)) (node (lf 7674638256168252850316) (lf 99517749035156) (lf 8389402717) (lf 3277079)) (node (lf 270233571573268492) (lf 12819325111) (lf 128108474425509) (lf 3211631)) (node (lf 127004935774343) (lf 1925327) (lf 130307497500845) (lf 15771959336))) (node (node (node (lf 4764917767) (lf 16107044971) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 120960776290500) (lf 16980599005)) (node (lf 1220629) (lf 100617260679318) (lf 12913153249393756520526) (lf 3326251)) (node (lf 1335331) (lf 1614019) (lf 60480052314150) (lf 13087408144)) (node (lf 97318121824421) (lf 15906480325) (lf 132507192058063) (lf 138550545711156))) (node (node (lf 2751537159) (lf 132503030833321) (lf 122609976533143) (lf 1148555359906676926)) (node (lf 47832446984199) (lf 12550824091) (lf 17114587343) (lf 3293509)) (node (lf 55528894275589) (lf 6912860231) (lf 132506789388457) (lf 548899)) (node (lf 876591) (lf 14027448519) (lf 62129789829168) (lf 15033172035)))) (node (node (node (node (lf 1335431) (lf 126458199326806) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 7583965201) (lf 1859795)) (node (lf 9731956871) (lf 6863008549520194945170) (lf 14832853147) (lf 3187075)) (node (lf 6107389979) (lf 69823216705591) (lf 106993846205060452603936802) (lf 3293535)) (node (lf 56628540153895) (lf 5369266184) (lf 68727060930605) (lf 16912769148))) (node (node (node (lf 10000375941) (lf 15301697636) (lf 10000375941) (lf 10000375941)) (lf 4228243495) (lf 12470404365078690807826) (lf 16980598971)) (node (lf 1543675923) (lf 34638307680295) (lf 15101305037) (lf 3309861)) (node (lf 999887088542466190) (lf 17114325175) (lf 130307497435301) (lf 3309935)) (node (lf 6715398561535624495238) (lf 1679437) (lf 69826572574823) (lf 139649252048936))) (node (node (node (lf 11208302727) (lf 16912449643) (lf 11208302727) (lf 11208302727)) (lf 62125695672361) (lf 120960776175764) (lf 69827243663455)) (node (lf 434197) (lf 4228358203) (lf 15101321435) (lf 3260721)) (node (lf 811043) (lf 1613893) (lf 1071984270166999238) (lf 9664552976)) (node (lf 128104984289445) (lf 15906480269) (lf 131407143362735) (lf 117659958689846))) (node (node (lf 2751602697) (lf 16174686377) (lf 999917878962077846) (lf 17114800353)) (node (lf 118209782145171) (lf 4094124085) (lf 53332690051105) (lf 3227975)) (node (lf 99517413531813) (lf 56630687948871) (lf 1117024664621465768) (lf 14362001443)) (node (lf 1417379) (lf 14966972615) (lf 132507192107185) (lf 15435874371)))) (node (node (node (node (lf 873787397950718084) (lf 136353804124246) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 132505178595473) (lf 2039929)) (node (lf 11745222791) (lf 32988906012692) (lf 16846119067) (lf 3260675)) (node (lf 2214813717) (lf 12819325111) (lf 59930162520133) (lf 3228003)) (node (lf 88858040197222780681601030) (lf 876635) (lf 110016382146554406048989228) (lf 100066832859176))) (node (node (node (lf 13221666949) (lf 138553766936676) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 14698602707) (lf 9372081034554964132026)) (node (lf 10134659219) (lf 34088551858214) (lf 1826911) (lf 3260711)) (node (lf 1318945) (lf 1548465) (lf 1062975421309026468) (lf 3219847)) (node (lf 26940786663461) (lf 6241755205) (lf 69826572574767) (lf 117659824472116))) (node (node (node (lf 13355835527) (lf 136355548954736) (lf 13355835527) (lf 13355835527)) (lf 11216124826914660876304) (lf 52232641372183) (lf 69827176546398)) (node (lf 98966046916740) (lf 4228341787) (lf 15101321423) (lf 3211583)) (node (lf 1859747) (lf 11953940561512599404548) (lf 1071983720075411622) (lf 138548129792016)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 9372026984762365821102) (lf 12214689846))) (node (node (lf 92918464454791) (lf 3691421747) (lf 136904298930391) (lf 2089185)) (node (lf 118209782145159) (lf 68723570810925) (lf 436900847076114464) (lf 3244363)) (node (lf 125906229469349) (lf 118211393151111) (lf 909419) (lf 15301640227)) (node (lf 1532079) (lf 16040714383) (lf 16175145137) (lf 1597547))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1182318c5830c61 0xa2c166486b86e2 0x21be313866290db 0x11c2438c6050cc5) (w 0xdc4233487389d2 0xc640c882be90eb 0x1acc364817303e6 0x1a5434d86970d3a)) (q (w 0x18642ac48778016 0x21ee2db866090f3 0xb0243ec0790221 0x1834231487f8c0e) (w 0x220e13f82c09103 0x472442c0d7053d 0x1afa443c2930522 0x16943e146bf8e6a))) (q (q (w 0x20c2444c7cb0f9e 0x2236342888b8d1e 0x81a447c14b1061 0x1522448c3210652) (w 0x52c41748938a2a 0x19e43428868912b 0x226639f86fc912f 0x225c432867310cd)) (q (w 0x227619b82d09137 0x11ca44fc3370599 0x181432f48a189ba 0x81a452c4611147) (w 0x5640bb817f1072 0x22a60d78066914f 0x81a455c177040d 0x8e415f48ad84d6)))) (q (q (q (w 0x9fc1504239847a 0x1b3438c8702847b 0xb3a457c1f30742 0xa3c15648b18356) (w 0x36c00f48b381b6 0xf9c1f588a4916b 0x7cc35286ce87cf 0x1b3e21c845087d7)) (q (w 0x229619281ab05a1 0x14aa45bc2930599 0x1cec35648b98c16 0x1ac635286b08d5b) (w 0x7a45dc219040d 0x1572404c7931012 0x69416848bd835a 0x23061988206917f))) (q (q (w 0x230e0ac815b03c1 0x1282462c62d0cc5 0x1b340f948c78c6a 0x23262db86648d9b) (w 0x1782465c1af03c5 0xb3c3b648cd87f2 0x192a467c15b02ba 0x22d2468c4af0602)) (q (w 0x163c32648b581ba 0x235613f829e91a7 0x192a46bc43908e5 0x189432548d98c4e) (w 0x23760b4829c91b7 0x4d41fb849b09e1 0x18f430e449b827a 0x18f6303864a89e3))))) (q (q (q (q (w 0x140a46fc4c708c1 0x238e26388e18826 0x23961d088990e5d 0xd5c1c848e78b8e) (w 0x23ae13f82be91d3 0x1b24476c73b0d35 0x8942d948ef8016 0x792478c5390a7a)) (q (w 0x23ce2d9821f044a 0x1152188c311040d 0xc2418848f58946 0x2c47686fe8613) (w 0xb40e443118742 0x23de257850491db 0xb0a455c8ab055d 0xd9c47848f9831e))) (q (q (w 0x23f613f829c91f7 0xaba47fc6030a51 0x2040f249018516 0x241614682069207) (w 0x1a8a483c1690a55 0xa3c06646a38d4a 0xcbc11082068d4b 0xa2c43682af055a)) (q (w 0x242e14882069213 0x1412486c6350c39 0x18ec103490f8826 0x1f420983949223) (w 0x245603e83949227 0x119a48bc36b1225 0x9fc161491981d6 0x247626389189237)))) (q (q (q (w 0x165c324491f8fc6 0x248e07081109243 0x2a492c4190a05 0x192a34dc69d0d36) (w 0x10fc278469d85ea 0x249e03e839289e3 0x191a494c0e10219 0x242c166492b8782)) (q (w 0xaaa496c15b0366 0xa3c00f492f8516 0x24ce0d482069263 0x14f2477c8ef03e5) (w 0x187249ac16106ae 0xe4249bc63b052a 0x1b240f949398826 0x24ee30582be8d93))) (q (q (w 0xe8249ec6030a4d 0xc1410346ff8dfe 0xab40be8930927f 0xba445549318566) (w 0x44a455c58b0c2a 0xf4156494180d2 0x251601980849287 0xac24a3c2210559)) (q (w 0x1e43a3494984fa 0x16b429d494b80fa 0x253e3038662929b 0x1a5634b86950015) (w 0xd0a34bc3250685 0x50c280495185ea 0x2556075846492a7 0x24424abc0e108cd)))))) (q (q (q (q (q (w 0x39c08849118b16 0x256e0a3834292b3 0x1d424aec0cf0219 0x364089495f828e) (w 0x258e039811292c3 0x259606784a308a1 0x7a4b3c0eb0585 0x186c1478455006a)) (q (w 0x5dc10d82af03ca 0x7a4b4c8b51262 0xabc30e817d087a 0x12f44b48905116a) (w 0xe141d183ad075e 0x24c431188ab08fa 0x22d42a985510352 0x24161a8815b00ca))) (q (q (w 0x24c6232860d0585 0xd9c29e496981d6 0x25b608e813a92d7 0xabc147896f8682) (w 0xe141fb83ad116a 0x10f44b7497186a2 0xe141fb83ad0c3a 0x91c4b882a506a2)) (q (w 0x1942a981ff0492 0x19e431f42a582b6 0xeb40ff8685054a 0x1941008351070a) (w 0x154e23e8622854b 0x154a152c551054a 0x12f422a496f8aa2 0x186c147801f0082)))) (q (q (q (w 0xe8c1d682ad0566 0x22d4152896f070a 0x1a141a8815b00ca 0x1f408842a589e6) (w 0xe141d7893e92e3 0x188c156822108fa 0xa940db828b1202 0x13cc1a888b5120a)) (q (w 0x1a142a8806502b6 0xa9625786468443 0x722482c3370cdd 0x24743f3497382d2) (w 0x189c46849759042 0x1a144b7897511a3 0xd5c49c496f86d6 0x25de31e829e92eb))) (q (q (w 0x1fa24bcc27d053d 0x25f64b7897b8cf2 0x35c4bfc301053d 0x225c4c1c27f1303) (w 0x13f24b7c96f12fa 0xdac4ab497d898e 0x261606b810c92af 0x14024c3c8d110c5)) (q (w 0x262e2578989898e 0x1e924c6c9130f6d 0x261c4c6898b1226 0x1a34311847d0286) (w 0x6b42a8836b0cf2 0x1054281498792de 0x1a3448988609317 0x1a141b589870f6a))))) (q (q (q (q (w 0x44a4c3c96f035a 0x33c22a498d80fa 0x1f44b9498f853e 0x1e9426387b69323) (w 0x10f4149861c9327 0x265e21888de932b 0x1e7434689130f95 0x261e110836b130e)) (q (w 0x25bc3df89690f71 0xdac0c78987035a 0xe12110c37d0442 0x154411083510aa6) (w 0xf2c214422180ca 0x218a4b7c0b10152 0x30409b49878d1a 0x266e2c786469333))) (q (q (w 0xbbe17882ef0c39 0x26762cb82ff0c91 0x22661d088990e21 0xc2c49f499f89a6) (w 0x26860d982ad127f 0x197a4d1c4af09f9 0x1dc3a949a58b7e 0x26a603e81ca934f)) (q (w 0x26ae29e83cf0a75 0x20ca4d6c3ef0a21 0x14ea4d7c2210d1e 0x10e422949b18b1a) (w 0x26be33c89ae9367 0x26d6150860b0a51 0x26de23286090a91 0x2c24dcc4170729)))) (q (q (q (w 0x16dc32f49bb8136 0x26fe28c855a937b 0x175410349c18ac6 0x271626c84709387) (w 0x250e1458943125d 0x11c24e3c47b1365 0x11d24e4c43f09aa 0x11d24e5c0f70882)) (q (w 0x3dc40449cd8872 0x274621d811c939f 0x274e1868859127d 0x152a4eac3570a7d) (w 0x62c15549d78a2a 0xb3a4ecc1f9051a 0xaca4edc06300ca 0xfe42ef49dd82c2))) (q (q (w 0x17042e188ae93bf 0x278e304854c93c3 0x156245ac3511169 0x65c2a749e58a32) (w 0x27a62db89d693cf 0x197a4f5c5b70a95 0x163c32449ed8c4e 0x27c61b5855e93df)) (q (w 0x158c31149f38b6a 0x27de20b839693eb 0xb2a4fcc09b04a1 0x278c23249fb8366) (w 0x27fe19382ca93fb 0x14aa500c47b11ad 0xcc1594a0386ae 0x90c45d4a058062))))))) (q (q (q (q (q (q (w 0x281e02c855a9177 0x14f2504c5b713d9 0xcfc4dd4a0b806a 0x283630c82aa9377) (w 0xaba507c357072d 0xf5c0484a118c32 0x1a8e351800a9427 0x156a50ac6270c8d)) (q (w 0xe5a50bc5190ac2 0x6d41674a1980f6 0x28761b8854e9437 0x2c250fc09b0279) (w 0xcd44604a21812e 0x288e0c382ae9183 0xa2c4368247059d 0x251e4a382ae944b))) (q (q (w 0xb42513c4db08e5 0x28ae0c78a29862a 0x2772516c5b70bdd 0x92409e49dd85ea) (w 0x17ca517c33305a2 0x14542a64a31882e 0x194a51ac3711467 0x28944844a378c4a)) (q (w 0x28e6193886c9213 0x114251dc0610595 0xc1c1034a3d8972 0x14642ab4a3f861e) (w 0x290e19282d09483 0x62a522c6270cc1 0x291e0ac80390446 0x18fa14bc15d052d)))) (q (q (q (w 0x161c2f0463f8b16 0x17762c385dc8bc3 0xe1a2edc5870bb5 0xd5428d438786a2) (w 0xe161a883848a37 0x6da1b4c34f06d1 0x56c0dd41b782b6 0x6e60ad81b88377)) (q (w 0x16ca2efc5870bbd 0x5640c545b38b0a 0x6260ac81888317 0x23320c6c1590319) (w 0x56445d48cd8b0e 0x277e2c389de9177 0x16822d1c57d0b45 0x15f42cf45a18afa))) (q (q (w 0x67e0a9819e8b3f 0x6820d1c1530345 0x55414441a182a6 0x10de1a584368513) (w 0xdea1afc34706bd 0x5440b8437b8692 0x17262bf85c882e3 0x17122e5c57f0b95)) (q (w 0x15fc2e345c58afe 0x145e2c085168b8f 0x5d20b9c15102e5 0x3e4452417582a2) (w 0x23ce2c288f2914b 0xf9a4ecc20313b1 0x15fc4f043e7899a 0x21de0a8887693c3))))) (q (q (q (q (w 0x2a350c6a10015 0x1a7c00546998d32 0x1a7e36281f28017 0x7ca362c6c703e5) (w 0x1b6c14441f38d96 0xa2636e82888d8f 0xe82365c6fb0741 0x1c041d046db8dfa)) (q (w 0x1bee38183a08dbb 0x10da1d0c7050741 0x1c3c21b46fd8e1a 0x10de38584368e03) (w 0x145a381c71f0a2d 0x1c8428b47058e3a 0x145e38d85168e17 0x1bca318c7410c61))) (q (q (w 0x1cf439646f38e7a 0x1a7e39e869e8e1b 0x10da365c73d0d95 0x1cf428b44378e7a) (w 0x1c3e39f87248a2f 0x1b1234cc73f0d31 0x1cfc36d46c58e7e 0x1c1639f87048db7)) (q (w 0x1af235ac73b0d69 0x1cec37646bd8e76 0x1bde39d86f68ddb 0x1bf2363c73b0d8d) (w 0x1cec38146fd8e76 0x1c6e39a87328e07 0x2a36bc7350dad 0x1cd40f9400b8e6a)))) (q (q (q (w 0x1b7639a86dc83e7 0x1c5a377c7190ddd 0x1c6435047178e32 0x1bee38c86fa8d43) (w 0x1ae2373c6e90dcd 0x1ba436146b98dd2 0x1b6637486d88d87 0x7a374c801003d)) (q (w 0xd4c00f43ab8756 0xd3e1a7801e86a7 0x7a38cc771003d 0xd1400f471d8ffe) (w 0xd461a8801e868b 0x7a1aac355003d 0xec400f43a5874a 0x1c7e3d1801e8763))) (q (q (w 0x7a390c7f5003d 0x204400f4725901a 0x1cce402801e8e5b 0x7a39ac7ed003d) (w 0x1fe400f473b8faa 0x1cfe3f8801e8e7b 0x7a3a0c7bd003d 0x741da401f8e9e)) (q (w 0x1d3e3ba83b4803b 0xed2009c0130769 0x1e343a740198032 0x1ba63c686e8876b) (w 0x1c6228dc15f0a35 0x1e2c38e4719829e 0xd163b983448e3b 0x1c2a1aac15f06a9)))))) (q (q (q (q (q (w 0x55c28b470b82ae 0x1c160ab87048a2f 0x1c7a381c1570e05 0x1e04390471f8eca) (w 0x1c963cb87248e43 0x1cca396c79b0e59 0x1de439a47338f22 0x1cee3b6873a8e6b)) (q (w 0x1cfa39ec7850e79 0x1da43a0473f8efa 0x7e3a2801e8e83 0xa823a2c92d05a1) (w 0x5a44da474f8c16 0x1dd62c6853e8ee3 0xa723d1c1690a59 0x23ba3dec1691172))) (q (q (w 0x59c3eac2830502 0x62a3f6c2a3053e 0x1fc615789470066 0x4c00c801d1011) (w 0x6b42ad47f590aa 0x5fc14782ae8ff3 0x8441e088ae8fff 0x2006294852b0afa)) (q (w 0x1a6a402c3710f89 0x118c233843306e6 0x1f2c2db87c4901b 0x21560be82ae9023) (w 0x78416583311175 0x17342b4887903c6 0x6b42ac4331835a 0x26d603b81cc925b)))) (q (q (q (w 0x181c46e4a4984b2 0x9f41604a4b93de 0x293e01e82aa949b 0x191a4ecc9d9051a) (w 0xe5a528c5290c06 0x5842954a538826 0x64c0cc88ee94ab 0x5840c781c691df)) (q (w 0x295e145892f0596 0x276614689d90559 0x9c61388267040d 0xd0a52cc0e30d35) (w 0x65c2a54a5b862a 0x231252ec5150b6e 0x10441d048c58986 0x18b42484a5f8812))) (q (q (w 0x2986316865e8923 0x17b2531c6150ca5 0x130c5304a658b22 0xe82530c5e914be) (w 0x1324261865d14ca 0xc5c1f58a610a06 0x198431783ea94cf 0x29a646285e914be)) (q (w 0x1a6c535c0d50225 0x29be0cb89d694db 0x29c608882bd0395 0x17ba188c0e30621) (w 0x71a539c57d0afe 0x33253ac15302a2 0x29e62208a7781ea 0x1abe078800b0d5d))))) (q (q (q (q (w 0x29341584a7b809a 0x168a53ec0cf0206 0x1a8a53fc6fb0e52 0x1ac3514a8181ce) (w 0x38c1604a8380e2 0x6441f586a3050a 0x72c0b58165032a 0xa1c1604a85839a)) (q (w 0x2a12544c0e3150f 0x295a541ca891506 0xb3252bc7db064a 0x2a2e07e8a85864a) (w 0x2a3e3f28a8d8516 0x1402548c51f0c1d 0xcb43f44a938986 0x18341604a95864a))) (q (q (w 0x2a4e2538a92952f 0x29c254cc3d10121 0x1c43514a9b80fa 0x8540e381cd032a) (w 0xfa41d08a8314fe 0x141428184a7095a 0x2a2420985f30be2 0x29ea541c6411536)) (q (w 0x4440e580d101aa 0x2a7603e8a7b8226 0x50c5398a751506 0x2a7e02083689507) (w 0x2a8607180d10219 0x1454551c1970a99 0x2a9e1a48912954b 0x2aa606d80dd0689)))) (q (q (q (w 0x732541caa71505 0x2aae0b08aa780fa 0x1fd2556c0dd08a1 0x1a82557c4eb09ca) (w 0x16dc2a44ab181a2 0x14942f94ab38a2a 0x1f42098397039a 0x2ade30382be956b)) (q (w 0x1cb255cc1950585 0x2aee42e80130032 0x1f6a55ec58d0bd9 0x15fc2f64abf951a) (w 0x14a43bf4ac18afa 0x2962561c15102ae 0xb841f54a5981ce 0x17a45308a690cbe))) (q (q (w 0x33c47a4ac58a06 0x44c2828357158f 0x2b2603e8413072e 0xafc0e1819514d9) (w 0xe8437f83eb050a 0xc5c1f54a6d895a 0x1872530ca6114d2 0x10e45644a69851e)) (q (w 0x2b362db85ec9597 0x29845338a6d0a09 0x132434b87d71542 0x9541298ac51526) (w 0x20643f5877704ae 0x299e339882294c3 0x2a0c565881514c2 0x2b2c4af4a618286)))))))) (q (q (q (q (q (q (q (w 0x2a0c12c814314c2 0x354540495f861a 0x29860898aa10222 0x202c536c58f0a4d) (w 0x2a061a3834d0fe6 0x15f42c1864910ad 0x2b1631389ee9507 0x18a416d83eb14bd)) (q (w 0x2b2e32686470a0a 0x2b3e1a183270d25 0xb5c18e81f30dc5 0x10e40a18ac895a3) (w 0x2b4e2c186469593 0x17ac2824acb9596 0x2b2e0a184af1596 0x192a56ac2850c1d))) (q (q (w 0x2b6617d8ad78c56 0x1ddc12a82571595 0x2b2440a8821156a 0x19ba4afc95f1502) (w 0x64c2a54ab5865a 0x3ec4044ac98b76 0x3fc4e74acb81ea 0x8cc11a8660939f)) (q (w 0x8cc11a866495b7 0x7ac0f7825c95bb 0x2b7e067811283d7 0x1ac088804d0391) (w 0x168438786d295c3 0x1c3e10883bd04ba 0x15f436587230b41 0x2b961b5839495c7)))) (q (q (q (w 0x2b6a573c21115c5 0x2ade1198231156e 0x72428a805106f5 0x9740f4820b1002) (w 0x1b6c36986f5156e 0x1b42574c3e30986 0x14b2575c25d0d3e 0x1a1c3f14aed8056)) (q (w 0x1c1e365870695df 0x2bc61428317057d 0xb0a579c28b0559 0x44a0e1c1110386) (w 0x1b4412e4af58056 0xd1c1ae820b0d2a 0x249a57bc5270a52 0xe8457486a306ba))) (q (q (w 0x39c57b8581069a 0x1f40898111016e 0x2adc38784c307be 0x1c3c5618ae9881a) (w 0x10545468aef156e 0x2be65468aee95ef 0x203c0e4816b0d45 0x19cc0f682310e56)) (q (w 0x2bee108870f0b42 0x2bf61a48347124d 0x267c38a86d703d5 0x5844a441eb89a6) (w 0x4c236bc5290c1e 0x8c412e820f041a 0x1a6436985230392 0x1a8c37c420f86ba))))) (q (q (q (q (w 0x14b4493816b06f6 0x123436b8515041e 0x2bf40f5848b091e 0x2dc0738afb1586) (w 0x1f40898111019e 0x2be4206830d07be 0x14042828af7082a 0x160435883a083d7)) (q (w 0x83e570852901e2 0x1b22358c5810a51 0x1a6257bc2dd0d8e 0x1604388852706ba) (w 0x7aa57cc99f09a6 0x2ba20f5c14312be 0x1e5454687e7082a 0x3fc07b872495d3))) (q (q (w 0x2bfe33e886895f7 0x14040f5886115d2 0x7ae4af81430a0a 0x974574c6d90741) (w 0x2b6c106857d0b36 0x236426184c90c8e 0x8c41624b018c4e 0xb643074b038466)) (q (w 0x1dbc3fd834d15d6 0x2c0456d820d0696 0x2b4a3fdc62711b2 0x14543074ad38afa) (w 0x5440e44b018b8e 0x10543fd4b0582a6 0x19323fdc50512be 0x2baa583c59d041a)))) (q (q (q (w 0x2c1e5838ad315b2 0x1494357804f124d 0x4440e480b702d6 0xdec4934b098226) (w 0x39c53786a30df2 0x2c24071816b0a4a 0x191c03e81110392 0xf7c569899f0c52)) (q (w 0x2c2633e880e8df3 0x1be628286f91006 0x166c1dc893d0c8d 0x8d411886f89617) (w 0x50c2828b0b160e 0x2c3603e8b048df3 0x14143fd84150df2 0x254c0f5895f0286))) (q (q (w 0x1be6027854c83d7 0xaca587c5150a51 0x1522467c8cf13a6 0x2bd2588c3e307d2) (w 0xc345794af580e2 0x1be602686f89627 0x714305870f0a51 0x2c5608881c31606)) (q (w 0x9741198949057d 0x6fc0b5869b0daa 0x21a20dfc1610416 0x1c3c561494989da) (w 0x145429341ed83da 0x2c6603e81c8962f 0x5ac5764b1b8346 0x2c7620286fe95db)))))) (q (q (q (q (q (w 0x215c58fc30d125d 0x38406788ce9643 0x1f9a467c1110226 0x12b436d4aef95de) (w 0x233c117825d0da6 0x58410581c51642 0x7a41e18ae29647 0x14b2400c8010a52)) (q (w 0x1a6a571c3bf0786 0x1982592c6ff01a2 0x9742e381e90636 0x1b8c36c873715b6) (w 0x1b741d086fb0c06 0x2b9c58785290b02 0x121c27b8b2315c6 0x1a1c4014b238992))) (q (q (w 0x4ac0534b279016 0x5ac357804b014f 0x2b9c107404b816e 0x2c1405b804b15c6) (w 0x2c8c03b81110226 0x13dc27a84870992 0x122405d84368097 0x2bdc1f08b008257)) (q (w 0x1c3409586630cbe 0x44c368862f016e 0x2c8412e8aeb0222 0xa640b0820b038a) (w 0x1b0c58d412b95ba 0x197c1f085c70e72 0x2b8458785290c06 0x2b7438781ed0256)))) (q (q (q (w 0x2894467412b8a06 0x83e03b811101c2 0x231433186031001 0x7240c782d3062a) (w 0x2c14070820f02c2 0x4ac03b840b0222 0x12c56e81430a06 0x2c9c0f58aef0516)) (q (w 0x38c34c404b92be 0x97408886d301ce 0x54410581c502d6 0x2bd418881c28257) (w 0x14a4296860b0b02 0x2b845718ae71586 0x1aa404a80a68387 0x44c07380e30d32))) (q (q (w 0x7140b5812b0222 0x121c26481c302a2 0x171a04ac4f709ea 0x1a6c32f873107c2) (w 0x2b84071860315ea 0x2c5458785290a5a 0x2adc38781ed0256 0x2540a18503082a)) (q (w 0x257c593804b156e 0x15fc32f404b83d6 0x1a1c43140958b06 0x121c4cf40a78ce6) (w 0x29c57f88608257 0x7161e185268387 0x12e4af804b0385 0x11520f6c5150df1))))) (q (q (q (q (w 0xf8432f420f8872 0x1ac212ec4c90a06 0x83432443118afa 0x24f4324440b8b3a) (w 0x1ac620283948d53 0xe5a386c041069d 0x23fc205470f882a 0x12bc025440b8b3a)) (q (w 0x1c4530404b83d6 0x2006035895883d7 0x20ec2578687107d 0xd7a467c95f0096) (w 0x1f4206839315ea 0x24f621c847906d6 0x722530c0e112e1 0x1bc449e4ae18052))) (q (q (w 0x1a8a571c4bf127b 0x20043f9877f03d6 0x10341d041eb81c6 0x3840f5893c95cf) (w 0x14144b881eb897e 0x1c8249ecabf0a02 0x2afe009801d0032 0x12c46781431279)) (q (w 0x233e2cf86468097 0x24f60b580710399 0x1c920e0c1c10585 0x63c0e54aef81ba) (w 0x2bd6491828b05a6 0x2bca57bc1610399 0x1e5c4e94aff95be 0xc8c57f89d3861a)))) (q (q (q (w 0x2bd6257807d15ea 0x2bd43b587d31539 0x51c5104a9d8096 0xe4c202837a9443) (w 0x65c1078357072e 0x1f408981cb019e 0x2a8459386990dea 0x200453a893d095e)) (q (w 0x128c025895f153a 0x5643864a9d8286 0x2bd607084768e1b 0x11da57fc06508f1) (w 0x21c0984b01897e 0x1a8c1d086a7091e 0x103420284150d36 0x140402680b702ca))) (q (q (w 0x24f40e681cb0a0a 0x123e03e81110226 0x1d2a580c36b1601 0x218a58ac7e304f6) (w 0x198258dc76104f6 0x64453d4b218c5e 0x29d45698ad90d9a 0x122c36b4b238396)) (q (w 0xe8436482f505b6 0x103428083df091e 0x7340b280cf0a0a 0x44c05b869b0d46) (w 0x1f40e58111009a 0xb6e53a893d15fa 0x160c1cf866115f1 0x171c493852305b6))))))) (q (q (q (q (q (q (w 0x29c40cb819106f6 0x1a6439786f514f6 0xf7c3508b230b42 0x2dc34a87230a02) (w 0x72c088804d0226 0x103449e8a7515fa 0x1f40e681650a0a 0x2a74025895f05b7)) (q (w 0x114c1e684bc873f 0x173c1be8400891f 0x1b5e275809d083e 0x14021cfc143073d) (w 0x1a8c257850515c6 0x73440080e30052 0x28e403e87db0226 0x19cc41f897101c2))) (q (q (w 0x295a538c7f30efe 0x140446c81eb05ea 0x7ae4b884af0a0a 0x295e37d87290b3d) (w 0x7ae53881eb1081 0x20ea538c7390b8d 0x50c0f5883f0d0e 0x12e4af804b073e)) (q (w 0x7ae2e881b30ab1 0xe7e33984af1041 0x7243eb8801037d 0x8bc1188a39127e) (w 0x2c1c07080cf016e 0x1f420a81110226 0x1fac3bb87791036 0x6fe40a839f0a0a)))) (q (q (q (w 0x20540df839f05b5 0x4c00c8734837f 0x208216dc81b003a 0x6fe0df839f8ce6) (w 0x2bcc53dc0cf1319 0x2a8434d4a9d85ea 0x1f5a49ec93d1002 0x2c2c37f893d153a)) (q (w 0x141446c84c30ff6 0x189c12e84af0a02 0x208c40c87eb0eee 0x12c40a895f037e) (w 0x1fee3438820837f 0x12c4af81bf103a 0x1f41cb404b8286 0x19ba49ec357037f))) (q (q (w 0x10e423c495f8c22 0x722571c36b153b 0xd741c94af9831e 0x2c8e28a852a960f) (w 0x191a594c4bb0fe9 0xdac23b4b2b877a 0xba44ec4b2d81c2 0xf341b44b2f8c7e)) (q (w 0x36c598c45108a6 0xeb425e4b33801e 0x2cde1ab8392966b 0x140259cc0190e19) (w 0x4c1b44b3b895e 0x114422983cd167b 0x132426186fa967f 0x132426186fe9683))))) (q (q (q (q (w 0x2d1620285029687 0x2aee42e801d1575 0x2d1e21c847d08a1 0x140a5a4c0fd113d) (w 0x2d362098b4b897e 0x10a25a7c3f90cdd 0x564155442987de 0x18541574b5182ba)) (q (w 0x2d5637a837a96a7 0x3845abc36b08f1 0x2d6e15c860e96b3 0x11c25aec8e110c5) (w 0x24341da4b5f89d6 0x24361aa835102ba 0x156c2ab824b036d 0x146e2c4851a96c3))) (q (q (w 0x18fa527ca4f0559 0x11041a94b63892a 0x2d9607d872c8883 0x27ea5b3c09b015d) (w 0x65c2e549fb8666 0x2dae22682b096d3 0x5145b6c41511ed 0x2dc62c782a496df)) (q (w 0x1e43874b738c4e 0xe441f185028e1f 0x1b40884b75880a 0xd642cd852696ef) (w 0x2dee1b5847096f3 0x2df61a483470721 0x140a5bfc3e30721 0x1bbc3944b819622)))) (q (q (q (w 0x29640ce82c29707 0x2e1636686c90d42 0x2e1e1f083dd0a91 0x9f43074b819702) (w 0x2e2e39785c89713 0x2e36058802f015d 0x152a5c7c21502e1 0x1894301866f0b6a)) (q (w 0x18143254b918c96 0x155c4d785589727 0x11bc1c249af8caa 0x18fa237c06307ee) (w 0x2cea334c66905da 0x5144c54b958286 0x2c401780909317 0x384168402f815e))) (q (q (w 0x2425ccc18f172f 0x2c410e803707aa 0x163c2f74b9b8156 0x2e7e2c786a8973b) (w 0x281a5d0c2e70239 0x12fc27e4a0780ae 0x2e9620c85049747 0x11d423983f7070d)) (q (w 0x2ea61b78548974f 0x14d40c54bab8b72 0x251c0c54bad8082 0x16b43294baf855e) (w 0x2ece21d84549763 0x63c5dac9e310d5 0x21d418a80e105a2 0x14ea5dbc37110de)))))) (q (q (q (q (q (w 0x28525dcc5a90306 0x8842ac4bbb8b1e 0x146429d4bbd8aae 0x158c28c8538977f) (w 0x3cc07c871e9783 0x2f160da89c09787 0x28ee1458a3b10d9 0x197a5e3c0610371)) (q (w 0x3a43514bc98b7a 0x1bfc1d0880d01ca 0xf9e1f383ec9797 0x29b21f6c5bd06da) (w 0x9c41a14a6d8a2a 0x2a344c94bcd828e 0x27de03c89f6979f 0x2f46168805d0279))) (q (q (w 0x27325e9c0791371 0x3e41674bd581fe 0x1294260850097af 0x54c0aa82be97b3) (w 0xd2c1a4895497b7 0x203c313880a97bb 0x18725efc67f0d12 0x11f42394be18a32)) (q (w 0x113c01f845097c7 0x2f9e0a1850497cb 0xacc156828f0e19 0x2fae0a1898497d3) (w 0x1faa5f6cbe908a9 0x9fc3074bef97ba 0x183a5f8c34d0696 0x2f7e1a6834b17be)))) (q (q (q (w 0x11445f7c47b17dd 0x2fce24b849d1552 0x2f7e3dd827f17bd 0x24e25f9c7d317e6) (w 0x221249cc3470692 0x189c5844bf585ea 0x24e44018b271613 0xd341a5827f0c1e)) (q (w 0x2fde5f987ef0fa6 0x1c34257869d0561 0xd2c307827d0236 0x24e44018b09069a) (w 0x125c24e8aa908aa 0x1a7449c8b268d3b 0x2fcc3f78bf70f76 0x2c260a485108d3b))) (q (q (w 0x1fca5f9c6270c1d 0x5fc15947f38a56 0x26b626c89ac97ef 0x2fe61a5834908c9) (w 0x2fee00e80130689 0x2ff61a383490725 0x1e825ffc37d16c1 0x5843f9817f15fa)) (q (w 0x4723f9c34d068e 0x1fcc5d082b1051a 0x324157469d8d3a 0x32655487f30d3a) (w 0x1a2459389390fdd 0x2354180880b0c82 0x3243dd87d301ae 0x1a764aa87ea8193))))) (q (q (q (q (w 0x22823f9c27f1109 0xfdc23a48a181c2 0xf342294c0188e6 0x123c22843cd88a2) (w 0x1a7621c869c891f 0x11c2601c5b50a91 0x18c2394c058872 0xdfc23b4c0788e2)) (q (w 0x301a605c0fb1813 0x77a606c43908fa 0x11e2607c06904f2 0x169429d4c1181f6) (w 0x305603084749827 0x118260bc5af0311 0xb0260cc34b0692 0x3ac0884c1b81d6))) (q (q (w 0x1d3403f8a20983b 0x9dc5be8403082a 0x2bf449c87a11006 0x11e2610c0c9183f) (w 0x127c08e4c2386fe 0x1054043449f8c6e 0x127424b8450984b 0x309e13e861c893b)) (q (w 0x1444614c40316f9 0x25fe13f897e9857 0xdfc24b84b70031 0x3ec26e84771856) (w 0x52c3fe8bdd0fd6 0x1f4c0648c210fde 0x1f4c61087ef17de 0x2fbe5f787d28193)))) (q (q (q (w 0x2fee3fe801917f5 0x14f2610c22b0b65 0x1a7451e4c2b8a32 0x1f4c5f7834b0692) (w 0x21cc1be87f68d3b 0x23642f2880f0a92 0x21ce1a683490c9a 0x2fec43982f517ed)) (q (w 0x11441e684a30966 0x1fac3d08b7d0872 0x202c5ee8afd1502 0x200c5f787d30d3a) (w 0x174058469d8d22 0x30a40a6827503b6 0x1e43d0874d02fe 0x2a045fe8afd00d2))) (q (q (w 0x1a24405474d8c82 0x200c34e8aa90e9a 0x1a763e98bdf0d22 0x1d361a6834b17e5) (w 0xd261a683490a91 0x188a439c2290b65 0x16dc1a44bdf8ad6 0x2c9e2f18b268693)) (q (w 0x2fbe34e8c1f0fdd 0xd1457e88550f41 0x9f45f78aa914ee 0x189c5f8860f0f76) (w 0x1fac21c867d101e 0xd341a58b2717ba 0x200a064c7d30192 0x1a743f780c91272))))))))) (q (q (q (q (q (q (q (q (w 0x1a760de85748193 0x15623e9c38708e1 0xc541694a77836e 0x2c9e21f84729553) (w 0x17225f7c1ad03c1 0x186c1664bf18476 0x2fee25c844e97e7 0xbca60fc1ad059d)) (q (w 0x5fc48042f38232 0x30b60708a429853 0x2ca617c44b0a79 0x22041614c31828e) (w 0x11cc1c184409867 0x25c454444188ee 0x9142ef48a98706 0x5fc14682aa848b))) (q (q (w 0x22b613088ac986b 0x30de0d4826503c5 0x30e61e184870741 0x22ba61dc5cd0ab9) (w 0x62261ec3170632 0x8ec0cf4c3f8082 0x1fe2620c5490a9a 0xefc1c84c438a32)) (q (w 0x31162ca840f0c8e 0x311e1ca81070a05 0x1a9621e80db0d49 0x4724ccc0bf1331) (w 0x220416042eb85d6 0xa7a624c0eb1103 0xbac09b47d58faa 0xbae17f864a826f)))) (q (q (q (w 0x2040bc826d03bd 0x31362d7853e9897 0x1932621c5651885 0xffc2ee4c4f842a) (w 0x313c14e4c51849e 0xa3c38c4c4f85fe 0x31562c7852898a7 0xb2a62bc3710a99)) (q (w 0x1e240a7828b1342 0x1e644f4878e9343 0x12c3bd86770d16 0x288c0be877f0ec6) (w 0x1ddc07f80f70e32 0x1a2e145890102a6 0x1c6262cc1531469 0x316e4a182ad017e))) (q (q (w 0x1c6262ec0f90e31 0x37438c4c5f81b6 0x3cc38c4c61817e 0x1e0c62c877e98c7) (w 0x53c3c4893f0366 0x31640c38c6298b3 0x6cc3c180610d16 0x24040a78789127e)) (q (w 0x18462d806118c2 0xc94165468b8516 0x1a2e145868b1203 0x1a2e345832510d9) (w 0x315e0ab815318ad 0x27aa62cc6290c1d 0x2b0a62dc15702a6 0x1e0a630c77f0b1e))))) (q (q (q (q (w 0x15942b7878f13d6 0x55c0a98b0d0ec6 0x215606e885493d7 0x36c51288ab0559) (w 0x22c2455c28b01ee 0x22ac38c88b181fe 0x315c3bb861d10aa 0x1e3c2b487830a36)) (q (w 0x2b0c217858f0ec6 0x27ac307877f161a 0x55c0a781550c4e 0x2304165451b8516) (w 0x53c157894703a6 0x2f5a455c28b0f12 0x22ac06d87190356 0x315e28d87990516))) (q (q (w 0xa2c5eb8061113d 0x128c46d861c97af 0x2eb40c584550a5e 0xab4157894705ea) (w 0x2f5c38c80db087a 0x315c28d87990516 0x23044d085748a5f 0x1e240a789471446)) (q (w 0x374455868b0516 0x146e28d87990a5e 0x2c4c06d88a50e31 0x146c3ca830d149e) (w 0x19cc3ca452f8516 0x1a1c3ca468b8a36 0x197c2518a369157 0x1e3c2f585e709fa)))) (q (q (q (w 0x131c2c6830d1156 0x1dfc0258a750a52 0x1d8c345879913d6 0x1e540ab81510a5e) (w 0x1a243ca452f8a36 0x146e297877b0a36 0x36c297c8550e31 0x1a2e14582cf0356)) (q (w 0x31740be803103c1 0xb2605f851b0592 0x14ba28dc58f14a1 0x2fc16482cb00c2) (w 0xb42164c28b0d16 0x280c22a468b8666 0x183c251842f1157 0xc243ca862711b2))) (q (q (w 0x5443c4814f02aa 0x317246dc2f502ae 0x69419982d101e6 0xab4157817d11b6) (w 0xb24614877f0516 0x3cc07c852e8593 0xa2c1648799113e 0x14be14588548593)) (q (w 0x118a46dc1b313c9 0x2c343b148a39146 0x186c15742c98592 0x5540a982c29343) (w 0x6400e871893cb 0xc545ed49eb8026 0x5540a989669407 0x2eb60c1894c946f)))))) (q (q (q (q (q (w 0x28de1648a370ed5 0xe42454c07f1151 0x1b743804c578782 0x140c54983bb18bb) (w 0x1dbc00481430a02 0xb243b580eb0f0e 0x196430786890ef6 0x16f45ed89e50cba)) (q (w 0x1a1c3c7815702aa 0xb243b586730f32 0x17c420c87428cb3 0x1d0a631c25304ea) (w 0x249609f8147124a 0x94c6318a750ec5 0xb24501876a98c7 0xf0c62e860e98cb))) (q (q (w 0x2f6c2f685050cb6 0x130c26384c90832 0x4fc0a389250e86 0x19646318c650686) (w 0x1e6418686870f1e 0x55c00481550ce6 0xb243b587870ede 0x1e5232cc6890ef6)) (q (w 0x11e2492c65918c2 0x27aa630c66f0c26 0x27ae3c484e509d6 0x26f2631c4bf1379) (w 0x197a632c627098e 0x1d0a633c627098e 0x13b45004b6d96da 0x24fc61a820698d3)))) (q (q (q (w 0x9dc2d481dd0352 0x5fc29d8789029e 0x20a635c5650a32 0xc2c5038035179a) (w 0x31ac2d988f303f2 0x5fc29d853d079e 0x1e240a785190aca 0x2c343b18bdb062a)) (q (w 0x23ce164876b0cb2 0x24fc1558a0518a5 0x7740f281af0352 0x1dea502c789029e) (w 0x4fc0a5814716da 0x2db632c87950686 0x94402c809b0105 0x6a42e88c370aba))) (q (q (w 0x28140be8b6d127e 0x163c3c782770ad2 0x1d8c479877f1586 0x53c5ed8b0d062a) (w 0x1dac32c87950f12 0xc1461a48f38592 0x2b0e0a08112940b 0x13b45c884af0ef5)) (q (w 0x2db43cc82f50cfe 0x54c51b877718b6 0x23cc3c186590f2a 0x2e4620989a28ef7) (w 0xb243b58a030ef5 0x1e240a78a05115a 0x284450587188ef7 0x7740f280570ffe))))) (q (q (q (q (w 0x22b43bd878f0ade 0x5fc3c4814f140a 0x1c640188c5e8e33 0x15bc0f281dd00ae) (w 0x2814456877b0f1e 0x1c663c4814f02fe 0x1dc1a181470e85 0x1dee53a8b0504a6)) (q (w 0x2a405883cb13d5 0x1d0c0a3809b027a 0x2c14129806900ee 0x1dec070893f14ea) (w 0x1ddc3c4814f13ca 0x1d8c164876b146e 0xb243b58a030e32 0x183c2448c5c80ef))) (q (q (w 0x19f43cc862711b2 0xf9413b8b6d05ea 0x152c2a683150ec6 0x2c3c2cd8bdb161a) (w 0x544004815502a6 0x1e543c3876f02ae 0x1e0c3bf8a370cb2 0x1dac492878f11e6)) (q (w 0xe12004c0770592 0x17b203bc55907f2 0x35c150414f8b6a 0x554004876702a2) (w 0x54603b87f88013 0xb2a0a9c0eb1865 0xdc448c41558522 0xdc44894157898e)))) (q (q (q (w 0xf7430288de8593 0x27cc451465984ba 0xb2c070861908ce 0x28f238cc4c705a2) (w 0x83a3a1c43908f6 0x128c5f2476392ea 0x1c2e1a6870a8ecf 0x145a381c34d0e05)) (q (w 0xd343824517869a 0x1dae1eb8c208e0b 0x22a23b7c43917c5 0x15a461b477781f6) (w 0x1dfe2be8c388ef7 0x102a3c1c57d14fd 0xe8c59a440b8416 0xfb626683ec8f0f))) (q (q (w 0x10ae21683a30855 0x2c2a216c43d1665 0x101c1f647898776 0x1e3e0b4823c87db) (w 0x241a3cac177163d 0x35455847998a2a 0x7459c47ff8012 0x23ce0b782a09153)) (q (w 0x241e0cc806b0391 0x246621980e508c9 0xb5c5c2492586e2 0x2416182c10336) (w 0xb5c16c82be92eb 0x24ee49d854a93cb 0xda24f5c2350466 0x15224f9c0410a6a))))))) (q (q (q (q (q (q (w 0x282e28a8a0386e2 0x2afa51bc0eb021d 0x18cc30e4a759072 0x2ac6023819e94ff) (w 0x20ca55fc0e508c5 0x1c442684b058d22 0xdc42324b0b8db6 0xd642c88526961b)) (q (w 0xa1c1614b338c12 0x82c0ba4b3581da 0x2db625788d89673 0x18725edc4af0c99) (w 0x163c58746678cce 0x163c47f89ee97c7 0x2b362c78acc91ff 0x270e2af85871385))) (q (q (w 0x64009801d003d 0x122c27e4c218eb2 0x8ec2f84c358912 0x18145e44c378462) (w 0x30e623d8bfa9793 0x1e0a629c1ad13fd 0x316e2f685f10422 0x11da62fc48b0e01)) (q (w 0x11da635c06100ca 0x1102636c05500b2 0x6c00784dd01ea 0x18b4265865e98df) (w 0x31ce43f866098e3 0x2426584cd115d 0x31de30b845498eb 0x31e628183bb0a01)))) (q (q (q (w 0x1fb24f0c00913c1 0x2447747ed8012 0x1a56004869491df 0x1a62005c0090015) (w 0x2435146998012 0x1a6e004869a8d47 0x1b32350c0090d41 0x241f546cd8012)) (q (w 0x1b2600486c887d7 0x1b1234fc0090d3d 0x240f946c58012 0x2036004880c83e7) (w 0x22ba357c0090d5d 0x2457548af8012 0x2c960048b2495d7 0x2962568c00915a1))) (q (q (w 0x245c24a598012 0x2f2e0048bca970b 0x1f5261ec0091879 0x15c431140098012) (w 0x1a8436081a08fab 0x31f635086cc98f7 0x153263fc6c1033d 0x21e41674c8186ea)) (q (w 0x6b42b285589907 0x1a8435b4c858a32 0x67a644c173190f 0x17c2645c6c90d7a) (w 0x6439f4c8d8826 0x323e415801d0026 0x152a648c6a30741 0x23aa649c2c30c16))))) (q (q (q (q (w 0xa8264ac19b0632 0xcc0ee4c9782d2 0x56c4994c9983c6 0x32e06589d09267) (w 0x2746220838708ed 0xa7414f80291911 0x326e0c285409913 0x16f432f83df0bd9)) (q (w 0x13341b68460993b 0x32860b6829c993f 0x328e0d783830ab5 0x329626284c10dfd) (w 0xb4416681a51215 0x329e460866e9217 0x21ea654c0dd08a9 0x63c4f84cab8c4e))) (q (q (w 0x32be2638b90995b 0x732658c27f1835 0x6b42af4cb382d2 0x32de0c7855e996b) (w 0x161c48a8cad1351 0xc9c42e4cad8b12 0x32ee263886e9973 0x156265ec0590709)) (q (w 0x1f451b4cbf8ac2 0x30461c18c109983 0x330e13f8197057d 0x72a662c16914e9) (w 0x5844ea4cc7832e 0x16140e6839713ab 0x1ec20a8cc98b12 0x14fc0b089b49997)))) (q (q (q (w 0x30842c4858504a6 0xea41d983af04f6 0x2f544e586e8936b 0xdc43f082db08f6) (w 0x72c1c9819706d6 0x1ec1d983af0752 0xd5c66583671056 0x30843d78253136a)) (q (w 0xea41d983af04f6 0x65c16587e0936b 0x26a43d749cb831e 0x333603e87ae9997) (w 0x27b426380fd05b5 0x2164647885d0b6e 0x15dc342868f0cf2 0x150c1d983af0752))) (q (q (w 0x7340b0853b10a2 0x65c3f082d1199a 0x16141298ccb031e 0x20e44da833d0b12) (w 0x10e43e949b58f5e 0x15dc29d47d3981a 0x22ba667c5890b0a 0x65c48d4cd18b2e)) (q (w 0x33560cb815299a7 0x335e07c81b90595 0x272a66cc4130be5 0x331c3f049cb8516) (w 0x72c0b487c91396 0xcf41298ccd039a 0xb324dac9b50f5e 0xb424e5c2cb178e)))))) (q (q (q (q (q (w 0x335c4364bc781fa 0x19741624ccd8516 0x1d9e3b388d899af 0x216266dc4170be1) (w 0xbe446a4cdd8ce6 0x338644382cc99bf 0x51428184bf0cdd 0x308433f8c8f0832)) (q (w 0xea41d983af04ea 0xcf44da827710a2 0x1872671c58b0b0e 0x33962c4858b0872) (w 0x94c66d4ce78516 0xecc1d782751842 0x9dc42885b70752 0x26d6671885d136a))) (q (q (w 0x163c3478cd9191d 0x2144129868510b2 0xecc2b18a750ace 0x26d442283af0752) (w 0x336e347882a99b3 0x16242c38cd9177a 0x157266cc9b5108a 0x161c2ab4ce386d6)) (q (w 0x9d43ac4ce98b12 0x24541ca87af00f2 0x33ac1b5855699d7 0x1e40a0811099db) (w 0x63c0ea8cca99df 0x7344ea83929997 0x29c24eac57900fa 0x3082678c3eb0b2a)))) (q (q (q (w 0x4fc0a6811100f2 0x33ce1d983af0752 0x2b12664c07d1991 0x255c1694cf585ea) (w 0x308420b8cea92af 0xecc1d783a904ea 0x16242c289d499d7 0xdac67589d58f5e)) (q (w 0x16242c382530abe 0x211466c85ff10a2 0x17fe1298ccb136a 0x33b24eac9f113a9) (w 0x9dc6108851082e 0x17fc2c4858704ea 0xebc1d989b5108a 0x33143e44c218752))) (q (q (w 0x58443c82ab0a76 0x1f40e581cd031e 0x161c1298c210f5e 0xecc19f85890b0a) (w 0x26d442283a9075e 0x5a43e4433f8bfe 0x16242c285388753 0x14ec61f85388767)) (q (w 0x26d605d860e8bff 0x14fa32dc65b0c1d 0x3b42314c2186ce 0x162c217861c987f) (w 0x12fc4824cc58b12 0xd42665c5870b16 0x29da66cc03f0182 0x229c29d4a778706))))) (q (q (q (q (w 0x161410282011072 0x161c4964ceb8b12 0x253c15f492d8b12 0x33de54b895499db) (w 0x10e461c4cf981d6 0x12e421c8be49873 0x16242c38cb499f7 0x162c26d866e996b)) (q (w 0x13843374cfd8b0e 0x33fe14582ca89c3 0x11820b8c02902e1 0x85c2944d018862) (w 0x23d44874d038426 0xa0414188ee91eb 0x2ed61b88bb49a0b 0x27f61bc80ef13f9))) (q (q (w 0x2e5a683c6b50d91 0x19460a4b97862a 0x342613e8966982b 0x22ba685c065070d) (w 0x154c40d4d0d8b76 0x163c0b48b0e9a1f 0x344e31386489a23 0xdc42db80eb136d)) (q (w 0x1a1463288589a2b 0x2ef4422867910ba 0x1a3442885890b0e 0x3196687868f1056) (w 0x1b02687c3711229 0xa8a68bcc410d42 0x50c0894d1981ae 0x34761b88ab29a37)))) (q (q (q (w 0x292a4d1c4c71345 0x12fc3e94d1f8602 0xa92690c3af137a 0x2dcc4284d238c4e) (w 0x349633c885d0d1a 0x2162693c3151955 0x336e66d86851a4a 0x349643586091405)) (q (w 0x206c31386211a41 0x15b442885b718ce 0x19e442e868f1056 0x336c41c8563108a) (w 0x15b6632868510b2 0x25f2632c2d7115d 0x12f4227497d8826 0x5ac1ae852a897b))) (q (q (w 0x348637f869b19b7 0x22ba694c5b71919 0x243a695c5930b22 0x17c1c34d2d8286) (w 0x34c60a188f69a5f 0xe54699c07314b1 0x21c416085471686 0x1ff42bd88eb148a)) (q (w 0x339c40d4d3584fe 0x1ba421c8a689a6f 0x794032817d070a 0x162c1ca806903c6) (w 0x100c19f8589075e 0x84c3644a6986d6 0x41452c823d053e 0x9fc3fe857b00e6)))))))) (q (q (q (q (q (q (q (w 0xc6418b83951a73 0x15640c788eb0586 0x161c53487c904fe 0x29dc1b584030b12) (w 0x33a41b5891d1036 0xcfc30085890402 0x217415a85850b0e 0x129427e4a698cfa)) (q (w 0x15ec5a186ff14ef 0xa1c4da4ce98ffa 0xd7452c869b021e 0x29540f249b5872e) (w 0x33a44da80690716 0xcfc3fe837506de 0x295628a8b790c4e 0x63c69dc06903c5))) (q (q (w 0x33ac52a8a33072a 0x161c19f86010806 0x211433e885d0b0a 0x38c0864a5594d2) (w 0x328617f8ca099d7 0x328445789e11751 0x2de461a8d35062e 0x1ff42bd85150c1e)) (q (w 0x2ea63138c9504fe 0x32860828cdf1a71 0xa7406982ff12e9 0x63c0ef8161047a) (w 0x1a40398ca10586 0x20e41d98357072e 0x1f2413f8c951752 0x100c3fe857b14aa)))) (q (q (q (w 0x16142c3833f0c02 0x29a4422867d10ba 0x20e402583a88767 0x7241ab81610a82) (w 0x65c0ab807d072e 0x29a442283b30f5e 0x1804201867d10ba 0xea62c28587067e)) (q (w 0x155c1d9c07d15c9 0x16242c3892d0f5e 0x25d62638bb6925b 0x1f2252ac18f13ad) (w 0x206c6738a6991a2 0x100c496884512ea 0x16142c3833f0c02 0xea43f0867d10ba))) (q (q (w 0x1a44415868710b2 0x234442e43a990a2 0x2b964ba8d36925b 0xe2c2958b8f0a4d) (w 0x33a435a89b500e6 0x189c3fe837506de 0x1ba235ac51516f2 0x1a6c05880b5012e)) (q (w 0x1d64674817d028e 0x1cc03c85c103b6 0x15240c7819d00d2 0x1ff435a8a33072a) (w 0x14545bc81bd067e 0x1ad63e48ae50fc2 0x22ba4dac2f516d9 0x183c32582851a06))))) (q (q (q (q (w 0x170c37f86fd09ea 0x2a2452288c510de 0x51c4da8343062a 0x1ad420284150eb2) (w 0x1f2457287e102ae 0x20e428a8b79125a 0x15ec2b4856f108a 0x17f4313833f0ffa)) (q (w 0x19f442e868710b2 0x32420abc6911056 0x29a442c46b581a6 0x20ac33e885d0d0e) (w 0xa72496c8510d22 0xc9466649b58502 0x2baa534c5430402 0xd5c3878ae595e2))) (q (q (w 0x7240b0820b0a7e 0x1f840cb8cc713d6 0x15ec2a1857514d2 0x19f442e85890b0a) (w 0x1ebc03e856d10a2 0x331407084628aeb 0x2392534c28b059a 0x182421885c716f2)) (q (w 0x3ac48e846306da 0xc5411f8a690fc2 0x12c2638c6710de 0x15d442285611072) (w 0x15ec0ab87af125a 0x1a1c42c83a90ffa 0x1a44415867d10ba 0x170432f415790a2)))) (q (q (q (w 0x1bc41af43a98992 0x11ec28845758d46 0x132c230485189ba 0x29a61b8892d8862) (w 0x106a578c2830d5d 0xde451947078e0e 0xefc28241998332 0x14125b6c40d072e)) (q (w 0x7162068359038a 0x189c323812913dd 0x20ac34488590b1e 0x4a43244b8f82ae) (w 0x275429d4ba98c8e 0x1f40c781cd02c2 0x16142c388451352 0x55c2b685e30b12))) (q (q (w 0x27565c788390f5e 0x27542a18aab199d 0x1ebc0ab856d0bc6 0x24524eacb8f1072) (w 0x48c46c4aab87c6 0x2ede06784550946 0x14fc0b08cb70391 0x24541cb836b06ae)) (q (w 0x161c650c84500fa 0x32de41c85890b0a 0x1b6c3888d0f099d 0x1ff42bd88d9090e) (w 0x65c58c4cc58f5e 0x1b1436f831b199b 0x5842bd8cc505ae 0x16546678aab0f5e)))))) (q (q (q (q (q (w 0x16dc4de8cab0bda 0x189c2f18cb70a86 0x15b4415868910b2 0x95c12a8b8f1072) (w 0x15b60ab87af13aa 0x27542b685eb1751 0x20ac34488590c4e 0x16f42f8456d82ae)) (q (w 0x332441c49d587be 0x2e3e0ab858f0bca 0x1ff42bd84a9115d 0x17cc16b83bb0606) (w 0x16f45c786470c92 0x189c437865f0b7e 0x1ebc0ab868910b2 0xa406b8174996f))) (q (q (w 0x1ae403e8113039a 0xc6a35cc7fd0efe 0x15ec36286df1536 0x2a6c11b89a89537) (w 0x291435c88d905ae 0x21642c78597171e 0x15b465b89d50d12 0x15b60ab87af1056)) (q (w 0xeec17d8303115d 0x17bc2f984870b7e 0x27542b686470c92 0x189c3fe857b196e) (w 0x55c415868910b2 0x183c22d89148adb 0xb742678d0f0e16 0x1bec36d88af0e22)))) (q (q (q (w 0x1ff42bd88d9090e 0x16542f5825704aa 0x179c32f8a450b1e 0x1a2442c86270ada) (w 0x25440ab87af1056 0x9643ac814d067e 0x15b42f38a45062a 0x55c415868910b2)) (q (w 0x17ac32f8aab0f5e 0x1a2442c86270bce 0x1ebc2b681571056 0xcfc52d886e8d73) (w 0xbd412c8759029a 0x1a2442c86270c92 0x22ba3acc7af02ae 0x27563fe857b05f6))) (q (q (w 0x27541df83bb037d 0x191c3248759090e 0x95412b86b9193a 0x1a2442c86270ada) (w 0x15b641581570f5e 0x1a6a35cc2370395 0x1f223acc6c9032a 0x197c4e9860717ea)) (q (w 0x140c25185e50ca6 0x1614100858b0a02 0x275642c814302ae 0x17c42db8cad1089) (w 0x2a6e0ab841302ae 0x2c843e482dd17e9 0xf0c32988af13a6 0x179c2f585050946))))) (q (q (q (q (w 0x132454d825504ae 0x162c0a189d50986 0x1ff42c2857b0402 0x21640ab87af0ada) (w 0x17b42db8ca093ab 0x55c2c485850b0e 0x26940b183ea9537 0x181c1408a5f0546)) (q (w 0x1f245fa8a9301ae 0x128c32982f513a6 0x8042c585010a06 0x55c3fe85850af6) (w 0x2fd24d2c8590286 0x12c32987c9184e 0x162c2828a9b0946 0x10e420985890b0a))) (q (q (w 0x50c4d284c71036 0x1ebc2b6885913aa 0x179c5c749a582ae 0x275631381570cbe) (w 0x2a6e0ab8b8f1919 0x1f8407e83b308f1 0x17ac4578a45062e 0x10e454d82550bce)) (q (w 0x130c26484c71036 0x165c2ca89d5097e 0xa940ab87fd0af6 0x1ebc2b689a50c4e) (w 0x138619b84e08767 0xecc2b6c67f10b9 0x121c32347af9056 0x50c3d749a58c52)))) (q (q (q (w 0x140c2528a5e93ab 0x337442e4a9b8a02 0x3a43514aab8766 0x275459d4b8f81ca) (w 0x2ad23d7c7af1556 0x161c2c587af097e 0x19221d9c3b310ba 0x20aa3d7c62b05f2)) (q (w 0x1b224eac8590d12 0x13745004aab8b7e 0x22ba650c0fd156b 0x162c2704cad841a) (w 0x18c1c244e18b0e 0xebc0d68cb505a2 0x32d6270885c875f 0xecc1d788451412))) (q (q (w 0x11640ab89d51056 0x1b6c5998838875f 0x6842ae86bb0aca 0x161c4de8bc9108a) (w 0x6f40ab87fd0af6 0x2f26302818f0766 0x21744e188751089 0x1441b584311792)) (q (w 0x119c231818f046e 0xebc3f080eb1866 0x8143c681fb062a 0x21bc65c478d8b12) (w 0xebe3c689d5075e 0x1e341d78c490fc1 0xd0c0708cf2875f 0x20e44f782f505a2))))))) (q (q (q (q (q (q (w 0x26f442281ad190a 0x55c1d9833f0b0e 0xc5467e885d0c4e 0x27541d7881b1056) (w 0x20ac4378cb48b0f 0x1d9a2c3c58713aa 0x31bc60386e912a2 0xc5419f843908f6)) (q (w 0x26f442284dd0296 0xebc40d882b0c4e 0x33f442e89d502ae 0xebc40d882b062a) (w 0x38461382c08ecf 0x16242c584391402 0x1f84422c4db0f1b 0x21bc422885c9793))) (q (q (w 0xebc40d89d51056 0xebe3b385870fc2 0x161e070818f1485 0xebc3b3c14311c1) (w 0x8442f643af82ae 0xbd449048458be2 0x309e1b9869a9243 0x217265ac3590721)) (q (w 0x24c265bc4c71996 0x32e60758049008e 0x331632984a3121d 0x1614100858b13a6) (w 0x275442c814302ae 0x332e07589849993 0xebc40d8cb70fc2 0x331265bc7c90286)))) (q (q (q (w 0x162c672827d17ea 0x32dc0a181570b0a 0x21644ea8cc90f92 0x20e40b088fe8b17) (w 0x2bcc61482af05ea 0x55c2c583b30516 0x275636286ba90b3 0xc5461e89210685)) (q (w 0x55c19f87fd0af6 0x682490c58b0c4e 0x291416285bf00a2 0x1b0c4908cf91956) (w 0x6f43fe857b0742 0x13340ab858b0766 0x2932490c3af0996 0x29361a182ad062a))) (q (q (w 0x215406d88a50dd1 0x1ba61d9828b10b2 0x189c49085951751 0x3ac09f81570b16) (w 0x20ac37487e10ada 0xbd42ca864890b3 0x189c0a58a4d1242 0x3ac0ab858b067e)) (q (w 0x3ac08680cf0ada 0x1f2442c86e90fc2 0xd0a374c81b1056 0x17b242cc3250626) (w 0x24862ca86470776 0x1974490899d1879 0x15ec31384cd0996 0x55c2c583af0ffa))))) (q (q (q (q (w 0x15b63f0856d1962 0x8140fd814b10b1 0x162c4158641067e 0x1ba42b686e90532) (w 0x2dfa0fdc82b1036 0x22bc2b6c35707be 0x229c2cb84870a7e 0x27bc324864b1072)) (q (w 0x24840a5834305ea 0xc5418c83170cba 0x16142bd82050402 0xebc19f87fd0b12) (w 0xecc2c5862702ae 0x12fc67387e10f1a 0x8060fd882b075e 0x1f82102cce703f5))) (q (q (w 0x33f418a82050f1a 0xebc25f820110ba 0x682100c1fb1056 0x259414f420593aa) (w 0x280219fc58b0c96 0xebc25f83b381fa 0xc0419f43af9056 0x10e41d787e104fe)) (q (w 0x20ac2c5862708f6 0x80610087c903f6 0x33f418a84e11791 0x20ac0fd820110ba) (w 0x806257890e83f7 0x162c0fd833f8286 0x63c162415782ae 0xebe301854a83f7)))) (q (q (q (w 0x2c2270c5b7137a 0x8fc2f8457b8bfa 0x1626077869a8b0b 0x152a2c5c19d13f9) (w 0x17ca374c237047e 0x3a4087478d842e 0xf7c2f847c980d6 0xde423247e187d2)) (q (w 0x27b23fecb8f0d46 0x121c592481b87ca 0x20e62ce86489057 0x7240e682310345) (w 0x217636f831c90b3 0x1f9a453c62b0c91 0x17b442749d59486 0x72459c81ca93fb))) (q (q (w 0x138451588c8949b 0x2ce60da855a9457 0xc7c191815b040d 0xc7e0ab82cd059e) (w 0x183a570c02315c1 0x21625bfc5830b02 0xf942f64ba98d76 0x18b41d04bc987ba)) (q (w 0x32de10881cc97eb 0x331613f816310ed 0x3312664c5ad0a7d 0x25c0334cc582d2) (w 0x18bc16b866280cf 0x15842e68a40999f 0x337e37d870a99bb 0x183a672c36d06e2)))))) (q (q (q (q (q (w 0x954364470b8e16 0xbe44da4ce784ae 0xaec12086c8936b 0x183a674c2850572) (w 0x191a679c2bf05c2 0xf042f94cfd8c0e 0x1e0a687ca5f0742 0x1a244194d358782)) (q (w 0x5740ad82ca9a6f 0x34f63398d369a73 0x34fe0b182fd0545 0x153a6a0c0ed0179) (w 0x330e0cb8cc30cba 0x32fe28c85cd197d 0x20c43ec8b1f0f81 0x195c2db870a9a87))) (q (q (w 0x1c2e37786b68caf 0x14e26a2c6730fa1 0x3b45434d478ac2 0x1f1465f87ca950f) (w 0x351a6a4c7c30fa2 0x22243e58d478a32 0x81a444c7c30f8a 0x55c448420782ae)) (q (w 0x23ee0ab88fa9123 0x24223a2c1570e89 0x55c478490982ae 0x24fe0ab893e91e3) (w 0x230245dc1571175 0x55c51f48c182ae 0xc260ab8308947f 0x4a198c1570661)))) (q (q (q (w 0x55c138401382ae 0x660ab801884e3 0x2cfa00ec1570039 0x55c59e4b3f82ae) (w 0x2f360ab8bcc967b 0x22a2456c1571159 0x55c48548a982ae 0x329e0ab8ca69217)) (q (w 0x33ca0abc1571265 0x2b4c42b4933850a 0x5d610a817499e7 0x17b42e582550be5) (w 0x2b563158ad49a97 0x1d026a6c2530685 0x3e41684d4f8026 0x29444ee864c9aa3))) (q (q (w 0x8ec11b8a4493bb 0x355661e8b0a9aa7 0x1c926abcd450f9d 0x6439e4d59803a) (w 0x314a6adc013003a 0x19f44164d5d8516 0x15a461d4d5f8cfe 0x27762c789dc9ac3)) (q (w 0x353e00e80191a9d 0x358e0bd85a90a75 0x7438f4d658ade 0x4dc09e4d678026) (w 0x35a637c8c40826f 0x30aa6b5c6070539 0x646ac4c2b8aca 0x35ac3254d598026))))) (q (q (q (q (w 0x35b61b984649ad7 0x35be0ae8159055d 0x30aa6b6c0ef1ad9 0x38444f4d7182fe) (w 0x35d604d80a89ae7 0x81a6bbc17f125d 0x3102199c333065e 0x310c4264d798a2a)) (q (w 0x35e635d8d789af7 0x356620e84231ab1 0x6826b3c0191acd 0x2cd45438d7d846e) (w 0x36060d682ca9aff 0x20c26c1c0bf0e81 0x1e5a6c2c7d91626 0x76a6c3c159163e))) (q (q (w 0x3e439f4d8980d2 0x16fc3304d8b81e6 0x310c4ef8c849b1b 0x36462df85ee9b1f) (w 0x364e0ae8c1f0f09 0x1bfa6cac69110c1 0xc546a64d978d7a 0xeee1dd83909b33)) (q (w 0x63c0d6854b1085 0x20226cdc5810afe 0x156a6cec0f901e6 0x367e2b5807780ee) (w 0x78a6d0c9df0ab1 0xfe4103826f197a 0x21e43fc824d13be 0xa4430c82d10ad6)))) (q (q (q (w 0x5ec4a64cbd859e 0x368e2e88558929b 0x369620e84230fe9 0x20226d3c0eb0219) (w 0xef41c84da980ae 0x14ec1e785b29b57 0x36be56d8d909b5b 0x198403985bf18f5)) (q (w 0xa340bb82069b63 0x21326d9c2ad0566 0x66c2a54db58cf2 0x16546684db78b76) (w 0x36e62ce8c7499a3 0x21226ddcc3718f5 0x17643374dbd8aba 0x36fe036810e8bb3))) (q (q (w 0xe826e0c5b50ab9 0x174c1c24dc3971e 0x4f4628866e9b8b 0x371e0d68d9e98a3) (w 0x21e2485c3331215 0x6b460f82d10cd6 0x1c926e5c56b1b93 0x2fba6e6c0f301f2)) (q (w 0x8dc5684bef8aca 0x3746263886a9b9f 0x5525d2c1451749 0x373a0aac8ad067a) (w 0x56c0ee433d85fe 0x67463e4dcf82b2 0x37061b58dc09ba7 0x5ca6eac1ad0ae5)))))))))) (q (q (q (q (q (w 0xe142af4dd79a0e 0xa446d182069bb3 0x376e19982d30c32 0x26da6eec4150729) (w 0x14f26efc0e906f2 0x59c6624de182c2 0x330e6618460998b 0x28aa6f1c05f0709)) (q (w 0x339a6f2c46301c2 0x379e42c81cd0d7a 0x1fb26f4c24b05a1 0x1842ad4deb9a7e) (w 0x230c45681e29bdb 0x37be2ea85589187 0x2534456815703b9 0x253628c8a0502fe))) (q (q (w 0xb2a6d0cda10ab5 0x6b43ca8df18666 0xc9469c47958516 0x81c0ab8dee9a73) (w 0x37060c78dc09bdf 0x184431b81eb040d 0x2efe2b08bbe9be7 0x34326fac06b0221)) (q (w 0x58c14e4d0d8b72 0x1be03781ca9bef 0x28404f824f1bb1 0x2a6601d8a989bb3) (w 0x1f4a67dc47b19f5 0x190444447d388fa 0x35061438d409113 0x24226d9cb511b65)))) (q (q (q (w 0xd3467249099ade 0x33462be8cd099cb 0x2532695c57d1a55 0x15fc686494d8aca) (w 0x35be1248dd89a1b 0x35fa4f5c19b13d5 0xd1c6874005800a 0x343e2198d40868f)) (q (w 0xd1a672c58119c9 0x1e4089434794e6 0x35fe10b85ee9a83 0x17626ecc1670541) (w 0x26ba2ecc4ef0672 0x26be28c85630ba6 0x16d416983150cc9 0x3842ad855d0c32))) (q (q (w 0x131c46f846306d6 0x37ee07c872c9bf3 0x57c3cd85cd0ab1 0xa446f74dfd82b6) (w 0x6b446082cb0c32 0x363e1268d8e9bff 0x3806089807d0f39 0xa82701c98d0f4d)) (q (w 0x3cc3a04e058506 0x38260a1898c9c0f 0x264a705c4c71a89 0x38243d94e0d8ce6) (w 0xf422b4e0f8d0a 0x384e0a0875c9c23 0x383c70ac689105d 0x265c5e54e0f8d0a))))) (q (q (q (w 0x265e0398405071a 0x385e0ae815b059d 0x263470688e10f61 0xa82706c4590d0e) (w 0x43a6f3cde70502 0x50c7064e1980fa 0x386e0d982069c1b 0x4f270ec16710b1)) (q (w 0x137e26f8e1f813a 0x27430e88870269 0x12ec29f8c8f0886 0x110e3278651096a) (w 0x193e2d583610a7d 0x26545f280df08a1 0x4d2443c6350876 0x221c647809d19c2))) (q (q (w 0x146424184430c9e 0x379c0b08169104a 0x150c3a98687105a 0x187c3e088290f4e) (w 0x380c0838141064a 0x1e9c3e4845901c2 0x44a221ce0f1c1a 0x110c09f8147134e)) (q (w 0x110e70687a71c32 0x221e10a820b0be5 0x1f62221c6890885 0x110e70684430d12) (w 0x150c6e58d931979 0xcbd835a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10847144930335655264275),(4,2150098844208105591415719610859524),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(23,62871669684270893737582734),(37,1026920227353051177),(51,7305658333200229924999),(55,26391030841351),(59,8560329705974331129990),(74,8523702366),(83,16979574896),(100,1491011),(101,14161494171),(149,311992929939435873002104389698),(155,8191336241416805433486),(167,131399223705680),(168,574474002033391384641664237702),(169,51682885427238),(170,824256049930616994),(171,1040433780048076967),(184,10773132750418941878293),(185,10773348923201055662084),(186,10773389486384832880644),(196,810742502202318980),(197,1026915284316102788),(198,1026919682362613892),(204,463926292795170823),(207,10846928735012546469894),(208,10847144907794660253702),(209,10847144912193109417990),(219,819750800968704134),(220,1035923583082487942),(221,1035927981531652230),(223,5369266217),(224,2029367050631890780169),(225,8456732784),(226,454917444944371744),(245,8892375605650314944687),(246,56631627014151),(249,1806001728584532012),(253,91813382119446),(256,68727060832288),(258,262474118076930293647676858374),(259,102266259734690),(263,120960709066900),(272,1121523314164293729),(284,30239925592079),(286,30240126828564),(290,1144046262788145329),(302,572024229395554336),(312,102266460979345),(324,14905230450026009223186),(331,837769598330101906),(338,68727664902241),(356,508963389251969065),(365,981902380337037398),(373,563017029805056045),(375,124258908332187),(377,9224227824150620029075),(388,1139514621721690274),(392,7181475876),(399,100617260728470),(408,9408924972107942928520),(409,105015642783906),(414,38085775481295445602770983),(415,8389533793),(418,80273342496835),(419,123314603001751481291939888),(420,69826572509251),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(431,1459221259950268420),(436,125358017388676),(445,12027736550504854511622),(450,117661570228358),(451,126457663250566),(463,140202094854230),(464,15053020595190753755202),(466,923326993851793540),(468,572024229798355023),(469,932334193106534532),(471,67627347927078),(472,986377388634980484),(473,123709958054071),(474,119860593524899),(477,51132458647620),(486,118761350340756),(499,38387453479846891496267846),(501,1842030525603495980),(502,69826572378191),(517,68726255132717),(532,1080987069898653895),(533,131956429430928),(534,125358822563987),(539,1751949738842415122),(544,69823657410009289765077124),(545,76473081297127646855348244),(567,14966907031),(583,9298167939327409668244),(584,4685896383670841393178),(589,628941247698974383220416757902),(590,120411020026004),(591,139105066508434),(606,76170591758970140002713796),(623,8301967182756507205777),(624,572019281996005414),(632,1017933926738911410),(651,213861857525859),(653,563012082607030308),(663,100617462030469),(681,16712007895),(694,13221224527),(698,30225949706249592599789572),(701,72846377607241261506478216),(706,508950742586228783),(707,12281241623),(708,119989097627488584571437060),(709,56630687752199),(719,13429734148748914294828),(720,13429788193594314162220),(721,13429788191944442740780),(729,1135039063399170220),(738,13503584177088541540430),(739,13503521126143398363182),(740,13503584177088541343790),(741,13503584176538181550126),(748,140204511453359),(749,1144046262788341934),(750,1080995317645164718),(751,1144046262788145326),(752,1144045712428351662),(767,71335183677961894102401192),(792,15053110685878018850874),(798,68725651243059),(799,1144052860663316666),(807,1139536614974398628),(811,1000293939306824141793743487026),(812,4685909891720273322016),(813,4685914399718014181426),(819,1148549311787319474),(820,138555311210687),(837,100617059352726),(842,1751936540138848260),(843,103366375375008),(844,1769950938648330244),(845,1787965337157812228),(846,1117020816129425449),(847,1751958533056086060),(848,1823994134176776196),(849,1842008532686258180),(850,99516138307731),(852,563009333827764284),(854,3252503),(855,25994340335139282386731012),(856,53331616120840),(858,2150158270771006118239077111218180),(860,283753167957860360),(862,3252519),(863,3285287),(865,3350823),(866,1769972931565568044),(867,14646976032994075500562),(868,1783483730447679532),(869,14352044320389790793794),(870,1819512527466643500),(871,120960776331412),(875,1085494518219399313),(876,3350833),(877,14499618272979467206722),(878,14794766178158820032578),(883,3350847),(884,56631426015279),(886,3252549),(887,3318085),(889,3187015),(891,3252551),(892,56631425687559),(893,14942340130748496445506),(894,1787978535861379090),(895,14610298737421724516418),(896,1801489334743490578),(897,218259904036963),(898,216060880781411),(899,2271892347914856037619194541916176),(901,2662693),(902,108312969494662),(903,6510116881),(907,3318111),(908,69822476669742844266422359),(909,3285359),(910,80273342496875),(911,756685010740740136),(912,1026900988382969956),(914,1134987379439861884),(918,1143994578694602878),(921,1080944183911415920),(922,963850593599782998),(925,819735405523927094),(926,1035908187637710950),(927,1008886589873487968),(928,810728206269186100),(929,139103322169492),(930,1040435979809554582),(934,69827377520690),(935,54429382639636),(940,17613609726801645310645872814238875652),(945,8117535747723531919430),(947,7584096350),(949,138554573168781),(951,136904097587350),(952,486444288650321940),(954,1031448572636463213),(955,1040449722765156487),(957,1085494515534733448),(959,15053034108739421585474),(961,307042076661112988414421516332),(963,138553499295951),(964,68726255394893),(966,508950742452011053),(967,454893802491289620),(970,9335092933428417732770),(972,463926291520200745),(977,486444289657053225),(983,68726724976693),(990,454900949786730537),(996,47831507435527),(1001,1121522765952377038),(1002,136904567357609),(1008,62128782958640),(1014,2150098844208105591415721020260358),(1016,8412530547011919970441),(1017,4026982453),(1018,1117012568181407864),(1020,8560329705973257527465),(1021,132505513459798),(1022,123616465476733269268643844),(1023,222655533981702),(1024,30239321489415),(1026,1035926876180766772),(1028,1116972980930379896),(1030,14647138180723541983236),(1032,8855473082259450224692),(1037,572025878461669447),(1045,2150170654704944627616123445100548),(1052,563017030409093165),(1058,62129789599789),(1064,1013430876867526816),(1066,99517749076101),(1068,88859811120683203371794438),(1070,1765480327390117934),(1077,56631157776466),(1078,104465887043734),(1079,69827377741886),(1080,69825297276990),(1081,1135039063399170237),(1082,56631157776406),(1083,1416241616446957777358985134688689933623803908),(1084,1071984270166614182),(1085,572024230469492798),(1086,2147663889),(1087,67624126308374),(1088,423386197889835030),(1089,34088551882774),(1090,4026966066),(1091,62127776047141),(1092,76471790025011701868167220),(1093,138555176222816),(1094,16711123040),(1095,138549270642784),(1096,12819202210),(1097,60480052568134),(1098,136350247354464),(1099,16711139452),(1100,12950091770787864870978),(1101,8456732792),(1102,140200014823574),(1103,140200014921878),(1104,1013428677844287511),(1105,572017632124526614),(1106,12282306695),(1107,68726724984891),(1108,981897982156251301),(1109,8117513229724589768740),(1110,102266461036706),(1111,262470492037476332793191841836),(1112,968374537145360519),(1113,12617949331),(1114,896315842521899142),(1115,104465886789779),(1116,55529901023268),(1117,105015844151461),(1118,8781695141206178586793),(1119,855784546259771542),(1120,1148522920622260386),(1121,1044937379474096264),(1122,69825498669118),(1123,9335052421375286984858),(1124,572019281996005438),(1125,8560329678483520290951),(1126,1144045712428294318),(1127,901258132033129809413424119852),(1128,69827377766453),(1129,563012082607030332),(1130,32989040254996),(1131,122060287959190),(1132,69827377725500),(1133,8781695141208258961583),(1134,454896551270432809),(1135,572010484829143110),(1136,62128917299232),(1137,572019281593294880),(1138,13540387581146570522690),(1139,2271904730338006202848682145497134),(1140,13221101638),(1141,34088551882790),(1142,310770916827136005),(1143,2150190453584585897409895756611588),(1144,76171182117838041390874820),(1145,454892702778163205),(1146,7748515297856420847648),(1147,68725986951200),(1148,91812912316438),(1149,76171182117838041390874757),(1150,32989040255012),(1151,563012082606768164),(1152,12282380454),(1153,8560081976655388745861),(1154,1148555359906676919),(1155,56627600588807),(1156,100617461874836),(1157,824253301151514774),(1158,626461136084909589234153734276),(1159,62128917282848),(1160,1148555905367113890),(1161,62128917102633),(1162,5369282601),(1163,109408991060009),(1164,5839044627),(1165,30240126844950),(1166,572010484829044791),(1167,72542264363739312596639814),(1168,563017031214809165),(1169,10133700616),(1170,6912925715),(1171,4698177577),(1172,10133700628),(1173,563017029805252677),(1174,69825095983174),(1175,103366375415972),(1176,391851654179504150),(1177,441397847418920998),(1178,1044961022798503973),(1179,1148542163887808659),(1180,7584096323),(1181,495452588020785190),(1182,13221101609),(1183,103915996954786),(1184,9194176532),(1185,103366375415941),(1186,92370050818182),(1187,99517749108884),(1188,1135029716073300092),(1189,11275468809),(1190,9335092958717185171618),(1191,69825297104947),(1192,104465417109565),(1193,6510329948),(1194,47834259308599),(1195,60151070112832410555760727),(1196,30238717313031),(1197,104466222547089),(1198,9999482902),(1199,1148548762098712766),(1200,29139205685253),(1201,2147647493),(1202,118761349423125),(1203,47832447205414),(1204,47833453879334),(1205,1044961022799282309),(1206,67103426624814251081089166),(1207,594278926303732231058777817224),(1208,2751725590),(1209,454892702174330888),(1210,6752080356856761688151),(1211,563000534983155732),(1212,98410317651988),(1213,136901412503606),(1214,572019281593335895),(1215,68723168157716),(1216,8389042226),(1217,8389058613),(1218,3557031958),(1219,139654687866992),(1220,572010485164728352),(1221,6510329873),(1222,2751725588),(1223,8117513256110117003314),(1224,55528894308390),(1225,9371909852130196578344),(1226,137454121574547),(1227,2576128492272010149857897312960521),(1228,999887088206897294),(1229,563017031214735452),(1230,563017031214342189),(1231,311992929939422362203222278210),(1232,116010624778388),(1233,572025878663061584),(1234,68726725271643),(1235,1008885487810977801),(1236,3221561382),(1237,1044961022799618212),(1238,68010194893611054185111712),(1239,1148554809681158351),(1240,1044961022799282285),(1241,118761685811348),(1242,68723436593188),(1243,495452589698629654),(1244,62127104729096),(1245,7674696811210752532616),(1246,572024230469492830),(1247,1044962122512515238),(1248,1121523316177813670),(1249,631419243840446821342454792354),(1250,8302007728900404797638),(1251,123709488136340),(1252,1013430327178879174),(1253,8486358058452854882472),(1254,118761685827734),(1255,9150553435095270719608),(1256,549710667369995814319500083332),(1257,103915996954748),(1258,1134998375629815862),(1259,60480052568102),(1260,1026924081684324520),(1261,109413689344135),(1262,6678387956154769383516),(1263,1144046262788087982),(1264,314470321470415540720478142508),(1265,56630419439654),(1266,33539064520742),(1267,495452588557656105),(1268,572019281996062758),(1269,56628540219439),(1270,69827377872990),(1271,563017031214735420),(1272,1071983720075149383),(1273,128106796458149),(1274,136904701681880),(1275,7583858705),(1276,8781505959783715618961),(1277,127005875388591),(1278,1080924390957080656),(1279,140200014921894),(1280,123709958054038),(1281,60480052543575),(1282,125906632220841),(1283,1044962122310688903),(1284,572025879736934494),(1285,60480052568151),(1286,124807187701924),(1287,13221101576),(1288,124806717800596),(1289,130303671771268),(1290,69827377856604),(1291,1085494519158849702),(1292,43985028849681),(1293,1040432131183132807),(1294,60480052453414),(1295,8191210148874247389329),(1296,936845489248206983),(1297,1031423832416747653),(1298,100617462079638),(1299,9408852906269715611798),(1300,100616455241791),(1301,6752183940748373975134),(1302,572019282331623472),(1303,999899734335553686),(1304,62129655119889),(1305,56631627399206),(1306,56631627538470),(1307,47832446959624),(1308,140200014946454),(1309,104465887043719),(1310,1139534415280095380),(1311,139100905914530),(1312,1071984270167023814),(1313,12282282134),(1314,69827377872958),(1315,125355601207437),(1316,62125158727697),(1317,4612194980714644938793),(1318,88255274414892394825711620),(1319,103366241173637),(1320,563009333827960868),(1321,62128917086216),(1322,91816603738213),(1323,2271899778577775274351287710793772),(1324,1787965339640979460),(1325,103365905481791),(1326,4685981958111746252841),(1327,123314603042287727034376258),(1328,10133774368),(1329,1139540462862303411),(1330,508967237811044429),(1331,139102583242838),(1332,69825901322327),(1333,2147549189),(1334,563012082741321796),(1335,495452590638030889),(1336,15053047628335000698926),(1337,7584178224),(1338,1026940575633997924),(1339,563003286044237904),(1340,968371786755506323),(1341,9999556640),(1342,56826191981866681509355541),(1343,1148557008368713906),(1344,138553766846531),(1345,16912310332),(1346,12282380438),(1347,47832917008403),(1348,4161200147),(1349,14429905074),(1350,14429905077),(1351,1117010917235556406),(1352,4501496501875354673202),(1353,69825498669088),(1354,12818825270),(1355,45633893752854),(1356,13221855373),(1357,1010196855158174857030877593632),(1358,122060220711062),(1359,125358017388709),(1360,3691249683),(1361,463924642386993193),(1362,463926291654434857),(1363,3221561380),(1364,824256599484973119),(1365,119688342123810798424244268),(1366,990910679371653253),(1367,1117015317564457080),(1368,10846928735012546469897),(1369,572019281996062790),(1370,15101255830),(1371,69822679752751),(1372,247725470047715335),(1373,1144034165945630846),(1374,130299712094288),(1375,51682885648403),(1376,7584178256),(1377,1342316552),(1378,572025879736918076),(1379,115461875015701),(1380,508963389318750249),(1381,1117010915222388856),(1382,4686036006804967432272),(1383,623996742056093830621481533600),(1384,4649056922774018572332),(1385,8389484636),(1386,563003834994483255),(1387,68725651243067),(1388,8389361723),(1389,69827176046639),(1390,69825296998447),(1391,9999482888),(1392,22542538678277),(1393,122060220317767),(1394,2576143350271125651360332959236112),(1395,123314344747334449559617602),(1396,11252991316006586122306),(1397,33853833920188962826453008),(1398,486444287844851717),(1399,9297974246605583335548),(1400,212945636025596127444004290564),(1401,103366375415956),(1402,999917878962077719),(1403,90712930852872),(1404,91811972677640),(1405,9298127387684947132540),(1406,548905),(1407,8191322758106854899847),(1408,972895727079120967),(1409,30239858483222),(1410,139654150996064),(1411,55530034888709),(1412,8302034753247350751377),(1413,311992929976338370547801489474),(1414,56630687973398),(1415,59380540940324),(1416,56631426277455),(1417,139100503318676),(1418,819752446477123600),(1419,59380540940356),(1420,2751774756),(1421,1144011620587798544),(1422,119687567288490562035482690),(1423,139100503318692),(1424,69826370846779),(1425,56631627382820),(1426,262470492037476332790708486148),(1427,999919528296767638),(1428,9335169515515287289976),(1429,563017029805285453),(1430,999917878961037335),(1431,76776087835070967634632872),(1432,1026939476390346884),(1433,62129185644621),(1434,47832447107091),(1435,13221019656),(1436,8560329705973257527431),(1437,68725987065888),(1438,1026940575633998021),(1439,8412697201091672653972),(1440,122408425186410819356295234),(1441,119688342092277903713206338),(1442,53332622827552),(1443,136903963369620),(1444,140202162446514),(1445,122602056712224),(1446,122603130593312),(1447,9408965499558397796542),(1448,12617949347),(1449,138000857333908),(1450,14462706768234515324934),(1451,999917328870326343),(1452,999917328869679127),(1453,4501446951832817950743),(1454,9372026922630764019744),(1455,972895731106570438),(1456,70126220951332925597876358),(1457,1144052860663341242),(1458,9371914346387263750270),(1459,7674638264415596716172),(1460,906210194015744717419274641447),(1461,8154348193072454975652),(1462,53331481591816),(1463,8389402641),(1464,563017031214735457),(1465,572025879736918113),(1466,53331616104480),(1467,2147663879),(1468,68726255534157),(1469,999917878962176071),(1470,655427),(1471,7181320242),(1472,463924644199129120),(1473,2990405),(1474,17614360195764928077450771906454241284),(1475,56631426162767),(1476,98414478770258),(1477,14462814868921438027822),(1478,7674638256168252850309),(1479,1842020080779714564),(1480,68727060832350),(1481,68725651431484),(1482,8389402718),(1483,100616454529047),(1484,104465885880343),(1485,66800826099900788803485832),(1486,563012083211083824),(1487,563012082606833724),(1488,119859452272786),(1489,122602056810576),(1490,62128917282833),(1491,8486475169637499846790),(1492,118478493701241618152095750),(1493,62129319985231),(1494,9335097462319832539309),(1495,8412530547011919970436),(1496,9335178527112722612397),(1497,120960977502356),(1498,56631157776422),(1499,7748515286312353538069),(1500,8892375604550803300525),(1501,572025879736918108),(1502,9187550532977523703905),(1503,1085497268072390820),(1504,1121526065091354820),(1505,824251100920053800),(1506,9187519006128649724039),(1507,118210252169382),(1508,62129655373895),(1509,262471701406067351385574752260),(1510,855787295776981137),(1511,76773541869103828330864680),(1512,8191210153272293900423),(1513,7583875089),(1514,972895730301067399),(1515,140200014946439),(1516,563003285842878496),(1517,68726725287996),(1518,5839020087),(1519,136904701575337),(1520,1126026915805282482),(1521,563012082741321764),(1522,120960776290437),(1523,6510313552),(1524,887312492832915590),(1525,6509994006),(1526,8117513251720191443078),(1527,8523427186985137373320),(1528,13503584177088541343783),(1529,116011228913814),(1530,123315119627687931564097602),(1531,1031427680908943508),(1532,5839020054),(1533,1139534415280095428),(1534,548872),(1535,574474002033395901436303573126),(1536,972895731106570390),(1537,131398552535110),(1538,122060287959238),(1539,999917878962176135),(1540,8191327264457945694343),(1541,999917878962151559),(1542,136904097587335),(1543,72846340682231216505757705),(1544,1040453574143393927),(1545,9335137996365948010660),(1546,972895731106242695),(1547,71637304344289428509073540),(1548,6308945987),(1549,47832917008434),(1550,47832447057928),(1551,1040432131183288470),(1552,1062975421308764293),(1553,8191322758109539254407),(1554,81001608947363808570089476),(1555,14647106646730057334788),(1556,1031424932129874068),(1557,1040457421158686884),(1558,12282282007),(1559,8560320698775277699221),(1560,936845489248239752),(1561,423386197419933718),(1562,53332421533776),(1563,62127776063527),(1564,139103322169540),(1565,9408924972660920205478),(1566,2576128490155799620174094440783916),(1567,423386199232012307),(1568,88859848212345678522023942),(1569,1040457421293019305),(1570,563017031214538822),(1571,436900846270726167),(1572,51682885484599),(1573,8560068465856640852101),(1574,8449626711987856973988),(1575,563000534513369133),(1576,631424986754742959875395158166),(1577,1148544910854865065),(1578,563012082607079460),(1579,59928753053766),(1580,563003835598651442),(1581,2515298598550835422096582739853378),(1582,262470492332655769768214151186),(1583,1801492083522560018),(1584,77077802650529023699435670),(1585,1004372544080191591),(1586,2150158270771006118244577354039340),(1587,572025879535558743),(1588,140202833797270),(1589,999917878961823879),(1590,999917878961578119),(1591,1040455223477985427),(1592,69826371084375),(1593,572017629976780822),(1594,2576128491667288936085707345477676),(1595,124809335308436),(1596,53332622811168),(1597,252559716987521837668862312452),(1598,262463237744553761983627837444),(1599,14905212431228647825414),(1600,56631425810439),(1601,8781695141205171814550),(1602,1071983720276615337),(1603,1319590975911280644),(1604,2028404386586195586886435954900998),(1605,262460819745340580137078677510),(1606,62129789739056),(1607,1008926177124515936),(1608,262470492037476332790507159556),(1609,495452587550883862),(1610,572013781216305199),(1611,454892702778335252),(1612,1044931881915957381),(1613,8707908163811694452869),(1614,572024230469533775),(1615,69824827506767),(1616,15101255863),(1617,8560329705974398263431),(1618,119687567288493311217205314),(1619,77078245444448234050519202),(1620,990907379897245829),(1621,572025879736934462),(1622,2150158270771006118243477641109550),(1623,572025879736885335),(1624,47832917008437),(1625,454892702644117512),(1626,55530706542662),(1627,490917101146767368),(1628,47832446869511),(1629,572025878663061566),(1630,9187518997881305768086),(1631,1148550411634647206),(1632,47832447131668),(1633,314467903028444469007130992681),(1634,21103644531929143198848045331077283846),(1635,463901001410486280),(1636,9335083949869669654692),(1637,47832447229984),(1638,56628540153892),(1639,69825297096763),(1640,309519165997544756919495245870),(1641,463901001746030614),(1642,463922444504588329),(1643,4685972946511357853718),(1644,7342691439533838475398),(1645,55531914207237),(1646,1148550411634647238),(1647,262474119626695511910847709250),(1649,1071984270166507591),(1650,3689794720588882346055),(1651,14610330271413866733609),(1652,8032106581893267862889342724923406),(1653,30238717411347),(1654,572008833883758630),(1655,180241),(1656,20771439051508284711458845205685714988),(1657,16912310364),(1658,851250156950921317),(1659,391851654649405462),(1660,47833453936695),(1661,139103322169477),(1662,68726725247027),(1663,104465887043750),(1664,51683154124870),(1665,55531914371117),(1666,2150190453584401461496005454520324),(1667,1319612968828518444),(1668,98412129607718),(1669,126457663250599),(1670,279808000370424893023302664236),(1671,391843405895991315),(1672,4612194981816908029993),(1673,69827377856572),(1674,572019281995948087),(1675,2089330846582459044890558647549956),(1676,4026966052),(1677,6509723656),(1678,572019281996062807),(1679,563012082606710825),(1680,17614319710183555543598510614759227398),(1681,69827377856609),(1682,60480052510807),(1683,860257356205662311),(1684,572019281996030000),(1685,279807395833728110513388732462),(1686,7584096348),(1687,126457663250575),(1688,8389402704),(1689,1787965339640979465),(1690,307042076661112988413951754284),(1691,139654956302432),(1692,1499299),(1693,1044931881915957257),(1694,16979574880),(1695,29140078370836),(1696,2147647505),(1697,8264880003536931700788),(1698,139100301541428),(1699,1085497268072390852),(1700,54407786769205916978675764),(1701,906210194089666827543739220009),(1702,104466222415921),(1703,981897982156111924),(1704,104465886920839),(1705,69827377356839),(1706,17614218290707897049534109230584750124),(1707,98964503232564),(1708,9298172442926566744188),(1709,1035947774888738918),(1710,1148544910854889641),(1711,17113677920),(1712,9408924972108949561510),(1713,8892375604550803234985),(1714,1085493419445690537),(1715,981897982156013608),(1716,88859848212345678522023959),(1717,563000534983155748),(1718,47834259185671),(1719,1040455773099253903),(1720,1040457421158785193),(1721,140200014921751),(1722,6494042131851214160008),(1723,1031427681043259561),(1724,118478530806414892184436742),(1725,76775239046128054444212326),(1726,10847144917140509089798),(1727,508967235126427693),(1728,1040435979809603753),(1729,6641507992001781465140),(1730,8264956577926615924790),(1731,100617461981308),(1732,792726454291169289),(1733,1008906931979452512),(1734,572024230469156911),(1735,628946084324734182053226406057),(1736,572019282331172911),(1738,138553565610096),(1739,10884056434532395089986),(1740,103364830945329),(1741,100616656707691),(1742,1116993323036344440),(1743,75264155684703894810968198),(1744,76775645027646455489609894),(1745,8892375605650314879142),(1746,9150598490336890331256),(1747,47832447057940),(1748,9150337241971252297848),(1749,59928551669828),(1750,623994323909329235073576566948),(1751,572024230469533743),(1752,172883715414937304336672659187074489982982),(1753,846776247426293908),(1754,136904633729126),(1755,508963389318815791),(1756,172884213794315999365151217887529065201710),(1757,2292164849161604518157858751168516),(1758,74962182511230070920511590),(1759,1476558855),(1760,1044962114592628775),(1761,262470492369526738817313333252),(1762,9408915964910768808070),(1763,75264155684703895750516870),(1764,9408884439711296594070),(1765,9408961000904961892502),(1766,1135007721545826428),(1767,127555161366691),(1768,572013784035156050),(1769,17614360195764928077432756408097587204),(1770,74962256302726459201757351),(1771,262473513614020486333089488900),(1772,238718270792957957),(1773,596757225156310956348273868950),(1774,53331011706888),(1775,60480052453383),(1776,1044961022799544357),(1777,117661570228367),(1778,55313042229327396019560530),(1779,18777495628436014250153125898862264326),(1780,1076464776828543126),(1781,262463237818372264576912883718),(1782,8560329705973257265287),(1783,631419546256495266526410383522),(1784,824256599887757474),(1785,626473528865958842727098843298),(1786,22542136033287),(1787,270245118056177705),(1788,574474000446755190729370951762),(1789,9371770231199187894398),(1790,1085495069048594558),(1791,77077581330114941900103842),(1792,810740295393345556),(1794,29139474219027),(1795,6752319061932744146996),(1796,6509895700),(1797,9334863202562649808948),(1800,990910678431998085),(1801,136349106503713),(1802,139104864895072),(1803,12282257558),(1804,2751643668),(1805,8523233532201361793186),(1806,727939572700690847966047551493),(1807,8191286718314249896081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ac6e380630ff1 0x2ca625a8b2899c3 0x542121c243040d 0x103c2f64151835a) (w 0x14640c0896a9b27 0x157443c89569b8f 0x21c432f83150b6a 0x255e2638df90c0a)) (q (w 0x1fe26fcca0702a1 0x3212701c35506a2 0x10c42484d8f9b1e 0x16446c944918996) (w 0x1b32706cc710742 0x22e2707c2f705fa 0x5be0b788f306ba 0x10c445ccb330dfd))) (q (q (w 0xda2406c463101a 0xbd434b4b33878e 0x5540ed81610546 0x434087813f00d2) (w 0x1c62616c1ad185a 0x1f0433987d1064a 0x34e40d68689185a 0x50c08644438886)) (q (w 0x30b633987e88e33 0x388634481430fb1 0x44c2818c79132d 0x1f6461684c71c42) (w 0x110c06487df0d12 0x3886140829e8887 0xc542af86190595 0x228c438836b0b6a)))) (q (q (q (w 0x1182711c46308ce 0x199443885b513e2 0x2a1c6d88a3693e3 0x32467c8373058a) (w 0x36c6075887f056a 0x31cc2da8ce319f1 0x7ee07581fb01d6 0x338e6d887cb0ad2)) (q (w 0x1cc63d81211a1d 0x43446a823700da 0x9fc65882c3146e 0x36c607582b50192) (w 0x338e2a181bd19c6 0x118c712c43318f5 0x1a243e08e0b1866 0x1b40398ce30632))) (q (q (w 0x3ac15a80c9146e 0x150c22181bd1b62 0x110c2a18db11a8a 0x37044514ce3837a) (w 0x38a648e8c331c4f 0x9fc11e81c11b61 0x33043ce41c181d6 0x150c6718a370382)) (q (w 0xc6471241c18886 0x3246248c3308c6 0x38a2221c0eb056a 0x119a624c4c701d6) (w 0x175c2af4ce380a2 0x6400e834e9c4b 0x38a61b38361076a 0x38ae2b481ad12ad))))) (q (q (q (q (w 0x2fe2716c0f31c05 0xb425fecbfd020a 0x1a645d44e2f80c6 0x38ce06b81c09c63) (w 0xe4a71ac6eb06bd 0x3a46fa4e378772 0x38e634487c09beb 0x23843e04e3b9c16)) (q (w 0x38e271dce3b0d12 0x38cc3e58e3b0286 0x1a2471587c09c77 0x3a42028b249c57) (w 0x31e42818a9312e2 0x1eec3e380d50286 0x1f047058e2b0f3a 0x38cc3dc8e3b0d12))) (q (q (w 0x14448e4e0b8382 0x131c0758c330886 0x30cc67184429c57 0x8c529444381d6) (w 0x6f42a18e2b0056 0x1a1c3e586890f82 0x38ae0a1897099c7 0x338c3ce8e3901d6)) (q (w 0x7060e08e0b1c66 0x23e2471c14311c5 0xf7459248f984fe 0x38cc0e08d4499c7) (w 0x12d425d8d4e8383 0xec01a80aa9a8b 0x38e621884629c17 0x16645554e3b8996)))) (q (q (q (w 0x339c20785f30be2 0x10cc61f4aab8dfe 0x140c5498b1c987f 0xc5c5554b1d98f2) (w 0xc640c888ea9c7b 0x390604b80aa9c7f 0x2ae2721c0cb089d 0x12445554ab981de)) (q (w 0x29c61f58a709c8b 0x2372723c5a5177d 0xbf45684e4984fe 0x157c1fb83849c97) (w 0x393600b815b02be 0x50c727c0d71319 0x394e30d82ca9ca3 0x22fa72ac60908c1))) (q (q (w 0x50c66587e91252 0xc3c51f889101ae 0x50c6d3430f8f36 0x32d62068cb49253) (w 0x22ae21786091155 0xaaa665c3151101 0x2dac29f4e5782ee 0x396603c875c96d7)) (q (w 0x28d272dc0df08a9 0x397e1658e5d831e 0x3772730c23115d5 0xd5c3d14e6380f2) (w 0x257609f895c8f47 0x399625a84bb191d 0x5640ae830d0555 0x39a61428c7c9ccf)))))) (q (q (q (q (q (w 0x65c735c37112d1 0x2eac2188c909cdb 0x37a737cb0d124a 0x278c6614e71817e) (w 0x21c24f1c19706e2 0x21ac0c780e11452 0x28a62638bb510ea 0x4425dac23b115d)) (q (w 0x12b42824cc38286 0xba73ac40d1ce7 0x128c4a94e77813a 0x2bc113802e9cf3) (w 0x39f613482069cf7 0xc6a73fc4130bd9 0xb8646489bd05c2 0x37964de86051bc9))) (q (q (w 0x3a064de860510d5 0xb2a741c58d0a71 0x65c2704e85836a 0x2d465a887689d0f) (w 0x442744c1971925 0x269e09f8147134e 0x63c66bccd702a5 0x3a362db8e889d17)) (q (w 0x2f2a747c0cf1981 0xb324cbc99714d6 0x39ca748c27d01c2 0x19644cb4e738822) (w 0x50c5498c790a06 0x2e3a32cc1c3098e 0x213c32c499780e2 0x1c60388a6a8cb3)))) (q (q (q (w 0x444068806b0d45 0xe840388b8f021a 0x216c0a18e7300d7 0x19040e18673101e) (w 0x131c26284c11d27 0x3a5e04a885a9d2b 0x119274cc0cf0ee1 0x8dc1704e9b8866)) (q (w 0x2382170c4e11192 0x1ec422c86731326 0x8fc2e34e9d8d0e 0x18144388e9f8cbe) (w 0x14042538e9290e3 0x3a4c04a806a9d27 0x140c32c84a70812 0x3a543208c190a02))) (q (q (w 0x70a32cce9d0d0e 0x196463c84c71ce6 0x14642bb46598c82 0x16340b0853f0a82) (w 0x28642f981cd06ae 0x1baa03dc25900f6 0x50c32c4a198d2a 0x3a4e34387b08cb3)) (q (w 0xdc43048d6908cd 0x61429f4e9590d6 0x3a7613a81da830b 0x140c28084a714bd) (w 0x1af41d486fe9d43 0x21ac74a86050862 0xdb44064ea3812a 0x35ee6bd87e89d4b))))) (q (q (q (q (w 0x210a076c0ed0b11 0x27f22c4c57f1416 0x2e2a4fec57d0afe 0x282c51a86db0476) (w 0x9c1af45898b12 0x3292505c3950722 0x3a6a51aca0b0dda 0xd64652869b01da)) (q (w 0xdc42c5839106ba 0x3a6e308855e9717 0x3a9e06c80d30d45 0x3294281838d08cd) (w 0x34434d8ea99cea 0x10c46714eab8046 0x119c231850318f2 0x216c7554ce39d2e))) (q (q (w 0x32e40118ce3098e 0x324075810d0222 0x338e0a18673056a 0x3aae304845b0a91) (w 0x6f43208ea30385 0x31e460c8ce30cb2 0x1b7c63886da9d5b 0xd0a170c2e10b6e)) (q (w 0x1d8413a8147061e 0x102420c82e1152a 0x3a5c2818c791d5a 0x19cc67186591832) (w 0x6f463c8ea285c3 0x1f443dd8ce30cb2 0x211a170c67305c2 0xb84343830f91c2)))) (q (q (q (w 0x67c4eb42e18382 0x943a78d688813 0x434089845f171e 0x32941d086bd01ae) (w 0x216c73984c1098a 0x19cc05384c7101e 0x19640de86411aae 0x29e17084c719c6)) (q (w 0x131c05386731099 0x153a053c1c105c2 0x238475642e186d6 0x229406d872c8833) (w 0x19cc3f4852f1626 0x355e0798dfa8e9f 0x196420c84c70e9d 0x14b220cc0a719c6))) (q (q (w 0x1f8a3a7c025004e 0x338c28186870826 0x37ec2638c2c9bf7 0x229439e4c2d99c6) (w 0x10642978b1301b6 0x361c3ca8659014e 0x30b405386590c82 0xdc449340a78286)) (q (w 0x26dc5cc854e8833 0x278c3ec8659864a 0x16dc1b887a70f82 0x2f424f1c0a71a7a) (w 0x26346c5873f027e 0xc9406780dd01b6 0x278c4f387d91b0a 0x34f474085b7097e))))))) (q (q (q (q (q (q (w 0x29c1b887a70c82 0x1a1c0538827105a 0x2e6625f8e8093c7 0x1db24f1c68913c5) (w 0x399c3b4476d9a72 0xdc45598d3c97a3 0x1a240538825105a 0x35c72588d4985b)) (q (w 0x32c405388290caa 0x30b63438c2c99c7 0x28b254bca971619 0x1cc5834d878416) (w 0x3a41bc8466960f 0x2afe2198abe86f3 0x345e1b889251a2d 0xe4a1a4c3491005))) (q (q (w 0xaf42a74dfb86be 0x161c2a74ea3936e 0x151422d865a8b0f 0x20cc2db8ea31146) (w 0x9fc161819b19c6 0x196e05380eb1962 0x2c32671c0a71a79 0x379475583710b0e)) (q (w 0x196c3ec8ce30b6e 0x161e0538687105a 0x25a451b818f1b11 0x22b45fb80cf06e2) (w 0x5fc502830d1a86 0x1df432085870f82 0x19744db4587814e 0x1a242c3465b90ea)))) (q (q (q (w 0x3ac32d8cf88b0f 0x278c2c38c2c8cb7 0xe5435f8ab08b0f 0x2c2c268840f0e2a) (w 0x2c3430484310a9a 0xe4a35fc37110ea 0x1c4434c835b00e6 0x15fc1f484d11616)) (q (w 0x3244db84670862 0xad4075858b12aa 0x1afa38ac92506e2 0xd2c2bf85bb0b72) (w 0x1afe1b88b0d136e 0x161c0538689104d 0x10bc6b6869a8b0f 0xc5c22884cb1556))) (q (q (w 0x33c06a80d1101a 0xfb466080eb03f6 0xf4742873e93c7 0x350c6c2828b064a) (w 0x402558c2990fb2 0x27434d813d0086 0x12fc26587531556 0x33bc18a83171cca)) (q (w 0x35406889a7101a 0x330407581fb13c6 0x10b41f68ab1056a 0x116432085790906) (w 0x20b441487ef0c3e 0x1a1c2c381c10f4e 0x203605388251a7a 0x278e6c280db1561))))) (q (q (q (q (w 0x157c1ff83fd0275 0xb0408e818f062a 0x1864147828d0586 0x9f472b4ab184fa) (w 0x30b618a88910582 0x1d4a6a1c27512b5 0x30b46a18d8999de 0x1e5418687d901d6)) (q (w 0x1df42c3880d0382 0x3a942334795814e 0x30b60e08586901b 0x1a823cac6890f29) (w 0x2ba4b1c7ff12c6 0x33fa6f2c4551532 0x14dc1584cff835a 0x115c309861b0ca6))) (q (q (w 0x3a96186848308a2 0x58434d8e3d14f9 0x1f44d481cd032a 0x314030810094fb) (w 0xfcc09d813d0abe 0x224401783f10852 0xe041a7402f813a 0x14fc01d828f1562)) (q (w 0xbc0c1822d16d6 0x124453e402f8a32 0x354068811f04a6 0x11646778753005e) (w 0x20b43be88290fde 0x1f408889a70946 0x39943288cc101d6 0xfb475284b50976)))) (q (q (q (w 0x11643208d851626 0x1e9c3ca85870c3e 0x20b4616830d1a7a 0x278a017c0a70d0e) (w 0x190401780cf1982 0x29c61687a70b0e 0x161c4a681c0805f 0xbc053877d0f2a)) (q (w 0x61c610402f8d12 0x3162638e80814f 0x3072116c69f0da1 0x50c28143818286) (w 0x104c67184c707e3 0x1a1c017882f10be 0x161e03e8c1c87e7 0xfce344868507e5))) (q (q (w 0x194631783170cc5 0xc423cac3f90bb9 0x27f24a6c83702d2 0x288a4d3c84f0826) (w 0x342c16849e381ba 0x289e07e8a2693fb 0x29f62c0857f0a91 0x19cc42b84af19e5)) (q (w 0x11ec2384b6b90b6 0x30b663488289843 0x11b6235846d144d 0x11b4513c4391841) (w 0x20a461687df09b6 0x11b642d881916d6 0x152a5b5cbf308e5 0x29025f9c5810afe)))))) (q (q (q (q (q (w 0xecc40c4a418b9e 0x3f45b543b38fbe 0x308618a886c96d7 0xece40c84dd0765) (w 0x30b607b80ff0e39 0x15845d68df30c39 0x15244d388430a32 0xa2c2c0857f0f16)) (q (w 0x11e425f8e96975b 0x195421c8bad06d6 0x30b25d6c0fd1052 0x210a616c28b10aa) (w 0x30b460f82cf14aa 0x2eb441b804b0f5a 0x2064414828b0afe 0x3f46108a4494ab))) (q (q (w 0x20642bf8a5510ae 0x3f46cd8a4294ab 0x245427c8e4e975b 0x1eb457186551d2e) (w 0x3a5c25f80fd175a 0x29543e388290caa 0x1f7c23688190766 0x11b606c869a8767)) (q (w 0x19323acc1910eb1 0x12cc2884a55824a 0xf042cf44d789ae 0x2e1c1ef8e5495c7) (w 0x234e25788d2975b 0x173c23589db0709 0x276e2ac855b059e 0x3643ac8a590585)))) (q (q (q (w 0x275a610c27f01a6 0x2d641ca4c2d8336 0x9fc5784b598222 0x44c14f804500e6) (w 0x3840874af1821a 0x5740af861c99c7 0x366e03282d29a7b 0x11ec67d80df1479)) (q (w 0x8c40e64cfb8872 0x37ce0b4807d12e6 0x14642af815b1c35 0x38f64a581129c37) (w 0x21da72ac4df0e91 0x50c73a4e9785ee 0x3ab61818ad09d4b 0x3abe26485bd0cc9))) (q (q (w 0x3ac62cb858f1911 0x8e08880230219 0xbca759c14d0161 0x32fa179c637060e) (w 0x113a032ccdd00ca 0x18de7148307896e 0xf326fbc2ff1bed 0x28444b54eb58c36)) (q (w 0x2d6c2314eb7830e 0x334436484890e06 0x26f432885bd047e 0x165c31389ed10de) (w 0x2b5422e82c096b7 0x32ac38186cd050a 0x30f437f86fb1b1a 0x189c5ad84cd090e))))) (q (q (q (q (w 0xe825adc5970786 0x1242a64eb9894a 0x7b60f68111008e 0x3aee1a8835308e1) (w 0x168a03dc41700f5 0x299275ec3eb0e56 0x158c29e44118822 0x1d141268c8294cb)) (q (w 0x27b275fc1f50366 0x33c4844ec1897e 0x3b0e088811301c2 0x1e92762c93f1b65) (w 0x57c2ad4ec78096 0x138c6a74ec982b6 0xbc3df44e389d2 0x3b2e4b8871e89d3))) (q (q (w 0x5945878211038d 0x18cc21c8d3c9d9b 0x56c00b80768c67 0xefc1dd407782be) (w 0x226644c84ce8777 0x3b3e22b84a30c99 0x3b460af81590a75 0x3b3e1ab85251d9d)) (q (w 0xed2769c6251a79 0xf8c45743b5887e 0xfec1ff8c609dab 0xdd42a743ff827a) (w 0x12fc743419d833a 0x3b661c38a269daf 0x26da76dccd10bd9 0x2e5e2db8cab172e)))) (q (q (q (w 0x16cc0af81591355 0x34cc08949ab8a76 0xed44864d33821a 0x4400d855f06fa) (w 0xed60af815b002e 0x119a486cabd0a7d 0x34e439d4edd86da 0x53e0a7855e9dbf)) (q (w 0x57c0ac81f71355 0x424507820e9357 0x23a429f4a0f819e 0x8b412d48e986d6) (w 0x1894255899a845b 0xcb4397866f0db6 0x1e2c3b98b8b0b96 0x16d44d284bf0eda))) (q (q (w 0x17b411a876707d2 0x19542c784130be6 0x1e436c825a9717 0x12ac5ac83a100fa) (w 0x12fc3c5877309ee 0x180c5bc899e8db3 0x1cd421c86d91336 0x4400d86551716)) (q (w 0x26943c58773002e 0x8d43b383e90816 0x163c20985f30bda 0x1cd421c86d89717) (w 0x2e2c3cd84c7142a 0x269400b80110036 0x8d43b383e90816 0x163c20985f30bda)))))))) (q (q (q (q (q (q (q (w 0x5c008801b0e42 0x16544cf46d98f2e 0xa945c5c78b0ee6 0x10e469e86250ece) (w 0x5c00d80110e6a 0x38a448642a58f2e 0x57c0ac83db07d2 0x2a2473482c0921b)) (q (w 0xe5c039806d020e 0x165c568853f06ae 0x2694282864b0b1a 0x57c0ac82a5094a) (w 0x189432a878b0ee6 0x34f431c876d121a 0x6c00887350872 0x1d9c3cb86d9002e))) (q (q (w 0x12945f342a58826 0x17cc11a85ec9cd3 0x24341528e691716 0x19543cb87670826) (w 0x1cd421c8d3d0c72 0x1b6400b801b0022 0x2436714853e854b 0x191c00f858d013a)) (q (w 0x4fc27b8145027a 0x56400b80110036 0x369a5c5c4bf02be 0x18e45c5850512ca) (w 0x24324b2cd3d0c4a 0x1e142f685d30b1a 0x10ec3378b0d0b6a 0x3ac4b28613085e)))) (q (q (q (w 0x5c00d84830202 0x104c279815f02b2 0x116436c84bf056a 0xa9430f8767065a) (w 0x1c7a486c7970eda 0x158c2b8873d1cda 0x6c152890d0f26 0x26ac3b680170022)) (q (w 0x3b6a152c5e30db2 0x16dc52283170632 0x5c008801b0e7a 0x24363cd87970ee6) (w 0x177c2d988e90abd 0x34f431f83ad074e 0x132439a8439121a 0xa943cd84c3098e))) (q (q (w 0x6c0fb85e30db2 0x56c0ac80170022 0x104c10181fd02be 0x3b2a0fbc7670eda) (w 0x11e42b280e10286 0x178c1da89df1d92 0x56432784bf03fa 0x1cd421c81f702be)) (q (w 0x443b3879b098e 0x1b120fec0170036 0x235463986d305ae 0x424083825b17a2) (w 0x243c5d28397037e 0x27ac1e185990782 0x1dcc2f88c5b0bda 0x19043b684130f16))))) (q (q (q (q (w 0x1324261851d03ee 0x7f439e85b70ece 0x1e6c00b80110036 0xbc3388792820f) (w 0x2c820fec6330ef2 0x17b469582a5862e 0x1cf428a85b71b6e 0x130c3b684130ee6)) (q (w 0x41c390879b0992 0x6c3b381f703fa 0x34aa2ccc0170022 0x19842f683170632) (w 0x23ac02381a08c67 0xe540de8bd10d82 0xedc1b585791682 0x19741da855f0ab2))) (q (q (w 0x187c31985b50b7e 0x1e2c3b9815f02b6 0x1324261876d0826 0x18942a181070e42) (w 0x1cd421c85991a7a 0x178c0fe879b098e 0x5c00d80110ece 0x1a143c9404783ee)) (q (w 0x1d02023c1f7008e 0x1a3c3be410791aa 0x100c428415f808e 0x1c7c4c681bf027e) (w 0x27bc3c089ab0aca 0x114422780cf06ae 0xbd43cb864b0946 0x399c023877d08f6)))) (q (q (q (w 0x178c00b801b0022 0x7de21c8d3d0c4a 0x7f61d684d51db1 0x80c0fe867f0c7d) (w 0x34f400b80470efa 0x7de733843903ee 0x1e6c0fecb5b1dbd 0x192c3c587730cfe)) (q (w 0x19244f780470efa 0x1e5c0fb877905ea 0x6c00b80111cce 0x189c33f879a83ef) (w 0x1e5c023877d03ee 0x7de14c8b511cce 0x3a72101c58d1429 0x19221dac15b02b2))) (q (q (w 0x1dcc4f7864b03fa 0x1e5c3cd86270f16 0x440af8809005e 0x1d0418080170036) (w 0x2024017879703ee 0x5c00d801102be 0x57e023877d0cfe 0x440fb89830e81)) (q (w 0x1e5a0fec0170036 0x11c3be81fd19f6 0x440af873503ee 0xb4a023c0170036) (w 0x1cec0fbc0fd064a 0x1cd40ad815d008e 0x5c00d801102be 0x57e23f8470808f)))))) (q (q (q (q (q (w 0x16dc0c7855f0e79 0x1cec63982c50b6a 0xd5423c80e101fa 0x7f6023835306a2) (w 0xd4c1a88b4d08f1 0x1654323447f808e 0x18ce2b58e028b33 0x1dfa36cc47b191d)) (q (w 0x1db64c58ba50992 0x1f40df88ed14b1 0x1db412d8e8d032e 0x1b2436283eb0da6) (w 0x104c64685ed0422 0x137451347738b6e 0x1c743b98779991e 0xec41d58351068a))) (q (q (w 0xc6418b8047074a 0xeac1a887788f03 0x1de602383a50762 0x130c2648cd10c8d) (w 0x95c01688768f17 0x39c07189a90392 0xc5c66182b9057a 0x294c28e83450e3a)) (q (w 0x1bcc1bd487780fa 0xd7c2c686eb1792 0x379c0b0802d0a7e 0x11fc27e8103077e) (w 0x11e443684bf0e82 0x1c741aa80e1009e 0x11641a98351069e 0x104c03e851d008e)))) (q (q (q (w 0x2e8c23c48e98e76 0x44450780fd0946 0x21dc39d88e9021e 0xd44209891314a6) (w 0x1f418a804706a6 0x23a623d845290ef 0x137423c48ed819e 0x323c476810f01c2)) (q (w 0x159438f807d10ee 0xeac1a98351069e 0x150c02383a50762 0x155c12585de90ef) (w 0x57c2bc48ed8ab6 0x3084673415f89ba 0x5a43c781c704ae 0x57c647804b0e82))) (q (q (w 0x6a439d871f062e 0xec41a2871d0366 0x1c8422c8353074a 0xeac32a88ed10ee) (w 0x178c1aa804706a2 0x40c23f415f831e 0x71e13f82c301c2 0x71c3a0893f0565)) (q (w 0x7a0e3c047019e 0xd0c6a1813f1a82 0xbd449f8106921b 0x7543bc81c7121a) (w 0xc5439d81b703a6 0xd441d5865511da 0x63c2f18355008e 0x21dc2bc410782be))))) (q (q (q (q (w 0xd441d5865511da 0x6b42f18355008e 0x24fc15641c7820e 0x1a1431f41d38516) (w 0xa2c49f861d13b2 0x7544b9874083ab 0x6b438f81c700fa 0xd4c0c7815f020e)) (q (w 0x23b443b87210762 0x11c1a883ab0caa 0x2f1a083c5e306aa 0x96a0afc107062a) (w 0x1b141f586d30eda 0x32340e3c5ed0422 0x1c740de87790826 0x177c11785b5068a))) (q (q (w 0x195418b81070abe 0xd5402383510756 0x7560af873b0bc6 0x75438f80d70f1d) (w 0x195447688770e42 0xd5402383510756 0x57e0af873b0bc6 0x104c6468317038d)) (q (w 0x12c38f8cff0e76 0x16d422c83450e3a 0x1d042af85df045e 0x23b443b810702be) (w 0x178c1aa83510caa 0x1de402383ab062a 0x57e3c0873a820f 0x11e407e81070e7a)))) (q (q (q (w 0x71e023835306a2 0x57c0eac0fd1485 0x71c25f84e1031e 0x113a083c1070e7a) (w 0x12fc0fe415f88f6 0x1db60838663038f 0x1cea0e3c107038d 0x18740c7828b19da)) (q (w 0x199439e85b50abe 0x1db431281c71192 0x41c1a9835106aa 0x50c23f41c7808e) (w 0x63c475873b01fa 0x1d0439e85b50abe 0x323c0e388c90cca 0x12fc43787251872))) (q (q (w 0xeac1a8834f06aa 0x11c08383a50762 0x1cb2083c10703fa 0x23d2083c10709da) (w 0x33c0238353069e 0x41c23c80e1021a 0x50c023835306a2 0xeac1d284710db2)) (q (w 0xd4c1a881070762 0xcb46a14107808e 0x7f62608dc2838f 0x199a23fc28b0c39) (w 0x23b439d818f1a12 0x18cc6cf856b0aae 0xd4c1a883550bc6 0xe941d5810705b6))))))) (q (q (q (q (q (q (w 0x39ba333c0470762 0xd741ac80eb0b16 0x1b662c785150a4e 0x26da3b6c57111e1) (w 0xdc433c872d0b6e 0xb6c07586670e7a 0xec41d283ab020e 0x19c43964779808e)) (q (w 0x1c9243bc0c50f03 0x1cb453f88f5867e 0x199c39e8355018a 0xeac08382db06a6) (w 0xa2c02383b1074a 0x27a2486c7790e76 0x15c41658721031e 0x19dc31186690e5a))) (q (q (w 0x243464786830902 0x1de439d828b0c3a 0xd4c1aa86670e7a 0x11c1d883a50756) (w 0x18fc0ff89ca8ef3 0xa2c33b861d0cd2 0xd542a18e6d0e76 0x2cbc30e46698e3e)) (q (w 0x243614589f50cee 0x1cf44868cc10e75 0x2fec22980cf0cd2 0x1de438f83550902) (w 0x41c16d834f06a6 0x11c1d883a50756 0xb6c1f988f48cd3 0xeac3348c8f020e)))) (q (q (q (w 0x19a602383b1074a 0x3ac39d8e5d1139 0x1cf458680e10e7a 0xeac08382db0cce) (w 0x19043b687210762 0xd54023834f074a 0x199c39e47798bc6 0x1c843bc872d1a3a)) (q (w 0xd542f186410eda 0xeac08382db069e 0x199e02383b1074a 0x1a0c6478dd10f01) (w 0xb6c33481c10e7a 0xec41d283ab020e 0x199e3338725008e 0x1de6647848117f5))) (q (q (w 0xeac0838d1d05b5 0x1e0602383b1074a 0x1c843c086790e59 0xd3c2f183550eda) (w 0x259a3b6c047074a 0x18cc6cf873b031e 0xb6c1aa876d0e7a 0xec41d283ab020e)) (q (w 0x18ce333860d008e 0x18cc0e088770e79 0xeac08382db0cd2 0x1de402383b1074a) (w 0xeac1a783b10c66 0x18ce0238353074a 0xc0433b88d90e59 0x113c5fd84a30e4a))))) (q (q (q (q (w 0x11c1a9834f0902 0x1d02333c6690e82 0x18cc38f86691d32 0x11542518a508cef) (w 0x11c1a9834f0cee 0x1c7c334874102d2 0x1cf2334c58f0c66 0x29d447885630592)) (q (w 0xd542f186410cd2 0xb6c3338c8f069e 0xe94319871f020e 0xb2602383b10756) (w 0xb6c16483f30e49 0xec41d283ab020e 0x120c25e42c9808e 0xb6c0178353069e))) (q (q (w 0xec41d283ab020e 0x12f61648809008e 0x18ce18080d712ed 0x16dc50146678946) (w 0xa643338e5a8cd3 0xbc3928353069e 0xe941d5810705b6 0xb2440480470762)) (q (w 0xc54168873a8cef 0x32ac32d80e1031e 0x26f47558b0d0a9e 0x1c9431383710b6e) (w 0xb6c1648809005e 0xec41d283ab020e 0x36bc457476d808e 0x12c425482fb0606)))) (q (q (q (w 0x266c2c7877993de 0x1db439e8d710e42 0xd1438e862707da 0xb6c0178725069e) (w 0xec41d283ab020e 0x1db61648809008e 0x4a46d38d5d0e75 0x27bc2518455019e)) (q (w 0xbc39283531336 0xe941d5810705b6 0x1cb416488090762 0xd3c6b887210eda) (w 0x365c0d04781808e 0x2554161823706da 0x1cec075887f1ada 0x1814314847f16f2))) (q (q (w 0x1e0430386250c06 0xd5439e8d710e42 0xd4c1a783450e3a 0x41c16d802f0e4a) (w 0x11c1d883a50756 0x68638f82c91012 0x1afa23fc4f30e29 0xeac08382db1ae6)) (q (w 0x1cb402383b1074a 0x11fc39d828b0e76 0x19dc3a0876d0342 0xeac08382db0e3e) (w 0x13cc02383b1074a 0x19fc25e41a1897a 0x43c070886c88ff 0x1f419280cf01be)))))) (q (q (q (q (q (w 0xbd457944bd8342 0x128c33388d90e82 0xd4c1a784bd08aa 0xbc392847f0e5a) (w 0x41c16d82c91012 0x11c1d883a50756 0x33045db8110897b 0x1cb425e873b01d6)) (q (w 0xd3c0d0807d08fe 0xb6c017872506a6 0xec41d283ab020e 0x41e1648809008e) (w 0x157c2ab81ad0af1 0x10c44d284608343 0x104c26084fc8593 0x11fe26a8c0685b7))) (q (q (w 0x288a25ec60508c9 0x10f417746678516 0x6ac0ed46778d4a 0x1f842de89ec8d7f) (w 0x334418186488edb 0x32743bc478187d6 0x1de62c78627142a 0x7b443bc0d30d31)) (q (w 0x27cc22948f58a2a 0x108c55d490d879a 0x243c4c34965883a 0x1b468b4967895e) (w 0x1fc465497380e6 0x21a410088629197 0x261e255850492ef 0xdf452049ab881a)))) (q (q (q (w 0x27ce591884c9397 0x21a2507ce6d1099 0xc041514a2397c6 0x58453ac0d71483) (w 0x2cbe0208e1094ff 0x2c9a5a6c5a70a71 0x259c4194b5189ca 0x20cc4b3c1430d1e)) (q (w 0x2e2e433889b0d1e 0x81a5b2c0f516c9 0x21025d1c31f0522 0x2ede434886311fe) (w 0x135471483071575 0x3532183c43909b2 0x263409f81cd1122 0x1edc03e81610f36))) (q (q (w 0x33c0bf81830552 0x2f2618087d0978f 0xc7a5e8c03d01bd 0x50c4c687b702f6) (w 0x2f4405f86891066 0xa8c13e8bc910d2 0x1f4411e87e90542 0x2f1e0678161178e)) (q (w 0x11d424983f71c51 0x2d925e4c4390882 0x2f1c21c84530082 0x178c58d860097a3) (w 0xfe41fe84769637 0x1d8420f8b1a97c7 0xe4458084fc97f7 0x24463680ac9603))))) (q (q (q (q (w 0x7d4134824f13a2 0x2f8c45485e10926 0x100c20988631636 0xf3438787611602) (w 0x2434251853706ae 0x11440208bd11792 0x1e6c5e3843908a6 0x20cc1838a0084d3)) (q (w 0x3242134cbd104d2 0x10142068485016a 0x22a4396806d00e6 0xdf41c183930722) (w 0x203c42d847906d6 0xe4a183c04106ae 0x178621c835716ae 0x365a580c0d70479))) (q (q (w 0x22a4117819f090a 0x16d41fc88cd0a9e 0x103443182790c02 0xe4420184050826) (w 0x203c42d847906d6 0x2c043db884d06ae 0x1b43db817f0fa2 0x14dc0b085e100fa)) (q (w 0xc1c1ab870f0ec2 0x9a423d883306c2 0x2a9c3db419f8872 0x2fea183c25304f2) (w 0x139445445e187fa 0x50c5ae45e18bc2 0xd5c38785370bc2 0x11ec0cf8833097e)))) (q (q (q (w 0x3320cfc26906c2 0x64458c40cd8c2a 0x2bcc45787b70fd2 0x14143e883df02fe) (w 0xc0473a83030a02 0x584407885b0286 0x1934314862b05ea 0x16342d288690c8e)) (q (w 0x67c5e3820f0946 0x14de134847b1066 0x1786036804d0221 0x8f4236c0d308d9) (w 0x1cc436185e11882 0x152411d85c90e72 0x2c4423c836b0a9a 0x1f440a18501097e))) (q (q (w 0x58440781bd02fe 0x22a62f184a30872 0x63c0cb82cf0fd1 0x22a43db807d0392) (w 0x351c30c8513109a 0x83c0b085370a72 0x11ec419819f178e 0x34b4431453784d2)) (q (w 0x67c10784a30a6e 0x9a423d8833178e 0x14de0a18832833f 0x15d2454c26908f6) (w 0xe4c088802b016e 0xdac03e898d120e 0x12fc2b784790f6e 0x243c280840d10c6))))))))) (q (q (q (q (q (q (q (q (w 0x10e40b0880f0a0a 0x9a423d88330a3a 0x67c29a820f0946 0x2d62466c8a9178e) (w 0x104c25f890780fa 0x15944318b5d0f6e 0x23344264b1b8ac2 0x10e40cf88a91636)) (q (w 0x67e134847b1066 0x1fa43e88cd30f6d 0x2d9407e81870302 0x156a454c19f01c2) (w 0x15946bd87d111f2 0x67c23580e102fe 0x22a4426851904d2 0x23e66f68b60919b))) (q (q (w 0x10e447c81431635 0x233407e85191066 0x67c23588a9109a 0x114a0cfc26908f6) (w 0x22a60208269807a 0x2d92466c37d1389 0x22a621c847b1152 0x20cc0708beb0fa1)) (q (w 0x116402548f99152 0x20cc3db88f9138b 0x39443e848a99152 0x23e60cf87b7138a) (w 0x9a623d843904d1 0x2aec39684d91811 0x114c25b84b301b6 0x10e4134818d089e)))) (q (q (q (w 0x11044f9418d88f6 0x21040b084dd0f36 0x634020835708f6 0x67c45488f91066) (w 0x10421c8b30831b 0x218c1838c3084d3 0xe4c1c880690826 0xc1e387876106d6)) (q (w 0x2b605681330165 0x4ce0eb827911d9 0x2b40ec81d10ab5 0x213418384790266) (w 0x1c3c28985150ec2 0xd5c21c81610a56 0xf441e38b651066 0x9a423d83690746))) (q (q (w 0x2102099c0411082 0x1a1c43441d193e6 0x50c5ae8b3b04d3 0x110463784bf1066) (w 0x1cb41ab879b03a2 0x5840e884750706 0x112c02083570872 0x2d940cf818d0266)) (q (w 0x146c43441338082 0x22a65118862860f 0x218c61c8d2d1065 0x128c43183070946) (w 0xc1e21c8161089e 0xd0a47cc0cf1481 0xe2c089813f1122 0x27ce3cd819b0a9a))))) (q (q (q (q (w 0x6bc23a805503c5 0x2134511c5690706 0x1a8413b86cd13e6 0x182c143852b06ba) (w 0x2b64021880f10b6 0x2a22520ca510b3a 0x1b145c286df063a 0x216c295835d13e6)) (q (w 0x288c4268515101e 0x16743f48a4104ee 0x1cb452888b115b2 0x36c15482a70946) (w 0x23e43e88177089e 0x10e40b080cf007a 0x21040c68133060e 0x4cc21c8453033e))) (q (q (w 0x2104099830704d2 0x6b40ea42a7833e 0x31041c4850483ab 0x23d410786bb0946) (w 0xa2c3e882a1019e 0xd7415a880f04fa 0x1682183c51503da 0x13fc47ac8e1094a)) (q (w 0x11e437f8729097e 0xe241b786a10d36 0x8242a680b506d6 0x22c418f818f0e5a) (w 0x216c0f68307059e 0x14540de8439101e 0x50c1ae8359161e 0x242a183c84102c2)))) (q (q (q (w 0x3f43cd830702f2 0x5840ea884d03a2 0x2d620eac47b1066 0xc1e1c583891696) (w 0x63409981d5054d 0x122428041d5833e 0x23d4280448998be 0x44415d854c89ff)) (q (w 0x1414307838f0712 0x122427f877f091a 0x1a6c00586a30dfe 0x7141ae8aa11702) (w 0x145458781ed03a2 0x584407885b0a86 0xa9c23d883308b2 0x7543f4819f1082))) (q (q (w 0x8bc76241ed8e52 0xa1406787d10d9a 0x1e6c161810d04fe 0x122462c44ff90b6) (w 0x183c32185048913 0x122437f8701080a 0x183c49986308c87 0x23844878c5f090e)) (q (w 0x2c35186430b42 0x13fc0718a590572 0x6f4407885b1afa 0x256227fc7290d82) (w 0x128c107463180da 0xe3e295838f0a0a 0x8dc321c0d118f5 0xe3c30585150586)))))) (q (q (q (q (q (w 0x8c0868111019e 0x1c0631881bd101e 0x1a9417a8115025d 0x39d43968d43010e) (w 0x1ddc35387d102fa 0x4143b08a590542 0x584407807900e6 0x3094098408781c2)) (q (w 0xc74568850505be 0x296411784a30d4e 0x35476284550dca 0x216c3cd87d10ffe) (w 0x2db406b80cf101e 0x145442680870226 0xae418a86310872 0x21e0b088410e02))) (q (q (w 0xd7435081ed09fd 0x21c294852b038a 0x584407870101c6 0x18c423d883308b2) (w 0x4cc15381d50fd2 0x21e0cf8841031a 0x17142d08ce90911 0x104c37f809304be)) (q (w 0x1b543558405082a 0x1f42049c7310e4e 0x8f423c8777116a 0x4141c784bf0ec2) (w 0x24c1ca850300f2 0x1e6c294852b060e 0x10e422c816110b6 0x38423d8833037a)))) (q (q (q (w 0x7b4426800b14b2 0x18c40438a890d42 0x4cc15381d50fd2 0x203c0cf8841031a) (w 0x147c69d83928017 0x15a42ad836b04ee 0x129452840938a26 0xe5420286ff0386)) (q (w 0x156c1b580931a76 0x3234431856904ee 0x63c63d82310476 0x2c3058513057e) (w 0x20cc0de816110b6 0x7b44268a5908f6 0x18c40438a890d42 0x63415381d50fd2))) (q (q (w 0x2e407819f1082 0xe641cd84d318f1 0x203c52c87130016 0xa9c23d883308b2) (w 0x29aa005c1d50fd2 0xe3a005c00b00e6 0x434088860b019e 0x584043800b0582)) (q (w 0x2104153847b1066 0x7543f4819f0266 0x145432182c28017 0x444067838f0c16) (w 0x6f44078023021a 0x180c41c40878c62 0xaa4186838f10d2 0x8f43e88d4305ea))))) (q (q (q (q (w 0x224403c81050ec2 0x8240b081e7010e 0x51c50f40938f36 0x140420a84bf0ec2) (w 0x3b1422a84a30a0a 0x44c06780d70fa2 0x21c07088910126 0x1e6c005820903ce)) (q (w 0x11ec419843902c2 0x6340998841054e 0x50c0ea87e9033e 0x2e153847b1066) (w 0x21e45981ab0e59 0x2c12049c17d1aad 0x22a44b8812f8286 0x1edc0708161109a))) (q (q (w 0x2c411802f0126 0x293a049c8411716 0x1e6c4fd8d57127e 0x355a049c0930516) (w 0x3602049c093030e 0x4c60d688c30522 0x208c0178a7f10d1 0x2e2c04981338fa2)) (q (w 0x63c58c40938016 0x58454a82d1031b 0x21a0cfc7b7056a 0xccc45f82d1127e) (w 0x4cc0cf817702fa 0x2c5c5879b0126 0xd0c4ae8db2810f 0x1d82049c1cf034e)))) (q (q (q (w 0x4ce08681411a86 0x22a434884831219 0x1a40f180d118f6 0xd0c09f81110046) (w 0x186c11782610586 0x33c1568db304fa 0x58440780930266 0x208c075802f0c3e)) (q (w 0x2e2c04387e90016 0x10c0bf8841037a 0x22440be88b30e5a 0x1722049c1770f36) (w 0xe2c501846707d2 0x1cbc42681d10a2a 0x1a465c86990ef6 0x434088802301a2))) (q (q (w 0x21040758161101e 0x178c0058823045e 0x24fc17a8bb7025e 0x1fa40bf80930f36) (w 0x2c411802f010e 0x23f2049c1611716 0x9fc65882c3067a 0x58442d80930fa2)) (q (w 0x208c075802f10d2 0x2e2c04387e90016 0x4be17c87588127 0x23f46fb80d301b2) (w 0x1f4413f82c3047a 0x21a40b0880f10b6 0x4ce3db80eb005e 0x29520cfc4b31765))))))) (q (q (q (q (q (q (w 0x17d42ae41c58246 0x12f4161836b031e 0x351c2c6864719fa 0x2aec21d8452839f) (w 0xfd421384250906 0x2cc20e8c0a90166 0x10942418abb0876 0x14c057841f084e)) (q (w 0x14e5238033128a 0x2cc0e88425153d 0x291c677876100a6 0xe4c1b5855a80a7) (w 0x14642b0807d06ae 0x115c25181ce83a3 0xbc434861f0906 0x1a442b0882301d6))) (q (q (w 0x4fc0c7805303a2 0x4440e48253019e 0x1f45538cc1109a 0x3ac30f81611cda) (w 0x2aea029c8230f6e 0x3ac088813f1cee 0x25b20e7c19f12ca 0x177c0ff824d049e)) (q (w 0x119425f836b0abe 0x1154217843d08c6 0x67c0e783a3096e 0x60c0758111027e) (w 0x17ac0e2419f8a32 0x14dc0cf8357037e 0x39b44268a490ec2 0x94c01788690222)))) (q (q (q (w 0x14c4318aa701d6 0x7240c78cc1019e 0x5843db813300fa 0x208c04387e90126) (w 0x2eda099cb8b0016 0x330408881330246 0x1edc075816100fa 0x21c3f4809300a6)) (q (w 0x2e2c0058823005e 0xc0c2cb864c8017 0x21e1118a9880a7 0x2c9a049c3b906bd) (w 0x1464532413389aa 0x73e2728e28833f 0x11420e8c27703b9 0xa8a0eac43d01b6))) (q (q (w 0x27420f6c20d0416 0x39c4099424f89ba 0x12cc23d845117ca 0x10746a7425f887e) (w 0x12dc6a742a78846 0x1f3a19ec4d90553 0xdf45af438b8d0a 0x3afc4ef8c82871f)) (q (w 0x3d475d439b88d6 0x37a1fac44101f6 0x3f43dc441f801a 0x28b41058b0e884b) (w 0x9d448144278b26 0x122605f84548883 0xe2c3468caf0f95 0x13fe4728d4a89a7))))) (q (q (q (q (w 0x1f3228fc2850eb1 0x33c494452b8cf2 0x164e257838a8a6f 0xc6418b87bb0f15) (w 0x1f2c1c586270cc2 0x1f342c9838b13da 0x1f34346852b0fa2 0x168434688108b43)) (q (w 0x14ac3e887cd0a86 0x171612b85f28b43 0x1a343e585931335 0x16843e289f50f86) (w 0xe2c29587d10c4e 0xc945b545938f9a 0x28243e245a1897e 0x186c31184750aa2))) (q (q (w 0x3f41928a8505a2 0x14ac3e8838b0b42 0x164e3e685930f72 0x1f442c984d30f7d) (w 0x1f2a2c9c7cd0a56 0x164e3e685930d1a 0x26222d0c0f50755 0x1a9e25786438286)) (q (w 0x1efc29584d30fa1 0x134e3e6859308fa 0x134c3e0868f0f99 0x14ae31b8d4e89a7) (w 0x30c23984990c39 0x31c30e40c3817e 0x114422984951792 0x30e28c84390186)))) (q (q (q (w 0x31e71485a71a8d 0x139408d80cd0941 0x10e422584471c52 0x111e2c68d22819b) (w 0x125644485390f9e 0x360a2c9c9371bdd 0x4cc23f845117ca 0x10e4466852b0966)) (q (w 0x1b5600780c28d57 0x18742ef81ff052d 0x1264271855f17aa 0x10e460a8c070706) (w 0x50c7004297874e 0x33c01e8c2b0933 0xa5c3a0836708a6 0x146421c87690daa))) (q (q (w 0x126214bc6ab0f82 0x33c1e985390aca 0x353c71483cd089e 0x1f0428c8439052e) (w 0xa5e21c838f0d56 0x244c5298143060d 0x10e43ce830780fa 0x1f2c14b847b0f82)) (q (w 0xff427685de871f 0x11a42ad85570352 0x353a1fec5650a32 0x282c14a83b709e2) (w 0x1a542ac86eb02ae 0x17b4039806d0b6a 0x104c28e87bb072a 0x5ec1b580b50f96)))))) (q (q (q (q (q (w 0x33429c858d1856 0x3d421c847906fa 0x1d0423d87c107fa 0x146414b8ca31b8e) (w 0x3320abc38f0aca 0x1f0424a80cd81ea 0x178c2a1851d08f6 0x10e42c987d11396)) (q (w 0x358c6518dc70e82 0x1da428c81570ac2 0x1f047148494852f 0x147414b86ab0186) (w 0x1f444e585e30a86 0x371c3a084390b26 0x55c2b08d631946 0x1b52061c7690a32))) (q (q (w 0x14f46a780cd819a 0x1da42ff81890b4e 0x55c2b089cb0a32 0x38a214bc00f0186) (w 0xa5c2d48539019a 0x15844e585190ed2 0x24d41c940cd82ae 0x63c1b5807d0392)) (q (w 0x14743e88d4919ba 0x15842f185190a86 0x128c01e8454852f 0x16342d48a150312) (w 0x22246a3853d0f9e 0x178c28c85430a3a 0x2adc364438f8ac2 0x1ee415286f70416)))) (q (q (q (w 0x16d41bd81cb0392 0x155c1ee818f036a 0x1f41c981bf142e 0xd9c3a080430706) (w 0x11643e3838f06ae 0x158428c85430872 0x30c3ce8297019a 0x3d43a040c382ae)) (q (w 0x55e0708cc2819b 0xd5c1c9836b08ee 0x3f423c429780fa 0xff6036869a871f) (w 0x12565ac846980e6 0xb0c16086bb1af9 0x128c2018be68933 0x138c28587c089c7))) (q (q (w 0x164e33e87ca89c7 0x282a355c47d1809 0x13ac6a746d58dda 0x26c73d46f789ca) (w 0x11e2380c267028e 0x1522163c61b058e 0x10bc304847106d6 0x1c4e2df86cc88e3)) (q (w 0x198a393c5611395 0xf941c847779d3e 0x1dee26484050cbe 0xe441cb804906f5) (w 0x132420284fc86f7 0x122c05d8c5c8eff 0x1e2e0a380b08177 0x1f2a3cdc38308e9))))) (q (q (q (q (w 0x100c1f848398d0e 0x262c3a481470162 0x1a8c75283a09113 0xc541ca8a8900e6) (w 0x51c058813d0806 0x1d22454c7c70f76 0x22943dc88a91cc6 0x10c25f84c30992)) (q (w 0x18c02c805f06d6 0x16402f82771112 0xa9461b87729113 0x104c45287b90a9e) (w 0x1eec44487cb1022 0xe0c3e2836b0f8e 0x1d2413d878a8ee7 0x244c20184150f96))) (q (q (w 0x1dcc3ce807d072a 0x17e02c805f06d6 0x1dce14980f7059d 0x2ca3c5cb4b08e5) (w 0x12fc504488984f6 0x1dbc05f8350914b 0x1e6a454c6ab181a 0x134a458c43901f6)) (q (w 0x12fc73c44d38c3e 0x230c19e87c09187 0x3ec066433d8926 0x46608c8a78819b) (w 0x20e219ec33d0d9d 0x128c3e78be70826 0x11dc02f83868d9f 0x15bc30080cd17c6)))) (q (q (q (w 0x319202fc7c104f2 0x32ac2ca84c30466 0x1f2c4088a09191a 0x28542c6821700be) (w 0x1e743a486cf11b2 0x1f1414b870f0efe 0x1f1c3dd80c306ce 0x1f0427184a306ae)) (q (w 0xa5e0a3888880bf 0xda43a480350076 0x266c3e583570e1e 0x382a01dc7c30c4e) (w 0x1f3c6a2809d028e 0x1c3c1b487490076 0x1f0425184e300be 0x10e42288357067a))) (q (q (w 0xb141428bb48077 0x130c61e8a450582 0xec229405f92a6 0x33472a403b8872) (w 0x23a41ab836713ee 0x266c65587c3062a 0x189c0a586910f96 0x28f43e788cd0f8a)) (q (w 0x128c2598d4f0872 0xee21c84510076 0xea02fc05f0849 0x17a01dc439079a) (w 0x11cc3e387bb01c2 0xc0c280825d097e 0x1f3c313814311b2 0x128c25b84bb0f82)))))))) (q (q (q (q (q (q (w 0xc6a02fc3b70872 0x198c4f6823f199e 0xcf637d86e50c4e 0x1f2c13c89410159) (w 0x27443ce84bf11c2 0x37c0a18015131a 0xf1c1e8870f0e92 0x1f042278be506ae)) (q (w 0xec06784390ed2 0x93a056c05f0746 0x1da401f80df002a 0x17c01d844f0746) (w 0x214201fc439015a 0x1eec3bc87cb0842 0x1f3c3e1805f0f8e 0x10e41d1852b19f6))) (q (q (w 0xec01f80bf074e 0x17c09f810c80bf 0xec01f80e1019e 0x17c38c87c080bf) (w 0xec067803f01c2 0x17e00a841e807f 0x1282056ca590dfd 0x235a127c44f19b2)) (q (w 0x33c0a1810d01c2 0xf1e01f86f70076 0x107e26a84d91a9d 0xa9c04e8b9b10a1) (w 0x4fc0a080690e92 0xa9e067810d021e 0x1d240a48b9b1359 0xfec1f7806900f2)))) (q (q (q (w 0x4fc4cc813687df 0x11dc1fd83ef0226 0x353c06782a701c2 0xf1c3e0841f0076) (w 0xf1c3e0825f007e 0x39d45ba80ac8077 0x1ee40a18a93021a 0xe44039836b071e)) (q (w 0x10e43e387bb072e 0xfe01d847b0f82 0x290c22086871ba9 0x15a40d681de815b) (w 0x37c01e80ac826f 0x2d43dc851d041e 0x1d2452c87cf06be 0x128c25786ed0d36))) (q (q (w 0x1145a1807900e6 0x1414281879d01c2 0x26340868e750226 0x11f43e387bb0286) (w 0xd5c01d847b0f82 0xe409b403d807e 0x25c04e8741070e 0xfe13c80b30162)) (q (w 0x6b42b48c4b1bb5 0xe3c0a3803e815b 0x1a6c52c80b50f72 0x1e74022806900e6) (w 0x263408681130dfe 0x1f1c3dd81431526 0x101420684030872 0x10543a484130f96))))) (q (q (q (q (w 0xec23d87c1007a 0x4441fe86fe807b 0x10140a180d11526 0x843e387bb081a) (w 0x140c24a8b42807f 0xfc0a180d11cea 0x38421c87c70f76 0x11ec3e0803d019a)) (q (w 0x51443e403f8076 0x2d65a18b1c808b 0x1b40688e750d36 0x1eec0a180230222) (w 0x11ec3e0803d0f8e 0x46c53c40cd8076 0x83a0efc293026f 0x149450a87cf1a8a))) (q (q (w 0x1d04056879d0392 0x1f141be8d4f03be 0xd5c04987cb1466 0xe4c1c7841309ea) (w 0x178402787b9072a 0x1bb434d8a590086 0x1da43e387bb1686 0x2dc01f80cf0872)) (q (w 0x334081810516da 0xec23d87c1007a 0x13c59b820e807f 0x140458e84a30d36) (w 0x11ec3e087c70f76 0x13c6ee40ad8076 0x2d0c01f869b0e92 0x1f1c3dd80d5015a)))) (q (q (q (w 0x4145b680b7019e 0x1f0401e80cd0206 0x2a4201fc03b08f6 0x189c56c8a150512) (w 0x1f3c25d820e819b 0x13d41ab835f019a 0x13c5a083950726 0x1b408880ad14b2)) (q (w 0x2d437686fd0d36 0x50c06880d51526 0x11643e387bb019e 0xedc01d847b0f82) (w 0x1f3a01ec03d007e 0x104c3e584af0d0e 0x254c01d847b0f82 0x12fc01d847b0f82))) (q (q (w 0xf425f83f1007a 0xee01d847b0f82 0x1f4201ec035041d 0x2b601d803f8cfe) (w 0x1f4425786730f9d 0x33605687c10076 0x11f45f288a9168d 0x3ec61141df8872)) (q (w 0xa2625982a884bf 0x2eb2153c0d910ed 0x86c12142a987ba 0x9411e421b85ca) (w 0x90e4b0802581b2 0x15742af85190af1 0x17a41b581cb031e 0x1f40de81bf0726)))))) (q (q (q (w 0xf1e4a5810e85cb 0x24a1eec0d70f7d 0x8542928ae31706 0x150c2c443ef805a) (w 0x11843048d6887e3 0xfdc5a743fd88ce 0x22c1ec43f7870a 0xbc405408b86c6)) (q (w 0x109612682d2883f 0xe12220c1b311b6 0x36c579446181ee 0x146421e861d05d2) (w 0x36c15842e98516 0x60c29d8229092b 0xa2c28c81b3040e 0xb3a250c2e90036))) (w 0x138e250828b017e 0x60c29d82290561 0x453 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10847144930335655264275),(4,2150098844208105591415719610859524),(5,17047003262),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,2147663877),(18,30240126607365),(23,16979533911),(29,118209580621876),(30,990910125454729349),(31,123707138752564),(34,6509740049),(35,1335409),(37,1026920227353051177),(41,68727060791341),(47,12080816263),(50,1148550411634647175),(51,7305658333200229924999),(53,262470492369526738817313480736),(55,26391030841351),(56,2751725573),(59,127558852722851),(61,74962256284679070644772881),(67,13221798029),(69,8707854109071897665669),(73,1459221260285812740),(74,8523702366),(83,1062975421308903557),(86,123709488005172),(90,119688342092277902438055968),(93,262472003489930288054682533909),(97,1040457422433845300),(98,572019281996030039),(99,8892371100950639263949),(100,1491011),(101,14161494171),(102,118209580343348),(118,14647106643980540108804),(131,80273342496881),(140,968376736168444051),(149,311992929939435873002104389698),(151,170158797070203461017491916287379673071620),(152,8560329686181041479816),(153,1013430327178879126),(155,986406527840714899),(167,69823804902870144825262160),(168,70126220951341721758015622),(169,51682885427238),(170,824256049930616994),(171,10134233096),(175,1013430876867543236),(183,55528894136325),(184,10773132750418941878293),(185,10773348923201055662084),(186,10773389486384832880644),(194,8707894651363544899717),(196,810742502202318980),(197,1026915284316102788),(198,11207516196),(204,463926292795170823),(206,60480052191239),(207,1121523316177797284),(208,614090803816416130059610931383),(209,10847144912193109417990),(219,819750800968704134),(220,1035923583082487942),(221,1035927981531652230),(223,5369266217),(224,139103724535895),(225,8456732784),(226,68726724763669),(227,140200350392465),(231,1031446924644434117),(232,1085495064887869604),(233,824258249289384084),(234,120960776052883),(239,1121518367771648162),(245,8892375605650314944687),(246,29140346839060),(249,1806001728584532012),(251,118209782366374),(253,8560329651539981877303),(254,2150175607069896729350564233797636),(256,68727060832288),(257,130300651741276),(258,262474118076930293647676858374),(259,102266259734690),(263,120960709066900),(269,105016045478050),(272,1121523314164293729),(276,70126147164347284642439316),(278,32038674262801896899411984),(284,30239925592079),(286,30240126828564),(289,30240126795781),(290,1144046262788145329),(295,41542878107970445643208614003030007942),(302,572024229395554336),(303,999917328870793351),(308,139654150996092),(312,102266460979345),(324,1013431426019131444),(331,1085481869137510536),(338,69826370822199),(339,1769950940997263366),(340,56630687965263),(355,8191322751510859112615),(356,563009333156831302),(365,508960090381574231),(368,109408789782566),(370,614090803816416066829973749801),(372,8523427189185100292243),(373,563017029805056045),(375,124258908332187),(377,1139515171880190099),(387,968389376189669417),(388,1139514621721690274),(391,8855473039376483336224),(392,7181475876),(399,100617260728470),(408,9408924972107942928520),(409,105015642783906),(414,21104029996757697347177748377106882614),(415,8389533793),(418,80273342496835),(419,123314603001751481291939888),(420,131949919002691),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(431,1459221259950268420),(436,125358017388676),(444,56631157776391),(445,12027736550504988786756),(448,53332152868872),(450,117661570228358),(451,126457663250566),(453,136901278269492),(455,999917328870719671),(461,5152326320672602181024429347627174),(463,140202094854230),(464,15053020595190753755202),(466,923326993851793540),(468,572024229798355023),(469,932334193106534532),(471,67627347927078),(472,986377388634980484),(473,7181353014),(474,92919672479880),(477,6241755206),(483,92368640589844),(486,118761350340756),(494,117659824472085),(499,38387453479846891496267846),(501,1842030525603495980),(502,69826572378191),(503,504463087085592613),(504,2555860939762476901350322098241602),(505,2072663),(506,8523395679932774629508),(507,9408965495159814340742),(510,88859848194340626935234600),(511,77077212323189069018562710),(516,727941992360327176379422801926),(517,68726255132717),(520,508967237811183693),(524,56630687858729),(527,68177841807427),(530,8818367923833254756502),(531,572019281996062765),(532,1080987069898653895),(533,131956429430928),(534,125358822563987),(539,1751949738842415122),(544,70126220964835477874401430),(545,38387158331941710465400836),(547,130300651741281),(560,7600954875309630578822),(564,218257487446025),(566,1787965339506745350),(567,14966907031),(568,8191327264451435749459),(575,8302021240249378291847),(580,990907379897000083),(583,9298167939327409668244),(584,572007736318550042),(586,846776247694688403),(588,118478493705750165850341382),(589,628941247698974383220416757902),(590,120411020026004),(591,139105066508434),(592,70126220964835478075662483),(606,67625804152854),(617,16711581748),(619,1013430327178821792),(623,8301967182756507205777),(624,572019281996005414),(625,70126220964835478075515027),(628,1139528365549494324),(632,1017933926738911410),(639,171521090464356158835883649262087309901865),(651,213861857525859),(653,563012082607030308),(655,2150098842696874520912291057254404),(663,100617462030469),(667,81920126541879),(681,16712007895),(694,13221224527),(698,30225949706249592599789572),(701,72846377607241261506478216),(706,508950742586228783),(707,47832447131680),(709,56630687752199),(713,140199813054516),(716,563017031214661709),(719,13429734148748914294828),(720,7933032285888549273732),(721,13429788191944442740780),(729,1135039063399170220),(738,508966136889843753),(739,13503521126143398363182),(740,13503584177088541343790),(741,13503584176538181550126),(748,140204511453359),(749,1144046262788341934),(750,1080995317645164718),(751,1144046262788145326),(752,2617507847),(767,71335183677961894102401192),(792,3691249671),(793,8389361717),(795,69219305189674169667272909),(798,68725651243059),(799,1144052860663316666),(801,69825498677335),(807,1139536614974398628),(808,69825297080375),(811,1000293939306824141793743487026),(812,824219211861254214),(813,572013783363928119),(819,1031424932129702021),(820,572019281996038231),(827,1017916332270862483),(837,100617059352726),(842,1751936540138848260),(843,103366375375008),(844,1769950938648330244),(845,1787965337157812228),(846,1117020816129425449),(847,1751958533056086060),(848,1823994134176776196),(849,1842008532686258180),(850,99516138307731),(851,69827377766487),(852,563009333827764284),(853,136904097587398),(854,3252503),(855,25994340335139282386731012),(856,53331616120840),(858,2150158270771006118239077111218180),(860,283753167957860360),(862,3252519),(863,6752301057431852613767),(865,3350823),(866,1769972931565568044),(867,14646976032994075500562),(868,1783483730447679532),(869,14352044320389790793794),(870,1819512527466643500),(874,1787984033016807494),(875,1085494518219399313),(876,309519165886922851918186823735),(877,14499618272979467206722),(878,14794766178158820032578),(883,3350847),(884,56631426015279),(886,3252549),(887,3318085),(889,3187015),(892,56631425687559),(893,14942340130748496445506),(895,14610298737421724516418),(896,936860885364105361),(897,218259904036963),(898,216060880781411),(899,2271892347914856037619194541916176),(901,2662693),(902,108312969494662),(903,6510116881),(905,122106193763040056773656620),(906,567510184340676663),(907,3318111),(909,3285359),(910,80273342496875),(911,756685010740740136),(912,1026900988382969956),(914,1134987379439861884),(915,1085494519158989007),(918,1143994578694602878),(921,1080944183911415920),(922,963850593599782998),(925,819735405523927094),(926,1035908187637710950),(927,1008886589873487968),(928,810728206269186100),(929,139103322169492),(930,1040435979809554582),(934,69827377520690),(935,59380405968901),(940,2150098843603716459575852614696964),(945,8117535747723531919430),(947,7584096350),(949,138554573168781),(950,572025879736737840),(951,136904097587350),(952,486444288650321940),(953,118209782268051),(954,1031448572636463213),(955,110621398517234025747955790),(956,4686036006805168758850),(957,572024229395554372),(959,69825498677327),(960,67959316887795806112162140191086559278),(961,307042076661112988414421516332),(963,138553499295951),(964,68726255394893),(965,65289927304980062171430944),(966,508950742452011053),(967,454893802491289620),(970,1080995317645107374),(972,463926291520200745),(973,8523368657784918950023),(977,887268506998317097),(983,68726724976693),(990,454900949786730537),(996,47831507435527),(1001,1121522765952377038),(1002,136904567357609),(1008,62128782958640),(1014,2150098844208105591415721020260358),(1016,8412530547011919970441),(1017,4026982453),(1018,1117012568181407864),(1020,8560329705973257527465),(1021,132505513459798),(1022,123616465476733269268643844),(1023,222655533981702),(1024,30239321489415),(1026,1035926876180766772),(1028,1116972980930379896),(1030,279806489139381418887819214852),(1032,8855473082259450224692),(1037,572025878461669447),(1045,2150170654704944627616123445100548),(1058,62129789599789),(1064,1013430876867526816),(1066,99517749076101),(1068,88859811120683203371794438),(1070,1765480327390117934),(1077,56631157776466),(1078,104465887043734),(1079,69827377741886),(1080,110621398472192531379150926),(1081,1135039063399170237),(1082,56631157776406),(1084,1071984270166614182),(1085,572024230469492798),(1087,67624126308374),(1088,423386197889835030),(1089,34088551882774),(1090,4026966066),(1091,62127776047141),(1093,138555176222816),(1094,16711123040),(1095,138549270642784),(1096,12819202210),(1097,60480052568134),(1098,136350247354464),(1099,16711139452),(1100,262472306053458114634320543810),(1101,8456732792),(1102,140200014823574),(1103,140200014921878),(1104,1013428677844287511),(1105,572017632124526614),(1106,1004372544281518183),(1107,68726724984891),(1109,990873288660639780),(1110,102266461036706),(1111,262470492037476332793191841836),(1112,127008090284167),(1113,12617949331),(1114,896315842521899142),(1115,104465886789779),(1116,980482667179589947666675122242),(1117,105015844151461),(1118,8781695141206178586793),(1119,855784546259771542),(1120,1148522920622260386),(1122,69825498669118),(1123,9335052421375286984858),(1124,572019281996005438),(1125,8560329678483520364679),(1126,8523409190731657134287),(1127,901258132033129809413424119852),(1128,69827377766453),(1129,563012082607071292),(1130,32989040254996),(1132,69827377725500),(1134,454896551270432809),(1135,572010484829143110),(1136,62128917299232),(1137,69826572460119),(1139,2271904730338006202848682145497134),(1141,34088551882790),(1142,76775645027646455489872070),(1143,2150190453584585897409895756611588),(1144,76171182117838041390874820),(1145,454892702778163205),(1147,68725986951200),(1149,76171182117838041390874757),(1150,32989040255012),(1151,563012082606768164),(1152,12282380454),(1154,1148555359906676919),(1155,8191322758101015535648),(1156,100617461874836),(1158,1049457474527338644),(1159,62128917282848),(1160,1148555905367113890),(1161,62128917102633),(1162,5369282601),(1163,109408991060009),(1164,5839044627),(1165,30240126844950),(1166,572010484829044791),(1167,72542264363739312596639814),(1168,563017031214809165),(1169,10133700616),(1170,6912925715),(1171,4698177577),(1172,53332152868884),(1173,563017029805252677),(1174,69825095983174),(1175,103366375415972),(1176,391851654179504150),(1180,7584096323),(1181,495452588020785190),(1182,13221101609),(1183,103915996954786),(1185,103366375415941),(1187,99517749108884),(1188,1135029716073300092),(1190,125351506649129),(1191,69825297104947),(1192,104465417109565),(1193,6510329948),(1194,47834259308599),(1195,70126220757660545743331415),(1197,104466222547089),(1199,1148548762098712766),(1201,1823994135116398598),(1203,1144051203006505057),(1204,47833453879334),(1205,1044961022799282309),(1207,594278926303732231058777817224),(1208,2751725590),(1209,31133455808764603409956873),(1210,6752080356856761688151),(1211,9372081028500401430560),(1212,98410317651988),(1213,136901412503606),(1214,572019281593335895),(1215,68723168157716),(1216,8389042226),(1217,8389058613),(1218,3557031958),(1219,563003285104599072),(1220,572010485164728352),(1221,6510329873),(1222,2751725588),(1223,8117513256110117003314),(1224,55528894308390),(1225,9371909852130196578344),(1226,137454121574547),(1227,15089828501748629823497),(1229,563017031214735452),(1230,563017031214342189),(1231,311992929939422362203222278210),(1232,116010624778388),(1233,572025878663061584),(1234,68726725271643),(1235,16107004001),(1236,3221561382),(1237,68725986926624),(1238,68010194893611054185111712),(1239,1148554809681158351),(1240,1044961022799282285),(1241,118761685811348),(1242,68723436593188),(1243,495452589698629654),(1244,62127104729096),(1245,7674696811210752532616),(1246,572024230469492830),(1247,1044962122512515238),(1248,1121523316177813670),(1249,631419243840446821342454792354),(1250,1026938924687958057),(1251,123709488136340),(1252,1013430327178879174),(1254,118761685827734),(1255,9150553435095270719608),(1256,549710667369995814319500083332),(1257,103915996954748),(1258,1134998375629815862),(1259,60480052568102),(1260,1026924081684324520),(1261,596757225156504635872403407014),(1262,6678387956154769383516),(1263,1144046262788087982),(1264,314470321470415540720478142508),(1265,125906229543045),(1266,33539064520742),(1267,495452588557656105),(1268,572019281996062758),(1269,56628540219439),(1270,69827377872990),(1271,563017031214735420),(1272,69823804758733514997424190),(1274,136904701681880),(1275,7583858705),(1276,8781505959783715618961),(1277,127005875388591),(1278,8486430124843791212694),(1279,140200014921894),(1280,123709958054038),(1281,60480052543575),(1282,125906632220841),(1283,1044962122310688903),(1284,572025879736934494),(1285,1459221260218761286),(1286,124807187701924),(1287,9371981886633818906665),(1288,124806717800596),(1289,130303671771268),(1290,69827377856604),(1291,1085494519158849702),(1292,1463706163987136516),(1293,1040432131183132807),(1294,60480052453414),(1295,8191210148874247389329),(1296,936845489248206983),(1298,100617462079638),(1299,123709958054086),(1300,824228557710172247),(1301,6752183940748373975134),(1302,572019282331623472),(1303,999899734335553686),(1304,62129655119889),(1305,56631627399206),(1306,2150183035314890539879303909785666),(1307,47832446959624),(1308,140200014946454),(1309,104465887043719),(1310,1139534415280095380),(1311,139100905914530),(1313,12282282134),(1314,69827377872958),(1315,125355601207437),(1317,4612194980714644938793),(1318,88255274414892394825711620),(1319,103366241173637),(1320,563009333827960868),(1321,62128917086216),(1323,2271899778577775274351287710793772),(1324,1787965339640979460),(1325,103365905481791),(1326,4685981958111746252841),(1327,123314603042287727034376258),(1328,10133774368),(1329,1139540462862303411),(1331,139102583242838),(1332,69825901322327),(1333,2147549189),(1334,563012082741321796),(1335,495452590638030889),(1336,277332120402588641210264829996),(1337,7584178224),(1338,8389042212),(1339,563003286044237904),(1341,9999556640),(1342,7181492294),(1344,138553766846531),(1345,16912310332),(1346,12282380438),(1347,47832917008403),(1348,4161200147),(1349,14429905074),(1350,14429905077),(1351,1117010917235556406),(1353,69825498669088),(1354,12818825270),(1355,463918594536169494),(1356,13221855373),(1357,1010196855158174857030877593632),(1358,122060220711062),(1361,463924642386993193),(1362,463926291654434857),(1363,3221561380),(1364,824256599484973119),(1365,8032148673972105493696688343695401),(1366,990910679371653253),(1367,1117015317564457080),(1368,4685776422869881184691869421330454),(1369,572019281996062790),(1370,15101255830),(1371,69822679752751),(1372,391843407506776071),(1374,130299712094288),(1375,6308945939),(1376,7584178256),(1377,1342316552),(1378,572025879736918076),(1379,115461875015701),(1380,508963389318750249),(1381,1117010915222388856),(1382,4686036006804967432272),(1383,623996742056093830621481533600),(1384,4649056922774018572332),(1385,8389484636),(1386,563003834994483255),(1387,68725651243067),(1388,8389361723),(1389,69827176046639),(1390,69825296998447),(1391,9999482888),(1392,22542538678277),(1393,13429734148748914237484),(1394,2576143350271125651360332959236112),(1395,123314344747334449559617602),(1396,11252991316006586122306),(1397,33853833920188962826453008),(1398,486444287844851717),(1399,9297974246605583335548),(1400,3173137251242355195924),(1402,999917878962077719),(1403,90712930852872),(1404,91811972677640),(1405,9298127387684947132540),(1406,548905),(1407,8191322758106854899847),(1408,3691421732),(1409,30239858483222),(1410,139654150996064),(1411,6778568709),(1412,8302034753247350751377),(1413,311992929976338370547801489474),(1414,56630687973398),(1416,56631426277455),(1417,139100503318676),(1418,819752446477123600),(1419,59380540940356),(1420,2751774756),(1423,139100503318692),(1424,69826370846779),(1425,56631627382820),(1426,262470492037476332790708486148),(1428,1139547059999326328),(1429,563017029805285453),(1430,999917878961037335),(1431,120960775921797),(1432,1026939476390346884),(1433,125358352932996),(1434,47832447107091),(1436,8560329705973257527431),(1437,68725987065888),(1438,1026940575633998021),(1439,8412697201091672653972),(1440,122408425186410819356295234),(1441,119688342092277903713206338),(1442,53332622827552),(1443,136903963369620),(1444,140202162446514),(1446,8892375604550803497156),(1448,120411020517526),(1449,138000857333908),(1450,14462706768234515324934),(1451,999917328870326343),(1452,8191322758101015461896),(1453,21104030014093391959391525982865735735),(1456,70126220951332925597876358),(1457,1144052860663341242),(1458,1144032512986611838),(1459,7674638264415596716172),(1460,906210194015744717419274641447),(1462,53331481591816),(1463,8389402641),(1464,563017031214735457),(1465,572025879736918113),(1467,2147663879),(1468,68726255534157),(1469,999917878962176071),(1470,655427),(1471,7181320242),(1474,17614360195764928077450771906454241284),(1475,56631426162767),(1476,98414478770258),(1478,7674638256168252850309),(1479,1842020080779714564),(1480,68727060832350),(1481,68725651431484),(1482,8389402718),(1483,453136229485999194528797089862),(1484,1004372543476129879),(1485,66800826099900788803485832),(1486,563012083211083824),(1487,563012082606833724),(1488,119859452272786),(1489,824254400864469142),(1490,62128917282833),(1491,8486475169637499846790),(1492,118478493701241618152095750),(1493,62129319985231),(1495,8412530547011919970436),(1496,9335178527112722612397),(1500,8892375604550803300525),(1501,572025879736918108),(1502,9187550532977523703905),(1503,1085497268072390820),(1504,1121526065091354820),(1505,824251100920053800),(1506,9187519006128649724039),(1509,262471701406067351385574752260),(1510,855787295776981137),(1511,76773541869103828330864680),(1513,7583875089),(1515,140200014946439),(1516,563003285842878496),(1517,68726725287996),(1518,5839020087),(1519,136904701575337),(1520,1126026915805282482),(1522,120960776290437),(1523,6510313552),(1524,887312492832915590),(1525,6509994006),(1526,8117513251720191443078),(1527,8523427186985137373320),(1528,13503584177088541343783),(1529,7181492262),(1530,123315119627687931564097602),(1531,1031427680908943508),(1532,5839020054),(1534,5839020053),(1535,574474002033395901436303573126),(1536,972895731106570390),(1537,131398552535110),(1539,999917878962176135),(1541,999917878962151559),(1542,136904097587335),(1543,72846340682231216505757705),(1544,1040453574143393927),(1545,9335137996365948010660),(1547,71637304344289428509073540),(1548,6308945987),(1549,47832917008434),(1550,47832447057928),(1551,1040432131183288470),(1552,8052379075887457752606388582162453),(1555,14647106646730057334788),(1556,1031424932129874068),(1558,495452590638030895),(1559,8560320698775277699221),(1561,423386197419933718),(1562,53332421533776),(1563,62127776063527),(1564,139103322169540),(1565,9408924972660920205478),(1566,2576128490155799620174094440783916),(1567,51682885427219),(1569,1040457421293019305),(1570,563017031214538822),(1571,436900846270726167),(1572,8560329651540653170743),(1574,8449626711987856973988),(1575,563000534513369133),(1576,631424986754742959875395158166),(1577,1148544910854865065),(1578,563012082607079460),(1579,59928753053766),(1583,1801492083522560018),(1584,77077802650529023699435670),(1585,1004372544080191591),(1587,572025879535558743),(1588,140202833797270),(1589,999917878961823879),(1591,1040455223477985427),(1592,69826371084375),(1593,572017629976780822),(1594,2576128491667288936085707345477676),(1595,124809335308436),(1596,53332622811168),(1597,252559716987521837668862312452),(1598,262463237744553761983627837444),(1599,14905212431228647825414),(1600,56631425810439),(1601,8781695141205171814550),(1602,1071983720276615337),(1603,1319590975911280644),(1604,2028404386586195586886435954900998),(1605,262460819745340580137078677510),(1606,62129789739056),(1607,1008926177124515936),(1609,495452587550883862),(1610,572013781216305199),(1611,454892702778335252),(1612,1044931881915957381),(1613,8707908163811694452869),(1614,572024230469533775),(1615,69824827506767),(1616,15101255863),(1618,119687567288493311217205314),(1619,77078245444448234050519202),(1620,990907379897245829),(1621,572025879736934462),(1622,2150158270771006118243477641109550),(1624,47832917008437),(1625,454892702644117512),(1626,55531847393350),(1627,490917101146767368),(1628,47832446869511),(1629,572025878663061566),(1630,9187518997881305768086),(1631,1148550411634647206),(1632,47832447131668),(1634,21103644531929143198848045331077283846),(1635,463901001410486280),(1636,9335083949869669654692),(1637,860239211713191958),(1638,56628540153892),(1640,309519165997544756919495245870),(1641,463901001746030614),(1642,463922444504588329),(1643,4685972942113311342614),(1645,55531914207237),(1646,1148550411634647238),(1647,262474119626695511910847709250),(1648,75264155684703895750516887),(1649,10133602312),(1650,3689794720588882346055),(1651,14610330271413866733609),(1653,30238717411347),(1655,180241),(1656,20771439051508284711458845205685714988),(1657,16912310364),(1658,851250156950921317),(1659,391851654649405462),(1660,47833453936695),(1662,68726725247027),(1664,51683154124870),(1665,55531914371117),(1666,2150190453584401461496005454520324),(1667,1319612968828518444),(1669,126457663250599),(1670,279808000370424893023302664236),(1671,391843405895991315),(1672,4612194981816908029993),(1673,69827377856572),(1674,572019281995948087),(1676,4026966052),(1677,6509723656),(1678,572019281996062807),(1679,563012082606710825),(1680,17614319710183555543598510614759227398),(1682,60480052510807),(1683,860257356205662311),(1684,572019281996030000),(1685,279807395833728110513388732462),(1686,7584096348),(1687,126457663250575),(1688,8389402704),(1689,1787965339641053204),(1690,307042076661112988413951754284),(1691,139654956302432),(1692,1499299),(1694,16778936483),(1695,29140078370836),(1696,2147647505),(1697,104466222489745),(1699,1085497268072390852),(1704,104465886920839),(1705,69827377356839),(1706,17614218290707897049534109230584750124),(1707,1144014920800567422),(1708,9298172442926566744188),(1709,1035947774888738918),(1711,17113677920),(1712,9408924972108949561510),(1714,1085493419445690537),(1715,981897982156013608),(1716,88859848212345678522023959),(1717,563000534983155748),(1718,47834259185671),(1719,1040455773099253903),(1721,140200014921751),(1722,6494042131851214160008),(1723,1031427681043259561),(1724,118478530806414892184436742),(1726,10847144917140509089798),(1727,508967235126427693),(1728,1040435979809603753),(1730,8264956577926615924790),(1731,4685981960860659458085),(1732,123154966773782),(1733,1008906931979452512),(1734,572024230469156911),(1735,76775645023141754001875113),(1736,572019282331172911),(1737,62129789829197),(1738,138553565610096),(1740,103364830945329),(1741,7342659925882862485639),(1742,1116993323036344440),(1743,75264155684703894810968198),(1744,76775645027646455489609894),(1745,8892375605650314879142),(1746,9150598490336890331256),(1747,47832447057940),(1748,9150337241971252297848),(1749,59928551669828),(1750,623994323909329235073576566948),(1752,3763527634444456624148),(1754,136904633729126),(1755,508963389318815791),(1756,172884213794315999365151217887529065201710),(1757,2292164849161604518157858751168516),(1758,74962182511230070920511590),(1759,1476558855),(1760,1044962114592628775),(1762,9408915964910768808070),(1764,9408884439711296594070),(1765,9408961000904961892502),(1766,1135007721545826428),(1767,127555161366691),(1769,17614360195764928077432756408097587204),(1771,262473513614020486333089488900),(1772,238718270792957957),(1775,60480052453383),(1776,1044961022799544357),(1777,117661570228367),(1778,4462650110490504001565622533234830),(1780,1076464776828543126),(1781,262463237818372264576912883718),(1784,824256599887757474),(1785,55528894357545),(1786,47831507533831),(1787,562979093835259945),(1788,70126220951341721758015625),(1789,11953940561512666038276),(1790,1085495069048594558),(1791,77077581330114941900103842),(1794,29139474219027),(1795,6752319061932744146996),(1796,6509895700),(1798,8275537589216073184806884866637890),(1799,1819512527668027438),(1801,136349106503713),(1802,139104864895072),(1803,12282257558),(1804,2751643668),(1805,71939609694265668510605484),(1806,727939572700690847966047551493),(1807,8191286718314249896081),(1808,32989308690452),(1809,69822218338743175975985174),(1810,8523413689382341042342),(1811,574473998380395573308752715798),(1812,125908712800453),(1813,6509895702),(1814,574474000446768720773330813060),(1815,896320791733649543),(1816,2068969203979667413389927084244996),(1817,1139537711398051893),(1818,1747451636101980164),(1819,44535388880904),(1820,51683154124822),(1821,69825095983126),(1822,92368640671764),(1823,571987392802971689),(1824,7674566190327542120583),(1825,990910678432170139),(1826,539028372989374367974938920555675998560282),(1827,1139543212379906212),(1828,454896551404675113),(1829,4649056922774018629678),(1830,1071983719874216099),(1831,3557105696),(1832,6509994025),(1833,116011228913830),(1835,846776247694762153),(1836,136349106503689),(1839,7010587004604886327383),(1840,33853833920188962692194320),(1842,1139533865859792992),(1845,56630687752230),(1846,56630687752233),(1848,98966181159044),(1849,62128917159968),(1850,6510190624),(1854,8892168410377017901201),(1855,62129789829217),(1856,572019281996005463),(1857,1044961022799544429),(1858,1040435979809603719),(1859,4685981958111276490793),(1860,495452587550908438),(1861,6161784538800400556054),(1862,4685981958108659130390),(1863,81919455191081),(1864,104465885978647),(1865,139099496120360),(1866,10847149437785720930344),(1867,11601851321933478172972035941240516383587908501508),(1869,1130534363857469606),(1872,123314603042287727302688800),(1873,4058747614811174461495),(1875,1842008535035191302),(1876,980480551227301165146501726217),(1877,495452590235639891),(1878,4649142514806572949550),(1879,572019281593229374),(1880,20771479616315401206964439781539463174),(1881,8301971678658546483336),(1882,118761014583444),(1883,1044961019779252357),(1884,1010196854899879905402200621122),(1886,307042076882518952194490089516),(1888,122604070346862),(1889,100617460908040),(1890,815247201408401556),(1891,8412679167448890220630),(1892,127558852591779),(1894,463926289976598566),(1895,65287455058441276850929701),(1896,129757943210147),(1897,14094196859),(1898,2150170653798176453410861072367660),(1899,8227819876156455706665),(1902,51682885623830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a410384610881 0x156c2ac83f909c6 0x5400d82e90942 0x62174c28b0a32) (w 0x187421d8e29169a 0xe1403182d305da 0x2ee4103828b0aaa 0x173c03b851903d6)) (q (w 0x14f44b5834e85db 0x1c342fa85388877 0xbb42ad81b50876 0xbb603b82e90a32) (w 0x6d41a881870875 0xba428c85590aae 0x41c399446180ee 0x138e21d81870943))) (q (q (w 0x60c11484450a79 0x277c33688c10c3a 0x156c031844105a6 0xa2c28c84e3036a) (w 0xbb4230807705d2 0x63450b422988c2 0x5fc0c3871f06a2 0xba421d84e302c2)) (q (w 0x77438f418d8a32 0x17dc1b58357124e 0x3b44764853d0ab2 0x5640ad80470f22) (w 0x1464174818d0022 0xba61c18b38831b 0x63628c8229031a 0x14fa023c0470f21)))) (q (q (q (w 0x2402114c18706ca 0x3cc1a842ed8516 0x4016885886cb 0x1b2c35d86eb06be) (w 0x1544176443b8db6 0x6cc21242ed831a 0x11c14582071c36 0x251c176818d0ac2)) (q (w 0x146406d828b0cee 0x18ec4e1442581e6 0x18fc1d685de888b 0x14ae25d865288c3) (w 0x24ba2a8c1831899 0x1626199893f0306 0x157c2b08047049a 0x6341768519036a))) (q (q (w 0x199a176c28b1d0a 0x158417684a101ba 0x286a0c6c425031a 0x60c66442ed81fe) (w 0x173e7148538884b 0x38a42e78c17033d 0x359a2f4c5630a32 0x22ea2fbc4b3096e)) (q (w 0xb7c68746018522 0x1af408486e1063a 0x24941c68d7d0a0a 0x131c59a8a87046e) (w 0x35c56142df987e 0x1c46fa869a863b 0xab414781068cc7 0xe5a333c2b3030e))))) (q (q (q (q (w 0x35b2336c35d0e9e 0x1a8416086778c1a 0x53a076ca8701da 0x144c232836b0712) (w 0x53e29685290c12 0x14a65198bf11125 0x18943018c030cdd 0x28541ad8daa8d77)) (q (w 0x278436683bb0d42 0xd741c846cf8b86 0x1bec1f683e10b3e 0xe6467846e18afe) (w 0xfac39586cd0dc2 0x19b450543998afe 0x28541dd86fb07c2 0x1b3437786a10732))) (q (q (w 0x1174367886f0632 0xad4064857f01de 0xef462b43998866 0x27b21ddc3bb142a) (w 0x1fd222ec86f047e 0x11a336c4b3096e 0x12e473246cf9bfa 0x46614a81188dc3)) (q (w 0x395a372c323117d 0x52426f46f78616 0x1bf606e8eb689bf 0x11fa179c32105e5) (w 0xc8c2c4443f887e 0x11fe3448d948647 0x3af21ffc4ef07fd 0x184422245898afa)))) (q (q (q (w 0x1c662bf8a70888b 0x25ca399c0d31c09 0x3064406474f80fa 0x20361d68ab08f23) (w 0x1ea19ec0950679 0xccc6c0407b837a 0x21de00984a09073 0x21f65bf8cdf0c1d)) (q (w 0x1ce41d084cb0eed 0x85447e488997ea 0x1e02454c2ff1a26 0x344a3c0c3a10c4e) (w 0x121c32548bb8606 0x5404248bf8c52 0xf8438c4015801e 0x13f44f0823f0bca))) (q (q (w 0xb02461c86f13da 0x301a16cc2d905ae 0x16242f644db89b6 0x100412685da91af) (w 0x176e07d837f027a 0x144620e84d90a21 0x166240dc3e31035 0x49446c4599877e)) (q (w 0xf7c4f648db8246 0x31dc29e43e187c2 0xa446b2820691cb 0xbc3da48e98c32) (w 0x8dc11f854e91eb 0xe54049839291f3 0x24060cb89a88127 0x2082481cca10fcd)))))) (q (q (q (q (q (w 0x13cc446490b983a 0x24d61c288ec9267 0x77249bc0e11509 0x25060bf8a05115a) (w 0x131c451c5471145 0x276a4a2c0eb0cb6 0x363c098494b835a 0xe14031849a8263)) (q (w 0x277c1fc8d6f049a 0x126e062884a87f3 0x35d2057c3d5015d 0x274c49743d584e2) (w 0x25766528ea092b3 0xb3a4b0c69b0d46 0xcec50f49658516 0x15435f496d93a6))) (q (q (w 0x154235fc6e50e4a 0x32fc42546e586c2 0x33aa4b9c18f032e 0x265c08949998ffe) (w 0x297c4c34997821a 0x2a6c26284c10742 0x16746818d12930f 0x140409088d89397)) (q (w 0x276e26384a50922 0x164a4f9c4c708b9 0x50c01d87d1121e 0x19f43e840cd819a) (w 0x254a50fc7cb098e 0xac1fe898d09f6 0x1bfc5e583930d7a 0x3ac154840d0e9e)))) (q (q (q (w 0x119c3048431188e 0x1eec3e38a1f10d6 0x38dc1ca43fd86e2 0x1cbc39886db08d2) (w 0x33427444fb8b92 0x1f0250fc7cf12a7 0x13a43448a23819a 0xe2e3e7838b0f9a)) (q (w 0x1f02519c5b51739 0x2e3c4c38779007e 0x163c57687bb0f8e 0xe2c4c6807d0222) (w 0x1f4463487c0930f 0x261c3df803b019a 0x261e03e811101c2 0x2b606680ad0f81))) (q (q (w 0x1f424c3c143130d 0x1eec3e3867f0ef2 0x261e4c387c10716 0x29063dd87c70ef1) (w 0x1f42524c03b0f7d 0x44252ac03b0cf6 0x29960878a5f91b6 0x29c61ac8789072d)) (q (w 0x39f2358c36d0d61 0x182c551427384e6 0x372c2358c4294f3 0x2a16234811094ff) (w 0x19ba548c4c51689 0x344a2eec5dd1222 0x319c19e87770bca 0x12ac25284c70c4e))))) (q (q (q (q (w 0x140c12e86fb0e6e 0x150c15a87bb0f8e 0x12ac25284c70c4e 0x131c28081c10f9e) (w 0x1f2a19ec7d10286 0x4c2488c7c10d22 0x4c628c85651bf2 0x1f1c09887790f85)) (q (w 0x178c3e884590f76 0xcf448881c10f9e 0xb7405c86c68263 0x117c37f887d021e) (w 0x31c4330892108b6 0xdac2af85b513da 0x189c2a187bb0f8e 0x1f0c28c81c10f9e))) (q (q (w 0xeec496843a8173 0x293216ec07d124e 0x16d4172802d190e 0x178c3dd8abf13da) (w 0x1f3c03e81c9130e 0x2992172c4d30382 0x2e40c782e508be 0x1f44c382dd06e6)) (q (w 0x1f1c1f681310f3a 0x1f3c2a182b50f76 0x1f4419e89110382 0x227405cc7d11492) (w 0xd464d4131835a 0x2fbc136821f0106 0x18c6ff817b03ba 0x7060d68c430aca)))) (q (q (q (w 0x128c1448ba50f81 0xdac0d084550ba6 0x105c26980b9072a 0x1da409881c10f96) (w 0x2e4629861b0c32 0x1d2413581dd0ad2 0x1a404080350062 0x9ac0ed41a1835a)) (q (w 0x6847034289835a 0x686098828900aa 0x1f3a144c0551c0d 0x1efc274814f0b1e) (w 0x1d0407f84d30f9a 0xcc43e58c530526 0x6840b081790512 0x7043e180e1035a))) (q (q (w 0x53e3b480b90262 0x270c2ea846f0cdd 0x185430c8291040e 0x1da40a788c11b02) (w 0x4c609881ad0172 0x1f020a7c9870b25 0x1f3c3e5867f067e 0x2e433e87cd09d2)) (q (w 0x295451140b989a6 0x30c3e189870f96 0x155433740c38f3a 0x4c4061417988f2) (w 0x128c10140b98172 0x12ac59584fc8187 0x68606687be8263 0x134c3e684af143d))))))) (q (q (q (q (q (q (w 0x2e41fe87c48383 0x141420981a10407 0x104c1fe41a18382 0x1efc05c87c509fa) (w 0x166451a4289819a 0xe443e886bb1336 0x12fc27c84c70406 0x13a440287cf0512)) (q (w 0x1eec3e380cd0f7e 0x1f1426987cd064a 0x6860e081a10172 0x7060d086910f81) (w 0x20443df88050cb1 0x2e43e281c10076 0xfe0d087c1007e 0x14e429f81810aed))) (q (q (w 0x9c01681cc8173 0x6862cb85c4804f 0x1cdc50583710b95 0x130465286fb0dda) (w 0x2da44f241c1898a 0x22bc37d88a70e6e 0x80c1b689128407 0x8d40e084fd094a)) (q (w 0x1eec3e385f30bda 0xfc3dc84130342 0x1d461f8a188383 0x1ac42628a0b1972) (w 0x8fc162407586da 0x334412a8191191a 0x116c672845f15aa 0x130465286ed1416)))) (q (q (q (w 0x1f1c0e080751722 0xfc3ce87b90f76 0xd6c07641c18826 0x49c3668ead078a) (w 0x17cc31582550d92 0x165428286470c9a 0x104c0d081c10956 0x1e743dc87bb0f8e)) (q (w 0x1efc3e88593007e 0x1e743e0814f019a 0x68461e40cd8fa2 0x1d2076c4130b7a) (w 0x182423383991396 0x239c64f836d080a 0x194409880ed19aa 0x27cc63389db10de))) (q (q (w 0xec31387bf098e 0x1ee43dd87c7019a 0x1d601f879d0f82 0x33626989530f99) (w 0x1f0406680750f9d 0x3364a28c3280eb 0x1ee426280eb1db9 0x2462076c7c1007e)) (q (w 0x32e401186a305be 0x1f1c57380eb0222 0x3b403a81bd0f76 0xfc3dc87c117b2) (w 0x1f3422c84e90f9e 0x2f9c3e0814309a6 0x13a43e784af0f82 0x1f0426987cd08b2))))) (q (q (q (q (w 0x1d451187be80eb 0x3b61158a1280eb 0x13a2093c0570375 0x19fc03a414f8076) (w 0x39c6df41a18fa2 0x1d634880748383 0x17b42f882110459 0x53e0a787ce8407)) (q (w 0x1e7403e8a5f1981 0x6842da855d0aca 0x2b43df80eb0716 0x3ac745803f0f72) (w 0xfc3dc80ad0f7e 0x3ac66b40ad8342 0x1f2c52081a08423 0xe2c05687c300ea))) (q (q (w 0x31d42cb88ba815b 0x27b4115c03b0f7e 0x291449083170632 0x1ee43dd87c7015a) (w 0x189c03a87cb007e 0x8aa056c1a10716 0x2484115c7bb0f8e 0x291418c83170c4e)) (q (w 0x1d440887cb13da 0x2b401f87b90342 0x33e43df40ad8716 0xfc3dc80ad06d6) (w 0x1efa144c1a10076 0xeec3c0803b1a02 0x2b41b587bb0f8e 0x1f2c0d085bd0b7e)))) (q (q (q (w 0xa2432e831700ea 0xee0d0803f0f72 0x1d43e5822b13d9 0x248418b83190342) (w 0x1ee4313803b148a 0x1d43e581a1007e 0x134c3e681a1029e 0xfe1fd8d2e8077)) (q (w 0xea03ac9bb127d 0xc3401d40ad927e 0x6861df892a829f 0x14bc4ac80db0d7d) (w 0x1e5c50288ad1852 0x16d433788688457 0x12fc755865b16a6 0x21d41b880cf062a))) (q (q (w 0x212c51b8a97161a 0x25040ed856500d2 0x2814456817f01d6 0x69c39242898f2e) (w 0xabc42a89d301b6 0x63c161827d0556 0x5fc01780eb0512 0x3b144598aee8513)) (q (w 0x379216ec797127e 0x53404d850d0a12 0x10b467784830ebe 0xa24075861f08b2) (w 0x1e5c762826103ea 0xb4216fc43d005e 0x14bc37b83331b9a 0x8ac3f342e58516)))))) (q (q (q (q (q (w 0x8ae017817f0512 0xa26017879705c9 0x10c434d88b909f5 0x24941f48b070cba) (w 0x33e44db846708ca 0x3ac2c589690336 0x8ac41f82890fce 0x202c42b884b06e2)) (q (w 0x1e451b4289805e 0x3b14172c75f019e 0xc363cb826104ea 0x26c05e81150275) (w 0xd0c4e981410ebe 0x12fc0758da7027e 0x3441438433062a 0x2cc42878482817b))) (q (q (w 0xab45fb817d0c36 0x4fc08680cf0566 0x383208ac61f0686 0x218443483ed0cba) (w 0x3aa441886910cfe 0x44431884690d46 0xcc6075880b10ae 0x2e8403a850d0939)) (q (w 0x25b409d810100aa 0xcc40a188310136 0x1e5c06780d505be 0x274c05e84bf056a) (w 0x33bc3af8147107e 0xc340758459022a 0x390a05ec315005e 0x4ec286850b1532)))) (q (q (q (w 0x1a404d80750152 0x2f44948a371062 0x1e5c677875f028e 0x274c182830b097e) (w 0x3ac1868315022a 0x149a054c459005e 0x36346958c7b06ba 0x21fc1b9860b050a)) (q (w 0x2a1c67c82c50582 0x8ac41f80a91a3a 0x6f4017880b01d6 0x1a4443084cd0996) (w 0xbc43484c71062 0x3b140e382e48153 0x2f60178797127e 0x4560d781a905b9))) (q (q (w 0x71e14586f71071 0x2f46a180a91995 0x33c08681410ebe 0x1f9c075893f1d8a) (w 0x2f60178797038e 0x31ec06a8073146d 0x119c0a98c3f00a2 0x3ac2a181bd1016)) (q (w 0x11141fd8de28457 0xcac2ea866f04a2 0x98411584bf0152 0x1f9c05e81f5045e) (w 0x1e5c22c8115038e 0x39ac42540a9805e 0x2a4144802f031e 0x6940d582dc817b))))) (q (q (q (q (w 0x2a414480bd0fce 0x2c643da40a9805e 0x2f60c7895902c2 0x2f43f38dcd13a9) (w 0xa2c3cb893f149e 0x1e5c6f840bd8fce 0x1ed208ac7e70516 0x1ed40b08af900fa)) (q (w 0x8ae06d8aee838f 0x6c411581c7055d 0x2f40fa81150516 0x382441840bd8fce) (w 0x208208ac0cf08f6 0x45606781151982 0x24fc15581611999 0x1e6c42587970652))) (q (q (w 0x45466088210872 0x22420e3c0cf0456 0x3862144c797128e 0xa2406781c701c2) (w 0x12a0e3c7b5017a 0x2d4441880190dca 0x384600889109ba 0x33c08a8c071c32)) (q (w 0x20c208ac4590f2e 0xacc0c1804b156a 0x1e5c1948891127e 0x45407d828988b2) (w 0x45460d8820822b 0xa244104115862a 0xc5416080e101d6 0x186430d81150456)))) (q (q (q (w 0x2f43da81c704fa 0xe4c26c8b7a822b 0x114c25983570026 0x1f423d8eb508a2) (w 0x186c22c804b1062 0x274c1b58e24838f 0x114c1ab8be9124e 0x12cc00985090456)) (q (w 0x100c380875e8513 0xd5c4e981bf19de 0x8ac144845517da 0x12dc1b184548513) (w 0x20c2144c22b0512 0x208416ec0eb1c56 0x63c0cb884b0512 0x71c41080eb0586))) (q (q (w 0x186c147872504fa 0x21ca0e3c22b0c32 0xacc65483d30bf6 0x61c1b386fd014e) (w 0x186c1478725038e 0x120a053c22b0c32 0x142430f8831138a 0x44409f8138838f)) (q (w 0x3ac23184bf00fa 0x10e406588210202 0x114a065c2b5085e 0x278c02080cb038e) (w 0xabc1568305001e 0x20c2007c22b014e 0x2184486847b1a5a 0x14640c789730ab2)))))))) (q (q (q (q (q (q (q (w 0x2f845b185d50392 0x58415689d3060a 0x32e03e84a3055e 0x20c43af850b00e9) (w 0x1e5c09f81430282 0x32c41080eb0222 0x5403e8ccd1096 0x3c3928baf087a)) (q (w 0x29c15682af02c2 0x8ac3da80bd022a 0x5041ea875e801f 0x38a2065c797027e) (w 0x1a94410811b17fe 0x32c08880e101d6 0x14c40438ccd1096 0x10f422a80150a6a))) (q (q (w 0xc1415a89e30e4a 0xab44e982af02c2 0x8ac3da80bd014e 0x83c4854015801e) (w 0x2ebc52380410196 0xc1415780150fe2 0x2f405382ad13a6 0x1f4007822b0f6a)) (q (w 0x1374603400f8f6a 0x5621c800f08f6 0x2d2020c0cf1c11 0xdac049408796da) (w 0x1bc4043894908f2 0x263406a8a590d46 0x10c40588570286 0x12c03e851d0872)))) (q (q (q (w 0x38c07084591062 0x1ed400a88311c56 0x1ed200ac00f017a 0xc5c17140a785ba) (w 0x2aac065c62f050a 0x218434d83ed0922 0x47c092812310d2 0x19fc34880d101aa)) (q (w 0x202c42b81111982 0x1ed4053807d01d6 0x54410800f0086 0x15845dc400f817a) (w 0x19dc55c40158a32 0x35452c8970814f 0x1f40a18087131a 0x219449982dc810f))) (q (q (w 0x40605e87b5001e 0x244c1b58ed70d55 0x21a42b188611096 0x12c33c85530d1a) (w 0x24cc41881011042 0x1ed405e800f10ca 0x283461782b2817b 0x22bc6c68a568203)) (q (w 0x456437866107d2 0x12820e3c2870a3d 0x72207cc0dd01f2 0x39c662823d020a) (w 0x23ac669831701c6 0x27ac1204287832e 0xc6411c85c30336 0x8e61218a588337))))) (q (q (q (q (w 0x2b42120c2f915ad 0x115a121c64b189e 0xa2625186450f46 0x374a16ece9b0cdd) (w 0x9fc44182c3046e 0xc04257863c85bf 0x1a9c43142e39302 0xc36017886085cb)) (q (w 0x2602195c2e310c1 0x3dc25043318c1a 0x3cc250433d81fe 0xd7606d84a086b7) (w 0x25e21c5c3011a25 0x1b7c18d439985ea 0xf4e10a82a2878b 0x3a1eac2ff1a26))) (q (q (w 0x230a007c8210152 0xbec4ed8a150262 0x12bc31388d90606 0xfee01788168153) (w 0xf121fec02f1025 0x19e42ef43c58d8a 0x36b40cf44338d1a 0x10ee0c485630a32)) (q (w 0x1f62222cc670fd1 0x1ad222bc9f50902 0x11f43eb445b81b2 0x1f5c33c844488df) (w 0x1a143f389f508fa 0x146422b8bbd0b6a 0x23a44a544458ac6 0x158c0f585f91b9e)))) (q (q (q (w 0x38bc5e241eb8a32 0x34c6444457836a 0x338465e4491853e 0x26bc2f4801c893b) (w 0x14644ca84610c72 0x63421d81f903ea 0x11862d985fe8877 0x310c24e8a7f0735)) (q (w 0x158c28c81ad0faa 0x7ae0f587d48737 0x2f1447d843b0755 0x146421989df0746) (w 0x19e434280470ac6 0x270422b83848867 0x10cc0d985d7049a 0x24d2219c9f508fa))) (q (q (w 0x8940c483a3001a 0x14645e0819f11e2 0x18fc4ca443b8ac6 0x118425083ad03f2) (w 0xd841b381b5070a 0x10cc21d85590aae 0x1a340c685630a32 0x158c2a986790d0a)) (q (w 0x7ac1cd41f9888a 0x7ae22281f9190a 0x18643fc846b0939 0x372433582cb03f3) (w 0xe6e2b58623035a 0x6b416581f905a1 0x5520fcc56b0c46 0x38b20aac1ad008e)))))) (q (q (q (q (q (w 0x55464c81e300aa 0x186460f81ad008e 0x7e412689df0ff2 0xd920fcc56b0736) (w 0x6b402381551932 0x22f464180630ad6 0x5562b581ad03f2 0x1f9c33c89a30fd1)) (q (w 0x5543ec87e30826 0x1204342815508de 0x33c144415597be 0x292c0b48a510ee2) (w 0x19e45b987e883f3 0x7ac3f187d90fb6 0x93434287e6849b 0x163c0fc424d8d1e))) (q (q (w 0x128407c8a1a83f3 0x27ec0e980db01ba 0x264207cc28b008e 0x20b417289ff031e) (w 0x93434780f90076 0xfcc43087b11076 0x218a144c1eb02aa 0xd9626382e58cf2)) (q (w 0xbd45e6898b0eb5 0xd940238325053a 0x9f441d87b102d2 0xec41682890522) (w 0x554126868f01f2 0x12fc5ca40f983d6 0x218407e876f0513 0x934347882d0d0a)))) (q (q (q (w 0x11e207cc0f9103a 0x1e2a1b2c37d09d6 0xeb6209839b94c2 0xb4430d822108e9) (w 0x11f407e8a8b064a 0x12c01d4433849a 0x250c4fd893e8877 0x1a9c42044458516)) (q (w 0x2054719883f0cf2 0x115e0f582990866 0x244c1b982a71751 0x2df4087807d02d2) (w 0x118603e84130a86 0x115c23083dd1c31 0xf7607c82990866 0x35c49b827d192d))) (q (q (w 0xf7622b824d07ba 0x1e9222bc3251aa1 0xc0446943f387e6 0x3e421983f30f6a) (w 0x5540f583dd0f52 0x41c0da845687bb 0x11145d783f381b6 0xf7401d828b008e)) (q (w 0x3e4126815503d6 0x74c22283f287bb 0x74e023828b13f6 0x74c01d8d1f0f4d) (w 0x209407c8155049a 0x223434781eb07ba 0x125207cc68d07ba 0x130471c4155851e))))) (q (q (q (q (w 0x7ae2f581be83a7 0x93621c847d089d 0x20cc30f89671135 0x21cc08043dd8d1e) (w 0x146429d819f06c2 0xf721f9c17f033f 0xdcc23344338cf2 0x165432640ef81de)) (q (w 0x118634c8b54888b 0xb12235c1470279 0xad406482c1038e 0x32417f812e838f) (w 0x23fa097c29d056a 0x11be2c786a91d9e 0x1cfc39a891d0d9d 0x12a23ac36b06a2))) (q (q (w 0x156422c85f51da2 0xd44110856700ee 0x1cfc38f83550942 0x2cbc4d0422197be) (w 0x88424acaad01ba 0x159c5b0422183aa 0x88424a83550942 0x7545ef80f9056a)) (q (w 0xf743538ec683ab 0x2f7c3428679017a 0x186c5d742218ac6 0x330440944959662) (w 0x33c07c82210f4e 0x7540068563092a 0x188c0ea88b117be 0x88612c81cc83ab)))) (q (q (q (w 0x75601d868f03a9 0x2c4055821d0121 0x2ae00c88768123 0x1a9c4168bbb1049) (w 0x27d43428bdf017a 0x87633c83dd0d1a 0x2f7c05e8bbb1059 0x2094251868d0d0a)) (q (w 0x19e41ee89f50d1e 0x1ea45dd87b0892b 0xf7410e84950096 0x1a1433c80bd13ea) (w 0x1a3c2518bdf0d1a 0x2aa025c03b03aa 0x18b444c40ab803a 0x75647f8824817b))) (q (q (w 0x2b1210ec6210095 0x209466081110246 0x3e40758161033e 0xf7403e888d0d0a) (w 0x1a34416821d0cf2 0x15620cfc04b0076 0x116457c855b07f2 0x315441243f980fa)) (q (w 0x51c1fc85130a32 0x1f40cf82210ea6 0x19e4446868d105a 0x33d46a1419f843a) (w 0x186437b88911b12 0x3741ae422181d6 0x232c6cf81a91d8a 0x884677875304ea))))))) (q (q (q (q (q (q (w 0x1164346882d008e 0xf7444680f901d6 0x1e9c01d821d0cf2 0xfcc4124221833e) (w 0x12c0cf87a70442 0x874342803b0d1a 0x67c23e8812833f 0x67e02584810096)) (q (w 0x11f440e833f1041 0x1a340cf804b0d0a 0x1a9c47188608097 0x87634686850866) (w 0x33f2025c19f0096 0x67e16081c70b2e 0xb0a0e3c5bd19a1 0x3e2097c27f025e))) (q (q (w 0x222a110c04b1306 0x12c13f86851302 0x884410404b81f2 0xe6c3da40f98d0a) (w 0x11f40a1841317be 0xd7634282210872 0xd741cdc68d10c1 0x1a1402580f90442)) (q (w 0x3e60c78c3a8097 0x33021aec2a70931 0xad406486c91842 0x9fc07582c30322) (w 0xfce3658e3487bb 0x222a1fcc1430f4d 0x12c3428221043a 0x876342839a8097)))) (q (q (q (w 0x88613f8df707b9 0x18d425a824f08a1 0x9ce1398b8c849f 0x1a6a1cdc9810f69) (w 0x1ed21eec60f086a 0x38a422744338d0a 0x60c18582aa886b 0xfe634783f8892b)) (q (w 0x264c0ef87870fa5 0x1d942578501097e 0xfe402587a70c82 0xfe6219868f0cf2) (w 0x19cc3da833f0f61 0x1612219c7b70cfa 0x293c01d44999606 0x13063098452893b))) (q (q (w 0x131603980d9021d 0x1edc219867f0f4d 0x10cc65587aa8867 0xc643c044d38f62) (w 0x29141528921099a 0x13a63138c7113da 0x34ac45783590a4d 0x1e9c01d88c502da)) (q (w 0x1eb43d08689163e 0x58421985bd0b7e 0x149c1df88ae89fb 0x2eec2c789cb090e) (w 0x1eb43d084fd0f6a 0x10cc32e85bd0b7e 0x16fc56e85f0877f 0x1426301866089fb))))) (q (q (q (q (w 0x3545928a5916ed 0xefc2f6450b9a66 0xa8417b85230a4a 0xe44505828315e2) (w 0xec1b5846901ae 0x1e7c546838f16b2 0x39cc5a186ed0a16 0x104c3d687a10286)) (q (w 0x131c26184c9097e 0x10cc32a89930872 0xefe20981430a06 0xea281c86d0075) (w 0x1294280428f851e 0x383417c87128a17 0x1436313899d13de 0x16fc26589210741))) (q (q (w 0x5cc4da86cd08ba 0x2e3c35086b70a1a 0x189c4ce80e901ca 0xe4c0168a748a1b) (w 0x147e039845d08be 0x21bc22f83bb18e9 0x149e0f986e30636 0xbe445382811d61)) (q (w 0x2674286851f0a4e 0x394075862707da 0xc94436803b01d2 0x1e8407080eb0f3e) (w 0x17c2286c4330f5a 0x124228fc5bf15b6 0x267417c8281158a 0xbc42b45278c4e)))) (q (q (q (w 0x14c61b8865a8a5f 0xe5a29ac2151459 0xea1cbc1a1081e 0xaac01d417782ee) (w 0xabe157803a8557 0xea156c2ad0075 0xc2c01d4305860a 0xac6158803a8617)) (q (w 0x37a159c2b30075 0x36c01d40df8532 0x37606e803a81b7 0xea0bec17d0075) (w 0xa64189428b8516 0xa36146803a8627 0xea0bfc17f0075 0x61c01d41838306))) (q (q (w 0x62614c8188830f 0xea2a9c92f0075 0x28e401d45559212 0xc26184803a8ac7) (w 0xea2b3ca250075 0x284401d456b941a 0x162e547803a8b0b 0xea2c9c9d90075)) (q (w 0x2c7c01d45999626 0x10b6216803a8b8b 0xea2e5ca8d0075 0x2fb401d45df9476) (w 0x17d65f4803a8bd3 0xea2fccbcf0075 0x32a401d45ff916a 0x18864ee803a8c27)))))) (q (q (q (q (q (w 0xea315cd850075 0xa6471946359aee 0x1916406803a8c7b 0xea32ccec30075) (w 0xa64738465b8dfa 0x19de459803a8cd7 0xea352cbd70075 0xc8c01d418d831a)) (q (w 0x8a6114803a8647 0xea271c4e30075 0xa6402f45518aa2 0xa66333803a80bf) (w 0xea333c9e30075 0x259401d4425884a 0x1aae5a9803a8d53 0xea35ac9a10075))) (q (q (w 0x1d401d400f801e 0x406080803a80eb 0xea0aac1550075 0x5401d422b8456) (w 0xee24a803a802b 0x198443783e91131 0x206c1ca44958c4e 0x296408746bb87c2)) (q (w 0x178c30f807a8d7f 0x1b7e0b182a28d8f 0x2072372c0790639 0xc5c66246f78d22) (w 0x1c4e67389a88dfb 0x32b238fc0d91bb1 0x17bc4d282d715b6 0x27b45228d13193a)))) (q (q (q (w 0x18723a0c6271242 0x10d230ec63b051a 0x2b221ac47b0872 0x1bc350463b8e02) (w 0x341c0ba406f8eb2 0x217a0bac58f0b2e 0x52c4284701921e 0x1da60708ab48e93)) (q (w 0x211a3b7cbe50cd5 0x212c42688351776 0x30cc71384668ee3 0x65c1088c928f17) (w 0x7ec32e878a8f37 0x29e415f479d81d6 0x1e8e61e8a44857f 0xea425584a514ad))) (q (q (w 0x1ede313864b0c92 0x40c34d8c790dfd 0x240c41047b981b2 0x350c3a947bb9062) (w 0x26a42f887a7082e 0x1efc343882c8f7f 0x1eec344877d147e 0x1efe4d488f48efb)) (q (w 0xbd46c0827d1109 0x1d7c68e8d431096 0x17c41de84170f06 0x11640078c710bde) (w 0x1f9c20f87bf07da 0x20c423f877d005e 0x8dc11f877d005e 0x8bc0f383190466))))) (q (q (q (q (w 0x17ac4d4447f862a 0xafe0cb82be8efb 0x2efa3dfc163196d 0xf0c2cf47c18b1a) (w 0x1f0e13e82ae8b3f 0x23aa3e2c43d1661 0x167a3e3c23b047e 0x7a44da87af02d2)) (q (w 0x1f2e33e881c8b3f 0x223e6c6070c91 0x58c0b3860b1592 0x219a004c2a3053e) (w 0x18c6cd41638716 0x247445184428f9f 0x36426380eb02a6 0x110e075879a82a7))) (q (q (w 0x36f23cdc7cb1045 0x2ba3e5c18f032e 0x2b431d82670136 0xc8c16840af828e) (w 0x1f4619e850284cf 0x1fc633180d1132d 0x140a054c4c70151 0xa2c19186671786)) (q (w 0x22fc6aa47f98eca 0x15843c581fb099a 0x14c45ad87ab0f62 0xf0c3fc879f01d6) (w 0x10cc68986270c96 0x1ea447a87a10f5a 0x20162018b088f57 0x17fc127827f0735)))) (q (q (q (w 0x108c0558a27180e 0x4341e3813f10a2 0x17dc23d84390eca 0x32843cf84dd019e) (w 0xe444028746849f 0xdac227835713ee 0x137412780e108ee 0x17dc3d8847b0872)) (q (w 0x10e42fb84510d22 0x176c2d0424f88f6 0x195418a84df013a 0x1d94219814d09a6) (w 0x1d1c1cdc41d09b2 0x271c1ab836713ee 0x128c2198bbb0f52 0x1ec451e87b508a2))) (q (q (w 0x11ec12788cd0d22 0x50471e43c78872 0xc45cd444f8e8e 0x144420e839b013a) (w 0x1a44067814b089e 0x93c21c847b119a 0x524288409d878e 0x12e41ab89f70e8e)) (q (w 0x93c04e87b51872 0x27623d86910f62 0x1a44677850d0f61 0xc0c10241498e8e) (w 0x14c427485bf0422 0x1ec2127c0eb05b2 0x1eb4127839b8d22 0x1e943cf88f50f42))))))))) (q (q (q (q (q (q (q (q (w 0x22ea127c433013a 0x132c2668c3d042e 0xdcc07783bb19f2 0x1e843d6879f049e) (w 0x10cc04e87a511ea 0x1fe42c98bcc849f 0x93c19281490602 0x2743d288f50eca)) (q (w 0x3ac18d414985ea 0x222421886e708c6 0x38e43c0424f91ce 0x10cc4f6824f0a1a) (w 0xdb43d687a111ea 0x1e041cd43c786e2 0x192c1e183c7117e 0x10cc0a48d130c4e))) (q (q (w 0xdb43d687a111ea 0x1eaa1e3c09d0f4a 0x7a41cd8527158a 0x13cc47a84330292) (w 0x2743d283730f42 0xe3406b810e883b 0x79c562851f0f56 0x189c279845d08be)) (q (w 0x1e9447a84330292 0x10741e3839b013a 0x119419887aa83cf 0x13cc2868ac50b2e) (w 0x23d421981491a26 0xe6c198c09d0f4a 0xdcc29341e783ce 0x16fc19887ab0d9a)))) (q (q (q (w 0x1bec3d88ac50b2e 0x198445f84cd0d22 0x192c1e181e710de 0x10cc31381491a26) (w 0x13cc04e87a511ea 0x1e9a04ec7a10f5a 0x19820a4c09d05c6 0x29ac34d41e78f8e)) (q (w 0x30f4544863108d2 0x17e45a182170f3e 0x39d450a864b0efe 0x12bc0a18b951526) (w 0x189c32a87a10f5a 0x52404e87a70866 0x262c25f8b588293 0x1ed41df8e928663))) (q (q (w 0x27604e87a70292 0x52606b814315e1 0x27604e83f90f65 0xc2410381830aa5) (w 0x1bd41bd41838ace 0x147c61b83ae8737 0x8c41d743bf8b6e 0x134441423195b6)) (q (w 0x318c23843af91d6 0xe6a1e1c5b70c0a 0x2cb42a7439b8db6 0x199424684ce878f) (w 0x12c6ad43f98cc2 0x16d4200441d8fea 0x32403786cc8803 0xc640f3406f856a))))) (q (q (q (q (w 0x20403f880883cf 0x1c1c36a4433813a 0x13341f3444f8dfe 0x2721f3c3e10b82) (w 0x23bc64044718c6a 0xa0414181670012 0x2614f82a30c16 0x12e607180e70d29)) (q (w 0x134e2ac8dc50ab5 0x39d40398a590169 0xab2286c113021a 0xd6c2814511829e) (w 0x79404e435b8bbe 0x149e19187d083cb 0x2722a7c6190559 0x2dbc3b0417f82fe))) (q (q (w 0x164e14782ae8acf 0x7a2d0c3330a05 0x1f5404e45db96de 0x28c42c788248bef) (w 0x1f622fcc2590d8e 0x31443046058d1e 0x107631b841c8c6b 0x27231bc30117b5)) (q (w 0x25fc41841e183c2 0xdac0c789308dab 0x1b9e07585570ab2 0x33e4162836b01f1) (w 0x3ac373895f062a 0xb5c59040f98b9a 0x13ac2728c8e8e8f 0x1dfe1f487188ecb)))) (q (q (q (w 0x2b323cfc47f1b19 0x12c40b47a18826 0x166c0d08b168f4b 0x2104536884c8f4f) (w 0x1f5a3d4c86910c6 0x1e6421d47ab805e 0x1eb634884a08f33 0xd3c3cb86870941)) (q (w 0x27460783928f63 0x1c3c1b5801f124e 0xd5c1aa84a10ab6 0x1cfc1a7815b0e1a) (w 0x85c57547b38f5a 0x2a9c29689b51be6 0x10ec38781690f7a 0x12843d98569013a))) (q (q (w 0x1c841ab871d020e 0x14b63d6873f0f62 0x1aac0a1806915bd 0x1c341718d3d076a) (w 0x1eb439f8439069e 0x142e45f850a876b 0xd5c38783b5003d 0x1e6404e87ad0e7e)) (q (w 0xd5c3d8852d0e7a 0x1cd439087ad0e7e 0x1c3c14b801e876b 0xda4599808507a2) (w 0x1cfc1ab84a1037a 0x312439d42978f5a 0x35842b481510e5a 0x1a41c983710f0a)))))) (q (q (q (q (q (w 0x56c1aa81470166 0xa5c04e8277069e 0x7c1e88b330942 0x1eb439f83570e1e) (w 0x11641b483a3070a 0x1a34250401f876a 0x12842b087b282a3 0xbd45ed4297803e)) (q (w 0x5742c680d70562 0xd3c3d6873f019e 0x12bc39f43698e1a 0x3b4c32543b58f5a) (w 0x1c3415882f5076a 0x57621c834f02ba 0x129431482eb119d 0x364351872b0742))) (q (q (w 0xdd4206815d01a6 0x249c0df873506de 0x3b442b7809d0832 0x33c14b873d06d2) (w 0xd1438e81070942 0x14743d6873f06ae 0x7420aec34f003e 0x2720adc15b0ade)) (q (w 0x1c34250815b1c12 0x1eb439f801f069e 0x1a1c3cb401f82ba 0x7e1a784a1003e) (w 0x56e25086870e49 0xbca0aec04b1b69 0x13ac60541d1852a 0xa5e26e8764852b)))) (q (q (q (w 0x31a175c04b0fa5 0xa2c6f840c78746 0xd3e70b8ba285e7 0x30b2139c01104e5) (w 0x11c27143698b86 0x2ee1a580ba808f 0x295a1a5c57f11cd 0x8d411843b58afa)) (q (w 0x71e2df81c68463 0x1d20bac57d02e9 0xddc1f340758682 0x9ae135809c846b) (w 0x272136c26d0139 0x5dc04e426f84de 0x986130809c82ef 0x27213ac2750139))) (q (q (w 0x15c404e427784ee 0xdde2b7809c8683 0x2721f3c5650139 0x9e404e44e38ad2) (w 0x996132809c84f3 0x272131c2630139 0x20404e41d783ae 0x1fe03f809c8103)) (q (w 0x2720bec17d0139 0x69c04e41a5834a 0x6a60d4809c834f 0x2720d7c1af0139) (w 0x5ec04e41ad835a 0x6060c0809c82f7 0x2720ecc1d90139 0x77404e41ab8356))))) (q (q (q (q (w 0x76e0ed809c83bb 0x6da04ec1e30139 0x6f40dc41b7837a 0x62e0de818a8373) (w 0x15e20c4c1bd0311 0x6f42bb41e3837a 0x2160de80848a5b 0x13ea03dc5e300f5)) (q (w 0x15f408a41bd8afe 0x13ee1918502822b 0xf1206fc0df138d 0x344a16bc7b705ae) (w 0xb5c2b2c2ff0f7e 0x1cb443789ed047e 0x1c741c784ed097e 0xd4c1a88107068a))) (q (q (w 0x37c647815b056a 0xe9400f807d0b96 0xddc28e83ab0762 0x8fe25085610e7a) (w 0x14fa06fc0df0e7d 0x1cec66681610bf6 0xddc2b0873d047e 0x8fe250801f06aa)) (q (w 0x7c1aa8de11999 0x12fc5ca829685af 0xd4416b873b071e 0x56c11f83a506a6) (w 0x6dc760838e85af 0x155c39685b50496 0x12841aa8cdd0ab6 0x8fc1a9835102b6)))) (q (q (q (w 0x6dc16b873c836f 0xb5e0bf853c836f 0x173c2c6801f0c6e 0x8fc1d883ab06aa) (w 0x6dc16b80df02b6 0x37e11f801f06aa 0x14e429e82250311 0x8fe13b809c836f)) (q (w 0x1cb21d2c1ad0ab5 0x19f425043ab8c86 0x1cfc25783ab0763 0x51c2ed43ab82b6) (w 0x9dc17a88910686 0x56c250872d11b2 0x10ec0bb867d0e7e 0x12bc1d5873501be))) (q (q (w 0x56c39f81590942 0x35ac56382a281bf 0x128c303898e8757 0x14fc2c6864d0c92) (w 0xb5a1d5c3ab02c2 0x2854396453986ee 0x1b3c1a885568ad3 0x1cb41aa84a10b9a)) (q (w 0x15be0d682d08aaf 0x102c7304571864a 0x56a0e6c1cd0392 0x138c2ab457785c6) (w 0x15dc39f45798942 0x54440445778f5a 0x1eb40a1873e82a3 0xacc067850c8bb7))))))) (q (q (q (q (q (q (w 0x19f439688d905ea 0x128438e834501be 0x1eb439f8577095e 0x172c39d85db02b6) (w 0x1dc1a845db8aee 0x138c2ed8355074a 0x1a4439f40778942 0x15e403b873b1892)) (q (w 0x176c39a84a109c6 0x10c458883f08af3 0x33dc4aa84670cba 0x1454501837101d6) (w 0x10c43fe87388bf7 0x24941b883f10a52 0xe845c78cee87e3 0xfc45148a690e0e))) (q (q (w 0x1cec3a78395170e 0xdc45bc8b070bf6 0x1454083871d068a 0x1cd40ad85790e7a) (w 0x2e1c1f845298bb6 0xdc45bc8cdb122a 0xd142ab873d0a2a 0x176c39a815b020e)) (q (w 0x24122abc7210a52 0x114c26083531c9a 0x19ec39f84830082 0x7c250869d0b9a) (w 0x14a40a885db0c3e 0x1cec2ab872d0e42 0x1a4406f82aa8083 0x12844fd8d39015a)))) (q (q (q (w 0x37e2bb873b0516 0x8d4260ca691a41 0x1cf428a8199124a 0x10403e8a7101be) (w 0x1cd40ad871d068a 0x10639085290bb6 0x4c432883e5049d 0x32ec4f98c67123a)) (q (w 0xd2a06fc627098e 0x8ec305824f96f2 0xb1416084cd0996 0x41c1a2888118e6) (w 0x1cb422180eb02b6 0x14a42ed87350762 0x1824218824e87cb 0x1974233846306da))) (q (q (w 0x3ac0ad8107068a 0x93e18c85db0e6a 0x166c2abc4b11429 0x102c0b28aa68af3) (w 0x93c4f6857918ea 0x110c1f28319062e 0x14a402083b10e5a 0x1cd40ad871d068a)) (q (w 0x198a020c7210bb6 0x29a437f844f0282 0xaa433e872d12ea 0x106449283950772) (w 0xd140c6873d06e2 0x1f428e81070e3a 0x15dc020853902b6 0x1cd4250801f06aa))))) (q (q (q (q (w 0x128c2b441658bb6 0xd4c1a8845519ba 0x15842c6853d02b2 0x330439e80cf1a8e) (w 0x14e40b2873b1cda 0x15dc2ed87350082 0x56c250801f06aa 0xdc42628c7a803f)) (q (w 0x1dcc2ed404180a2 0x16a45df41598066 0x9b404080b282b7 0x6b44ff40898112) (w 0x169c1b0854082cb 0x57e21c815e849f 0xccc1c280630e89 0x19a4433426d874a))) (q (q (w 0xd1628988490cfe 0x1d741a8ce591371 0xe8c1a285ce86ab 0xd840af881f074e) (w 0xf5c348885f096e 0x10f424443458902 0x25c173801f0272 0xd8425b8eb30626)) (q (w 0x22441a1808f0796 0x2e40eb81d902f6 0x1a241a287930a7e 0xf5c348850f0a0e) (w 0x19a20ecc48106c2 0x19fc43381d90a26 0xd840af881f1092 0x1204348885f096e)))) (q (q (q (w 0x219c5cc813883b3 0x2fc3c9867f1122 0x10f422a80bf8182 0x169c2d7801f10be) (w 0x2cc1ec808100fe 0x207c0a682750846 0x120425b836102be 0x26403f8eb285cf)) (q (w 0x36c130808f02a2 0x161401d8667015a 0x5fc29f86190ad6 0xd8425b83d903b2) (w 0xd5204cc4810f26 0xdc41d380991b4a 0xd840af881f1092 0x1204348885f096e))) (q (q (w 0x21241b883548133 0x2642d5876b05ce 0x57c40f869110be 0x120442484b706c2) (w 0x99c04b81b88133 0x141c6ce8a2f027a 0x1f943c9828b0cce 0x53424088491cda)) (q (w 0x53405f801e82a3 0x207c0db8c7700be 0xc447240bf82be 0x28b443340338066) (w 0xcc059867f04a6 0xccc0a68151017e 0x212473687e50f26 0xd54240815f103e)))))) (q (q (q (q (q (w 0x1dac2d7885f0a5a 0xdc42c685a70792 0x207c42480990d12 0x120425b836102be) (w 0x2fe01c808e8067 0x14fc63b8037011d 0x1b942a94037817e 0xf6401b8223044e)) (q (w 0x1d741aa885f0842 0x26473687e506e2 0xd840af881f1092 0xde0198481096e) (w 0x12042a086910a59 0x2fc0c48150817f 0x22c1ec808d0666 0x1f9401980370846))) (q (q (w 0x207c3c980991cda 0x212425b836102be 0x1bc404940338902 0x1bc42038a0a806f) (w 0x1b423486a30dfe 0x98c5b3408b80e6 0x2666ce82d0811b 0xa34160827114b5)) (q (w 0x30743f240bf84fa 0x57c40f8033031a 0x120403e84b706c2 0x1f460e881e82a3) (w 0xbc42838138836f 0x1c4a0ecc3250c7e 0x612113c85305aa 0x1a6c11382070b5e)))) (q (q (q (w 0x6d40d9801f0042 0x201c3c98361031e 0x26541d380c710be 0x2b7c22a41858a32) (w 0x7640c282d30c36 0x3a40728895064a 0x1f9403e84f301c2 0x207c0a8863d036e)) (q (w 0xcc25b836102be 0x19fc0888481074e 0x2c043f2415180fa 0x14f42d7816104da) (w 0x5441f385cf05ae 0xd840af87930746 0x14641d38481096e 0xdac6fd41518066))) (q (q (w 0x6bc351855b0de2 0x115421e83530086 0x33c08480d901a6 0x201c3c9827f0542) (w 0x61413687e4830b 0x14f42d781610302 0xe8c1f385cf05ae 0x1e4c1b0851d076e)) (q (w 0x58a0c2c519074e 0x163424081638cfe 0x207c31e886507b2 0x120425b836102be) (w 0x88c0c441b38066 0x14640d983d70a7e 0x12040198151030a 0x62625b836102be))))) (q (q (q (q (w 0xe61eb80390a7d 0xe41ec858d02c5 0x18f443285190312 0x12dc1b0815f103e) (w 0x2bda01cc0330902 0xf243ae853f04b2 0x217c28c80391b4a 0x61403e83a7018e)) (q (w 0x12dc1b0815f02a2 0x115201cc4810066 0x39043ae41638d6a 0x7c503813f0282) (w 0x58c21e81870a66 0x16ac3b58e8f08aa 0x6141d380c7103e 0x6343f2851902a2))) (q (q (w 0x57c24080330072 0x3aca0b1c4b706c2 0x18402a855f048a 0x118c1b584bf027a) (w 0xd4c04b80eb12aa 0x62609f842f087a 0x22440c48e8f08a9 0x1e4c1d1808f0cfe)) (q (w 0x6141d380c7103e 0x6343f2855102a2 0xe4114815f0902 0x14640b184b707b2) (w 0x384a019c3610066 0xe9c0a880331b4a 0x143c1a140338902 0x25542a2891a8073)))) (q (q (q (w 0x27c2047c60901d6 0xb4416783150c32 0x5460d68e2301c2 0x2aa0afc18103b9) (w 0x3fc16841638966 0x30044fe41858356 0x38c20c4c439139a 0x43c1418d05009a)) (q (w 0x1f40b48c9702de 0x95c06b816f9322 0x20b441487ef154e 0x13c08741b382d2) (w 0x2e7c41640498092 0x6044b541b5904a 0x1f420c0c3e70a32 0x229460641b7864e))) (q (q (w 0x88e1b389b283b3 0x4f2113c3c30c1d 0x2e9a114c477007e 0x180404e42678872) (w 0x792138c2d1059e 0xac11e426f84de 0x1b1442e42e7805a 0xc4e17c8e2085e3)) (q (w 0xcce23283e308c5 0x7821a2cc451aa9 0x86c0ee427184e2 0x1ba476a421b8596) (w 0x2784330889313da 0xde21a9c6270a2a 0x6941794355898e 0x792179c30b015a)))))))) (q (q (q (q (q (q (w 0x69c02b820702ee 0x138c0d48da28617 0xde60cb893a86c3 0xe161bb817f0a81) (w 0x2c1c1ca82a907e1 0x14541b8874f16f2 0x212c73687e68747 0x11441e68162874f)) (q (w 0xc2c0ee41638bfe 0x64009801e8763 0x1c7c5e54013803a 0x66435860d0862) (w 0x20a00ec17b02b5 0x7940ee8035035e 0x138c28c817f0a72 0x16b40bd853a82b7))) (q (q (w 0x87c11281e482f7 0x8960be82ae843f 0xf0e0d580ff0d51 0x15ca1e4c20d0f19) (w 0xf2e0ed809d02fe 0x322a1e6c18f1439 0x16d433743d78476 0xb9c0128a5287b3)) (q (w 0xf960708c50804b 0x32411cc2390219 0xccc268440b856a 0x9ba199c62908c6) (w 0x144c4d8426f82ee 0x108e109864c8843 0x110e14f8e910219 0x8f418982ff1bad)))) (q (q (q (w 0x50c739446391aa 0x942098dba88cb 0x272240c2b50192 0x99627182650352) (w 0x6bc03f80fb00cd 0x1434d40678706 0x18c13840058d7a 0xf9c4df84d300b2)) (q (w 0x942031c1ad0a32 0x6a419c809b04c6 0x37a465342638baa 0xb1a138c1f5066a) (w 0xb44166866f0f2a 0x343446b427184e2 0x9c630a8270866b 0x2b420dcc2490371))) (q (q (w 0x186c0bc43398792 0x2d2407e8615113a 0x3a2418a83d882f3 0x81a1ecc197058a) (w 0xf941ec44898c3a 0x1bc0ba842287b3 0x2404425406f954e 0xf9614684f082eb)) (q (w 0x24542f881e31b81 0x96420b86c71352 0x1acc52642598c3e 0x108e57084b9020a) (w 0xb14161828505e1 0x17602e81b8850b 0x198a0dcc7110665 0x384630433381a2))))) (q (q (q (q (w 0xafc16285b506d6 0x191a15fc19706f2 0x1b2210bc64b042e 0x248c54e44d18d7e) (w 0x1282269c36b071a 0x4a278c07f0102 0x18423c4507896a 0x3d400f450f9a16)) (q (w 0x4400b801e8a53 0xa2c11240118036 0xcb42ee4017867a 0x6e008826b04c2) (w 0xe1c68580590795 0x143c02a83ca844b 0x1002287c22508f2 0x94c13a8c8d0856))) (q (q (w 0x18402d80550796 0x10e430f837f08f2 0xbcc24e81b680ab 0x51c4b7405b8516) (w 0xe5402c80790ebe 0x104c1b5803f070e 0x3845f540599062 0x10e4418805908f2)) (q (w 0x1f6202cc01b0ce6 0x6de4c1806185c6 0xcac416405980b2 0x166339805906ff) (w 0x39cc470812b121d 0x116441888570286 0x19cc1ed80c90caa 0x19cc1bf81b700b2)))) (q (q (q (w 0x9c416640598cfe 0x4ae19380fd0022 0x5fc0ea405980b2 0x19dc15782f502c2) (w 0x6ea0dbc0db051e 0x143c4b783cb0136 0x1d7c1ed8275028e 0x12b40348079133e)) (q (w 0x23842828b59090e 0x20c442b84130286 0x10e432a84590c3e 0x16406486730cfe) (w 0xd405c85728377 0x17b40ed81dd0b1a 0x2b433785b50496 0x5f415986ab0b0a))) (q (q (w 0x11e407a84a101ba 0x187c00d82250a1e 0xd6008832d0872 0x441b585ff0ec5) (w 0x1aac2ec80ac8173 0x128406e817d0bd2 0x1e1c05c847901ea 0x10e4209803500aa)) (q (w 0x4402c86730cfe 0xacc278807480ab 0x105c06e817d0ea6 0x143c01a84a10806) (w 0x19fc21c861f0036 0xbd40da401b8022 0x3741ab85f506ce 0x97c3c384a10c26)))))) (q (q (q (q (q (w 0x6ec02a81b70036 0x164339867f0872 0xd6008805a8037 0x9d40a389510a15) (w 0x23dc3ad83df133e 0x50c5b78b951cea 0x213c4168861065a 0x19fc32a84590036)) (q (w 0x16401a80c90ce6 0xd60a28d408037 0x2a2447583af0901 0x19cc03087e680ab) (w 0xc540c782dc80b3 0x11e407088831236 0x16e21c85d306fa 0x17c411983390fe5))) (q (q (w 0xcb432a866f0b6a 0x392c11987e08173 0x238446a84a7133e 0xedc0a180d7121e) (w 0x15405c86390156 0x269c32a84590826 0xcac00d854300b6 0x16633980c900b2)) (q (w 0x1643ec89831061 0xe4a02cc67f0ce6 0x1a40ed405b88d2 0x6c19381788157) (w 0x15b44cf405980b2 0x121c25184ad041e 0x8ac0a188e10a0a 0x32432a845910ae)))) (q (q (q (w 0x1642098d310826 0x10e400d8c110ce6 0x98c05683428173 0x441968275028e) (w 0x50420b8b5882f3 0x10e405c875300f2 0x2e600d805902f2 0x1d6c4168b6f10c1)) (q (w 0x6c33981790172 0x37400b40b980b2 0xf0c3b986a900ee 0x23340b14017835a) (w 0x10e423d84db144e 0x16400b80b90022 0x246a00bc67d0036 0x26644b1401b94b2))) (q (q (w 0x122203bc63100b3 0x32fc28c80150352 0x260c3ec40b98022 0x104c0a1890682c7) (w 0x21820dac0170872 0x6d60da81bb8ce6 0x6d40eac6731061 0x58c131c2e30497)) (q (w 0xdac1c7424b8496 0x5c12584391226 0xeaa0ddc1d50376 0x4ac12541d58a32) (w 0x292c0ea88248257 0xdac49383570602 0x20b40dd843908f2 0x3f40958263002e))))) (q (q (q (q (w 0x6d2095c67d0496 0x126417841b58cfa 0x3d40838021033e 0xcfc3f1402181c2) (w 0x249c0388574820f 0x2db440084d301c6 0x1f421c890712e2 0x5c22c843b0a3a)) (q (w 0x3240da81070286 0x154424441078256 0x26c71480130a32 0x11e409e83ff007e) (w 0x41a0cfc0110872 0x41e09585cb0cfa 0x18a4254899b06bd 0x1a8c1d089270dd6))) (q (q (w 0x101c20784d30972 0x241c088807101a2 0x20a421c898d0c62 0x1f43ec88310fde) (w 0x5c339867d105a 0x3840cf41b5820e 0x3ab44f78285104a 0x189431c820b04aa)) (q (w 0x65c6668cc7057e 0x20a432a882707b2 0x1d4c03e8147065a 0x1f6433e882d0bf2) (w 0x4ac3398831002e 0x1afc37f41bb820e 0x5ac32686290246 0x20942c7899b0a36)))) (q (q (w 0x83c2518497033e 0x24541ab8407081e 0x4e41b585ff124e 0xcb43f7882908f2) (w 0x20b42fc8753028e 0x6ec60881b50cfa 0x19cc418812b00fa 0x10e408387d9002e)) (q (w 0x1d643be416b8022 0x2b64029864d0042 0x34406a81250246 0x30440b580e1021e) (w 0x19f441681b50376 0x1f64339883100fa 0x20a400b84390caa 0x10c1070fde))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,982955222011022847953982242820),(4,2292174759633242354063866572644372),(5,17047003262),(7,1135024762164027444),(8,163),(9,14631420108),(10,1085494519158644788),(11,1148539965199556648),(12,2150190462048136699010205729857577),(13,14647012062340917280772),(14,1085494519158644776),(15,9798992004),(16,9408848405968622895225),(17,2147663877),(18,508960087898234885),(19,37936372719621),(23,16979533911),(25,1031448024290271352),(26,6509723665),(27,1837523628246237188),(28,1013429225922199728),(29,125906028175412),(30,990910125454729349),(31,15436669071),(32,1764745442952505436583216841670674),(34,6509740049),(35,72544109497576520995094580),(36,4764893191),(37,2040039),(41,68727060791341),(42,34155917976787563340800040),(44,1823994136660017158),(45,1787967539537002514),(46,126455045546025),(47,10000326709),(48,1008906380478169141),(49,9408879935014238085160),(50,1148550411634647175),(51,1040449721154461736),(53,262470492369526738817313480736),(55,1393950400152149279982808312818923228065054724),(56,2751725573),(58,7674696804062920245300),(59,222655534260256),(61,1117018609252900881),(63,79723788034088),(64,79723788017704),(66,75325540171817),(67,4685950429613470965801),(68,7674624745369370665000),(69,2292174758727433505135374113062921),(70,7674633752568625463336),(71,463925193283657781),(72,62871669612198455084646532),(73,1459221259547115524),(74,8523702366),(76,9150440845105593090168),(78,1044931881714384936),(83,47832447131655),(84,572025878663061570),(85,792724804888494089),(86,103915527094324),(87,8154397733216836526132),(90,119688342092277902438055968),(92,77077913371533559988650024),(93,32040039488516880866050069),(94,2576170584953502769928000296812610),(95,465519560179196473558197239830),(97,130306959990909),(98,572019281996030039),(99,1085494519159013581),(100,1491011),(101,571990141984759834),(102,38387195238944507204919318),(109,10000425012),(110,10000310324),(111,2576175538527417607283763155845175),(118,15905955972),(119,51682885427207),(124,77077913376038259933241399),(128,8560320693825529217076),(138,172884214057994751550442673791004609822764),(140,118210050556051),(147,1035927981531652233),(149,9408848405968622395445),(151,2535563660369472862852026797801476),(152,563017030140936269),(153,1013430327178879126),(155,986406527840714899),(164,436896447284609077),(167,16980090932),(168,8523219990610918957096),(169,38386973832958183658029077),(170,103365100068916),(171,10134233096),(172,7932924201697455186054),(173,72846304058964542944084008),(174,16711139430),(175,8560320671284064198696),(177,1008906380478513205),(178,1148544910854864936),(183,262473816140659328914825748500),(184,10773132750418941878293),(185,10773348923201055662084),(186,9298194909237321531433),(187,95118829191208),(188,1148544908303695912),(189,9335097462319832473640),(190,90718635196456),(191,125905154768936),(192,127008962027560),(193,76473007537181201152524340),(194,968378385771323432),(195,125905155432500),(196,8486475169636157939862),(197,1026915284114505769),(198,127008962437172),(204,463926292795170823),(205,572013781216280623),(206,60480052191239),(208,68727664648261),(209,10847144912193109417990),(210,100617059360808),(211,96218475716648),(212,127005338427432),(213,100616522227752),(214,127005875298344),(215,127004801294376),(217,72543813773139114908360745),(219,67705269804188986662879272),(220,970583076575296010303868387350),(222,2555860942179922658157416654684178),(223,5369266217),(224,3691151367),(225,8456732784),(226,68726724763669),(227,314474553079813667132507963450),(230,2535578531065519451496867065626632),(231,1031446924644434117),(232,16980074643),(233,53332421566486),(235,128104984256552),(236,75263564979018138305568871),(237,792724804889280552),(238,1044931881714614312),(239,1121518367771648162),(240,1044926384022028328),(241,1117024664621449257),(242,1044931881580167208),(243,572024226576769071),(245,508966685840384041),(246,29140346839060),(249,1806001728584532012),(251,118209782366374),(252,7969556451925133008937),(253,8560329651539981877303),(254,2150175607069896729350564233797636),(256,68727060832288),(257,279807698249605407915045617680),(258,262474118076930293647676858374),(259,102266259734690),(263,120960709066900),(264,572018181410316326),(267,68727664771117),(269,574461306725703301763538632744),(270,16711123056),(271,1067480666646577192),(272,37782842964545845244370985),(273,1031443076353261701),(274,614090803521155618943298601000),(275,534855081420111061080647417906),(276,69521425955105634350530710),(277,1134989028707237940),(278,32038674262801896899411984),(280,69825900978223),(282,572025879065714767),(284,14647012062340917231636),(286,30240126828564),(287,1085495064686297128),(288,68725651234869),(289,2555893131946080440841698588114990),(290,1144046262788145329),(294,136903963369668),(295,1085495068914720932),(300,8855477553422544478225),(302,572024229395554336),(303,999917328870793351),(304,11879702568),(306,1085494515534463016),(307,1035946675980648582),(308,139654150996092),(309,11879686184),(310,4706091024657542326575001849053224),(311,8892375573758436868136),(313,72845455315073572302602373),(314,11879456808),(315,16174686248),(316,132503030603816),(322,38085074275327716654104598),(323,38387305946415151916163113),(324,14966300769),(325,12282388532),(326,12550823988),(327,12013690932),(330,118761685901447),(331,122609976574048),(332,8449455543861774262324),(338,69826370822199),(339,1769950940997263366),(340,56630687965263),(341,103366039732276),(342,103366039601204),(343,97867541938228),(344,846774597487591476),(345,103365100077108),(355,8191322751510859112615),(356,563009333156831302),(363,8560320698773867495464),(364,33539064520726),(365,508960090381574231),(367,17614360195764928077464281604348329988),(368,109408789782566),(369,8389402677),(370,136905304817776),(371,37936842579973),(372,8560329705974398378119),(373,136904097587406),(374,1040449723704950919),(375,124258908332187),(377,851280945759027240),(386,12685107252),(387,968389376189669417),(388,1139514621251829812),(389,574460399773034631962852491304),(390,1080932088410931287),(391,8855473039376483336224),(392,7181475876),(393,68723436593172),(398,3556909064),(399,100617260728470),(401,1031429330310545460),(408,64987510873690422619807752),(409,14647106643979600658453),(410,168798831427561744202300463973239615766572),(412,38085332759447022556651566),(414,1080982120351064196),(415,8389533793),(416,136904835899432),(418,11419342040930033483032814816905422287905889902636),(419,123314603001751481291939888),(420,131949919002691),(421,277332120254960645426268094510),(423,100616992293014),(424,9150233644884560494609),(425,21104029996760417836154294109888528428),(426,572013784035155975),(429,1080968376455561268),(430,2068969204282341653213843757899782),(431,1459221259950268420),(432,1085494518957334568),(434,1040449725517127830),(436,572013784303329327),(443,132506789388328),(444,495452588020785193),(445,12027736550504988786756),(448,53332152868872),(450,8892393618947298459688),(453,69827377856565),(455,999917328870719671),(459,563017031214538760),(460,103915861745684),(461,2150187984959095424155178775380034),(463,140202094854230),(464,15053020595190753755202),(465,311998672964313385240023810102),(466,8560329705973257527336),(467,9298194941127789568041),(468,572024229798355023),(470,65289927304959721205997600),(471,34088551882759),(472,574460399773021121163970379816),(473,7181353014),(474,277331515718263861816842534956),(477,69827377602630),(479,572019281995890735),(482,3910993502292410744876),(483,67103352950386161659199511),(484,62127776178221),(486,91816603738199),(489,490925348289355796),(490,572025875709927444),(491,274854727395639739822861770758),(494,982961267046061886760135213060),(496,69827377635407),(498,1017933926738911284),(499,128108608659496),(501,1842030525603495980),(502,69826572378191),(503,504463087085592613),(504,2555860939762476887834575279505412),(505,262473514794756239832709087236),(506,8523395679932774629508),(507,9408965495159814340742),(508,105785695184723516353790014),(509,1139537163924217958),(510,1139533865389334624),(516,727941992360327176379422801926),(517,1787959292192882708),(520,508967237811183693),(524,56630687858729),(526,567044548113810797914298974310),(527,68177841807427),(528,1044961018638082147),(529,247607957162475754192420134933),(530,9335083949869669654580),(531,572019281996062765),(532,1080987069898653895),(534,125358822285364),(537,9150242665829321605160),(538,8449622216636043550926),(539,1751949738842415122),(541,1026874047126208553),(543,1013430327178879111),(544,70126220964835477874401430),(545,7010586939730344280084),(546,563012082002927676),(547,130300651741281),(551,18611342124023834695230299157373141008),(555,12282282119),(557,262470492037476332792856092678),(558,69827377741871),(560,252565762797351157964002607108),(561,2535563673969962174541594146013188),(562,7584096333),(564,218257487446025),(565,999903580948406414),(566,1787965339506745350),(567,7969660041314437996604),(568,1031427681042202664),(570,4706091024053079385222146354610231),(575,4686031507602916499503),(583,9298167939327409668244),(584,247607957346947703477348139014),(586,2576175536713659888931101622157374),(589,76170812710020874381303895),(590,103366039478324),(591,139105066508434),(606,67625804152854),(608,1416241616946128259159331978041594020624482310),(610,3556950021),(616,2150098843603716468584699861729284),(619,1013430327178821792),(623,1013423728363749521),(624,572019281996005414),(625,132506789404712),(628,314474553079809161883411824695),(632,1080944184649654312),(637,1031424930854649908),(638,572019281391910959),(639,171521090464356158835883649262087309901865),(641,104465886789684),(643,139103053660364),(644,69826371149886),(646,38387305919393554151768084),(648,139100167503924),(651,213861857525859),(655,572024230469304367),(659,72543998754038045528326196),(660,118207634522244),(661,1139548160517578940),(662,1117024664621465641),(663,68177841971287),(664,69825901289527),(666,4685981958108189401125),(667,81920126541879),(668,8892362092100639424552),(679,124807187431476),(681,103366375276596),(682,100615381483572),(683,69827377856589),(689,140200014692404),(690,4686035973815725793288),(691,1143993478646046817),(693,124807187562548),(695,1040435979809374248),(696,127005875159080),(699,80273342496821),(700,69827377799245),(701,72846377607241261506478216),(707,47832447131680),(708,37480722248663321169739820),(709,1117010913141375028),(713,90169886793780),(716,139100503048244),(719,110016861775403971802210345),(720,824253300681654324),(721,13429788191944442740780),(729,1135039063399170220),(738,139100503179316),(739,13503521126143398363182),(740,13503584177088541343790),(741,14429904948),(751,104465886666804),(752,2617507847),(756,8117513251717976735796),(763,136904567357480),(767,896305396288897076),(770,136901412257846),(784,5460799257900634308660),(789,8264807945942893772852),(792,3691249671),(793,8389361717),(794,76171181644902347901247575),(797,7674764372901878702132),(798,139103723774005),(802,571990867366727629550089830422),(807,1139536614974398628),(808,69825297080375),(811,1000293939306824141793743487026),(812,100608803864584),(813,127558717841460),(817,14647106643979600658450),(819,125906027847732),(820,572019281996038231),(821,83023128199221),(822,1117016417478754424),(827,12617670708),(837,100617059352726),(842,1751936540138848260),(843,103366375375008),(844,1769950938648330244),(845,1787965337157812228),(847,1751958533056086060),(848,1823994134176776196),(849,1842008532686258180),(850,140200014569524),(851,69827377766487),(854,3252503),(855,25994340335139282386731012),(856,53332153065480),(860,283753167957860360),(861,69827377618952),(862,3252519),(865,3350823),(866,1769972931565568044),(868,1783483730447679532),(869,14352044320389790793794),(870,1819512527466643500),(874,9298167872246394560532),(875,1085494518219399313),(876,309519165886922851918186823735),(877,14499618272979467206722),(878,14794766178158820032578),(879,270245117720600596),(880,139103053660256),(882,434193),(883,8781695141208056848439),(886,3252549),(887,3318085),(889,3187015),(891,123709420339286),(892,56631425687559),(893,14942340130748496445506),(894,21103644531930654356122563617545666566),(895,14610298737421724516418),(896,9150665990447714500640),(897,218259904036963),(898,216060880781411),(899,2271892347914856037619194541916176),(901,2662693),(903,6510116881),(906,567510184340676663),(907,3318111),(908,33854018585804027250196524),(909,3285359),(911,29140413915141),(915,1085494519158989007),(921,3557064723),(928,38388006967750141965844546),(929,139103322169492),(931,69826370838587),(932,123709823836368),(934,69827377520690),(935,3800470679780835377161),(940,2150098843603716459575852614696964),(947,7584096350),(948,15101255703),(950,572025879736737840),(951,8117540285410570313781),(952,76776087785532471915626588),(953,118209782268051),(954,1031448572636463213),(955,110621398517234025747955790),(956,4686036006805168758850),(957,572024229395554372),(959,33854018585813373099032620),(960,21104030014092484674631916113218715694),(961,307042076661112988414421516332),(963,138553499295951),(964,68726255394893),(965,70126220505419381507285014),(967,454893802491289620),(968,34156065568772145859969028),(973,117656200806486),(974,8560329651541592694839),(975,38387970114800438842490927),(976,4686036006804967432289),(977,21104030006664844438919634463823945772),(978,136903559790678),(979,563017030543646797),(980,76776087785532471915823172),(981,1139528365683712054),(983,68726724976693),(988,144295842370696156140246871918623695454214),(989,1134975282261442614),(992,1085494519158571117),(993,90169886015539),(994,1026939472229589124),(995,61026586763311),(996,47831507435527),(997,614090199131996715687700930599),(998,68726724984883),(999,896320791733747847),(1008,62128782958640),(1014,2150098844208105591415721020260358),(1016,15091224629179664637984),(1017,4026982453),(1018,1117012568181407864),(1021,132505513459798),(1022,123616465476733269268643844),(1023,222655533981702),(1024,30239321489415),(1028,1116972980930379896),(1037,69827377619015),(1045,2150170654704944627616123445100548),(1058,62129789599789),(1064,1013430876867526816),(1068,88859811120683203371794438),(1070,1765480327390117934),(1079,69827377741886),(1080,110621398472192531379150926),(1081,1135039063399170237),(1082,56631157776406),(1084,1071984270166614182),(1085,572024230469492798),(1091,62127776047141),(1093,138555176222816),(1095,138549270642784),(1096,12819202210),(1098,136350247354464),(1099,16711139452),(1100,262472306053458114634320543810),(1101,8456732792),(1103,140200014921878),(1104,1013428677844287511),(1106,1004372544281518183),(1107,68726724984891),(1108,572025875844210733),(1109,990873288660639780),(1111,262470492037476332793191841836),(1115,104465886789779),(1119,68725852823612),(1122,69825498669118),(1123,9335052421375286984858),(1124,572019281996005438),(1126,8523409190731657134287),(1128,69827377766453),(1129,563012082607071292),(1130,32989040254996),(1132,69827377725500),(1133,69827377242133),(1134,454896551270432809),(1135,572010484829143110),(1136,62128917299232),(1137,69826572460119),(1142,76775645027646455489872070),(1145,454892702778163205),(1148,56629546967087),(1150,32989040255012),(1155,8191322758101015535648),(1159,62128917282848),(1161,62128917102633),(1162,5369282601),(1163,109408991060009),(1165,30240126844950),(1167,72542264363739312596639814),(1168,563017031214809165),(1170,6912925715),(1171,4698177577),(1172,53332152868884),(1180,7584096323),(1182,13221101609),(1190,125351506649129),(1191,69825297104947),(1192,104465417109565),(1194,47834259308599),(1195,70126220757660545743331415),(1197,104466222547089),(1198,8276203600957061104902096953032736),(1200,18777495616066588343973959022728495108),(1204,47833453879334),(1205,1044961022799282309),(1208,2751725590),(1211,9372081028500401430560),(1213,136901412503606),(1214,572019281593335895),(1216,8389042226),(1217,8389058613),(1218,3557031958),(1220,572010485164728352),(1222,2751725588),(1224,55528894308390),(1230,563017031214342189),(1231,311992929939422362203222278210),(1234,68726725271643),(1235,16107004001),(1236,3221561382),(1237,68725986926624),(1238,68010194893611054185111712),(1241,118761685811348),(1242,68723436593188),(1243,495452589698629654),(1246,572024230469492830),(1251,123709488136340),(1252,1013430327178879174),(1253,572025878931587117),(1254,118761685827734),(1255,9150553435095270719608),(1256,549710667369995814319500083332),(1259,60480052568102),(1264,314470321470415540720478142508),(1267,495452588557656105),(1268,572019281996062758),(1269,56628540219439),(1270,69827377872990),(1273,572025878663061551),(1275,7583858705),(1276,8781505959783715618961),(1277,127005875388591),(1280,123709958054038),(1281,60480052543575),(1283,1044962122310688903),(1284,572025879736934494),(1287,9371981886633818906665),(1290,69827377856604),(1291,1085494519158849702),(1294,60480052453414),(1296,936845489248206983),(1299,123709958054086),(1300,824228557710172247),(1301,6752183940748373975134),(1302,572019282331623472),(1305,1076429038002413616),(1307,47832446959624),(1311,139100905914530),(1313,12282282134),(1314,69827377872958),(1318,88255274414892394825711620),(1320,563009333827960868),(1321,62128917086216),(1324,1787965339640979460),(1326,4685981958111746252841),(1327,572025873629356040),(1329,1139540462862303411),(1330,69827377152008),(1331,139102583242838),(1332,69825901322327),(1335,495452590638030889),(1336,68726255362056),(1337,7584178224),(1338,8389042212),(1339,563003286044237904),(1341,9999556640),(1342,7181492294),(1344,138553766846531),(1345,16912310332),(1346,1787965338097467410),(1348,4161200147),(1349,14429905074),(1352,53332153065504),(1353,69825498669088),(1354,12818825270),(1355,463918594536169494),(1361,463924642386993193),(1362,463926291654434857),(1363,3221561380),(1364,824256599484973119),(1367,1117015317564457080),(1369,572019281996062790),(1371,69822679752751),(1374,130299712094288),(1376,7584178256),(1378,572025879736918076),(1381,1117010915222388856),(1383,623996742056093830621481533600),(1384,4649056922774018572332),(1385,8389484636),(1388,8389361723),(1389,69827176046639),(1393,13429734148748914237484),(1394,2576143350271125651360332959236112),(1396,11252991316006586122306),(1397,33853833920188962826453008),(1398,486444287844851717),(1400,3173137251242355195924),(1402,999917878962077719),(1405,9298127387684947132540),(1406,548905),(1407,8191322758106854899847),(1410,139654150996064),(1411,6778568709),(1413,311992929976338370547801489474),(1414,56630687973398),(1416,56631426277455),(1418,819752446477123600),(1425,56631627382820),(1426,262470492037476332790708486148),(1428,1139547059999326328),(1437,68725987065888),(1438,1026940575633998021),(1439,8412697201091672653972),(1440,122408425186410819356295234),(1442,53332622827552),(1443,136903963369620),(1451,999917328870326343),(1458,1144032512986611838),(1462,53331481591816),(1463,8389402641),(1464,563017031214735457),(1468,68726255534157),(1471,7181320242),(1474,17614360195764928077450771906454241284),(1476,98414478770258),(1479,1842020080779714564),(1481,68725651431484),(1482,8389402718),(1483,453136229485999194528797089862),(1490,62128917282833),(1491,8486475169637499846790),(1493,62129319985231),(1496,9335178527112722612397),(1501,572025879736918108),(1509,262471701406067351385574752260),(1510,855787295776981137),(1513,7583875089),(1516,563003285842878496),(1518,5839020087),(1522,120960776290437),(1523,6510313552),(1525,6509994006),(1529,7181492262),(1532,5839020054),(1534,5839020053),(1539,999917878962176135),(1544,1040453574143393927),(1545,9335137996365948010660),(1555,14647106646730057334788),(1562,53332421533776),(1564,139103322169540),(1565,9408924972660920205478),(1566,2576128490155799620174094440783916),(1570,563017031214538822),(1572,8560329651540653170743),(1583,1801492083522560018),(1587,572025879535558743),(1588,140202833797270),(1589,999917878961823879),(1591,1040455223477985427),(1597,252559716987521837668862312452),(1598,262463237744553761983627837444),(1599,14905212431228647825414),(1605,262460819745340580137078677510),(1606,62129789739056),(1609,495452587550883862),(1610,572013781216305199),(1616,15101255863),(1618,119687567288493311217205314),(1621,572025879736934462),(1624,47832917008437),(1625,454892702644117512),(1626,55531847393350),(1628,47832446869511),(1631,1148550411634647206),(1632,47832447131668),(1635,463901001410486280),(1638,56628540153892),(1641,463901001746030614),(1645,55531914207237),(1646,1148550411634647238),(1649,10133602312),(1655,180241),(1657,16912310364),(1659,391851654649405462),(1660,47833453936695),(1670,279808000370424893023302664236),(1672,4612194981816908029993),(1673,69827377856572),(1674,572019281995948087),(1676,4026966052),(1677,6509723656),(1678,572019281996062807),(1679,563012082606710825),(1682,60480052510807),(1683,860257356205662311),(1684,572019281996030000),(1685,279807395833728110513388732462),(1686,7584096348),(1688,8389402704),(1690,307042076661112988413951754284),(1691,139654956302432),(1695,29140078370836),(1696,2147647505),(1699,1085497268072390852),(1704,104465886920839),(1705,69827377356839),(1706,17614218290707897049534109230584750124),(1707,1144014920800567422),(1708,9298172442926566744188),(1711,17113677920),(1716,88859848212345678522023959),(1721,140200014921751),(1724,118478530806414892184436742),(1727,508967235126427693),(1731,4685981960860659458085),(1733,1008906931979452512),(1734,572024230469156911),(1736,572019282331172911),(1737,62129789829197),(1740,103364830945329),(1742,1116993323036344440),(1744,76775645027646455489609894),(1747,47832447057940),(1748,9150337241971252297848),(1752,3763527634444456624148),(1755,508963389318815791),(1756,172884213794315999365151217887529065201710),(1766,1135007721545826428),(1771,262473513614020486333089488900),(1775,60480052453383),(1781,262463237818372264576912883718),(1785,55528894357545),(1786,47831507533831),(1799,1819512527668027438),(1802,139104864895072),(1804,2751643668),(1806,727939572700690847966047551493),(1807,8191286718314249896081),(1812,125908712800453),(1813,6509895702),(1821,69825095983126),(1823,571987392802971689),(1826,539028372989374367974938920555675998560282),(1827,1139543212379906212),(1828,454896551404675113),(1831,3557105696),(1832,6509994025),(1833,116011228913830),(1836,136349106503689),(1839,7010587004604886327383),(1845,56630687752230),(1846,56630687752233),(1849,62128917159968),(1850,6510190624),(1855,62129789829217),(1856,572019281996005463),(1857,1044961022799544429),(1858,1040435979809603719),(1859,4685981958111276490793),(1862,4685981958108659130390),(1866,10847149437785720930344),(1867,11601851321933478172972035941240516383587908501508),(1873,4058747614811174461495),(1875,1842008535035191302),(1879,572019281593229374),(1884,1010196854899879905402200621122),(1894,463926289976598566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x722083c5e10d5d 0x172c010416b87de 0x33c4e340218256 0x249c03e8357021e) (w 0xdac63480e1002e 0x83a00bc021144e 0x13b400b40219c52 0xcf445b8576802f)) (q (w 0x67e5a088e08257 0x19920c2c3250309 0x1520dac3190f8e 0x6ee15283170b6e) (w 0x75613e8aa9129d 0xed4377835f0ef5 0x26d446e872902ce 0xa043d782f90b3e))) (q (q (w 0x1294255862703d2 0x92e422833483d3 0x98e335805f04cd 0x14ea138ca591509) (w 0x12bc43242bf87ce 0x1c9c06387f485bb 0x73e27581ce818f 0x98a126c1df049a)) (q (w 0x10e423e8b4717ca 0x1f92131c4a30096 0x1fc00f42f19942 0xcb63b784508657) (w 0x1b7a19ac4411b41 0x44126437f85fe 0xdbc1ba845a849b 0x201c429850c870f)))) (q (q (q (w 0x20ba1d5c0d70286 0xd7a1e1c2631ca2 0xeac41743cb805a 0x81c51f8bb087b3) (w 0xb4430a8291034a 0x4419280fd1516 0xf7c1ec87e487bf 0xc401e43d98946)) (q (w 0x28fc1a78a63043e 0x4ac0d681a50ae6 0x3f4545818505a2 0xeac3f28031864a) (w 0xf0c1ec84a30022 0xc201ec263105e 0x1a1c01e40318022 0x7a01ec6411136))) (q (q (w 0x4ae21c8c110302 0x98c417803d05b9 0x274444a89ac807b 0x1144196805f08ee) (w 0x10e427984a317ca 0x17e008803d08f6 0x87e26a84d90869 0x17e01e84dd00bd)) (q (w 0xdf400f824502bd 0xe9417487730ab2 0x57e1f38519035a 0x137400884a303bd) (w 0x77a01ec03d00be 0xf4487405f8022 0xc20efc85f0286 0x77c417403187be))))) (q (q (q (q (w 0x91633e886683bf 0x20bc343886511a2 0xbfc36441df83be 0xcb652c826385f2) (w 0xbc21a7c0510729 0x219418080d711aa 0xb4a0efc1df0d12 0xfc1c7861b00ba)) (q (w 0x81e008820680bb 0x2b2169c0111121 0x4451f40ad8022 0xc26008830885e3) (w 0x17fa1d2c0111799 0x441fa43ab8022 0xc8e00883228787 0x2ba03ac01100e9))) (q (q (w 0x440c140af8022 0xf66008863a8307 0x13ea1efc0110b41 0x4413643f58022) (w 0xffe008852684db 0xec205fc011017d 0x4417943b18022 0x86e008821a85e7)) (q (w 0x4f2008c0110615 0xc2e07e805d80ba 0x8c60c982310395 0x64e46481930789) (w 0x1dc2200c47d03bd 0x3f40c4442b8096 0x8e41314189864a 0x213c40188d506d2)))) (q (q (q (w 0x61407e82668473 0x20ec02582390fc6 0x34b443088630bee 0x10ac06b81430d0a) (w 0x100401e85f70d0a 0x19e40ef423983be 0x1e1c17542398472 0x245c4e6405f80be)) (q (w 0x114a131c07d19c6 0x10e413180cf127a 0x1c7c19642678826 0x9fc46a8c9519a6) (w 0xcb40c487e2865b 0x213c401804b108e 0x99c43082e501ae 0x10040ef82390d0a))) (q (q (w 0x209c65087dc8313 0x99e65087e88473 0x4a196cca10fc5 0x136410f8013896e) (w 0x1a14319888a843f 0xf60ef8189007a 0x7920c4c8a508e5 0x77a093c1dd024e)) (q (w 0xb7201ec03d0d1a 0x217c06288490c7a 0x77e01e881f10ce 0x20bc344898310c9) (w 0xf345cb42dd83be 0x16a1e6c3710b6e 0x260453a82830796 0x16e25886ff0dda)))))) (q (q (q (q (q (w 0xf440f83cd1091 0x6b404c440190ce 0x219419284010302 0x9b204cc82f0d12) (w 0x36842ac81f50bae 0x7d628c83e7035a 0x26642f81df0131 0xb2c136c27d1301)) (q (w 0x1a2443283250803 0x504085442b835a 0x2122085c75d1cb2 0x26441e8d1d0856) (w 0x77c41782dd0fca 0xf440f886710be 0x2124062882e8133 0xf440f863d0d12))) (q (q (w 0xb7606b8e1883bf 0xb745c7816714e9 0x12a425883a102cf 0x217c43383ed05bb) (w 0x201c429803d103e 0x217c43381df10ca 0x13344f640998132 0xcc3fa442b8b7a)) (q (w 0x77c4324033883a 0xc6a0efc86710be 0x2f2c06c88d50626 0x1b74371845d10de) (w 0x107622f810e8637 0x26443388d903bd 0x9540c889a88133 0x26418081de886b)))) (q (q (q (w 0x21bc22e83c48133 0x195444d41df8996 0x19fc41744418132 0x26422084af08a7) (w 0x26431984408133 0x110614d8a508133 0x163415fc519057d 0x11ce348882e88b7)) (q (w 0x35ca240c09917d6 0x50c4c4886704da 0x2643438865095e 0x207c24080eb0fca) (w 0x26604c8473007a 0x255a240c1ad03b9 0x18441fb4489835a 0x30ec2ac88790f9e))) (q (q (w 0x8b219bc1ad066e 0x17b42f985bf0146 0x81a051c16d0a4a 0x1dd450a416d84d6) (w 0xfde3448864845b 0x16ca24bc0c510d1 0x12660f2853b04d6 0x208a250c6850131)) (q (w 0x34543ec44a791a2 0x129c41044ad904e 0x2cec24d8860894f 0x129c04c804b098e) (w 0x1f6224dc977007a 0x128424d44a7879a 0x260c253449b8286 0x20cc41388131116))))) (q (q (q (q (w 0xf4250849b105a 0x26433c80990096 0x2e3c34d895c807b 0x126e73980e901ca) (w 0xf601e868f0131 0x12862db8ea31955 0x115a253c6851041 0x12e600f84b78356)) (q (w 0xf2269c68f1025 0x33201ec0990d1a 0x2041954099898e 0x33634788268103) (w 0x153201bcb8f006d 0x1f1400f432b8476 0x136618c8dd689ab 0x11a434d834f0585))) (q (q (w 0x15418c86c914b2 0x32413f81bb0826 0x6ec26c434f856a 0x81a0ddc055004a) (w 0x7440a3813d0136 0x1c3c095875b01ea 0x5ec1ab81cf05a6 0x20741f385190a7a)) (q (w 0x5844d381bb108e 0x13660a1850c83a3 0x9fc150821303a1 0x104c1e4834e83a3) (w 0x7421a7c0d301b2 0x6ec15041d181ae 0xd3e209834f0792 0x9fc0e8885710c2)))) (q (q (q (w 0x163411985f283a3 0xf9c28c853b0672 0x216c005841300aa 0x36c226dc863109a) (w 0x317c438415382a6 0xc173860f0ef6 0x118c0dd87030e72 0x269c36481f307d6)) (q (w 0x189c0f388a902a6 0x24a001c27f0542 0x11a4161805180a2 0x1b24376869b14b2) (w 0x6ee15a80c9134e 0x79c00180d901a6 0x744454862705f2 0xe13f84db02a6))) (q (q (w 0x20ec4208837069d 0x81a001c27f0006 0x10a436a808d02f6 0x51c23c811901da) (w 0xf0c3a980f50896 0xd5c0e789f70256 0x10e429d853d079e 0x36c4150881302c2)) (q (w 0x6041f3882d04fe 0x209406b88270a32 0x32426c40038006 0x81400d408d856a) (w 0x3b606b808c8037 0x8cc6464119934e 0x104c02a83390f8e 0x1564d3811910c6))))))) (q (q (q (q (q (q (w 0xad4064801b0d91 0x36442c888988037 0x6d455b848d0fc2 0x32417b801b0f3e) (w 0x5ee109803d056a 0x189c17c81e70035 0xa84479821302f6 0x35c13f8db10382)) (q (w 0x15441688331052 0x39d40cf40038006 0xe00187f28037 0x1563e389eb1919) (w 0xebc54486a11c1d 0x1543f983c915a2 0x4644318413004a 0x964d382b50192))) (q (q (w 0x34c5c282151b0d 0x9fc47e829f0052 0xf7202ac2b50192 0x22bc47985150c5a) (w 0x101c20785ef0b12 0x324372820304b6 0x1b44364819d056a 0xa9413f819b0d3e)) (q (w 0x1b2423689830b6e 0x9fc0cd82b50192 0x4662db82a5033a 0x4640bdc20d1afd) (w 0x16dc0cd82a500aa 0x9441688331052 0x3c2001c00304fe 0x131c08783950092)))) (q (q (q (w 0xa7c141894f08d2 0x9635684131272 0x294c0a2825b068d 0x94069846916da) (w 0x1b444628eaf0df6 0x1b341f5869f078a 0x17ca012c9390d92 0x1abc292804504b6)) (q (w 0x1bd4369841306f6 0x54442540498d32 0xf401784c70fce 0x24e4024849080ab) (w 0xa7c069829d0052 0x183c61a84368093 0x3c60b986b30a2e 0x183c12d8c3515d1))) (q (q (w 0xd6429285230be6 0x294c1ca804f008a 0x3c449c804900da 0xa7414f802901a6) (w 0x104c012862f0502 0x16f4264865e8093 0x29dc255831a81e3 0x124263897d00aa)) (q (w 0x24e4012862f01e2 0x10441d040498826 0xa7401486a30922 0x34d2014c29f01a6) (w 0xa40368a530a4a 0x13243038627053a 0x13f428f8e7f0986 0x104c49c80490b7e))))) (q (q (q (q (w 0x1f5c0fa88148093 0x221c68c40f1902e 0x6a024c4130092 0x6e49c86cd0286) (w 0x546039802d14a5 0x1241e482f70035 0xdea0cdc5bf0826 0x5cc1e086b30de6)) (q (w 0x14941cd419f8f06 0xa840a8819f0822 0x147c26184c90c0e 0x24e402a801b09fa) (w 0x1d1c73f84130792 0x291428f83c4833f 0x66c3a3819f0c4e 0x35c20980490792))) (q (q (w 0x66e07e85708093 0xa840b080ab0225 0x1540cd881c8157 0x12442387e311a2) (w 0x57c0fa40498006 0x1264d3804880ab 0x21a431e819b1045 0xc3f4884d05c6)) (q (w 0x1b41ca40498092 0x130c014415f86ea 0x18bc14089bd0752 0x16dc42283bf004a) (w 0x6a012c41302be 0xefc42280250e8e 0x2f9a00dc4130b6e 0xf430f80310946)))) (q (q (q (w 0x152447c8508804b 0xbf41c68e0f13c2 0x52408986fb05ee 0x101406b81431526) (w 0x218440e8025081a 0x6c3f188d11452 0xc200dc349134e 0x187c0a1890f0946)) (q (w 0x96434803d10c6 0x21a4012802f1045 0x6c3f482e3007a 0x2aa00dc0030092) (w 0x38413a82cf04fa 0x6b40868d410ea6 0xf40cd83fc804b 0xa43bc88308053))) (q (q (w 0x1fbc4148055104a 0xc3ec882d1066 0xa600d88270036 0x12fc0c782e1058d) (w 0x2a2c07e8a2b05a2 0xff4018c5b7064a 0x204a024c82d007a 0x20c2018c3cd0062)) (q (w 0xa441680310092 0xc00d87d91066 0x6e57e80868007 0x10e41c74029934e) (w 0x12672880028063 0x38c073871f1d2d 0x9fc3c788d5047a 0x127a055c0d71a7e)))))) (q (q (q (q (q (w 0xd5c5d8820f0182 0x249c37082f1040e 0xdac1be82ef0136 0xc940188139027a) (w 0xc61fe84390a32 0xa840e4818f03a9 0x12fc14b864f02c2 0x1f6407083fd0062)) (q (w 0x1f406b810f0156 0x146401e8afd1052 0x43c05581b3104a 0x20a403e8afd01ae) (w 0x20b441382590ea6 0x20c401e8e4f027e 0xc602488330006 0x17425f819309c1))) (q (q (w 0x4fc07082f7064a 0x263469f810f0012 0x1f642a1807d01ae 0xff457e8829050e) (w 0x20cc4188031007a 0x260018049105a 0x4541e282550d71 0x18cc1c583130952)) (q (w 0x2bf406b8d1f1306 0x1f43138397133a 0x17641688290063 0x1bbc35080510391) (w 0x90432586cd0536 0x1ae46c6405195fa 0x17400440ab84aa 0xe00180491066)))) (q (q (q (w 0x126a004c4eb04bd 0x35c5f5811300e6 0x13dc12140499272 0x10407785e1097a) (w 0x364069823718f6 0x36c40758cb10586 0xfec425405d84fe 0xf400b839e8183)) (q (w 0x50c4d380030092 0x124186881c8093 0xb8c01e8003002e 0x3ac318835c8093) (w 0x1102073c27f1b62 0x11442c7846f0946 0x947298825019e 0xff44188063064e))) (q (q (w 0x1f640d6803d002e 0x5c40987ef01ce 0x96413803d105a 0x101c20784311615) (w 0x1041ca895508ce 0x34c084891b046e 0x1066d880eb1962 0xff4418826d02c9)) (q (w 0x1043ec803d002e 0x187c2418655004a 0x204c3f78829105a 0x209c01e8003002e) (w 0x101c48a40258092 0xb74319404186da 0x20c43f7882900c7 0x204c012804107fa))))) (q (q (q (q (w 0x1244168003002e 0x31141d04025807a 0x3a9c25e8bab0862 0x3ac6d3808f12aa) (w 0x110a073c3710c62 0x20c419380d70602 0x1f6401e801707fa 0x20c43f7882901ce)) (q (w 0x20b400b881307fa 0x26741a240e7807a 0x21d425e8bab0862 0x3ac658808f12aa) (w 0x35cc58640ef86e2 0x192208ac27d0c1a 0x26dc25e83950bca 0x45414f81030212))) (q (q (w 0x187c13a8acf05ea 0x1f641b88bd30ea6 0x204c1fe883101de 0x20b441487ef002e) (w 0x94073813f007a 0x16a073c0490006 0x7e402086330952 0x20c4012837101ce)) (q (w 0x20a43f7881307fa 0x5c2418049105a 0xe01e861f0006 0x4a012c4a505b5) (w 0x4e0a6885109ae 0x1a24425875f119a 0x2612024c43908f6 0x39e21c847b1142)))) (q (q (q (w 0x8f208ac4dd0785 0xe5418b81090146 0x3841b583910582 0x4ac5008a27107e) (w 0x21a44258c6f09ba 0x28e23d827f0d12 0x42627986890f75 0x28c20184170091)) (q (w 0xc07380030212 0x39e34488208147 0x215a051c0030146 0x1a24001412b8d12) (w 0x3841b589cc8273 0x33c1ab810f124e 0x1f423d87431872 0x24541b589c88293))) (q (q (w 0x1240afc4031ab2 0x208412c875f08f6 0x4ac051803d1096 0x2bc2024c1390006) (w 0x2a02051c0d70602 0x1f8444c405580aa 0x71c1e289ed15b6 0xc4c2ca84a9092a)) (q (w 0x189c06b838b0c66 0x260c313899d0273 0x66c3f4416589e6 0x13cc4c1823902ca) (w 0x9f419e833482cb 0x1d340c0851907ce 0x1fdc4078a81035a 0x59632081650192)))))))) (q (q (q (q (q (q (q (w 0x1fac4c1877901e1 0x12400181651046 0x59618984d081e3 0xb0409781950df9) (w 0x59406981031236 0x3c2097c27f0e3e 0x99a0b2c0490062 0xc02481651306)) (q (w 0x594018882282cb 0x216a018c04901e2 0xc4078c57d0716 0x2f446440318092) (w 0x11fc3cf8407081e 0x14d41514049877e 0x5ec06b80bd83da 0x46408441658b6e))) (q (q (w 0x596018800302ca 0x21a205ec17b0179 0xc0b2817b8d12 0xf84045839482cb) (w 0x24845048899070e 0x16dc3a0858f0c4e 0x46409c408b81a6 0x4661a48627133a)) (q (w 0x13cc08c880f0145 0xb3401f82c68147 0x2a5407e813d05a2 0x4fc2a189830fd2) (w 0x46441180a309ba 0xc400184f302ca 0x28e2db80bc807f 0x5ec57e82870211)))) (q (q (q (w 0x2f601f80310006 0x14207ec3130789 0x364069808b090e 0x189c4ce80ab01fa) (w 0x2bf46558a09050e 0x1fa2028cd1100fa 0x260c54a84dd0616 0x35c4c6813f0a86)) (q (w 0xfc05e80511046 0xc6018800309e6 0x15f442d838b0255 0xa018c0030062) (w 0xc6018803f8cfe 0x1e417a83a50ebd 0x9f4148810f053e 0xc942b782cb01c2))) (q (q (w 0x3046d887e7035a 0xf4018802f08b2 0x37ac303879e80a3 0x1a6a045c03d053e) (w 0x391205ec6bd1c3a 0x22c094812105ee 0x2f401e841f0a5e 0x33043e4810f01ca)) (q (w 0xfb4028807d131a 0xc279802f10d2 0x14601e8031083e 0x22e017853110d1) (w 0xf12069c02f10d1 0xa7c3cf86610e8e 0x19a4051860b0c06 0x14404580d30b6e))))) (q (q (q (q (w 0xc400184f30a5e 0x11a420e4051807a 0xa0c37f831b00b6 0x344c562829f0b2a) (w 0x77c18083ed11b2 0x21343fb805b87aa 0x5b2045cdb10626 0xd0c14880a384c2)) (q (w 0x16a069c3250596 0xe64165405b8626 0x6b40a5832501a6 0x322084c7e901fb) (w 0x22c084805b00aa 0x34a02acdb10c82 0x2a0c0d6814b05ea 0x190402a88430fbe))) (q (q (w 0x2bf403140559b62 0x15602a80f10082 0x29f40758bf901dd 0x23e41e2405b86e2) (w 0x18e1898cab07aa 0x2674501880f1a19 0x12c425486070c16 0xc4c03189810c66)) (q (w 0x15402d837114fa 0xc4001805109e6 0x1bfc61383928063 0x35c018405187e6) (w 0x1f3414f4031807e 0x2b0420b8756807f 0xde082803680ab 0xcb202dcc11003d)))) (q (q (q (w 0x38fc09740639306 0x21bc3bf8a448117 0x18c43040d3878a 0xc400180638d12) (w 0x36c407e87e281df 0x207400180d7108e 0x167a07ec03101de 0x88475382410e56)) (q (w 0x1bfa082ccc1014e 0x1174266845f0776 0x218a084c6c903be 0x2f408481198cfe) (w 0xc4c1bf810f01ca 0x2184082807d0f92 0x200c427803d005e 0x3bc40e80fd01ae))) (q (q (w 0x207205ec0310006 0x18e018800300c6 0x278445788f91489 0x8d453483bb07aa) (w 0x35c072c31306e2 0xbc430811901df 0x213c401800300c6 0xe01e80bd0062)) (q (w 0xc634380ed1061 0x18e0a284150661 0x1f9a018c0310005 0x2f600180310d0e) (w 0x2f2076c6891095 0x205a05ec0030d22 0x9a207ec84d002e 0x178c3cd803d002e)))))) (q (q (q (q (q (w 0x1f5c00b87e88213 0xc05e81088243 0x426343884a817b 0x564174861905d9) (w 0x138c13b823f03ba 0xc0848129835a 0x1fec00140bd817a 0x328441140bd817a)) (q (w 0x2f434388568213 0x5c41040bd8006 0x12243f3412f90d2 0xf422c80c102a6) (w 0x51634888308273 0x304271802f0272 0xf405e800308b2 0x3062f181c2817b))) (q (q (w 0x394405ec003017a 0x4e407688268273 0x63c1b58a168273 0x5841ab81c9124e) (w 0x1f42d28e471a8e 0xb641068c7c82a7 0x65439980d90206 0x1e3c6f98e491966)) (q (w 0x20943ec899102d2 0x1f457e8e511c9e 0x5ba081c0bd129a 0x56657e80d71a7e) (w 0x40c15a8e51104a 0x2f40018153129a 0x52407341038272 0x20c2081c0bd0206)))) (q (q (q (w 0x1a4408180bd1ca2 0x394441941038006 0xc72881448273 0xf408180bd005e) (w 0x171c26187a2817b 0x189c4d5825d0eee 0x1cc4153840a8207 0x22a408186310e5e)) (q (w 0x2f2081c62703ce 0x52605e80611306 0x234441381291025 0x54e05e80030292) (w 0x159457e808b0205 0x10bc483408b80fa 0x2dfc25f84f709ea 0x22c40c8ad3012a))) (q (q (w 0x26d4069408b84fe 0x1f42b281691be6 0x178c0458060812b 0x58c0a980bd0006) (w 0x354c0e5408b817a 0x902081c62715b6 0x159457e80d303d2 0x1f020b1c07d0206)) (q (w 0x20944da87af02c2 0x40c2b2809501a6 0x178c0b1882700fa 0xecc00180bd056a) (w 0x22e0a9808b056a 0x22c04ac6910005 0xf5418980d28117 0xc348814881a7))))) (q (q (q (q (w 0x209c0d684008293 0x20a20a9c32513e6 0x34a0b1c57f18ce 0x178c0a980d381ae) (w 0x22c05e8163056a 0xc34881490006 0x2bf407881048293 0x1f408180d282a7)) (q (w 0x524078865502a6 0x178c0458655017a 0x4a4411408b8006 0x1e403140d38cfa) (w 0x34c4c1812080c7 0x20ca069ce51007a 0x1e6c00b80d3012a 0x3f405e80030bc6))) (q (q (w 0x20ca069c03d0116 0x1202078c813002e 0x213402e87e90016 0x9dc582885b101e) (w 0x209a02ec84d09c6 0x146459f410385c6 0x33c27784e70c2e 0x138c6d880f90dce)) (q (w 0xcdc03040f98b9a 0x40c27185cd01f2 0xf4001861f0906 0x1a440698459017a) (w 0x22c05e800300ba 0x7bc42e405d81a6 0x330465882a703e2 0x18657e80a7020a)))) (q (q (q (w 0x174045867d0271 0x19ec42640f98006 0xfc3e088408207 0x216c06b830102b2) (w 0x3e4081867f0016 0x2f400185e300c2 0x176069805d0116 0x2bc2030c6871061)) (q (w 0x50c192814712a2 0x1a1c40587e70ebe 0xc06b8277006a 0xc600180610062) (w 0x19842a582bd17d5 0x15fc2c083b31052 0x25402e80310b06 0xc600185e30386))) (q (q (w 0x9b4545403585c6 0x260c01a88130fb2 0xc600186910062 0xd640c801710b5) (w 0x237c304874f1a35 0x20c2030c3710a62 0x256348808b805e 0xdc453e80e500c2)) (q (w 0x17043dc4061807a 0x131c1aa8d2510ea 0x29a41b88a7d124a 0x3bc04a803c817b) (w 0xdc453e8061017a 0x2563d587e680c3 0x1a54377806d0125 0xf5a036c6b30d6e))))))) (q (q (q (q (q (q (w 0x280c2a68b0d009a 0x5cc150860b0c1a 0xb7a026c37114fa 0x8f446a84c50426) (w 0xdc453e892501d6 0xf5c2a640938626 0xa8417f860b1406 0x1cc1c9802d0546)) (q (w 0xc4c1b88a7d0002 0xbfc1e9803e8003 0xe8c000806d009a 0x24941b883130126) (w 0x603085e30182 0xfe1b88cb507e1 0x23e42188b110379 0x23c4aa8875136e))) (q (q (w 0x24941b880eb1962 0xfa419581bc809b 0x2c344db86090862 0x1b6492837110ea) (w 0x3a401b82a71af1 0x406c804d00da 0x61b885e300c2 0x322c39c83d50b91)) (q (w 0x35a4189823b0d86 0x2fe45fe8a030a9a 0x1c1a68bdd083e 0xdc453e8001073a) (w 0x17400185e30062 0x2fcc1434001807a 0x18b42674007832e 0x72c2a383f88063)))) (q (q (q (w 0x383c57583c50e2e 0xdbc72886e505ee 0x8c469f83750fda 0x2bf400383b300fa) (w 0xa7c30586f8809b 0xf2c55340618fda 0xbdc7078aeb0dde 0x43c69f80610dca)) (q (w 0x24541dc8afd00fa 0xecc118816f124e 0x2bf403e8d3f000e 0x39445824007809a) (w 0x178c003879b002e 0x402e8003007a 0xf662f860e800f 0x1c1a003c0d7000d))) (q (q (w 0x178c53484c7063a 0x10641dc801900fa 0x29f448a82a915fa 0x59c395404d86e2) (w 0x178c06082c915c6 0x5bc5858d3f15fa 0x39b44c68d3f09f2 0xaa420c83b90032)) (q (w 0x1341b88a7d122a 0xfc401b401995fa 0x134036801901b2 0x106448a82a90772) (w 0x457e800706e2 0x600185e300ba 0x2a4c5a08b450df5 0xa4c18f40039cea))))) (q (q (q (q (w 0x12ec283400781ee 0x136344883e8033 0x204a01ec7050079 0x5c69b405d81ce) (w 0x2052030c12f00ba 0x218a036c841002e 0x387a047c81d002e 0x14bc40c409389d6)) (q (w 0x3060958828817b 0x3ae2069c02f00b9 0x41f240d78956 0xd8429c8e29040e) (w 0x428c80150e4e 0x2e421e847481b3 0x19466e83770302 0x199c6e640658002))) (q (q (w 0x2e6000828b113e 0xdc4088802b006d 0xae03e8419131a 0x15c1158593003d) (w 0x9dc32d81dd03ca 0xde000817f06ee 0x2a4c23283bf0495 0x3962db81430826)) (q (w 0x3ec057822b0531 0x105c11488510ebe 0x82442282d30806 0x2be00084dd08f6) (w 0x80c516840f0b45 0x1b4c391814104b6 0x1b34362869f00b2 0x20c44478049015e)))) (q (q (q (w 0x16dc0ce82a501ca 0x215c405851d0a86 0xdc4308821025e 0x19dc503801e8093) (w 0xb5c1e788730932 0x14641f382bf0302 0x396000817f015f 0x1f9c074c2f308e1)) (q (w 0xdc072884b0092 0x202c04340498002 0x4bc0a280ef90ae 0x5440dd40f98092) (w 0x5d44188ccd04ae 0xdac18c847708f6 0x38407182b9097e 0x3a1c15289e706f2))) (q (q (w 0x21842a185b71d1a 0x23340af80128207 0x1d7c077883108f6 0x2184081884b00f6) (w 0x4bc30f851d01f2 0x4e02488210872 0xa2c1fa866715f5 0x441080130fce)) (q (w 0x12622c800e8027 0x12400940ef8002 0x113415840138002 0x18640a780010ca6) (w 0xe141bb8c130c22 0x126000817f0b4a 0x53c15980cf0119 0x3e6000817f134e)))))) (q (q (q (q (q (w 0x8942128261040d 0x301c12f84790896 0x10e430f829701f6 0xaac146856b0c9e) (w 0x55415980dd003e 0x40e000817f029e 0xf9c0d78a0703c1 0x37400f8103020b)) (q (w 0x53c0aa856b0566 0x12407c800102fe 0x2bfc0ed40f98026 0x9d427884bf01c2) (w 0x1d8400f88e1021a 0x18c06780dd0286 0x1840a781550566 0xbc02480f9011e))) (q (q (w 0x5c21c817f0026 0x407440f98002 0x12fc214847881d3 0x238427880e10122) (w 0x43400f8147012e 0x33c06e81430e96 0x15ac159864f00c6 0x1a240a787d902aa)) (q (w 0x3e402480e90fc6 0x40bf80130872 0x33c0468a668093 0xbc069814f0566) (w 0x12405e817f0026 0x171404a40918002 0x4c0bf80490122 0x73c02d40498002)))) (q (q (q (w 0x14a202dc43906ce 0x24627580931822 0x7c00c84490529 0x3e600080db01ba) (w 0x1664081c0dd07fd 0x1394177811c8253 0x108c4b8412b826a 0x50c0008afd131a)) (q (w 0x1a1c009412f832e 0x38432282b0826b 0x640488093030e 0x2460008439041e) (w 0x2932049c0970255 0x25c435b80b7020e 0x50c0388003131a 0x1f4017851d0052))) (q (q (w 0xa600089a715fa 0x243c02783e31055 0x39d44c6897111c2 0x23c489814300e2) (w 0xbc09a89a70052 0xa60248afd0026 0x55409e8097008d 0x38425f83150a26)) (q (w 0x14b41bc854b02c2 0x65c6668e8d1d0e 0x430f85430b6e 0x249c07a8b56809f) (w 0x10e41ab81cf00b6 0x3840498c10820f 0x36c06e810f003e 0x24e0008439019e))))) (q (q (q (q (w 0x244107837d0031 0x41c21282d30126 0x51c02788270a32 0x53c416807b0ea6) (w 0x1f4009861f0d12 0x409a80290092 0x1f64081862a8093 0xa402486890002)) (q (w 0xa403081350026 0x21a024c013005e 0xa402e404f8fd6 0x4e009802f0092) (w 0x53c1558abd14c5 0xeb2014c00102fe 0x1a3443080498286 0x11f42fb888b0872))) (q (q (w 0x17da043c01310ca 0x374111409188fa 0x16dc07c80288207 0x104c424867310ce) (w 0x244159868710be 0x414000817f029e 0x15ac15980dd1012 0x21c009814f02aa)) (q (w 0x3854000809102fe 0xa604380130122 0x193c07d8aaf08f1 0x421c8619008e) (w 0x11c53d82b0808f 0xdac666816102aa 0x2124296814f1226 0x1a24417868710be)))) (q (q (q (w 0x400980870052 0x2460008128808f 0x1a244178143008d 0x21c34380910fca) (w 0x51c09d40478026 0x2e9408e80a10eba 0x12d400c82d3040e 0xa3422a84250946)) (q (w 0x193c158805b155e 0x20bc0a7843902aa 0x24600085190d12 0x16a010cb290041) (w 0x83c27288c70236 0x2b2c1b28b290042 0x421c8091030e 0x50c343885f14f6))) (q (q (w 0xa4344882f008e 0x21c3428013010e 0xacc29b87e48043 0x20bc0a7817f08e2) (w 0x1f92014c0010d12 0x25c442480eb031a 0x50c44d8001018a 0x20bc014868710be)) (q (w 0x4c432881f0d12 0x1a40f040138042 0xa64b48395031e 0xdc33c849710c1) (w 0x212c4458021094e 0xe9a01bc0130096 0x12c01084a70172 0x18d201bc0370026))))))))) (q (q (q (q (q (q (q (q (w 0x212c01b88690d1a 0x4c253804b1116 0x91c10d40378042 0xa2c238835b0612) (w 0x11e000834102fe 0x131c7408371123d 0x16e2638143061e 0x11c02d84ad1059)) (q (w 0x12c1a086810cb6 0x4c3418021094e 0x1962043c001006e 0x3a0473687e30286) (w 0x24600084c700fa 0x131c0488767108d 0xcbc0c140918096 0xa2c3338d8b0a06))) (q (q (w 0x2444138e6d0fb2 0x129c02580870d02 0xdc00986830042 0x104c01440878002) (w 0xd0433888630053 0xdc43408e6d02fe 0x11c3f440918002 0x41a0865b0ce2)) (q (w 0x19c44898862808f 0xdc43408091008e 0x842538037010e 0x19c441940218026) (w 0xdc04386830042 0x19c442640218026 0x12c01b80870042 0xa3c09b40138026)))) (q (q (q (w 0x3242db84e88043 0x61c4b54037856a 0x36c15740478002 0x69c00f8087851e) (w 0x9dc32d81dd024e 0x40bf82b506ee 0x195432086930123 0x242050c5430026)) (q (w 0x394423409181b2 0x28400986410122 0x205c22382be8123 0x5fc05080911026) (w 0x552048c0010026 0x34c400f840307b2 0x196c0ee8127034e 0x364031876104f2))) (q (q (w 0x4c15a8439002e 0x23c1bb824f01e2 0x1e6c000817f0122 0xcfc00940638122) (w 0x190432a86928123 0x28603185e30026 0x18c050833f01e1 0x26406f40638026)) (q (w 0x26607582b50192 0x9dc17a895b02b5 0x742c682d31a26 0x20b42988827057e) (w 0x4c0bf81630132 0x33c3e1401d8002 0x1a40c78a370586 0xddc13b81e503ba))))) (q (q (q (q (w 0x26600080eb02fe 0x26ac54886311649 0x213c0a1892901aa 0xad406481d30132) (w 0x28603180eb0026 0x20b40328715104d 0x116400e80a11066 0x32e44b0401d80c6)) (q (w 0x3540888cf301a2 0x50c25784651252 0x3ac15a80c90c82 0x74031801300cb) (w 0x63c73588268143 0x13c40f281db07ce 0x6dc677875304ea 0x3ac00e85e30142))) (q (q (w 0x40bf801300c6 0x18e1dd844e803b 0x7c050c0010205 0x13746038a0101ea) (w 0x1bdc05cc43908f6 0x2fc15540df803a 0x116c42340bf8002 0x5fc00985311a26)) (q (w 0x357c43140f58002 0x2fc17a80f501f3 0x264677875b029a 0x13cc0bf80df01d6) (w 0x81a04cc001003a 0xaac130826b051a 0x355445f82f50686 0x4fc0a0825b0eda)))) (q (q (q (w 0x1b3436280590da6 0xad406487410b2e 0x248418c8317062a 0x2fa06fc0010c4e) (w 0x152c17a814b057a 0x37c2c08a8300aa 0x32ac2db8a09033a 0x13cc009817f0c82)) (q (w 0x2e440b40f58002 0x4c32080f501ca 0x2d9450040f58bc6 0x40e23d84dd0142) (w 0x19fc4114105802e 0x1e7207ac0f5020a 0x27e4056410587ce 0x52c13a80bf0676))) (q (q (w 0x63c08280010eaa 0x3ac0bf85b50422 0xbd405f41058002 0x13a454180550296) (w 0x19042988cef020a 0x3ac0bf82b50192 0x156000801301ea 0x5fc0098641015d)) (q (w 0x41600085e3015f 0x311421885b91615 0x2c3453e8ea3097a 0x3241b88875152e) (w 0x213208dc0eb056a 0x154082811b0cfe 0x74279809901ea 0x11ac041401d8026)))))) (q (q (q (q (q (w 0x441248acb155e 0x196c0f281ff0652 0xad413b812703ba 0x5fc1bb824f003a) (w 0x15642f800101b2 0x4c417833f003a 0x15440f4083803a 0x2b2c6344055803a)) (q (w 0x2b2c114409990ce 0x13cc18a889509ba 0x19fc4338cab01b3 0x1542f180e51092) (w 0x207c041847b0142 0x15600e80130c82 0x772041c001010d 0x9dc32d81e51b52))) (q (q (w 0x40bf808306ee 0x50c2578701010f 0x3d600e8013105e 0x128408dc67f10cd) (w 0x2ba08ec84906e2 0x21c42f811d0002 0x4c00e805501ea 0x85c1de83b4803b)) (q (w 0x12bc6988a93142a 0xf202ac62704ba 0x21bc2e3872f0e36 0xf631386bb148a) (w 0xaec0cb819101fa 0x44405b8423057a 0x1f415a80c9131a 0x82c57240878002)))) (q (q (q (w 0x3334663823117e6 0xd7a057c07d032e 0xb40d08a4d0e16 0x331c05780a5037e) (w 0x189c03e8197199a 0x1a44413402d8002 0x2bc34880f0814b 0x21c0a18141014a)) (q (w 0x14f2052c0130a3a 0x1e6c07ac00b020e 0xaf415d8cbf007a 0x2dc211818f0322) (w 0x32428e898d0222 0x150c03e8013056a 0x405285610a32 0x351c061820e807b))) (q (q (w 0x1d4c16981070126 0x5428c807d0026 0x204a00ac6910002 0x50400a80938d22) (w 0x3d200ac13f0286 0xf400a879b002e 0x5605285190ac2 0x23c423802d010d)) (q (w 0x6e427801a805b 0x20b423d80a10229 0x23c40e802d0036 0x56009851d002a) (w 0x2ec00dc0590cad 0xaec4218a4510de 0x4442118197057a 0xad40648631131a))))) (q (q (q (q (w 0x1f431383970d76 0x540a1802d8002 0x152a01ec51d0026 0x2fcc0b087410842) (w 0x3240cb8ccd0b6e 0x1da40874087856a 0xb401e882711b6 0x54043807d0a3a)) (q (w 0x14b404388170026 0x7400a80130bc6 0x241c2f289a4805b 0x21bc2bf84bf1132) (w 0x44421182bd148a 0x1aec15a80c9131a 0x403e8627072e 0x2804099821e807b))) (q (q (w 0x9c037408788f6 0x128c50a8ad90bd6 0xeac4938915041e 0x2ac23c8c1106d6) (w 0x421c807d0c4e 0x12a42f38a14811f 0x194415e87811352 0x23c25f886f13da)) (q (w 0x38c0438829020e 0xf446d810f01c2 0x32428e8439060e 0xe5c05586bb056a) (w 0x4c00a807d0c4e 0x13e40c804e807b 0x21bc24a848b0035 0x108c15e82bb148a)))) (q (q (q (w 0x324318898d0222 0x1f43138397056a 0x9c0df401b8002 0xbec2f285e700de) (w 0x125445f89a5090e 0xad40648a4510de 0x1f431383970156 0x38a411640278002)) (q (w 0x72424284a902c2 0xc5c15e84df0f02 0x3840718027062a 0x204c00d88db021e) (w 0xf440c8751009e 0x2ac1cb802d0a32 0x32428e86270d76 0x4c03d807d056a))) (q (q (w 0x3c200dc01d002a 0x5400b80910206 0x3c2013c01b003a 0x6c41180910cfe) (w 0x5600e8015004e 0x6e0758a5f146d 0xb6009802780fa 0x7201ec5950aad)) (q (w 0x72016c015005a 0x13e00a80eb1c56 0x1a643258b930371 0x34406a81250246) (w 0x29c6608111009e 0x7415a80c900fa 0xb4009801501d6 0xb628e812e802b))))))) (q (q (q (q (q (q (w 0x8400f404f803a 0x2b2c60884790756 0x1584063804709ca 0x1c0400085190872) (w 0x212400984af0286 0x8600a881f009e 0x364348887b10bd 0x2642a1847b0c4e)) (q (w 0x20bc23d80a10026 0x11e00a881f0042 0x114421f83ab1391 0x2124466866d0066) (w 0x84417847b008e 0x400a881f0872 0x158462484728043 0x740108e6d1092))) (q (q (w 0xce00a8245002a 0x11e00e85870041 0x1a54375844506bd 0x34406a81250246) (w 0x6fc48a83731982 0x142027c2b50192 0x330406880d51c76 0x1474023804f081e)) (q (w 0xfb442982b50192 0x4c019885f00fa 0x5401080eb003a 0x11c0a18452803b) (w 0x5600a801d10ce 0x12943618e950695 0x2a444f9816301ae 0x131c63381310a02)))) (q (q (q (w 0x15200ec62709e6 0x4842578143121e 0x1f6406480130a3a 0x238400e4021802a) (w 0x19f43f4401d898e 0x243c00e80338fc6 0x4c01084af0286 0x7600a87d90192)) (q (w 0x103403881fd12e1 0x1ac46988143172a 0x1f6400e802100fa 0x543ef80c90026) (w 0x8634887e2803b 0x7c4de84bf180d 0x178c07280830fba 0x189c0bf86410042))) (q (q (w 0x1f5c23d80a10872 0x540908013003a 0x15c00f40218002 0x20c0f281dd0cb6) (w 0x40bf837704ee 0x377c63f8a1c808f 0x32ac2db86fb11f2 0x4143ee8a6906e2)) (q (w 0x11c3f183ed007a 0x13e00987df0192 0x13c028c67f0fd1 0x8600e80150042) (w 0x165c2548ad90789 0x16dc4de87411132 0x13e01e86271956 0x1f404380e114c9))))) (q (q (q (q (w 0x5400981210fae 0x18a02ac021003a 0xac1b88a690282 0x3a0a015c07d0d76) (w 0x14b41ab87410a26 0x150c20c85b70cd2 0x18e199898c80af 0x21644d483cb03d5)) (q (w 0x18c46d87c90346 0x1b0437582fb114e 0x1bec36586ff0f02 0x189c055803d0082) (w 0x85c1e2406f80fa 0x132c254886f15b2 0x189c055805700de 0x1f43ef80c90a3a))) (q (q (w 0x5400e86910fc6 0x144009802100aa 0x12e200ec01d002a 0x3fc00f40218106) (w 0xec1ef80070cce 0x25c407083f4800f 0x1a02ac0010286 0x24c003c0010516)) (q (w 0x8c4027407b80aa 0x204c33f88230d76 0x1540038817103a 0xecc03e8afd00f6) (w 0x74074818d0026 0x3292003c001002a 0x50c0318e7519e6 0x2bf432084af172a)))) (q (q (q (w 0x4c00e80e9000e 0xac33e8832809f 0x2bf44138829105a 0x4009851d031a) (w 0x462031c69100ab 0x18c423884f0056 0x4c0c6851d00aa 0x158a015c00115fa)) (q (w 0x15c33388331b16 0x2bf414588271052 0x634027802b0bc6 0x4c003801d01d2) (w 0x14c0ef40558002 0x210c03784a915b2 0x13c0158afd079a 0x3a4003851d031a))) (q (q (w 0x4009801d002a 0x19fc6ab83f4800f 0x15400386670002 0x1e000801d0516) (w 0x324054833f0065 0x5407487e4803b 0x199c4e7402b800e 0xa2c40f803b063e)) (q (w 0x400a80070fca 0x2f644d5806a8067 0xee31381430752 0x20bc34883cd10bd) (w 0x201c42980130076 0x63442480330056 0x400a80070fca 0x219c6ce85628057)))))) (q (q (q (q (q (w 0x1f9414586670056 0x1e0008007002a 0x560ec8529174d 0xec2015c68d000d) (w 0x40418280ad04c2 0x20c32d801f0c46 0x4003817f0682 0xb400a882c8067)) (q (w 0x12c23e80a10872 0x209a00ac013000e 0x10e400a88470092 0x1a3c003847d0096) (w 0x98c4314015800e 0x124c24780cf0cf2 0x13cc126878705d6 0x1c23e84390c82))) (q (q (w 0x20ca016c0150026 0x5405c802d0cf2 0x5600380330056 0x543f180490c09) (w 0xac003843908fa 0x1ffc08940158066 0xdd412b86cd0286 0x1f440c89131a52)) (q (w 0x16dc3308319062e 0x19e441184d30c4e 0x12c40b881d0026 0xcc00a87d7000e) (w 0xb9200ac0c90056 0x12c1b8805b0052 0x5fc1a0802b002a 0x572014c001000e)))) (q (q (q (w 0x1c025802900b6 0x52014c02b002a 0xa6014802d9cda 0xac014833f108d) (w 0xa6003804b0026 0xa4066802d0065 0x1fa2014c0070096 0x4c02386750076)) (q (w 0x12c3ee87df0192 0x4e0148015000e 0x4c3f180c512f5 0xa402587dd002a) (w 0x1c0148605000e 0x3cc2ef801e800f 0xa2c333832307ea 0xaaa003c001000e))) (q (q (w 0x415740138002 0xa600082ac802b 0xac2015c0010609 0x4159402d8002) (w 0xee00080da8067 0xa2a023c00101b9 0x414640498002 0x14e000814e809f)) (q (w 0x155202ac0010aa5 0x405640578002 0x18e000856280b7 0x162a035c0010ad5) (w 0x4216406f8002 0x21e000843a80f7 0x17a2047c0010939 0x431040918002))))) (q (q (q (q (w 0x26600086448127 0x1a92050c0010ced 0x400740a58002 0x1d60008074801f) (w 0x1442053c0010b95 0x42a740a98002 0x2b6000817c8157 0x9ba05bc00102ed)) (q (w 0x40b840b98002 0x30e00082f28177 0x892008c0010021 0x40bc40c58002) (w 0x29142bf84948003 0x3364458864818f 0x207a06bc3c71925 0x16d43e540d98f4a))) (q (q (w 0x33dc1628a4506d6 0x376078882e81b7 0x2a9c0e482570eb1 0x9c405a40e580fa) (w 0x3440468e7501aa 0x23c00f408d811a 0x11c00f40b58142 0x2b400a40e98076)) (q (w 0x3dc02b40f1808e 0x614078801f0076 0x4404e403b8092 0x9ac05b81da8023) (w 0x3d6056803280af 0x3de0a188570119 0x3d600f804701e9 0x3dc34389a70119)))) (q (q (q (w 0x3de01d80c90286 0x1f741df85b70811 0x1c3ed80431822 0x7c023809081fb) (w 0x128c00186c101fa 0x238420984bf0a0a 0x1a1c05087e30286 0x3dc3ef87e700a6)) (q (w 0xe21c803b0192 0x32450a857d0119 0x11e25781430076 0xb4c6088089003d) (w 0x2841a983430fba 0xbec201840d028e 0x12fc26182f50606 0x14143bc8b150e96))) (q (q (w 0x1f7c5b78b9511b2 0x50c25780470fb6 0x1c21c803b0192 0x211436640038006) (w 0x105c2da8059054a 0x27c3a982510282 0xe941178261034e 0x13c05b82d3040e)) (q (w 0x20a43f780a90066 0x42023c04300a6 0x19c1a185730642 0x1a40a382750023) (w 0x1c6a081130ea6 0x9d403f801080cf 0x19c09f81410ea6 0x20b40298047019e)))))))) (q (q (q (q (q (w 0x28434380f5000e 0x4601d87d900a6 0x275c67782bd1489 0x94441387530b6a) (w 0x69c04f8361074a 0x13c05b820705a6 0x9dc01480330156 0x20a43f78779105a)) (q (w 0x2e2014c007104a 0xd0c05882d30bfa 0x1e43a98147012e 0x2e2023c27700d2) (w 0xb4c04b807f0af6 0x4fc0a083430ea6 0xa406780470226 0x1fbc3bc882d04ee))) (q (q (w 0xa600388251052 0x17441528353104d 0x12a4258859d0b6a 0xca40d3809f04a2) (w 0xbd402d864b1a26 0x20b413b86270052 0x209441487ef0ef2 0x28407a4029800e)) (q (w 0x209c0348264808f 0xc5c61e83530d76 0x12a4258859d092a 0xbd402d864b1a26) (w 0x1de44168029008e 0x1f6400888310c4e 0x20943f788290076 0x1c62001c0070006)))) (q (q (q (w 0x4643789ed0632 0xee00380870005 0x14ac2d8818b00d5 0xe0c47682970c22) (w 0x297441383651822 0x3ec343882d03c6 0x209421c8655001a 0x242006c00700a6)) (q (w 0x392033c0530872 0x47c01680cb02c2 0x26406a80d10246 0xdf40708111021e) (w 0x3a4033801906ca 0x209c12c8753028e 0x34343882d14ba 0x10e441487ef00a6))) (q (q (w 0x36003807d104a 0x1bfc17d81170195 0x33bc02c8a590d9a 0x170c5bc8cdb0282) (w 0x29bc7668515015e 0x1f435d8779032e 0xd2c25482168033 0x27b41db83190022)) (q (w 0x12fc14b886f0ca2 0x10c00c88271822 0x20a43f787790c4e 0x1c03e88250d76) (w 0x2a8c1ba801880b3 0x38c23040198a2a 0x50467780711002 0xf4404280b280cf))))) (q (q (q (q (w 0x1b5c2428b3d06c6 0x1d4c383814704f6 0x249c201878900ce 0x20a43f78357037e) (w 0x1c413882d104a 0x249c3ac816a80d3 0x19c038890701c6 0x19e03e814119de)) (q (w 0x5842908b890059 0x22642458067039a 0x166c17a8011097e 0x191c3258ad9042e) (w 0x6403484550946 0x1de435d805901d2 0x1f400688310c4e 0x209421c88290fde))) (q (q (w 0xe00380030076 0xec00180a70fb1 0x1fac0a1808c8007 0x3600188131032) (w 0x1d4417a81470d2d 0x207413b8b6f11b2 0x1de400384af010e 0x1c40c88150fd6)) (q (w 0x14c25b80468023 0x1c04380111042 0xc409800d0fae 0xc0c17d83ea8007) (w 0x1d742198a20801b 0x11c6988403082a 0x2b2c09e40118142 0x1d740a3809b04e6)))) (q (q (q (w 0xca42018415097e 0x16c0158d310a02 0x12bc0a182770022 0x2dc442f8865105e) (w 0x20bc4328627107a 0x207c4178087000e 0x11e2008c0070006 0xb540518009018a)) (q (w 0x17b460880fb1a56 0x304442485b706d2 0x1d9c25f84c30992 0x201c21c80470826) (w 0x1bc42f8053107a 0x207c4178687000e 0x20bc04380030022 0x17a001c0070006))) (q (q (w 0x1a3441688610512 0x17c25f87668013 0x3a2008c0030012 0x11f45a3818901f6) (w 0x222c5dd84a30872 0x240088825104e 0x1a1400380030096 0x1a3440e40098006)) (q (w 0x204c3d080090006 0x2425380d9102a 0xe00380030c3e 0x1a2a004c2190315) (w 0x11834a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,140203235876904),(1,15033426006),(2,982955222011022847953982242820),(3,229),(4,1026918032893575209),(5,17047003262),(6,1842040974185308206),(7,138552827412601),(8,100617059221544),(9,12617924772),(10,11946721428),(11,17114521721),(12,314474552821523216903898062889),(13,572025877991710728),(14,819723858168438838),(15,9798992004),(16,100616320876584),(17,2147663877),(18,563012082338586711),(19,572025877991710761),(20,67704827091345013958172712),(23,16979533911),(24,105785695243270312113651790),(25,12617810068),(26,69277353599062),(27,38388006967747942606889015),(28,1013429225922199728),(30,69827377897549),(31,2555860939762476932875519489753092),(32,62128246087721),(34,6509740049),(35,12617564200),(36,1499315),(37,2040039),(38,125359426076772),(39,1532083),(40,123707272970294),(41,2072765),(42,12617965732),(43,95118896988200),(45,1548462),(46,117656066457686),(48,567521730890563670),(49,17114259606),(50,563012082338553911),(54,1026889992394014806),(56,2751725573),(58,114361894051976),(59,222655534260256),(61,15302590611),(64,80274080735272),(65,1343635),(67,125350835830825),(69,1008874494372872279),(71,12617924741),(73,666601471911698524),(74,963870384137904182),(78,1044931881714384936),(80,1540243),(81,12483698728),(82,17114259591),(83,1761463),(86,11074052136),(90,12617924742),(91,11611185192),(93,1315075283132653589),(94,117656066662507),(95,6936714450024341626902),(96,8322375776),(97,12685074472),(98,74962256289203566765539368),(99,314474552452529780388885184574),(100,1491011),(102,138546787582048),(105,1139528361791397984),(107,67103352950386161659338790),(109,41210773702834992585516346563501563926),(110,1117015861346697302),(111,1828833990493386553148740164743819244096258054),(115,123709420437590),(116,1220742),(118,126458937704550),(119,138546787590231),(120,11946467368),(124,131949851967584),(132,1144038012692185174),(133,1116971880478326804),(141,136354542370936),(144,819724409534857270),(171,10134233096),(204,463926292795170823),(206,60480052191239),(212,127005338427432),(213,100616522227752),(214,127005875298344),(215,127004801294376),(226,68726724763669),(235,128104984256552),(237,792724804889280552),(241,1117024664621449257),(242,1044931881580167208),(251,118209782366374),(253,8560329651539981877303),(256,68727060832288),(258,262474118076930293647676858374),(270,16711123056),(275,534855081420111061080647417906),(276,69521425955105634350530710),(282,572025879065714767),(314,11879456808),(315,16174686248),(322,38085074275327716654104598),(338,69826370822199),(361,1564844),(374,1040449723704950919),(390,1080932088410931287),(392,7181475876),(414,1080982120351064196),(415,8389533793),(424,9150233644884560494609),(425,21104029996760417836154294109888528428),(436,572013784303329327),(448,53332152868872),(464,15053020595190753755202),(481,1040453574210543748),(486,6752080356857432825943),(502,69826572378191),(503,504463087085592613),(507,136354542354552),(531,572019281996062765),(533,572025879736803407),(537,9150242665829321605160),(538,62126098341929),(553,140204376522848),(555,12282282119),(562,7584096333),(567,7969660041314437996604),(604,100615112917032),(608,1416241616946128259159331978041594020624482310),(618,1026939472229482628),(625,132506789404712),(628,314474553079809161883411824695),(632,1080944184649654312),(639,171521090464356158835883649262087309901865),(664,69825901289527),(691,1143993478646046817),(700,69827377799245),(817,14647106643979600658450),(820,572019281996038231),(843,103366375375008),(847,1751958533056086060),(849,1842008532686258180),(851,69827377766487),(861,69827377618952),(866,1769972931565568044),(870,1819512527466643500),(876,309519165886922851918186823735),(877,14499618272979467206722),(893,14942340130748496445506),(895,14610298737421724516418),(907,3318111),(928,38388006967750141965844546),(932,123709823836368),(935,3800470679780835377161),(955,110621398517234025747955790),(956,4686036006805168758850),(964,68726255394893),(965,70126220505419381507285014),(968,34156065568772145859969028),(973,117656200806486),(974,8560329651541592694839),(979,563017030543646797),(980,76776087785532471915823172),(1016,15091224629179664637984),(1022,123616465476733269268643844),(1037,69827377619015),(1098,136350247354464),(1099,16711139452),(1101,8456732792),(1107,68726724984891),(1109,990873288660639780),(1124,572019281996005438),(1126,8523409190731657134287),(1129,563012082607071292),(1132,69827377725500),(1133,69827377242133),(1136,62128917299232),(1137,69826572460119),(1159,62128917282848),(1161,62128917102633),(1162,5369282601),(1170,6912925715),(1172,53332152868884),(1194,47834259308599),(1200,18777495616066588343973959022728495108),(1231,311992929939422362203222278210),(1234,68726725271643),(1235,16107004001),(1241,118761685811348),(1253,572025878931587117),(1259,60480052568102),(1268,572019281996062758),(1270,69827377872990),(1277,127005875388591),(1287,9371981886633818906665),(1302,572019282331623472),(1305,1076429038002413616),(1307,47832446959624),(1313,12282282134),(1326,4685981958111746252841),(1332,69825901322327),(1335,495452590638030889),(1336,68726255362056),(1337,7584178224),(1344,138553766846531),(1352,53332153065504),(1362,463926291654434857),(1369,572019281996062790),(1376,7584178256),(1378,572025879736918076),(1388,8389361723),(1398,486444287844851717),(1402,999917878962077719),(1411,6778568709),(1413,311992929976338370547801489474),(1425,56631627382820),(1439,8412697201091672653972),(1482,8389402718),(1501,572025879736918108),(1522,120960776290437),(1539,999917878962176135),(1544,1040453574143393927),(1589,999917878961823879),(1618,119687567288493311217205314),(1621,572025879736934462),(1628,47832446869511),(1632,47832447131668),(1655,180241),(1660,47833453936695),(1673,69827377856572),(1683,860257356205662311),(1688,8389402704),(1704,104465886920839),(1711,17113677920),(1721,140200014921751),(1737,62129789829197),(1740,103364830945329),(1742,1116993323036344440),(1755,508963389318815791),(1756,172884213794315999365151217887529065201710),(1786,47831507533831),(1821,69825095983126),(1839,7010587004604886327383),(1850,6510190624),(1858,1040435979809603719),(1859,4685981958111276490793),(1873,4058747614811174461495),(1894,463926289976598566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2192015c1ab1aa1 0x2543f2402d801e 0xbc343885e8077 0x217a02cc459005a) (w 0x164001405f861a 0x12407884b880b3 0xc353805880cf 0x1a61928e5e80b3)) (q (w 0xc353821d00b1 0x164471800280b3 0x20bc346882c80b3 0x19a402c80030116) (w 0x20bc02588270a2a 0x16400188250116 0x14c4001406b800e 0x344c2588db880df))) (q (q (w 0x20a43f7882511b2 0x1e6003800300b2 0x1e417a8029008d 0x7ec3c582a50632) (w 0x1bc41384e30f3a 0xc03580eb105a 0x1ac001802700b2 0x145449284c0804f)) (q (w 0x20a43f780298332 0x1c02c88250006 0x1e602d80b480df 0x209c03fc9fb1d0a) (w 0x1aec538832500de 0x120c03d806700fa 0x116401387d90092 0x164412806b0006)))) (q (q (q (w 0x1a44124067800e 0x1c024800300b2 0x12c41380270fb2 0x1de2001c05900ce) (w 0x1ac00188290fde 0xe0038059104a 0x1c41d80278d22 0x31c18b835280b3)) (q (w 0xad4064800309e6 0x14544e586270f4e 0xad4064807680cf 0x1b342548ad880d3) (w 0x1be02d804680d7 0xda403389cb00d5 0x12cc59f406b8a2a 0xf0c46680e917ca))) (q (q (w 0x11ec21c84dd1822 0x31ac04e4077800e 0x1d6c023827509e2 0x1a4325814105ea) (w 0x15cc033806b0952 0x11ec03d8077108e 0x189c02c884f0c3e 0xc344886109ba)) (q (w 0x19e0038027103a 0x16403b8019108d 0x1a24430884f1006 0x9c40e80670006) (w 0x6405387e28033 0x217a00cc027103a 0x9c00180190d1e 0x272c75182048033))))) (q (q (q (q (w 0x1834304865d0586 0x25542338319062e 0x64075805919f2 0x1ae069802c80cf) (w 0xd4a03dc45909e6 0x162042c5151396 0x2452014c0190052 0x236c20d810f08be)) (q (w 0x1fc438487770282 0x1bec37f86db0e6e 0x189c00184f30742 0x1f453886bb0052) (w 0x332014c01900b2 0x13cc03d80898d12 0x10c07488aa80f7 0x1ff435183ef0946))) (q (q (w 0xe8417d88a715b2 0x2c1c1c98395010a 0x1d3c11a8a69124a 0x642bc851506e2) (w 0x206c37f404380b2 0x32e40398067000a 0x213c40185790036 0x3ac71d853100be)) (q (w 0xa400c802700b2 0x213c40180eb1c76 0xa6013801900be 0xc94021807f108d) (w 0x17c01487e30092 0x9c42788030032 0x9e34780028033 0x1dc00140198032)))) (q (q (q (w 0x10e003804c8053 0x232433083e30061 0x642db800309e6 0x2c8c05d810e8063) (w 0x1362f88389071a 0x13412d814100d1 0x1b4c3598031057a 0x1b34362869f0e2e)) (q (w 0x109c28a8db7054a 0x275c55984f30182 0x642db80030086 0x13634487e68063) (w 0x212a018c0030062 0x166073868900ee 0xcf2018c0030062 0x642f18a4301e2))) (q (q (w 0x27a400c405f8092 0x63c0d680ed00cf 0x39c021803100be 0x297402640318006) (w 0xc02180190062 0xc402c80028063 0x19c0c781f68063 0x10c07380310092)) (q (w 0xbb403c40438006 0x10c344884b13f6 0xc07380310092 0x3a405684d48063) (w 0x8a40ce80fb01be 0xc542a184f308f6 0x20dc4f684bf1956 0xc00c85b70296)))))) (q (q (q (q (q (w 0x1c01887db000e 0xe415b82268087 0x1d0417a82530fbe 0x14545628067145a) (w 0x32ac18a80430b1e 0x6431380030b6e 0x20d201cc0310192 0xe400380438052)) (q (w 0x644218778809b 0x32401c804d0052 0x11ec06b40298062 0x16dc7438197097e) (w 0x1f6c02180030032 0x1de2014c0070052 0xa400c80310192 0x2b0420187488073))) (q (q (w 0xa45dd84a30072 0xa600c80310006 0xa201cca5d0031 0x1fac3bc4029814e) (w 0x6401488151032 0x3a014c0070062 0x116400184f301a6 0x1cc00240318052)) (q (w 0xf400d86ff1972 0x3ac71d8837006e 0xc401480190856 0x1c06487db000e) (w 0x19840a58d98800b 0x64001857f14e6 0xbd43bc80310c4e 0x1400dc58f1a26)))) (q (q (q (w 0x1606480310032 0x13a441a81e30f39 0x178c41b87db006e 0x6400280c90c3e) (w 0x6c00380310052 0x1601880190192 0x7c02d80f30021 0x3c4192802b008e)) (q (w 0x1a5a00dc0050092 0x12404780130012 0xf3441a4009800e 0x52c004805b13f6) (w 0xa400280490006 0x1c00c801b0062 0x190454087788037 0x1c00c80310036))) (q (q (w 0xc440b08054803f 0x6c56282f5003e 0x160188019000a 0x1400184f30111) (w 0x7e51680188037 0x7c1298d270685 0xc27982f5112a 0x6c00c883d0b1e)) (q (w 0x645628007000a 0x1c00d8005107a 0x10cc067810a803f 0x1405b80570066) (w 0xdac1a84031835e 0x1d740d780190aba 0x4c0eb8a33000a 0x94c13a80a3009e))))) (q (q (q (q (w 0x3ac01882d30686 0x64002883d0052 0x11c0508895000e 0x1f9400d84f305ea) (w 0x14001801f1092 0x20f400d8019158a 0xc3478007000a 0xe840068ac4803f)) (q (w 0x1e2c71d865d1b26 0x78c21a83ed01b6 0x642c780eb0bc6 0xa442980391092) (w 0x6c064883d003e 0xc3478007000a 0x3434787e4801b 0xa006c0050006))) (q (q (w 0x11a00dc00507ee 0x44037401f8186 0x141928d9d0056 0x46006804901e2) (w 0x2b1417a88950011 0x6c006800309e6 0x640088005107a 0x2582001c027000e)) (q (w 0x2694585400581a2 0x2c404b80468013 0x100c0a3808100ea 0x1a1c4348d310ace) (w 0x312006c00304ee 0xf6c60884790146 0x267c07d861b009e 0xbc02380131046)))) (q (q (q (w 0x12fc243886900a6 0x218c4708201121e 0x20c0a18e75001a 0x219c407885b0016) (w 0x3a44d9400d8006 0x13743d48c0706ae 0x1a2421c847b00ee 0x15ca008c003000e)) (q (w 0x76c0f2805b0352 0x1d8413a8081017e 0x4441180eb19de 0x2c04186910296) (w 0x1c00688330fd2 0x3c4010400d8006 0xc00680490016 0x46001889a801b))) (q (q (w 0x4e003867d1075 0x8c548803f108d 0x19f43ad81430002 0x4c00e80eb008a) (w 0x5c3cd802f001e 0x3e00180c9001a 0x34007867d10bd 0x12bc339802c801f)) (q (w 0x3400b81430a0a 0x42009c00f0826 0x3c0098019867e 0x3c6af800c801f) (w 0x24c096846e8027 0x1ec02e401b819e 0x5c33f8812803b 0x1c33f88248043))))))) (q (q (q (q (q (w 0x1b6400088268047 0x3ac67788290ea6 0x19fc3ec40018cfe 0x1ac01080230002) (w 0x3c064800d002e 0x114c00640018026 0x7a000c00f0002 0x60068001014a)) (q (w 0x225c000400d8d1a 0x3443182010006 0xc41980030286 0x434780010cf2) (w 0x34c43c48ca48003 0x21a40688663172a 0x203c42d802f021a 0x50c04380eb1082))) (q (q (w 0x219c00380030002 0x1fa40438a0f0096 0x400180071066 0x3a40d88456801b) (w 0x3e02a801500b6 0xc005800d0092 0x21a009c67d001b 0x4c416807d0702)) (q (w 0x18a00ac0070002 0x543f1807d02ae 0xc0098863105a 0x3e434880138002) (w 0x4e001801309e6 0xc003806d1079 0xc04380dc802b 0x1200bc001000e)))) (q (q (q (w 0x24a403884651bea 0x4c05e808b0286 0x5c22c803b0192 0x1943ed40058002) (w 0x13fa00fc0070026 0xdc400f858f14e2 0x942098913134e 0x104064807d0bc6)) (q (w 0x7e00180010026 0x28dc57680090f21 0x1f642c78a7101d6 0x1400f88251052) (w 0x32403e80130082 0x1c0008003002e 0x1400c882e800b 0xbc01640058026))) (q (q (w 0xcfc004c01708b2 0x6c08740198026 0x20cc412806301c2 0x5c22c84830032) (w 0x1403e80130012 0x260008003000e 0x2d400882f511a5 0x219c417883d014a)) (q (w 0x4c00280490012 0x3ba002c003000e 0x142798061005e 0x2bd414240098006) (w 0x2a942dd8ecd06d6 0x1dc426819714de 0x4c411847b09ba 0x40018015000a))))) (q (q (q (w 0x1409080350cfe 0x19fc42040118006 0xc0038005002b 0x33040e28110802f) (w 0x144000807d01d6 0x2400880170b1e 0x2600180050026 0x52008c4f30039)) (q (w 0x3a003c003000e 0x12005c0490016 0x19fc00180090212 0xc005400f800a) (w 0x43c09280928017 0x2946b980e90222 0x116400880070016 0x24024807d001e))) (w 0x600080050026 0xc000811b0009 0x2001c6790003 0x1800d0d1e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h28 h36 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h122 h123 h128 h188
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
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4094,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1068 85),Z2009,Z2908⟩,⟨Z179,(R u57 Z1242 57),(R u106 Z2261 106),(R u128 Z3301 128)⟩,⟨(R Z562 u76 76),(R u14 Z1519 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666⟩,⟨Z925,Z1810,(R u37 (R u21 Z2719 21) 37),Z4002⟩⟩,⟨⟨⟨Z35,Z4131,Z35,Z35⟩,(R u85 Z1107 85),Z2051,(R u128 Z3095 128)⟩,⟨(R u79 Z346 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,Z3325⟩,⟨(R u14 Z674 14),(R u96 (R u79 Z1582 79) 96),Z2548,Z3773⟩,⟨Z959,(R u37 (R Z1888 u5 5) 37),Z2777,Z4020⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4147,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1154 u151 151),(R u121 Z2106 121),Z3158⟩,⟨(R u65 Z437 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2383,Z3505⟩,⟨(R u14 (R u12 Z788 12) 14),(R u128 (R u96 Z1648 96) 128),(R Z2593 u122 122),Z3872⟩,⟨Z992,(R u37 Z1911 37),Z2823,Z4041⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4163,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1213 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z512,(R u21 Z1462 21),(R u79 Z2418 79),Z3609⟩,⟨Z883,(R u106 Z1755 106),Z2674,Z3917⟩,⟨(R Z1039 u92 92),(R u37 Z1961 37),Z2858,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4098,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1076,Z2019,(R u57 Z2926 57)⟩,⟨Z285,Z1256,(R u37 Z2281 37),(R u128 (R u96 Z3306 96) 128)⟩,⟨(R u12 Z576 12),Z1533,(R u128 Z2473 128),Z3690⟩,⟨Z930,(R u36 Z1819 36),(R u101 (R u85 Z2745 85) 101),Z4006⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4135,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1111 85),(R Z2058 u100 100),(R u57 Z3111 57)⟩,⟨Z400,Z1331,(R u14 Z2339 14),Z3384⟩,⟨(R u14 Z687 14),(R u96 (R u79 Z1587 79) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3816⟩,⟨Z969,(R u101 Z1892 101),Z2792,Z4026⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4151,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),(R u106 Z2156 106),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),Z1384,Z2390,Z3521⟩,⟨(R u79 Z812 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3901⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z2830,Z4045⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,Z1218,Z2201,(R u128 Z3241 128)⟩,⟨(R u12 Z521 12),(R u85 Z1482 85),Z2425,Z3613⟩,⟨Z898,(R Z1761 u100 100),Z2680,Z3984⟩,⟨(R u21 Z1046 21),(R u37 Z1972 37),Z2869,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),Z2025,(R u121 Z2939 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R u121 Z1274 121),(R Z2299 u173 173),(R u128 (R u96 Z3310 96) 128)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1544,Z2483,Z3752⟩,⟨Z941,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2765,Z4010⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4139,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1130 21),(R u57 Z2076 57),Z3129⟩,⟨Z404,(R Z1339 u122 122),(R u14 Z2349 14),Z3430⟩,⟨(R (R u14 Z695 14) u142 142),Z1592,Z2577,Z3821⟩,⟨Z979,(R u101 Z1898 101),Z2799,Z4030⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4155,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1180,(R (R u106 Z2166 106) u122 122),(R u128 Z3198 128)⟩,⟨(R u14 (R u12 Z460 12) 14),(R (R Z1392 u92 92) u123 123),(R Z2406 u15 15),Z3545⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),Z2630,Z3908⟩,⟨Z1018,(R u101 Z1938 101),Z2839,Z4049⟩⟩,⟨⟨(R u12 Z155 12),(R u96 Z1222 96),(R Z2217 u123 123),(R u128 Z3291 128)⟩,⟨(R Z538 u15 15),(R u85 Z1493 85),Z2429,Z3641⟩,⟨Z904,(R u36 Z1773 36),Z2688,Z3990⟩,⟨(R u21 Z1057 21),(R u101 Z1986 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4127,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),Z2031,(R u121 Z2943 121)⟩,⟨Z332,Z1288,(R u101 Z2316 101),Z3319⟩,⟨(R u79 Z656 79),Z1571,(R u121 Z2516 121),Z3756⟩,⟨Z946,(R u37 Z1873 37),Z2769,Z4015⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4143,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1141 21),(R u121 (R u106 Z2093 106) 121),(R u121 Z3143 121)⟩,⟨(R u1 Z414 1),Z1353,(R u106 Z2367 106),Z3496⟩,⟨(R u79 Z773 79),(R u79 Z1599 79),(R Z2588 u122 122),Z3825⟩,⟨Z985,(R u37 Z1906 37),Z2812,Z4034⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1201,Z2170,Z3226⟩,⟨(R u12 Z473 12),(R u21 Z1452 21),Z2413,Z3551⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1724 36),(R Z2642 u123 123),Z3913⟩,⟨Z1031,Z1957,Z2852,Z4056⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1227,(R Z2222 u123 123),(R u128 (R u96 Z3297 96) 128)⟩,⟨(R u79 Z555 79),Z1507,Z2444,Z3651⟩,⟨Z921,Z1785,(R Z2699 u100 100),Z3998⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),(R u128 Z2894 128),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4095,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1069 85),Z2011,(R u57 Z2923 57)⟩,⟨(R (R Z189 u76 76) u100 100),(R u57 Z1245 57),(R (R Z2274 u76 76) u100 100),(R u128 Z3302 128)⟩,⟨(R u12 Z566 12),(R u14 Z1520 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668⟩,⟨Z927,Z1811,(R u37 (R u21 Z2720 21) 37),Z4003⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4132,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),Z2052,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z370,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2329,Z3327⟩,⟨(R u14 Z683 14),(R u96 Z1584 96),Z2551,Z3810⟩,⟨Z962,(R u101 Z1889 101),Z2778,Z4021⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R u85 Z1157 85),(R u106 Z2148 106),Z3166⟩,⟨(R u65 Z440 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2385,Z3506⟩,⟨(R u14 (R u12 Z790 12) 14),(R u96 (R Z1653 u92 92) 96),Z2594,Z3898⟩,⟨Z995,(R u37 Z1913 37),Z2824,Z4042⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4164,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1214,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z515 12),(R Z1470 u157 157),Z2420,Z3610⟩,⟨Z894,(R u106 Z1756 106),Z2675,Z3981⟩,⟨(R Z1040 u92 92),(R u37 Z1969 37),Z2859,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4099,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1077 21),Z2020,(R u57 Z2927 57)⟩,⟨Z286,(R u121 Z1265 121),(R u37 Z2287 37),(R u128 Z3307 128)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u96 Z1537 96),(R u128 Z2475 128),Z3697⟩,⟨Z932,(R u36 Z1822 36),(R u101 (R u85 Z2746 85) 101),Z4007⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4136,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1112 85),(R Z2062 u100 100),(R u57 Z3112 57)⟩,⟨Z401,(R (R Z1336 u92 92) u122 122),Z2343,Z3385⟩,⟨(R u14 Z689 14),(R u96 Z1588 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3817⟩,⟨Z970,(R u101 Z1894 101),Z2796,Z4027⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4152,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1168 85),(R u106 Z2158 106),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z450 65),(R (R Z1389 u92 92) u123 123),Z2394,Z3522⟩,⟨(R u96 (R u79 Z813 79) 96),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3902⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1935 101),Z2832,Z4046⟩⟩,⟨⟨(R u12 Z149 12),(R u96 Z1219 96),Z2205,(R u128 Z3246 128)⟩,⟨(R u12 Z522 12),(R u85 Z1487 85),(R u79 Z2426 79),Z3632⟩,⟨Z899,Z1765,Z2682,Z3985⟩,⟨(R u21 Z1048 21),(R u37 Z1974 37),Z2875,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4124,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1081 21),(R u36 Z2028 36),(R u121 Z2940 121)⟩,⟨(R (R Z322 u5 5) u15 15),(R u121 Z1277 121),(R u101 Z2304 101),(R u128 Z3311 128)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1551 u78 78),Z2488,Z3753⟩,⟨Z943,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2766,Z4012⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),(R u57 Z2080 57),(R u121 Z3132 121)⟩,⟨Z405,(R (R Z1340 u92 92) u122 122),(R u106 Z2356 106),Z3488⟩,⟨(R u79 Z759 79),(R u79 Z1596 79),Z2580,Z3822⟩,⟨Z980,(R u101 Z1901 101),Z2803,Z4031⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,(R (R u106 Z2167 106) u122 122),(R Z3209 u122 122)⟩,⟨(R u12 Z462 12),(R Z1393 u123 123),(R Z2408 u15 15),Z3546⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),Z2636,Z3909⟩,⟨Z1019,(R u101 Z1939 101),Z2849,Z4051⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1224,(R Z2219 u123 123),(R u128 (R u96 Z3294 96) 128)⟩,⟨(R u79 Z550 79),Z1496,Z2435,Z3642⟩,⟨Z906,(R u36 Z1774 36),(R Z2694 u100 100),Z3991⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1104 85),Z2035,(R u121 Z2944 121)⟩,⟨(R u79 Z334 79),Z1305,(R u101 Z2317 101),Z3321⟩,⟨(R u79 Z657 79),(R (R Z1574 u15 15) u32 32),Z2537,Z3765⟩,⟨Z954,(R u37 Z1875 37),Z2770,Z4016⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4144,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1142 21),(R u121 (R u106 Z2096 106) 121),(R u121 Z3144 121)⟩,⟨(R u1 Z415 1),Z1355,(R u106 Z2372 106),Z3500⟩,⟨(R u79 Z774 79),(R u128 (R u96 Z1636 96) 128),(R Z2589 u122 122),Z3854⟩,⟨Z988,(R u37 Z1907 37),Z2813,Z4036⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4160,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1203 u32 32),Z2181,Z3227⟩,⟨(R u106 Z495 106),(R u21 Z1456 21),Z2414,Z3557⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1725 36),(R Z2644 u123 123),Z3914⟩,⟨(R Z1036 u92 92),Z1958,Z2854,Z4057⟩⟩,⟨⟨(R u36 Z160 36),(R u96 Z1228 96),(R u106 Z2250 106),(R u128 Z3298 128)⟩,⟨(R u79 Z556 79),(R u14 Z1510 14),Z2450,Z3661⟩,⟨Z922,Z1791,Z2700,Z3999⟩,⟨(R u85 Z1064 85),(R u101 Z1997 101),(R u128 Z2896 128),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4096,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1073 85),(R u36 Z2016 36),(R u57 Z2924 57)⟩,⟨(R (R Z191 u76 76) u100 100),(R u57 Z1248 57),Z2276,(R u128 (R u96 Z3303 96) 128)⟩,⟨(R u12 Z567 12),(R u96 Z1527 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670⟩,⟨Z928,(R Z1813 u100 100),(R u101 (R u85 Z2736 85) 101),Z4004⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4133,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),Z2053,Z3105⟩,⟨Z373,Z1319,Z2332,Z3328⟩,⟨(R u14 Z684 14),(R u96 (R u79 Z1585 79) 96),Z2560,Z3811⟩,⟨Z967,(R u101 Z1890 101),Z2790,Z4024⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4149,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),(R u106 Z2152 106),Z3178⟩,⟨(R u65 Z443 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2387,Z3517⟩,⟨(R u12 Z795 12),Z1659,Z2610,Z3899⟩,⟨Z1001,(R Z1931 u166 166),Z2827,Z4043⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4165,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z516 12),(R u85 Z1475 85),(R u79 Z2421 79),Z3611⟩,⟨Z896,Z1757,Z2677,Z3982⟩,⟨(R Z1041 u92 92),(R u37 Z1970 37),Z2862,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4100,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),(R u36 Z2022 36),(R u57 Z2928 57)⟩,⟨Z289,(R u121 Z1268 121),(R u37 Z2290 37),(R u128 (R u96 Z3308 96) 128)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u96 Z1539 96),(R u128 Z2478 128),Z3701⟩,⟨Z933,(R u36 Z1825 36),Z2753,Z4008⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4137,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,(R Z2063 u100 100),(R u57 Z3117 57)⟩,⟨Z402,(R (R Z1337 u92 92) u122 122),(R u14 Z2344 14),Z3425⟩,⟨(R u14 Z690 14),(R u96 (R u79 Z1589 79) 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3818⟩,⟨Z971,(R u101 Z1895 101),Z2797,Z4028⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4153,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),(R u106 Z2161 106),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z455,(R (R Z1390 u92 92) u123 123),Z2399,Z3524⟩,⟨(R u96 Z823 96),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3904⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z2837,Z4047⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1220,Z2211,Z3252⟩,⟨Z528,(R u85 Z1488 85),(R u79 Z2427 79),Z3635⟩,⟨Z901,(R u36 Z1770 36),Z2684,Z3986⟩,⟨(R u21 Z1049 21),(R Z1983 u167 167),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),(R u36 Z2029 36),(R u121 Z2941 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u121 Z1280 121),(R u101 Z2310 101),Z3317⟩,⟨Z618,Z1553,(R u57 Z2490 57),Z3754⟩,⟨Z944,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2767,Z4013⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4141,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),(R u57 Z2083 57),(R u121 Z3137 121)⟩,⟨Z406,Z1341,(R u106 Z2361 106),Z3491⟩,⟨(R u79 Z771 79),Z1597,Z2583,Z3823⟩,⟨Z982,(R u101 (R Z1904 u69 69) 101),Z2806,Z4032⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4157,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1189,(R (R u106 Z2168 106) u122 122),Z3211⟩,⟨(R u14 (R u12 Z470 12) 14),Z1447,Z2409,Z3547⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),Z2639,Z3911⟩,⟨Z1022,(R u101 Z1940 101),Z2850,Z4052⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1225 96),(R Z2220 u123 123),(R u128 Z3295 128)⟩,⟨(R u79 Z551 79),Z1500,Z2437,Z3644⟩,⟨Z908,(R u36 Z1775 36),(R Z2697 u100 100),Z3992⟩,⟨(R u85 Z1060 85),(R u101 Z1988 101),(R u128 Z2887 128),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4129,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1105 85),Z2046,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u79 Z335 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3322⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1577 u15 15) u32 32),Z2541,Z3767⟩,⟨Z956,(R u37 Z1878 37),Z2771,Z4017⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4145,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1143 21),(R u121 (R u106 Z2100 106) 121),(R u121 Z3150 121)⟩,⟨(R Z429 u137 137),Z1358,(R Z2379 u78 78),Z3501⟩,⟨(R u79 Z775 79),(R u128 (R u96 Z1641 96) 128),(R Z2591 u122 122),Z3866⟩,⟨Z989,(R u37 Z1908 37),Z2814,Z4037⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4161,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1206 u32 32),Z2183,Z3231⟩,⟨(R u106 Z505 106),(R u21 Z1458 21),(R u79 Z2415 79),Z3560⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1728 36),(R Z2645 u123 123),Z3915⟩,⟨(R Z1037 u92 92),(R u37 Z1959 37),Z2855,Z4058⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1235,(R u106 Z2252 106),(R u128 (R u96 Z3299 96) 128)⟩,⟨(R u79 Z557 79),(R u14 Z1517 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨Z923,Z1808,(R u37 (R u21 Z2710 21) 37),Z4000⟩,⟨(R u85 Z1065 85),(R u101 Z1998 101),(R u128 Z2902 128),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4097,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2017 36),(R u57 Z2925 57)⟩,⟨(R Z270 u5 5),(R u57 Z1251 57),(R u37 Z2278 37),(R u128 (R u96 Z3305 96) 128)⟩,⟨(R u12 Z570 12),(R u96 Z1530 96),(R u128 Z2467 128),Z3689⟩,⟨Z929,(R Z1814 u100 100),(R u101 (R u85 Z2742 85) 101),Z4005⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),Z2057,(R u57 Z3106 57)⟩,⟨(R Z375 u136 136),Z1322,(R u14 Z2333 14),Z3375⟩,⟨(R u14 Z685 14),(R u96 Z1586 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3813⟩,⟨Z968,(R u101 Z1891 101),Z2791,Z4025⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4150,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),(R u106 Z2154 106),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z446 65),Z1381,Z2388,Z3519⟩,⟨(R u96 (R u79 Z811 79) 96),(R u37 (R u1 Z1666 1) 37),Z2613,Z3900⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1932 101),Z2829,Z4044⟩⟩,⟨⟨⟨Z139,Z4166,Z139,Z139⟩,(R u96 Z1216 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3239 128)⟩,⟨(R u12 Z520 12),(R u85 Z1481 85),(R u79 Z2424 79),Z3612⟩,⟨Z897,(R u106 Z1758 106),Z2678,Z3983⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),Z2863,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4101,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1079 21),(R u36 Z2023 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z294 u69 69) u78 78),(R u121 Z1271 121),(R u37 Z2291 37),(R u128 (R u96 Z3309 96) 128)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u96 Z1541 96),(R u128 Z2480 128),Z3703⟩,⟨Z936,(R u36 Z1831 36),Z2764,Z4009⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4138,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,Z2064,(R u57 Z3118 57)⟩,⟨Z403,(R (R Z1338 u92 92) u122 122),(R u14 Z2345 14),Z3427⟩,⟨(R (R u14 Z692 14) u142 142),(R u79 Z1591 79),Z2571,Z3820⟩,⟨Z972,(R u101 Z1896 101),Z2798,Z4029⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4154,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),(R (R u106 Z2164 106) u122 122),(R u128 Z3187 128)⟩,⟨Z459,(R (R Z1391 u92 92) u123 123),(R Z2404 u15 15),Z3525⟩,⟨Z830,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3905⟩,⟨Z1016,(R u101 Z1937 101),Z2838,Z4048⟩⟩,⟨⟨(R u36 Z151 36),Z1221,Z2214,(R Z3263 u123 123)⟩,⟨Z532,(R u85 Z1490 85),(R u79 Z2428 79),Z3639⟩,⟨Z903,(R u36 Z1771 36),Z2686,Z3989⟩,⟨(R u21 Z1052 21),(R u101 Z1985 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1085 21),(R u36 Z2030 36),(R u121 Z2942 121)⟩,⟨(R u79 Z331 79),Z1282,(R u101 Z2311 101),Z3318⟩,⟨(R u14 Z628 14),Z1566,Z2511,Z3755⟩,⟨Z945,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2768,Z4014⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4142,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1140 21),(R Z2086 u42 42),(R u121 Z3138 121)⟩,⟨(R u1 Z408 1),Z1352,(R u106 Z2366 106),Z3495⟩,⟨(R u79 Z772 79),(R u79 Z1598 79),Z2586,Z3824⟩,⟨Z983,Z1905,Z2811,Z4033⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1195,(R (R u106 Z2169 106) u122 122),Z3225⟩,⟨(R u14 (R u12 Z471 12) 14),(R u21 Z1449 21),(R u79 Z2412 79),Z3548⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,(R Z2641 u123 123),Z3912⟩,⟨Z1028,(R u101 Z1941 101),Z2851,Z4055⟩⟩,⟨⟨(R u12 Z158 12),(R u96 Z1226 96),(R Z2221 u123 123),(R u128 Z3296 128)⟩,⟨Z554,(R u14 Z1506 14),Z2439,Z3645⟩,⟨Z920,Z1782,(R Z2698 u100 100),Z3997⟩,⟨(R u85 Z1061 85),(R u101 Z1995 101),Z2889,Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4130,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1106 85),Z2047,Z3052⟩,⟨(R u79 Z343 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3323⟩,⟨(R u14 Z672 14),(R u96 Z1580 96),Z2547,Z3769⟩,⟨Z957,(R u37 Z1885 37),Z2776,Z4018⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),(R u121 Z2102 121),Z3155⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2382,Z3503⟩,⟨Z777,(R u128 (R u96 Z1647 96) 128),(R Z2592 u122 122),Z3868⟩,⟨Z990,(R u37 Z1910 37),Z2815,Z4040⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1208 u32 32),Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z506 u76 76) u78 78),(R u21 Z1461 21),(R u79 Z2417 79),Z3608⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1737 u42 42),(R Z2646 u123 123),Z3916⟩,⟨Z1038,(R u37 Z1960 37),Z2856,Z4059⟩⟩,⟨⟨Z173,(R u57 Z1239 57),Z2255,(R u128 (R u96 Z3300 96) 128)⟩,⟨Z558,Z1518,(R (R Z2457 u44 44) u176 176),Z3665⟩,⟨Z924,Z1809,(R u37 (R u21 Z2716 21) 37),Z4001⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R u128 Z2903 128),Z4093⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
