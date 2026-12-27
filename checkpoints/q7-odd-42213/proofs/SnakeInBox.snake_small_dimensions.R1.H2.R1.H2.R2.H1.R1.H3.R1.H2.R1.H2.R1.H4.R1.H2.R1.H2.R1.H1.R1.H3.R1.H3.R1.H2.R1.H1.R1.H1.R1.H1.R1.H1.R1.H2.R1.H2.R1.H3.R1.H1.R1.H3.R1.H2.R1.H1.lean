import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2610982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772467302) (lf 57349) (lf 57349)) (lf 7449485359) (lf 6510223433) (lf 68727664902236)) (node (lf 13490004101) (lf 34088551759894) (lf 68725718605909) (lf 3326245)) (node (lf 12550627475) (lf 4026925088) (lf 495453140528185382) (lf 116557896908816)) (node (lf 88859811120685952352403462) (lf 647245) (lf 131407143362735) (lf 138550545711156))) (node (node (lf 1335443) (lf 1450033) (lf 14698586323) (lf 69827243663423)) (node (lf 927837190414786694) (lf 12685107355) (lf 138553297944788) (lf 3350935)) (node (lf 14966546575) (lf 117111747322053) (lf 66527500755017) (lf 1597475)) (node (lf 26940786663433) (lf 1794243) (lf 1007715) (lf 14227767363))) (node (node (lf 11074183301) (lf 1466419) (lf 990909030104334484) (lf 17249059064)) (node (lf 12013707411) (lf 68723570810925) (lf 140202699579599) (lf 3178833)) (node (lf 811043) (lf 56630687948871) (lf 136904835670185) (lf 1925283)) (node (lf 876589) (lf 15906480325) (lf 1728691) (lf 17047249022))) (node (node (lf 13356032135) (lf 32988906012692) (lf 6376104027) (lf 3178765)) (node (lf 12147925125) (lf 12819325111) (lf 15906709701) (lf 3285391)) (node (lf 11342749829) (lf 8486430125394151096454) (lf 16980484301) (lf 11275165736)) (node (lf 7315267629) (lf 14966989007) (lf 16712122600) (lf 138552693194836)))) (node (node (node (node (lf 286727) (lf 16643981419) (lf 286727) (lf 286727)) (lf 4228243471) (lf 101553310987325458780586000) (lf 141304224768221)) (node (lf 13490266249) (lf 135252212596902) (lf 68725987057749) (lf 3260711)) (node (lf 4093911067) (lf 680003) (lf 128108608413863) (lf 9664552976)) (node (lf 100616656707719) (lf 745551) (lf 1144045712696787118) (lf 109963377180726))) (node (node (lf 1409359877) (lf 3288703017) (lf 14698569875) (lf 69827176415294)) (node (lf 6493974569610265067656) (lf 4094124085) (lf 53332690034775) (lf 3342661)) (node (lf 122058542678158) (lf 13490495621) (lf 8121032745) (lf 13423108168)) (node (lf 468400752277356552) (lf 5436448837) (lf 811059) (lf 786499))) (node (node (lf 1105927) (lf 3959873587) (lf 52232641372183) (lf 3195139)) (node (lf 1220629) (lf 139100905971885) (lf 1144036915530088654) (lf 3277151)) (node (lf 1859747) (lf 98531217821735768159698950) (lf 909419) (lf 16912769148)) (node (lf 1417379) (lf 8707854109071898083468) (lf 16712130775) (lf 126457259802696))) (node (node (lf 40134925950981) (lf 103366241173652) (lf 8255168603) (lf 3178773)) (node (lf 47832446984211) (lf 140200551833775) (lf 129757943185572) (lf 3195259)) (node (lf 6641602578041397330052) (lf 57729259987013) (lf 1135037413930401964) (lf 139649252048936)) (node (lf 11879686309) (lf 16040714439) (lf 8389615707) (lf 14362173526)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046683755) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 114912791199888) (lf 141304224522429)) (node (lf 112161729912964) (lf 4228358203) (lf 8389402717) (lf 3195179)) (node (lf 6241394709) (lf 1728707) (lf 8781695141208057757862) (lf 139647641436176)) (node (lf 127005338427527) (lf 12175328519692063703106) (lf 7315726385) (lf 126456051843126))) (node (node (lf 4630683653) (lf 3288670225) (lf 50583239802900) (lf 9445881521099734106334)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 69825498701903) (lf 3260743)) (node (lf 6509830161) (lf 14295801989) (lf 15638257865) (lf 14362632278)) (node (lf 792726454291169416) (lf 7315497029) (lf 2023651) (lf 876611))) (node (node (lf 2617434119) (lf 12550840499) (lf 51682885550102) (lf 3260675)) (node (lf 3556941829) (lf 4228341815) (lf 53332622934096) (lf 3195235)) (node (lf 29140078338053) (lf 127008023060679) (lf 1958123) (lf 100066832859176)) (node (lf 1532079) (lf 7449747535) (lf 17114783927) (lf 138551887888456))) (node (node (lf 9731907719) (lf 1499191) (lf 16846151899) (lf 3277079)) (node (lf 10738630792) (lf 4228358193) (lf 1892455) (lf 9663963152)) (node (lf 56628003282983) (lf 468414498119122952) (lf 7449927727) (lf 109963242962996)) (node (lf 12684992677) (lf 8781650092566125265038) (lf 114248139091603012690067514) (lf 139652339056726)))) (node (node (node (node (lf 1597573) (lf 139654889193596) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 5704933395) (lf 1139548160517701820)) (node (lf 13892722831) (lf 4228341787) (lf 8389369933) (lf 3326251)) (node (lf 270233571573268492) (lf 46734143692805) (lf 1908841) (lf 12080930868)) (node (lf 8486285992611741450374) (lf 1925325) (lf 495455339618631728) (lf 138550679928886))) (node (node (lf 13221568645) (lf 97318524493969) (lf 121510330671253) (lf 9445881518900173848766)) (node (lf 3422724115) (lf 8389107765) (lf 12913288357382577635406) (lf 3195211)) (node (lf 1335331) (lf 56630151028807) (lf 128108608430249) (lf 15436374118)) (node (lf 1044931881915957384) (lf 14832771277) (lf 2056403) (lf 16644595832))) (node (node (lf 11208302727) (lf 12550824083) (lf 135254360342726) (lf 3350935)) (node (lf 10182981059645083369476) (lf 8523341871) (lf 53332488618016) (lf 3178861)) (node (lf 95119098552453) (lf 118211393151111) (lf 8389501005) (lf 116559507521576)) (node (lf 1053944579064430754) (lf 7449862223) (lf 2039929) (lf 126458065109076))) (node (node (lf 9731907717) (lf 34638307581975) (lf 1810525) (lf 3178789)) (node (lf 1310856) (lf 34088887386144) (lf 61029808136231) (lf 100065222246416)) (node (lf 56628540203047) (lf 936859236700815496) (lf 69826438291503) (lf 126455917625396)) (node (lf 15906349229) (lf 6510223439) (lf 17114816731) (lf 16643981408))))) (node (node (node (node (node (lf 155653) (lf 136354877866086) (lf 155653) (lf 155653)) (lf 4228243495) (lf 53331750363153) (lf 68727664902204)) (node (lf 11342585993) (lf 104465887019174) (lf 6241869909) (lf 3162407)) (node (lf 14698111123) (lf 1597507) (lf 495452590436827174) (lf 117657408552976)) (node (lf 100617059377319) (lf 630851) (lf 140203773255855) (lf 139650057355316))) (node (node (lf 1597587) (lf 3288719401) (lf 14295916691) (lf 69826438225983)) (node (lf 44533509398541) (lf 12819325083) (lf 138553297944780) (lf 3178821)) (node (lf 104464343318670) (lf 13758963909) (lf 66527500754985) (lf 1335363)) (node (lf 468400752277372964) (lf 1925339) (lf 1007699) (lf 14228676692))) (node (node (lf 13221666949) (lf 3691421747) (lf 120960574849172) (lf 17249042680)) (node (lf 14161191059) (lf 8389107765) (lf 14967038159) (lf 3162463)) (node (lf 1351843) (lf 56630687883271) (lf 1117020816129196200) (lf 16643981347)) (node (lf 876603) (lf 13758931085) (lf 1126035161941164210) (lf 116561655005256))) (node (node (lf 891803995215036551) (lf 29140413874196) (lf 6241869907) (lf 3293453)) (node (lf 14295408773) (lf 140200551866551) (lf 15637979301) (lf 3252619)) (node (lf 12148121765) (lf 8486466157489704943750) (lf 16980484269) (lf 15771959336)) (node (lf 4094009381) (lf 16040730831) (lf 17181909224) (lf 139652204838996)))) (node (node (node (node (lf 548871) (lf 16644923512) (lf 548871) (lf 548871)) (lf 7449600047) (lf 114912858284177) (lf 139105067180253)) (node (lf 3020038157) (lf 135252682399910) (lf 6510321749) (lf 3309863)) (node (lf 6241394715) (lf 811075) (lf 131407143297191) (lf 15771762704)) (node (lf 127005875314855) (lf 876623) (lf 7449976913) (lf 116560447045686))) (node (node (lf 2483101701) (lf 3288703017) (lf 1744981) (lf 69826371108926)) (node (lf 7674566190327676371080) (lf 499771) (lf 69825498701915) (lf 3162439)) (node (lf 122058542629006) (lf 14295867589) (lf 7047028777) (lf 14227767331)) (node (lf 128104447402149) (lf 6241787981) (lf 679987) (lf 1597536))) (node (node (lf 1543577607) (lf 3691405331) (lf 51682885648454) (lf 3219847)) (node (lf 3556941843) (lf 103916332548268) (lf 53332690051153) (lf 3318163)) (node (lf 1351717) (lf 118211393167559) (lf 876643) (lf 17046683683)) (node (lf 1532077) (lf 1695823) (lf 16712130743) (lf 13422649416))) (node (node (lf 40134926016521) (lf 99517749035156) (lf 4501428942933745877018) (lf 3277077)) (node (lf 47832446984199) (lf 17114325175) (lf 127558517031076) (lf 3219847)) (node (lf 1368103) (lf 40136939708425) (lf 1957999) (lf 100067638165556)) (node (lf 12685025453) (lf 13893165199) (lf 8389615675) (lf 15772336214)))) (node (node (node (node (lf 1106053) (lf 17047576702) (lf 1106053) (lf 1106053)) (lf 16040468655) (lf 1728595) (lf 1153060609606910172)) (node (lf 1216014781417381894) (lf 4094124083) (lf 68725718556749) (lf 3244331)) (node (lf 6241624097) (lf 1859779) (lf 9076843046387410583718) (lf 11274616867)) (node (lf 127005875298439) (lf 1695949) (lf 7315529777) (lf 12214689846))) (node (node (lf 4630814725) (lf 401449) (lf 46734747664404) (lf 9445881521099734106302)) (node (lf 7674638256168252833928) (lf 8389107771) (lf 69825364451415) (lf 3293511)) (node (lf 794657) (lf 7822338331541218279556) (lf 15638257833) (lf 786467)) (node (lf 1044931881915957412) (lf 5167947789) (lf 2023635) (lf 1925187))) (node (node (lf 4764917767) (lf 12148170899) (lf 1108007568553951430) (lf 3293443)) (node (lf 5704425477) (lf 8523341883) (lf 53332622934048) (lf 3228003)) (node (lf 10773096719422698307588) (lf 118210990497927) (lf 1925347) (lf 11274838056)) (node (lf 1925295) (lf 6375989319) (lf 16577781975) (lf 139651399532616))) (node (node (lf 11342520455) (lf 34638307680295) (lf 14967070875) (lf 3293463)) (node (lf 10738630792) (lf 4228358177) (lf 61029942616135) (lf 10939924496)) (node (lf 30239321546759) (lf 468418346611163144) (lf 8523735119) (lf 116560312827956)) (node (lf 11611185293) (lf 1712209) (lf 17114833147) (lf 15435874400)))) (node (node (node (lf 1204359) (lf 12819226767) (lf 6107619411) (lf 1153060608667254972)) (node (lf 11745222791) (lf 4501284810151336230938) (lf 139103053766869) (lf 3227955)) (node (lf 414348759649124364) (lf 46734412128261) (lf 8121032807) (lf 12214255651)) (node (lf 8486322024707295297670) (lf 1695939) (lf 60480387940400) (lf 139650191573046))) (node (node (lf 10000375941) (lf 97318390276241) (lf 120960574963908) (lf 9408965512754617893054)) (node (lf 3422740499) (lf 499757) (lf 140202699612375) (lf 3244363)) (node (lf 303139) (lf 43435608825863) (lf 16712016073) (lf 876579)) (node (lf 1044931881915941000) (lf 15906513101) (lf 2056371) (lf 16912449603))) (node (node (lf 13355786375) (lf 6863008549520194945170) (lf 135254830145734) (lf 3178761)) (node (lf 12147925139) (lf 69823216705591) (lf 1859683) (lf 3309933)) (node (lf 11611218085) (lf 127007486173319) (lf 8389500973) (lf 117659019165736)) (node (lf 1417261) (lf 7449731087) (lf 140754200477928) (lf 14227955796))) (node (node (lf 92918464454789) (lf 34088551858214) (lf 53332555817045) (lf 3195173)) (node (lf 10738630792) (lf 4161241136) (lf 495453140528414790) (lf 9664225296)) (node (lf 56628540137479) (lf 1044945627757707400) (lf 110621361574202983892762670) (lf 12080472116)) (node (lf 1433647) (lf 53331750395977) (lf 17114816699) (lf 16912449632))))) (node (node (node (node (node (lf 548869) (lf 138553901154406) (lf 548869) (lf 548869)) (lf 3154436111) (lf 5436416017) (lf 68727664771132)) (node (lf 13490069641) (lf 1107989974220161190) (lf 8389369947) (lf 3211559)) (node (lf 14698373275) (lf 565315) (lf 131407277777095) (lf 9664462864)) (node (lf 96218610196615) (lf 745549) (lf 1144045712696983758) (lf 12214362166))) (node (node (lf 873787397950718084) (lf 3288719401) (lf 14698602707) (lf 69827176546398)) (node (lf 2951695242168969035784) (lf 9224227824150620029082) (lf 138553297895628) (lf 3227973)) (node (lf 122056529363086) (lf 14295834821) (lf 57731273269289) (lf 1597603)) (node (lf 468396903785332744) (lf 1053962173398220994) (lf 1007667) (lf 14362001475))) (node (node (lf 13221798021) (lf 3959857203) (lf 1761367) (lf 3162371)) (node (lf 14161240211) (lf 8389107757) (lf 17114587351) (lf 3211615)) (node (lf 1368227) (lf 98530627489893313900199942) (lf 1925227) (lf 16644333688)) (node (lf 10994736881380318609442) (lf 15906611405) (lf 17114800375) (lf 117661166649416))) (node (node (lf 1122313) (lf 32988905898004) (lf 8255152219) (lf 3326221)) (node (lf 14295670933) (lf 17114325179) (lf 15906414757) (lf 3162491)) (node (lf 11611185285) (lf 1646665) (lf 15906480301) (lf 136350717116456)) (node (lf 7315234853) (lf 14027448463) (lf 2056315) (lf 14362083414)))) (node (node (node (node (lf 286739) (lf 16912449643) (lf 286739) (lf 286739)) (lf 4058562945784431820814) (lf 114912724066449) (lf 141304224653533)) (node (lf 9887797121270329483268) (lf 1107989974220161190) (lf 68725987057741) (lf 3326247)) (node (lf 4093861909) (lf 1614019) (lf 9076870068535266394310) (lf 136349106503696)) (node (lf 127004935774343) (lf 745539) (lf 7449976881) (lf 117659958689846))) (node (node (lf 4630585349) (lf 3288702993) (lf 51132995510293) (lf 141304358887647)) (node (lf 7674638247921714299016) (lf 8389107771) (lf 53332690001999) (lf 3211591)) (node (lf 1318945) (lf 117111747289221) (lf 66527500509225) (lf 14228414548)) (node (lf 128104447402121) (lf 7315529805) (lf 67076786634802) (lf 15435874371))) (node (node (lf 2617319431) (lf 92484965266054652776169490) (lf 51682885648406) (lf 3227907)) (node (lf 5704425491) (lf 138551150198956) (lf 53332690051105) (lf 3342687)) (node (lf 29140078370853) (lf 127007486189767) (lf 1007723) (lf 17046986878)) (node (lf 1925293) (lf 5436465223) (lf 17114783975) (lf 15772221512))) (node (node (lf 9740061023700435124228) (lf 846776247694688404) (lf 14967087323) (lf 3211543)) (node (lf 1252030384766599174) (lf 17114325167) (lf 129757540286628) (lf 3277179)) (node (lf 30239724216359) (lf 44535120437257) (lf 8523735143) (lf 12080144436)) (node (lf 11879686285) (lf 16040845519) (lf 8523833435) (lf 136353804124246)))) (node (node (node (node (lf 1204357) (lf 138555109113976) (lf 1204357) (lf 1204357)) (lf 12819226791) (lf 5839167571) (lf 1153060609606910140)) (node (lf 9731956871) (lf 8254890043) (lf 6241820749) (lf 3260715)) (node (lf 6241624085) (lf 1613893) (lf 9076870068535266164902) (lf 11275624488)) (node (lf 6715398561535624495238) (lf 1679555) (lf 60480388137040) (lf 15772074038))) (node (node (lf 10000343173) (lf 3288670225) (lf 50583239688212) (lf 9445881521099733975230)) (node (lf 1204243) (lf 4094074925) (lf 69825364418639) (lf 3342663)) (node (lf 6509830161) (lf 1630279) (lf 136904835915977) (lf 1335392)) (node (lf 8560081976655523119240) (lf 7315628109) (lf 2023603) (lf 1925315))) (node (node (lf 4765048839) (lf 12550856883) (lf 122060220809414) (lf 3318163)) (node (lf 5704687637) (lf 4228309039) (lf 436900847076114464) (lf 3309923)) (node (lf 10773132750418740527108) (lf 127007083520135) (lf 2056427) (lf 13087604776)) (node (lf 1532067) (lf 7449731143) (lf 16577781943) (lf 117661971955796))) (node (node (lf 13490004103) (lf 34638307680279) (lf 14698569883) (lf 3326231)) (node (lf 1310868) (lf 4228259873) (lf 57731273252903) (lf 92368640737296)) (node (lf 56628540153895) (lf 468418346611146760) (lf 8523735087) (lf 117659824472116)) (node (lf 15906218149) (lf 53331750412361) (lf 16980599003) (lf 876640)))) (node (node (node (lf 1335431) (lf 16040583343) (lf 5839151123) (lf 2089087)) (node (lf 13892706439) (lf 12819341499) (lf 139103053717709) (lf 3309875)) (node (lf 414364153214615564) (lf 11953832472922519257092) (lf 7047274569) (lf 12215148598)) (node (lf 1384489) (lf 1794255) (lf 60480119504944) (lf 13422362691))) (node (node (lf 11074117765) (lf 97318457409704) (lf 120960574963860) (lf 141304359002361)) (node (lf 5570224147) (lf 8389107757) (lf 14967070935) (lf 3293515)) (node (lf 319523) (lf 56630687899719) (lf 16712016041) (lf 1925155)) (node (lf 385069) (lf 14027432077) (lf 1859795) (lf 16913031292))) (node (node (lf 11208351879) (lf 1482805) (lf 1108007568553951430) (lf 3211529)) (node (lf 14295408787) (lf 69823216672815) (lf 13060772241828601151522) (lf 3342701)) (node (lf 99517145063557) (lf 127008023044231) (lf 7315497005) (lf 11275075624)) (node (lf 3288703013) (lf 4058707078566841466894) (lf 140754200477928) (lf 15772319828))) (node (node (lf 110510650499205) (lf 34088551858198) (lf 68725987057755) (lf 3227941)) (node (lf 1269787) (lf 4161241120) (lf 495453140528414758) (lf 13087408144)) (node (lf 88858040197222780681601030) (lf 1044949476249747592) (lf 140203773452495) (lf 15772057652)) (node (lf 3288719399) (lf 5436448841) (lf 2072701) (lf 17046683744))))) (node (node (node (node (node (lf 155655) (lf 139653412798566) (lf 155655) (lf 155655)) (lf 7449468967) (lf 6510223377) (lf 68726725247036)) (node (lf 110512261177481) (lf 135252682399922) (lf 53332555767885) (lf 3227943)) (node (lf 119859250946194) (lf 581699) (lf 131407277777063) (lf 126453501706256)) (node (lf 127005338443943) (lf 876621) (lf 1076488969238724782) (lf 13087719478))) (node (node (lf 1089541) (lf 401455) (lf 14430134419) (lf 69827176546366)) (node (lf 114910844690577) (lf 1548349) (lf 1826911) (lf 3293509)) (node (lf 122058542678170) (lf 117111478853765) (lf 8121032777) (lf 13422362659)) (node (lf 468400752277372936) (lf 1679437) (lf 811091) (lf 14362894422))) (node (node (lf 7231862348606289805445) (lf 3557187603) (lf 52232641470487) (lf 3187075)) (node (lf 945853788618653843) (lf 139100906021045) (lf 17114587343) (lf 3244383)) (node (lf 1466531) (lf 98531217785703672605851654) (lf 893035) (lf 16912449571)) (node (lf 1433773) (lf 14832738445) (lf 16712130791) (lf 13422559304))) (node (node (lf 40134925950983) (lf 103366241173668) (lf 6376087635) (lf 3211535)) (node (lf 117110136283269) (lf 12819292335) (lf 129757943185604) (lf 3187075)) (node (lf 12148056197) (lf 44535120453701) (lf 139104127393965) (lf 138549740404776)) (node (lf 7315365933) (lf 14966972615) (lf 8523849851) (lf 126458199326806)))) (node (node (node (node (lf 548883) (lf 16913358972) (lf 548883) (lf 548883)) (lf 11879702695) (lf 114912791199944) (lf 141304224653501)) (node (lf 95117487743109) (lf 1531963) (lf 6510321741) (lf 3162411)) (node (lf 4093911061) (lf 1630403) (lf 9076870068535266394278) (lf 138548129792016)) (node (lf 127005875364007) (lf 876635) (lf 7449747505) (lf 12214599734))) (node (node (lf 2483200005) (lf 401453) (lf 50583239802948) (lf 141304358756543)) (node (lf 7674638256168252850316) (lf 4094124085) (lf 69825498701911) (lf 3227975)) (node (lf 270353) (lf 13758931077) (lf 16712016103) (lf 14362001443)) (node (lf 128104447385737) (lf 6241755205) (lf 2056439) (lf 15436636262))) (node (node (lf 4764803079) (lf 12282405043) (lf 47834259308566) (lf 3252619)) (node (lf 46732801122323) (lf 1564735) (lf 53332689952801) (lf 3162467)) (node (lf 29139809902597) (lf 113812943986823) (lf 1941739) (lf 98967321215016)) (node (lf 1433763) (lf 6376005711) (lf 17114783959) (lf 136352864600136))) (node (node (lf 9740205138888510980100) (lf 103366241058964) (lf 14832853147) (lf 3227927)) (node (lf 1252047976952643590) (lf 1144019321196298414) (lf 129757942939812) (lf 3309947)) (node (lf 25841275035655) (lf 468418346611163204) (lf 7449927759) (lf 13087703092)) (node (lf 15906250925) (lf 16040714383) (lf 8523833403) (lf 138552827412566)))) (node (node (node (node (lf 1335429) (lf 139654620758136) (lf 1335429) (lf 1335429)) (lf 11745419407) (lf 6107603027) (lf 1153060609606779068)) (node (lf 11745239183) (lf 4228341811) (lf 8389369941) (lf 3309867)) (node (lf 6241624077) (lf 46734412161093) (lf 9076870067985174806694) (lf 12080021539)) (node (lf 8486322024707362447522) (lf 1794253) (lf 60480388137008) (lf 136351656640566))) (node (node (lf 11074084997) (lf 401425) (lf 121510330785941) (lf 9445881521099197104318)) (node (lf 1543675923) (lf 499765) (lf 12913288357932669026382) (lf 3162443)) (node (lf 1319057) (lf 47834058006599) (lf 136904835915945) (lf 15435874339)) (node (lf 1044928033423917192) (lf 14027432133) (lf 2056419) (lf 16643981379))) (node (node (lf 9597689991) (lf 12282388627) (lf 135254830145746) (lf 3326211)) (node (lf 46732801122309) (lf 8523341879) (lf 53332622835744) (lf 3342691)) (node (lf 99517413531813) (lf 127008023109831) (lf 1941613) (lf 109962437656616)) (node (lf 1925307) (lf 5302181903) (lf 16577650871) (lf 14227865684))) (node (node (lf 110512261111943) (lf 30239992635415) (lf 9224371956933029675162) (lf 3244315)) (node (lf 1212552) (lf 4094042145) (lf 61029808365639) (lf 98965710602256)) (node (lf 56627600613383) (lf 1044949476249747652) (lf 69826438291535) (lf 12080382004)) (node (lf 12684992653) (lf 5436465225) (lf 16980598971) (lf 1925216)))) (node (node (node (lf 1597575) (lf 16040452239) (lf 14430150867) (lf 69827243663455)) (node (lf 13892968591) (lf 12685107379) (lf 121510666338508) (lf 3277119)) (node (lf 14966841505) (lf 11953868503918561476612) (lf 7047274537) (lf 548899)) (node (lf 26940786663461) (lf 1925327) (lf 59380607877168) (lf 13423370312))) (node (node (lf 13221601413) (lf 97318457409680) (lf 117112082825364) (lf 17249059068)) (node (lf 10403094675) (lf 1024061) (lf 17114587355) (lf 3342667)) (node (lf 417827) (lf 47833655336967) (lf 15638012073) (lf 1335403)) (node (lf 483373) (lf 14832738501) (lf 1859763) (lf 17046683715))) (node (node (lf 13355835527) (lf 32988906012708) (lf 1794139) (lf 3326217)) (node (lf 117110136283283) (lf 11732696719070832541742) (lf 1892579) (lf 3211631)) (node (lf 12148088997) (lf 7896134315035445444742) (lf 13429788191944845393964) (lf 126455112319016)) (node (lf 4094042157) (lf 14027448519) (lf 17181909238) (lf 136353669906516))) (node (node (lf 11342520453) (lf 30239925518358) (lf 6510321755) (lf 3309861)) (node (lf 1270064576834265106) (lf 4161142816) (lf 468430992672604198) (lf 109960827043856)) (node (lf 88859811084653856798556166) (lf 1044949476249731208) (lf 140203773452463) (lf 136351522422836)) (node (lf 4228259887) (lf 6510223437) (lf 68727731888189) (lf 15435915366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x112a2f8c54d0be1 0x12b4225481b867a 0x146c3c8481d8682 0xa0c2da828a903f) (w 0xa2e12782868507 0x1132410c5e70c51 0x168c2174823882a 0x168c31448258c02)) (q (w 0x173c2608452904f 0x20ae19e84509053 0x71416e816d04f5 0x193c33c869302a6) (w 0x44322864d0c8e 0x16d42df850e905b 0x20c62b68626905f 0x20ce2d985b90c61))) (q (q (w 0x113241ac5a504f9 0x90c13e48378b56 0x20ee2f986129073 0x115a41ec4150861) (w 0x16cc22d483f8b9e 0x954083445588aa 0x1b84344484184ae 0x210e31e883a8d13)) (q (w 0x10f2422c15f036d 0x15042f1484781ca 0x212e20a844a9093 0x185a426c6eb0d71) (w 0xbb40ec484f8be6 0x214e31e85da90a3 0x107c42ac4c5107d 0x167242cc78310af)))) (q (q (q (w 0xbac141485b8a36 0x1744175828690bb 0x218629f84e690bf 0xd442e9818b0a25) (w 0x21961a8851290c7 0x1892433c35108b1 0x10ea434c44b0b46 0x17cc30a486b8642)) (q (w 0x13141a9845a90db 0xd4c22a445b8b9e 0x21c616b862890df 0x9a2439c66d01d9) (w 0x19b407748758b6a 0x824102827a90ef 0x8261218262840b 0x21e623c85570c31))) (q (q (w 0x21ee2e285c90fe1 0x1d6443ec0e50e9d 0x1f0c072877090ff 0x220e26284549103) (w 0x22163b580e50f15 0x19ca443c5cb0bc1 0x3943f146558caa 0x1b2c35e46738f06)) (q (w 0x22260e283910d2e 0x177a445c5c90bbd 0x94c134488d8b96 0xf6c434488f81be) (w 0x15042f043d787ae 0x21a61a9802487b7 0x224623c82a70c2d 0x1a660e286590d31))))) (q (q (q (q (w 0xa1a449c41f0879 0x62414148958ba2 0x226616782fe912f 0x9a2337c6e30cdd) (w 0xedc1be489b849e 0x196433a489d86f6 0x227e0f481d88ceb 0x1ee63a287b90049)) (q (w 0x762450c35308b1 0x171442948a385c6 0x21a6187886890a7 0x6da452c5c108b1) (w 0x10ca453c143028a 0x17b431448a9882a 0x16cc2e082889157 0x22be2e88288915b))) (q (q (w 0x712458c5ab0865 0x17142ef46978d2e 0x22d62eb82889167 0x22de0a281470e3a) (w 0x124445cc2c30c09 0x22f6192843e9177 0xbfa45fc08501e5 0x230e16b88c18466)) (q (w 0x1812462c12d0601 0xeec27348c78bce 0x232e16b82fe9193 0x231a466c2d704f5) (w 0x90c12f48cf8572 0xf9c23984c891a3 0x1a3a239c1290246 0x4d418048d38dce)))) (q (q (q (w 0xc9427548d5846e 0x714469866091af 0xb0c12f4661811a 0x23662d2860491a7) (w 0x112a46dc5ab04c1 0x100426b48dd895e 0x4cc470c4af11bf 0x23960a581a291c7)) (q (w 0x21c2473c31506dd 0x12bc46688e98b4a 0x23b615b830091d7 0x18c2477c24304f5) (w 0x4b426b48f18be6 0x1a4c371864c91e7 0xc5427348f58022 0x13ac0fa856891ef))) (q (q (w 0x7d40dd48f989ce 0x76247dc56903de 0x9a447ec2c70592 0x240619a836e91ff) (w 0x21ca481c0330349 0x192e00886490c96 0x1362482c2cf04f5 0x41c09549078922)) (q (w 0x242e19888f89213 0x2372486c55709cd 0x1584273490f882a 0x244e2b084e89223) (w 0x245612c85f70b85 0x136248bc15f09d1 0x246e24589198266 0x4a409282a305dd)))))) (q (q (q (q (q (w 0x195e32c8656923b 0x10d232cc253018d 0x155c300491f8192 0xb840f881d89243) (w 0x93c145826b04d2 0x249612a85c29247 0x249e32386a30639 0x762494c3910d6e)) (q (w 0x179c300492b84aa 0x24be16b88ee925b 0x170a498c4a70895 0x35421849338bea) (w 0x9ea49bc48b126b 0x52c13149398b4a 0x24f620184d89277 0x136249fc2330601))) (q (q (w 0xae417e49418802 0x251615c83009287 0x17ec0ec49478466 0x252e11981a69293) (w 0x10041b9494d8a56 0x90c13f494f8a56 0x254e2ad860292a3 0x135a4aac58d0c05)) (q (w 0x19340084957880e 0xc54412464d8c9e 0x193e27484eb0aae 0xa1a4acc3b10c01) (w 0x256e0a2818f1256 0x7624aec24f04cd 0xb3c313495f830e 0x23d647a81c492c3)))) (q (q (q (w 0x9824b1c16312b9 0x90c13049658b4a 0xdba4b4c2b912cf 0x1a4c0e2496b8802) (w 0x25b62d4827a8d27 0x181235dc6bb0721 0x25c6217896f8b46 0x10d24b9c4271229)) (q (w 0x10413449758916 0x25e624584d892ef 0x1bfa4bdc1f104d1 0x18624bec401080e) (w 0x158c274497f8ac6 0x260e18a84329303 0x10ba4c2c5a50c51 0x19140084987890e))) (q (q (w 0x122c21846478c8e 0x4449386449313 0x249e4c184ea8c8b 0x134a4c1c48b1079) (w 0x129c269498b8916 0x25262aa8948931b 0x263e2fc84bf0c75 0x113a214c4290b85)) (q (w 0x17cc3194991882a 0x265620a89369327 0x23fa4cbc1f90595 0x23fe0a28195049e) (w 0x134a4ccc33109d5 0xbac31d499b895e 0x22ee2f388ba933b 0xa1a46cc8d904c1))))) (q (q (q (q (w 0xc9421d499f8482 0x1d6c25787689343 0x108c12b85c29347 0x269e172863a934b) (w 0x14244d4c5c70bc1 0x2bc03c80909357 0x26be09b89ad8162 0x2144d8c13701f1)) (q (w 0x26d606480f49367 0x3ec38880830ed1 0x26e620f8456936f 0x26ee2ad82c10c05) (w 0x3c24dec2310601 0x213436249bf80ca 0x18ea426c4b90722 0x7442fd819505c6))) (q (q (w 0x17ec4d342e3828a 0x270610b80a0934f 0xc024e1c08901f5 0x4d426c49c5846e) (w 0x272620384d8938f 0xb324e5c16704d5 0x9924e6c1c703a2 0x274627589cf8296)) (q (w 0x10fa4e9c5570b2d 0x125c30249d5883e 0x125c41e49d78586 0x178a4edc0d513b3) (w 0x14ec2f049dd8a76 0x27862d384fa93bf 0x18542dd81e904cd 0x125c21841e983de)))) (q (q (q (w 0x279604b80b093c7 0x144a4f3c56d0c49 0x27a62e3852f09be 0x25724f5c57f03b1) (w 0x11624bbc24f12ee 0x27be2eb89ed884e 0x17724f8c0c904d1 0xa224f9c5c70a5e)) (q (w 0xfa42c449f580c2 0x15dc2bc888893ef 0x27ee2d384fe93f3 0x6624fec4df0a1d) (w 0x22b414389ff842a 0x5d42804a018b82 0x3e2502c56d1407 0x27d44ff4a0780b2))) (q (q (w 0x27d622c8289050e 0x1f4a4ffc5a109f5 0x179c3124a098a76 0x27d645b89f49417) (w 0x145a506c4e3087d 0xd407a4a0f866a 0x38c21e4a1181f2 0x171c29785e09427)) (q (w 0x285e0c78284942b 0x231a50cc9fb089d 0xcd427f4a1b892e 0x14b429187c8943b) (w 0x28862ab84ec943f 0x227a511c56d0fb1 0x3244f1489f8422 0x289e02d8512944b))))))) (q (q (q (q (q (q (w 0x282a514c0e5087d 0x16fc1334a2b8ada 0x28be2e68512945b 0x9aa518c31506e9) (w 0x174c28b4a338b7e 0x28de20f8a28946b 0xdd232bc6570021 0x64c1444a3980d6)) (q (w 0x28f619e844e9477 0x228a51fc33d0a01 0x86414248a385d2 0x17cc17486331483) (w 0x8541444a438ba2 0x1672522c24f0516 0x29262028a478ada 0x112a525c5d50515))) (q (q (w 0xd541be4a4d866a 0x25ee4bd826a949f 0x5ac528c2cf0505 0x29562b6859694a7) (w 0x295e167856b0c75 0x4a252cc0e11395 0x296e1738283042e 0x248a52ec8a30515)) (q (w 0x174452e4923948a 0xfc604c83f094bb 0x23f252fc56d147d 0x22da521c24f1486) (w 0x3544f14a6184e2 0x298e01c843e93c7 0x1e62532c5e70c4d 0xafc4024a67857e)))) (q (q (q (w 0x29ae15f87d094d3 0x18d2536c24f10bd 0x29be4a481d905ca 0x18de31b85af0c71) (w 0x65a31cc05d1381 0x51c12d4197828a 0x16162a8858484b7 0x161a1b1c30f06c5)) (q (w 0xc3c1b045878aa2 0xd7e187835e86c3 0x652199c30d0665 0x5140cd4195828a) (w 0x6660a281988337 0x15a22c4c5510b11 0x50c0b445698a9e 0x27062e5828a82d3))) (q (q (w 0x27da44fc143113d 0x151c2af49f78aa2 0x5f609e817c8abf 0x5fa0c0c13d0301) (w 0x4fc126417f827a 0xc7e182831e849b 0xd1218ec3050639 0xc1c1a44345860e)) (q (w 0xd1e18383468693 0x13722bdc5490af5 0x4ec0a944dd8a96 0x55609d815482a7) (w 0x7a2538c5cb050d 0x17544ad41e98592 0x23ee2a788fa92b7 0xf5a500c5b31401))))) (q (q (q (q (w 0x147452f43d7896a 0x27e62a489f894bf 0x27d2524c51d1491 0x4ec41649f584e2) (w 0x194e3298010905b 0x42324c6490021 0x1a3c0e240118ca2 0x1a3e34881c48ca3)) (q (w 0x9320e2c6950389 0x1a7412646918d36 0x1a5635b8390849b 0xe4234dc6b90721) (w 0x1afc1c8469d8d7a 0x1ade36984dc8723 0x137235cc6d709b9 0x1b5426e46bd8da2))) (q (q (w 0x137636784dc8d7f 0x17c2367c6ed0be1 0x1bbc2f846d18dd2 0x17c637285f08da7) (w 0x1aaa341c6e70d05 0x1b9c36146ab8dce 0x194637386508d87 0x137234ac6e70d29)) (q (w 0x1b9c2f844dd8dce 0x19ee375867a8be3 0x1a3a324c6eb0c91 0x1bac34d468f8dd6) (w 0x1af637586bc8d37 0x19f2368c6eb0da1 0x1b8c343467d8dc6 0x1a9637186a48d0f)))) (q (q (q (w 0x1a42357c6e30d5d 0x1b8c35b46918dc6 0x1ac637086b08d6f 0x712008c6e10021) (w 0x1b2c33141c58dc2 0x1a9e36586a68cc7 0x194a359c6cb0d65 0x1b2c34e46538d96)) (q (w 0x1a0635086808d3b 0x197a346c6a10d19 0x1a84332465f8d42 0x1a863da80248ccb) (w 0x921cdc39b0049 0xc3401243118622 0x1b2e3908024861b 0x92181c3030049))) (q (q (w 0xc4c012430f861e 0xe561ca80248627 0x921d0c3a10049 0x1e7c01246d58eaa) (w 0x1b863d180248daf 0x92371c7bd0049 0x1e9c01246e58f82 0x1ba63c380248dcf)) (q (w 0x92375c7af0049 0x1dbc01246ed8f56 0x9637e80248ddf 0xe92011c0230749) (w 0x641d246fd8e4a 0x7e00f83a48033 0x1a821d2c7410df9 0x4e436546a18e82)))))) (q (q (q (q (q (w 0xc0e39183028d97 0x1ae2189c1490625 0x50435f46b98282 0x13760a084dc8d7f) (w 0x1ada35ec1410d79 0x1c5436a46b78282 0x1b5e39486d68dab 0x1b8a370c72d0dc1)) (q (w 0x1d3437246e38e92 0x1b9e39886e68dcb 0x1baa374c71d0dd1 0x1cd437646eb8e72) (w 0x1bbe38c86ee8ddb 0xa0a012c6f30049 0x175c4fa46f392b6 0x16f451086068dfb))) (q (q (w 0x1c86221843f08f2 0x53c123824511e9 0x1ee2392c26504c2 0x202c00c801f0046) (w 0x1dbe2ea85128eab 0x7e430b47878316 0x57c129826a8f3f 0x1e9e45188948f47)) (q (w 0x1b523d5c0d50865 0x1de23d7c0dd01c6 0x1de23dac771067a 0x8dc17f47bd8ada) (w 0x93c0ae826a8f83 0x22b40c4831092b7 0x29ce153830093eb 0x86e108821b0151)))) (q (q (q (w 0x98253ac40106e9 0x5dc47a4a779162 0x17cc31a4a7982e2 0x29f625588aa94f7) (w 0x29fe1fc83ff0721 0x21e626c88790b3d 0x2a062a385490b2d 0x2a0e09e813b0345)) (q (w 0x1b6e34e86db0abd 0x10ca542c24b04f9 0x11ec2174a878192 0x2a2e25584d29513) (w 0x131453d4a8d88f6 0x17dc30b4a8f8b9e 0x2a2e23f8a8a9523 0xc02549c3c30121))) (q (q (w 0x5d427f4a958576 0x2a661a78378952f 0x20a254dc3c50c2d 0x127443548298696) (w 0x130c25e875490d7 0x2a7e0b9827e953b 0x1362550c5570b29 0x15242ca4aa387fe)) (q (w 0x32421e4aa58a8e 0x2aa62a68600954f 0x1152555c2490b59 0x17ac3024aad8986) (w 0x173c31d42b38566 0x7fc1008626955f 0xc24182842e9563 0x7fc100862a9567))))) (q (q (q (q (w 0x15342a48626956b 0x7f449c8ab0956f 0xd44229493983fe 0xbac53d4ab98ba6) (w 0x154410c88fc9577 0x151c5544abd828a 0x2afe0ef86069553 0x13ea560c05309fd)) (q (w 0x2b161e98ac387b2 0x185a560c0511581 0x1892563c26d0b76 0x18a2564c54d0a92) (w 0x2b361698acb8bde 0x184a567c3510a19 0xf443124ad18aae 0x1e6a569c4b109ae))) (q (q (w 0x1141864ad5898a 0x2b6601781a495af 0x18d255fc1e1157d 0xb3c3144adb8c86) (w 0x2b5e0a18ad695bb 0xcd456fc4a708a9 0x2b8e2f2863a95c3 0x1e82572c5ef0c4d)) (q (w 0xefc2514ae79372 0x5ac1464ae9887e 0x2bb6011830e95d7 0x20961d483ad1049) (w 0x1812577c2bd11e9 0x8a434b4af18bd2 0xb6417f4af38446 0x6400f86e695eb)))) (q (q (q (w 0xb7a57bc7eb0046 0x175c22b42df8d3e 0x2be606f88bc8d3f 0x11aa57dc5d71141) (w 0x105c217410d821a 0x2a7654e845495fb 0x692474c8e904f9 0x107c55c4aff82ea)) (q (w 0x2c0619a84549573 0x69a581c39d0945 0x1244269416f82de 0x2c1e15f8604960b) (w 0x287422e4b098922 0x12c4255869c943b 0x12c425586ba9617 0x2a2620b8a88961b))) (q (q (w 0x1f8a587c47909a5 0x13143e94b11898a 0x2c5626287be9627 0x99a58bc63d10d9) (w 0x9aa58cc1470286 0x12243cc4b1b8b76 0xd2c1a98aec963b 0x2c7e15e830095db)) (q (w 0x23a2590c35108a9 0x8640ca48e985ae 0xdda591c5130a1a 0x2802592c37d0072) (w 0x68a593c271116e 0x8742c34b2982ea 0x2a6e54d8b169657 0x285a58bc4270621)))))))) (q (q (q (q (q (q (q (w 0x2540544a1785ce 0x2cbe21c826c965b 0xfd41b783d309ad 0x2b0e19c8ac29663) (w 0x18ea599cab30f41 0x2b1426b4b35898a 0xd1602a8344958b 0x2cde16a817904f5)) (q (w 0x13ea59cc17b04fd 0xf3656283d1079a 0xc1c182836f0f39 0x2cee25d8452958b) (w 0x168431d856b09f9 0x143a59ec6050bca 0x180a4d5c50d1356 0xfa41b04b3f8572))) (q (q (w 0xe5c2504b418a0a 0x100c26b44a1894a 0x2d0e099898a894b 0x18ca5a2c16b0505) (w 0xf1c0484b478b0e 0x2ac05881ed0076 0x20407080fa8077 0x2d2e2e889929693)) (q (w 0x13ba51dc5d51475 0x1645134b4d8aae 0xa2402c80f6944f 0x2d4603c80fa969f) (w 0xc425a9c8ad08b1 0xf9c1b04b5580ea 0x2d5e213845908ae 0x1c44d84b598b92)))) (q (q (q (w 0x2d7629d888696b7 0xce62b7833909f5 0x21ba5afc56d0c55 0x28cc2754b61894e) (w 0x2d961ea834696c7 0x206a5b3c5b109d5 0xa0c0b58b6993f6 0x171c2ee4b6b859e)) (q (w 0x1396272844096db 0x29025b7c2e714e1 0x107c22c4a41843a 0x2dce192844296e3) (w 0x185a5bac19313d1 0x290e2f9863d1486 0x171c29784df1355 0xf5e1eb83dc96ef))) (q (q (w 0x10ea1eec573066e 0x171453d4b79883e 0x275e2f389d696f7 0x2df623e84a909a5) (w 0x2afe15e8abf0601 0x2dfe23084670861 0x2e0609e813f04f5 0x9fa5c1c1f90599)) (q (w 0x12245594b8582ea 0x9a41298ad6970f 0x1f0437d4ad784de 0x2fe05f83029713) (w 0x2fa5c5c53b0bb5 0x189a5c6c43d1426 0x90c2d6495592aa 0x1efa5c7c30b0612))))) (q (q (q (q (w 0x15ac5bb4b9191ba 0x2d0a5cac62b1727 0x125c5594b97895e 0x18dc10f81289733) (w 0x2fe07180be9737 0xc14183852712d5 0x2e7e2458b32973b 0x11d45c68ba18f42)) (q (w 0xadc1304ba388de 0x1db45d3c243174b 0x2eae0e286ce9753 0xb5416b82d103ba) (w 0x4cc17e825f0602 0xe343d8871f056e 0x2e8c3d44bad8486 0xc0405186609747))) (q (q (w 0xafc26c811d157e 0x1ec438f84910266 0x1bea051c383000a 0x3f40514661810a) (w 0x10f2051c2d105aa 0x2ebe2f9863b0b66 0x36404582bb0231 0x17c43678669038a)) (q (w 0x113c13a85ad175a 0x1ec438f8309060e 0xe34185800f000a 0xb5c16a80fd0117) (w 0xb54045411985a2 0x1432045c2d105ae 0x19a62e6857d069a 0x10f208cc0a30231)))) (q (q (q (w 0x1ecc0628023093a 0x1b3c5a883028d9f 0x1bec09b81290132 0x28c3dd82cf0232) (w 0x24c409987a1017e 0x2e7a051c309060e 0x28e05181198856 0x9a41288253020d)) (q (w 0xbf415382b70eda 0x57c13746cf817e 0xc2418388dc9263 0x28c3678ba0973f) (w 0x28e3c28ba30266 0xae45d8c13305f9 0x4cc15f82fc9767 0x8cc4988752976b))) (q (q (w 0x16b40fe8baa976f 0x1db412188ef0552 0x1e8421980c9176e 0x1c7c184861d0d9e) (w 0xe3418583050f62 0xbfc17e81df054e 0x3bc3378692871b 0x1ec438f88390552)) (q (w 0x2e32337c00f0016 0x11e424587a1083e 0x2ccc05f82688d9f 0x3bc13e82410d9e) (w 0x1ec438f81c50ce2 0xa9c3d2800f0016 0x77c49c866f0eda 0x2aaa005c2fd05fe)))))) (q (q (q (q (q (w 0xc2c18480bf852a 0x2e17e800b052b 0xe345c388570f41 0x2e3d2800b0f7e) (w 0x2c542e7811915cd 0x4cc00582d70f7e 0x1ea405187a50f52 0x1d4a005cba30f0a)) (q (w 0x6418140a38a5a 0x3545d2438d8046 0xdc2367c2430cdf 0x2aae18283070a5a) (w 0x5a2573c5d308b1 0xc943904b1583ea 0x2cce5ce879c8e43 0x1eaa5c6c08901ed))) (q (q (w 0x219a5d1c3050612 0xc1c54b48678ba6 0x131c31b4bab8616 0x2eee33e81529773) (w 0x2ef622b83e708b1 0x22fa5dfc5c908ad 0xbb40944bc1826e 0x4dc04180f09787)) (q (w 0x2dee31e8b7a978b 0x2db25e3cb9f0f7d 0x2e7c3d44b6d8a6a 0x2f2e16b82fc9793) (w 0x2f3621e83bf087d 0x1bea574cae90879 0x20403c879d127a 0x2f3c09a86fa979f)))) (q (q (q (w 0x8c417f4bcf80f2 0x2f4e2f3887097a3 0x1eb45eacbab0ea5 0x2f6616b883097af) (w 0x1e1428c853d17a9 0x11525eac52f0f5a 0x17242f0435986b2 0x2f762e489b897b7)) (q (w 0x2b125eacbd517b5 0x112a5efc7a90802 0x2f625f0c309060e 0x57c1354be38bce) (w 0x18c4595863497cb 0x139a5f3c5c51657 0x5d44754be9864a 0x2fae2578bd291d7))) (q (q (w 0xc14183851d12d5 0x2fbe2e283da97db 0xc1c5f6879d1722 0x3241304bed8612) (w 0x1d4c28f8baa97e3 0x28543d687a917da 0x2eae3c28bd50f4a 0x2c40f682a310a1)) (q (w 0x4dc04a80ab0252 0xfcc20180650df6 0x1c8c1838ac506e2 0x7b63ce83050f66) (w 0x110c2e0861104d1 0xafc04548519452 0x1bec11b830105fe 0x3240728ba88117))))) (q (q (q (q (w 0x11e45b084d29753 0x2325eac41f087a 0x1e7426c811b0806 0x3944238bd508f2) (w 0x198c15b876d01b2 0x77c0e286970cd6 0xbfc17e8939052a 0x3c00287b10e3e)) (q (w 0x107c16b80fd0706 0x4cc3d281190f42 0xc2454380f2800b 0x1114002400f860a) (w 0x1442b87be800b 0x163c2800b1742 0x1cc3ce80a303d9 0x2ea407940a380ea))) (q (q (w 0x4b409b808a81b3 0x28c3d080fd01b2 0x112c25388dd0f7e 0x1e9408c8309060e) (w 0x2eac3db800b000a 0x4bc17f40058f0a 0xdea045c2370017 0x63451740a386aa)) (q (w 0x2e9a06cc35509be 0x143d440fd8192 0x3944b4876c800b 0x3cc00780c90f42) (w 0x1cc5558752801f 0x3e2007c00f00ca 0x15b4532411b80ea 0xa560728b7283db)))) (q (q (q (w 0x36c1298427018d 0xe3600f838c8707 0xe32331c12f0601 0x14fc5eb438d8f66) (w 0x22f2335c5190a62 0x137c2754a2f8846 0x2aae16b82fa950f 0x2ea61f083e30c6d)) (q (w 0x254a5d5c08106f1 0xb5c13e4953857a 0x10142ce4bd58486 0x7e42b44bd7846e) (w 0x2fce212845697db 0x17825fac0dd0605 0x8cc2ce4bf78a6e 0x2fee2e289de97f3))) (q (q (w 0x2b125fecbc90f7e 0x17142f04ac58a32 0x1e742008ac517ff 0x2f243df8bfd0f52) (w 0x2f245ed87a49793 0x1362562cac51793 0x14ec5e44bfd88f2 0x1e72562cac51793)) (q (w 0x1ea456284011792 0x2f262138866958b 0xbf2600c4a70c55 0x19ac1bd4c03854e) (w 0x38c06e839b00ea 0x1e741a58325117a 0x1ea43c28723173a 0x301620f8ac50f6e))))))) (q (q (q (q (q (q (w 0xe32603c13311d9 0x301624e849b180a 0xdc604cbf51179 0xddc1bf85bd069e) (w 0x302e19284e709de 0x22f401b807517e9 0x13bc1ef85bd06f6 0x2fd61928c0b09ce)) (q (w 0x1d404088331811 0xddc1bd83e107c6 0x5a446b4c09864a 0x28a42d880890102) (w 0xf7c419863106fe 0x17cc60483e707d2 0x2e445fa8563064a 0xc241838bf50c1a))) (q (q (w 0x30143d28b9d0f3a 0x1ea424e849b071a 0x1e743358ac50f6e 0x2b143db87a9173a) (w 0xf841bc438d8f0a 0x20ce22a80750c63 0x2eca5c8c41f107d 0x1bea5d9c7a9059e)) (q (w 0x4b409b84d9080e 0x142538bb3024e 0x19841bf4bf58f52 0x2fd426883f3080e) (w 0x2e743ce866b064a 0xe343dd84790f52 0x19863c28ac50f6e 0xcc43ce800f0605)))) (q (q (q (w 0x2b143db8785117a 0x141c1841f01ca 0x134c3d2812d146e 0x1ea418483070896) (w 0x1bec15f89c4801f 0x19621c1c12d026e 0x15c5e783030846 0x141c1812501e6)) (q (w 0x3c25380e50f52 0x1eec23c86610eda 0x10bc3d0400f871a 0xc141848479001e) (w 0x3c14a8b32801f 0x15e56287b70f52 0x1e821c6c489085d 0x15e3dd8b9900ae))) (q (q (w 0x19863db8b9d0f51 0x107c4d0466b958a 0x2e1c3d0800f138b 0x19ac3ce87a90f76) (w 0x2ecc1c181268cd7 0x19ac3d2844b094e 0xc1c3dd80570eda 0x2e3a02bc0050612)) (q (w 0x15c2fe8785175a 0x101c2cd43838f52 0x23f430c8bb70aae 0x3945d7856b043e) (w 0x17cc3d487b30e46 0x1ea45d0800f00ae 0x4ac09381370df6 0x25fc0ec4005800a))))) (q (q (q (q (w 0x1417682e511fa 0x1c8c183844b094e 0x1db400783090f66 0x2f1c02b85f30706) (w 0x4643d440058f52 0x466072889280af 0x13aa02bc0570f41 0x271402b412b945a)) (q (w 0x1edc3d48b9d0f3a 0x3c00287a5158a 0x109425e8456800b 0xa1c08f80f8801f) (w 0x109c00285d708ae 0xdec1a9830304ae 0x219c37e4057800a 0x1d41818257084e))) (q (q (w 0x15e00280570112 0x1e8208fc1350f81 0x3dc06480e312ea 0xc1402b80810f52) (w 0x175c2f0866080af 0x15e02b879d000a 0xc0a1c1c12d1315 0x95c02c84eb006e)) (q (w 0x1414382830b7e 0x166e06d87a28607 0x139a335c2570511 0x1bee2de84eb162a) (w 0x3dc27580c91275 0x217c18182410b7e 0x23743df85d105d6 0x1e940028309060e)))) (q (q (q (w 0x29b43df430380ae 0x1db42258005095e 0x1e9418483070606 0x28ba02bc7a900ae) (w 0x221c3db430381ba 0x17045a78a008dfb 0x1efe0b584fe8f0b 0x14ec28c8bdf0f39)) (q (w 0xadc17d486780ae 0xa0c16782331277 0xc2c18384ff02d6 0x1d45004975800a) (w 0x1db40728a2901ee 0x1d4c002872312ea 0x14c429f85190f5a 0xb3c5c4497580ae))) (q (q (w 0x3dc141812d010a 0x13fc064816b01ea 0x1eb44ba87a10866 0xc1418483070a62) (w 0x15c28c80050616 0x15c330879c80af 0x226431d405790ce 0x198616782fa8613)) (q (w 0x177a3d6c5d11339 0x62c14448678c7a 0x2676072826a92eb 0x28be01c804301ed) (w 0x175c02c805b16a5 0x146429386fc958b 0xc943ce8bdf000a 0x175c4dc405780ae)))))) (q (q (q (q (q (w 0xe0e1c180f08dfb 0x2e824dcc24f04d5 0x22407c405780ae 0x15e02b87a8962b) (w 0x140a0f9c1f302d1 0x57c4dc450382d6 0x2d4e41b827e9667 0x2e2606d80e10dc1)) (q (w 0x115422b835d162d 0x2dc47a4b178ba6 0x9ec59b827f05a2 0x57c128826691eb) (w 0x2e662ea8284971f 0xe425cec5cd0a19 0x24925d0c3b508c2 0xb7444449258baa))) (q (q (w 0x1140b44bad85b6 0x2ece0648be4975f 0x13ec27f820702f9 0x2f1e26f8786976f) (w 0xce21f8c40b07e1 0x35c32b43398a3a 0x12244b84bcf819e 0x108c06f865897bf)) (q (w 0xa8e151810697eb 0x7625a5c8a31695 0x185c30981f9053a 0x173c2128b3a980b) (w 0xa8e15181249677 0x90c12380330c95 0x192e216826104ca 0x2f1a604c56509d9)))) (q (q (q (w 0x2a7c0a94c0b8a66 0x1a4c329867d01d6 0x7943034c0d8d2e 0x87c1f78586981f) (w 0xb04607825e9823 0x9fc02a844e981f 0xcf427f4c1381d6 0x305e09b80f0982b)) (q (w 0x1c4a60cc4150b59 0x8dc11986f10106 0x307619a84509837 0x30560a0813d1829) (w 0x4f460fc56d09f9 0x146429787370282 0x29b43a585cb0bc2 0x307e60f87369843))) (q (q (w 0x308e4ce84e31451 0xa12612c479118d 0x9ac4bd81ab1146 0x1744127873d0272) (w 0x1b2c0c482888357 0x2a0e1198a82984f 0x3846134c298a32 0x93c2e881ab01b6)) (q (w 0x1d2c2998c1e8357 0x14640a0813d0356 0x256e070895a8357 0x6ae61481ab0e25) (w 0x1b2c0c480731089 0x2ccc0d580db01c2 0x36c07086ca8357 0x18ec253844c8d97))))) (q (q (q (q (w 0x27f60c789fc908b 0x1c4a490c4791241 0x30843a181ab0a52 0x6ae0d587131506) (w 0x307e09f813d1199 0x2a0a610c1ab0e36 0x17041354c278a52 0x4fc09e827e9853)) (q (w 0x30b60b189809857 0x4f446688b30e95 0x22ce0d5871b027e 0x1d0a617c41f1179) (w 0x22ce4598c31984e 0x1bc40c286cb1789 0x88460d82370362 0xa9c47e81330602))) (q (q (w 0x57c399873d0272 0x1caa365c8b30e26 0x3240728479107a 0x1cbc36589310c2e) (w 0x22cc38982cf151e 0x2e04610874b0be6 0x29fa365c1ab0e36 0x4cc07784d90cea)) (q (w 0x122c2188417107a 0x2406480e50e56 0x1ccc39d871f001a 0x1c7e0d5871b1856) (w 0x11e42ab82a70c31 0x4d426c859f0602 0x2f1239dc237080e 0x1bc461387130e3e)))) (q (q (q (w 0x17cc31e87430e76 0x2b3a378c7330d96 0xec41b7471f89be 0x1bc460f874a9167) (w 0x1d2a378c1ab0e36 0x61c4174a8f9842 0x2e3c13381d90afe 0x183c0af873d0272)) (q (w 0x137c0af84e91302 0x14a428d87130e6e 0x1464547863d0e86 0x18da09cc6cb0de2) (w 0x1782365c56b094e 0x1cf62e486f18a7a 0xcca541ca830e26 0x14642f04a8f8782))) (q (q (w 0x1172541ca830b92 0x1c9a567c63b0b72 0x14bc29d8737182a 0x4fc60c47278a32) (w 0x1c9c3974c158282 0x16d44ce47279506 0x2e4c39b4c198bc2 0x18925c9c62513ce)) (q (w 0x2e4a60dc5e7095e 0x12bc09c87470bce 0x2a0e3998a830e5e 0x1c9c5418bff0e95) (w 0x1cac244883c8e4f 0x211a541c0c901ca 0x1cac2098447161e 0x9fc0a08c150b5a))))))))) (q (q (q (q (q (q (q (q (w 0x6ac38d813f027a 0x18d42538b04888f 0xb3c60f874b0c86 0x1c9c09c87471702) (w 0x111c2f281ab0e36 0x1c9c61844478266 0x111c2da8be4961f 0x1d1c5418b0f0e26)) (q (w 0x1d0a223c7330272 0x1c4e39b87270a36 0xcd42e784c5159d 0x13fc3a582cf0ad6) (w 0x1c4c60f8b8109fa 0x1c6c0a0813d0e6e 0x1c4e223872f0356 0x134c26c83cf0971))) (q (q (w 0x16b4302841705e6 0x1b342448adb0bca 0x215c26286750e56 0x2e043a582cf01de) (w 0x4f43998c1f04fe 0x5040068009027e 0x1c6c39381390e8e 0x1cbc38985d30356)) (q (w 0x108c57c4009888e 0x4e603280f6801b 0x4f628783e906bd 0x97a0a0c3bb06fd) (w 0x121c55141ab856e 0x1c5c09d81aa888f 0x2792004c13f0012 0x17544fe413b8472)))) (q (q (q (w 0x8e626f8862827f 0x1ada25cc30b0d7d 0xc2c35c46b78616 0x137618584dc8d73) (w 0x2e22185c30b0d79 0x171443346bd81ca 0x1b362e389aa8d7f 0x26a2389c5d5142d)) (q (w 0x151c5d045358a6a 0x8e629982388e2f 0x2a6a38dc01b16b1 0x151c36d47278be6) (w 0x1cae1c98b028db7 0xf72397c22f163d 0x173456d43dd896a 0x14442d885148e67))) (q (q (w 0x145631e87268a23 0x206a393c4931049 0xfdc1ee4737895e 0x11ec243839087bb) (w 0x2b1c2dc84e48e87 0x16b2272c6170c36 0x2432247478d72 0x16cc2da8c228c8b)) (q (w 0x174455d474b8bbe 0xa44149827a904b 0x218e4b684fc8527 0x170a433c33d09f5) (w 0x10c24b6c5f30ba2 0x29b440c49a98b4e 0x6da4d5c7810f32 0x12da4f2c0730312))))) (q (q (q (q (w 0x9fa4fec69b0d8a 0x10ba50bc0e90496 0x2bba4acc49312b2 0x10c421786050062) (w 0x81c2bd4a838012 0x2a8e0ee81549537 0x2d4255dc67902a9 0x36c07a4ac781c2)) (q (w 0x2bbe2bf863a95b7 0x173428b855113d5 0x2be631e88f093d7 0x118e231846709a1) (w 0x119e0fe82070b39 0x16542ce81e10db5 0x9ec02880ee9607 0x18422a40ef84fa))) (q (q (w 0x2c7e02d8454961f 0x2d662f684b30c49 0xd1a41ac8350c4d 0x12d44444b818d6a) (w 0x11025c4c0090966 0xeac2694b938b7a 0x244fc4ba189ae 0x1c96004872493f3)) (q (w 0x191a53cc00914f1 0x2400846478012 0x192600486488023 0x193232bc0090cad) (w 0x24329464d8012 0x1a5e00486968ca7 0x1a4a34cc0090d31 0x2432846938012)))) (q (q (q (w 0x1a3e004868e8ca3 0x22220e2c0090389 0x2457948898012 0x23d600488f495e7) (w 0x192a5d6c0091759 0x245e7464b8012 0x260048c0c979f 0x1e425f2c53d110d)) (q (w 0x221c2f08c0d8b8e 0x307e352831c982b 0x3086329868b02fd 0x1a5a38fc5310e3d) (w 0x8b44444c238ca6 0x30ae5ae87c8984f 0x137c0c585330a1d 0x30ce04181b09863))) (q (q (w 0x30d63e884030e1d 0x19fa32dc6470cb5 0x30e60a98c378ca6 0x1bb261dc4010b39) (w 0x1fdc0118019003e 0x30fe32b8390987b 0xbf418082d115e5 0x310e0998b049883)) (q (w 0x1a7a622c4011251 0xee41bc4c47884e 0xc845e68a13006a 0x31262df8a209427) (w 0x16fc2da85390a1d 0x257e0a2895e9897 0x3160628475020d 0x11d62e085b3050d)))))) (q (q (q (q (q (w 0x313658b836108a9 0x97c130802f1871 0x18941e785949873 0xcdc2254c4f8ae6) (w 0x21ca629c4b518a3 0x74416548738c92 0x71416f4c55838e 0x6341ae8512838b)) (q (w 0x12a435d42df8ba6 0x60c4954c57895a 0x2362495c2830f4e 0x18ea62cc49701aa) (w 0xc5c61f4c5b9146 0x10bc06980cd18bb 0xcfc19b841513b2 0x25d62ea897498bf))) (q (q (w 0x318619380e30885 0x143a631c18b0a2d 0x17546184c6582d6 0x31a6244843098cf) (w 0x1f32635c05b06bd 0x14a43b14c6d8a4e 0x240618a890098df 0x1432638c0e501e9)) (q (w 0xd1a639c50f00c2 0x289263ac6bb0d5e 0x1adc35d4a25882a 0x39451287dc8d6f) (w 0x31de0ba827a944b 0x31da63cc175034d 0x153c5f44c778486 0x17244ef4be98aa6)))) (q (q (q (w 0x31f6580850098f7 0x24d263fc55b1111 0x3743504c81882a 0x2fa629f8be89907) (w 0x208c41587dd0f9a 0x321e19e836e990b 0x155420f85d70b85 0x1672644c24f0aa6)) (q (w 0xcc1324c8b880e 0x2fa43ee4c8d9252 0x323e2e6863297d3 0x139a5c0c6571701) (w 0x11325d7c4e9175e 0x3843504c9181d2 0x17c4844c9381b6 0x1744844c958036))) (q (q (w 0x36c083405d8036 0x325e24f8618820f 0x245a64cc2bf05f5 0xbfa48bc5530a9e) (w 0x327616b8c9b8266 0x326a64fc98504f5 0xb3c64c4ca1859e 0x204c2e6863a9933)) (q (w 0x15442aa82cf05ae 0x329645684569947 0x154c2a885d518c5 0x320e0718c8298c7) (w 0xa0259acb351025 0xb5c59a4ca78892 0x32a62a88555059e 0x32a416b85cf1025))))) (q (q (q (q (w 0x32ae15c82fa9953 0x32b615482b50d31 0x26c2657c8271035 0x73411f8cb18106) (w 0xb341334cb383a6 0x32de042837c996b 0x2da243bc64910ed 0x196c0374b69867a)) (q (w 0xd0c0758a188cb7 0x734659823c9433 0x19f43494cb383a6 0x17a424086009973) (w 0x32f62e882849977 0x327a65fc5b504cd 0x329c64f4cc1894e 0x329e0ba82d7140a))) (q (q (w 0x97a661c06106c1 0x15c44444cc58296 0x332609984d2998f 0x18aa665c5e70c05) (w 0x17842e5879505ae 0x154436688010ada 0x2f6c3f584af0aa6 0x1b363fb8bff1026)) (q (w 0x297a666c1190fb9 0x1845004a5f82ea 0x2806652845708aa 0x333e20084af09a1) (w 0x1d8a668c4a30875 0x1b32669c6cd0a7a 0x237c3e64cd58a76 0x129c1844cd799aa)))) (q (q (q (w 0x8cc2a8855519ae 0xc2609985c519a6 0x1464400856d1875 0x1f3466982330d9a) (w 0x14bc184881319aa 0xbea184c7f70d9a 0x8cc17d46cd854e 0x33560a584ec99a7)) (q (w 0x2bf266bc24504bd 0xf3c3124cd98902 0xebc26c4cdb87a2 0x2b9266ec3fb06ea) (w 0x5cc3264cdf85a6 0x174c38f4ce18d26 0x3396246888899c7 0x318e400833518c5))) (q (q (w 0x186a673c3ad0abd 0xa0a674c479054e 0x32144004ceb8316 0xaf411782fa990b) (w 0x33be0f0859499db 0xc544544cf18b3a 0x1554175863299e7 0x33d640985d10aa2)) (q (w 0x325a67bc48709b1 0x153c1d183990aaa 0x325e24784d88733 0x1a3c3424cf987fe) (w 0x33f616782fc99f7 0x156430083ab0b29 0xf3c1e9836e99ff 0x33ee67d817e9a03))))))) (q (q (q (q (q (q (w 0x340e16c82d30d2d 0x27fe2b689ff1061 0x18e46498bc50331 0xa0c09485d500ba) (w 0xe7c0eb81d30516 0x10544ac405d8746 0x3c403980a08c73 0x41c1cf81d3178a)) (q (w 0xbbc1d1891d024e 0x29e2050c1d303ae 0x6a40d3814f029a 0x2aaa083c7b30a8a) (w 0x20024acc233056e 0x69c083816b1732 0x41e17d82cf05a6 0x140253cc11105f9))) (q (q (w 0x341e1418d0582d6 0x2aac40782a70c29 0x34262a7855517a6 0x1c2c167813700b9) (w 0x4cc3fb895705fe 0x8cc3208d090f2a 0x342618487f71026 0x3422685c479199d)) (q (w 0x11141d1839f0992 0x1d8c3fb8813095e 0x1cec09b870a9a13 0x2d7c40782cf00ba) (w 0x20043fb85551456 0xe7c264824f12ea 0x204c25784450746 0x1c2a02ecd090fee)))) (q (q (q (w 0xf545d082ff184e 0x81c46e812d026e 0x209c3158a7d0142 0x1743ca82d7193e) (w 0x13243d98545159a 0x12bc22283a3073e 0x17668487f71026 0x153c2698ce90601)) (q (w 0x2863fb81330fee 0x11f44dd857319c9 0x179c15c8c1b118e 0x24ec16c80a1101e) (w 0x1ecc2a282330c82 0xc24566805d0efa 0x1d8c3fb8813095e 0x132609987f68143))) (q (q (w 0x279c49dc5a109f9 0x5ac40089bb8ada 0x1fdc257828319d6 0x2d7c63188dc984f) (w 0x12bc61382cf104e 0x54412f4c278fee 0x1a143478649056a 0x237410384f902fe)) (q (w 0x3a407588270c56 0x90c474892f05ae 0x12bc56687b30a8a 0x309c3ca41518fee) (w 0x204c050819d02a2 0x1fda02ec05d0efa 0x1d8c11980a1980e 0x174536877d02a3))))) (q (q (q (q (w 0x23a60648ba49027 0x309e39d870b178a 0x256c2e1859b13e9 0x17442a987410aaa) (w 0x256e409824f00ba 0x155442f8241184d 0x1fdc4ad877d1026 0x33d4184864300ba)) (q (w 0x2ca2409c05d0c3a 0x328c444880103c6 0xfe426984a70952 0xa9c30c887908f2) (w 0xb54264830119f2 0x153c2a2855505a2 0x1fdc40987950f66 0x1fdc1198c9b0466))) (q (q (w 0xa9c09a8c4092b7 0xac13686530cb6 0x31e450b81a30296 0x129c0ba8a1916d2) (w 0x18cc31b88010b6a 0x15142a88555191e 0x204c3ca805d0f66 0x190c1198c990fee)) (q (w 0x27d6184880f144a 0x5ac13c8c1d13d5 0x154c0eb8741039a 0xfe423f8888839b) (w 0x1ecc2a284d709a6 0x22223a0c7f719f2 0xb443a084ad0952 0xc0417e81ff045e)))) (q (q (q (w 0x1e5467c87b30a8a 0x2f123a0c7f71026 0xfcc05880951926 0xa9c30c847909b2) (w 0x4dc04184c90e82 0x256c39d87630e16 0x1df4659854f0aaa 0x2f14385454f8fee)) (q (w 0x203c5128301046e 0x256e15389308e83 0x28943b184c90e82 0x1df42a7880f13ea) (w 0x19320a8c1510a9f 0x285c5a9874181d6 0x9e40e68c8493d7 0x204c3ca815100ba))) (q (q (w 0x1a4c11780a080bb 0xb4416a805d13d6 0x97c01787b30a8a 0x204c3ca824304c2) (w 0x3a461c405d8a9e 0x9f411780a181d6 0x1ecc02e81cd85f6 0x1e541218151033a)) (q (w 0x153c15b854f1026 0x27ae5dd869280bb 0x133c2cf49f58a8a 0x289611781e50602) (w 0x27d2594c17b1431 0x5440ce82d105aa 0x97c5128261005e 0x1e542a7805d0486)))))) (q (q (q (q (q (w 0x9f24fac7f71026 0x1ecc51289f50142 0x97c02e8151033a 0x204c3ca82430fee) (w 0x1762a782b70a9e 0x286101820b09f9 0xb3c0a8c4c905f9 0x1743f585d70516)) (q (w 0x16b423183908a9f 0x15cc31083b50d72 0x30ec268859f0ada 0x32445f87cd0802) (w 0x1fdc3d9854504c2 0x193403387cc88c7 0x20040d1814f0e3e 0xa344f3810702d6))) (q (q (w 0x118c12085a5048e 0x15142a886990d26 0x1743f585d70f66 0x4d4385812d059e) (w 0x1fdc56682330602 0x41e16c854f0efa 0x97c0d1824115d5 0x5340838b3488c7)) (q (w 0x15442aa823308c6 0xb3c02e87eb0bae 0x3da083c54f0efa 0x98435080c900fe) (w 0xa0c12082570312 0x175c0838763050e 0x153c3be805d0fd6 0x38c07b4107859e)))) (q (q (q (w 0x41e083815088c7 0x1743f58ca902a1 0x97a083c1070f2a 0x54617d88ef033e) (w 0x67e07780110ce1 0x3d201cc0390665 0xcd44a74545825a 0x5d440085d30a2e)) (q (w 0x1fdc2a9855102d6 0x18122a7c05d0fd6 0x13244c545518912 0x1fdc64485538fba) (w 0x1fdc07285528aab 0x18864c587f68aa7 0x4b409a88bf0e15 0x11e466646a18fee))) (q (q (w 0x1fdc35084d30c42 0x326a350c77d0aa6 0x1d8c3fb854f0342 0x1fac2aa87951952) (w 0x1a443b41a180ba 0x188417b81a700ce 0x684140827b0496 0x32a43b181070f66)) (q (w 0x1fac3be85550f2a 0x11e466441a180ba 0x1f340d087dd0232 0x1fdc02e87eb0d42) (w 0x154c49841a18efa 0x1df40d08107054e 0x68415b81068343 0x68618c8434820f))))) (q (q (q (q (w 0x1743f58b0f1925 0xa9c1348107094e 0xa2416784c905fa 0x1fac2eb824f0516) (w 0x10ac1cc44c980ba 0xe645da880e8733 0x13243ca8ca90fee 0xe6602e87eb0efa)) (q (w 0x32a43fb82a71761 0x1e541cc805d0fd6 0x11721ccc77d0992 0x4d45e844c98b82) (w 0x19bc2d589368a9f 0xe663fb83990aa7 0x325464188bd06c1 0xe7c0eb81d305de))) (q (q (w 0x129c37e841f0746 0x174c083805d0fd6 0x107c22a8457107e 0x1743f583990fba) (w 0x31bc02ec107094e 0x1df2083c3091016 0x17428c89170aa6 0x172083c1070fee)) (q (w 0x74e184880b0a52 0x74c3b1810717d1 0xc24405805d18da 0x13c02a81a680bb) (w 0x120c34d4107868e 0x75e57581a283a7 0xbbe1ec83cf0b39 0xc2618082bb1a05)))) (q (q (q (w 0xe6617f810f05f5 0x113a1cfc0eb0cad 0x118457e43a38686 0x15563548391063a) (w 0x282a310c4650b59 0x1a8625a844b07aa 0x932385c48115e1 0x7f40c04297852e)) (q (w 0x69238fc1a50352 0x6fc126476380aa 0x93c45741bf82aa 0x1e562f586028efb) (w 0x5540d381bd0301 0x13623d9c71f1546 0x13e431347cd8752 0xb5c31347dd8bde))) (q (q (w 0x1fde36985ac8fd7 0x194c342867f0f65 0x2a8c0d248018c92 0x2e0433f817518f2) (w 0x77c2cf480b8ca6 0x69455181a6901f 0xb41b586449027 0x22fe11b859e907f)) (q (w 0x245e2a3854d167d 0x2b34579830905fd 0x27d615b82648613 0x932512c3411111) (w 0xea43224aa38ca6 0x15fc176899295d7 0x29b43fe4af18b9a 0x29b43c44afd8f1e)))))))) (q (q (q (q (q (q (q (w 0x2d4e03a86e2966b 0x2d641a384f70b59 0x1ba1c4c38908ca 0xd0418487b3025e) (w 0x1a0432f83891252 0x1aa435386830d56 0x191418e80bb0d46 0x112c02983af00ae)) (q (w 0x19e434387b280df 0x1eca184c6950d76 0x1a04346865701d2 0xcdc1b5833d0722) (w 0x16b413b88128cbf 0x19e434687b28d07 0x16b426ec4dd0d72 0x1bc05d836b067a))) (q (q (w 0x14c02b887110e6 0x3a40374bbb8896 0x14c1d780570c8a 0x2eec232865f0896) (w 0x112c02983af00ae 0x2892037c4151046 0x1a4c34881810712 0x18aa0c0c68f0d0a)) (q (w 0x60416b8ca716ca 0x2b341148af30d66 0xcc0d481a503fa 0x1bc0018319005a) (w 0x112c02983af00ae 0x1dda037c823082a 0x1914074818195fa 0xe2602983af00ae)))) (q (q (q (w 0x13742d684650611 0x1a0a184c8010176 0xe4435c867f08ca 0xc2407486570ca6) (w 0xe2419b836b067a 0x14c1d78057082a 0xe2632a80ec8613 0xd1c2d686b30971)) (q (w 0x195611981a889bb 0xc2432fc02d0066 0x1bc20a844b1046 0x5d4481864480df) (w 0x30fa184c83f067a 0x10ca341c319066e 0x1be20a843100de 0x1bc348c2331501))) (q (q (w 0xd040b8888880df 0x19d400180ec9207 0xebc02b87431252 0x122c037467588f6) (w 0x2d7a037c4150862 0x144a512c9bb14a6 0x2b741434a538326 0x30fa56ec5af0bca)) (q (w 0x2bf60698483092a 0x21ca56cc02915b1 0xbc0d44b6581a6 0xf5457e4bbb8052) (w 0x2dc02b82d70c56 0x208c20a844b00a6 0xe245794bd19592 0x21cc02980b71776))))) (q (q (q (q (w 0x15c5648acd17a2 0x112c029806f016e 0x2d921c4c823082a 0x112c02980b700ae) (w 0x16b25b2c823082a 0x1ae25e8c54d0a96 0x2f442d68afd0682 0xbe416882750da6)) (q (w 0x120c08a8111082a 0x34c3298657092e 0x8cc17cc053016e 0x1bc02b838916ca) (w 0x97420a844b1046 0x112c02988728713 0xe6260ec05717d3 0x2b2456682d715e6))) (q (q (w 0x318e18b8390984f 0x2dc3298c271839 0x15c1c4842f0062 0x208c20a844b00a6) (w 0x2fa21c4c25d00de 0x2fa602b8823082a 0x204c34182791155 0x14c329867f062e)) (q (w 0x307641184150896 0x309e0a682b504c9 0x9921c4c3890eed 0xe42636c14d03be) (w 0x18ac31483d50bda 0x320e02b887298df 0x91c3374c8580a6 0xb6c4554be997d2)))) (q (q (q (w 0x534322882d0d06 0x14c12180e90412 0x10cc1d788230896 0x15c5f484150862) (w 0x279c38f482d9592 0x77c0fe86930d0e 0x6a40d285a5048a 0xb4104826304ca)) (q (w 0x14c219882d029e 0x2b2441184150896 0x20b406a8388905b 0xc440043898712) (w 0x112c1b58c1c9003 0x15d4315482d882a 0xdac19e871e9157 0x14c06b887297d3))) (q (q (w 0x2b2e16d8aca983b 0x240a644c56309d9 0x1a4c343871f0906 0x18a481c1fd18da) (w 0xf5434e4c6d812a 0x16944c28625052e 0x20b457549859592 0x15c245842f09a2)) (q (w 0x105422580531592 0x20b65b28823016e 0x31bc2f7822b0d31 0x2ad413c84870c52) (w 0xbc5dd81a5085e 0x2d9441680290062 0x112c411805700de 0x20b61c48ac9082a)))))) (q (q (q (q (q (w 0x18a62f782910c51 0xe2420a89371059 0x69c10385988713 0x2fa43224599844a) (w 0x15c0a78872905b 0x9142cc8692956b 0x119424085ad0abe 0xcf434183670972)) (q (w 0x194c41f86450dba 0x53c0a686570c9a 0x11961d78057082a 0xebc32486851059) (w 0x112c02984310866 0x6a22ccc823082a 0x166401681a51206 0x15c2328263048a))) (q (q (w 0x14c2188433075e 0x119641184150896 0x166619b833d0d6d 0xcdc2cc869d0fed) (w 0x1ade25c85ac8b33 0x1a8c35383410be2 0xabc2cc831d1252 0x91c13089e30906)) (q (w 0xebc02b84650006 0x105422584310866 0xabe1c4806f0d22 0x8ae11582250d25) (w 0x335a232c3b50abd 0xdac40045f18562 0x2dc60e47f7867a 0x20b622580571003)))) (q (q (q (w 0xaba41fc2ab05f9 0x12e431042af96ca 0x10c421983af0d06 0xcf420a824317a2) (w 0x10cc1d786448c43 0x5d447a49038862 0x35c0a7820891eb 0x1054310890295d7)) (q (w 0x188606a8aeb0ca6 0x165a575cc63085d 0x15c3104be98416 0x2bf2310c0eb01d2) (w 0xdac13b842f17a2 0x47260ec1a90346 0x202c07f865b025e 0x10bc3228381070a))) (q (q (w 0x193433b841505f2 0x3fe02b80eb01d2 0xdac409827905f5 0x78c0e08afd085e) (w 0x194c33f8c1d02aa 0x1bc19b823300ae 0x3a4075844b0c42 0x70620a82af1046)) (q (w 0x1a4c1d981e301fd 0xb4432281a317a2 0x10bc13c827505aa 0x193420a82f90732) (w 0x112c02b80eb01d2 0x7041198823082a 0x1054225862100de 0x3fe1c482af1046))))) (q (q (q (q (w 0x105438585e90219 0x34c07f410d892e 0x208c225862100de 0x2bca037c415055e) (w 0xdcc18e40ff848a 0xc5c19f86828383 0xbe60278762855f 0x113c028804b0349)) (q (w 0x3fc17d42f985f2 0x1a7468182b70cde 0x167c36284cb096e 0x309c1d786db0d36) (w 0x1a44218843316fe 0x167a07fc23305de 0xe2649483a90762 0xf6276803d03e5))) (q (q (w 0x15c20a80d501fd 0x19c1b940ff80de 0xece074844e83e7 0x22240338af302dd) (w 0x2fe20b7c9290d3a 0x5bc310c3cf07b2 0xacc38586070762 0xf4c076844e82df)) (q (w 0x2f3c00883910ce2 0x33c06b8057082a 0xcfc03383708023 0x10544f180fe8cef) (w 0x28f41b587b281ff 0x195c05d8763889e 0x1f7422747b3863a 0x1b1433680ed096e)))) (q (q (q (w 0x1a74345871f0d36 0x2c0a3eec1a500ae 0x19d4265844f09f2 0xa5c0d2871f0fba) (w 0xcc18c802d049a 0x1a2c35187b30006 0x1a7434a83910cfe 0x10cc1d78b7f00ae)) (q (w 0x1c7a126c4150862 0x19c4019802d0d12 0x13ec05d80ed10e6 0x9341e983d9089e) (w 0x105421985a900ae 0x6fe33f81be849b 0xc741e983cf03e5 0xbe40df86a70d3a))) (q (q (w 0xebc12680070002 0x1054218843316fe 0x1a4407f806f00ae 0x18841d789fc837f) (w 0x340c57241f380ae 0x113c1148af309f2 0x3b438f81a9034a 0x1a2c0018033005a)) (q (w 0x187c2b686b68007 0x1b6c0f281a881db 0x3b45fc859706da 0x24a45e8869d0466) (w 0x1a7434d866d0006 0x2f4402b81f3096a 0xebc0378b7f037e 0xe20a84310866))))))) (q (q (q (q (q (q (w 0x204c18e86a70cfd 0x113c025805106e6 0x3b600083d3079e 0x19c4098051089d) (w 0x1a74494867f067e 0xc000c00101da 0x10c42198b7f075e 0x1bc02b841517a2)) (q (w 0xe4c181bf01fe 0x3b608a81110601 0x2dc33f868b0ec5 0x21cc3fb844e837f) (w 0x7ce0188057082a 0x6fc0f9424d8c8a 0xc418b80010d3a 0xe240dfc057082a))) (q (q (w 0x10ba0f9cbbb00ae 0x3b611981f301da 0xc402b81bf1251 0x26e40a582f8837f) (w 0x70c5e880b91546 0x139a0e1c0c900ae 0x33457e42978b6e 0x105434880ec85f3)) (q (w 0x1bc0c084b50966 0x10ba076c00301fe 0x2fe411984cb03e6 0x1744175863b0ad6) (w 0x1e0c3bd876b0be6 0x12bc25684a7082a 0x8cc0f943898952 0x12a425684150386)))) (q (q (q (w 0xea448c41f38062 0x10b40f98793037e 0x10ba0dfc4a9095a 0x10540df81f38916) (w 0x3b425789ab0712 0xe07f806f0006 0x3b6555811305fd 0x6fe310869113f9)) (q (w 0x195a1c4c0e91509 0x12d400083910cbe 0x6fc16b8389156e 0xcc01681a4837f) (w 0x6fa30fca170cae 0x10c421983af16fe 0xe620dfc057082a 0xabc5c0465f8466))) (q (q (w 0xa41ba46718062 0x1a2602788128ceb 0x1a2422746b782e6 0x19ec32480eb02e6) (w 0x1a262b1816882e7 0x167a38fc2d70cbd 0x5d41a347638466 0x1a8c35b861f0d56)) (q (w 0xe3c2aa831d0d02 0x9cc32f4555870a 0x1ae433c85ad1026 0xc402b86570c8e) (w 0x105451e833f019a 0x15c224855506d6 0x197a19fc4690062 0xdae35c85ad04ea))))) (q (q (q (q (w 0x13b427784df0a85 0x167c0f281a28aab 0x16a41b6823311ea 0xc40ba84ff1026) (w 0x19e407f865706d6 0x113c07580b70c8e 0x19140188057082a 0xcfc22780b701d6)) (q (w 0x10541c7838508d2 0xc407f806f00ae 0x27f418b8346867f 0x285c2278bd102ea) (w 0x1ac400380e90172 0x12dc36286c902e6 0x1bc02b8415067e 0x6fc310803101fe))) (q (q (w 0xcfe03780ff0006 0x1184348849513f9 0x188420a8057085e 0x29e219fc06f067e) (w 0x1c7c0df4115822a 0x1bc07f8003067e 0x76602e81d8837f 0x1bca19fc05d1215)) (q (w 0x174491436b80ba 0x188602e88f8870b 0x227a32fc05d11fd 0x17445146ab80ba) (w 0x1ae602e88fc8d63 0x2972364c05d14dd 0x1743d346f380ba 0x6602e80188f4f)))) (q (q (q (w 0x8a00fc05d003d 0x174521402380ba 0x1f7602e8aec8f67 0x2d2a3fbc05d1809) (w 0x17462d480b80ba 0x227e02e895e90e7 0x8aa02ec05d1255 0x1adc08382490cfa)) (q (w 0x19c415786ad1826 0x41e018841502e6 0x15ea115c5fd037d 0xec42ca859f0402) (w 0x12b432b83910752 0x1bc11584a9095e 0xc01881730dbe 0x105402b80ff0bfa))) (q (q (w 0x3ac083844e8ce3 0x15c07f84150ce2 0x12a425685fd0006 0x280a083c06f0456) (w 0xe42184c5490612 0x15c32b81330f9a 0x1b442d646718062 0xc5c2cc430b8616)) (q (w 0xb4418586ad068e 0x3a405c8389089e 0x15c20a8107000e 0x12bc25685fd0006) (w 0x2e6037822b0952 0x1b4c17f82730b59 0x7ca05fc0bf15e6 0x8ac34884150172)))))) (q (q (q (q (q (w 0x310405f861e8173 0x1d0c34e80010972 0x10c421984cd090e 0x3fc20a86910172) (w 0x12b42fe800300ae 0x8ac03784a9095e 0xea41b686448173 0x19e421784d91026)) (q (w 0x2b64323848b0266 0xc241c840bf80ae 0x10c421984870c3e 0x5d450b8a19017e) (w 0x8ac25684a90172 0x1bc20a85fd0006 0x2032001c05701fe 0x7940aa40b99552))) (q (q (w 0x1dec0e18792817f 0x15ec112859e820f 0x125c21741c38b2a 0x896608812883e7) (w 0x2d140d2422b8c6e 0x9ce00c86ee834b 0xafc3388abf02dd 0x12b402b80cd0266)) (q (w 0x122405c806f0952 0x10541c680310006 0xec4000824c82df 0x41c217870b0c0e) (w 0x3340698497057e 0x15c07f806f082a 0x93644d878e820f 0x2fc1cc82790345)))) (q (q (q (w 0x194c227867915e6 0x12dc60983d30c8e 0x181430386c50b4a 0xacc15f81730e16) (w 0x105406680d3092e 0x5bc02b80ff00de 0x125c554416f820e 0x1c7c083416f82de)) (q (w 0xb5434b410782de 0x41e08389d882df 0xea406680010ce1 0x122c26c8431085e) (w 0x15c07f84150266 0x1bc25484ad101a 0x60018107037e 0x1ba2001c2f90865))) (q (q (w 0x1baa037c0190046 0x3fe00c8023003e 0x3112083c2431825 0x5ce18284d9088e) (w 0xa9c1358c490c0d 0x9ca0dfc93102be 0x9aa139c023003e 0x30e213cc1470286)) (q (w 0xbac02e4309981e 0x217c2dd863480bb 0x1b52185c5d105d6 0x7621c6c0190046) (w 0xa8c09444b985da 0x158c436409d813a 0x166655f86968547 0x41c06782430611))))) (q (q (q (q (w 0xacc2cc43098572 0x169466284ee8b33 0x2eda30fc6050aae 0x7fc17e46719582) (w 0x1de22ccc5990602 0xafc0b5818b167a 0x17443c082eb10ba 0x1b1615c86068d6f)) (q (w 0x113a368c76b0f32 0xc40b946d3809e 0x4cc41e8415085e 0x1e620b9c4a9095a) (w 0x14fc5b141bf837e 0x204e3e887cd82be 0x1d42451c5a504bd 0x20f40648001037e))) (q (q (w 0x6fe20a842f062a 0xafc32985450b31 0xf4c22780b701d6 0x105421780310192) (w 0xafc3854599907a 0x5cc0df859913fa 0x9445c141bf800a 0x24c4519826b09da)) (q (w 0x40df876702be 0x105421783150192 0xafc30341bf907a 0x166620a842f0762) (w 0xc5c18a80c91026 0x1d9a409c415085e 0x40df88130b32 0x14cc54341bf907a)))) (q (q (q (w 0x13ec29987909027 0x27f41e983d909de 0x16942d0825f0296 0xae42ab86050e16) (w 0x43a8876b0da2 0x10bc18a800502e6 0x10c2368c415037e 0x1b443bb84150612)) (q (w 0x6fc00281730002 0x77417d43098b32 0x1a5a2ccc25f1872 0x1e02368c2a9056a) (w 0x6fc218830901aa 0x58c3d341bf882a 0x1c543b483099372 0x93c41e80c90002))) (q (q (w 0x20f40648b33037e 0x228c30248f5837e 0x14c41b987569147 0x13ec277804b0ebe) (w 0xf3c1ec814b089e 0x16844fe825f07a6 0x181438580110b4a 0x1b1415c85570762)) (q (w 0xc5455982710e9e 0x20f420a842f11ea 0x23e60008173037e 0x23d425386b70f05) (w 0x70235bc1bf11f2 0x113c33f804b0d4e 0x97c1e983cf02a6 0x442d289fd181e)))))))))) (q (q (q (q (q (w 0xae41d886050e16 0x2acc01886b70d8a 0x420a883d085e 0x460df827102e6) (w 0x4447a89350f01 0x8dc3824011882a 0x29ea0dfcbc505de 0x9ac35c85b505da)) (q (w 0x57c13c89310383 0x1734172822a8d6f 0x2e6a115c6c903b2 0xbb431b470b85da) (w 0x23e6000875c91eb 0x1adc519860f09d9 0x23e43fe815f1262 0x10bc18a80c9094e))) (q (q (w 0x4420a81730862 0x60c17382828023 0x17341768aee8d6f 0x18ec4d384b891f3) (w 0x8ae385822a91fb 0x3540b980110eed 0x2572008c4150862 0x122c008417382be)) (q (w 0x23fe55086128e17 0x4dc04a8bc30d71 0x38438286190dda 0x6fc11b855701b6) (w 0x1fec2f982ef0b2a 0x129c000875d0e6a 0x12544fe83d9079e 0x442308479092e)))) (q (q (q (w 0x204a0dfc0050e16 0x14043f9490b82be 0xf64142816b0316 0x17444fe82eb07a6) (w 0x4423084950f52 0x43ae81bf049e 0x55c37941bf8e16 0x125c00849238e6a)) (q (w 0x4424587769257 0x302c3da4011837e 0xe7448441bf866a 0x95c3dacc110b0e) (w 0x18ec0e381cb0316 0xbac02e885d10be 0x1e3c2e885f30e6a 0x1fec000875d094e))) (q (q (w 0x44367892b0e16 0x72e33c81528023 0xb8617382e103b1 0x1ff2495cc0b100d) (w 0xdea008c70b0022 0x2ccc3cc470b8a7e 0x3242a284d292bf 0x444d5c48b107a)) (q (w 0x290e01989029433 0x29760c2809b00c5 0x23ba537c4c7168d 0x4d44ab4a7982fe) (w 0x2a16599877692af 0x11aa551c6b90c2d 0xec43224ab38bd2 0xafc086860718be))))) (q (q (w 0x10c421780b701a6 0x1054225805300ae 0x99a086c4971046 0x93c37989230592) (w 0x131c61e46f38e6a 0x1a4a55bc4bf1247 0x1f0416a82d1152a 0x19340968705046e)) (q (w 0x32401880f5178a 0x3a40758431085e 0x1fec41186f30f1e 0x15c00084150eba) (w 0x1ddc0088a19021a 0xa959432 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,57180443811881),(1,262471398990122488992511836166),(2,1491011),(4,144294180267714720978730915843553859092484),(5,4161142801),(6,117111478722707),(7,16510574807),(8,4649056945316288979029),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(28,954875284611965065),(29,66800826099900788803485832),(30,8707881124070914588813),(43,67),(46,1148518521837527202),(55,8043708269823003770934),(69,507921),(78,8191336267255999774855),(80,468430992672546863),(81,8560329692229227577479),(92,16912310364),(95,1315111018065862660),(98,14161494171),(108,9408884439712504553607),(118,572008284127944752),(119,10256777048639016419346),(126,9999671349),(127,1035947774888738918),(131,391858251249393671),(134,563008233846530133),(138,6241632277),(140,120960709206197),(141,13490192519),(143,6510067729),(149,1044942878307426468),(156,1212425),(157,7674633757517434462344),(158,4990047236500344315685013342699654),(159,1071984270166646959),(160,8744801638765309755528),(168,2287666511357753573417),(169,1315075283132653572),(170,1315079681447600132),(180,810742502202318980),(183,14905446627756328017964),(185,103366375415977),(190,10846928735012546469894),(191,10847144907794660253702),(192,69275675443252),(202,819750800968704134),(203,1035927981531660455),(204,1035923583082487942),(205,1035927981531652230),(207,212945636320753039272520499204),(208,414377899861377029),(210,7010586963918794817544),(213,3557179428),(223,60453043299803283929489460),(224,5192928284427612468744563606175892),(225,906210193905181372408134221865),(226,38085074311363111413989420),(229,1747420847360221188),(230,215421516399346320571583840296),(233,118780872905762442664575042),(235,609123930057148819025361707044),(236,102266259734690),(244,1153060604975915181),(246,69827377815614),(249,68725181661252),(258,30239925592079),(260,30240126828564),(269,7047444454062500708488),(274,1076486769678467232),(277,9445881505701604638880),(284,1040449724912951465),(294,846776245680865334),(301,837769598330101906),(313,981897982156111924),(316,12148039828),(321,12752183462),(325,135252682399925),(329,33539064520742),(330,120960574890165),(331,138004548878532),(337,1153061709319471277),(343,2150158273491421285300415744196626),(345,8389361723),(367,8560329705974398263431),(368,105015642783906),(369,631423777755100320911433457798),(375,57180980633648),(380,32039965697034236815646726),(385,14295834771),(388,9408663735841429143700),(389,140754602934455),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(398,1459208065542299652),(399,1459212463857246212),(409,954875284611965060),(412,56631426146377),(415,9298203972522273767557),(418,12027664488512367419431),(419,12027736546106405347334),(420,12027736550504854511622),(428,122060220784775),(431,963883583378350214),(432,1035941177416278150),(433,1035945575865442438),(437,127006345191596),(449,666607518151852117),(450,1107986125795115156),(452,47832917008403),(454,8043708269822064246824),(456,15053020595190753755202),(458,923326993851793540),(460,4161142805),(461,932334193106534532),(463,123615875086332472095555588),(464,986377388634980484),(465,463918595878076423),(466,119860593524899),(473,391858252256043027),(486,3837386691975785865248),(491,38387453479846891496267846),(493,136905708085417),(494,69824827482185),(504,8781650092015966797969),(532,9224480046622621188243),(547,53332018831392),(554,14899929286),(557,140202162593927),(561,14295302277),(562,1639378441399410732),(563,57179973738535),(569,9371909869178868465806),(570,14161526967),(592,16913244372),(594,436900845800652817),(604,1148522920823586978),(612,1108007568553853107),(622,302088200219650308565826420742),(626,77380587498746592842129556),(641,752161617823416390),(648,1071984270166769830),(650,1148557009912176828),(666,16711999689),(674,1212449),(679,53330475032593),(680,563017030140862524),(681,6510256181),(682,9150648020036314529956),(687,1639378441399271468),(692,138554371571884),(701,13503584176538181550126),(706,139654017630414),(707,131407076245678),(708,139654017433774),(716,163426825749722230154764369926),(717,12148088979),(760,68723436593188),(783,70124929224335269256724533),(784,1135034664614461636),(788,69825297096763),(792,8228180212511533465736),(795,1153061708313116862),(796,563017029469773901),(802,22972247214609227875139588),(803,1751936540138848260),(804,1769950938648330244),(805,230282539526695494737429979142),(806,1787965337157812228),(807,8560307153885360521301),(808,1751958533056086060),(809,1823994134176776196),(810,57177356402696),(811,1842008532686258180),(812,945855437886095507),(813,21763099804354644795244548),(815,76471236595698683505442950),(816,12818284592),(817,4026925073),(818,3350797),(820,9408884439714182586569),(821,135252212498579),(823,5704687666),(824,727940178971584252433408524311),(825,1143996227424780340),(826,3837283095438514364421),(827,3837314620635906121735),(829,3219749),(830,3252517),(832,3350821),(833,144294679154210597108698960016868626284550),(835,3252519),(836,9335119953376042066052),(838,3350823),(839,1769972931565568044),(840,7181500457),(841,1783483730447679532),(842,14352044320389790793794),(843,1819512527466643500),(844,1842030525603495980),(845,14499618272979467206722),(846,14942340130748496445506),(847,122060220809399),(848,572025877991931983),(850,3252549),(851,3318085),(853,105015844151461),(855,3252551),(856,1148522920622260386),(857,3318087),(859,12282355881),(860,1139514621721690274),(861,14610298737421724516418),(862,99515802632276),(863,17114833145),(865,3187039),(866,68726725247029),(868,77380661402821424854696098),(869,1153061705090981983),(870,12684083248),(871,5704704053),(872,1819512527668027438),(873,391858249034440711),(874,756685010740740136),(875,900800198816596040),(877,37480722203628425615786028),(880,954843394345042004),(881,1134987379439861884),(882,1143994578694602878),(883,963850593599782998),(884,819735405523927094),(885,1035908187637710950),(886,80273342496864),(887,810728206269186100),(888,16712122537),(889,9408978988915058090080),(893,8560239617486827618436),(894,122060220833975),(901,905332389907341448),(905,127005875388591),(907,15053034108739421585474),(909,1121522765482492051),(911,69822679687189),(912,7859218289095257071676),(914,2150098844208105591415721020260358),(915,68725181653069),(917,16913244367),(919,8388976672),(921,77078319285482021289967806),(923,4685936918815998361673),(925,1139548151658323985),(926,16711868585),(928,119989097627488584571437060),(929,123314344747336099095494722),(931,1837535725022232626),(933,1153058409442615477),(938,1117012568181407864),(945,59380607877161),(951,8560329705973257527462),(958,140200014946470),(962,74357424358933738602905748),(963,8560329705973257527465),(970,68726724984891),(975,9445872513899875238061),(977,99517144924307),(979,1148518522240204962),(981,46734747664437),(982,1148555359906676919),(983,959359089606967336),(985,77078356174451172697350306),(986,72241804224151582947000466),(988,1116972980930379896),(990,1035926878865449012),(991,752158319288533062),(992,4161011729),(998,905331289389080724),(1006,65894390187793823386845316),(1013,69827176546359),(1019,77380587633858430155210914),(1024,25692293401736602496196629),(1029,77380661434355418943291554),(1031,486445939729866797),(1033,127006747730084),(1037,463922444504809545),(1038,463924093772251215),(1039,1035927977974374454),(1040,69827377741886),(1041,51682885672982),(1042,1153061709319749815),(1043,69825297276990),(1044,1148536116574019785),(1045,463922444504735766),(1046,232759024658543927256024277013),(1047,1071984270166614182),(1048,69827176489022),(1049,7933032307332180639879),(1050,572017629976780822),(1051,51682885394454),(1052,34088551882774),(1053,1153061709319864540),(1054,50583374045204),(1055,4161232928),(1056,119859049816219),(1057,1148557009912430812),(1058,631424986976139899957829845014),(1059,120960574963893),(1060,140754200109225),(1061,51682885673030),(1062,311992929939422362203222278210),(1063,1153061709319733436),(1064,9482765981703577444500),(1065,140204713124072),(1066,17114521810),(1067,17114521813),(1068,968391029953642548),(1069,544996034964226096),(1070,17114259622),(1071,17114259634),(1072,1062973770363863209),(1073,4058752127206357917734),(1074,74357498236005668642955430),(1075,4058752127208774099017),(1076,7933005284632488460420),(1077,1139527817807634633),(1078,1153061709319864508),(1079,122060220735623),(1080,69827176415287),(1081,631424986976139917556459077794),(1082,135802303979668),(1083,3173137230899041058820),(1084,626473224678572532830096982048),(1085,136905774579798),(1086,959359089606295592),(1087,756686656652083240),(1088,900801844728102964),(1089,17114521798),(1090,819737051435286580),(1091,16712007863),(1092,262470492037476332793191841836),(1093,17181909207),(1094,17181909175),(1095,117110606307475),(1096,1153060609605738557),(1097,120960709206164),(1098,140200484724914),(1099,104465886945415),(1100,12818186272),(1101,103366375415956),(1102,1044947826982305928),(1103,1040433780048076967),(1104,1108003719927636103),(1105,563000534983155748),(1106,135254360244403),(1107,127554691555464),(1108,47834460618772),(1109,69825297104943),(1110,14161469606),(1111,140200014921894),(1112,46733808001044),(1113,4021858626415561875526),(1114,118209782366374),(1115,14429741110),(1116,68727664771125),(1117,69827377766453),(1118,117112082866324),(1119,59380607877137),(1120,4161085472),(1121,69822679687200),(1122,10805018672),(1123,69827377725500),(1124,1044959372391325892),(1125,69822679744544),(1126,69822679760934),(1127,69827377725493),(1128,32989040255012),(1129,68723033915428),(1130,6510051345),(1131,1044959372659728548),(1132,563000534983155732),(1133,45633759518740),(1134,572010484829143110),(1135,53332622778400),(1136,572010484829069344),(1137,69825498636361),(1138,743151116342337574),(1139,887266306565939270),(1140,9999654962),(1141,4685936918815998140457),(1142,3557163040),(1143,34088551882790),(1144,9445881522749001547998),(1145,88517196365904),(1146,1153061708313116847),(1147,129757943185477),(1148,1148555359436914863),(1149,9298226493818341236872),(1150,77078245480485829779751074),(1151,77380587633858424718819408),(1152,896324634722041929),(1153,210474592314445141816838766596),(1154,105007051849766),(1155,68725986951200),(1156,8191336257911895769230),(1157,127006747828393),(1158,127558517031021),(1159,572010484829167686),(1160,1139538264241840324),(1161,1139538264241840292),(1162,9335160511064274591891),(1163,8389484597),(1164,6510313552),(1165,6510256208),(1166,9371945888628964851854),(1167,81919790981188),(1168,130306959974522),(1169,1148540515157377120),(1170,9224412492627606724791),(1171,8560307153882676084756),(1172,262470492037476336092465086468),(1173,9371837802787327950950),(1174,69827377856604),(1175,69822679785510),(1176,103366241099924),(1177,9335160511064878760114),(1178,50583239802933),(1179,53332018872373),(1180,69822679752751),(1181,554003234286264358),(1182,436899746289025041),(1183,4026867744),(1184,53332488560672),(1185,68723637919776),(1186,68723033899040),(1187,68723033841696),(1188,1148555905367113890),(1189,57177356419080),(1190,40134926188552),(1191,436889300727308296),(1192,30240126844950),(1193,8389607469),(1194,4686036011750017957937),(1195,6510329873),(1196,69822679785513),(1197,99517144924221),(1198,103366375415972),(1199,9297974257600833749046),(1200,105011884277870),(1201,103366375415981),(1202,67623992074260),(1203,32989040254996),(1204,68723168157716),(1205,468427692459999300),(1206,9408979012556504359090),(1207,68725651431484),(1208,563000536661000252),(1209,9335160511064610136211),(1210,127005875388585),(1211,103366375415941),(1212,53332018855968),(1213,99517749108884),(1214,109960827248721),(1215,1139548159443697837),(1216,1139538264241578148),(1217,53332153114644),(1218,21103401202440462021043841292199944210),(1219,436895898602676292),(1220,53332018872340),(1221,53332622876704),(1222,122602056810528),(1223,1148553160883396798),(1224,47834460635158),(1225,9445881522749001547966),(1226,53332153114677),(1227,130304812990644),(1228,1044959372659425413),(1229,572010485164728352),(1230,117110136520868),(1231,135252682399795),(1232,120960574963913),(1233,9371909852130196578344),(1234,9224480046622218576019),(1235,1148553160883421371),(1236,54432000286740),(1237,53332622893141),(1238,62871669684270893737582734),(1239,7674764365755724210318),(1240,1187976),(1241,1646737),(1242,1310741),(1243,9371666646757148000272),(1244,100617461989524),(1245,572014334193680422),(1246,32988100558865),(1247,10738630665),(1248,136901949841589),(1249,110512261300372),(1250,120960709206217),(1251,53332488618001),(1252,53332488224785),(1253,99517748904069),(1254,16912982191),(1255,90713736257556),(1256,8560307171473184170004),(1257,130299510718512),(1258,118211795779732),(1259,69827377668149),(1260,68725315903508),(1261,68725315903541),(1262,17181909193),(1263,16712122569),(1264,495453140528291910),(1265,68725181661237),(1266,1044935730206638215),(1267,69827176489054),(1268,136904701427878),(1269,32038674249289998237212676),(1270,135254360244371),(1271,118210789040275),(1272,103366241173525),(1273,17181909223),(1274,3557064724),(1275,139654017376430),(1276,314470321470415540720478142508),(1277,468430991665971238),(1278,311992929976338370547801489474),(1279,572014334193483838),(1280,74357424408490927696707746),(1281,4058752127206894788649),(1282,4685941425713019543593),(1283,11208491143),(1284,1144051210187161672),(1285,69827377872990),(1286,1049455825259896980),(1287,9076870067985174544455),(1288,1310853),(1289,7859258844035449143429),(1290,2040039),(1291,47832447107091),(1292,4649056945316423196757),(1293,69827377668156),(1294,609133602644441471967937970214),(1295,1035937873579024425),(1296,124257968619629),(1297,1035944471051493460),(1298,824228557777330270),(1299,9076843046387410083975),(1300,117112082825397),(1301,69827377815646),(1302,124807187701924),(1303,1613957),(1304,887266306565939208),(1305,124806717800596),(1306,8781690634858913120422),(1307,118211795779765),(1308,3837283095438514528273),(1309,127005875388551),(1310,463918595878494230),(1311,4058752127208035786790),(1312,1108016912255041711),(1313,1724207860240045489404014592409606),(1314,135252212621487),(1315,572014334193565744),(1316,572013782424223761),(1317,127006345191605),(1318,109407715909714),(1319,8560329696077853819015),(1320,12282282047),(1321,74357498236005667501957255),(1322,572016533284118576),(1323,9408965512753543241791),(1324,12148162693),(1325,122058073039008),(1326,891808944829300871),(1327,4685936913317500477481),(1328,14429905059),(1329,959382179284066437),(1330,69827377872958),(1331,138550679412790),(1332,138553900974141),(1333,138551887462461),(1334,17114259637),(1335,633902378359595182180152098990),(1336,136901949841586),(1337,12683968544),(1338,468427692459982856),(1339,382843355748802580),(1340,727939572995847766944275300358),(1341,9445881522749001416894),(1342,69825498669118),(1343,15053020599039849799746),(1344,7181500464),(1345,170161456337568176345753891790966115942406),(1346,824251650474246196),(1347,127558852575396),(1348,53332421550148),(1349,69825498669088),(1350,572010485097603104),(1351,1067469673342738564),(1352,1153060607593251003),(1353,108313439215748),(1354,631387505110039969588602118196),(1355,3837386691973973729321),(1356,7674777890300112208007),(1357,13503584176538181550119),(1358,1117010918779699320),(1359,247725470047715335),(1360,130299510718544),(1361,77380587633858429484122274),(1362,7181500496),(1363,120960574963733),(1364,8389484636),(1365,69823015346224),(1366,14430101702),(1367,9408965508355497582782),(1368,69827176046639),(1369,4612109407376003186714),(1370,16322454104337234301960198),(1371,140202699489376),(1372,1040453574143418569),(1373,1747425245675167748),(1374,1139542110049312935),(1375,68725651120160),(1376,468430992672219143),(1377,3837386691975651647561),(1378,118209782030471),(1379,99516540919941),(1380,8523702366),(1381,69825297080375),(1382,8523595835),(1383,77078097870495646521802942),(1384,1153060609606778989),(1385,572024229395554336),(1386,1004420926618452022),(1387,887312492832915590),(1389,12148015251),(1390,1130504123730354270),(1391,14430027871),(1392,14429184071),(1393,9408947493956987895931),(1394,69826370846779),(1395,127008023134406),(1396,1135026967160701076),(1397,8275485589386824681509549414883394),(1400,1153061709319823535),(1401,1819512527466668073),(1402,69822209974304),(1403,981902380337037398),(1404,9408979025203304448222),(1405,968389382095954055),(1407,3837386668332527419400),(1408,14899929159),(1409,307042379040141845761037533250),(1410,68725987065888),(1411,8389607516),(1412,8389607521),(1413,122408425186410819356295234),(1414,119688342092277903713206338),(1415,122060220457095),(1416,1004420928631717972),(1417,1004420927826411592),(1418,13490266272),(1419,1040453574143000708),(1420,12617949347),(1421,138000857333908),(1422,9297978721614351212598),(1423,122060220211335),(1424,127008492937417),(1425,609136625549358428175966994566),(1426,1044949476249747589),(1427,8486470663837037428870),(1428,468430991934283783),(1429,77380661420849021262217422),(1430,6493974569610130817159),(1431,66801010733996155004666020),(1432,3837359659931050475552),(1433,100617462030484),(1434,1148527868289548342),(1435,56628540227631),(1436,463901001544548359),(1437,140202431144134),(1438,42374132388109497791028127430919815206),(1439,68727664902197),(1440,1076488417469587590),(1441,6510329941),(1444,110513066606725),(1446,127556503502957),(1447,1107986125593673863),(1448,87970863521925),(1449,9298064316948259307644),(1450,7785431311700773118084),(1451,9076834030390317572230),(1452,69826371084375),(1453,1187975),(1454,16711753911),(1455,69825901346878),(1456,118210989973599),(1458,423386199433330709),(1459,135805256892580),(1460,3837386689776091471910),(1461,453117490250211826354417614911),(1462,140754200355017),(1463,136901480038575),(1464,135254360367302),(1465,120960574890132),(1466,1121523314097315975),(1467,16712057063),(1468,120960709206212),(1469,1148557009912316094),(1470,563003285842878496),(1471,52232909922324),(1474,463901001544704022),(1475,68725986992195),(1476,2576128491667288936085707345477676),(1477,140754200477897),(1478,13490266260),(1479,103366643851433),(1480,140202632470741),(1481,1022438075987951764),(1482,1121523309331857470),(1483,69825498636373),(1484,1040435979809603750),(1486,9408911461862038323398),(1487,69825498636355),(1488,53332622811168),(1489,5704802357),(1490,3557179412),(1491,3691421716),(1492,1153061706366836926),(1493,936859236700815493),(1494,2576128490155799620174094440783916),(1495,8707908162161353261224),(1496,6510067772),(1497,99517749075989),(1498,8389402686),(1499,727940178971584252433408524294),(1500,1153061708312993982),(1501,468400752277233669),(1502,135254360342735),(1503,136904097587410),(1504,13490094225),(1506,11342610577),(1507,1044962120432017577),(1508,127008023060627),(1509,69823015346208),(1510,117112082899092),(1513,69827377741879),(1514,69822679785494),(1515,60480119447569),(1516,69827176489015),(1517,16712007895),(1518,136904097587413),(1519,563003285440069692),(1520,6308945987),(1521,69827377815607),(1522,16711606441),(1523,77380661420850670529659086),(1524,486445938588909615),(1525,572025878663061559),(1526,138554371571901),(1527,140204444295337),(1528,81917643235378),(1529,135254830178519),(1530,117110136324243),(1531,136905708331177),(1532,60480119504937),(1533,17114800329),(1534,121502545084448),(1535,17114800360),(1536,122604070223934),(1537,12684083232),(1539,6509994032),(1540,1017926228882333860),(1541,127006882062505),(1542,1121532109115932726),(1543,563000534513369133),(1544,16040902799),(1545,391858251249369095),(1546,136904767750198),(1547,9933299848),(1548,1121523864859746468),(1549,572025879535558743),(1551,1787970838340345860),(1552,252559716987521837668862312452),(1553,262463237744553761983627837444),(1554,121504558719036),(1555,29140078370836),(1556,116010624778388),(1557,1121522763334205512),(1558,1139538264241643693),(1559,118211795820692),(1560,1108016365720494249),(1561,792726454291169425),(1562,9298059812248247607377),(1563,1319590975911280644),(1564,163426221028544491710826299398),(1565,495453140125556784),(1566,119860593524832),(1567,262470492037476332790507159556),(1568,14905446626106859135008),(1569,8389402718),(1571,122060220588179),(1573,8781690621112601616550),(1574,67103316016415099577221252),(1575,572024230133956687),(1576,423386199232208969),(1577,572004986935435337),(1578,12685050031),(1579,119687567288493311217205314),(1580,68725181481013),(1582,17614096571487847391846150224063021060),(1584,120960574890117),(1586,9076870068535266394151),(1587,130857387352233),(1588,563003285440184340),(1589,963883583378350217),(1590,891803995416363143),(1591,1010197459362776192571587182654),(1592,14295670944),(1593,9076870068535266394247),(1594,2150187984958800258232302042628102),(1595,463904850171043881),(1596,3837386668332997222408),(1597,16711868617),(1598,8191322703127045267494),(1599,2535571103424878000936832075251758),(1600,50583374045237),(1601,243207025469734916),(1602,319785261900906500),(1603,3837386685927331012676),(1604,1139534963693428900),(1605,495453140125351953),(1606,17614096554156082342047530916287782932),(1607,9445881521099197178046),(1608,423386199232012307),(1611,53331683287072),(1614,69825498374192),(1615,572008833883758630),(1616,12818587696),(1618,1108007568553730214),(1621,68723637919792),(1622,1842030525804879918),(1623,4685936917166730846270),(1624,1384593),(1626,9297996782198054027428),(1627,1044949476249747601),(1628,1319612968828518444),(1629,68726725238869),(1630,1148522370866495654),(1631,135802303979684),(1632,1004372540053184550),(1633,1035941177416278183),(1634,90713736257586),(1635,2251609940426824538008949281472556),(1637,69827377856572),(1639,572010485164728393),(1640,9298140914980463673540),(1641,4161241129),(1642,129757540286501),(1644,68725584339012),(1645,69827176308815),(1646,3837359658831538552840),(1647,8523726907),(1648,17613609726801645310645872814238875652),(1649,130857387614409),(1651,1639378441399312428),(1653,127006345191593),(1654,8389115949),(1655,495453138984509485),(1656,60480119504941),(1657,108307734503444),(1659,436895898468458528),(1660,6510190624),(1661,262474118076930293647676858374),(1662,12818284576),(1663,563017031013433421),(1664,468426593351049284),(1665,1819524075560099884),(1666,752161617890566214),(1667,7010586967221558108230),(1669,995365343147515977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610982,get4 s2610982 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610982 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1411b895b0601 0x1d7407a8bc5025a 0x14fc095495b8002 0x29743e386b902be) (w 0x1bb418a868300e6 0x32406d80e10866 0xcd424a848312b6 0x208c07480eb0896)) (q (w 0x1cd43fd86f30f1e 0x15c00084150eba 0x1a0e044870a8257 0x4450c810d0255) (w 0xabc001410d952a 0xe2418415066e 0x43650c810d0eed 0x4ae01982af1205))) (q (q (w 0xabe2198a4304c5 0x43219bc25712e9 0x4ac13246f381aa 0x19bc15b8483048e) (w 0x10cc218805300ae 0x7c1c6412b882a 0x1be00f806e871b 0x44411812b0895)) (q (w 0x43608684150de6 0x25d2095c0c91305 0x26ac3fe46f3849e 0xbfa008c10d0022) (w 0x2f1a086c2d5044e 0x3a4157470b8a72 0x240e0a584ea855f 0xe244adc20302fd)))) (q (q (q (w 0x5ac4dd49ab942e 0xbe432b8aea9433 0x6c217cc0d3019a 0x2912521c18500e6) (w 0xc2174a5d8baa 0x1924359831b068e 0x5fc342868b0d36 0xa0427c820700aa)) (q (w 0xe20a844f106a 0x4241ac31918b9 0xff433a4a95972e 0x1acc18d83470866) (w 0x1a14345869b0c92 0xf5427c820702fe 0x3a43158c9f0bda 0x14c00082d710e2))) (q (q (w 0x4441184150896 0x454a875c8637 0x12cc000800289f3 0xb5c1c48057096a) (w 0xc1449440038022 0x24a62ba86268ceb 0xa0a54acb330f1d 0x12bc54a4ad985c2)) (q (w 0x5ca54ac4f90022 0x2bae39c88050d72 0x6240d881eb05c1 0x57c0b98073112e) (w 0xb82576c7490dc6 0x1ae444b895d02ae 0x219c2d0883095df 0xa0c2b682cf15fb))))) (q (q (q (q (w 0x2bac0b986b9028a 0x36c0708aed0de6 0x14cc0db46b78d6e 0xb640be46f3831a) (w 0x15b42d085011062 0x1bcc3c8833d176e 0x1ba40af804900e6 0x38406d80010d6e)) (q (w 0xb9c00e8aee82fb 0x1e3c3fd86ed112e 0x36c07089d905cf 0x442578a950192) (w 0xbe421946b789f2 0xb5c1c48415106a 0xbf217cc0eb0022 0x13e449882a70a8a))) (q (q (w 0x2a5600886b705ae 0x57c37989ff0f91 0x1fcc26d87be95d7 0x14fc37984eb036e) (w 0x1bb40398aeb02be 0x36c0708433062a 0x112417c8a950192 0x15c35b82d70006)) (q (w 0x105425784b3096a 0x2d94001c4f90022 0x1ade542878e85f3 0xd9c35b854509ad) (w 0x105422582f90866 0x1a1217cc4f90006 0x314c4ec817d03a6 0x324219883d075e)))) (q (q (q (w 0x112c1838011082a 0x13e400182f9082a 0x2ccc5c6878882fb 0xb9a0bec17d09f2) (w 0x38441e8b97092e 0x13e40be80c901b6 0x10b4541417d8022 0x2ec4c240b7816e)) (q (w 0x120463a84f70b5a 0xb641ea80b7107a 0x179c4108a0b0c72 0x112c0298307159a) (w 0x2de0088823082a 0x5f205dc15f150d 0xc22583070636 0x2e343b84003882a))) (q (q (w 0x302c4fb8c3082fb 0x12bc3bb41d38baa 0xbe6001801105cf 0x1dac3a78365037d) (w 0xbe420a844b0006 0x43a7817d0002 0xc20a84330192 0xc1e0648b8c82fb)) (q (w 0x2c0a1b3c0010e9e 0x1ef41bc8b5907e6 0xebc38580890eda 0x1de41a08367107a) (w 0x2dc18a83350e16 0x105422581bf06ca 0x43a7876b0022 0x2de17c817d0006)))))) (q (q (q (q (q (w 0x1db405b82e70635 0x1eaa001c0110006 0xbea05bc003082a 0x165a0bec6270b1a) (w 0x7940ee82fb0c46 0x415b826502a6 0xe44340842d0006 0x4425a84b3075e)) (q (w 0x6fe05b8319060a 0x10b400182b71919 0x12d40df8305075e 0x2de00884b3016e) (w 0xa0dfc2cf1a0d 0x165a173c0b71902 0x25d439c42f98aea 0x2004225431b828e))) (q (q (w 0x10545d188230866 0x192a1b3c2e70006 0x112c0298305056e 0xb9c0018823082a) (w 0x1cc36b405386ce 0xb9c416882286cf 0xc02984150862 0xb9e1d5836e80a7)) (q (w 0x193434982dd18dd 0x18a401981e30cae 0x10b41d7864b04c6 0x212c41180e90f56) (w 0x10540838243016e 0xc0088271000a 0xc20a893500a6 0x189425787f48007)))) (q (q (q (w 0x4600185490a9a 0x5ac0c584fd0ffd 0xa12029c54b0a92 0x43b0805305d6) (w 0x4405bc8110ba2 0xc3bd8793049e 0x219c48587fe820f 0xc3b0854b0a92)) (q (w 0x10ca0f1c3150002 0xc432242859766 0x12dc36186c087ab 0x165411b84cb0812) (w 0xe1c1c585471502 0x20f41c5c549071e 0xe1c14281e307aa 0x1dec00087610f62))) (q (q (w 0x16b412582410022 0x41c001854b0a9a 0xbc45404387882a 0xc2a685470c06) (w 0x10c435c89f085e3 0x20342f9838b11f2 0x1543ff828105e2 0xe1c075844f0686)) (q (w 0x41c00888110e7e 0x90414281e3094e 0x1d842a5854d0b5a 0xc3bd84150002) (w 0x1f2c29c80ba8023 0x13f418a81e30ffe 0x16b41208277050a 0x15242a684151046))))) (q (q (q (q (w 0x1dec08380110a96 0x4600080030ec2 0x1fd425788af1021 0x1e4c000876100a6) (w 0x15342d682410486 0xc20a80110a96 0x431280b68003 0x90c3c982410a92)) (q (w 0x152c20a854d0b5a 0x144a000c0030022 0x27dc2874003827a 0x14e10e89f68023) (w 0x1c2c4ba8c4b0506 0x12244cd40b78316 0x41e31e884e8177 0x14dc41780530f0d))) (q (q (w 0x172c14485bf0506 0x4f60ad898080a7 0x1d520f1c1351279 0x26040ec4277897e) (w 0x83c35c8b8f145a 0x14fc142c1b70376 0x9ba178c15f0112 0x1cc37241c18382)) (q (w 0xe4459486568687 0xf042b44387903a 0x13a21c5c4eb09d2 0x9e40e0438f951e) (w 0x1fcc2458cce8383 0x183c27443d5900e 0xa12204c26f1466 0x224142c15f114e)))) (q (q (q (w 0x13e603f836689ef 0x2a3a2a2c5c717ed 0x10e27584e90086 0x16b62d885b504d6) (w 0x9bc128815703b1 0x156463f462984d2 0x191616b8b5e8c73 0x165a325c4671841)) (q (w 0x18ea340c59f07a2 0x12d422546c18b06 0x131c13b46c38682 0x1bce25a8bd284ef) (w 0x1c2e15c8965167d 0x144217cc22705f1 0x62c02945118ad6 0x1eae18a8b4c80a7))) (q (q (w 0x18ea3d8c57d06bd 0x29da3dfc1291822 0x20d421948018066 0x20b64d381d8903b) (w 0x23ea425c489119d 0x66a427c3c100fe 0x6ec0db88af841e 0x23ee1758a70919f)) (q (w 0x1fea343c68718ad 0xcd42884935932a 0x56c11d81b08a23 0xa0a49ec08315b2) (w 0x62c63381d3043a 0x26062f689e692cb 0x3a421988350966 0x10543618a3d01d6))))))) (q (q (q (q (q (q (w 0x36629f80d88d87 0x98413182b502a5 0xabe07582ae930b 0x27c616882d51845) (w 0x5ba53bc35f0a2d 0x19fc4c2416f85a2 0x249a33fc3190ca6 0x82426f85330296)) (q (w 0xc8c14b8612924f 0x8dc52442978ac2 0x207602b881c930b 0x2f524e7c2b7139d) (w 0x224413042af855e 0xe8e07583a29123 0x1fca448c8911079 0xfbc48e4a4993e6))) (q (q (w 0x27a248ec58107da 0x86410e821f08e6 0x26543fe4a818b12 0x2a1626388f09507) (w 0x17cc31983ed14f5 0x1de439b8776950f 0x2a5640d8778951f 0x20d248ec91d1501)) (q (w 0x90c4484305860a 0x224610c8282906b 0x258a540cc270e49 0x1b224b1c2e10d72) (w 0x29ec17686b90546 0x5a60f881688547 0x1a26273868909d5 0x2742566c5290ead)))) (q (q (q (w 0x22a645489d1862a 0x1da256cc5290ebd 0x14a438a4aeb8a52 0x1ca404488a695db) (w 0x2bbe2bf850e914f 0x204a599c5290e9d 0x1d82409c32902c2 0x5d44dd4b458a52)) (q (w 0x2d1e28d80009377 0x4fa5a5c8a70e29 0x442894b638426 0x2e064ca877e96cb) (w 0x8c00c801f0dad 0x76444f8aee9707 0xc8c4884aef8b9a 0x2ebc0f884e89223))) (q (q (w 0x2e6e5cb8816971f 0x12e2288c16b0a21 0x4cc18044b985ca 0x2ece2c38992975f) (w 0x2e2a5dbc2e106d5 0x20925e1c79b0b96 0x20d45e14bc7956e 0x14ec2ed85af0b8a)) (q (w 0x2a0a2edc9830f8e 0x3542ed88358c7a 0x2f0e25f838c8bb7 0x29525e7c2d718ed) (w 0x2aac3c74bd18a3e 0xabe12182ae97a7 0x2dda5fbc5a515a5 0x2d743e3491d923a))))) (q (q (q (q (w 0x3014157878e980b 0xabe20a8b970f52 0x15ac2b68b770f21 0x176c06a82ae983b) (w 0x17145c58770855f 0x1daa2edc2af0f06 0x2db444687790c8a 0x176c3bb84af0ee2)) (q (w 0x4dc48e45db855e 0x255c4d986f696db 0x1e0c3bb84af0ee2 0xabe15785db0c7a) (w 0x2ddc2edc56b17f1 0x31da611c4010a56 0x176c57c4c31859e 0x311612288888bb7))) (q (q (w 0xe4c1ce849f0fed 0x2be45bd8be7043a 0x1fcc19e844b094e 0x17cc20a842b0e6a) (w 0x2a1c5d94af98b8a 0x2f9e14e82ca9767 0x26544f98af91505 0x2be62ab87629507)) (q (w 0x2922624c3190ca5 0xa7c5384a4989e2 0x185c2b182cb05c2 0xb3c418429f8c26) (w 0xa7c2dd85e514e2 0x1b0c3c7883d08f2 0x1cd43fa8a490fe6 0x3545418b970f52)))) (q (q (q (w 0x292668182fa853f 0x8cc541c52b1875 0x309c34e8a489897 0x15d42b9869d0da2) (w 0x121c23d8c4b0a92 0x29261198ba3107a 0x10cc26f852f13a1 0x29c24e8c2b7082a)) (q (w 0x314e17081d904aa 0x314c0ed86db0b2d 0x1014382813714b6 0x1e3c41e849517f2) (w 0x1b0c25384b50966 0x27443f9856d1036 0x29243d487350fea 0x14ac41a85fd082a))) (q (q (w 0x125614f80d50466 0x1d72361c2270da1 0x18f43b48835972e 0x176a14fc495053e) (w 0x17142958a95094e 0x105461184010f06 0xabc14f874f0eee 0x2ddc2b58c3a892b)) (q (w 0x10542958a8f0466 0xa7c3a784950eee 0x15fc09f429f855e 0x125614f8b80855f) (w 0x1eb22edc56f198d 0x1fe2112c2eb044a 0x97a24ac29f092a 0x904337483d829a)))))) (q (q (q (q (q (w 0x26c10f8a7693a3 0xfc549409b813e 0x29261278a58843f 0x2952348c5290d21) (w 0x148c63c4a558a36 0x21ce2e8887294b3 0x196a52dc5d71949 0x2c64314465b80ae)) (q (w 0x29de13c83848c53 0x18e204ec01b0139 0x15242ed46398a8e 0x26e10b809a8bb7) (w 0x26aa10bc5bb15b9 0xb0c62c4007800e 0x2761ce809c9357 0x4cc547c48b1281))) (q (q (w 0x2a564728cbe9527 0x2b7635f89830ff9 0xe6a5c0c1331281 0x25dc2fb89250186) (w 0x51432f8abd03b2 0x27dc2c48b7513d2 0x137c5bb8c2d1482 0x93c2e5861d0a5e)) (q (w 0x2892061c29f15ba 0x30142578c2b0a3e 0x1e3a061cadd0186 0x12bc5af465f972e) (w 0x47c4d9870692ef 0x25da4fbc2d70fe6 0x1b3454a4a4185ae 0x5d42f0851f0466)))) (q (q (q (w 0xb5c29a853b13ee 0xa7c56e80c30cbe 0x1874222891c8d9b 0xb5c08f86ff026e) (w 0x25dc3e44a958f8e 0xb5c36687c7152a 0x30e56e80c30cbe 0x1bd2366cb5d0ea1)) (q (w 0x1d7408f89779366 0x30c3ab86cd05ae 0x1cdc1ea40c395ba 0x258a366c61d082a) (w 0x1b3439a8a7116de 0x197e32f824f142a 0x1b361fe8069187d 0x6a239bc1130869))) (q (q (w 0x155c0a5876306da 0x14ac18a84e709d6 0x1cdc17f436d8466 0x137c119836d05f6) (w 0xdb632f82d70a5e 0xf5630e88eb07a9 0xdb41ea8a5f0fe5 0x1bd21b6c8350cbe)) (q (w 0x30a32fc11f16da 0x30e14f8add06da 0x1ff21b6c5190001 0x10544298783126e) (w 0x1e3a41ac36d0e6f 0x20d41b68b97110e 0x258e5ad8410926f 0x139c1ef856106c6))))) (q (q (q (q (w 0x10cc18a837b06fe 0x17842d887c70112 0x105422289950a8a 0x18aa52fc0c306da) (w 0x1ddc29a84af0f7a 0x24dc16b8a5f0ee2 0xdb427b4835906a 0xa142cd84f889ef)) (q (w 0x30c41a836d09ee 0x30c29e873689ef 0x14f428e8c1489f3 0x19fc21947378002) (w 0x90c41180eb01d2 0x12bc02b819d082a 0x19fe5ca87788867 0x10ce16b84af0866))) (q (q (w 0x10cc3bb89270fe5 0x13e439b84150a3a 0x10ce00080c309ee 0x13e60af85ad0bc1) (w 0x13dc1b2853d0866 0xa32061c42b0186 0x165a219c5af0b76 0x244c01c44f783ce)) (q (w 0xdc201cc90b050a 0x1b36295836f0d9a 0x147440184df0071 0x242201cc15f0a32) (w 0x414152473785da 0x7643aa82e504a2 0x19a461689110d72 0x1d1429884df11f2)))) (q (q (q (w 0x4cc46f48238be6 0x30c4c187f8906b 0xe61b280388187 0x1022493c1331795) (w 0x147c50489dd11ca 0x1e6c403823302ea 0x14d41b280c90ed2 0x1be404283828813)) (q (w 0x27da1c1c4af12ae 0x4dc07a493791d6 0x24dc08f86f513ef 0x324204838305ae) (w 0x4b446543838a6a 0x14ec1bd440981ea 0x8cc20449378652 0xe0c3ae87fd0f1e))) (q (q (w 0x2d7406180c9053e 0x3242e58a768707 0x1f4a14fc0c3053e 0x8cc61d44099526) (w 0x1e2460e8c4a94bf 0x24745af87c894e3 0xb5c08f86ff026e 0x24745ca83d4923b)) (q (w 0x12bc2228a7105ae 0xb5c32f875e87ab 0xf543ab87511036 0x10542228409095e) (w 0x1ff438f878e87ab 0xe0c14f83d50eba 0x2e6c3fc429f8186 0x1714151429f853e)))))))) (q (q (q (q (q (q (q (w 0x1afc14f42a38c7a 0x131c17686c08707 0x193462b84d287ab 0x93c18444098266) (w 0x244413b43098e8a 0x197e26f88230a62 0x4cc32f89410f9d 0x111c204465f8916)) (q (w 0x122c09980cd01a6 0x1e5c32f88030746 0xe0c40487b70612 0x30c0648415092a) (w 0x1afc3fc4309853e 0x68a14fc29f0612 0x3543bc43098466 0x102610886368707))) (q (q (w 0x125606180d50efd 0x30a32fc0d50185 0x1292183c29f060e 0x14c3bc44a5826a) (w 0x146442987710a3a 0xb5c28e867e80a7 0x1e0c25780530ed6 0x43b8851910a6)) (q (w 0xa7c183865f0eee 0xca403b830c80a7 0x1de3e687a3050a 0xdb427c827905e1) (w 0x30c064829f0856 0xc1e24a805380a6 0x1d1406180c900ed 0x1f3c14f80010a32)))) (q (q (q (w 0x1a6203bc30700a6 0x18a2061c22f044e 0xe4183436d8d72 0xa7c000842b00ee) (w 0x14a43ae403980a6 0x1de2938acc80a7 0x237464f85110c55 0xadc454429f895e)) (q (w 0xc1e000851901aa 0xf3c1d484a90ce9 0x10c426c898b0062 0x10542458133085e) (w 0x12565a2807706ca 0xa7a005c2330015 0x16fc14344f985ae 0x8741b545118b62))) (q (q (w 0xdae0008519027e 0x22d8c355061d 0x40298039092a 0x41423b44958072) (w 0x1dac27c877688ef 0x13ce279844a89f3 0x18a635c8a9103b1 0x2bba32fc5b70c2d)) (q (w 0x1ac45cc85bf04aa 0x8740e9467f8316 0x1c7e170828c8d83 0x19fa3e6c51b0ef1) (w 0x14641b581d30636 0x137c09e84f10002 0x74e24a80010a32 0x74c4c1851b0705))))) (q (q (q (q (w 0x1fca18dc0390002 0x74c18d836b8a36 0x8a0e9c0390002 0x36437782590852) (w 0x2bbc40989110cd2 0x1e0c3b885f30b9a 0x105438c84f90a4e 0x125426f813d03a6)) (q (w 0xc1c01c80010a32 0x26541b541d389be 0xe400081d30f9a 0x74c679890a83a7) (w 0x1cc1864259892a 0x166c142827900fe 0x146448582590192 0x9660e984950002))) (q (q (w 0xbc4183c51b0f91 0x146412c8527114e 0x74c24a80390002 0x74e68182fe8073) (w 0x96624d849d0719 0xc6e2f9879f1075 0xdae0a381450511 0xbf413082cf133d)) (q (w 0x2bd2214c2b70707 0x1b0c17f44958446 0x1b0e68184f985fa 0x2eda3cfc2d91251) (w 0x4a2411c5d506d6 0x14c446b48a98132 0xcac27648dd89be 0x12743aa491d8ac2)))) (q (q (q (w 0x8440ec49298936 0x267e1178d02932b 0x29c626f81611331 0x1e1e189830f0f0d) (w 0x1a5a360c6c118cd 0xc02548c2ab0576 0x11aa4cfc2fd133e 0x11ae259841b0bda)) (q (w 0x1b0c4cf81bd0da1 0x1b0e12282608bdb 0x209c2b58a0f0895 0x7741804a0f8c56) (w 0xa7a54ac2b504ca 0x114214fc4af104e 0x1146075827f00aa 0x6a2413c5270b29))) (q (q (w 0x8c1864acd8462 0xcc419583a5003e 0x2bd616b829e95bb 0x74a5b6c14d0011) (w 0x74e4cf82330576 0x2db24cfc2cf1805 0x2db613880050486 0x9ca4e9c20b13a5)) (q (w 0x16f44884b6f893a 0x2dbe24d8b6e96eb 0x30825cac31f06e1 0x24bc0758233044e) (w 0x32425cdcbd51556 0x8cc6034bb7883a 0x301e2478888980b 0x12b425481ff05a2)))))) (q (q (q (q (q (w 0xc0417e84d903ba 0xadc099825f11be 0x25d260ac4010486 0x1e7a4bac2610482) (w 0x1d741308a810b4a 0x1bb415b804912ea 0x38c02b87f50ffa 0x1bd23cfc0c901ba)) (q (w 0x22a4bac233046e 0x2f141418705059e 0x19c329408b8316 0x68c0d38d03029e) (w 0x4040ec816b03b6 0x95c0638713051a 0xb3c2ea80b50846 0x2542398c6c818f))) (q (q (w 0x265a239c19300e2 0xa3430b861304aa 0x32c32946138866 0x5340338d031502) (w 0xb6415b81a3034e 0x30f404c81228e27 0x184c24d849d1082 0x9c389816b051a)) (q (w 0x1c1406384730dda 0xbec096812f059e 0x22c3ae823311da 0x1ff43208527056e) (w 0x11143fc87f50e6a 0x9e3cf85d500ae 0x23b40978bc10e09 0x2dc3ae808b8466)))) (q (q (q (w 0x9e3cf80270f8e 0x2de06e80e30dd9 0x1ba2063c0270eed 0xf8c00f4473974e) (w 0x3445cd4613876e 0x2f5407482b712ce 0x1c4e3fe805709e2 0x1e3a3cfc0eb153d)) (q (w 0x31e06387770e26 0x1c4e06580d10ca5 0xadc5e9852f110d 0x1ff42a2875d0466) (w 0x1b4a063c0c70eee 0xa340b581a70096 0x98454082410b56 0x210606489be8da7))) (q (q (w 0x178a4cbc53b10a5 0x108421d474b8e96 0x2cbc27649bf8936 0xb94175825a953f) (w 0x2e6e2e58c0c965f 0x30f25e9c5b90875 0x145a606c49b093a 0x6462c0819106b6)) (q (w 0xc42183c527060d 0x147c3e4435b874a 0x14743af43a58a56 0x2a422c0c3a50eae) (w 0x2a446204c2b83f6 0x31061fd8c96987f 0x30fc16a822305fd 0x2b360358acc987f))))) (q (q (q (q (w 0x2d5241fc2d3107d 0x318421e80f30846 0x2bc0fb89ac9897 0x104c5268378815f) (w 0x1d42526c86b010a 0xffc412888905a2 0x1d4c3b08769045e 0x2fa4444482583fe)) (q (w 0x2a2c34e4c538db6 0x8f20e9cba103a6 0x2141bc4c5983d6 0x28c62008a3098b7) (w 0x2b42026c04d0cb5 0x168c40d465b8bca 0x2f4c30b4ad193ce 0x1d5c19284d308f2))) (q (q (w 0x167a5e9c4af11be 0x2c6438c4c5d846a 0x1ae42c188f49633 0xde41a7838c8b07) (w 0x21452689bf0daa 0xfcc192830318c2 0x134c26b875708f2 0x2a8441d48f591be)) (q (w 0x13643af84790a36 0x18dc41285cd0ad6 0x129c25684a90c6a 0x25d417e82cf11ea) (w 0xa9c3b485f30602 0xc0447a8974904b 0x209415384af127e 0x209609982a7127e)))) (q (q (q (w 0x26bc11e82130811 0x131c04c84d907e6 0x11e412c86f50266 0x185c39d85630ac2) (w 0x10263b485f310da 0x11e42cb86cb09a5 0x17cc43686170aae 0x12a41ff8c528d97)) (q (w 0x11e426984d9095a 0xaec3c1867309ca 0x1a4401c85fd180a 0x8cc16786cb0522) (w 0x8cc17f893f00ae 0xa4641284090266 0x185c26f866904b1 0x146c03b85f315b2))) (q (q (w 0xa4428c852915d6 0x4cc5e94291904a 0x135c1fc81d28813 0x4cc2578ac9173e) (w 0x74e41282910812 0x2db2148c0e50881 0xbec12f840985aa 0x259c14780cb01a2)) (q (w 0x1fd43bb82cb0486 0x87c27546cb854e 0x52c26d83f30156 0x68c27f876300ca) (w 0x150c19e817514b2 0x25c57887c70fe6 0x1e3c36586b9052a 0x17640978705178e))))))) (q (q (q (q (q (q (w 0x8cc539812d0e6a 0x155c18d80530eba 0x74c3fe883b0ac2 0x2bc3308ba88157) (w 0x8cc1538c5518b2 0x26426385830eba 0x1274606812f0e0a 0x8cc539812d0156)) (q (w 0x74c3ae87350ffa 0x279c32d8a548157 0x3440bb8656815f 0x53461381a30196) (w 0x16741d683910db6 0x5362b68a5516b2 0x5320bbca3f0f8d 0x2be2fe80af096a))) (q (q (w 0x1e3c05780270fe5 0x1ea42ec87771556 0x1d74119861d0fea 0x74c02982a70156) (w 0x129c56887f2804f 0xa5409487c714ba 0x4b40978705012e 0xbec180878f059e)) (q (w 0x1cd401386b91556 0x1d7411980ab054e 0x31c3f9402783a6 0x17f43bb814d015f) (w 0x187402987f50f52 0x30341e5875d0466 0x9e0e980ab004e 0x9c180812d18e1)))) (q (q (q (w 0x74c3ae82a70466 0x2ae1678bb8804f 0xadc2cb82fb0ad6 0x155c029875d0466) (w 0x17cc30b8c0d10da 0x87e0e980270ffa 0x552055c0ab05f5 0x1a4c0d1867d0056)) (q (w 0xc6e2b8817514b2 0xc6c3f985cd1509 0x1e3c05582bb0556 0x1fd42cb856b1016) (w 0x87c2b182330e6a 0x21b42ab80530eba 0x1ff42f98617181a 0x31a055c1d3004e))) (q (q (w 0x87e055861d03a6 0x1bb40c88a550fe5 0x37c0738629187a 0x158c2b085af0bea) (w 0x185c32f84e50aae 0xe1206fc7350c36 0x295405740e781ca 0x8cc055861d0aae)) (q (w 0x2be0e9825d0eba 0xf2c10f814d0fe5 0x974057861b181a 0x14c3fa87a90bfa) (w 0x1d7411980ab004e 0xd3462d40af83a6 0x22241fe87c7064a 0x4bc084870508d6))))) (q (q (q (q (w 0xbec17f82bb0556 0xfcc1e587f50f52 0xbe43b18a550fe6 0x5362ab82d70466) (w 0x5340c8c0e50499 0x86c04f8128829b 0x4bc03284a70e0a 0xbfc0d48871025a)) (q (w 0xb840eb409f85ae 0x764048809f0f1e 0x2a7c0a5816302ce 0x16dc2dd85e50bee) (w 0x30340a686150b5e 0x1ddc06f8479093a 0x9c0298735015e 0x74c3ae82330156))) (q (q (w 0x14e01d80fa804f 0xc0417e822f02dd 0x2a4411388788123 0x27e34e8091054e) (w 0x237c62084ad0952 0x4dc62587570802 0x4cc3b087150ea6 0x1862055c73b0dea)) (q (w 0x1c407840af93a6 0x2f845db839e81bf 0x53441b8450829b 0x5365db8be10cae) (w 0xc020e9cac91021 0x1a220ebc2bb0452 0x86e192829518c2 0x87e26f84e70c1a)))) (q (q (q (w 0x253c1b78069063d 0x6f436d42298802 0x8a419e81c30af6 0x1a5434d86a30dbe) (w 0x15c2008b030a92 0x2b64192821e837b 0x15520e1c51900ee 0x6a418a85570296)) (q (w 0x8d40358a390b3e 0x102c1c6421f86ca 0x146c0e14229881a 0x21fc05541c3804e) (w 0x15ac3d68751182a 0x17f43b084011606 0x6f42f980570072 0x129c62080390bfa))) (q (q (w 0x237c25484ad095e 0x2ae01385d90c82 0x2ae05584791281 0x6f6254847f09a5) (w 0x1a64126c6db17d1 0xfe417f82bb0556 0x135c119893f14fe 0x1f2c0de85fd1742)) (q (w 0x1dc461f8b3485f3 0x1f4c67c8c050d3a 0x1f2c17c84af095a 0x6f402b80ab0eae) (w 0x1d420380248157 0x112c19a8379010a 0xfcc63089a10826 0xc9426984d708f2)))))) (q (q (q (q (q (w 0x88c39242f98606 0x83218dc8ed152a 0x5bc2ed822702f2 0x24c15d82ab1522) (w 0x1d7c3a88b290122 0x199c1bf8531044a 0x1a6c04281370452 0x15c3b086f50d3a)) (q (w 0xaec1268a908127 0x8cc49f869d05fe 0x33e439d80930d22 0x129c25686410be6) (w 0x2ac19289bf05f2 0x9c2ec85fd037a 0x108423b409380ae 0x70c09980928157))) (q (q (w 0x134c23f8a7e8127 0x2cd43b841c389ae 0xdb46158090849b 0x20c09d836c85f3) (w 0x270c39486ff0ee2 0x2440868a908277 0x3943bd834d8d3a 0x15c1fc84070276)) (q (w 0x9e417c413b87e6 0x1bdc38480e50d3a 0x4ec09b83f9080e 0x135c02b8093037a) (w 0x2f1437f413b9742 0xadc068896685f3 0xe7e495879a870b 0xc94044853f06fd)))) (q (q (q (w 0x70c1c2814c88a3 0xfcc22887cb0276 0x20d402b809309ae 0x225a0a6c1330277) (w 0x1b5c15b81c399fa 0x139607180dd1102 0xe4272840705f1 0x5341f984510f12)) (q (w 0x4cc049883509ae 0x5146198024829b 0x8400b801d0286 0x15560968b14804b) (w 0x2422bdc0e90e81 0x16be34e85839522 0x27e2008c41013d 0xdcc1b7802d063d))) (q (q (w 0xcf454d827e8b6f 0x1b7c58185b70892 0x12bc62b869b0d4a 0x152420084a9095a) (w 0x100426c848f1606 0x12b402b80390bfa 0x9fe0a682430952 0x2a942f98057013d)) (q (w 0x11260a684ad0952 0x57c13585bb013d 0x112440887830ce6 0x24c01c827f0802) (w 0x12a425684af00ae 0x1a9462b409f829a 0xdbc1d7827f8b6e 0x15ac6208b028893))))) (q (q (q (q (w 0x14cc2e6850d0bef 0x15c2fe879109be 0x17dc3d646158802 0x112419a833d0c2a) (w 0xe42fe84d9154a 0x17cc25484ad00ae 0x27c0a684a70802 0x112426c45f78126)) (q (w 0xcd419e839e8893 0xe42008448873f 0x12bc1cf881100ae 0x534049809f0bee) (w 0x192420e83b2813f 0xdcc016806d0cba 0x15c19e8b2906de 0xe7e1758cea805b))) (q (q (w 0x1a6204fc133013d 0xe4416a82d103ba 0xadc24782fd04be 0x1364552824311da) (w 0x53425484ad00ae 0x1a7436880908767 0x7743e580088893 0x114406582d505a2)) (q (w 0xadc4b382fd04be 0xecc1f988ed070a 0x90c04f80570126 0x33e42d740098266) (w 0x1dc4440836d03f6 0x15c01c87cb0e52 0x39409b89c283f7 0xd321d9c77b0e12)))) (q (q (q (w 0x1cec1d985af99f2 0x12b402b809303f6 0x17cc04f814d0952 0x16ba004c1330012) (w 0x2440881fb8266 0x12a425684af00ae 0xbc0a94009829a 0x139439d82f88767)) (q (w 0x27c00485f30f12 0xe0a17cc0390126 0x174407b83838192 0x23423c811c89cb) (w 0x97c064802f1896 0x1994122829904c2 0x1be41c88889026e 0x1c7439d8cf9045e))) (q (q (w 0xbf40ff84e50f26 0x17cc02b88ed056e 0x12a425682f90112 0x236049814d0012) (w 0x221437782eb112d 0x3dc07280e301ba 0x4cc046824d0112 0x2404f80930072)) (q (w 0xadc0e186e4811b 0x3dc07180dd0ce6 0x1f4c3cd80890aaa 0x12bc04f8009011a) (w 0x260498039029a 0x9c400281bd0b5d 0x27e359868a811b 0x98208ec53f0509))))))))) (q (q (q (q (q (q (q (q (w 0x14fc46b414d988a 0x93628d80088387 0xc0c19285b106f5 0x112214cca710112) (w 0x3fc25684a9074e 0xdec4df83df09ae 0x1144192810d07e6 0x1de43ff83070112)) (q (w 0x2428c80930f22 0x1f2c04642f9800a 0x11262938788811b 0x135c1f984510276) (w 0x23209dc0090126 0xa62046c0090a4e 0x1e2214cc8dd0286 0x12b414c8527011a))) (q (q (w 0x2428c80930276 0x4ee2938770811b 0x236126808d05f1 0xc1c0e1814905e1) (w 0x936049815f0012 0x149c2cd83670509 0x93453888dd0a32 0x2428c809302be)) (q (w 0x2dd4435408d811a 0xdec1ef8363003e 0xc940448451137e 0x111417cc307049b) (w 0xd9e00485190126 0x23217cc51905f1 0x14843e9408d8266 0x1ac436044e5900e)))) (q (q (q (w 0xa641af801d112e 0x302c26f83e9027a 0x1464046836718ce 0x2622280930012) (w 0x10745608ab504bd 0x206c41585ab0b4e 0xb440348b6c811b 0x296450b81a305aa)) (q (w 0x892049c17518ee 0xc04046812d094e 0x24c3c785f3056e 0x243fa87f30466) (w 0x19043ae87c70eee 0x1dc2ec8009004e 0x117c04c8adc811b 0x12dc16784a70252))) (q (q (w 0x9ec40d84eb026e 0x136c0a587050d8e 0x1a432685a90b4e 0x13fc0d1856f00d6) (w 0x280c52c8b29142e 0x8cc19e87a902ea 0x23412e80090302 0x1d743e386410c3a)) (q (w 0x1dc00487f3004e 0x1bea046c5d90a86 0x243ae409381c6 0x2a042d480a086cf) (w 0x8cc15b826105f6 0x1ddc06480490143 0x318414a8b730dda 0xc0c00487f50f52))))) (q (q (q (q (w 0x2142058052896f 0x4b409787050132 0x2a7a029c77711da 0x5d42e085bd11ca) (w 0x8cc02981911452 0x12dc606860d0c22 0xd9c28d808d064a 0x1fca029c009004e)) (q (w 0x14e029808d8012 0x1a4c329857b1671 0xd0a04cc2d102de 0x8bc52a419181ba) (w 0xcf41fe8b948687 0xfcc03684510f8e 0x1a8c048859f025e 0x194c11781e50cba))) (q (q (w 0x32c04c86490c8e 0xadc1c2896704be 0xb543fa8057033a 0x2401c8b290486) (w 0xd9e29f824c80db 0x13b41c2c3310dd9 0x14440ad8563134a 0x17442f9873500ba)) (q (w 0x1b43c7805d912e 0x1662036c009059e 0x90c1c48b29056e 0xbac02e43fd833a) (w 0x1ff403683fd0f1e 0xbe4029800900ae 0x1e3a02ec053088a 0x5ac418893d05ae)))) (q (q (q (w 0x219c28087050b42 0x1f1c19e856d17ae 0x24222873506ce 0x290a02ec05d00a6) (w 0xcc431d86ed0426 0x303461e8441097e 0x2bf2036c2ed07aa 0x1b43fe856d05ae)) (q (w 0xdb42da85bb0b82 0x28cc48e86b704d6 0xd9c0af80e50f8e 0x17439a87770b36) (w 0x1114004805305f2 0xb6417d4053811a 0x97c168840880bb 0x90c15b83990196))) (q (q (w 0x245d387f51776 0x2363078b8e80db 0x9544d681210549 0x8f41f9856b134e) (w 0x158c2cf859703b2 0x23430c85570ac2 0x17342f984df055e 0x112c64288448243)) (q (w 0x49c20984a70c5a 0x8f62e682a1124a 0xcc418680711659 0xb2c0f881f709da) (w 0x31543078c59047a 0x17cc2e684df134a 0x7c60298009018e 0x15ac21089230f59)))))) (q (q (q (q (q (w 0x158427085970882 0x4840f886190aae 0x4b409782cf0e0a 0x1cd447683990196) (w 0x2eec036878f0be6 0x9c02980c70466 0x14b4004875d0eee 0x1b4a090c0090eba)) (q (w 0x53c38281f1015e 0x4b40978247059e 0x23b413082fb04ca 0x1cd43fa87a9056e) (w 0x31c11985cd0be6 0x1d743bb802700a6 0x484057c0090f1e 0x14b43bb823300da))) (q (q (w 0x18ea036c0090eba 0xadc17d82cf098e 0x17342f98c0d0afa 0x32407e80ae8243) (w 0x31c119812100da 0x1d7429680530eee 0x314091406d8012 0x4b425f8add0882)) (q (w 0xbb41ea88f90136 0xa9c16386b90602 0x1b439a84df088a 0x17342f980090f8e) (w 0x23e4416409b80a6 0x158c2cb856b156e 0x26c30c85570ac2 0x190411985f30b9a)))) (q (q (q (w 0x9c39a80530bb2 0x243e3875d0a5a 0x27412983848137 0x58c0968a9f09da) (w 0x269c16781d905fe 0x15f455b83d50c76 0x182432082330b9a 0x1274606860d0c22)) (q (w 0x14c26f85d90136 0x1d7403680270e6a 0x1b407280090f8e 0x30f2036c0090f8e) (w 0x18ec306857d0156 0x24742748ab70d92 0x17342f9873509be 0x6aa04dc2e503a2))) (q (q (w 0x14c121809b0296 0x19fc3c7409b8012 0x1ddc0638aef0136 0x14cc09e80090e6a) (w 0x1bb204dc05309be 0x26c2cd828500e6 0x24036853314e2 0x1834013400980a6)) (q (w 0x137c19284e70436 0x2402985310532 0x21d4308843c8013 0x9e07285e10b66) (w 0x14e3b482d70ea1 0x142c036c3e90b0d 0x16e4219845d0432 0x26e2e886350c6e))))) (q (q (q (q (w 0x2d1429382390f95 0xd4429c85128157 0x3162008aa4815f 0x1f2c55284010fe9) (w 0x2ac34887610472 0x1fa43ff8a151012 0x20423140ab8f26 0x3f606287ca818f)) (q (w 0x115452d83350a05 0x2ac262854b0a92 0x2ae3f487931022 0x1704090c4a708ad) (w 0x18740e985d7050e 0x1e4c2a4854d12c2 0x296c1678c008247 0x48c05541ab8506))) (q (q (w 0x2b7421d40ab8fd2 0x74e46d84308247 0x2eba0f8c2330ea1 0x5b4670421b8466) (w 0x10ea11cc27b02db 0xd82049c4430126 0x65211ec4590986 0x91e287850d00c2)) (q (w 0x170a142c5270f85 0x1dd2152c1470292 0x1b82163c7730072 0x189a172c0090072) (w 0x45c05242f99276 0x45e5308730814b 0x114a1b3c5d708b1 0xdc2758b670b7a)))) (q (q (q (w 0x12c42b9862a86db 0xf5628e8c86870b 0xff62be83571739 0x102655f82b30d25) (w 0x186c30c85f30c81 0x1bdc042877088c7 0x1386160883c896f 0xb32281c5c11799)) (q (w 0x1322285cbf50202 0x42c14d44c98b6a 0x1e2a085c8211712 0x87a14dc78d0072) (w 0x1b742af421f880a 0x12bc568454b8d32 0x17ac2f486388aab 0x15ee50087d48abf))) (q (q (w 0x18ac1678a190505 0x12bc2bd45af8a3e 0x1f8c51185af094e 0x1cb43f086bf0fae) (w 0x1d6450a87d90b96 0x18fc446457b97ca 0x15ee2bd861d0bfa 0x3e42d7c1370e01)) (q (w 0x5ac4a6806500d6 0x1f0c2bd87e310ba 0x15ee5f2875916ba 0x16c620d84b31035) (w 0x6dc4f2807f0f0d 0x1f5a19bc3370316 0x9922fbc0390012 0x268406485bd19aa))))))) (q (q (q (q (q (q (w 0x180c23c855716e6 0x144a304c3250c0a 0x174c1a881450292 0x12ec13946158e62) (w 0x24163461b8982 0x51451a42c78eea 0xc8c2b446298292 0x72442984eb09d2)) (q (w 0x32d22b4c1490286 0x7540a181470392 0x191e63b86ea8c5b 0x8fa2b4c53b0ad1) (w 0x7240d988cf0106 0x73c0a28143003a 0x8cc5418734847f 0x7400b873d0daa))) (q (q (w 0x4e40d346578042 0x1bac0ba82610192 0x842958233142a 0xae4121801d002e) (w 0x8fe29e823e8273 0x4e438a865b89e2 0x1bbc53086e90e92 0x31ec36b86bf0c5a)) (q (w 0x197600e80170042 0x197439c85370a1d 0x195c2b581390e2a 0x18b437487490dde) (w 0x5240a28a610d7e 0x5c63d86d70b92 0xe2a09cc021003a 0x50c0e485fd0a5e)))) (q (q (q (w 0x2a4c39a438b8292 0x740a3826b0d7a 0x191c36a45378286 0x5c010853d142a) (w 0x17242f082d7003a 0x1b5c29b86ef0e9a 0x22dc0108017003a 0xdaa09ccc7b0272)) (q (w 0x5c01086e90b96 0xe435e436b803a 0x740a3826b0c5a 0x14de09c87310286) (w 0x1d141b582710cb5 0x18b463b86d48c5b 0x14dc377836b05ae 0x1d140108017003a))) (q (q (w 0x14dc63b86ee86d7 0x7400b80210e8a 0x171431e8bb28a6f 0xe1c24686008c5b) (w 0x253425480690c72 0x16842d387351036 0x285c28084ff0ade 0x1d242b486d7067a)) (q (w 0xb3c16a82d10c5a 0x73c0ba851f0a6e 0x1cc4278873f0e46 0x1d141b586e50272) (w 0x4e600e80170042 0x9c409c823f0e29 0x1ba209cc74509e2 0xdac372813911f6))))) (q (q (q (q (w 0x5c00e8745028e 0x214c00841398042 0xe2c3a4852f13d2 0x1d1409c87390b8e) (w 0x460e78149028a 0x10042ca87ab06dd 0x144c19a87350286 0x5242e9850f0ad6)) (q (w 0x5c36b8527028a 0x4e639c8021003a 0x5240a2801d0005 0xb5c14f87348007) (w 0x17342ea874d0dd2 0x1ce409c87310006 0xe010801d002e 0x1d2441084af0e69))) (q (q (w 0x7400b802105ca 0x9ec0fe86388273 0xb3c17d87ad0dd2 0x16942f285e90c76) (w 0x1c8c15986050c0e 0x1b942e682e50e92 0x1ce400b801d0042 0x106c230844a839f)) (q (w 0xb9e1d782e6847f 0x2bcc1b5c5330e29 0xe1e39f87230d3a 0x1e541c5c5930b6d) (w 0x415f82fb070e 0x1c8c17386bb0d4a 0x173428b8335047e 0x5140a487390dca)))) (q (q (q (w 0x7417287490a32 0x8fe39f80170042 0xe740ea80211211 0xfac0e7823f059e) (w 0x1b942e6851707ce 0xafc39c8149028a 0x8400e82e50e92 0x1ba20e7c3cb002e)) (q (w 0x4e416782d71732 0x1ce40a28147039e 0x5c01080030dae 0x9240854139803a) (w 0x24e40f083b5070e 0x180c25a84b305fa 0x231c43882d71556 0x17543a686e90bce))) (q (q (w 0x4e41af85170b9a 0x1cc41728749057e 0x1cfc3918149028a 0x8400e80170e72) (w 0x17cc321410b8006 0x73e31d86370273 0x14cc2768af90da9 0x1cd4200836f062a)) (q (w 0x18a419a81490286 0x1b5c00185190e72 0x42c00b8021003a 0x10045fc836a8217) (w 0x8400b86d70e6a 0x42c00e856b0a32 0x1b82001c7390006 0x14c430a800111ba)))))) (q (q (q (q (q (w 0x50c00e80170042 0xd944538aec8217 0xc39c810b0a32 0x9842d286088007) (w 0x32407286ef0217 0x1c8400e80170042 0x146400086e1057e 0x8417287490286)) (q (w 0x235a11fc01d002e 0x92611f81490286 0x1cb400085231695 0x8fc1b280030492) (w 0x16dc20089fc847f 0x112c1ec86950d46 0x179c2f482e710ce 0x180c30385a10b46))) (q (q (w 0x419e873f0e46 0x7417287490a42 0x1cd2124c0170042 0x169c302844b0996) (w 0xc541b784fb0b42 0xafc124855709da 0x1d2429081490286 0x5c010801d05ca)) (q (w 0xc541b7858b067a 0x50c124855709da 0x148415f833d0292 0x8fc36b82e50e92) (w 0x5c01080110006 0x8f437e423f803a 0x11ca11ec41f0bae 0x2cfc3a4860b154e)))) (q (q (q (w 0x7400b80210bca 0x1662124c557083e 0x1c8c23982b70196 0x7400b86e90486) (w 0xb5c02881750042 0x173c3a68bd5119a 0x90c20f8249054a 0x8400e80170dd2)) (q (w 0x1cd4493874c8493 0x8f437482b710ae 0x7401080170dc2 0xa3415b8660847b) (w 0x13b412482330bae 0x8f40e183250daa 0x5240a28143028e 0x1b9c370800309e2))) (q (q (w 0xe00e80170042 0x1b84001899d0e31 0x5c0108143028e 0x86c39a4003803a) (w 0x9e438c4143854e 0x50e0a18b18828b 0xa9420989890e69 0xc06485cf0be6)) (q (w 0x7400b80210dce 0x8840978024828f 0x1d3416b8aab05fa 0x2c6415382cd028e) (w 0x7540e481430e2a 0x5c010801d0dd2 0x2984008823f028a 0x8400b823f0dce))))) (q (q (q (q (w 0x15842764025803a 0x33c06b819e8287 0x19bc00141458486 0x9408b86e90486) (w 0x5c0108011047e 0xfbc5674003803a 0x4609485cf07d6 0x33c00bc4190861)) (q (w 0x862008906803b 0x13b2012c96f0861 0x2b92067c55715ba 0xd1427d411785b6) (w 0x2884300414789fa 0x70e24b80248293 0x179c16b89551555 0x1ba416b86e48393))) (q (q (w 0x11720eac5d70b9e 0xaf40b7423d898a 0x93c4b640918122 0xc44187823c82df) (w 0x116211ec0030b9e 0x8fe0018311061e 0x8fc2e98b5f0dd5 0x8f611e86e5094e)) (q (w 0x8f4001830f08a9 0x8f40ea8458847b 0x7560018311061e 0x144c28682190b11) (w 0x1aec3578146847b 0x926297823c847f 0x42a13cc90b0da9 0x1b8445e80c90586)))) (q (q (q (w 0x2bdc18885290002 0xe841ca839b03aa 0x14ec310410b8006 0xe5418985fd054b) (w 0x1a221b5c003061a 0xc4c1b586e30a76 0xc0ce825d061a 0xb9408586e286d7)) (q (w 0x75457b836b0f72 0xc1d083950736 0xe541cd83a11706 0x21c208410b8006) (w 0x1a0a043c37706f6 0x1b545c1830f061a 0xe841ca839b0216 0xc34043410b8006))) (q (q (w 0xe845c18541061e 0x21e00183950736 0xb94189830d0c41 0x21c3dc81d515ee) (w 0xc1ca839b0742 0xe541cd8b830a7e 0x28a2043c0030742 0x43708311061a)) (q (w 0x75457b810b0dde 0xc1d083950736 0x2c8c0b7823c86d7 0x1d5437582a50b8e) (w 0xdac28c85290a3e 0x42c37780870daa 0xc341d083131706 0xc441ca839b061e)))))))) (q (q (q (q (q (q (w 0x9e437540878006 0xc186851d0a56 0x14f4310410b810e 0x28a4370416f8626) (w 0xc34188810b0002 0xe541cd81d515ee 0x1bba085c0030742 0xe4371810b13b6)) (q (w 0xe541cd81d515ee 0x5ba11ec0030742 0x5be0018395061a 0x1bac2aa86bf0dc9) (w 0x75457b816f0a8a 0xc1d083950736 0xe6c1d08c3d010e 0x9220b7c003072a))) (q (q (w 0x1b942aa86eb0b8e 0x75457b830f0626 0xe841ca839b187a 0x3342124c0870006) (w 0x1b84188830d0bfa 0xc1d08395047a 0x744446825a847b 0x170c2978b2f0c5a)) (q (w 0x1b8c2f9863d0d12 0x5bc12485c5047a 0xc4418683130216 0xc4421d410b8006) (w 0x21c29380010dc2 0x75457b810b0f72 0xc341d083950736 0x11e445c416f8006)))) (q (q (q (w 0xc3451486ef02de 0x149c00086e10622 0x75457b82e50dc6 0xc1d083950736) (w 0x5be043810b0f72 0x181c2ab8cc509d9 0x1b8c18683130586 0xe6c0ea8af705ca)) (q (w 0x1ee400183a1072a 0x8f60b785a50216 0xc3411e8a290ddd 0x149c00086e10622) (w 0x2bdc08587b9010e 0xe841ca839b03aa 0x11e4220423d8006 0x149c00086e1047a))) (q (q (w 0x2bdc08587b9010e 0xe841ca839b03aa 0x2fc4001830d0622 0x11e42ff82910dde) (w 0x1b840b785a5047a 0xb9429386e30002 0x2bdc043810b0f72 0xe6c1ca831103aa)) (q (w 0x21e00183a1061a 0x42e1bb88c90c41 0x1b9a0b7c0e3087d 0x1b9a0eac0db01c2) (w 0x1b9a11ec07900e2 0x22c2124c07300fe 0x9ba12dc66f01aa 0x4d44de4279941a))))) (q (q (q (q (w 0x1c3438bb68523 0xe42448818800f 0x9c2718850854b 0x19cc3a5863f0e96) (w 0x1e0a013c7830fc6 0x16cc50642e582be 0x5d428f8308861b 0x9e01388168613)) (q (w 0x2a2189c3250df5 0x24fa1b5c0b307ca 0x3ec0968387856e 0x22f21cac0e3006e) (w 0xc4e3e98a090626 0x172c44387851419 0x3dc0328aff0f36 0x2854403814b0e9a))) (q (q (w 0x4dc38843a18ed2 0xfbe06489f487d7 0xfbc18985250741 0xe5450a88070296) (w 0x2342189c25d0ed2 0xadc14843958572 0x11ce1198caa8743 0x3d2189c313102d)) (q (w 0x10f20c8c0f90322 0x374096840317fa 0x64438887d30846 0xdc04180890dca) (w 0xfbc07b419180e6 0xc4c3fe81910296 0x1e6a013c7e3004e 0xc0c10486e515f6)))) (q (q (q (w 0x32420f814b0ce6 0x1063f18c2f0082 0x52c06489f50ce5 0x136420183ea8323) (w 0x10f423c80f3025a 0x1040c887d3083e 0x10fa079c7fd0fc6 0x6443e9841f1462)) (q (w 0x1943fe87e30082 0xf9c56e40f381e6 0xc4e58b845908da 0x11407984e50ba6) (w 0x9c3a6843f087a 0x64402087e3083e 0x174c20f83128083 0x14341f6845281e7))) (q (q (w 0x78418041918ba6 0x137c3b7431383ce 0xb142ad860687cf 0xb961ca82e4858b) (w 0x57444d850b0dc9 0x243c1867302ae 0x9c3f180410fe2 0x714189860287d7)) (q (w 0xfac46982450b4a 0xc040ff814b1022 0xbf4167879b112e 0x1043f880091032) (w 0x206415f80270fc6 0x1043f887e30012 0x52c17243eb804e 0x1043f880091032)))))) (q (q (q (q (q (w 0xb961f580270fc6 0xafc172893f0ed1 0x1043f880091032 0x1ff2013c0270fc6) (w 0x198a013c0270266 0x12f456e4041857e 0x5be193816e85cb 0x1fea193c2bf1795)) (q (w 0x285440243eb8d7e 0x122439384d887df 0x12ce1f084108807 0x138e3ee834b0031) (w 0x2bc3778973113d 0x204c16f85d3027a 0x146459987cd09be 0xf841dc8272815f))) (q (q (w 0x28543bc413d88da 0x142e1dc837e85bf 0x2602297c6bf0f01 0x1ab4357869b161a) (w 0xcd4452828c8a6f 0x151627e84fb02d6 0x8fe22383cd047d 0x1de43228b5d0ed5)) (q (w 0x1e0c25787710a6a 0x1dd21e6c7770a5e 0xf363b883cd18f6 0x14bc3c1855505bd) (w 0x1cf43ba42df879a 0x1ef452f42df85be 0xb7c3a787790a4a 0x308c1e6852f0f06)))) (q (q (q (w 0xb7e16f874f079a 0xf3631584cd05fd 0x1de216fc2df0eed 0x213c27544cd93e6) (w 0xc42297c16109d2 0x130c1724569963e 0x16663de8c1a85cb 0x170a0a3c537028d)) (q (w 0x306060845708e2 0x30421e80f3087d 0x30626f85d3083e 0x2ae41a8813d06ed) (w 0x4ec19289c50f9a 0x5406040f38a32 0x2be05782c6802b 0x128a020c2370081))) (q (q (w 0x25409240c18772 0x4f61f98918824b 0x2fca1bbc77708f2 0x2d34303443d8b92) (w 0x101c25b837888e3 0x10bc18a84d907e6 0x125c15f813312de 0x179459544a386ca)) (q (w 0x128c2e7834b0c0a 0x134c46384a70f06 0x17643bb86430266 0x125c00087750bfa) (w 0xd442514537857e 0x1ddc00087750a6e 0x1dc45c087768947 0xc02251c4970946))))) (q (q (q (w 0xafc30384d90b26 0x2ce229bc1330922 0x2bc3bf45939582 0x19d2057c5fd05be) (w 0x338c3de45c78062 0x171c21845ff8ad6 0x175c2a245c7885e 0x18ac3b585a1059e)) (q (w 0x2bc16389bb13ce 0x15162fe82df0efe 0x1dfc1638b6f1389 0x171a304c5fd05be) (w 0x8fc58185a70996 0x2b4c31285c7888e 0x8fe546823f0b42 0x9ca305c813010d))) (q (q (w 0x14c42be89111676 0xb1c1a88ce309be 0x18562fe82df0efe 0x1364223847b1099) (w 0x27142c7877309ae 0x23c4167860d05fe 0x1db42b0861b0c76 0x15bc2e784450ef6)) (w 0x17fc3c185f30eee 0xb1c2b58ce30ef2 0x18362fe82df0efe 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,163),(2,1491011),(3,2150187987074752483947930261454867),(4,139102516093015),(5,4161085457),(6,117111478722707),(7,16510574807),(8,9408839394920540651680),(10,8523382168584002486419),(11,50583239294995),(12,119860593524869),(14,50583239565331),(15,119860593524871),(16,68725986893856),(17,119860593524883),(18,563000536660934676),(19,139649050722388),(22,257522661221307970811783872528),(28,16979255381),(29,66800826099900788803485832),(30,8707881124070914588813),(32,1024017),(33,8560307180278673342613),(38,2656506796896321347588),(41,1144014372185038888),(43,67),(46,69823015288879),(54,131407076188334),(55,981897982156128310),(59,109962438058089),(67,9798992004),(69,905304895404810281),(70,77682819007700592556933288),(72,14905532219789083598880),(73,8560280159230396629160),(76,144296839149656701945826493130459018575876),(77,9445881505704490549431),(78,122059683528839),(79,2679079),(80,262474724200137144536540545030),(81,8560329692229227577479),(82,28110477059837889536466952),(85,7181353014),(87,1139521218723782708),(91,117107988676704),(92,16912310364),(93,4686035998007800537120),(95,1315111018065862660),(96,138553297944785),(97,224857241894961),(98,58830852202569),(99,14295834757),(103,8338910223147298226285),(108,1148544912062750855),(111,87970863521927),(115,1108002618603905186),(118,572008284127944752),(119,10256777048639016419346),(121,7933059317379904643124),(126,109958344278113),(127,1035947774888738918),(131,1148557009912299708),(133,9298203972521468412100),(134,3691372576),(138,6241632277),(139,69826370822199),(140,120960709206197),(141,13490192519),(142,1139521218791415944),(143,6510067729),(144,135254360342623),(145,990911779084845262),(146,999887088542425223),(149,81920126541909),(156,141304358985976),(157,900818889641631796),(158,14026547292),(159,1071984270166646959),(160,8744801638765309755528),(161,1139534964297597092),(162,212951378866001689299296362502),(163,1416247061962520352205627439264572794152222786),(164,8338811117012025032796),(166,17614096554156082120646062487361650708),(168,2287666511357753573417),(169,1315075283132653572),(170,1315079681447600132),(180,851279296895164548),(182,2150098843603716459575852614696964),(183,117112082866309),(185,103366375415977),(187,60450349732858667375190054),(190,572024230200721468),(191,10847144907794660253702),(192,69275675443252),(200,70126220951342273326080198),(202,819750800968704134),(203,1035927981531660455),(204,1035923583082487942),(205,1035927981531652230),(207,212945636320753039272520499204),(208,414377899861377029),(210,7010586963918794817544),(213,968374536339710062),(222,53332421566496),(223,6752003784118224076863),(224,77380661434346622715986068),(225,68725181480980),(226,38085074311363111413989420),(228,69827377463351),(229,1747420847360221188),(230,215421516399346320571583840296),(231,9408956505555363152062),(233,414377898989232148),(234,963869836059918422),(235,3020234784),(236,102266259734690),(241,53332488560657),(244,1153060604975915181),(246,69827377815614),(248,100066832859185),(249,68725181661252),(253,3911146642273538162743),(258,30239925592079),(260,30240126828564),(267,138000991248478),(269,6510051369),(271,9150341722476839772177),(274,9408965503957450809504),(276,8043721778971679006760),(277,9445881505701604638880),(284,17613609736706072651362042559250710532),(286,963850594338021462),(287,1416266118439722489948637863880623082103652384),(291,609138438975003871658447847592),(292,963863238788849750),(294,76473118415821072867336361),(300,9335047913926496157736),(301,5704810549),(313,981897982156111924),(315,1148554259388268664),(316,8597142120530619834516),(319,144297005506052078873730826370291860029506),(321,12752183462),(322,954873080286355540),(325,135252682399925),(328,53330340814865),(329,33539064520742),(330,120960574890165),(331,9445872504003129614537),(332,1044962121438797993),(333,1139528367697477686),(335,70126220505421030774784055),(337,9408979025201693368482),(338,9371513496330056687701),(343,1148545463831945391),(345,8389361723),(354,8389361709),(355,1139528365549494324),(367,136901278269492),(368,105015642783906),(369,631423777755100320911433457798),(370,122609976647877),(371,468425493705203782),(375,57180980633648),(376,1139521218791415970),(380,4685968447862754230310),(385,14295834771),(386,262470492295739760873408970758),(387,126457259958377),(388,56628540153892),(389,140754602934455),(390,1112517215360688276),(391,896305396087570564),(392,950348591616016516),(393,7315234848),(397,262463237818372261827529834502),(398,1459208065542299652),(399,1459212463857246212),(403,69827377422368),(409,954875284611965060),(411,8560329682331811217570),(412,56631426146377),(415,9298203972522273767557),(417,572023680378134573),(418,12027664488512367419431),(419,12027736546106405347334),(420,12027736550504854511622),(422,32039854985043497655394336),(428,122060220784775),(429,65894242622850078675615876),(431,963883583378350214),(432,1035941177416278150),(433,1035945575865442438),(435,118211594469559),(437,7637744768020833730696),(438,70125888860400003864141957),(443,121510062096436),(449,9076622324914551431200),(450,69825498570814),(451,3557105696),(452,47832917008403),(453,802218092522812028266270474289),(454,981897982156013608),(455,70126036420842894237401220),(456,15053020595190753755202),(458,68723168157732),(460,4161142805),(461,932334193106534532),(463,140203236188329),(464,53329871052817),(465,463918595878346759),(466,126457259827241),(473,1315075283132653589),(486,4685968444013792444464),(490,463918595744276548),(491,38387453479846891496267846),(493,136905708085417),(494,69824827482185),(499,1044962120432017574),(501,140204443664480),(503,138555176222822),(504,8781650092015966797969),(510,9408884439714182652111),(513,563003285440143392),(516,14610384314611676856352),(532,1107986117204115476),(537,138001461469350),(542,136904097620183),(547,53332018831392),(548,900819989153259574),(552,117111948648617),(554,14899929286),(557,140202162593927),(561,1139547061006074044),(562,1639378441399410732),(563,57179973738535),(565,572007736318550042),(568,8560172045896539406396),(569,68723637919785),(570,14161526967),(571,9224371956933029675195),(586,69822142816288),(592,16913244372),(593,6641390883016293392436),(594,53332622778385),(601,122609573920912),(603,810723254305456144),(604,140200551743650),(612,122060220711091),(614,1153058405884936244),(622,302088200219650308565826420742),(624,562979093835259945),(625,8043748802220925706402),(626,9371981927318366920809),(633,4095650118955552137298),(635,495453137709432877),(636,1819512527735136288),(641,117111747141780),(645,8560284658432313163912),(648,15235268791),(650,1148557009912176828),(663,1135034664614174853),(666,16711999689),(667,1024097),(674,5131947336026013191234789279432745),(677,37480722275684918933962796),(679,53330475032593),(680,563017030140862524),(681,6510256181),(682,572013784035156041),(687,4612240021110173220910),(692,67103316038912205919428740),(701,136903426236500),(704,126457260343401),(705,1819512527265316896),(706,139654017630414),(707,131407076245678),(708,139654017433774),(713,3837386691972967055367),(716,69519876027733591647248436),(717,12148088979),(726,9113736524087724253348),(727,116559037759504),(728,572013783632502857),(731,97926828689898649003040838),(739,92797864956702084531018404593067677138780459121524768),(749,33551491928950896100589612),(758,1819524075560017952),(760,68723436593188),(763,139096341872727),(767,7933005274184778899508),(772,9335011881280851050548),(773,1040442026183770246),(774,76473302752638722225111072),(777,1076480171736342663),(778,9408979015304679424052),(781,9408843898519966613556),(783,70124929224335269256724533),(784,1135034664614461636),(790,9408979025202230313134),(792,8228180212511533465736),(796,37782953658532082238308398),(802,69825901346871),(804,1769950938648330244),(805,2109623162728739484342333489594372),(806,1787965337157812228),(807,8560307153885360521301),(808,1751958533056086060),(809,1823994134176776196),(810,57177356402696),(812,945855437886095507),(820,9408884439714182586569),(821,135252212498579),(823,5704687666),(824,727940178971584252433408524311),(826,32039854985043498058162180),(827,3837314620635906121735),(829,3219749),(830,3252517),(831,77077581330114941900103842),(832,59380607868976),(838,3350823),(839,1769972931565568044),(840,8121049129),(841,1783483730447679532),(842,14352044320389790793794),(843,1819512527466643500),(844,1842030525603495980),(846,14942340130748496445506),(847,122060220809399),(848,572025877991931983),(850,3252549),(851,3318085),(853,105015844151461),(856,1148522920622260386),(860,1139514621721690274),(862,99515802632276),(863,17114833145),(865,32989308690452),(866,68726725247029),(870,17614096554155175573891340048665821190),(871,5704704053),(874,756685010740740136),(875,900800198816596040),(877,37480722203628425615786028),(881,1134987379439861884),(883,963850593599782998),(884,819735405523927094),(886,80273342496864),(887,810728206269186100),(888,16712122537),(889,572025877991907383),(893,8560239617486827618436),(894,122060220833975),(901,68726724927508),(905,1823994136525709318),(907,15053034108739421585474),(909,1121522765482492051),(911,9076622340864987152546),(914,2150098844208105591415721020260358),(915,68725181653069),(917,16913244367),(919,8388976672),(921,77078319285482021289967806),(923,77077212336688322021834894),(925,1139548151658323985),(929,123314344747336099095494722),(931,1837535725022232626),(938,1117012568181407864),(945,59380607877161),(958,140200014946470),(975,391843407506776071),(977,99517144924307),(979,1148518522240204962),(982,1148555359906676919),(983,959359089606967336),(984,77077839584549018143350918),(985,77078356174451172697350306),(986,72241804224151582947000466),(988,1116972980930379896),(990,1035926878865449012),(991,77078245480481431733387424),(992,4161011729),(998,1035926878462746676),(1013,69827176546359),(1019,77380587633858430155210914),(1024,3136216737647807332357),(1031,486445939729866797),(1037,463922444504809545),(1038,2150158272886847717547753259286534),(1039,1035927977974374454),(1040,69827377741886),(1041,15503646892),(1043,544996035299770441),(1044,1148536116574019785),(1047,1071984270166614182),(1049,7933032307332180639879),(1050,6510329929),(1052,34088551882774),(1055,8523309088),(1056,10737590281),(1057,1148557009912430812),(1059,120960574963893),(1060,140754200109225),(1061,572025878663045173),(1062,311992929939422362203222278210),(1065,140204713124072),(1066,17114521810),(1067,17114521813),(1068,968391029953642548),(1069,544996034964226096),(1070,17114259622),(1071,17114259634),(1072,1062973770363863209),(1073,4058752127206357917734),(1074,74357498236005668642955430),(1075,4058752127208774099017),(1076,7933005284632488460420),(1079,122060220735623),(1081,77078245444448234050519202),(1082,135802303979668),(1083,3173137230899041058820),(1084,626473224678572532830096982048),(1085,136905774579798),(1086,959359089606295592),(1087,756686656652083240),(1089,17114521798),(1091,16712007863),(1092,262470492037476332793191841836),(1093,17181909207),(1094,17181909175),(1095,117110606307475),(1096,131404391702703),(1097,120960709206164),(1098,140200484724914),(1100,12818186272),(1102,1044947826982305928),(1104,1108003719927636103),(1105,563000534983155748),(1108,999912929481719953),(1109,69825297104943),(1110,14161469606),(1111,1035927981732978822),(1113,4021858626415561875526),(1114,118209782366374),(1117,69827377766453),(1118,117112082866324),(1119,59380607877137),(1120,4161085472),(1121,69822679687200),(1122,10805018672),(1123,69827377725500),(1125,69822679744544),(1126,69822679760934),(1128,32989040255012),(1129,68723033915428),(1130,6510051345),(1132,563000534983155732),(1135,53332622778400),(1136,572010484829069344),(1137,69825498636361),(1138,743151116342337574),(1139,887266306565939270),(1140,9999654962),(1141,4685936918815998140457),(1142,3557163040),(1143,34088551882790),(1144,9445881522749001547998),(1145,88517196365904),(1147,129757943185477),(1149,140204444147890),(1150,77078245480485829779751074),(1151,77380587633858424718819408),(1152,896324634722041929),(1153,127558517030949),(1154,105007051849766),(1155,68725986951200),(1157,127006747828393),(1158,127558517031021),(1159,572010484829167686),(1160,1139538264241840329),(1161,1139538264241840292),(1162,9335160511064274591891),(1163,8389484597),(1165,6510256208),(1166,1139534964834541732),(1167,81919790981188),(1168,130306959974522),(1170,9224412492627606724791),(1171,69825498415159),(1172,9335169515514951745656),(1174,69827377856604),(1175,69822679785510),(1176,103366241099924),(1177,9335160511064878760114),(1178,1134975281657454645),(1179,1121506821422514309),(1180,69822679752751),(1181,554003234286264358),(1183,4026867744),(1184,53332488560672),(1185,68723637919776),(1186,68723033899040),(1187,68723033841696),(1188,1148555905367113890),(1189,57177356419080),(1190,40134926188552),(1192,30240126844950),(1193,8389607469),(1195,6510329873),(1196,69822679785513),(1197,10847144917140509089798),(1198,103366375415972),(1199,9297974257600833749046),(1201,114912791199879),(1202,139653480374441),(1203,32989040254996),(1204,68723168157716),(1205,468427692459999300),(1207,68725651431484),(1208,563000536661000252),(1210,11275468849),(1211,110512193208336),(1212,53332018855968),(1213,99517749108884),(1214,109960827248721),(1215,1139548159443697837),(1217,53332153114644),(1218,69825901174801),(1219,436895898602676292),(1220,53332018872340),(1221,53332622876704),(1222,122602056810528),(1223,1148553160883396798),(1224,47834460635158),(1225,9445881522749001547966),(1226,860289795288826018),(1227,140204713124041),(1228,1044959372659425413),(1229,572010485164728352),(1230,117110136520868),(1231,12819341344),(1232,120960574963913),(1233,9371909852130196578344),(1234,9224480046622218576019),(1236,54432000286740),(1237,8389304373),(1240,1187976),(1241,1646737),(1242,1310741),(1243,9371666646757148000272),(1244,100617461989524),(1248,136901949841589),(1250,120960709206217),(1251,53332488618001),(1252,53332488224785),(1253,99517748904069),(1254,16912982191),(1255,11073396756),(1256,12013183029),(1258,118211795779732),(1259,69827377668149),(1260,68725315903508),(1261,68725315903541),(1262,17181909193),(1263,16712122569),(1264,495453140528291910),(1265,68725181661237),(1267,69827176489054),(1269,32038674249289998237212676),(1270,135254360244371),(1271,118210789040275),(1272,262463237929061735117369688068),(1273,17181909223),(1275,1212561),(1276,314470321470415540720478142508),(1277,468430991665971238),(1278,311992929976338370547801489474),(1279,572014334193483838),(1281,4058752127206894788649),(1282,4685941425713019543593),(1283,11208491143),(1284,1144051210187161672),(1285,69827377872990),(1286,1049455825259896980),(1287,609136323133165828765366542398),(1288,1310853),(1289,7859258844035449143429),(1290,2040039),(1291,47832447107091),(1293,69827377668156),(1294,609133602644441471967937970214),(1295,1035937873579024425),(1297,1035944471051493460),(1298,824228557777330270),(1299,9076843046387410083975),(1300,117112082825397),(1301,69827377815646),(1302,124807187701924),(1303,1613957),(1305,124806717800596),(1307,118211795779765),(1309,127005875388551),(1310,463918595878494230),(1311,4058752127208035786790),(1312,572013784035156023),(1314,135252212621487),(1315,572014334193565744),(1316,12282404997),(1317,127006345191605),(1319,8560329696077853819015),(1320,12282282047),(1321,74357498236005667501957255),(1322,572023680378134576),(1323,9408965512753543241791),(1324,4464575966839121977352),(1325,122060220588198),(1329,959382179284066437),(1330,69827377872958),(1331,138550679412790),(1332,138553900974141),(1333,138551887462461),(1334,17114259637),(1335,633902378359595182180152098990),(1338,468427692459982856),(1339,135252212621460),(1340,727939572995847766944275300358),(1341,9445881522749001416894),(1342,69825498669118),(1344,262463237818372264576912883718),(1345,495449290224042025),(1347,9445881522749001294014),(1348,53332421550148),(1349,69825498669088),(1351,53332018798624),(1352,222108462850094),(1353,6510256201),(1354,29140078297108),(1355,3837386691973973729321),(1356,7674777890300112208007),(1358,1117010918779699320),(1361,77380587633858429484122274),(1362,7181500496),(1364,8389484636),(1365,69823015346224),(1366,14430101702),(1367,9408965508355497582782),(1368,69827176046639),(1369,4612109407376003186714),(1371,140202699489376),(1373,1747425245675167748),(1374,1139542110049312935),(1375,68725651120160),(1376,468430992672219143),(1377,3837386691975651647561),(1378,118209782030471),(1379,99516540919941),(1381,69825297080375),(1382,468414496172703761),(1386,1004420926618452022),(1387,887312492832915590),(1388,1035920281392980070),(1389,12148015251),(1390,119861063303365),(1391,14430027871),(1392,14429184071),(1393,9408947493956987895931),(1394,69826370846779),(1395,127008023134406),(1396,1135026967160701076),(1402,8560329651540653170743),(1408,14899929159),(1409,307042379040141845761037533250),(1410,68725987065888),(1411,8389607516),(1412,8389607521),(1413,122408425186410819356295234),(1414,119688342092277903713206338),(1415,122060220457095),(1416,1004420928631717972),(1417,1004420927826411592),(1419,1040453574143000708),(1421,138000857333908),(1422,9297978721614351212598),(1423,122060220211335),(1424,127008492937417),(1425,609136625549358428175966994566),(1426,1044949476249747589),(1427,8486470663837037428870),(1428,468430991934283783),(1429,77380661420849021262217422),(1432,3837359659931050475552),(1433,810740300024455220),(1435,56628540227631),(1437,140202431144134),(1438,42374132388109497791028127430919815206),(1439,68727664902197),(1440,1076488417469587590),(1441,6510329941),(1443,66527366406229),(1444,110513066606725),(1447,1107986125593673863),(1448,87970863521925),(1449,9298064316948259307644),(1450,7785431311700773118084),(1451,9076834030390317572230),(1453,1187975),(1454,16711753911),(1455,69825901346878),(1456,118210989973599),(1457,1044962119425335471),(1458,76775866388575340004229286),(1460,3837386689776091471910),(1461,453117490250211826354417614911),(1463,9335047913926496256052),(1464,135254360367302),(1465,120960574890132),(1467,16712057063),(1468,120960709206212),(1469,1148557009912316094),(1470,563003285842878496),(1471,52232909922324),(1472,6510313545),(1474,463901001544704022),(1475,68725986992195),(1476,2576128491667288936085707345477676),(1477,140754200477897),(1478,13490266260),(1480,140202632470741),(1481,1022438075987951764),(1483,69825498636373),(1484,1040435979809603750),(1485,136905774383158),(1486,9408911461862038323398),(1489,5704802357),(1490,3557179412),(1491,3691421716),(1493,936859236700815493),(1494,2576128490155799620174094440783916),(1495,6510051376),(1496,6510067772),(1497,77380661434359820144066734),(1498,8389402686),(1501,468400752277233669),(1502,135254360342735),(1503,136904097587410),(1504,13490094225),(1505,9408843893572164190248),(1506,11342610577),(1508,127008023060627),(1510,117112082899092),(1511,572013781216305193),(1512,572016533216559145),(1514,69822679785494),(1515,60480119447569),(1516,69827176489015),(1517,16712007895),(1518,136904097587413),(1519,563003285440069692),(1521,69827377815607),(1522,16711606441),(1523,105016045502636),(1525,572025878663061559),(1526,138554371571901),(1527,140204444295337),(1529,135254830178519),(1530,117110136324243),(1531,572010484292018208),(1532,60480119504937),(1533,17114800329),(1534,121502545084448),(1535,17114800360),(1537,12684083232),(1538,6509994025),(1539,2150175606465544500002193808932908),(1540,1017926228882333860),(1543,563000534513369133),(1544,16040902799),(1545,391858251249369095),(1547,9933299848),(1548,1121523864859746468),(1550,1121496371297116214),(1551,1787970838340345860),(1552,252559716987521837668862312452),(1554,121504558719036),(1555,29140078370836),(1556,116010624778388),(1558,1139538264241643693),(1559,118211795820692),(1560,860244157368016937),(1562,9298059812248247607377),(1563,1319590975911280644),(1564,163426221028544491710826299398),(1565,495453140125556784),(1566,119860593524832),(1567,1819512527265275936),(1568,53331481927712),(1569,8389402718),(1571,122060220588179),(1572,122406875511274444941312006),(1574,67103316016415099577221252),(1575,572024230133956687),(1576,423386199232208969),(1578,12685050031),(1579,119687567288493311217205314),(1582,486445939729702929),(1584,120960574890117),(1586,9076870068535266394151),(1587,130857387352233),(1588,563003285440184340),(1589,963883583378350217),(1590,891803995416363143),(1592,14295670944),(1593,9076870068535266394247),(1597,16711868617),(1598,8191322703127045267494),(1601,243207025469734916),(1604,1139534963693428900),(1605,495453140125351953),(1607,9445881521099197178046),(1614,69825498374192),(1615,572008833883758630),(1616,12818587696),(1621,68723637919792),(1622,1842030525804879918),(1623,4685936917166730846270),(1624,1384593),(1627,1044949476249747601),(1628,1319612968828518444),(1629,68726725238869),(1630,1148522370866495654),(1632,1004372540053184550),(1633,1035941177416278183),(1637,69827377856572),(1641,4161241129),(1644,68725584339012),(1645,69827176308815),(1646,3837359658831538552840),(1647,8523726907),(1649,130857387614409),(1651,1639378441399312428),(1654,8389115949),(1655,495453138984509485),(1656,60480119504941),(1659,436895898468458528),(1660,6510190624),(1661,262474118076930293647676858374),(1662,12818284576),(1663,563017031013433421),(1664,468426593351049284),(1665,1819524075560099884),(1666,752161617890566214),(1667,7010586967221558108230),(1669,995365343147515977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610982 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e431d899f0c31 0x17cc26b84d9094e 0x18ec23c898c8c4b 0xbfc15382cf08c6) (w 0x1834312858f0602 0x1e0c3bb85f30b9e 0x1dfc163856b0bfe 0x1ddc09985fd05be)) (q (w 0x27144148b6e8b1f 0xb7c3bf82c7083e 0xfe42e3460d8bfa 0x117c099898b09b2) (w 0xb1c222877b0eda 0x18343b9858f06ca 0xb7c3bf86150ef2 0x171e23c80af0bfa))) (q (q (w 0x173c09981211315 0x1dfc163860d0ee6 0x18ea314c5fd05be 0x262c0fb84a717ce) (w 0x103430c83c90266 0xb1c2e785610646 0x1dfc30687730be6 0xfc20fbc5fd05be)) (q (w 0x1c6430d827309c6 0x2bc2f9873b0dee 0x1dfc1638629084a 0x1321f8c5fd05be) (w 0x6a40d18031019a 0x52c4c4842f0466 0x218427684790e9e 0xfc42b0832303ee)))) (q (q (q (w 0xd9431484130b7a 0x17cc39d86f70ee6 0x2b2026c0af0c1a 0xf1c2c38213096e) (w 0x304437b83650726 0x15a2056c3770c2a 0x186c271837900fa 0x109c2178315015a)) (q (w 0xddc2e386290826 0x1dcc163871908f2 0x18342f9873b0dee 0x2bc2fe82df0efe) (w 0xd9425b407d809a 0x2b605785f30e76 0xfe409683130db5 0x2fe4058859707fe))) (q (q (w 0x117c3a782130466 0xd2c271853f0b0e 0x1c643b6837906fe 0x17cc39d86f70b1e) (w 0x18540268c11015e 0xb7c3bf82c7015a 0x10bc18a813d0bfa 0x13ea056c60d0ee6)) (q (w 0x104c2d38453066a 0x4f424580ac827b 0xb1c2e7858f0c36 0x18543bc860d0ee6) (w 0x2bc2fe82df0efe 0x161c62a8618815b 0x1f405683930ac2 0x1ddc30a85f3009a))))) (q (q (q (q (w 0x14c410c8512809b 0x16242e9835109be 0x1d41bc407d8b0a 0x1de42a2874e815b) (w 0x1bdc65b85310a7e 0x1dfc1638adf12ae 0x1e0c2c785fd05be 0x133c4f3413d809a)) (q (w 0x8fc17a859d0b42 0x1de43b989ff09f6 0xcd41a583510c12 0xb1c222877b0eda) (w 0x1e0c2c780af06ca 0x17f416f877f009a 0x9cc2fa88fe83ef 0xddc37b840b081a))) (q (q (w 0x2b7c09e895707e6 0x1dfc2c780af058e 0x1342fe82df0c82 0x2d52026c77703ee) (w 0xc5c4c340af8102 0xdd40278348827b 0xfd426841f786de 0xd74573423f8962)) (q (w 0xd262eb866a85eb 0x13421bac0e314c5 0x135a1bbca0b0b16 0x14dc3bb43c78262) (w 0xcd4473843a87e3 0x237c26c8adf08f2 0x3cc20f81330802 0xfc43c0804d0ee2)))) (q (q (q (w 0x191426640f38eee 0x17f431f888d0ed6 0x216430e8bdd094e 0x3ce079877f05be) (w 0x10040f683851605 0x29f43bc876d0f7a 0x1fdc10e88f087ff 0x153a10ec5f30c6a)) (q (w 0x15b417c440d85ae 0xcca266c2d7096f 0x265201fc03f0786 0x1b3214ec29d03d6) (w 0x13821e1c41b083a 0xf2220dc9530b4a 0x3414146403d807a 0x115c22a85c1066a))) (q (q (w 0x17541ae8a52851b 0xf26212893286bb 0x59c00c832f0285 0x59c19784ec8287) (w 0x107624e8618865f 0x30222a2c94b0eb5 0x93c51d456982c6 0x161452480868b0b)) (q (w 0x161e2ea8a768b0b 0x9624b82bf0049 0x16162c380db0b09 0x161e3ac80390eb5) (w 0x24fa2c4c1631911 0x14ac3e7458b857e 0x1dd22c7c0770eca 0x2aca2e3c7730002)))))) (q (q (q (q (q (w 0x2cfa240c4170902 0x5f615c85e702fa 0xe6e06e80e30735 0x1882304c2550d55) (w 0xc9404984e7078a 0x7fc1d688888c1b 0xacc18082fd0c0e 0x27c4ad4615957e)) (q (w 0x3104444409f868e 0x94c0434347907e 0x186e137816704d2 0x22ca314c36108b1) (w 0x18de173892d075a 0x10f2322c51b15b1 0xc178443d897a 0xa6629f829885e3))) (q (q (w 0x152a008c4c70021 0xd5c0c8454b8a8e 0x15602a809e8323 0x93204fc0030455) (w 0x148c501422b8532 0x10265548408849b 0x5121c5c5910715 0x2aa430a414580ae)) (q (w 0x87e0ce821e8c2b 0x191e3e885211009 0x1d9a06cc0d90c15 0x146c402460b8a52) (w 0x10b430f86c48caf 0x282a216c2b9062a 0xc35844f389e6 0x196e00c80868c3f)))) (q (q (q (w 0x137c485815f071d 0x1e242c28770871f 0x1d442c2874e8cbb 0x1ba232ec65d0a5a) (w 0xc3e187831106ce 0xd9e2f484610c09 0x13aa32fc3fb19ed 0x2192330c5310652)) (q (w 0x198e2e984df0a62 0x199601c80090fb1 0x231a333c5d70f21 0x282a339c10f0222) (w 0x1d62341c3d1079e 0x1402343c7670012 0x2012344c2030416 0x8c4465468b93e6))) (q (q (w 0x1a8e58f8c4c8d37 0x133628f81750999 0x182c57a89650f31 0x428c87fb0cae) (w 0x1fea355c819102a 0x260c3fd46af972e 0x36c37146b38192 0x4f400346b781c2)) (q (w 0xe244c884f500aa 0x420a80e9142e 0x1565a187fa800f 0xc141d4c3a90ce9) (w 0x262421789c701a6 0x3ac5e2870f0916 0x1c25486b3082a 0x12b440687bb033a))))) (q (q (q (q (w 0xea2003c0550ff6 0x10bc4e380d306d2 0x2f14387848b1312 0x1acc0008415101a) (w 0x264402a84ad0952 0x195a003c7fb000e 0x40038799073e 0x430586ab102a)) (q (w 0x147c1f74007902a 0x26202ac767000e 0x5b44664099966e 0x1545fc876682db) (w 0x1f442008b770ad6 0x1fec00388050a6a 0xe7e0408b5286d3 0x17842e286af1031))) (q (q (w 0x1f421d4c0070a76 0x5d402a83a916d2 0x206202ac76706d2 0x1fec02a84af17f6) (w 0x26c43874055800e 0x1f444a6806500d6 0x1d9c1b4817500aa 0x17e425f863480ab)) (q (w 0x15442f879886d3 0x20142aa87d08753 0x93c49a878087df 0x1e6435788190752) (w 0x1474345405580aa 0xe3a1d4c8490fa2 0x147440284df0a5e 0x18fa1c7c5190fa2)))) (q (q (q (w 0xb7c215838f17de 0x15449a8001000e 0x41d48006871f 0x18fa003c38f00aa) (w 0x123c1a640558b8a 0x237c26c84ad0952 0x1fec4af81330802 0x2e343dd880d0fa2)) (q (w 0xa844e681d8871f 0x94c32c888f12f6 0x29426c43a98846 0x1c3c61a82310522) (w 0x4cc3b386e300e2 0x1943a4838f0752 0x174c25e845c814b 0xb3c5d8438f884a))) (q (q (w 0x3dc006839e8753 0xdc614400d81ca 0x3405280e506ea 0x2963fd80e501ee) (w 0x3dc0068a2f0d45 0x11b43958a370e92 0x464072841f15d2 0x32ba006c0a50fde)) (q (w 0x29619e84af16d6 0xc1206fc13701bd 0x10d421884170832 0x105e12788b486eb) (w 0x12c424a81d7068d 0x1f821a3cb430266 0x129c1e344198916 0xe7c58f870f186a))))))) (q (q (q (q (q (q (w 0x3d407c86b700e2 0x1c3f78adb0ff6 0x27221cfc00d0fc2 0x4dc3fd870f0916) (w 0x343f0839f025a 0x134c08488c6801b 0xe7e257847d08d6 0xf1e2b8817109f9)) (q (w 0x11ae24480f30ee5 0xb7a23ec3bb09dd 0x1ddc4a0877708d6 0x1ddc0998c7b0ee2) (w 0x12fe099890688d7 0xb7a27ac5a9152d 0x1ddc2008777097e 0x266c5fd87828a5f))) (q (q (w 0x1244099846b0eea 0x14bc3b8877705be 0x11ae1fa84d685bf 0x1dcc2f382bf0aa1) (w 0x2a2a297c7770f06 0x1343b883470266 0x1db43bd852f0f02 0xd1e3bb87830ee6)) (q (w 0xcc43b88d0b0881 0x64c37780c701c6 0x269414382830b82 0x17544108217059e) (w 0x1e0c3bb8775095e 0x1dfc07982c70f02 0x31e1a384df05be 0x31e06389650e9d)))) (q (q (q (w 0x19fc299815b066d 0x85e06387190a66 0xcde56e8c0904e5 0xd1e0ec89491249) (w 0xb1c599860d0b8d 0x85c29882df0efe 0x1a4641452f89be 0x19dc1e18371089e)) (q (w 0x18843778315016a 0xd7c1c983cb067e 0x2e7428783350326 0x31c2ea876d0ef6) (w 0x19742e384df0e9e 0x1dc4163821704e2 0xcfe16f877f0eea 0x14242198643191d))) (q (q (w 0xb7c3bf833f058e 0x239219fc52f018e 0xd1c2fc83370466 0x1d3c3778423134a) (w 0x85c138865d0b8e 0x1dfc2978719018e 0x64c0c7816b05be 0x137c2ea833f0a2e)) (q (w 0x25240b2833686bf 0x190a19bc7190bf2 0xd7c19b8c8f058e 0x175419f8517031e) (w 0x1dfc297865d0b8e 0x137c16f821704e2 0x11e40a44337818e 0x17944a4844102ca))))) (q (q (q (q (w 0xcc4263863b0b72 0x30dc0aa41498e32 0x68c0d3806900ce 0x108c1a381db0466) (w 0xe6c0a486ef016a 0x5ac0c78193066e 0x1db438c833f0a2e 0x1e043a780c70baa)) (q (w 0x171c3b884df058e 0x9c43bf852f0cba 0x1dda05ac2df042e 0x85c3a782331506) (w 0x14bc3b880b50ad6 0x137c1a8810a816b 0x1dc402683290a62 0x26c09c863a8217))) (q (q (w 0x10045fc856b098a 0x31c085852d0baa 0x1dfc10b874f016a 0x2c5a085c77705be) (w 0x131405a810b0e32 0x31c17580b5018e 0x1dfc28d8d06816b 0x2d43de877905be)) (q (w 0x1ddc2538b42818f 0x146c22a85c68217 0x1dfc05a87790856 0x31a085c10b05be) (w 0x42c19a89ff059e 0x2d43bc877f0a36 0x2f5c37b40c785be 0x8943d681370ad6)))) (q (q (q (w 0x190c02685f30ee2 0x1e0c17584c50136 0x1dfc28d85c7018e 0x10ac05a877905be) (w 0xb1c29b87808137 0x1dfc04d877301e6 0x185426c409b85be 0x31e24882bf016b)) (q (w 0x140204dc09b0eed 0x1802085c1fd0402 0x4e624684d1075a 0x9fa0a4c4750d3d) (w 0x3cc16341558996 0x43e0878434831f 0x1892100c2d50ca1 0x1d8c2b585570266))) (q (q (w 0x1343b884011876 0xc7210bc5cf0466 0xc765bf827f8062 0x85c19bc4a30f01) (w 0xb7c3bf87770f06 0xe1453e81fa842f 0x1db43bd821705ae 0x2ccc3b985c70ed6)) (q (w 0x1dfc04d874f0eee 0x63c3bf421785be 0xfc43c0418f85be 0x16620c7c217031e) (w 0x1ddc02687810532 0x85e0c780f30eea 0x2084075827509b9 0x243c279844d0d42)))))) (q (q (q (q (q (w 0x1dac0008415095e 0x1dcc2f383650136 0x1343c08777042e 0x2224084848081d7) (w 0x208426883d105ba 0x134c09c8acb1416 0x24b40f3876d0ef6 0x1dac2f385510912)) (q (w 0xec408741098136 0x1db43bd8bad0806 0x1544244892d03ce 0x12ac04d876b0bce) (w 0x2992084c1090962 0x3ac3ba81090bfe 0x1343c082170ee6 0x319414940eb8eee))) (q (q (w 0x18e42e984df0a66 0x29942b587bd0aea 0x1db42f38605125a 0x3ac3b8823f031e) (w 0x26c3b5877714fa 0x143448084e68213 0x15ac3de85d309be 0x189c2d1813c821f)) (q (w 0x1db40878b03042f 0x100453e80f30ee6 0x1ef410b83fe821f 0x63c09d810f0a66) (w 0x1dc4079823f0ee6 0x1ddc16f877f01d6 0xf2210bc5570212 0x5ac139827b0482)))) (q (q (q (w 0x1434287856106ae 0x174c26f8533021e 0x1004413856b0f7a 0x4243c082170276) (w 0x8fc0c7809b0ed6 0xb7c3bf80eb0ee2 0xb5c3b541098eee 0x1dcc24581090136)) (q (w 0x332a084c77701e6 0x4e431c8bad101e 0xe7c16d82dd07ba 0x1dec09d84011042) (w 0x179c25787710eda 0xb7c3bf809b0ed6 0xb7c3bf82c70f02 0x1ddc07581090eea))) (q (q (w 0xfe425684d08137 0xb1c3c084910eee 0x1ddc16f877f088a 0x310c25480c681d7) (w 0xb1c3c0876d0266 0x1ddc16f877f088a 0x5ac33140eb81d6 0x1f345e480d88213)) (q (w 0x63c16f877f0276 0x3ac3ba809b0f06 0x1dc402683368137 0x122c04d84d90802) (w 0x1dd407987730eee 0x13616f877f01d6 0x13602681330eed 0x26e2918b011409))))) (q (q (q (q (w 0x1b9a06cc2bf0391 0x2b1c5ad80f501b6 0x134c09681310e06 0x272075c7e50916) (w 0x2a41de840f07c2 0x27604a80710162 0x2672079c5850099 0x1c3f0410f849e)) (q (w 0x24e410641398fde 0x173c25d8bf28277 0x2b6c08d8086831f 0xf3c26c41c99692) (w 0x85e56b89d4841b 0x9ce030805906f1 0x13202cc0590505 0x39c02642759356))) (q (q (w 0x332c0f2826481cf 0xddc49642938582 0x19943f342998922 0xb1e2fb87e48583) (w 0x103a16dc42d12e1 0x169459f42df87c6 0xcfe01c87e4866f 0xb7a1afcb0b0bd9)) (q (w 0x1c9c44442df877a 0x31e1b380c686e3 0x12341bbc5590c0d 0xae416d88d8873f) (w 0x1440a242db8912 0x2f544978263028b 0x9ea131c24305ae 0x516121827d028a)))) (q (q (q (w 0x1c1213ec33f0fad 0x90c0a8433f97ae 0x85e10b804c82a3 0x293a1dec401097d) (w 0x1e7c4f843c3944e 0x90c138800502a2 0xf7631e821c87a3 0xd561aa8a2706f5)) (q (w 0x1d9a1adc01906b5 0x7c32d43f1857e 0x7c1ad40238046 0x185c2368022803f) (w 0xd6e2f9863d0a2a 0xffe24d849d0045 0xc9c463811104c1 0x176a193c2bf0486))) (q (q (w 0xeae2cb859f0756 0x1782100c2d10401 0xc9429d843f0b66 0x3244b4887e885b) (w 0x1d645ae8751085a 0xe44ec80068867 0x109425e8476887f 0x113e558859c889b)) (q (w 0x2f7223acc710099 0xd4c05642e585ca 0x2ba421d87af0772 0x1da2056c321083e) (w 0xc863b48b91098a 0x168c0658c131871 0xb0c607860512ce 0x1d9a23bc4910486)))))))) (q (q (q (q (q (q (q (w 0x131c5e144818922 0x128e26388a88937 0x20ca263c34b1559 0xfb459044dd8696) (w 0x2a4203ecce300fa 0x42e5d882ff0216 0x1364246869d0121 0x24e19280928123)) (q (w 0x107c50989ed0da9 0x13ce2e78b70891b 0x123401a86310719 0x27544f688a10daa) (w 0x30ba01ac41f08a6 0x114c23680350872 0x2d7a01ac9c5083e 0x14c3af8455094e))) (q (q (w 0x1da401a85d70ba6 0x286a01ac34b09e6 0x1d5a21cc5fd07e2 0x18fc44544338866) (w 0x18459344538c3a 0x123634f8a5b08aa 0x2bc07b80e104e9 0x9d638a83610daa)) (q (w 0x116c5ad897d097d 0x131422a8a1504ea 0x114c3b48855084e 0x9d63b387590726) (w 0x4cc3ab840109a9 0x2f7405684a70922 0x2b63b38275072e 0x4cc18089f712e9)))) (q (q (q (w 0x9d63b3887d057e 0xd8615c849111b1 0x193447d83a30ea1 0x1d843a984d318ae) (w 0x266c3b48a150ebe 0x104c24880cb01a2 0xe9c0648503179a 0x9d4099875b06c2)) (q (w 0x1da213ac0ad0ece 0x1d9c244899b17f6 0x2b43ad82750eb2 0x24408f43938266) (w 0x1d444fb84010dea 0x134c3b484ad14da 0x1d5c19e890f16fa 0x1d843a9804d0726))) (q (q (w 0x1d9c2448a150ebe 0x2b43ad82750eb2 0x1d643b389ab0266 0x260c3ad409184ea) (w 0xae446c43938192 0x1d641c98090872f 0x21fa048c0ad04ea 0x3243b3812b06c2)) (q (w 0x2ef425e838c815b 0x4ae3ac841f08ae 0x9d621e84c70719 0x63c1c684c106b1) (w 0x36c36a84390ed2 0x12241cb804d01c2 0x2b43ad85c90256 0x2b606480910ece))))) (q (q (q (q (w 0x1bd2095c13716a1 0xd6436a812b03c6 0x10f41c6871b0986 0x2b43b38489142a) (w 0x9d43ac87570122 0x130c1c6412b8122 0x2445ee846d04eb 0x246056812b1126)) (q (w 0x532056c2530099 0xbf418081ff152a 0xb3c4e080528257 0x206c219414d9762) (w 0x1d7c4d586050b46 0x12041f8875b142a 0x315a0ffc7670122 0x3442ac81530cfa))) (q (q (w 0x7fc46c88a30d8a 0x1d6c3b087530e5e 0x244240813307e2 0x12b41a641ff8ece) (w 0x1d441bb84d30952 0x1d843a9814d14da 0xfc40ff804d0eb6 0x1d9c04884810266)) (q (w 0x7fe1758368829b 0x1f6a129c575089d 0x1321acc80d0012 0x99c026415782ae) (w 0x9ae135804c84cf 0x132145c28b0099 0x394026426984d2 0x9b6136804c81cb)))) (q (q (q (w 0x132137c26f0099 0x38402640db81b6 0x5760ae804c81c3 0xb2a127c24f0099) (w 0x94402642cb84ba 0x57e0af804c84a3 0x1320b1c1630099 0xb24026416782ce)) (q (w 0xdde423804c8593 0x1321c9c95d0099 0x29b4026441394ee 0x10e6514804c8867) (w 0x13221eca370099 0x25ec02641e983d2 0x114e35c804c889f 0x13222dca450099))) (q (q (w 0x28b402644819396 0x13ce519804c89ab 0x132280c7a30099 0x1ecc0264503957a) (w 0xa5614a804c8a13 0x132297c9310099 0x2fd402645358d7a 0x166612e86fa8b0b)) (q (w 0x1322e3c9b90099 0x166c02641198232 0x17b660c804c8b37 0x1322fbcac70099) (w 0x97462a45ff9492 0x182e3be804c8c0f 0x132306ca4b0099 0x21d4026417382e6)))))) (q (q (q (q (q (w 0xbc6178804c8c2b 0x1322d6c5ad0099 0xa8c02641c18382 0x1886616804c8547) (w 0x132312c25d17cd 0x974046411d823a 0x18c6551804c811b 0x5a213cc2790099)) (q (w 0x223c026416984ba 0xcbe197804c8c73 0x1322b4c5690099 0x97401e41438286) (w 0x186e30d804c807b 0x1322c4c5890099 0x340264417882e 0x193658d804c801b))) (q (q (w 0x13232bcc290099 0x724026410f821e 0x3ae075804c8393 0x24a026c1d50099) (w 0x28543ec409384ba 0x1d402641d58fbe 0x198212ec0f501f2 0x2004132465989be)) (q (w 0x32b438b465b81ae 0x73e2e681ce8cbb 0x11de138800508ed 0x19860ea80390fcd) (w 0x170e2fd82510b85 0x2fa2fdc25103b1 0x2e0205fc55b1972 0x5a4276466588f2)))) (q (q (q (w 0x10ec22185bd01c6 0x2ec40eb8d0282d3 0x3d2221c1330d3a 0x1a33ac11b0a6a) (w 0x16d413540078072 0x14b42ec821e8cff 0x178c115863e8d17 0x187446681750eb6)) (q (w 0x1a8629d8a150fce 0x21ec1ed893f0eb5 0x1f5412181330d42 0x1ac29481a887b7) (w 0x9e42f046a18f8a 0x9e607286150fda 0x9bc0a582350d41 0x37c381461581ca))) (q (q (w 0x1b9c45e82790c2a 0x9a431c81670b82 0x177a13cc0e504de 0x2f8c3f346158cfe) (w 0x185231cc7ed142a 0x3942ef85e3061a 0x185637887ec861b 0x18520e5c2010395)) (q (w 0x185631c87ed10f6 0x1f1231ccb810fc9 0x1f94245863905e2 0xbc630a87ef0d9e) (w 0x1c0a31cc2371875 0x15b43f286391962 0x1fbc28e86bf0fe2 0x18543f68a150fce))))) (q (q (q (q (w 0x1f142a0822a8c73 0x1fbc17887d50c72 0x1f12178c7ed0c2a 0x2f943f6461596ba) (w 0x1f12178c2f10f1a 0x8c446246399716 0x1d6c350c1370e06 0x1d6a351c2bf05e2)) (q (w 0x4dc38182f10742 0xe4c3c643a18fca 0x6a42a2814b02ea 0x1f9c18082a70eb6) (w 0xe843ad8231142a 0x28543f3852500d6 0x4b4178875b0fda 0x1fb430a81370e06))) (q (q (w 0x6a4206878c8353 0x1d6c09b87030fca 0x1fbc35f87f105e2 0x2fe20d4c7ed0d46) (w 0x18543f643a18ada 0xe8620083a0881b 0x1f9450a87e7081a 0x10363f682f10eb6)) (q (w 0x18f42e582eb1325 0x217410c862c8a8b 0x1fc42a28a1505d6 0x1fb2206c7ed081a) (w 0x21ec3f28a830c72 0x8cc3f687f10c7a 0x264a2a2c2f10eb6 0x1f9c2a2856b1862)))) (q (q (q (w 0x1e34178875b142a 0x1fc431e887b081a 0x1e340ba892f0fda 0x1fb450a87e7081a) (w 0x2a0a206c2f10eb6 0x14ec2f487c50bb6 0x1b1415986050762 0x1e945ef8c0f05b6)) (q (w 0x8cc15c8a150fce 0x1f9420687ef0912 0x90c3f682f10eb6 0x18561de87c48a8b) (w 0xae43f2854507b6 0xf6e3f6840d0fde 0xf6c3c68b5d0c29 0x1f943f6840d0fde))) (q (q (w 0x1fb450a87e70a3e 0x1f12178c2f10eb6 0x97617881a904ba 0x122c12e89410fc9) (w 0x1f5212ec7e50266 0x6a4178825d08ea 0x4c609889c88353 0x23ba12ecbc50e05)) (q (w 0x27aa178c2070416 0xf6e3028c0f0bd6 0xa9c07286a101e9 0x92407b427984f2) (w 0x39413c875b0b36 0x1036056826884f3 0x92408e82bf0fdd 0x1cec3f2411d8b36))))))) (q (q (q (q (q (q (w 0x4a425380ea88eb 0x11d43818137012a 0x9e43ea85f30a52 0xafc3f7804d0352) (w 0x5ac29181a281d7 0xe4c14187e70296 0x1fc416b878d0c1a 0xa9c0d482cf01d6)) (q (w 0xbfc096811a81d7 0x3da075c04d01d6 0x59c05686e700ea 0xa9c075826f04d2) (w 0x2b3438140eb8466 0x59c05686e701be 0xa9c13782690296 0x6a407587c50a5a))) (q (q (w 0x11d65ad87028237 0x1f145ad868b0e05 0x46c02681a901d6 0x1b74232837481d7) (w 0x8dc34c859f0ade 0x1c0c59b840517ae 0x1f9c15582bb16b6 0x146429982bf0092)) (q (w 0x1343c687c50482 0x135413380430192 0x57c2978173023a 0x1fa415380eb0eb6) (w 0x1f92075c2790faa 0x11d208dc3010266 0x3ac026811b046e 0x46c11b825c8237)))) (q (q (q (w 0x47446280f0823b 0x166c12480eb0236 0x1d6c075893e8237 0x52c32a40eb8236) (w 0x1f14056852d04d6 0x3c40328085047a 0x6a4096811b0eb6 0x46c5ad804c8237)) (q (w 0x4bc381404d81d6 0x3da026c0eb009a 0x2bc1bc834f0736 0x3ae00183250606) (w 0xfc426984ad018d 0x3da063c75b0eba 0xc0c00180af01ca 0x47621b80f68237))) (q (q (w 0x8f61818003015e 0x4b44b381f10601 0x32415b871f01f2 0x8f45b9803d0aca) (w 0x7c1b182730236 0xdfc1bc853101d6 0x17042d9832508a2 0x2bc20f84210b7a)) (q (w 0x86a075c3030006 0xf7c00c411b8586 0x108406080ea8033 0x1c942d483c683e3) (w 0x1fd41618c2704c2 0xd8411ec75d0fe6 0x97623f8c068493 0x20343b380a11009))))) (q (q (q (q (w 0x146429880490492 0x2dcc04983110192 0xc02b81f118c2 0xf7c00f40938606) (w 0x14fc430837b0776 0x2bc21085bd064a 0x7c607583030006 0xdec2cc89110031)) (q (w 0x5a420e40198b7a 0x16e400f83ff0776 0x5a430c42498842 0x291a08ec5b9023a) (w 0x1d94401870d046a 0x1d6c62e870282d3 0x317438642358012 0x4742ab82350eca))) (q (q (w 0x146429d82490816 0x107c19280930032 0xc07583f3015e 0x660f883030842) (w 0x16240b488fd102d 0x302049c3f30182 0x14c404982790012 0xf7c1f0837b0a32)) (q (w 0x10b400f83e30816 0x6414a80e50772 0x107c05780eb03e2 0x16cc2dc85bd0842) (w 0x6618183250006 0x2416080a10eb5 0xee455284110e56 0x4c4387409387e6)))) (q (q (q (w 0x8f43fd40a186c2 0xde41a783ff0142 0x24e02484790126 0xea050c40b1531) (w 0x49201dc37900be 0xec060846d08de 0x24c05083ff026e 0xee03a80c900ae)) (q (w 0x30202fc5310145 0x11541bc83ff08da 0x24e03a835309ba 0xee04986450075) (w 0x104407c80a70371 0xdec39583b900c2 0x28629f822b08a2 0x17c45e84390076))) (q (q (w 0xc0c043809300ea 0xc9400c89a102de 0x24c03a80a08077 0x26840b78303010e) (w 0x258a049c3250032 0x5bc181808707be 0x28600c89a10772 0x1fe41ff811b1029)) (q (w 0x74439b40a38eca 0x17cc03187ad032e 0xf8c1f28169102e 0xe7420583e10e56) (w 0xdec28c853b0146 0x17c21c83f30142 0xc0c043803b00ea 0xc9400c89a102de)))))) (q (q (q (q (q (w 0x3241b0405f8126 0xd3c3fc83ff102a 0x17c1bf83790a76 0xc0c04380750076) (w 0x22f40b783250872 0x7a00cc0191342 0x112a00fc4230842 0x12b42b7834113c2)) (q (w 0x1d4c06387668077 0xa8a02fc75d0266 0x2dec16782fd056e 0x243b281330e2a) (w 0x1d5c09b867480c7 0xbf447086f5056e 0x18c0298769023e 0x1422031c1330856))) (q (q (w 0x74424e85150596 0x2dec316849b038e 0xe42c386870eca 0x1d6c17587150bfa) (w 0x1d9c248805e8127 0x1d9450a809280bf 0x1d6c2fe80390d0e 0x28612088948127)) (q (w 0x17a051c4af0531 0x2be3ae8009088a 0x9d2060cc4f1111 0x231c19040c7897a) (w 0x1d7424885fd07e2 0x1d7a075c0af0eb6 0x174c19a80530216 0x2ef4556869d0dfa)))) (q (q (q (w 0xefc12c8b31018e 0x107c21e8119062a 0x187462080eb0ece 0x1d5c3b081331516) (w 0x2bc3ad87530eba 0x2e945fb812a8217 0x46e15b81331516 0x1a7c0648bcd018d)) (q (w 0xadc17e80530236 0x1d4c3b0861d0216 0x3104057875b083e 0xc843ae87570266) (w 0x1de03b80af0eb6 0x2bc3ad803504b1 0x271403b80eb0ece 0xd603b80af0eb6))) (q (q (w 0x12f426182590245 0x172420f8457083e 0x1d7203bc0350eca 0xd43b280770122) (w 0x534049806280ef 0x1dc3ad80350eca 0x255c4bb40638eba 0x1d7c2aa87571346)) (q (w 0x1d6c01a8765142a 0x1de3b4875d00ee 0x17141ee406380c6 0x18c24e849a8123) (w 0x210c2b0849a8127 0xd43b280770126 0x5343ae406380c6 0xd43b2806300ef))))) (q (q (q (q (w 0x97c0f28596806b 0x1b0a031c2b5045e 0x2d0c3ac40938552 0x125c58340af806a) (w 0x2be057875c818f 0x2342075c2d91155 0x17c3ae410b83ba 0x27bc591405f8b0e)) (q (w 0x104200dc5d30036 0x8a41f1803708fa 0x46e1948b2506f6 0x1b541aa86130785) (w 0x14c426f801b0236 0x6e1a88ce30ba6 0x6e00d8351071d 0xbdc2ab88f717bd))) (q (q (w 0x100461d84d90b2a 0x28543ab84df0b1e 0xd43ac87670912 0xb6c079411b8ad6) (w 0x47601a87590ece 0x24b43008ae30ed1 0xc542c7896a8247 0x48c2ab812589ce)) (q (w 0xcd408e8247042a 0x129c08d850d0a1e 0x1d5c2e984df015e 0x1d9c2448a150036) (w 0x30ea08dc0350eb2 0xe9c36d81e10a4e 0x139c27480450666 0x100441340458aae)))) (q (q (q (w 0x12ac2588045023b 0x1d943ab80af0ea6 0x46c2b585fd006a 0x11650a84df0036) (w 0x155c231808d08a5 0x8742c784010b2a 0x15ac02287690afe 0x137c05784a70e2a)) (q (w 0x285400d87570ba6 0x23423140458236 0x91c0ec80f30ac6 0x87417181cf042a) (w 0x2bc25387150ed2 0x137c2878c73142a 0x143419a8124811b 0x1d5c2e9804509be))) (q (q (w 0x1d42091ca150036 0x764311813f04f6 0x17d4226811d0482 0x158c2b0838d0792) (w 0x5ac04681230aae 0x114286850f06ae 0x137c05787150236 0x1d9400d87570ba6)) (q (w 0x31b2022c75d142a 0x170c21386d500e2 0xedc197856903b2 0x155c3b48715081e) (w 0x129c38a8b1680e3 0xfc059408d815e 0x2340b3807909da 0x30ec03885570442))))))))) (q (q (q (q (q (q (q (q (w 0x1bd43ae84010b2a 0xd43ab856b17ae 0x141c3b4857f0afa 0x6c02285190a0a) (w 0x25e201fc4df0ba6 0x1d74200803f025a 0xd43ac801b0eae 0x4dc2fb8b168037)) (q (w 0xfe05784a70e2a 0x285408f82cf039d 0x6c01f86f50eba 0x1b3c3b480af094e) (w 0x6e3a880350eb2 0xd43ac85530eb9 0x6e00d803f81e6 0x1d7425584b103f5))) (q (q (w 0x6c05787530ec2 0x2e0200dc03f0ea2 0x1d4c3b086990e86 0x30ea01fc0350eb2) (w 0x15b428e803f045e 0x165201fc4b10ebe 0x11618a84db121a 0x6c057803f0eb9)) (q (w 0x1d7c2b68cde807f 0x94c233893a80e3 0x15b428e8401011b 0x15b4046411b8ebe) (w 0xfc08d875c811b 0x74a01fc01b00e2 0x5243a8407181aa 0x14c2eb828c8237)))) (q (q (q (w 0x7b416784a700a7 0x1bd2091c61d0ada 0x2ba092c0c91782 0x48e00d875f0246) (w 0x27fc35683451275 0x4ae572868f0c4e 0x4c655881fd1275 0x14a08dc1170235)) (q (w 0x129c3b0812b059e 0x14e2b6861d088a 0x152c31382cf0235 0xf3c27d85950b42) (w 0x129c029838107a6 0x33bc17740538ada 0x9fc218411b879e 0x51c35285a7085e))) (q (q (w 0x1d742b684cb161a 0x1d842ae81e110b6 0x15b408d84450ea6 0x4ae1a180350eb2) (w 0x1b6c23482d90c4d 0x4c41e78a55075a 0x15b40958053011a 0x6c3af80af0ea6)) (q (w 0x6c3228123007e 0x129c2de8bbe80a7 0x2360298765015e 0x1d942e48121015d) (w 0xdb449b412180a6 0x502091c3290a76 0x48c27584e3006e 0x2d84188832909ce))))) (q (q (q (q (w 0x2340908427084a 0x1d5c02987650a76 0x2bc2538715007e 0x1c540488076807f) (w 0x14e3b480af094e 0x4d442d8a5705fd 0x8a437a89750eba 0xf40a1407787e6)) (q (w 0x138c59586430ac2 0x1dc19485bd0696 0x109402987650e2a 0xfc3b485cf0b72) (w 0x2bc253801b0ebe 0x129c19480771756 0x16e43b485cf015e 0xfc0298765084a))) (q (q (w 0xc4201ec01b0ebe 0x1c54213803d10de 0x1da442a80af094e 0x121c426403d807e) (w 0x2e043ab405388f6 0x1d4c3b08053007a 0x1d6401f8445015e 0x1146804053806a)) (q (w 0x2442c085430672 0x6c3af84a70e2a 0x2bc1ec803f0ed2 0xf43ab805307ea) (w 0xdcc42089a8807f 0x148426c812d09f6 0x1d9c0a684890eca 0xf641e983f5007e)))) (q (q (q (w 0x2bc01a875900a6 0xf43ab801b0ebe 0x6e01a805f0eba 0x20e201ec9db000d) (w 0xbba01fc8ef00a2 0x1a541fa84d1044e 0x14640a986790ca2 0x17ac16d88a3027a)) (q (w 0xae42a885a30bd2 0x303a022c39701ae 0xae42a880450b4a 0x1d74332801a808b) (w 0x340c5d840518eae 0x1d840fd875080a7 0x262c2588a8b0ea6 0x123409980350eb2))) (q (q (w 0x262c253845506a2 0x1d6425081330b0e 0x17e028801b006a 0xcbc27680d5139d) (w 0x127c36a83c5077e 0x63c4378c470b7a 0x161c02887590d3e 0x129c01a801b0942)) (q (w 0x1d6402f87691316 0x2dfa02fc133006a 0x1d440fd8407024a 0x262c26c805f079e) (w 0x11e43a987610266 0xd43ac80510036 0xd648f826c8037 0x9b200dc01b0eb9)))))) (q (q (q (q (q (w 0x285407f40518192 0x4dc04e405f8eaa 0x2ecc303861680ef 0xb645c4408d8be6) (w 0x7b45158cff19be 0x2762f389530ada 0x1a0c2bb84b507ad 0x35e633801a815f)) (q (w 0x1e2a07fc1730035 0x124420c4121963a 0x496245878a8247 0x4ae3f180390fe1) (w 0x4c628787b10a25 0x1c0a09ec2db0fc5 0x6a09fc7010072 0xb2c1ad414182be))) (q (q (w 0x2a1c5bd81c703a2 0x18f42e28a150c5a 0x5262ec81a8828f 0x22a20a6c405117d) (w 0x6ec00d415f826e 0x14b4280801a82cf 0xacc162869682d3 0x9a2066c0cd0ca6)) (q (w 0x2b4135416f8b82 0x36c20640ad81b6 0x20432b862882e7 0x38400980f7006e) (w 0x16c0b784588027 0x1bc400d403781ee 0x5be294800080b7 0x65e3eb80190f8d)))) (q (q (q (w 0x27f20ddc0190fbd 0x181422584850932 0x13fc2b785a10b4e 0x7460ba833d049a) (w 0x10fa0f0c5230001 0x1cc00d41e58192 0x7b650a871a80e7 0x4e20f8c0190fa1)) (q (w 0x15543c841fb8032 0x8764ee87c283fb 0x3d407c8059016d 0x640bb42298f1e) (w 0x8ae00c878882ef 0x6a117c53d0035 0x2f2404341b7836e 0x130c25e8c3c846b))) (q (q (w 0x91e1d6854a847b 0x692124c1330dd9 0x171c227814b05c2 0x113c17041a5849e) (w 0x1c12126c24f00b2 0x3c403c8133025e 0x69203cc12d01c2 0x934376806502d2)) (q (w 0x104a0b4c01b0006 0x1f1c0b487f90b96 0x1c140788bc5010a 0x5a60968079025e) (w 0x9f43f289d90019 0x2d6c12441a58fae 0x4bc382816901b6 0x1fca03cc13300f2))))) (q (q (q (q (w 0x2414d416981e6 0x130401142498f1a 0x1c1ac424d8976 0x966160866084a7) (w 0x1a0ffc5d103fd 0x130459040bb8176 0x9d62e58b4e84e7 0x1a13cca150e65)) (q (w 0x28540e7428d8de6 0x2fe2a380be839f 0x2ba098c5cd0261 0x146c51240af8682) (w 0xa662ac838a852b 0x1a151c05710ed 0x8ec00d42a993ae 0x5660ac801a8477))) (q (q (w 0x6a0abc1570035 0x14cc00d42c38a82 0xb2e29f801a858b 0x6a171c5390035) (w 0x22400d40838106 0x1fe03f801a8113 0x6a03dc07b0035 0x6b400d415d82ba)) (q (w 0x60e0c1801a835b 0x6a0c2c1850035 0x63400d4187830e 0x62e0c5801a831b) (w 0x6a0adc15b0035 0x6bc00d416182c2 0x6260c4801a835f 0x6a0d9c1b30035)))) (q (q (q (w 0x6e400d41b18362 0x6e0da801a8373 0x6620cac19d0329 0x6742a14199833a) (w 0x1460a58050833b 0x234a0dac08906f5 0xd9c05a42f7866e 0x21a05ac4d9079e)) (q (w 0x2ca181c07f0692 0x1ee047823b00f6 0x73a059c189010d 0xa0a190c2ed0afe) (w 0x21a108c1830422 0x1fc03981ad0cd6 0x309c60f8692835b 0xcf44fd8a3c865f))) (q (q (w 0xce65c984ec866f 0xa2416785bf141d 0xd062ea818b0506 0x9142f883b304c1) (w 0xd0e33d868f0562 0x1fca1a2c1890505 0x131404f41098212 0x27e1198301025a)) (q (w 0xd2444a82e90331 0x1d40438bc904ae 0xd2607b80810112 0x330c141862f0bbd) (w 0x171450a869f08b2 0x2c3c0cc434b977a 0x225411782e90c5e 0x285444688870512))))))) (q (q (q (q (q (q (w 0x8bc5ed434f8b8a 0x24fc096822886a7 0x9d40434229856e 0x8a213ac5c10846) (w 0xf42114c78f05d6 0x259c27080d10196 0xadc3fa88570fca 0x51a114c2290486)) (q (w 0x51e50a87f31862 0x3944fb80410e09 0xb3c13c435987d6 0xd8630e818086b7) (w 0x4b4112c4c50449 0x26ac3fd85f3070e 0x2aba1b0c78f06c2 0x2a5c2b585a9120a))) (q (q (w 0x2ffa1b1c1751406 0xcc421e4367845e 0xb3c4e8828686db 0x26621bac5cf05fa) (w 0xde616284df02c2 0x6ac253816b18f9 0x27fa0d5c56d144a 0x1fca1bfcb5f15c2)) (q (w 0x330404d438180fa 0xe1e07084808137 0x3e21c5c1410bd9 0xe3616b8943025a) (w 0x9ba1c7c22f110d 0x28320aec0e102ba 0x221c072810f04ea 0x9d63088376821f)))) (q (q (q (w 0x21a21cbc63f0bc5 0x62c181439b884e 0xa1c10a81988607 0x8cc28f81a68333) (w 0x43e2ff810e842b 0x1bb412b81990511 0x172c50a80750102 0xe3c5d3878e8333)) (q (w 0x4dc4c28704873b 0x3241b387fd01ea 0x1f1c50a87f3073a 0xe2e117838a873b) (w 0x16b42f0439d873a 0x6921dbc22f0282 0xe741db41a58192 0x1f5c003841513c6))) (q (q (w 0x22bc0db439d873a 0x18240dc43b782ce 0x7621dcc2830512 0x1ac412a82830306) (w 0x8bc2ee43bb8f4e 0xc9413e863e877f 0xedc030837b06ce 0x22450a81b7071e)) (q (w 0x1a13ec2c30bc6 0x643fe87d7071a 0x9f404483670282 0xe3c3c78445073a) (w 0x4dc005870484fb 0x1ff43c782d701f2 0x9f44ef85c50b96 0x1e3c0ba82148017))))) (q (q (q (q (w 0x1fcc00580650332 0xfaa005c27d142a 0x1fea0ccc27d0452 0x9f41ac8229028e) (w 0x13fc2d08952828f 0x149413d809902ea 0x3a40038175067a 0x1a40d34099970a)) (q (w 0x1a427a809880d3 0x149419e81750466 0x1fd43d481470fae 0x1fcc13e800b0f8e) (w 0x7942094069942a 0x26ac034878f0b8a 0x43a04cc7d7000e 0x1a43c780990332))) (q (q (w 0x172c39a80e680d3 0x2640d284128133 0x7ca04cc4450b96 0x28f41d180e9060a) (w 0x16c40038415051a 0x4dc34d870481cf 0x1f5c07280f5025a 0x1fd404c878f01ce)) (q (w 0x1fcc00587c704fa 0x26603487fd142a 0x39e50a8bcf0fe5 0x1e3c2b681bf13fd) (w 0x1a43fe809901ce 0x2c3e38525067a 0x2e50a87f304fa 0x1fec3fa87a90139)))) (q (q (q (w 0x111400587f9058e 0x26600587f90a36 0x1fcc0c58a5102f9 0x1754127828881cf) (w 0x39c04c87f30316 0x111416387fb0132 0x93a073c00b0ff2 0xa0c14482cf02fa)) (q (w 0x175422282c70ff6 0x2640b440e98fe6 0x13b4490844081eb 0x43eb80b70662) (w 0x59432c87c70a5a 0x179c2e082570dda 0x137c22282c70ff6 0x39c07481931046))) (q (q (w 0x2643f9800b0ff2 0xa1c167817c81cf 0x2643f985d501ce 0x1fe422282c70ff6) (w 0x1e3a04cc0f50016 0xb1c3fd809901b2 0x26600587f9088a 0x3c2073c24f04d1)) (q (w 0x4bc11187050106 0x3a617e82fb025a 0x39c3c782d5057e 0x2c3fc82c70ff6) (w 0x10fc3eb40e7888a 0x60207ac0c901ca 0x3a20a3c09904e2 0xa9c0a3878f05aa)))))) (q (q (q (q (q (w 0x732073c0f501ce 0x3a616a824302a2 0x23a4043807f01e1 0x217c0c4824104ae) (w 0xbec09682cf0506 0x51e15c8227128a 0x30420a8c529034d 0x17e44c7812904f2)) (q (w 0x13ac1958add156e 0x137c27e87f282cb 0x1c14251816509b6 0x1f5c00c87c700d6) (w 0x111416385290002 0x2643fe800b0ff2 0x52c29481a282cb 0x5444a2812d02ca))) (q (q (w 0x1fec15c82fb059e 0x2c3fc8445058e 0x165c0ff80ce82cb 0x28fc3f984df0c86) (w 0x1f1c03587050946 0x68c3eb814b0032 0x5440b285190002 0x4b416782030416)) (q (w 0x51c111894505f6 0xae4074878f0ba2 0xb1c3fd87a901ce 0x1ff400587f9088a) (w 0x5dc3eb406b8132 0xc410440cf8002 0xac436140318066 0x62c19b87f28067)))) (q (q (q (w 0x2b404340e782d6 0x3a6039807f035e 0xc7c33b81110e49 0x1fd43d486990d52) (w 0xae449f841b00d6 0x1564294816f032e 0x2c3fc82c70ff6 0x2b7419c4147888a)) (q (w 0x1e3c47481ff0946 0x155c0a382d1048a 0x4b432180990ffa 0x11cc16782b9127e) (w 0x65c3eb821f0e0a 0x111416387fb02de 0x52c00587f90a52 0x1c2a0a7c479029e))) (q (q (w 0xae449f814f0222 0x2c3fc82c70ff6 0xbbc628414f888a 0x25bc36286050abe) (w 0x2eec0a341518572 0x53c17b85f104ca 0x5bc294819702a2 0xae403587a90466)) (q (w 0x1fe422282c70ff6 0x71465541478016 0xbdc2ad85f1072a 0x62c16283e6829f) (w 0x219c19a87f302a3 0x1f5c00c87c70532 0x1fe416387fb0002 0x16442c684450016))))) (q (q (q (q (w 0x156c34c86a9029e 0xbdc2f8878f0b52 0x2643fa839511a6 0x111416387fb00d6) (w 0x180a0a7c00b0ff2 0x33c338858d0b42 0x1f1c3f980e7067a 0x146416582c502d6)) (q (w 0x1fec3c781670362 0x111400587f9058e 0x8dc38280830442 0x19e410081cc819f) (w 0x90c4b4802f02a6 0x7741a18685019e 0xae403587f50f52 0x1fe422282c70ff6))) (q (q (w 0x51c0a7814b0016 0xbc08883da819f 0x1ac3fa824312d2 0x25140a3814f0572) (w 0x1fe416387fb019e 0x18d2035c4450016 0x71c2dd818b14de 0x17441dd88950506)) (q (w 0x32ac167806b0f1e 0x1ff439a8147019e 0xb1c32187fb0132 0x1ae00584450ff2) (w 0x1c140d880df0335 0x13a402082c501d2 0x171c0e381eb03f2 0x33e0a0826f09e6)))) (q (q (q (w 0x8640d880e90365 0x12e40ec86330426 0x193427985c3019e 0x1cd40a086570cfe) (w 0x190c3fd80990ffa 0x2c22287f9058e 0x186a073c06b01ea 0x44638280df059a)) (q (w 0xe1c1508585010d 0x44406f82510c36 0x1f1c10f870501ea 0x1ac0b787d70032) (w 0x39c2948445058e 0x162a06fc00b0ff2 0x2b742b4411180f2 0x18cc1b483ed156e))) (q (q (w 0xafc17d82cf0c6a 0x8cc2da85bb0b7e 0x39c0b787d701be 0x2643fe864300d6) (w 0x1fe422282c70ff6 0x128c56e41478016 0x173426f836909da 0xbec16781d10fe6)) (q (w 0x51c13682a703f2 0x37c0b1858b025a 0x87c38281110f1e 0x14a43eb80190f8e) (w 0x3d4073823302de 0x1ff43fa87a900d6 0xb1c32187fb0132 0x2e00584450ff2)))))))) (q (q (q (q (q (q (w 0x191a035c3b9036d 0x643e940998032 0x39e0ba886281bf 0x2a207ac23114b1) (w 0x216c11080b105be 0x1e2a054c56b1822 0x4463c780b18aa6 0x1e3c3c481251701)) (q (w 0x18bc0b58a1c828f 0x16f426d8511116a 0x13a20a7c5cf0b7e 0x21a0a9c56302b6) (w 0x59a0b2c07300fe 0x8920b4c1ef03ea 0x4442ec86430be6 0xd145a084c882ef))) (q (q (w 0x1314175885f0f5a 0x54c2ec86430be6 0x17643218307029e 0x1f620a7c0030776) (w 0x53c3f987c9151e 0x4460888177025a 0x5920a7c1ad01f1 0x5de42f80f904ae)) (q (w 0x4fa050c2cf0141 0x9240bb81370e76 0x17cc1838111058e 0xe4a088c5d90c86) (w 0x36c209417782ae 0x182c07080b28303 0x2ce2e881810826 0x4460888181828e)))) (q (q (q (w 0x5da0c9c189082d 0xb3c27c41778592 0x71c1758bb2832f 0x173c00181470776) (w 0x60c5d941478222 0x9242e882eb10ba 0x1120a3c111028e 0x1e243c587990242)) (q (w 0x66e262830a8333 0x51c02b81110332 0x1e3a0d2c4450156 0x69608881a50336) (w 0x424480450f89 0x3e425388f2808b 0x10041b980650616 0x1f0c3ec87d5067a))) (q (q (w 0x6641838057008a 0x11609c891700ae 0x1140ccc00b0fc9 0x6040888147034a) (w 0x30e0618390808b 0xb3c11b85af0f7d 0x173c15b82fd0602 0x4cc30e8b110be6)) (q (w 0x48c1ed41118aa6 0xae44b48b37005e 0x154c3f087d9072a 0x44418380fd0486) (w 0x1b3c3eb4111808a 0xc02088c0450222 0x12940a681e30cba 0x10040168135046e))))) (q (q (q (q (w 0x1f643ea803b166e 0x1407e85530f86 0x664183824304e2 0x6c201dc0450222) (w 0xb4460141118282 0x16542ab854b08c6 0x11e442683d90236 0x237c08684d908c2)) (q (w 0x9c400285d90cbe 0x4cc08dc4010002 0xc1c07e81238c3a 0x12245c04147801a) (w 0x1dc0434147828e 0x12e407080db0476 0x2c4c09b87bf01e2 0x17cc39d86ff0106))) (q (q (w 0x1f142e780030c3a 0x2d206dc3070002 0x4cc05ac4d3057e 0x51c06d800d0912) (w 0x1da06dc271000a 0x1efc29a84b90476 0x1c04041813701e2 0xc3f085f30e76)) (q (w 0x173c58883bd060e 0xec06d87c30c3a 0xb442ed40e1808a 0xec418084a903ce) (w 0x12940a68bd7023e 0xb41ea8135046e 0x1f6420080e10faa 0x1418380db0f86)))) (q (q (q (w 0x36e01d804504e2 0x9ec120814104cd 0xa9c110811102d6 0x1c12070c2fd05fe) (w 0x3863e080e10106 0x2abc09b856b067d 0x1f9426285cf0f7e 0x8ec0d840f18016)) (q (w 0x9ec097816b0e0a 0x99c043824100e6 0xb240ab815d02e6 0x3c416784b901c2) (w 0xc1c3e380030be6 0x18d42f280c681c3 0x2c3f284c50b9e 0x33c064802481e3))) (q (q (w 0x190c00680f10972 0xec06d87d701c2 0x9602280030bb2 0x2d201dc9171019) (w 0x4cc3d080458922 0x2cdc2c980cc816b 0x33606985a50b42 0x822067ccbb0755)) (q (w 0xc453a802b0052 0x34e2a9878e8053 0x3e409682b706e9 0x36e06980250112) (w 0x36a070c9ed010d 0x8dc64540db8d9e 0x2e940508bb081e3 0x2861a480c9056e)))))) (q (q (q (q (q (w 0x8dc0648bc10e01 0x90c09988ed174a 0x2863eb80a10f16 0x92088c6430335) (w 0x72a050c0db0142 0x154c3f240db83ba 0x201209ac001025f 0x146c3f9825905b6)) (q (w 0x4d605081350a32 0x8840b3815b0775 0xc09982b70602 0x51e01282cb0112) (w 0x4cc2c187131749 0x1e2c1218b371652 0x1f643d087db028e 0x4d405087d50fae))) (q (q (w 0x51e05a87e08143 0x4d43ec851b0141 0x4d625d80228143 0x220c42a80130735) (w 0x3362009c5cf098e 0xf3c3528889063a 0x134c39784d90812 0x9c4002810d088e)) (q (w 0x122415985fd0172 0x536000804c8173 0x31c15f80cd0385 0xdc42cf40cd892e) (w 0xd20abccbb0d02 0x13bc27483150b7e 0x2840018012806b 0x2840a68013804a)))) (q (q (q (w 0x12244b78c68829b 0x60628d82c082e7 0x6964b8831508e1 0x60409c8497057e) (w 0x53428c80a10282 0x3240b940138026 0x1f8431085fa829b 0xa9c15f84d504ce)) (q (w 0xedc11081850602 0x5040598167036e 0x94044872d0596 0x4c3eb81330142) (w 0x9609981bc8027 0x1860db8061076d 0x2863f98b470fc9 0x1aa059c6cf01a5))) (q (q (w 0x137c1ae818b0606 0x2cc2e68173858a 0x170465e40b38026 0x137c0a9861f068e) (w 0x6060c582c5055e 0xb140988a2700d5 0x4c60c585cd09be 0xb8c0da83290469)) (q (w 0x69e331818d06a2 0x245404381610cb1 0x54c01181d9084a 0x63426f82e31222) (w 0x8a0c6c663030e 0x22459d8273113a 0x6620d6c35105c6 0xa0a059c0b30aa6))))) (q (q (q (q (w 0x100432541af8316 0x6d613880050052 0x13a4021860f04dd 0x6320dec4df0282) (w 0xb8c2e684df0cd2 0xf045f6826e831b 0x50427484eb0086 0x193a0dfc4df058a)) (q (w 0x7020e1c4df0282 0xff40218913026a 0x137c1628141037a 0x6f61288266826b) (w 0x10942e1832103b1 0xff448980230976 0xc26f814102a6 0x4c05982c50b9a))) (q (q (w 0xd320e0c0b3001a 0x142458b43041a 0x70a0e6c44704e2 0x74624481c3858a) (w 0x2cc00984970385 0x187c5cc41c18382 0x5de127818b02ee 0x70405980070099)) (q (w 0x664059801303a2 0x58419940b38382 0x152c27484e7074e 0x30ec2ca82270aae) (w 0x73c147856b00c6 0x2c4419084b903b2 0x1f0c12184010a4e 0x6040c681530f16)))) (q (q (w 0xc30e84df058a 0x2cc3f087d70026 0x18e05987d7016a 0x54e009818b10b9) (w 0xd341fc84ad09ad 0x96099802519f2 0x1f6c0a981618f16 0x1f5c03187d50f42)) (w 0x6b409a80638166 0x2cc3eb81470026 0x26b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,163),(2,1491011),(3,8322211925),(4,139102516093015),(5,786519),(6,16912449588),(7,16510574807),(8,1148536116372553888),(9,1148544363044741160),(10,8523382168584002486419),(11,50583239294995),(12,1745097),(13,8560081975006121230376),(14,50583239565331),(15,117112150016204),(16,68725986893856),(17,14631420108),(18,477434892654231607),(19,139649050722388),(20,3837359656631307509765),(22,257522661221307970811783872528),(24,37936842579973),(25,68723436593172),(26,71335183493280218613456948),(27,9076766461549010280500),(28,16979255381),(29,16912310325),(30,5839167541),(31,34088551882759),(32,1024017),(33,8560307180278673342613),(34,68725986836512),(38,14362001460),(40,846774589970489365),(41,14905541226990620082220),(42,141304157642999),(43,67),(44,104465886683271),(45,16712122408),(46,69823015288879),(47,981897982155620454),(48,70126183936238790938525736),(49,1148534461332627496),(52,140204443435095),(53,9076843019995104477224),(54,131407076188334),(55,981897982156128310),(56,50583239622709),(57,9195020328),(59,109962975125639),(60,12281348129),(61,7674624745369370665000),(62,139653480636617),(63,9195003944),(65,9731907624),(67,9798992004),(68,13490004008),(69,905304895404810281),(70,633902378470275646622208081973),(72,9408979025201693687970),(73,3959857172),(76,9298194958170220077161),(77,532352604752062253370802774054),(78,38388006936221645703667778),(79,9445881501853313105961),(80,1035945570160345173),(81,69827377766487),(82,55313042188794999574552649),(84,4848065408143015098181613326753872),(85,7181353014),(86,11007057972),(87,572025879065714767),(88,954863183070674997),(89,1148534461332889640),(90,116556621946964),(91,117107988676704),(92,4612122914325319311392),(93,572010484829167648),(95,37782953514402599168942084),(96,172883715313535171324557056261074998116396),(97,32039854985043497655418929),(98,58830852202569),(99,8389607509),(102,37782843041131779934666807),(103,20771378191899166337219185466365313068),(105,100061262823477),(107,130857387352104),(108,8523849783),(109,32038858757265880758132740),(111,139652271947848),(112,1108003719121780868),(114,14295408692),(115,4058752127206357917737),(116,128102298976296),(117,8523595823),(118,572008284127944752),(119,10256777048639016419346),(120,60480119644177),(121,15503646772),(122,4464575966838652018696),(126,109958344278113),(127,103366374359080),(131,1148557009912299708),(132,968384427649138727),(133,270246217769164845),(134,3691372576),(135,136903493345332),(136,1148556460089335991),(138,6241632277),(139,69826370822199),(140,120960709206068),(141,344386693180241741832619111729036307914784),(142,544996035299909705),(143,6510067729),(144,9298113876332685008950),(145,42374274122319620981421930728219287607),(146,954863183070994486),(149,1144053407936053374),(151,117653516230709),(152,9408879926766961352744),(154,1148536116707532840),(156,138552828133500),(157,38387453335714109019439118),(158,76775349789611552450289717),(159,1139528367697166352),(160,11073388584),(161,9335070434673411792948),(162,3173222820734921252885),(164,16711860310),(166,671105070465196092),(167,1108013613720010792),(168,127006882062376),(170,144297005506052080687230254271076388880450),(171,20771378196851228430582132252265005100),(172,95118829854760),(173,11611185192),(174,103363018915880),(175,122059683774609),(176,64079783531853069190594626),(177,11611185204),(178,9799016488),(179,1044931881580167208),(180,1067480666646577192),(182,21103644531929143198834536181731049476),(183,66526292647977),(185,1108012516356055080),(187,9408979015303470415912),(190,69827377479733),(191,10847144907794660253702),(193,100617059360808),(194,96218475716648),(195,127005338427432),(196,100616522227752),(197,127005875298344),(199,17114554583),(200,8560329705974398599375),(201,968374534258720808),(202,819750800901324841),(203,1819559259932106784),(204,1753184),(205,140754602877111),(206,1117020816129196073),(207,212945636320753039272520499204),(208,414377899861377029),(210,8560027909265772159036),(211,127008023060520),(212,14362280022),(213,968374533722275943),(215,127006345191464),(216,792724804889280552),(217,1044931881714614312),(218,17282032991165911365085035597295403014),(219,1044926384022028328),(220,1044931881714384936),(221,136352931709012),(222,103366643712052),(223,9298199461225191342120),(225,8522958762590473715752),(226,38085074311363111413989420),(228,13490192436),(229,32038858757263131979063300),(230,3911146642274007834656),(231,1148548762367148222),(233,414377898989232148),(234,116556286443604),(235,3020234784),(236,102266259734690),(240,544992185599828009),(241,53332488560657),(244,1153060604707446836),(246,136903627702419),(248,138552760303688),(251,807168341448901064183173947460),(253,138552828043388),(254,69519949814694492651462710),(256,1751958533391704108),(258,30239925592079),(260,30240126828564),(264,100617193644072),(267,7933059321779763331124),(269,6510051369),(270,1153058408032272456),(271,1116949887091810321),(277,117110202761270),(279,16712015912),(284,17613609736706072651362042559250710532),(285,97318390079528),(286,122609976574048),(287,572010485164662857),(291,4575283467173465800748),(292,1139528365683712054),(294,140202699579596),(295,12282388532),(296,12550823988),(297,68177841971287),(300,1139537163924963430),(301,5704810549),(302,262472608211071987804788867116),(305,4685860351023115575332),(309,97867541938228),(311,103365100077108),(313,1148544913002586313),(314,9482765981704517034036),(315,1148554259388268664),(319,1459208065542299669),(321,12752183462),(322,954873080286355540),(325,135252682399796),(328,53330340814865),(329,572025875709927444),(330,824228558918180958),(331,9445872504003129614537),(333,1139528367697477686),(334,105016045478050),(335,70126220505421030774784055),(337,387322213545590788),(338,9371513496330056687701),(340,69824827531317),(345,8389361723),(352,1139537163924217958),(353,136904835670056),(354,15638257704),(355,139102583201888),(356,139100905906228),(357,15638011944),(365,1044903839536947253),(368,105015642783906),(369,128108608430120),(370,136903627808965),(371,468425493705203782),(376,61026586763311),(378,127008023134343),(380,4685968447862754230310),(387,126457259958377),(388,56628540153892),(390,140754200207412),(391,7932829615108083712054),(392,950348591616016516),(393,7315234848),(397,262463237818372261827529834502),(400,140203236507823),(403,69827377422389),(407,17613812585564234610471804100627562500),(416,8523219990610918957096),(421,77078208586985037171851447),(422,32039854985043497655394336),(423,1148554808607039666),(425,16711868456),(426,74357498236005667703390343),(429,9408974522152426127423),(431,314468810091802611547631951904),(432,77077507471033218428747817),(433,5172633486054134205238603736866857),(435,17114800168),(437,7637744768020833730696),(438,118211795263540),(443,120960574963764),(444,127007888285736),(447,968343745853186110),(448,1144032516341809248),(449,9076622324914551431200),(450,69825498570814),(452,47832917008403),(453,136903492272168),(456,15053020595190753755202),(457,103366375276596),(459,139654890201320),(460,4161142805),(463,68725986926652),(464,4685941425714831630377),(466,126457259827241),(468,12818587708),(473,1315075283132653589),(475,70126183859667699789512744),(478,8389402697),(479,140754200477736),(486,4685968444013792444464),(503,76170813038785297184989271),(511,139103053717710),(513,563003285440143392),(521,135252212351028),(532,1107986117204115476),(537,17114259508),(540,117112082825268),(545,2576128492271862535370161540005929),(547,53332018831392),(548,900819989153259574),(553,1139514621251829812),(554,14899929286),(557,135252212572212),(561,1139547061006074044),(562,1639378441399410732),(563,57179973738535),(565,436900846203641888),(571,4612122915423690072104),(586,69822142816288),(594,53332622778385),(601,122609573920912),(603,572014334193418278),(604,140200551743650),(607,8389402704),(611,14430101705),(612,122060220711091),(614,69825901027369),(618,124807187562548),(626,9371981927318366920809),(633,124805576818740),(635,495453137709432877),(641,1139542110049198132),(645,8560284658432313163912),(667,1024097),(677,4575283464424686731308),(679,53330475032593),(681,6510256181),(682,572013784035156041),(701,136903426236500),(709,8388943904),(728,572013783632502857),(731,97926828689898649003040838),(737,9408947487359112798260),(739,100616321007668),(767,12282011700),(786,105016045436981),(792,77380587633858429014261812),(795,4686036001855420047430),(803,9298194951023394496617),(804,1769950938648330244),(806,137999716352052),(811,116009483796532),(813,46733271146501),(817,127008023060646),(819,1112515566226948150),(823,5704687666),(825,69827377242133),(830,3252517),(831,135800693096500),(836,468430990793498671),(838,3350823),(840,8121049129),(844,1842030525603495980),(846,14942340130748496445506),(847,122060220809399),(850,3252549),(851,3318085),(863,17114833145),(871,5704704053),(875,900800198816596040),(877,37480722203628425615786028),(894,122060220833975),(919,8388976672),(925,1139548151658323985),(931,1837535725022232626),(938,1117012568181407864),(982,1148555359906676919),(986,72241804224151582947000466),(988,1116972980930379896),(991,77078245480481431733387424),(1013,69827176546359),(1019,77380587633858430155210914),(1038,2150158272886847717547753259286534),(1039,1035927977974374454),(1041,15503646892),(1047,1071984270166614182),(1050,6510329929),(1057,1148557009912430812),(1061,572025878663045173),(1062,311992929939422362203222278210),(1065,140204713124072),(1066,17114521810),(1067,17114521813),(1069,544996034964226096),(1070,17114259622),(1079,122060220735623),(1081,77078245444448234050519202),(1084,626473224678572532830096982048),(1091,16712007863),(1092,262470492037476332793191841836),(1093,17181909207),(1096,131404391702703),(1098,140200484724914),(1100,12818186272),(1102,1044947826982305928),(1110,14161469606),(1114,118209782366374),(1117,69827377766453),(1120,4161085472),(1121,69822679687200),(1123,69827377725500),(1126,69822679760934),(1128,32989040255012),(1130,6510051345),(1135,53332622778400),(1137,69825498636361),(1141,4685936918815998140457),(1142,3557163040),(1143,34088551882790),(1153,127558517030949),(1155,68725986951200),(1160,1139538264241840329),(1165,6510256208),(1166,1139534964834541732),(1171,69825498415159),(1172,9335169515514951745656),(1175,69822679785510),(1183,4026867744),(1184,53332488560672),(1187,68723033841696),(1190,40134926188552),(1192,30240126844950),(1193,8389607469),(1195,6510329873),(1196,69822679785513),(1203,32989040254996),(1205,468427692459999300),(1214,109960827248721),(1215,1139548159443697837),(1221,53332622876704),(1225,9445881522749001547966),(1227,140204713124041),(1229,572010485164728352),(1237,8389304373),(1241,1646737),(1242,1310741),(1243,9371666646757148000272),(1262,17181909193),(1263,16712122569),(1267,69827176489054),(1275,1212561),(1276,314470321470415540720478142508),(1282,4685941425713019543593),(1283,11208491143),(1284,1144051210187161672),(1285,69827377872990),(1288,1310853),(1290,2040039),(1295,1035937873579024425),(1297,1035944471051493460),(1312,572013784035156023),(1315,572014334193565744),(1324,4464575966839121977352),(1330,69827377872958),(1331,138550679412790),(1332,138553900974141),(1333,138551887462461),(1338,468427692459982856),(1340,727939572995847766944275300358),(1341,9445881522749001416894),(1342,69825498669118),(1344,262463237818372264576912883718),(1345,495449290224042025),(1348,53332421550148),(1349,69825498669088),(1352,222108462850094),(1353,6510256201),(1354,29140078297108),(1358,1117010918779699320),(1364,8389484636),(1365,69823015346224),(1366,14430101702),(1367,9408965508355497582782),(1373,1747425245675167748),(1376,468430992672219143),(1377,3837386691975651647561),(1378,118209782030471),(1386,1004420926618452022),(1390,119861063303365),(1409,307042379040141845761037533250),(1410,68725987065888),(1412,8389607521),(1413,122408425186410819356295234),(1414,119688342092277903713206338),(1415,122060220457095),(1416,1004420928631717972),(1417,1004420927826411592),(1424,127008492937417),(1435,56628540227631),(1437,140202431144134),(1438,42374132388109497791028127430919815206),(1441,6510329941),(1443,66527366406229),(1451,9076834030390317572230),(1453,1187975),(1454,16711753911),(1457,1044962119425335471),(1458,76775866388575340004229286),(1460,3837386689776091471910),(1468,120960709206212),(1470,563003285842878496),(1471,52232909922324),(1472,6510313545),(1475,68725986992195),(1476,2576128491667288936085707345477676),(1485,136905774383158),(1489,5704802357),(1490,3557179412),(1491,3691421716),(1495,6510051376),(1496,6510067772),(1498,8389402686),(1501,468400752277233669),(1502,135254360342735),(1508,127008023060627),(1510,117112082899092),(1511,572013781216305193),(1512,572016533216559145),(1514,69822679785494),(1516,69827176489015),(1517,16712007895),(1518,136904097587413),(1521,69827377815607),(1525,572025878663061559),(1532,60480119504937),(1534,121502545084448),(1538,6509994025),(1547,9933299848),(1550,1121496371297116214),(1552,252559716987521837668862312452),(1554,121504558719036),(1555,29140078370836),(1559,118211795820692),(1565,495453140125556784),(1567,1819512527265275936),(1568,53331481927712),(1572,122406875511274444941312006),(1579,119687567288493311217205314),(1589,963883583378350217),(1597,16711868617),(1614,69825498374192),(1615,572008833883758630),(1616,12818587696),(1622,1842030525804879918),(1623,4685936917166730846270),(1637,69827377856572),(1641,4161241129),(1645,69827176308815),(1646,3837359658831538552840),(1647,8523726907),(1649,130857387614409),(1651,1639378441399312428),(1654,8389115949),(1656,60480119504941),(1660,6510190624),(1661,262474118076930293647676858374),(1662,12818284576),(1665,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610982 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1f5c3d087db0049 0x18c0bb878b0faa 0x18e05981350026 0x18c3f080b50fad) (w 0x224443940638166 0x1322059c1c705d2 0x2cc44a8aaf00da 0x18c2a9836080db)) (q (w 0x282059c039025e 0x190c2a9878f0336 0x28636785d90166 0xd8a036c5bb00d9) (w 0x115c22a85b9066a 0x2d626280b38b9e 0x309c0e984830db5 0x165c1d683f701aa))) (q (q (w 0xb3c0e7856b17f2 0xadc1198ba319a6 0x4d603185290142 0x4d609a85530f8d) (w 0x1b645fc8ce70b2d 0x2c8409a41478ad6 0x442050c4c50142 0x34c05085fd0bb2)) (q (w 0x14c448840a18d9e 0x28409740d389be 0x1efa050c06302de 0x1be456a81371942) (w 0x173c30e878f0e76 0x8cc050800d0be6 0x2252088c0630a52 0x4be12780791132)))) (q (q (q (w 0x334c09682cf0f7d 0x4dc37f4135927e 0xb3c17987bf0236 0xd208dc5f30c3a) (w 0x58c2b1897f08f2 0xbfc09687bf0972 0x131409a82a70236 0x173c00185d9033a)) (q (w 0x1a44119812f0222 0x17cc03185290e76 0xc4201ac0a1001a 0x63c2de84270286) (w 0x1314263885510de 0x2840068003006a 0xd405a87f2806b 0x14a4119812f0222))) (q (q (w 0x21e201ac0a100c6 0x114c3c484010266 0x1e3c56a83211642 0x4bc2f980030c3a) (w 0x28403185290466 0x14a434881228223 0x3403180350222 0x1a9c13f411b8142)) (q (w 0x30fc67c8a8916fe 0x18c0998b43039a 0x44403186910236 0x46e050800d006a) (w 0xb3c1008147155d 0x48e11982ff03ae 0x7640a18101010d 0x152c30c81db08de))))) (q (q (q (q (w 0x2fe42cb83ad0aae 0x4a4093856b012a 0xb3c16882d5155e 0x114c26282330be6) (w 0x16ac18c82388203 0x44c2188435002e 0x334c1cc82ab0576 0x4408041138466)) (q (w 0x4dc0918113059e 0x15c26f821f0e0a 0x44429486910be6 0x131459087c70642) (w 0x28400680350236 0x462ec800300c6 0x80c0d1805116fd 0x16ec05c884d038a))) (q (q (w 0x129c1e784010c6a 0x134c26c82a7059e 0x1cbc201893f05fe 0x8cc2e784450c3a) (w 0x14a41598aa9170e 0x2fc0ab40358912 0x29642b8802b00a3 0x33b411980e70612)) (q (w 0x4cc01a40b98a52 0x442fe85d90c86 0x14201ac0630142 0x24fc08682bd055a) (w 0x2e2028c2330a52 0x2cf205cccd3055a 0x27c05f81db019e 0xb3c17982d105aa)))) (q (q (q (w 0x296401580510172 0x4bc3c781750612 0x173c2ec86430466 0x14a43fa87a90bfa) (w 0x4403180a10fe6 0x2840794051806a 0x162c031409f80a2 0x44c2f2835a8173)) (q (w 0x2e459087c7018e 0x1fd43d480110bfa 0xd404f878f00a2 0x10a008c4c500c6) (w 0x5bc026403589aa 0x4603180110142 0x1f5a021cbbb0341 0xadc03180110436))) (q (q (w 0x100459087c280a3 0xa9c16788790f7e 0x2c442e7893f05fe 0x1cec38081370c3a) (w 0x18c11985290be6 0x1f5c3f081330022 0xafc10d409f8022 0x443eb8063013e)) (q (w 0xd542bf819480c7 0x338c331853109be 0x10ca04fc5cf0646 0x1e843ed816100a2) (w 0x4403187d70faa 0x14628c82da8023 0xa8a050c2011575 0xdc10b404b8096)))))) (q (q (q (q (q (w 0xde08c80e50c22 0xa1a05cc8570021 0x1b600185cf00da 0x14022c1330089) (w 0x31e0718086817f 0x33e20f80e51799 0x1f8a071cbcd0045 0x123c36d40e78916)) (q (w 0x122c511811d19e2 0x237c26c80e70962 0x100448381018802 0x1362086c45f0172) (w 0x16da088c0b901ce 0xb9c58686a50916 0x129c062845d066a 0x100408888df09b2))) (q (q (w 0x15c08685d3084a 0x11741f68516821b 0x62c45a88ad0b7e 0x29e2088c3570ba6) (w 0x1ad42ba86230d1a 0xed40fb804f023a 0x10041d782e719ba 0x2e407389408227)) (q (w 0x494089834c8237 0x11841e584450222 0x13c420084d911be 0x136423084910202) (w 0x15c05c840111be 0x434011811b018a 0x4061af898a818b 0x1f0c3e587d3088e)))) (q (q (q (w 0x31605c8057018a 0x3f402b835f11bd 0x43606283a70236 0x1e743e581010fa5) (w 0x3141d3810d0f86 0x1fac05540c58172 0x1922080c54d0a92 0x51433684350062)) (q (w 0x90c02b803f01de 0x1a343a3401d803a 0x15b40da817f017a 0x119c12185ef022e) (w 0x2f609980c48063 0x11242eb8173060d 0xc5448140c5817a 0x122c06a84350412))) (q (q (w 0x31428c830709be 0x2f605e8285017a 0x255c2a7862301e1 0x1e5c35f879a818b) (w 0x63c5de8adc81df 0x205c20f843b0b9e 0x129c34f879681e3 0xadc3e78835124e)) (q (w 0x1f7c20f80f10032 0x1892078c4790916 0x18f4126808d0ace 0x28544218091020e) (w 0x3c2046c0030b92 0xb14274409186a6 0x41e1728b7881e3 0xb840ec8255050d))))) (q (q (q (q (w 0x3014048410d8006 0x44628f83a08123 0x2d741a785c10695 0xb5c1bf41138b92) (w 0x41e08387d6822f 0x46e5e781ab0f1d 0x28543f987fd0a3e 0x125c3fd808d06a6)) (q (w 0x24423c810708f2 0x4ea046c0910ff2 0x24616e820508ce 0x8a083c6cf0fbd) (w 0xc0ec4023801e 0x4be0018452823b 0x18c209ac0030fed 0xc00a413b8006))) (q (q (w 0x50e00184b8802b 0xa720a3c003061d 0x142c14b40038006 0x284404341538646) (w 0x4cc04684d882af 0x5863e787f90802 0x41a0bbc2b7124d 0xb2c0a941078032)) (q (w 0x5a40ad84ee82a7 0x1ac0c18323021a 0x3c3aa81ab0a32 0x56e04485d7098e) (w 0x205c26282eb00d9 0x41c3cb880302b6 0xadc099893f02c2 0x227454e406d8ff2)))) (q (q (q (w 0x24fc1a8808905c6 0x4cc15b816100da 0x3440cf406d8ff2 0x1e2a068c2430196) (w 0xd4c03641078af6 0x1fcc08d87fc82b7 0x56c50a83a51702 0x1fca08dc08d00da)) (q (w 0xe9405a41619702 0x1e3a0b0ca1502c2 0x46c0b08b810226 0x2360ad806d011a) (w 0x4dc5ad8a110dad 0x1f4c52387c712fa 0x28543e483a503da 0x2c4c059411b8466))) (q (q (w 0x187450a87c9074a 0x23408d81130f12 0x1b463d806d02b6 0x23626f80f080db) (w 0x205a078c10315b9 0x1b43f687cf11c6 0x31e06e80c68207 0x6ea078c0f10881)) (q (w 0x1b43f688170552 0xadc46a41038206 0x4a411d81428227 0x1de09b809500ee) (w 0xf43ef83791005 0x47204ac06d0fda 0x1d54207810500f6 0x16cc04b8441065a))))))) (q (q (q (q (q (q (w 0x57c3df8129024e 0xcb42074097826e 0x23c0ac836b008e 0x25a023c23b00f6) (w 0x11c0a1815f1252 0x20c09b809509e2 0x1c3403b80c70be6 0x1f7c08184a70226)) (q (w 0x11e03687ed007a 0x57c093892901e1 0x1ee467e8423026e 0x40c03b80c7008e) (w 0x1c3425382b70266 0x1fb401e87df0226 0xef440a404780da 0x1f3c41a87cf008e))) (q (q (w 0x1ed43d64047980a 0xa1c12b82550b76 0x60c0c585d105d6 0x64023407790ba) (w 0x22242f58b08808f 0x2d6c06380fa80f7 0x11c01e87de811f 0x6c201ec06d0fda)) (q (w 0x3740638165140e 0xf601e87f8808f 0x1c4438285550dfd 0x1fc204ac7030e0e) (w 0xfba04bc7ef1176 0xf450a84af160a 0x206204bc06d012e 0x8604b87d30042)))) (q (q (q (w 0x2c09b88d50129 0xadc50a806d0352 0x24fc0a74095807a 0x1e445cd8097910e) (w 0xf450a855502ee 0x37615b806d0352 0x88411b8047136d 0x4ac0138c0511da)) (q (w 0x1b40d4803901ba 0x11e4da8ba68073 0x11c3c485cb012d 0xf409982b70072) (w 0x6a400581330042 0x6a2010c06d012a 0xd9c01e403980da 0x25615b893f008f))) (q (q (w 0x252047c083011d 0x23a010c0210266 0x840cc408f826e 0x643f1402180da) (w 0x1b400c8258812b 0x1c4204bc03d142a 0x23540bb87e3011e 0x2f3c04a408f800e)) (q (w 0x25415b808e812b 0xe5a047c007012e 0x23c40280950586 0x23e003803d142a) (w 0xd94047822b0f15 0xe60108039000e 0x1b401e899703f5 0xf201cc0210072))))) (q (q (q (q (w 0xe6010803916ba 0x18fc4a382c30bc5 0x251c023408f8bfa 0xf401c8021011e) (w 0x8603681990266 0x279a01cc6cf0fc5 0xf62f384931712 0x13c0da804b12a1)) (q (w 0x11e0658a7512d6 0x12e12182f10121 0x13da027c03f19f5 0xb04402406d83be) (w 0x2462e98666811f 0x27e4444868914c9 0x2bc2d886370526 0x84019833d0a42))) (q (q (w 0x1f5c05e87d48067 0x2e43f340958042 0x2e43cd4097900e 0x2e43fe40cb8f1a) (w 0x9243cc40dd8fca 0x2c2c235869c81e3 0x3ee0998c411516 0x2aaa029c2b700a6)) (q (w 0x452081c2b50216 0x231c019869d1a06 0xcf405786370b62 0x2be15c80210a42) (w 0x259a019c6730065 0x3082082c8d10766 0x1f62085c8ef007e 0x44e3e4808f185e)))) (q (q (q (w 0x13e16b804f125d 0x46e3e280070f85 0x4aa093c2530fd1 0xb6417c41298022) (w 0x566291857902e2 0x56e3e280b90fa5 0x2e920afc0110fc5 0xfc121805701a2)) (q (w 0xb3c0d740d185ae 0x1f9c193817d0f1a 0x5c636780ca82c3 0x5cc3c780d101b9) (w 0x840cc87f30ba6 0x31ac5b181b882fb 0x35c0a88b6507d2 0x137c16285d50316))) (q (q (w 0x2c0be40d78262 0x3ec09981968263 0x1e343e2818b0506 0x1be20a8c0ab00ae) (w 0x5cc06b417f93ee 0x60601080cb0baa 0x31c00a8bcd00dd 0x64417a8173028e)) (q (w 0x6040a8841f0122 0x641bc84df058a 0x3c200ac4f10262 0x13c40988057008a) (w 0x5422280d70042 0xa0c15b83a8802b 0x5600c8014808b 0x5401d80570049)))))) (q (q (q (q (q (w 0x8400484f10262 0xc542938046804b 0x9840a5802f09d6 0x13c4098824304be) (w 0xadc16284df0042 0x84012815b002a 0x13c40bb8130804b 0x5600c8025002a)) (q (w 0x840088beb0279 0x940b087f0804b 0x5427881310022 0x42a012c2c50042) (w 0xe24293802901d6 0x840988057095e 0x12c444402985ae 0x10041c28031090e))) (q (q (w 0xa404a801d0a4e 0x2f54466803f14fa 0x49c09582d70206 0x15c01281390236) (w 0x13c409882430022 0x4f2012c021002a 0xa619380210022 0x13c11082070799)) (q (w 0x740a580930036 0x5ac3ea8263028a 0xb5c08188cd053e 0xa409c81270256) (w 0x4c4012808905c6 0x90c00a801109e2 0x69c05e401b8042 0x13c4098801b003b)))) (q (q (q (w 0x4e200dc021002a 0x4ac3f8800100a2 0x9601080110fc6 0x6c1a0884b0f15) (w 0x13c409884af002a 0x4c400a80250053 0x54012816109e2 0x4fa012c4f10262)) (q (w 0x11e40a781e3026e 0x16ec2df813516ca 0xa0c14481c70c82 0x3c40c585d51046) (w 0x176401281390236 0x13c409880110036 0x1aa012c021002a 0x1e6c018c18b0baa))) (q (q (w 0x8400a801b0022 0xfe01282e30112 0xfc00a80290271 0x54278813902c2) (w 0xc414d4029807e 0x9404482e30052 0x8a00dc0150036 0x7400d4023898e)) (q (w 0x842788131002a 0xc040ee8104802b 0xe4433e8cad11a2 0x15c26783fb18ae) (w 0x12a42568243166e 0x78c1d781548037 0x15c00d802d06de 0x1004016401b867a))))) (q (q (q (q (w 0x23c3e8801b094a 0x5401d84770c8e 0x66401080090856 0xbc0e58bb08037) (w 0x90c15b826111a2 0x2eba00ec01b0fd2 0x7415a88d103ba 0x6e00c801b0fca)) (q (w 0x1da00ec5370331 0x1140b58b69094e 0x66401080091032 0x191c04780f10fa2) (w 0x2400d8015003a 0x2a2012c0190042 0xb3c253863b026e 0x4cc15b8bb111be))) (q (q (w 0x100439d87030106 0x148400d878d0ba2 0x8400a809702b6 0x1fc400e87ef0be6) (w 0x6401287e5004a 0xc4a012c8bb0037 0x1e2466580af0066 0x4c415c83270f26)) (q (w 0x9600d8057004a 0xb5c65784af0331 0x9404780f10fa2 0x84004801b002a) (w 0x2940cc40258032 0x26404780250036 0x8400a8009003a 0x84004801d03e2)))) (q (q (q (w 0x1c0c0418c16804b 0x23b454a822d0192 0x6c02b813300a6 0x1f9401287c50fd2) (w 0x201a00dc019004a 0x6c00987e3168e 0x22ec009c021002a 0x94193878e804b)) (q (w 0x290416340298026 0x4e404780f10042 0x6c01080150052 0x940cc40298026) (w 0xa42578294804b 0x9400a808f0026 0x9409c82c70042 0x1f52009c01b0042))) (q (q (w 0x1f9400d80130aa6 0x36c18040138026 0xbc40881331762 0x2e415b88d112ce) (w 0x8400984450196 0x84009844501ba 0x4c22280d10037 0x8b4064817e804b)) (q (w 0x14c1154029952a 0xadc09983010052 0x111402b8101004a 0x5f2012c01b0026) (w 0x1e3c0098445022e 0x34200dc01b004a 0xa60098025888a 0x1f8a016c01b0162)))))))) (q (q (q (q (q (q (q (w 0x1114016802f82e2 0x8400d80130172 0xb4014878e805b 0x6c01080b9005e) (w 0x5f200dc013088a 0x1114010801b0a36 0x8440f81770026 0xe2014c01b002a)) (q (w 0xa406584e50032 0x2e422280150036 0x10a200dc0210026 0x3e407b812d0192) (w 0x4c00d85d70112 0x3dc09683828053 0x4c00d85d701f2 0x2b145ab8164805b))) (q (q (w 0x175c00a82b7005a 0x4e01480130036 0x642a981770f15 0x545d380ca802b) (w 0x8407b80c9088a 0xadc14886f8802b 0x54042801302ee 0x32c07a87108037)) (q (w 0x21c5e4801b100e 0x194042808100ea 0x4c05c8445002a 0x2f3c08440158042) (w 0x543c780dd125e 0x560108013088a 0x1e2409981d700a5 0x111402b8101004a)))) (q (q (q (w 0x1c4200ac0150026 0x259c14880c913ee 0x111400a80cb056e 0x5601080130172) (w 0x11143c7895901b9 0x5600a80210026 0x4a00dcc050025 0x5643f940258116)) (q (w 0x1fec32d832f01a6 0x24c4d582b704b6 0x643eb80250192 0x175c1b28023074e) (w 0x111400a82710156 0x8e00d80210026 0x107c37e8bcd0479 0x4c111805c804b))) (q (q (w 0xcec66d83728053 0xa4540888900ce 0x309c18b85a50906 0x96c33781d30126) (w 0xadc01287d701aa 0x5413880ab00ae 0x8c3e38013088a 0x120c06040258036)) (q (w 0x96c0e98465062e 0x1b7405b87d71356 0x169454086990092 0x309c15b8ba50052) (w 0x1f1c01280c90126 0x4c02b801b0046 0x111400a82710156 0x1f8c07380708047))))) (q (q (q (q (w 0x1f8c07381d2804b 0x107c5de80e28053 0x1ff415b80250bae 0x8c010800f0172) (w 0xc6a007c0150bae 0x4c02b80c70092 0x32422282710156 0x4cc15b8029056e)) (q (w 0x8c3fe800f0192 0x14a400a80210172 0x662007c0130042 0x26a007c00f0036) (w 0x2ab2009c2d702ea 0x8ac0898a05066a 0x4641ff80e50856 0x110a00ac00f001a))) (q (q (w 0x2a2c07d801b9522 0x13641fd84950202 0x111402b8133002a 0x4641ff83cb08f2) (w 0x560078a1f001a 0x3940a0867f1779 0x382010c00f083e 0x8e2e982f506ae)) (q (w 0x11e400a8b8101bd 0x5600780b90232 0x1e3c3fe84cd0fe5 0x8c0108019002a) (w 0xdb4006811907fe 0x5600780b9083e 0x39400a85d70825 0x172401b4015801e)))) (q (q (q (w 0x1e5a011c00f1116 0x1fe4012c1331186 0x2ef42e788170042 0x8c20f811907fe) (w 0x545de85d7001e 0x3420f811907fe 0x240264015801e 0x260078015001a)) (q (w 0xe2a010c05b0f9d 0x61c4174023801e 0x18ac401856b058a 0xa6257855505ae) (w 0x84c27480e90361 0x29ec31d860f0a06 0xb240a0814304ee 0xa440b800f025e))) (q (q (w 0x1e5c3fc800f025e 0x193448e80210046 0x9ac137867f09e6 0x6407281410b8e) (w 0x20d43e74021801e 0x1c1a011c4af0032 0xb5c475811f13ee 0xb6007810e8053)) (q (w 0xa401681fd0455 0x840728023142a 0xaac12e4023801e 0x4cc18084d90576) (w 0x15c541856f0ae2 0x8420082331012 0x7a010c0190f9e 0x4740e785c30afa)))))) (q (q (q (q (q (w 0x118c4bf85610286 0x237c2538321025e 0x3c2e684df0be6 0x84401813317fa) (w 0x643e788170802 0x9ba00fc1a90046 0x1afc013865704ea 0x10ac011801f061a)) (q (w 0x66400781a901ca 0x3c00680150012 0x561198c9c8013 0x3da00fc00f0099) (w 0x10e4198808700e6 0x5040728657015a 0x13542744021801e 0x9e06c80088047))) (q (q (w 0xa60048271017d 0xa4005402f81ba 0x1c32005c027005e 0x394004804113ee) (w 0x2e005800f0053 0x32c1bb8a671849 0x107c004800f0bfa 0x394209402f803e)) (q (w 0x7c017800f0bae 0x111400e400b8016 0x162005c0090016 0x6240d981b70006) (w 0x3c00580288007 0x7631f85de8017 0x3c067824d17b9 0x172400485fd003a)))) (q (q (q (w 0x2c2ec81a90016 0x27dc14886fe803b 0xa600780e5057e 0x39407b80651299) (w 0x64014800f02ea 0x11140cc80210012 0xef40344021803a 0x8400c88070f92)) (q (w 0x740058a150012 0xef40044019804e 0x11140cc80190456 0x26005802d003a) (w 0x243e18a6b0349 0x21c03f83b68017 0x7605384b28033 0x1840b3837d08aa))) (q (q (w 0xb2c04481c902a6 0x860078141034e 0x61409781bd0239 0x1cc0b381b703d2) (w 0x61c0974027801e 0x6403f815d036e 0x3c0568027010e 0x123c15580c2804f)) (q (w 0x136461d82fd0956 0xb5c099862b070a 0x1f0c3c58a230802 0x732014c0050fb6) (w 0xb5c53e802d8266 0x31042008b02805f 0x8fc2b681331516 0xbc09287910f12))))) (q (q (q (q (w 0x1400480290202 0x56c0738b80805f 0xbe004802f0063 0xbc3ef8a930f9d) (w 0x840138519058a 0x7c0a08009001a 0x72010c00f0c82 0x184587837d113a)) (q (w 0x72400c8167036e 0x2b40d382cb0112 0x25a00ec00f0282 0x2a017c0cb019a) (w 0x17f40a084911702 0x2f64534400b801e 0x17f42f388c714ce 0xcc01787e28067))) (q (q (w 0x1400480fd0922 0x205c5f18802805f 0x2c28c802f0f2e 0x2401085fd037e) (w 0x2e007801f003a 0x1004004891b0fbd 0x7400580630f9e 0x30fa005c01f0012)) (q (w 0x6a010c13301f6 0x3ec6208a8b092a 0x28417f401b8266 0x2964015813303ae) (w 0x5404b82330612 0x24008807d0d22 0x1fc2015c00b001e 0x44005802b002a)))) (q (q (q (w 0x843e1402b8012 0x1401680090d22 0xac16b8a7d0d22 0x2400880310016) (w 0x15cc00d40218056 0x1be44d987891506 0x32c2948233018a 0x2c00280210f26)) (q (w 0xd4459d805e8037 0x864018273013e 0x187403e84cd1005 0x8428f80b48057) (w 0x1e5c005802b102e 0x32010c01b0fda 0x3c3e78401097e 0x131409981228057))) (q (q (w 0x1f3c29587ed1012 0x205c01585f30bfa 0x6c3cb8021004a 0xb2c014400b8016) (w 0x1c0138519058a 0x50422280090272 0x201a00dc0a3001e 0xa940068b470386)) (q (w 0x111400d81290fc6 0x6e00780090022 0x1f8a010c16f0f15 0x6c010801502de) (w 0x24008800b0c82 0xb541fc807a802b 0x4cc5da84bf0e5e 0x7ac0b480228037))))))) (q (q (q (q (q (q (w 0x86007814102ce 0xafc1cf8b7d0035 0x20243cb80070266 0x1400480150fbe) (w 0xd4137400b8016 0x524520812a802b 0x2429d8c7b10a6 0x1f5408883528037)) (q (w 0x176400481d50aaa 0x264c176813a8047 0x2a0c26c856b08f2 0x18f42f983bf0466) (w 0x100401187e30b8a 0x240ea801b0f86 0x34099800f0bb2 0x18fc10e401b801e))) (q (q (w 0x8e004861d0046 0x17144ef83bd0f85 0x17f400480230fc6 0x5200dc00b0036) (w 0x6a200ac00f0012 0x23042ec800706a6 0x8e005801b05ae 0x1c4409b8b5b02ad)) (q (w 0x1afc50480e703c6 0x8c63d8bdb03da 0x2400680070352 0x3c00d800b0bb2) (w 0x277402a89de8047 0x2c01185fd004b 0x9440a6826a8053 0x840db820f023a)))) (q (q (q (w 0x2b400c807302ce 0x2c1178141142a 0x8bc00a82a7001e 0x162c007800b0282) (w 0x4cc00d80230052 0x31ec14d80248033 0x6e00c800b0012 0x17640778c1d0b39)) (q (w 0x1e443c4851d0802 0xd4c119801b142a 0x1362005c0190016 0x2400580218242) (w 0x6400d87890802 0xa6c010400b8266 0x1e2400484010016 0x2e09980190036))) (q (q (w 0xe4a00cc00f02c5 0x3c219401b801e 0x8e007812e8043 0x17fa012c00f08b5) (w 0x3c0794029801e 0x36007800c8057 0x1e2016c00f0281 0x3c056402f801e)) (q (w 0xce00780e88063 0x64a01ac00f01fd 0x3c1454037801e 0xe616b80ec801f) (w 0x92c5618ac11039 0x9ec64f85a90b56 0x8840d8816b0502 0xb5c24181150072))))) (q (q (q (q (w 0x5c62484348077 0x88455583991522 0x5ac0bc817b0362 0x4c3fc403f85ae) (w 0x4e63d87f901ba 0xb14013860f0029 0x12da00ac02d011a 0x1fcc019803b007e)) (q (w 0x1f1c00a80270a4e 0xd4c00e87f90c82 0x1f5c30e8005005a 0x2c16b87f50012) (w 0x1f1c0098380802b 0x5b2009c4450016 0x10c21880170b56 0xe41cc82bb0556))) (q (q (w 0x8cc009852b19a6 0x1874002800d002a 0xb5c3fa80090fae 0x662002c0d90016) (w 0x1600280138016 0x1ff200ac15f0fbd 0x2400587f90022 0xd4c0cc4011800a)) (q (w 0x2ca00bc0110016 0x4450a87f30a3e 0x2c3fe84c5002e 0x2c3c78013000a) (w 0x15645c48a0a800b 0xc4043400b8c02 0x46002802d0052 0x42009c005006e)))) (q (q (q (w 0xb400085190006 0x600f8005006a 0x4403982110361 0x8c0028183005a) (w 0x52001c005006a 0x41c3eb87d51336 0xbc13887d70922 0xc3f080050026)) (q (w 0x4c00040038012 0x6408640018006 0x175c01280230036 0x1b41234003800a) (w 0x125466f885b17a2 0x147c119802f127e 0x462b68001000a 0xbc00782bf19f9))) (q (q (w 0xc006400f8bae 0xc00780048007 0x201c0f088168007 0x5400080050056) (w 0xc00f400d8012 0x36010800c801f 0x428f809d0021 0x1e843ec87df002a)) (q (w 0x1401580090fb6 0xf40054011801e 0xbfc16c82d312a6 0x8cc017856d0bce) (w 0x200c40487b7000e 0xac007801102de 0x3c0068001000a 0x242bd4001800a)))))) (q (q (w 0x662004c0050002 0x3c00480bb0006 0x1f4a005c005005e 0xbc5ae80211282) (w 0x122400580050002 0x6640078009000e 0x6 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h14 h15 h28 h32 h44 h56 h58 h59 h64 h75 h76 h78 h79 h92 h108 h112 h114 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4149,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1133 21),(R u56 Z2028 56),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z182 76),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2335,Z3496⟩,⟨(R u79 Z656 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3907⟩,⟨Z962,(R u37 Z1873 37),Z2851,Z4048⟩⟩,⟨⟨(R u65 Z31 65),Z1182,(R u121 Z2096 121),Z3226⟩,⟨(R Z349 u69 69),(R u85 Z1481 85),(R (R Z2378 u78 78) u112 112),Z3613⟩,⟨(R u79 Z765 79),Z1749,Z2655,Z3990⟩,⟨Z995,(R u101 Z1898 101),(R u57 Z2923 57),Z4081⟩⟩,⟨⟨(R u65 Z69 65),Z1235,(R Z2168 u122 122),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨(R u65 Z440 65),Z1518,Z2425,Z3689⟩,⟨(R u21 (R u1 Z849 1) 21),Z1782,Z2693,Z4008⟩,⟨(R u21 Z1048 21),(R u101 Z1937 101),(R u121 Z2944 121),Z4102⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3372⟩,⟨(R u76 Z499 76),(R u79 Z1591 79),(R u114 Z2579 114),Z3823⟩,⟨(R u114 Z925 114),Z1814,(R u114 Z2796 114),Z4028⟩,⟨(R u21 Z1080 21),(R u101 Z1986 101),(R (R (R Z3102 u92 92) u108 108) u122 122),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4156,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1143 21),Z2033,Z3187⟩,⟨(R u76 Z187 76),(R (R Z1391 u75 75) u92 92),Z2341,Z3503⟩,⟨(R u14 Z674 14),(R u37 (R u1 Z1677 1) 37),Z2630,Z3912⟩,⟨Z970,(R u37 Z1879 37),(R Z2856 u120 120),Z4053⟩⟩,⟨⟨(R u1 Z37 1),(R u32 Z1193 32),(R u121 Z2109 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z400,(R u32 Z1501 32),Z2383,Z3641⟩,⟨(R u79 (R Z775 u75 75) 79),(R u114 Z1754 114),(R u56 Z2665 56),Z3994⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1906 37),(R u57 Z2927 57),(R Z4085 u112 112)⟩⟩,⟨⟨Z88,(R u57 Z1248 57),Z2188,Z3319⟩,⟨Z459,Z1544,(R Z2429 u112 112),Z3754⟩,⟨(R u85 (R u65 Z875 65) 85),Z1791,(R u37 (R u21 Z2716 21) 37),Z4014⟩,⟨(R u85 Z1061 85),Z1957,(R u121 Z3028 121),Z4107⟩⟩,⟨⟨Z157,(R (R Z1337 u92 92) u122 122),(R u37 Z2290 37),Z3412⟩,⟨Z528,Z1597,(R (R u114 Z2589 114) u122 122),Z3867⟩,⟨Z930,Z1821,(R Z2803 u120 120),Z4033⟩,⟨(R u85 Z1103 85),(R u101 Z1996 101),(R u57 Z3111 57),Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4160,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1157 85),(R (R Z2061 u112 112) u120 120),Z3200⟩,⟨(R (R Z298 u69 69) u78 78),(R u21 Z1449 21),(R u14 Z2345 14),Z3519⟩,⟨(R u14 Z684 14),(R u101 (R u65 Z1703 65) 101),Z2643,Z3917⟩,⟨Z981,(R u37 (R Z1888 u5 5) 37),(R u56 Z2872 56),Z4058⟩⟩,⟨⟨(R u1 Z44 1),(R u32 Z1199 32),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3258⟩,⟨Z404,Z1507,Z2390,Z3647⟩,⟨(R u14 Z792 14),(R u114 Z1758 114),(R u114 Z2676 114),Z3998⟩,⟨(R Z1036 u92 92),(R u37 Z1911 37),(R u121 Z2936 121),Z4091⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u14 Z476 14),(R u32 Z1554 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3767⟩,⟨Z900,Z1799,(R u101 (R u85 Z2742 85) 101),Z4018⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),(R u121 Z3038 121),Z4112⟩⟩,⟨⟨(R u76 Z172 76),Z1341,(R u101 Z2316 101),Z3427⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u32 Z1608 32),Z2594,Z3898⟩,⟨Z943,(R (R Z1842 u44 44) u164 164),(R u56 Z2813 56),Z4038⟩,⟨(R u85 Z1107 85),Z2009,Z3129,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4167,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1168 85),(R u57 Z2074 57),(R Z3209 u122 122)⟩,⟨(R u79 Z335 79),(R u21 Z1461 21),(R u14 Z2349 14),Z3525⟩,⟨(R (R u14 Z692 14) u142 142),Z1727,Z2647,Z3984⟩,⟨Z985,(R u101 Z1892 101),(R (R u56 Z2882 56) u184 184),Z4063⟩⟩,⟨⟨(R u65 Z65 65),Z1214,Z2161,Z3262⟩,⟨(R u1 Z414 1),(R u32 Z1513 32),(R Z2408 u15 15),Z3663⟩,⟨Z830,Z1771,Z2683,Z4004⟩,⟨(R Z1040 u92 92),(R u101 Z1933 101),(R u121 Z2940 121),Z4098⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1280 121),(R (R Z2220 u75 75) u108 108),Z3328⟩,⟨(R Z483 u12 12),(R u32 Z1562 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810⟩,⟨Z921,Z1809,(R u56 Z2767 56),Z4023⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),Z3052,Z4117⟩⟩,⟨⟨(R u76 Z178 76),Z1358,Z2329,Z3488⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2613,Z3902⟩,⟨Z954,(R Z1866 u108 108),Z2824,Z4043⟩,⟨(R u85 Z1111 85),(R u56 Z2019 56),(R u121 Z3143 121),(R Z4138 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4151,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1140 21),Z2029,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z184 76),(R (R Z1388 u75 75) u92 92),(R u14 Z2336 14),Z3498⟩,⟨(R u79 Z657 79),Z1659,(R (R Z2620 u59 59) u179 179),Z3908⟩,⟨Z967,(R u37 Z1874 37),Z2852,Z4049⟩⟩,⟨⟨(R u65 Z32 65),(R u32 Z1187 32),(R u121 Z2100 121),Z3231⟩,⟨Z369,(R u85 Z1487 85),(R (R Z2379 u78 78) u112 112),Z3632⟩,⟨(R u79 (R Z771 u75 75) 79),(R u114 Z1750 114),Z2656,Z3991⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1901 101),(R u57 Z2924 57),Z4082⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1239 57),(R (R Z2169 u108 108) u122 122),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨(R u65 Z441 65),(R u14 Z1519 14),(R u79 Z2426 79),Z3750⟩,⟨(R u85 (R u65 Z862 65) 85),Z1785,(R Z2698 u120 120),Z4011⟩,⟨(R u21 Z1057 21),(R u101 Z1938 101),(R (R u121 Z2945 121) u122 122),Z4103⟩⟩,⟨⟨(R Z139 u75 75),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3378⟩,⟨(R u76 Z500 76),Z1592,(R u114 Z2583 114),Z3854⟩,⟨(R u114 Z927 114),Z1817,(R u114 Z2797 114),Z4029⟩,⟨(R u21 Z1081 21),(R u101 Z1987 101),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4157,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1144 21),Z2044,Z3192⟩,⟨(R u14 Z261 14),(R (R Z1392 u75 75) u92 92),(R u14 Z2342 14),Z3505⟩,⟨(R u14 Z675 14),(R u37 (R u1 Z1678 1) 37),Z2639,Z3913⟩,⟨Z971,(R u37 Z1880 37),(R u56 Z2862 56),Z4054⟩⟩,⟨⟨(R u1 Z38 1),(R u56 Z1195 56),Z2117,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z401,(R u32 (R u14 Z1503 14) 32),Z2385,Z3642⟩,⟨(R u79 (R Z776 u75 75) 79),(R u114 Z1755 114),(R u56 Z2666 56),Z3995⟩,⟨Z1019,(R u37 Z1907 37),(R u57 Z2928 57),(R Z4086 u112 112)⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1251 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3320⟩,⟨(R u14 Z465 14),(R (R Z1547 u78 78) u96 96),Z2437,Z3756⟩,⟨Z883,Z1796,(R u37 (R u21 Z2719 21) 37),Z4015⟩,⟨(R u85 Z1062 85),Z1958,(R u121 Z3029 121),Z4108⟩⟩,⟨⟨Z160,(R (R Z1338 u92 92) u122 122),(R Z2299 u173 173),Z3417⟩,⟨Z532,(R u79 Z1598 79),(R (R u114 Z2591 114) u122 122),Z3868⟩,⟨Z936,Z1822,Z2806,Z4034⟩,⟨(R u85 Z1104 85),(R u101 Z1997 101),(R u57 Z3112 57),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4161,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1159 85),Z2064,(R Z3205 u122 122)⟩,⟨(R (R Z322 u5 5) u15 15),(R u21 Z1452 21),Z2346,Z3521⟩,⟨(R u14 Z687 14),(R u101 (R u65 Z1704 65) 101),Z2644,Z3981⟩,⟨Z982,(R u101 Z1889 101),(R u56 Z2875 56),Z4059⟩⟩,⟨⟨(R u1 Z45 1),(R u56 (R u32 Z1200 32) 56),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3259⟩,⟨Z405,(R u14 Z1510 14),Z2394,Z3649⟩,⟨(R u32 (R u14 Z793 14) 32),Z1760,(R u114 Z2677 114),(R Z3999 u112 112)⟩,⟨(R Z1037 u92 92),(R u37 Z1912 37),(R u121 Z2937 121),Z4092⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1271 121),(R Z2217 u108 108),Z3325⟩,⟨(R u14 Z477 14),(R u32 Z1557 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3769⟩,⟨(R Z906 u50 50),Z1800,(R u101 (R u85 Z2745 85) 101),Z4020⟩,⟨(R u85 Z1068 85),(R u37 Z1969 37),(R u121 Z3039 121),Z4113⟩⟩,⟨⟨(R u76 Z175 76),Z1352,(R u101 Z2317 101),Z3428⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u32 Z1609 32),Z2600,Z3899⟩,⟨Z944,(R (R Z1843 u44 44) u164 164),(R u56 Z2814 56),Z4039⟩,⟨(R u85 Z1108 85),Z2011,(R u121 Z3132 121),(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1169 85),(R u57 Z2076 57),(R Z3210 u122 122)⟩,⟨(R u79 Z343 79),(R Z1470 u157 157),Z2361,Z3557⟩,⟨(R (R u14 Z693 14) u142 142),Z1730,(R u56 Z2652 56),Z3985⟩,⟨Z988,(R u101 Z1894 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4064⟩⟩,⟨⟨(R u65 Z66 65),Z1220,(R (R Z2164 u108 108) u122 122),Z3263⟩,⟨(R u1 Z420 1),(R u32 (R u14 Z1514 14) 32),Z2420,Z3665⟩,⟨(R u21 (R u1 Z836 1) 21),Z1772,(R u114 Z2687 114),Z4005⟩,⟨(R Z1041 u92 92),(R u101 Z1934 101),(R u121 Z2941 121),Z4099⟩⟩,⟨⟨(R u65 Z118 65),Z1282,(R (R Z2221 u75 75) u108 108),Z3351⟩,⟨(R u76 Z488 76),Z1566,Z2488,Z3816⟩,⟨(R u114 Z922 114),Z1810,(R u56 Z2768 56),Z4024⟩,⟨Z1076,(R u37 Z1974 37),(R (R Z3099 u108 108) u122 122),Z4118⟩⟩,⟨⟨Z179,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2330,Z3489⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3904⟩,⟨Z956,(R Z1868 u108 108),Z2832,Z4044⟩,⟨Z1129,Z2022,(R u121 Z3144 121),(R Z4139 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4152,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1141 21),(R u56 Z2030 56),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z185 76),(R Z1389 u92 92),(R u14 Z2339 14),Z3500⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1666 1) 37),Z2626,(R Z3909 u112 112)⟩,⟨Z968,(R u37 Z1875 37),(R Z2853 u120 120),Z4051⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u56 Z1189 56),(R u121 Z2102 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z379 u136 136),Z1496,(R (R Z2381 u78 78) u112 112),Z3635⟩,⟨(R u79 (R Z772 u75 75) 79),(R u114 Z1752 114),Z2657,Z3992⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),Z4083⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),Z2170,Z3317⟩,⟨(R u65 Z450 65),(R u14 Z1520 14),(R u79 Z2427 79),Z3752⟩,⟨(R u85 (R u65 Z868 65) 85),Z1787,Z2700,Z4012⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R u121 Z3026 121),Z4104⟩⟩,⟨⟨Z141,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3380⟩,⟨(R u76 Z501 76),(R u79 Z1595 79),(R u114 Z2586 114),Z3865⟩,⟨(R u114 Z928 114),Z1818,(R u114 Z2798 114),Z4031⟩,⟨(R u21 Z1083 21),(R u101 Z1988 101),Z3105,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4158,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1154 u151 151),Z2050,Z3198⟩,⟨(R Z270 u5 5),(R Z1393 u75 75),Z2343,Z3506⟩,⟨(R u14 Z677 14),(R u101 (R u65 Z1692 65) 101),Z2641,Z3915⟩,⟨Z972,(R u37 Z1882 37),(R u56 Z2863 56),Z4055⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1196 32),Z2135,Z3245⟩,⟨Z402,(R u32 Z1504 32),Z2387,Z3644⟩,⟨Z777,Z1756,Z2667,Z3996⟩,⟨Z1025,(R u37 Z1908 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4089⟩⟩,⟨⟨(R u1 Z91 1),Z1256,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3321⟩,⟨(R u14 Z466 14),(R (R Z1550 u78 78) u96 96),Z2439,Z3757⟩,⟨Z894,Z1797,(R u37 (R u21 Z2720 21) 37),Z4016⟩,⟨(R u85 Z1064 85),(R u37 Z1959 37),(R u121 Z3036 121),Z4109⟩⟩,⟨⟨(R Z162 u12 12),(R Z1339 u122 122),(R u101 Z2304 101),Z3424⟩,⟨(R (R Z533 u12 12) u15 15),(R u79 Z1599 79),(R (R u114 Z2592 114) u122 122),Z3870⟩,⟨Z941,Z1831,(R u56 Z2811 56),Z4036⟩,⟨(R u85 Z1105 85),(R u101 Z1998 101),(R u57 Z3117 57),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4165,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1166 85),(R u57 Z2067 57),(R Z3206 u122 122)⟩,⟨(R u79 Z331 79),(R u21 Z1456 21),(R u14 Z2347 14),Z3522⟩,⟨(R u14 Z690 14),Z1712,Z2645,Z3982⟩,⟨Z983,(R u101 Z1890 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4060⟩⟩,⟨⟨(R u65 Z63 65),(R u56 Z1201 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3260⟩,⟨Z406,(R u32 Z1511 32),Z2399,Z3651⟩,⟨(R u32 Z797 32),Z1765,Z2681,(R Z4000 u112 112)⟩,⟨Z1038,(R u37 Z1913 37),(R u121 Z2938 121),Z4094⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1274 121),(R (R Z2218 u75 75) u108 108),Z3326⟩,⟨(R u14 Z478 14),(R u32 Z1558 32),(R (R Z2459 u64 64) u176 176),Z3773⟩,⟨(R Z908 u50 50),Z1801,(R u101 (R u85 Z2746 85) 101),Z4021⟩,⟨(R u85 Z1069 85),(R u37 Z1970 37),(R u121 Z3040 121),Z4114⟩⟩,⟨⟨(R u76 Z176 76),Z1353,(R u101 Z2320 101),Z3430⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R u32 Z1614 32),Z2604,Z3900⟩,⟨Z945,(R (R Z1844 u44 44) u164 164),(R u56 Z2815 56),Z4040⟩,⟨(R u85 Z1109 85),Z2016,(R u121 Z3137 121),(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1170 85),(R u57 Z2080 57),Z3211⟩,⟨(R u79 Z344 79),(R u85 Z1475 85),Z2372,Z3560⟩,⟨(R (R u14 Z695 14) u142 142),(R Z1735 u50 50),(R u56 Z2653 56),Z3986⟩,⟨Z989,(R u101 Z1895 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4079⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1230 u96 96) u120 120),(R (R Z2166 u108 108) u122 122),Z3291⟩,⟨(R u1 Z421 1),(R u32 Z1515 32),(R u79 Z2421 79),Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),Z1773,(R u114 Z2688 114),Z4006⟩,⟨(R u21 Z1044 21),(R u101 Z1935 101),(R u121 Z2942 121),Z4100⟩⟩,⟨⟨(R u65 Z126 65),Z1288,(R Z2222 u75 75),Z3352⟩,⟨(R u76 Z489 76),Z1571,(R Z2511 u50 50),Z3817⟩,⟨Z923,Z1811,(R u56 Z2769 56),(R Z4025 u112 112)⟩,⟨(R u21 Z1077 21),(R Z1983 u167 167),(R (R Z3100 u92 92) u122 122),Z4119⟩⟩,⟨⟨Z180,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2332,Z3491⟩,⟨Z618,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3905⟩,⟨Z957,(R Z1869 u108 108),Z2849,Z4045⟩,⟨(R u21 Z1130 21),(R u56 Z2023 56),Z3158,(R Z4140 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4153,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1142 21),(R u56 Z2031 56),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z186,(R (R Z1390 u75 75) u92 92),Z2340,Z3501⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1672 1) 37),Z2627,Z3911⟩,⟨Z969,(R u37 Z1876 37),(R Z2855 u120 120),Z4052⟩⟩,⟨⟨Z35,(R u56 (R u32 Z1191 32) 56),(R u121 Z2106 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z399,Z1500,Z2382,Z3639⟩,⟨(R u79 (R Z773 u75 75) 79),Z1753,(R u56 Z2664 56),Z3993⟩,⟨(R (R Z1014 u28 28) u148 148),Z1905,(R u57 Z2926 57),Z4084⟩⟩,⟨⟨Z87,(R u57 Z1245 57),Z2183,Z3318⟩,⟨(R Z455 u75 75),Z1533,(R u79 Z2428 79),Z3753⟩,⟨(R u85 (R u65 Z873 65) 85),Z1788,(R u37 (R u21 Z2710 21) 37),Z4013⟩,⟨(R u85 Z1060 85),(R u101 Z1940 101),(R u121 Z3027 121),(R Z4105 u112 112)⟩⟩,⟨⟨Z151,(R (R Z1336 u92 92) u122 122),(R u37 Z2287 37),Z3384⟩,⟨Z505,(R u79 Z1596 79),(R (R u114 Z2588 114) u122 122),Z3866⟩,⟨(R u114 Z929 114),Z1819,Z2799,Z4032⟩,⟨(R u21 Z1085 21),(R u101 Z1995 101),(R u57 Z3106 57),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4159,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1156 85),(R (R Z2058 u112 112) u120 120),Z3199⟩,⟨Z285,Z1447,(R u14 Z2344 14),Z3517⟩,⟨(R u14 Z683 14),(R u101 (R u65 Z1698 65) 101),Z2642,Z3916⟩,⟨Z980,(R u37 Z1885 37),(R u56 Z2869 56),(R Z4056 u112 112)⟩⟩,⟨⟨(R u1 Z43 1),(R u56 (R u32 Z1197 32) 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3247⟩,⟨Z403,(R u14 Z1506 14),Z2388,Z3645⟩,⟨(R u32 (R u14 Z791 14) 32),(R u114 Z1757 114),(R u114 Z2675 114),Z3997⟩,⟨Z1031,(R u37 Z1910 37),(R u121 Z2935 121),Z4090⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1265 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3322⟩,⟨Z469,Z1553,Z2444,Z3765⟩,⟨Z897,Z1798,(R u101 (R u85 Z2736 85) 101),Z4017⟩,⟨(R u85 Z1065 85),(R u37 Z1960 37),(R u121 Z3037 121),Z4111⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z1340 u92 92) u122 122),(R u101 Z2311 101),Z3425⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1601 u96 96),(R (R u114 Z2593 114) u122 122),Z3871⟩,⟨Z942,(R (R Z1839 u44 44) u164 164),(R u56 Z2812 56),Z4037⟩,⟨(R u85 Z1106 85),(R u101 Z2000 101),(R u57 Z3118 57),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4166,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1167 85),(R u57 Z2070 57),(R Z3207 u122 122)⟩,⟨(R u79 Z334 79),(R u21 Z1458 21),(R u14 Z2348 14),Z3524⟩,⟨(R u14 Z691 14),Z1723,Z2646,Z3983⟩,⟨Z984,(R u101 Z1891 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4062⟩⟩,⟨⟨(R u65 Z64 65),(R u56 (R u32 Z1202 32) 56),Z2150,Z3261⟩,⟨(R u1 Z408 1),(R u32 (R u14 Z1512 14) 32),(R Z2406 u15 15),Z3661⟩,⟨(R u79 (R u76 Z808 76) 79),Z1770,Z2682,Z4003⟩,⟨(R Z1039 u92 92),(R u101 Z1932 101),(R u121 Z2939 121),Z4097⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1277 121),(R (R Z2219 u75 75) u108 108),Z3327⟩,⟨Z479,(R u32 Z1560 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3774⟩,⟨Z920,Z1808,Z2753,Z4022⟩,⟨(R u85 Z1073 85),(R u37 Z1971 37),(R u121 Z3041 121),(R Z4115 u112 112)⟩⟩,⟨⟨Z177,Z1355,Z2325,Z3445⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R u32 Z1620 32),Z2606,Z3901⟩,⟨Z946,(R Z1865 u108 108),Z2823,(R Z4041 u112 112)⟩,⟨(R u85 Z1110 85),(R u56 Z2017 56),(R u121 Z3138 121),(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1171 85),(R u121 Z2093 121),Z3225⟩,⟨(R u79 Z346 79),(R u85 Z1478 85),(R (R Z2377 u78 78) u112 112),Z3610⟩,⟨(R u79 Z760 79),(R Z1737 u50 50),(R u56 Z2654 56),Z3989⟩,⟨Z990,(R u101 Z1896 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4080⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1232 u96 96) u120 120),(R (R Z2167 u108 108) u122 122),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨(R u65 Z437 65),(R u32 (R u14 Z1516 14) 32),(R u79 Z2424 79),Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),Z1774,(R u114 Z2689 114),Z4007⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),(R u121 Z2943 121),Z4101⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2276,Z3359⟩,⟨Z495,(R Z1579 u15 15),(R u121 (R u114 Z2516 114) 121),Z3820⟩,⟨(R u114 Z924 114),Z1813,(R Z2778 u50 50),Z4027⟩,⟨(R u21 Z1078 21),(R u101 Z1985 101),(R (R (R Z3101 u92 92) u108 108) u122 122),Z4121⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u14 Z2333 14),Z3495⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3906⟩,⟨Z959,(R Z1870 u108 108),Z2850,Z4047⟩,⟨(R u21 Z1131 21),(R u56 Z2025 56),Z3168,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
