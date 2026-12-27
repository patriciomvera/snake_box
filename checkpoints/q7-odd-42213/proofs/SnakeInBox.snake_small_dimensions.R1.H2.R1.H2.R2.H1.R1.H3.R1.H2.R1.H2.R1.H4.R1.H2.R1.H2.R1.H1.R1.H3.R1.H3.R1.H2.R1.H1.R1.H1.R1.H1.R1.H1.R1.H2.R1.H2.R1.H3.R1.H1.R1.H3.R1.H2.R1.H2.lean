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
private def s2610983 : Store4 := (node (node (node (node (node (lf 57349) (lf 954875284611965122) (lf 60480119504944) (lf 16912449643)) (node (lf 811043) (lf 7449862223) (lf 69827176546398) (lf 811043)) (node (lf 15906349229) (lf 14698569883) (lf 3162467) (lf 15906349229)) (node (lf 1548349) (lf 131407143297191) (lf 13087703092) (lf 1548349))) (node (node (lf 1630343) (lf 127008023109831) (lf 1859795) (lf 1630343)) (node (lf 1368103) (lf 14027448521) (lf 3187075) (lf 1368103)) (node (lf 3288719401) (lf 1826911) (lf 13087408144) (lf 3288719401)) (node (lf 8389107757) (lf 7047028777) (lf 12214689846) (lf 8389107757))) (node (node (lf 13892706439) (lf 876623) (lf 140754200477928) (lf 13892706439)) (node (lf 127005875364007) (lf 14430134419) (lf 3211559) (lf 127005875364007)) (node (lf 92484965266054652776169490) (lf 17114587355) (lf 1597603) (lf 92484965266054652776169490)) (node (lf 17114325179) (lf 1941739) (lf 16912449603) (lf 17114325179))) (node (node (lf 1252047976952643590) (lf 7315497029) (lf 2072701) (lf 1252047976952643590)) (node (lf 1417379) (lf 1108007568553951430) (lf 3293509) (lf 1417379)) (node (lf 34088551858198) (lf 129757943185572) (lf 17046986878) (lf 34088551858198)) (node (lf 680003) (lf 7449927727) (lf 136353669906516) (lf 680003)))) (node (node (node (lf 1204359) (lf 43435608825863) (lf 1007667) (lf 138555109113976)) (node (lf 1859747) (lf 14966989007) (lf 9445881521099734106334) (lf 1859747)) (node (lf 4228243495) (lf 68725718605909) (lf 3309933) (lf 4228243495)) (node (lf 4094124085) (lf 9076843046387410583718) (lf 126455917625396) (lf 4094124085))) (node (node (lf 1187975) (lf 1646665) (lf 17114800375) (lf 1187975)) (node (lf 56628540153895) (lf 14027399313) (lf 3252619) (lf 56628540153895)) (node (lf 401453) (lf 1576329145188302926) (lf 126453501706256) (lf 401453)) (node (lf 138551150198956) (lf 15638257833) (lf 139650191573046) (lf 138551150198956))) (node (node (lf 369322658980085779) (lf 1679555) (lf 2056315) (lf 369322658980085779)) (node (lf 1384489) (lf 6174711890) (lf 3326247) (lf 1384489)) (node (lf 12550824083) (lf 17248788689) (lf 14228414548) (lf 12550824083)) (node (lf 17114325167) (lf 1941613) (lf 116561655005256) (lf 17114325167))) (node (node (lf 6241624091) (lf 15906513101) (lf 68727664771132) (lf 6241624091)) (node (lf 1925295) (lf 135254830145734) (lf 3162443) (lf 1925295)) (node (lf 1107989974220161190) (lf 1892455) (lf 13087604776) (lf 1107989974220161190)) (node (lf 1728707) (lf 69826438291503) (lf 14362173526) (lf 1728707)))) (node (node (node (lf 1597587) (lf 56630687883271) (lf 67076786634802) (lf 1597587)) (node (lf 29140078338053) (lf 13893165199) (lf 9445881518900173848766) (lf 29140078338053)) (node (lf 7449600047) (lf 6241820749) (lf 3162491) (lf 7449600047)) (node (lf 499765) (lf 8121032807) (lf 138550545711156) (lf 499765))) (node (node (lf 1384593) (lf 57179973951558) (lf 17114783975) (lf 1384593)) (node (lf 88858040197222780681601030) (lf 6107603027) (lf 3350935) (lf 88858040197222780681601030)) (node (lf 401425) (lf 14967038159) (lf 11274616867) (lf 401425)) (node (lf 4228309039) (lf 16712016041) (lf 14228676692) (lf 4228309039))) (node (node (lf 1482899) (lf 1925327) (lf 8523833435) (lf 1482899)) (node (lf 57177826205734) (lf 120960574963908) (lf 3260715) (lf 57177826205734)) (node (lf 4026966066) (lf 140752388325584) (lf 15436374118) (lf 4026966066)) (node (lf 34088887386144) (lf 13429788191944845393964) (lf 15772221512) (lf 34088887386144))) (node (node (lf 14899724442) (lf 8707854109071898083468) (lf 1153060609606910172) (lf 14899724442)) (node (lf 1417261) (lf 8255152219) (lf 3342667) (lf 1417261)) (node (lf 1107989974220161190) (lf 495453140528414758) (lf 126455112319016) (lf 1107989974220161190)) (node (lf 42336097181701) (lf 1076488969238724782) (lf 139652339056726) (lf 42336097181701)))) (node (node (node (lf 2617434119) (lf 127007486189767) (lf 2023603) (lf 2617434119)) (node (lf 11611218085) (lf 5436465225) (lf 17249067257) (lf 11611218085)) (node (lf 16040452263) (lf 14832804045) (lf 10939924496) (lf 16040452263)) (node (lf 1024061) (lf 66527500754985) (lf 109963377180726) (lf 1024061))) (node (node (lf 112711552868493) (lf 1044949476249747652) (lf 16577781943) (lf 112711552868493)) (node (lf 127005338443943) (lf 14430150867) (lf 3178789) (lf 127005338443943)) (node (lf 3959857203) (lf 1827023) (lf 12214255651) (lf 3959857203)) (node (lf 69823216672815) (lf 893035) (lf 1925187) (lf 69823216672815))) (node (node (lf 14228553874) (lf 1679437) (lf 16980599003) (lf 14228553874)) (node (lf 385069) (lf 51682885648454) (lf 3277119) (lf 385069)) (node (lf 1499191) (lf 13060772241828601151522) (lf 16644333688) (lf 1499191)) (node (lf 4026925088) (lf 1135037413930401964) (lf 117661971955796) (lf 4026925088))) (node (node (lf 1335331) (lf 7449747535) (lf 1153060608667254972) (lf 1335331)) (node (lf 7315234853) (lf 14967087323) (lf 3211615) (lf 7315234853)) (node (lf 12685107355) (lf 135805726957799) (lf 138549740404776) (lf 12685107355)) (node (lf 11953868503918561476612) (lf 7315529777) (lf 138553901154406) (lf 11953868503918561476612))))) (node (node (node (node (lf 155653) (lf 1630279) (lf 59380607877168) (lf 16913358972)) (node (lf 1351843) (lf 7449731087) (lf 69827176546366) (lf 1351843)) (node (lf 3288719399) (lf 16846119067) (lf 3228003) (lf 3288719399)) (node (lf 4094124085) (lf 9076870068535266394310) (lf 109963242962996) (lf 4094124085))) (node (node (lf 11208351879) (lf 127008023044231) (lf 1859763) (lf 11208351879)) (node (lf 30239724216359) (lf 14027448465) (lf 3195139) (lf 30239724216359)) (node (lf 3288719401) (lf 69825364451415) (lf 109960827043856) (lf 3288719401)) (node (lf 139100906021045) (lf 66527500509225) (lf 15772074038) (lf 139100906021045))) (node (node (lf 927837190414786694) (lf 876635) (lf 17181909238) (lf 927837190414786694)) (node (lf 127005875298439) (lf 8043744303020015894674) (lf 3227943) (lf 127005875298439)) (node (lf 12282405043) (lf 140202699579599) (lf 13422362659) (lf 12282405043)) (node (lf 12819292335) (lf 1958123) (lf 16913031292) (lf 12819292335))) (node (node (lf 119859250946194) (lf 7315628109) (lf 68727731888189) (lf 119859250946194)) (node (lf 1925293) (lf 122060220809414) (lf 3342661) (lf 1925293)) (node (lf 30239925518358) (lf 127558517031076) (lf 98967321215016) (lf 30239925518358)) (node (lf 811075) (lf 8523735119) (lf 138552693194836) (lf 811075)))) (node (node (node (lf 1335431) (lf 56630687899719) (lf 811091) (lf 139654620758136)) (node (lf 1351717) (lf 16040730831) (lf 9445881521099734106302) (lf 1351717)) (node (lf 3154436111) (lf 6241869909) (lf 3342701) (lf 3154436111)) (node (lf 68723570860085) (lf 9076870068535266164902) (lf 12080472116) (lf 68723570860085))) (node (node (lf 13490069639) (lf 44535120453701) (lf 16712130791) (lf 13490069639)) (node (lf 56627600613383) (lf 941365585509941392) (lf 3293443) (lf 56627600613383)) (node (lf 3288670225) (lf 14967070935) (lf 15771762704) (lf 3288670225)) (node (lf 1564735) (lf 136904835915945) (lf 13422362691) (lf 1564735))) (node (node (lf 1728659) (lf 1794253) (lf 8523849851) (lf 1728659)) (node (lf 26940786663461) (lf 5704925252) (lf 3162411) (lf 26940786663461)) (node (lf 6863008549520194945170) (lf 140752388325584) (lf 14362001443) (lf 6863008549520194945170)) (node (lf 1144019321196298414) (lf 8389501005) (lf 117661166649416) (lf 1144019321196298414))) (node (node (lf 6241624097) (lf 14832738501) (lf 563017030879117372) (lf 6241624097)) (node (lf 1532067) (lf 1108007568553951430) (lf 3195211) (lf 1532067)) (node (lf 135252682399922) (lf 56631493189671) (lf 109962437656616) (lf 135252682399922)) (node (lf 1859779) (lf 140203773452495) (lf 15772336214) (lf 1859779)))) (node (node (node (lf 106663500726406) (lf 98530627489893313900199942) (lf 2056439) (lf 106663500726406)) (node (lf 10773096719422698307588) (lf 16040845519) (lf 9408965512754617893054) (lf 10773096719422698307588)) (node (lf 4058562945784431820814) (lf 8389369941) (lf 3187075) (lf 4058562945784431820814)) (node (lf 8389107765) (lf 7047274569) (lf 139650057355316) (lf 8389107765))) (node (node (lf 1646737) (lf 57179973951556) (lf 17114783959) (lf 1646737)) (node (lf 88859811084653856798556166) (lf 5704933395) (lf 3211543) (lf 88859811084653856798556166)) (node (lf 97318457409680) (lf 17114587351) (lf 11275624488) (lf 97318457409680)) (node (lf 8523341879) (lf 15638012073) (lf 14362894422) (lf 8523341879))) (node (node (lf 1745043) (lf 1794243) (lf 8523833403) (lf 1745043)) (node (lf 57177826205732) (lf 1761367) (lf 3309867) (lf 57177826205732)) (node (lf 3557179428) (lf 17181688016) (lf 1335403) (lf 3557179428)) (node (lf 4161241136) (lf 16980484301) (lf 136352864600136) (lf 4161241136))) (node (node (lf 14899724430) (lf 1695823) (lf 1153060609606910140) (lf 14899724430)) (node (lf 3288703013) (lf 6376087635) (lf 3178833) (lf 3288703013)) (node (lf 4228341811) (lf 468430992672604198) (lf 11275165736) (lf 4228341811)) (node (lf 46734143692805) (lf 1144045712696787118) (lf 15435915366) (lf 46734143692805)))) (node (node (node (lf 4764917767) (lf 127008023060679) (lf 2056419) (lf 4764917767)) (node (lf 12148088997) (lf 5436448841) (lf 17249050873) (lf 12148088997)) (node (lf 16040583343) (lf 16980353237) (lf 92368640737296) (lf 16040583343)) (node (lf 4094074925) (lf 57731273269289) (lf 116560447045686) (lf 4094074925))) (node (node (lf 9731956871) (lf 647245) (lf 16577650871) (lf 9731956871)) (node (lf 100616656707719) (lf 14698586323) (lf 3309861) (lf 100616656707719)) (node (lf 3557187603) (lf 2089183) (lf 12215148598) (lf 3557187603)) (node (lf 11732696719070832541742) (lf 909419) (lf 1925315) (lf 11732696719070832541742))) (node (node (lf 47832446984211) (lf 6241787981) (lf 16980598971) (lf 47832446984211)) (node (lf 483373) (lf 51682885648406) (lf 3350935) (lf 483373)) (node (lf 30239992635415) (lf 1892579) (lf 16912449571) (lf 30239992635415)) (node (lf 1597507) (lf 1957999) (lf 126458065109076) (lf 1597507))) (node (node (lf 303139) (lf 6375989319) (lf 2089087) (lf 303139)) (node (lf 7315365933) (lf 14832853203) (lf 3293535) (lf 7315365933)) (node (lf 12819325083) (lf 131407277777095) (lf 139649252048936) (lf 12819325083)) (node (lf 13758963909) (lf 60480388137040) (lf 139653412798566) (lf 13758963909))))) (node (node (node (node (lf 155655) (lf 47834058006599) (lf 1007715) (lf 17046683755)) (node (lf 1368227) (lf 4058707078566841466894) (lf 69827176415294) (lf 1368227)) (node (lf 4228259887) (lf 9224371956933029675162) (lf 3309923) (lf 4228259887)) (node (lf 499771) (lf 9076870068535266394278) (lf 116560312827956) (lf 499771))) (node (node (lf 13355835527) (lf 7896134315035445444742) (lf 1728691) (lf 13355835527)) (node (lf 56628003282983) (lf 14027432137) (lf 3219847) (lf 56628003282983)) (node (lf 401455) (lf 69825364418639) (lf 116557896908816) (lf 401455)) (node (lf 139100905971885) (lf 16712016103) (lf 136351656640566) (lf 139100905971885))) (node (node (lf 1204243) (lf 12175328519692063703106) (lf 16712122600) (lf 1204243)) (node (lf 6715398561535624495238) (lf 1744981) (lf 3260711) (lf 6715398561535624495238)) (node (lf 12550856883) (lf 17114587351) (lf 13423108168) (lf 12550856883)) (node (lf 140200551833775) (lf 1925347) (lf 17046683715) (lf 140200551833775))) (node (node (lf 4093911067) (lf 14027432133) (lf 68727664902236) (lf 4093911067)) (node (lf 1433763) (lf 135254830145746) (lf 3211591) (lf 1433763)) (node (lf 34088551759894) (lf 129757540286628) (lf 100066832859176) (lf 34088551759894)) (node (lf 1614019) (lf 8523735087) (lf 139652204838996) (lf 1614019)))) (node (node (node (lf 1597575) (lf 47833655336967) (lf 811059) (lf 139654889193596)) (node (lf 29140078370853) (lf 14966972615) (lf 9445881521099733975230) (lf 29140078370853)) (node (lf 7449468967) (lf 8389369947) (lf 3285391) (lf 7449468967)) (node (lf 8389107771) (lf 9076870067985174806694) (lf 15772057652) (lf 8389107771))) (node (node (lf 1384583) (lf 468418346611163204) (lf 16712130775) (lf 1384583)) (node (lf 56628540203047) (lf 1728595) (lf 3318163) (lf 56628540203047)) (node (lf 401449) (lf 17114587355) (lf 136349106503696) (lf 401449)) (node (lf 4228341815) (lf 128108608430249) (lf 13423370312) (lf 4228341815))) (node (node (lf 12013756563) (lf 1695939) (lf 8389615707) (lf 12013756563)) (node (lf 468400752277372964) (lf 6174711876) (lf 3195179) (lf 468400752277372964)) (node (lf 1482805) (lf 14899970256) (lf 14362632278) (lf 1482805)) (node (lf 4228358193) (lf 8389500973) (lf 126457259802696) (lf 4228358193))) (node (node (lf 12751945870) (lf 15906480325) (lf 68726725247036) (lf 12751945870)) (node (lf 1925307) (lf 1794139) (lf 3244363) (lf 1925307)) (node (lf 135252212596902) (lf 61029808136231) (lf 116559507521576) (lf 135252212596902)) (node (lf 1613893) (lf 140203773452463) (lf 136353804124246) (lf 1613893)))) (node (node (node (lf 4630814725) (lf 98531217785703672605851654) (lf 2023651) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 16040714383) (lf 141304359002361) (lf 10773132750418740527108)) (node (lf 12819226791) (lf 14832853205) (lf 3219847) (lf 12819226791)) (node (lf 499757) (lf 7047274537) (lf 12214362166) (lf 499757))) (node (node (lf 13490266257) (lf 114912455614661) (lf 17114783927) (lf 13490266257)) (node (lf 88859811120685952352403462) (lf 6107619411) (lf 3277079) (lf 88859811120685952352403462)) (node (lf 1466419) (lf 1827031) (lf 12080021539) (lf 1466419)) (node (lf 8523341871) (lf 1117020816129196200) (lf 15435874371) (lf 8523341871))) (node (node (lf 14295670931) (lf 1925339) (lf 114248139091603012690067514) (lf 14295670931)) (node (lf 15637749927) (lf 52232641470487) (lf 3326251) (lf 15637749927)) (node (lf 4026966052) (lf 17181671632) (lf 1925283) (lf 4026966052)) (node (lf 4161241120) (lf 16980484269) (lf 138551887888456) (lf 4161241120))) (node (node (lf 122058542629006) (lf 5436465223) (lf 1153060609606779068) (lf 122058542629006)) (node (lf 4094042157) (lf 8255168603) (lf 3293521) (lf 4094042157)) (node (lf 4501284810151336230938) (lf 495453140528185382) (lf 15771959336) (lf 4501284810151336230938)) (node (lf 46734412128261) (lf 7449976913) (lf 15772467302) (lf 46734412128261)))) (node (node (node (lf 4765048839) (lf 118210990497927) (lf 2056403) (lf 4765048839)) (node (lf 12148121765) (lf 5436416017) (lf 141304291885304) (lf 12148121765)) (node (lf 16040452239) (lf 16980353229) (lf 98965710602256) (lf 16040452239)) (node (lf 68723570810925) (lf 8121032777) (lf 117659958689846) (lf 68723570810925))) (node (node (lf 11745239183) (lf 745549) (lf 2039929) (lf 11745239183)) (node (lf 127005875314855) (lf 14295916691) (lf 3326245) (lf 127005875314855)) (node (lf 3959873587) (lf 140202699612375) (lf 1597475) (lf 3959873587)) (node (lf 12819325111) (lf 876643) (lf 16643981379) (lf 12819325111))) (node (node (lf 47832446984199) (lf 7315529805) (lf 17114816731) (lf 47832446984199)) (node (lf 10994736881380318609442) (lf 47834259308566) (lf 3178821) (lf 10994736881380318609442)) (node (lf 34638307581975) (lf 15906709701) (lf 16912769148) (lf 34638307581975)) (node (lf 565315) (lf 8523735143) (lf 14227955796) (lf 565315))) (node (node (lf 319523) (lf 7449731143) (lf 69827243663455) (lf 319523)) (node (lf 12684992677) (lf 14832853147) (lf 3318163) (lf 12684992677)) (node (lf 12550824091) (lf 131407277777063) (lf 100067638165556) (lf 12550824091)) (node (lf 14295834821) (lf 60480388137008) (lf 16643981419) (lf 14295834821))))) (node (node (node (node (lf 9518817198302440767492) (lf 56630151028807) (lf 1007699) (lf 17047576702)) (node (lf 1466531) (lf 14027448519) (lf 69826371108926) (lf 1466531)) (node (lf 7449485359) (lf 1810525) (lf 3342691) (lf 7449485359)) (node (lf 8389107771) (lf 8781695141208057757862) (lf 117659824472116) (lf 8389107771))) (node (node (lf 13356032135) (lf 8486430125394151096454) (lf 1126035161941164210) (lf 13356032135)) (node (lf 30239321546759) (lf 14027432081) (lf 3227907) (lf 30239321546759)) (node (lf 3288703017) (lf 1576312102422495310) (lf 117657408552976) (lf 3288703017)) (node (lf 103916332548268) (lf 15638257865) (lf 138550679928886) (lf 103916332548268))) (node (node (lf 3422740499) (lf 1695949) (lf 17181909224) (lf 3422740499)) (node (lf 8486285992611741450374) (lf 50583239802948) (lf 3309863) (lf 8486285992611741450374)) (node (lf 12282388627) (lf 17114587343) (lf 14227767331) (lf 12282388627)) (node (lf 17114325175) (lf 2056427) (lf 17047249022) (lf 17114325175))) (node (node (lf 6241394715) (lf 14832771277) (lf 68727664902204) (lf 6241394715)) (node (lf 1532079) (lf 135254360342726) (lf 3293511) (lf 1532079)) (node (lf 104465887019174) (lf 129757942939812) (lf 11274838056) (lf 104465887019174)) (node (lf 1630403) (lf 69826438291535) (lf 126458199326806) (lf 1630403)))) (node (node (node (lf 1335443) (lf 56630687948871) (lf 679987) (lf 1335443)) (node (lf 29139809902597) (lf 16040714439) (lf 9445881521099197104318) (lf 29139809902597)) (node (lf 4228243471) (lf 68725718556749) (lf 3252619) (lf 4228243471)) (node (lf 4094074925) (lf 1908841) (lf 136351522422836) (lf 4094074925))) (node (node (lf 1646727) (lf 57179504164932) (lf 16712130743) (lf 1646727)) (node (lf 56628540137479) (lf 5839167571) (lf 3326211) (lf 56628540137479)) (node (lf 3288670225) (lf 1827035) (lf 138548129792016) (lf 3288670225)) (node (lf 8523341883) (lf 16712016073) (lf 14227767363) (lf 8523341883))) (node (node (lf 14161240211) (lf 1794255) (lf 8389615675) (lf 14161240211)) (node (lf 57177356419108) (lf 121510330785989) (lf 3244331) (lf 57177356419108)) (node (lf 32988906012708) (lf 17181688028) (lf 15435874339) (lf 32988906012708)) (node (lf 4094042145) (lf 7315497005) (lf 13422649416) (lf 4094042145))) (node (node (lf 14899429518) (lf 15906611405) (lf 141304224653533) (lf 14899429518)) (node (lf 1053944579064430754) (lf 6376104027) (lf 3293515) (lf 1053944579064430754)) (node (lf 135252682399910) (lf 495453140528414790) (lf 117659019165736) (lf 135252682399910)) (node (lf 46734412161093) (lf 1144045712696983758) (lf 138552827412566) (lf 46734412161093)))) (node (node (node (lf 1105927) (lf 118211393167559) (lf 2023635) (lf 1105927)) (node (lf 99517413531813) (lf 1712209) (lf 17249067261) (lf 99517413531813)) (node (lf 11745419407) (lf 16980353243) (lf 3309947) (lf 11745419407)) (node (lf 8389107757) (lf 66527500755017) (lf 13087719478) (lf 8389107757))) (node (node (lf 1646761) (lf 128107132035271) (lf 16577781975) (lf 1646761)) (node (lf 100617059377319) (lf 5839151123) (lf 3293463) (lf 100617059377319)) (node (lf 3691421747) (lf 17114587343) (lf 12080930868) (lf 3691421747)) (node (lf 69823216705591) (lf 1925227) (lf 15436636262) (lf 69823216705591))) (node (node (lf 1745077) (lf 1053962173398220994) (lf 17114833147) (lf 1745077)) (node (lf 1044931881915957412) (lf 52232641372183) (lf 3309875) (lf 1044931881915957412)) (node (lf 103366241173668) (lf 1859683) (lf 16643981347) (lf 103366241173668)) (node (lf 4161142816) (lf 15906480301) (lf 139651399532616) (lf 4161142816))) (node (node (lf 270353) (lf 6376005711) (lf 1139548160517701820) (lf 270353)) (node (lf 7315267629) (lf 4501428942933745877018) (lf 3162463) (lf 7315267629)) (node (lf 12819341499) (lf 495452590436827174) (lf 136350717116456) (lf 12819341499)) (node (lf 11953832472922519257092) (lf 7449976881) (lf 136354877866086) (lf 11953832472922519257092)))) (node (node (node (lf 1368199) (lf 127007083520135) (lf 2056371) (lf 1368199)) (node (lf 810742502202319010) (lf 12396576851988690042896) (lf 3162371) (lf 810742502202319010)) (node (lf 1450033) (lf 1135028616763703500) (lf 100065222246416) (lf 1450033)) (node (lf 8389107765) (lf 8121032745) (lf 126456051843126) (lf 8389107765))) (node (node (lf 13892722831) (lf 876621) (lf 140754200477928) (lf 13892722831)) (node (lf 127004935774343) (lf 14698602707) (lf 3162407) (lf 127004935774343)) (node (lf 3691405331) (lf 14967070935) (lf 1335363) (lf 3691405331)) (node (lf 140200551866551) (lf 1007723) (lf 16644595832) (lf 140200551866551))) (node (node (lf 1252030384766599174) (lf 6241755205) (lf 17114816699) (lf 1252030384766599174)) (node (lf 1433773) (lf 51682885550102) (lf 3227973) (lf 1433773)) (node (lf 34088551858214) (lf 129757943185604) (lf 17046683683) (lf 34088551858214)) (node (lf 581699) (lf 7449927759) (lf 15772319828) (lf 581699))) (node (node (lf 417827) (lf 5302181903) (lf 69826438225983) (lf 417827)) (node (lf 15906218149) (lf 14967070875) (lf 3342687) (lf 15906218149)) (node (lf 9224227824150620029082) (lf 128108608413863) (lf 12080144436) (lf 9224227824150620029082)) (node (lf 14295867589) (lf 495455339618631728) (lf 16644923512) (lf 14295867589))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6222ac3bf08a9 0xe442cf460f8416 0x59c20c816e8c23 0x5be0a1816a82cf) (w 0xb6a309c44b0909 0x101c2424615855e 0x10cc1a182e08c2f 0x6e4051815e8c33)) (q (w 0x12e4267809301ba 0x127c25384a10952 0xf74241461b800e 0x105c20e84888c3b) (w 0x188620481608c3f 0x188e19c832f04ad 0x582312c40f05b5 0x115c2384627826e))) (q (q (w 0x18ae15782c88c53 0xba2316c43305c9 0x85c171c2e3082e 0x51403142e98662) (w 0x1434262462f828e 0x18c615782d8898b 0x11d2319c51509d5 0x69423a463588ae)) (q (w 0x10fa31bc49708ae 0xd143164639892a 0x100231ec2b90c77 0x71c0b3463f8722) (w 0x190e0e3806c8c83 0x191621a81c702d5 0x86c21b80bd0711 0x192610d82e68c8f)))) (q (q (q (w 0x1202325c33505c9 0x11ca326c2d9080e 0x874171464f88ae 0x194e0d984848ca3) (w 0x18d232ac3330ca1 0x12cc02f4635892e 0x43c085815e8caf 0x43e09b81528217)) (q (w 0x19662e480570b05 0x111232dc34505c5 0x12b425b465d885e 0x178c02b8590895b) (w 0x164c02b85e4896f 0x19861ee863e8cbf 0x91426984fd09dd 0x10b4221466381ba))) (q (q (w 0x199e2e985cb0ccb 0x1932334c42f0885 0x11d213fc27f0506 0x1352141c3070302) (w 0x59a26ac0dd0962 0x16fc009464d8176 0x6fc07745bf8ab2 0x18e62148638837f)) (q (w 0xb2a335c42505cd 0xcd4171466d855e 0x19c622884848cdf 0x19ce20b842502d9) (w 0x5b233ac4590609 0x103c1654677886a 0x134e26980dc8cf3 0x18d233dc4290885))))) (q (q (q (q (w 0xcec1a9467d8636 0xbe413582568cff 0x9ae1a98355051a 0x5b2340c61705b5) (w 0x214043853b0876 0x1a160cf84688d07 0x57a343c44b08d1 0x64c34346898366)) (q (w 0x1a360fe83628d17 0x542347c40908d1 0x22c0664691881e 0x1a4e0f6822c819b) (w 0x57a34ac19103b1 0x115c2444697826e 0x133c28784a68d33 0x7b41af469b800e))) (q (q (w 0xd8c07f83d88d3b 0x694077469f86be 0x129432b41a38346 0x124a0d2c0070946) (w 0x6ac0af44a5883e 0x1d603180748d43 0xb1a351c3c906bd 0xf4c1af46a583da)) (q (w 0x1aa61e983608d4f 0x5260a4845b084d 0x72a355c09b06c1 0x1ab6039806f02f6) (w 0x109a257c4b1095d 0x1a7416344b1828a 0x128426e81f68d3b 0x1abe12284e90943)))) (q (q (q (w 0x1192358c14501dd 0x116421346b38896 0x112c35184648d6b 0x1ae6204815e8d6f) (w 0x76235dc12d03b1 0x117c07746bd8326 0xe8409680d088bf 0x1b061e684668d7f)) (q (w 0x1a361c3f708cd 0x5aa253c4a9094e 0x12a604280c10d62 0x3ba358c14302ad) (w 0x6ac24140b98172 0x1a6e34d80dc8d8b 0x64c363c13702a1 0x133e26780dc8d93))) (q (q (w 0x11a2276c4ed0489 0x1b3616386cb880e 0x52a0a4c2c10291 0xf5423b404d809a) (w 0x1b3e1ea83608297 0x127a368c4090909 0x117a24fc0070942 0xd04249445f878e)) (q (w 0x122a250c45d0683 0x71c24946d388ae 0x1a3e34781508dab 0xb4236bc13502a1) (w 0x51c21346d983fa 0xae417246db857a 0x91431984f88dbb 0x10e08b80428c67)))))) (q (q (q (q (q (w 0x55236fc3e50901 0xd32370c3630116 0xa1c1a646e3866a 0x67c18984688dcb) (w 0x1ba6189862a8dcf 0x1112375c3af088d 0x102c1b746ed875e 0xc4c16446ef85ba)) (q (w 0x1bce1ee84808de3 0x10ac1d2835b0711 0xafc19582e08deb 0x10ec16082e68def) (w 0x1bee1d284408df3 0x147237ec33b0919 0x10ac37d46ff853a 0x1c06013816c8df7))) (q (q (w 0x198a381c28f07e5 0xdca382c3e707d2 0xd6c1c247078816 0x1c2e08a80c68e13) (w 0xf74386c0a906e9 0x5ac380870a8e1f 0xdba385c2e702da 0xa941aa4711880a)) (q (w 0xc841a94713863a 0x1c5e22584808e2b 0x188e2c0858d0c45 0x1c2a38cc33506a5) (w 0xe94222470b8d06 0x3040b4471b8856 0x1c7e18986868e3b 0x1c861d183990b99)))) (q (q (q (w 0xe22391c3dd0bb5 0xf7438b47258042 0x1ca621b838c8e4f 0x5b2257c4af000d) (w 0x82c16e472b8186 0x1cbe10583748e5b 0x5a20dfc1c5037d 0x115c0e2848b0232)) (q (w 0x4540b641c5886a 0x100208ac14302de 0x1cc614e848b87ba 0x59a399c43902dd) (w 0x1cde05087358356 0x1ca39cc3dd07f9 0x1cee0e18167022e 0x7160a181c50345))) (q (q (w 0x1a0a39ec3dd06e9 0x112c241473f82b2 0x1d0e0cc85a68e83 0x19123a2c1990bf1) (w 0x70424647478286 0x12423a4c45f01de 0x10a247c48f0826 0xf0c1f740438046)) (q (w 0xfc61e183f087df 0x892113c1e7044d 0x7a4161422583ce 0x8060f282008587) (w 0x31a062c0850189 0xf0c1f940c7810a 0xf661e083d887e7 0x5ba04fc083013d))))) (q (q (q (q (w 0x5f40264491885e 0x5f61e18702809b 0x2c21e8c3b907a1 0x1f405a40b180fa) (w 0x2ce03e80b2816b 0x7e20a0c07f0281 0x7740fb41f983ba 0x84e0ef821283ef)) (q (w 0xd6210ac1df0429 0x1ec0494359877a 0x25603d80948127 0x9aa381c42f02d5) (w 0x10e4254426b83ca 0x9fe192827e8953 0x1cc2382c3bb0e09 0x56438547318726))) (q (q (w 0x1d2e1ca870e8e17 0x1a30dc07b0c35 0x128c00344ab8956 0x128e26580dc800f) (w 0x372265c4cd01b9 0x135c0a040dd89a2 0x133627482448283 0x912268c4eb0489)) (q (w 0x13c412244d789de 0x13a62818358848b 0xd62275c50706b1 0x14041ac44ef8a0a) (w 0x13c628b845486b3 0x12fa22ac51108a9 0x144c27b44bf8a26 0x128e28984a289ef)))) (q (q (q (w 0xd62266c5130999 0x144c22a43598a26 0x1e28a800688ab 0x1342265c5150995) (w 0x143c26144d18a2a 0x137e28784de8987 0x372274c50f09d1 0x13f427040dd8a1a)) (q (w 0x139e27e84e689c3 0x13ea27ac4fd09e9 0x13f425544fb89fa 0x135e27e84d68957) (w 0x132225ec4db0979 0x16ec00944c989b6 0x936126801289b7 0x4a0f4c1e90025))) (q (q (w 0x14f400941e583ca 0x76e0ed801289fb 0x4a0f3c1e70025 0x92400941eb83d6) (w 0x94e12980128493 0x4a280c5690025 0x16c400945038b5a 0x141e2e180128a0b)) (q (w 0x4a286c5c70025 0x165c009450f8b66 0x144e2db80128a23 0x4a28ac5810025) (w 0x4412b40138a42 0x145e2a082568023 0x145a006c00d04ad 0x155426d42578aaa))))))) (q (q (q (q (q (q (w 0x136043804c89b7 0x76a27ec07909f9 0x2240f541db8a7e 0x13ae04084ea83d7) (w 0xd62277c08109dd 0x20427443598102 0x1406299850089d3 0x1412281c5450a05)) (q (w 0x157428345058a92 0x14362b0850c8a0f 0x1442287c54d0a1d 0x154428945118a76) (w 0x145629b85148a27 0x59a009c5190025 0x10ec38544a98952 0x4ec09c869a8a2f))) (q (q (w 0x14660aa8151011e 0x17fc00680110b7d 0x14f621c83888a43 0x40423a4541817a) (w 0x15a602985008aab 0x16062c1820b0b11 0xb7c15b820d094d 0xf742c442b785b6)) (q (w 0x19cc05d81e88b2f 0x16b605e83848177 0x1a6a2d8c67902a1 0x1232055c0a50156) (w 0xeec1fe45b388ae 0x14241e845b78772 0x4fc0b0450989ae 0x170e21985b28b77)))) (q (q (q (w 0xdca2e3c03b00e5 0x34286469b8152 0xc1c164470b8c0e 0xefc23386008e9b) (w 0x113c234474f8772 0x10cc249418d831a 0x41408384828ea3 0xefc1dd8482820f)) (q (w 0x40c35c81068ea7 0x71c2d94105820a 0x1d5620683728d73 0x1d5e03e807b019d) (w 0xdba3acc01b06e5 0x643ac475b8502 0xefc1dd84808eb3 0x6bc22984848ebb))) (q (q (w 0x1d8610d83828ebf 0x5c23b1c3c908e1 0x6ac24247658186 0x1d9e21282e4890b) (w 0x79a3b4c4530905 0x1134234476b8022 0x48409384d28edb 0x1dbe0da81d6824f)) (q (w 0x17ac008800d0a1d 0x6ee26c81ba8ee3 0xb8a26cc43b05c9 0x4438547738406) (w 0x20c0ab470b8c0e 0x8743b54775810e 0x86c1714217842e 0x21c35a82568ed7))))) (q (q (q (q (w 0x3123bbc1eb03ce 0x3161c483830232 0x1a643bcc11b07e1 0xb040f4477b8b86) (w 0x1c760e1871c8efb 0x1d6a3bfc28b07e5 0x741094207840e 0x1d6e13285208427)) (q (w 0x119a3c0c33d05c1 0xa3c11347838326 0xd4a1bdc37b0f0b 0x1e2619c87878542) (w 0x19ea3c5c49b0885 0x10d4369467b8932 0x1e36217878a8da7 0x1c92395c4390e55))) (q (q (w 0xf542394725803e 0x1e3e33982e688e7 0x89a3c8c02f03d1 0xb0417382e5051a) (w 0x19723cac42d0f27 0xf742434797875e 0x1e6e19086508f33 0x1e762b583970ae1)) (q (w 0x1102383c7070c1d 0x70c38144418856 0x1e86157860e8f3f 0x1e8e1d2835b06bd) (w 0xa123d2c3e30901 0xf8c102827f84fe 0x1e9e0f682d0850b 0x1ca3d4c2b905a1)))) (q (q (q (w 0x1b9a3d5c1670046 0xbcc16446e78896 0x1fc0af42f385de 0x2a40b147ad80fa) (w 0x1ec60cc871e8f5f 0x10fa3d9c2cb0b5d 0x1b0c24147b5875e 0x1ede0cc86868d87)) (q (w 0x1ee6247811d00e5 0xbf617e82ff069d 0x4dc17fc19102a1 0x1ef614b834c8f77) (w 0x27a372c3310dc9 0x78416540ff81fe 0x10dc32447bf83ba 0x1f0619d848e8c93))) (q (q (w 0x10a422b81c90df9 0x6cc0ea47c38936 0x1f1e22586528f8b 0x1f262148499087d) (w 0x11123e5c1b30c39 0x10b436e47cd885a 0x7840ef82d88f9f 0x1f2e22587ca8fa3)) (q (w 0x122624487790919 0x7f41af47d38852 0x116c18180628fab 0x1f5e03b81d68607) (w 0x107417247d98262 0xcd432847db8826 0x1f761ee87408ca3 0x7623efc33b06a1)))))) (q (q (q (q (q (w 0xc5c18247e180ee 0x1f961ad83628fc7 0x19d23f3c3390699 0x77c11746758656) (w 0x15c3d947e983ba 0x16ba3f5c1dd03c2 0x6cc0e947bf8f7e 0xcb422e83048fdb)) (q (w 0xa24145848e860b 0x1fac3dd857e8fdf 0x107423845958b2a 0x1fc6132826905a2) (w 0x582360c1970d81 0x1fd609b87f38366 0x1fde098829d0801 0x11123fcc2bf05c9))) (q (q (w 0x4b420043ab8756 0x76e01681da8ff7 0x3ba3fec2b90db1 0x145a0a5c1a30296) (w 0x145e0a382c10c92 0xd7a324c14702d9 0x3fe210836301fe 0xf24235831b0b81)) (q (w 0x554204808b06ce 0xb440c8830702a2 0x16bc02981db01fe 0x7840ee814d0596) (w 0x76c3f5857e83b7 0x11ae32e85bc83b7 0x1706096819103a5 0x2840b387eb8356)))) (q (q (q (w 0x16540f181df06e6 0x1ffc02b857e8fff 0xecc1c785b50ace 0x7843d981db074e) (w 0x1fa42d541e183ba 0x16ac1c787e88767 0x1a520edc1e103b6 0x6ac0e941e180ee)) (q (w 0x1fa621d81708f67 0xb4236ac4350da9 0x125c31447ff8636 0x5b2401c31b1003) (w 0x843c74805817a 0xeca3c7c43b003e 0x11aa1d9c1db03fa 0xecc2ca838f073a))) (q (q (w 0x76e0ed81fd0b56 0xd321d9c43b0db9 0xc1c23b446b8642 0x76e0ed87be900f) (w 0x19da1bbc0a106ed 0x2841ed84a5894a 0x14123dfc37306de 0x20262ef800d0022)) (q (w 0x1df2405c0510a09 0x10dc17182e50446 0x203e21c8168901b 0x892408c4310705) (w 0x204e1c28387086e 0x198a258c4390961 0x150240ac1b70372 0xafc33a481786b6))))) (q (q (q (q (w 0x6f40a54675862e 0x5ec031414b8386 0x206624b86fc82f7 0x206e15082a50019) (w 0x3ba369c1bf0da5 0x11d4238810102ee 0x10cc15f8780903b 0x5ee0bd806e8f03)) (q (w 0x4dc09d80150349 0xd920d2c15102aa 0xea440b481f87ae 0x47414a83f09043) (w 0x58c00e82dc823b 0x1a242af416380ba 0x1f41ee837087e3 0xe942a788238102))) (q (q (w 0x157c2178445071e 0xe3c41148258e8e 0x13f2411c55f0a9e 0x1c2227ec051005a) (w 0xe7c29847098182 0x20942ab84fd104f 0x209627e85310eae 0x20a603f807d0d11)) (q (w 0x16cc406828f0ef1 0x125c199865b0d32 0x10ac411482b8866 0x126c3c5867b088e) (w 0x13f43ab85309047 0xe7401b854289fb 0x209c27e88230aae 0x13f6411855709fa)))) (q (q (q (w 0x1d82298c09d0d9d 0x984116454386b6 0xf6c190848e84c3 0x10b41d884448eaf) (w 0x208e13682008ec3 0x209e249841d05d5 0xfc2416c3210de5 0x14e403f807d0cf6)) (q (w 0x1ba42a343f1904a 0x151e27e855b00ae 0xc8419987c70abd 0x209429c84fd0ab6) (w 0x155a27ec5470a96 0xfc62a783f10722 0x80c2198345104d 0xdcc2af81ab07b6))) (q (q (w 0xfc441487ad06e2 0x14e4040807d0a9e 0x1f62a3854b104a 0x152c03e80791019) (w 0x89203cc4fd0a8e 0xfea03ec385051e 0x6440a7408187b6 0x13f619d834e87e3)) (q (w 0x1e429a807b07e1 0xa241aa407980fe 0x1fe21c870880f7 0x13ba1f8c35b0c8d) (w 0x78c27444ef83c6 0x13ae0f184ea89d3 0x202a0f1c1e306b1 0x10e438e435980ae)))))))) (q (q (q (q (q (q (q (w 0x14e613387f08a6b 0x1e521f8c3a907e1 0xee428445478012 0x152e219877a8a13) (w 0xe2a142c3250509 0xa121c3c387082a 0x1c843ce42858532 0x127e03c849e8717)) (q (w 0x11c22a7c4970d31 0x10d435c45578e9a 0x157e105836e8ab7 0x191e22b8435084d) (w 0xf7416e801906e9 0x135c25784ef041a 0x1e42058285048a 0x1c2600480588d73))) (q (q (w 0x1c7626884f90651 0x18c4390c2770461 0x3cc04a4631840a 0x1ee03d834e8ef7) (w 0x10023cac4950d31 0x1e923cec103021a 0x8417147a5880e 0x1fc619a880c8f5b)) (q (w 0x1bde21b821b0ded 0x202e22883230901 0xd32310c6210905 0xc9433148258e9a) (w 0x156a414c0790646 0x1e4382455b892e 0x146603c85188e0b 0x1a055c0790155)))) (q (q (q (w 0x1e4257400780f2 0x129e03c84a6895f 0x134a255c0790955 0x1e426a44d380f2) (w 0x133e03c84ce89ab 0x132a251c0790945 0x1e406e44cb80f2 0xade03c82b681bb)) (q (w 0x49a331c0790cc5 0x1e440a412780f2 0x1e603c81a4902b 0x150a0d2c3b10cb9) (w 0xea41c24543874e 0x12ea417c35b017a 0x2c2418c0930956 0x1e52419c4cf0986))) (q (q (w 0x12bc12248358852 0x20e616084d8906f 0x108c20c83ad0709 0x2e604280b88833) (w 0x20ee027830100c5 0x20f6212841702d5 0x20fe406822705c5 0x69a32bc0070cad)) (q (w 0x6ea073c0df01ce 0x88c1c440dd81ba 0x1a3a0ddc437017e 0x9a41a642238626) (w 0x20da420c26f0d1f 0x10e4402484383de 0x211621c882e900b 0x8923eac3a70fa9))))) (q (q (q (q (w 0x10e42d648478042 0x30c380838c8b5b 0x136a424c3c50786 0xf141e384270096) (w 0x13a627484ec9097 0x213602b86e90bbd 0x342427c0a902bd 0x4dc42748518152)) (q (w 0x1bb621686ec909f 0x177a429c3cd0cc5 0x540aa48558636 0x27c1b048578d5e) (w 0x216e02884da90b3 0x192a031c05100c5 0x6640e9485d8572 0x1ab601286ac90bf))) (q (q (w 0x21861e083c708e1 0x1aae1e283c10d55 0x16b61e283c30b59 0x1ffa368c6d102bd) (w 0x19cc17248638572 0x219e0c981d290cb 0x55a30bc6170c1d 0x10ec32548698352)) (q (w 0x82c383486b8572 0x21b619d84928e0f 0x57a437c43502d1 0x1b423aac0a90eaa) (w 0x9c11348718642 0x21d6045814e90e7 0x119a1f0c3e10cc5 0x126c22348778896)))) (q (q (q (w 0x17d43e585a290f3 0x1264303842b085e 0x111443c8603088e 0x1cbe054872e90f7) (w 0x15d2439c87310c9 0x136a43ec87b0762 0x14ac01480c70c92 0x82c3a585a30e62)) (q (w 0x19262fa80c901d2 0x21ec1d286f30be9 0x181c3c586030896 0x21cc171474b8cf6) (w 0x1d2c19087cb0b46 0xebc33d860704a2 0x180c43d83a50bea 0x19242f542518f16))) (q (q (w 0x181c43e812d04a2 0xebc2e883a50cf6 0x1cbc2f5425190f6 0x944217842d0b46) (w 0xebc2fa85d107ba 0xe3c33d8607074a 0x89a128c87d10f6 0x4b40e94649804a)) (q (w 0x1d2e04583648e5f 0xdca355c6ab0ae9 0x6bc3b440ab8156 0x9d43d282d890e7) (w 0x1e96154834c84eb 0x21ee26780a7094d 0x21b22a1c4370a85 0xc6c430486d838e)))))) (q (q (q (q (q (w 0xc1c0c0847890c3 0x21b223cc2c902a2 0x21b621a83c3078e 0x21f60cb812903a5) (w 0x21fe20080f707f5 0x100a440c1ed0cd9 0x6ac0ea488384b6 0x119412d83fa910b)) (q (w 0x9ec11648878796 0x6bc269488984ee 0xbc42d488b836a 0x1cf4446c20b0ba2) (w 0x2842fa85eb0e7b 0x5bc0b384390876 0x2124425488f8356 0x1cf42fa48498286))) (q (q (w 0x50c0b680a11092 0xf74388861c8e7b 0x10e42fa888d1093 0x75239ec88f0e7a) (w 0x7c26d484b80ee 0x10ec213816d0582 0xf141e3873d0bd6 0x18ac42a473d8286)) (q (w 0x74c0c0806b08ee 0x21561e083c703ae 0x4c42ba80310a55 0x6cc3018855025a) (w 0x1c242ac73d0b46 0x72c12a833500c6 0x21542f580e901da 0x1192031c47b0e7a)))) (q (q (q (w 0x61c41483cb1106 0x1b042dc83b703a6 0x956225848307ca 0xfdc2328307069d) (w 0x118423d849d04aa 0xc84128844b0906 0x1cf42d181b30f8e 0x1ab442d425580c6)) (q (w 0xc8423d80e905c6 0x18c39e85a30f8e 0x136a031c2550bd6 0x69c40340e98f5a) (w 0x3b41e380e30c56 0x136c02985df0782 0x10e41c640e380c6 0x15d409587310bea))) (q (q (w 0x84014802d0a56 0x38c017801f0ba2 0x38e30183c50786 0x18c076c7bb0b19) (w 0x38e07182558b46 0x1e3c26d804b0c95 0x6443f643c38876 0xf0c12a43c5825a)) (q (w 0x912071c0e30bd6 0x135424083e3061a 0x74c0da81af1052 0x95622585b9076e) (w 0x120424181af1051 0x1b0412a812507ee 0x1a1c13185b9076e 0x177a12ac44b08ce))))) (q (q (q (q (w 0x64c12a43b78446 0x95607180630b1a 0x9542f5886b076d 0x38c031858d0326) (w 0x95436385a284ab 0x18c2c680e30326 0xf04157847880c7 0x2841ba40e3826e)) (q (w 0x177a1dbc16704ab 0x11c443083070c56 0xf061e083c7092e 0x181c1e0884d0c05) (w 0x38c2ef43c180c6 0x180a071c49710c2 0x21b42d180e30d92 0xf042c680630c0e))) (q (q (w 0x18ec16080e881c7 0x181c07185eb0666 0xe7c355406380c6 0x18c1c782510bfe) (w 0x9441cf85fe81c7 0xe442ff40e980c6 0x3b2128c06304a2 0x17d42d685a301c6)) (q (w 0xe3c074857504a2 0x10141b8406380c6 0x3a61ee86f301c7 0x3b6084811106e1) (w 0x74c34b80cb029d 0x9460f982cc8197 0xf0614082770801 0x16ca1e1c33b0ab5)))) (q (q (q (w 0xbc420843c7892e 0x5ce0b9814088f3 0x33c06981030169 0x14ae00e80ce89b7) (w 0x36e04a80db0281 0x2d22adc44f08cd 0x1dec04a80d101b2 0xdb4241409589b6)) (q (w 0x6cc24140b588a6 0x114e278841081b3 0x12ac26084bb0129 0x1dec06844f1800e) (w 0x2042474575819e 0x10e421a85fa8103 0x125c27e458d82da 0x168e09e84d289fb))) (q (q (w 0x13b425c84c30129 0x56c2ba45ad899a 0x132404a45b98822 0x78e0f184eb0972) (w 0xbc4208836b0ae9 0x12f4157820f0d5e 0x25412f81f709c6 0x6c24f805b008e)) (q (w 0x12f426e84bf03b6 0xdae12f81f709c6 0x78c20882f10b59 0x16e20f1c4f1008e) (w 0x91427584bb05e2 0x78c02d84af0956 0xabc1b582050416 0x78e00d825f03b6))))))) (q (q (q (q (q (q (w 0xdae00a812d01a5 0xabc16c861503c6 0x7cc102883683c7 0xb240f182ca897f) (w 0x4b42db41e3855e 0x198a0f1c1e30993 0x1e62052c20f014a 0x5aa271c0e90e6e)) (q (w 0x12162098449090a 0x13ae1df83bd0821 0xabc16c801b0cad 0x552278c1db0c2a) (w 0x5522d6c08d031e 0x195a2dcc08d01ea 0x4ec17f45d183b6 0x6dc33844f189e2))) (q (q (w 0x23424f861b097e 0x6c09b805b021e 0xb2c12f861505b2 0x76c27882af0592) (w 0x1bcc26d44f18eba 0x3d408184cf0986 0x34c06784090272 0x23c087815302aa)) (q (w 0xabc16c801b09e2 0x13c60f1875d0c2a 0x2922efc3e5090d 0x133c26184db0616) (w 0xffa052c1030b72 0x133c09180d1021a 0xc2420883d10272 0x12fc11584ef05e2)))) (q (q (q (w 0x12ac24f850b0416 0x23c04684af094e 0x8ae12f81db055e 0x4e406780a501a5) (w 0x97c0ed822b02a6 0xb6400d82c90596 0x13a2052c615055e 0x114a115c2050416)) (q (w 0x8ae102822b09ae 0x1154178c4ef0821 0x1abc26e84e1041e 0xc2c0c4822b03ee) (w 0xc09d81510de2 0xb2c12f81db014a 0x132415782d90592 0x11e2052c4f103c6))) (q (q (w 0xb2c12f84bf09de 0xabc09b84eb0592 0x97c24f41898416 0x43a115c2c90596) (w 0x62411543ff811e 0x76c1ff84ab055e 0xb640f1805d00b6 0x29615780a50c2a)) (q (w 0x12fa0c4c139024d 0x1c2a0f1c1ef041a 0x6406743ff88b2 0x74a229c52b05ba) (w 0x222c0c882ff0312 0x134427c832909ae 0xb2c17985ad04be 0x4b41e084c90592))))) (q (q (q (q (w 0x62605281db055e 0x1fea024c05b0091 0x8ba22ac2770502 0x1cb404a4459841a) (w 0x2560fb84af008e 0x17c19480b505b9 0x136c26884f90966 0x33c0ed84d7098e)) (q (w 0xc00a814102e6 0x12ec26384dd012a 0x76c26b84cd048a 0xb24165825f05e6) (w 0x131426d4095855e 0x17c32b84b5002a 0xa0416e836f008e 0x10340ed809504f6))) (q (q (w 0x36a04ac2af0596 0x9ec39040b58976 0x2d427084d703ee 0x254002800108a6) (w 0xb2416582f304be 0x62405281db055e 0x97c38e40058992 0x52a04ac1db08aa)) (q (w 0xec039806f0606 0xf74178406f80c6 0x3e406940b588fa 0x2d41fe80cf8a12) (w 0xc9427584d7025a 0x1427581db012a 0xb2c12f80a505e6 0x12ea002c2af0592)))) (q (q (q (w 0x8c42ba81f709c2 0x9ec13b82dd0032 0x6416e40958002 0x1abc25d820d0aea) (w 0x256000809509ae 0x36e3f6806b03ad 0x50622a84c90e39 0x12ba0b9c05b0b75)) (q (w 0xc9404a824506d6 0x5040d981730ea6 0xb24165825f05e6 0x27a04ac1db055e) (w 0x4b4201414187aa 0x1034350848e83ef 0x2a4386837307b6 0xd9c1ad83b485e3))) (q (q (w 0x254002430386ca 0x3ba002c0a50312 0x18c135409580c6 0x3be03184a8814b) (w 0x6fa0c4c0630d3d 0x18c0d141bf80c6 0x9ae03187488347 0x320e2c0630389)) (q (w 0x18c008400d80c6 0x85e03182168023 0x20720a5c0630295 0x18c369436b80c6) (w 0x114e031881a86e7 0x1ca031c0630171 0x115624780b9823a 0x1223cc1b109a5)))))) (q (q (q (q (q (w 0x205438e40058dd2 0x114c008851088fb 0x123e008850688a7 0x127e008800d0a25) (w 0x14520b1c13702c5 0x1402254c011001a 0x5ec03944b58022 0x193a020c0410977)) (q (w 0xea43f244bf87aa 0x123e006848e8987 0x13160c1818f09a5 0x1152267c20d05b9) (w 0x9ac04a84310382 0x11560e487b88383 0x11540d184730381 0x59a239c49708ae))) (q (q (w 0x20205bc0b70386 0x39c14b83c906d6 0x115c31a835108e2 0x11540e04081892e) (w 0x70602e84ce81cf 0x39a1a8c09b0d61 0x14cc2bc84970c6e 0x133e016850688ab)) (q (w 0x144002832108aa 0x136e24b834e88ab 0xc1c190831308aa 0x26c26144558c56) (w 0x1376177871c8987 0xc8437484db0b21 0x115622a862b060e 0x136e10188210b01)))) (q (q (q (w 0x15aa270c6ff0465 0x1912277c51b0f4a 0x2042d344f18dae 0xc4c0c884f10a76) (w 0x53431583070642 0x124418408188aa 0xb2c00a80690336 0x4dc2ca810f02a2)) (q (w 0x1154040815902c6 0x1263158005055e 0x1a60e181bd0129 0x1372040c8210bf5) (w 0x12431583110b8a 0x66e01b85d682c7 0x142bd81630c62 0x5411540498092))) (q (q (w 0xc4028801282c7 0xcec23941bd805a 0x18dc19d80e688ab 0x11ce2998579092e) (w 0xc1c2398051099d 0xc1c37484fd000a 0x78c16544738c56 0x164226ec30b055e)) (q (w 0x18ac183847309fa 0x78c11544738dd2 0x58c0a941e3802a 0x51c402422b8596) (w 0xa8c153848e89e3 0x58e0b1815489fb 0xc2c09d81e302a9 0x6c0ed82ff0322))))) (q (q (q (q (w 0x78e15782cb0592 0x1c4c25ac00d0969 0x14ee01b85d48a57 0x12430a81e305b1) (w 0x2020f1c473055e 0x2012040c2030416 0x66c2bd44738286 0x130a0cdc1e3000a)) (q (w 0x17ea2bac2c703da 0x7b40cd820b0986 0x12415782cb05b2 0x16e600281e30af6) (w 0x1a522ddc3ad102d 0x16c11545c58262 0x43c04583628457 0x17ec2d483a906b6))) (q (q (w 0x7b40cd820b0102 0x16e42c982d90596 0xabc02481e30af6 0x2f44074049800a) (w 0x43e08680b28103 0x15c404e80690e65 0xabc017856b0e5a 0xdb4087419b8a66)) (q (w 0x43e0d9862102ca 0x1cec0cd81a30d61 0xabc16e810f0aca 0x43e00b83210a66) (w 0x1bc28d80b50fed 0x17c01780470ad6 0x5c19085330aca 0x7cc017856a80df)))) (q (q (q (w 0x43c037805b095e 0x9142bc84c70966 0xc4c00b84d709a2 0xb2c28083070622) (w 0x159c15780510c56 0x1402483250646 0x85426e82c680df 0x134400384e703ea)) (q (w 0x7405984c1098e 0x18840b2836d021a 0x210a05ac2af05ba 0x7d4165410f83e6) (w 0x2cc26084d1000e 0x114413e836d021a 0x194c02d84870da2 0xb6400d80050366))) (q (q (w 0x1e0248615055e 0x82c2b8814b0e65 0x15e4299802f0ad6 0x18ac28083070626) (w 0x15940a18051090a 0x159c03782d9000e 0x1be0248005055e 0xc9419180050169)) (q (w 0x1240d9817303b6 0x2d61f284828167 0x15442fc81a306a1 0x1ac404b8068821b) (w 0x187204bc1a30c9a 0x6ac0a5c55f080a 0x68c042816707ba 0x133c239810d06a2))))))))) (q (q (q (q (q (q (q (q (w 0x144205bc0b700a2 0x2de02880b7005a 0x140a04bc00b012d 0x70c04b410d806e) (w 0x25e29d810d0c9a 0x2dc04b80370b31 0x1bc02480510dd2 0x2de08782ca812f)) (q (w 0x1240d98173055e 0xb4086419b80ba 0x25c059819b00a2 0x124191832503b6) (w 0x26c3f2406f80de 0x77c00380968387 0x1be157806f05b2 0x10e4410817d105d))) (q (q (w 0x1ae43ac8589012f 0x158c2bf847b021e 0x7bc0f9806f000a 0x77e157804905ba) (w 0x136c0ef80450a29 0x1cec01b85830e12 0x15f40028563058a 0x12419283230642)) (q (w 0x136a0efc66d00de 0x15f415782d9006e 0x77c03780050ac6 0xaa43ec851c83bf) (w 0x2cc0cd8583104a 0x1c1908323064a 0x1bc2bf81df0366 0x53a003c049055e)))) (q (q (q (w 0xfdc0e9406f81f2 0x11fc1fe40b38906 0x24c07c80f303a6 0x1c002819102aa) (w 0xc8c12f8245097a 0x7cc0ee8049064a 0x64442b419b8cda 0x66c0ee825f000e)) (q (w 0x124191866d064a 0x66e0d583b68093 0x18aa0efc10703a5 0x1dc2e240498092) (w 0x7ce1f283fc83c7 0x7d604388050aa1 0x6c0ee819100f1 0x1c30a82af05b2))) (q (q (w 0x140a003c66d0092 0x96c116401b805a 0x17cc0d580808093 0xeec1df855f0906) (w 0x15cc0a18079877a 0x362040c005000e 0x85600383bb077e 0x173c00280370ae5)) (q (w 0x8542d0808104fb 0x17ca040c0070b16 0xeec05080bd06e2 0x71c0b44215877a) (w 0x10d40028573042a 0x16840a180810c0a 0x17ca0b4c0070b16 0xef41dd855f0986))))) (q (q (q (q (w 0x7b400280070ae6 0xca427b84f285bb 0x16dc1fd8131053e 0x90c11f82410772) (w 0x162c16582dd0776 0x20615780070102 0x17cc2e783ad0385 0xb2c1b881ed05ba)) (q (w 0xabc30a841102b6 0x2041de83bb077e 0x1c2b9858b02d2 0x157c2c64081800a) (w 0x85409a83bb00f2 0xefc20881370b42 0x15cc04083bd055e 0x1c13e8007000a))) (q (q (w 0x1e03e8388800b 0x1f2203cc17d0709 0x46c0be407d8762 0x16ec402841902ce) (w 0x2643674081817a 0xa8c15385208133 0x5a61ec836682b7 0x14320e1c3dd0e21)) (q (w 0x9b41ec4215805a 0xd8211fc36306c2 0x10ac1d542419046 0x9b612083628487) (w 0x9b213ec3dd0abd 0xf2c42942dd882a 0xeae0d9879886db 0xfde201827907f9)))) (q (q (q (w 0x1066107832505b1 0x153a239c0510b7d 0x12a2242c3eb0862 0x1f1a257c317063a) (w 0x6d40ef44bd864a 0x131e1f5822483bf 0x476039811d0925 0x198a26dc70103cd)) (q (w 0x1c0a184c30f0612 0xa2c3e944dd838e 0x28439a861c89cf 0x13de2af8375080a) (w 0x211404b811b02cd 0x1144379453b817a 0x174115458d8646 0xc5c18e85208457))) (q (q (w 0x11e60d684788b73 0x167a0b1c1630b61 0x76c05b45b18f1a 0x16ee02e805b016f) (w 0x1bf2115c22b0fe9 0x5422e2c7c306d6 0x1e2a141c62b0506 0xa4c2d945eb8856)) (q (w 0x11d63a684748beb 0xd4c3c4831708a5 0x7740874453869e 0x77609b8282821f) (w 0x155a141c5ad0a31 0x12fc135455787a6 0x7262d981c90346 0x9ae19782fd0fc5)))))) (q (q (q (q (q (w 0xb6a17ec0fd013d 0x30c2df44bf80ba 0xd7c0a083628bff 0x180e01785be8283) (w 0x1b82303c39f0ad5 0x15c230dc66d03da 0xe7c2bd4621873e 0x18de1cf85328c63)) (q (w 0xe1232bc0370a89 0xe7c2b1466d87da 0x1a5e1cf85728ce3 0x14ca34fc3910009) (w 0xe4c00246ab8cae 0x1ae603c83888d5b 0x1cc036832f0c5d 0xc1c237869c80db))) (q (q (w 0x44006850288df 0x254031866c8d3b 0x7ec353466d8862 0x1b3e3dd85a48d4f) (w 0x1ed2368c06901dd 0x7742d486d3885e 0xebc21f84130852 0x18ac18385c483bb)) (q (w 0x15142eb84570852 0x213a0eec49b03ba 0x106c42c45458366 0x60423a45c588e2) (w 0xe5439c4475855e 0x1bc609d81508dc3 0x11d237ec1b50a31 0xabc0b144758826)))) (q (q (q (w 0x84610882d882c7 0x84610884bf0b61 0xabc10886f102c5 0xebc21f844108ea) (w 0x1fb4229416383b6 0x11d40b18321025a 0x10fc209842f0aae 0x8aa0b1c2af075e)) (q (w 0x58c3c68599026e 0x58e0ee82af03b6 0x155c3c4826b0969 0x15ac3da8413082e) (w 0x14220b1c2af02c6 0x126c0b141dd84ba 0xd3c389862282c7 0x58c2c18789095e))) (q (q (w 0x1eec2d841638936 0x5de0bb81a68423 0xcec33f84e70f29 0x9ae0ee87fa8457) (w 0xd3a07ec0fd06c9 0x84430784418642 0xabc37d862b060e 0x115c11542118936)) (q (w 0x1bec2c98429092a 0x58c1088593092a 0x1e34386857c8457 0x17ac2cb85890b02) (w 0x8442b183a10456 0xf820b1c1630452 0x2e436a421187be 0xf0c36740b9838e))))) (q (q (q (q (w 0x8ae0b1860b0b1e 0xfca046c08d029d 0xe24060877f0fce 0x163a1f0c4390706) (w 0xd32229c1630322 0x7ec11a8011065e 0x87c10c81410b7e 0x1b3c1d3835b07c2)) (q (w 0x8ac23d82af0e9a 0xf860b185d30b1e 0x10640aa808f0d5d 0xb2c164825f0616) (w 0x11d62de85fd055e 0x11d224ac7bd0ff5 0x15dc1f085f70322 0xf860b1822b0b1e))) (q (q (w 0x13e02783010585 0x1484213833900e2 0xbfc18b831d026a 0x5fa180c2d3058a) (w 0x5fe0a284b1009e 0x25429a813505fd 0xb1423b83d502fe 0xb0a23ac35b05a6)) (q (w 0x13c038832f0096 0x10e41ad82c5084e 0x7b41ea80fc8097 0x12c0a282cb034e) (w 0x1564169830108ea 0x6ac21c82af06b6 0x15dc229812d03a6 0x135a025c1630b1e)))) (q (q (q (w 0x222c315830b0622 0x116c29a809501e2 0x17f40e9804b083e 0x4b414285590b7a) (w 0xf842bb822b08a6 0x16b4445404b82c6 0xb2c0f784d70e5e 0x12c2fb860f0646)) (q (w 0xa1422986c70b4a 0x16f42fe82af0456 0x58c2bb83e10b1e 0x13e216878a8097) (w 0x1ce207ec39f0991 0xe6442841638722 0xb0e21d88648457 0xdb2020c0090081))) (q (q (w 0xeec10843018772 0x9d613b82748423 0x105c168835d088d 0x110c209831b08e2) (w 0x67c11143118936 0x106127804086bb 0x194a0e4c33b0391 0x1fb21b6c10f08a2)) (q (w 0xe3c00243e1825a 0xb74222441790f2 0x114e3c4852a85bb 0x104e209841f02e1) (w 0x11d61ad80990da1 0x174c23a83930bed 0x141c78559006e 0x163a025c4170096))))))) (q (q (q (q (q (q (w 0x105c02585a50f76 0x5b402885fe8097 0x50c30785f70872 0x25422d817e88eb) (w 0xff20bfc1a300d2 0xbc23940fb81f6 0x11d222dc4170096 0x174c02585a5055e)) (q (w 0x1eaa239c41708b6 0x1442df809d00d2 0xc8439d81a302ae 0x15642d2814308e6) (w 0x802239c4170096 0xdb223ac4c30d52 0xb2c30a805d00b6 0x174c14285fd055e))) (q (q (w 0x105c305847308b6 0x12fe15785ba86db 0x5cc0b280a7016d 0xabc1b68323097e) (w 0xa1423981b30bfa 0x105c305845b0ba6 0x17dc1ad847482e7 0x1404d838f0726)) (q (w 0x12c16281730aee 0x5ce20b845b0ba6 0x12c20b855908a9 0xe74303404b82e6) (w 0x8d4132820082e7 0xe3c0c8861a8403 0xe7c2b2436d800a 0x72624b81c8882f)))) (q (q (q (w 0x115618b832f069d 0x5cc22a839f08a5 0x115609687d688a7 0x13ba22dc2a10fcd) (w 0x116c25a832f0fb2 0x114e229846f073e 0x18841b6c35b06d9 0x19c402580050722)) (q (w 0x3ba22dc04b000a 0xe3c03fc07f0236 0x10c40e440ef800a 0xe4431086370c62) (w 0x72622d804b000a 0xb1416980ef02fd 0xd6c22d85310c6e 0x141c783910c42))) (q (q (w 0x6cc229417f8096 0x1a9c0e4817f082e 0x5cc310822906b6 0x141c782af0722) (w 0x514336417f8096 0x2f40df880f0846 0x105e1c885888393 0x3bc04b81f50391)) (q (w 0x2641b48005071e 0x5fc002838f06b6 0xe4401b85cc812f 0x25c1ce817f01df) (w 0x160a04bc04b000a 0x141b6839d006e 0x18420e4c04b02fe 0x140e484170f76))))) (q (q (q (q (w 0x130a04bc04b012e 0x25e0bf80971102 0x3ba0e4c3910b99 0x1404b80ef873a) (w 0x502025c17f0096 0x25e1ad83a703fa 0x5fe22b85550c51 0x7d6043808502d9)) (q (w 0x2d21b6c1210edd 0xfc0394423836a 0xc74404403f8672 0xe9c3464453862e) (w 0x7fc1b2445b86b6 0x79c2a0446f87a6 0x654269447383d6 0x114417b4475830a))) (q (q (w 0x54217bc323056a 0xa8c40444bf8272 0x139e21281708993 0x95c006801103c9) (w 0x5e40d344ef83fe 0xc8c15a82da82f3 0xf2414b81f6834f 0x74a295c47106aa)) (q (w 0x1b2298c5ad0dfa 0x4d4402406d8076 0xa4280453582a2 0x14322a0c0530a36) (w 0x44423f8283002e 0x3f409687fb03a6 0xc841a682970a82 0x64418d805303b6)))) (q (q (q (w 0x132a2a0c077073a 0x12cc2b9857b0dbe 0x174402f808f0122 0x150431282d9041a) (w 0x103c204815502b2 0x6440a8813b0272 0x6ac3b2850080bf 0x17c34a81d5025a)) (q (w 0x14c21c8151026a 0xa4296405f8322 0x76402985bf00ee 0x14d402f8577025a) (w 0x1024211405f8322 0x140a048c1510506 0xac28d413b812e 0x74c09681310ad6))) (q (q (w 0x4ec06181710356 0x64421c8151026a 0x14c02f81910a6a 0x4b4098851a80bf) (w 0x7b401484e08277 0x163c1ce86730ffe 0x76602985150186 0x7642c18081012d)) (q (w 0x1eec288405f80be 0x1eec0f0851e8103 0x204014802d0276 0x76602f809780a6) (w 0xb428e813b0fad 0x6cc02985150052 0x17c0ec85930afa 0x7a40f287fe80bf)))))) (q (q (q (q (q (w 0x17ac02f41d984ae 0x5c405080d080bf 0x6ac1cf8151026a 0x14d42b6812d03a6) (w 0x17842c284390322 0x166a0f0c04b00be 0x17c2c281e10f76 0x1c1a0f0c5eb0096)) (q (w 0xaec21342838eae 0x103e043808904ae 0x5e2213c09f06c9 0x18d415d830500ae) (w 0x15c0bb41798636 0x5de19b834b0fde 0x7a20e4c39d0391 0xe542e6430584ae))) (q (q (w 0xe4c2b844b38742 0x1212270c4b30ad6 0xf4c4044485866e 0x11243b1453588e2) (w 0x1bcc203860e8a83 0x155e061880e8aab 0x3722d8c7750a6d 0x15040b145bb8222)) (q (w 0x7f421345418de6 0x11c42e2841b076a 0x10f41b481630792 0x109e3ae86048837) (w 0x7b41e4808b0605 0x4bc119840301a6 0x1e9c117412f8452 0xc0e307820b055a)))) (q (q (q (w 0x2c238c0310025 0x82c11845c5801e 0x17ae1ce85988ba3 0x15522ffc39d0b05) (w 0x5e425a44418882 0x18d40bf83d302ee 0x15ea0bfc31b1006 0x5fe18d817f0882)) (q (w 0xffa220c4570a55 0x1ec1aa852b0a72 0x3c40ee43ff8636 0x58c3fd880b01e3) (w 0xffc1ee82850836 0xc6c230812d0882 0x3c20bfc1db02fe 0x58c3fd880b064a))) (q (q (w 0x175c1ee85410836 0x5fc2b5812d0882 0xc6c0b9846103b6 0x97426840f180ae) (w 0x4a426081630802 0x6d40d988330162 0x101400c861d035e 0x157c37783751016)) (q (w 0x15cc2bd828507ba 0x1ffa0bfc20b0ace 0xf240f6835f0842 0xc0a0eec1f7045a) (w 0x77414b834d0642 0x5cc0bf820b0636 0x9d4067417f892e 0x202c0b187fb04ba))))) (q (q (q (q (w 0x16ac2eb83dd025a 0x3c424b817f0ad6 0x10f41da817308c2 0x7dc14b87de819f) (w 0xc6c40184970792 0x8340c8853081e3 0x17ec2f9812d03ba 0x3c62da85cd01e2)) (q (w 0x9c401c809f06cd 0xcbc24f84ef07a6 0xa741a685290672 0xed42c480f1052e) (w 0x15c42e6831b087a 0xe602b80cf02e6 0x14cc36c80530f21 0x3b2067c0390636))) (q (q (w 0x8411c40ed881a 0x10741c8852a81e3 0xe4067831b0db2 0x544076851882ff) (w 0x14340c8801703a6 0x11da076c5ad03b6 0x58c1e4836505fa 0xe440a680fd01da)) (q (w 0x1452076c12d03fa 0x1b6415e8057005e 0x108420e80ed0636 0x125c18d86d9057a) (w 0x33e01c80cf02fe 0x1b6415e85510f21 0xe606780390636 0x33e20282d706dd)))) (q (q (q (w 0x58a076c0530429 0x340ec417f8252 0x125c0bb817900a6 0xf541e9831b0c6a) (w 0xe407681779006 0x1bbc0ae837481db 0x7661ee814a82f3 0x1e620eec3dd076d)) (q (w 0x1fd41ee861d019e 0xa5c43f40cf8366 0xc8400c834d1066 0xf742aa86ef06ea) (w 0x82c0da81af0b42 0x6ac064820b03ba 0x1934029810c83bb 0x7760d581dd0b32))) (q (q (w 0xc841a682970461 0x83618d820b0c2e 0x77410680530035 0x3b401b831b019e) (w 0xf3c0b1401b8072 0x20cc260812909a2 0x1bbc1ba80190162 0xf74405820b050a)) (q (w 0x52a00cc1b5035e 0x62058c3dd0366 0x7641ee855f077a 0x5dc32f86590162) (w 0x76c064804b006e 0x6601c80ef0036 0x4a40c7806f02c5 0x14c01685128037)))))))) (q (q (q (q (q (q (q (w 0x74a00cc0190072 0x10c440c4039836a 0x5dc02f406f88ae 0x159200cc0570032) (w 0x173a02fc57b0366 0x2c634b839d07e2 0x170a067c09b01ad 0x180424b8099037e)) (q (w 0xea4067858b0f06 0xefc2a983b906b6 0xe22067c0bd0666 0x33a076c21b075a) (w 0x3f42b985b7023e 0x17cc38d85fd0162 0x2c62d085e90c0a 0xb8c161820306ed))) (q (q (w 0x2c41a283bd0776 0x2c62f485a10c0a 0x1094067c32105c9 0x11ec213843b02d6) (w 0x16841dd83bf0d8a 0xb42058c5e90162 0x1a4416440ef89de 0x47e180846681fb)) (q (w 0x21ea0a5c21b0b11 0xcd43e741778146 0x83607f82d083bb 0xaaa10ac4970a95) (w 0xd3a138c24b049e 0x9c0b84275862e 0x16140258586804f 0x6402585048587)))) (q (q (q (w 0xbf6071848285af 0x1532181c3310f0d 0x12c40443678e7e 0x10cc2a743778ee2) (w 0xa1c0068226876f 0xcc411082e2877b 0xfc61958274879f 0xf1a1ffc28705c5)) (q (w 0xb421e3c4330666 0x23220dc4ef0632 0x19c0ba408d833a 0x166a033c6131052) (w 0x4ba0bac59d0096 0x142c1e8412f853a 0x37c03f43d189aa 0x113c226830080ff))) (q (q (w 0x109e3c685e281bf 0x59c0a3801f0a09 0x10bc3ee81ab02d6 0x109e213871b0bb6) (w 0x179432080a10d7d 0x15b43cb85c9084e 0xc8c3074427834a 0xb42394441856a)) (q (w 0x1d2c0aa444f89e2 0xc1c1e486d90842 0x10860fe846908ce 0x86c04280890711) (w 0x12a2239c54d086e 0xb0a23bc343067a 0x1ca224fc5870032 0xf62260c089010a))))) (q (q (q (q (w 0x18e41b1836103f6 0xd86044808301c2 0x20c04380e110d1 0xebc1b0436381d6) (w 0x35c018813286c3 0x394042808301c2 0x4ce29980d78762 0x38423083a5047d)) (q (w 0x154411fc0890106 0x1a0c33d85610f96 0xf64027855c87b3 0x144421781f487b3) (w 0xd620fac00b001e 0x153400583630096 0x35c2ac436387b2 0x35c427850081af))) (q (q (w 0xd8c28a81f50366 0x35e2ac800f0016 0x15641b1884f0a29 0xdd20fac00b001e) (w 0x140c24c820b0506 0xe540fa81ab06c2 0x14341ec854d0152 0x2c007855901ae)) (q (w 0x1442099c5590266 0x35c286813309ba 0x3c0058559010e 0x1bd431c807881af) (w 0x10ac11f855d074a 0x2142ac80d70aa2 0x5f203cc0e50112 0x10dc1c2838901ca)))) (q (q (q (w 0x3c2ae82d70a1e 0x35e04280890016 0x3c1ce87f708e1 0x125c1a941338016) (w 0x14043fd82970666 0x3c16b850f0266 0xf6c06b839d0016 0xb5c2878437070a)) (q (w 0x140c04480850aba 0x192a06bc00f0016 0x14341a280711076 0x6ac0b885110366) (w 0x3ac0058087001e 0x14ca099c085086e 0x14dc09681ed0986 0x6641ae81d30d9a))) (q (q (w 0x8040b441f5860e 0xccc0fa834d054e 0x4cc230808301c2 0x4c1c480e502fa) (w 0xe141ed85490fee 0x3c0428089086e 0x1b720b4c39d0016 0x5a43a0850d0666)) (q (w 0x10dc1c283db0266 0x2c2818089010a 0x4ce2a880d7001e 0x224042800b000d) (w 0x93c1488074800f 0xf6c1908813070e 0x22404287410c26 0x6cc007800b01d6)))))) (q (q (q (q (q (w 0x10e42b085110396 0x35c09980070862 0x2c2a880eb01ca 0xa8c0094007801e) (w 0x140424e812f06a6 0xe3c005800f0752 0x11ec007800b0a06 0x157421e86130642)) (q (w 0x4e005800f05ae 0x14440af81030601 0x124c0d581d30daa 0x11b42048449089a) (w 0x157429f818d08d2 0x3c286843105ae 0xb6206bc5510016 0x122072c2b505de))) (q (q (w 0xea4299404984be 0x154c29f84d7024e 0x156c1fc8230824f 0x1240cc81d3024e) (w 0x10c41c6820301ca 0x21404485510a1a 0x2c16b855d071e 0x3c03a4133801e)) (q (w 0x4cc0d5824f01d6 0xe34146829101ae 0x224042850d0862 0xb5c2ae81990aa2) (w 0x1d6139800f0016 0x6ac0d9880f0a21 0x21404380750026 0x3c00385030aa2)))) (q (q (q (w 0x4f403340138016 0x41407b8263024e 0x119c192832303aa 0x1a1c32981b30fda) (w 0x10e42b085110896 0x4c112838d0862 0x153416b855d0332 0x154c29f8089010a)) (q (w 0x1c007800b0aa2 0xae406786128027 0x19e005800f0a0a 0x19c2ae846f0eed) (w 0x141415c80890106 0x1432033c00b001e 0x141403380758c7a 0x1d2033c00b001e))) (q (q (w 0x6ac0b885110366 0x214043850500ce 0x192a033c00b001e 0x14341a28493083a) (w 0x6ac0b885110366 0x154421b8085010e 0x1d6007800b0026 0x35e1a6820106c9)) (q (w 0x1fe412b884103ea 0x1d416280890106 0x884033850d068a 0x4c2a884370982) (w 0x1572093c00f0016 0x14341a28127076e 0x49e009800f0016 0x95c18e884101ad))))) (q (q (q (q (w 0x20c2ae83350ff2 0xb1411084370112 0x127410080a481af 0x296044808306ca) (w 0x292099c633064d 0x10dc3fc82571082 0xc8423082c50442 0x49c23d80d70c26)) (q (w 0x13041108067087a 0x1d40098551086e 0x19e19983b68027 0x144203ac2a70699) (w 0x1d040d581b302e2 0x1c1bd866e814b 0x95a06bc00b0026 0xfc41a9834f04ce))) (q (q (w 0x11742074127892e 0xf241b284ef03fe 0xea4280812d07fa 0x224041800b001e) (w 0xde41ed83eb071e 0x5a4052856082d3 0xb5c002855d0a0a 0xf6c1bc80d70a9a)) (q (w 0x21c003838f0026 0x1544005800f010a 0x1422d8504800f 0x2c00783a708e6) (w 0x195c31b40138106 0x1c2a880130452 0x3c32d850e800f 0x102421040138016)))) (q (q (q (w 0x15c28a808582a2 0x14140cc800b001e 0xb5c2ae838f000a 0x1a32043c00b001e) (w 0x21e04380890106 0x152400283990d55 0x21e1148007010e 0x157c16c82810e39)) (q (w 0x101c225844d0092 0x14fc233846d080a 0x15741cb820b0aa6 0x296007800b05ae) (w 0x11a416c830708d5 0xa5c1b784050816 0xf241b281ed045a 0x2240418199014a))) (q (q (w 0x2c16b855d072e 0x8b41fa820b001e 0x2941e4836503da 0x66410580890106) (w 0x140c16b855d072e 0x3c03c8007010e 0xe6438740838016 0x19c1478126810f)) (q (w 0xb8c10180870a1a 0x2c0038511066a 0x3ac07081a9001e 0x3c005850f0b62) (w 0x19c01b8784810f 0x1c28783690026 0x1712003c00b001e 0x15840d981d500ee))))))) (q (q (q (q (q (q (w 0x16c40c081a9000e 0x3ac07080870a66 0x20c007800b0a22 0x20c287873f00f2) (w 0x202003c00b001e 0x3c041800706ce 0xa5441340078016 0x2e03984330522)) (q (w 0x89a007c2b30591 0x1b2c1644013850e 0x2060db876880f3 0xd3a041c267069d) (w 0xc4c03c4087862a 0x135427f83268113 0x6cc36187ec814b 0xaa437140d78896))) (q (q (w 0x14440d9850c81c3 0xbaa075c43b0866 0xf2c2324127868a 0x5f60a1864682d3) (w 0x10cc0f481e7024d 0x79c1734127800e 0x144a0d4c00703d2 0xc840d484370f32)) (q (w 0xb8a093c1270a1a 0x49e093800703ce 0x79c09380eb05cd 0xfca075c00703d2) (w 0x49e1c483830232 0x2120d4c4c30a01 0xe7c0028505033e 0x92412680eb0ee2)))) (q (q (q (w 0x622042c00704a6 0x7ac23081b7875e 0x72e00381e50492 0x72c28383af0281) (w 0x3240a681e503d6 0x2142834141800e 0x1dc40a085bf05ae 0x94c124824d01d6)) (q (w 0x934129869d000e 0x1a72042c0070492 0x9340428501006e 0x21600382530492) (w 0x50600280570a09 0x3ac3b880850a2a 0x1c1298249049a 0x3140be81268397))) (q (q (w 0x148428981b70856 0x72c1c7839f072a 0x21428a810d0a02 0x79412981eb0d3a) (w 0x7a4124824d03ce 0x6a42894085800e 0x1c0f283930742 0x3ac3b88141010a)) (q (w 0x1c1298249049a 0x12c3748506821b 0x92412680eb0ee2 0x1432093c00704a6) (w 0x141c0cf867b0d0e 0x79416887ff060e 0x43428a800703d2 0xb42086c1270a0a))))) (q (q (q (q (w 0xe74002850503d2 0x1dc408685bf010a 0x94c124824d01d6 0x1a12093c00703ca) (w 0x15c28a8127060e 0x141c1ce80050a0a 0x934075877105ae 0x16fc00382530492)) (q (w 0xd92093c085021a 0x67c23683c910ea 0xb5c28381e503d6 0x92412680eb0ee2) (w 0x4342df800704a6 0x14520a0c1270812 0x14282814100ae 0x4342df8085073a))) (q (q (w 0x92412680eb0ee2 0x14520a0c00704a6 0x504231805702a2 0x1428281270812) (w 0x16fc16b839d0a0e 0x3ac3b88085021a 0x1c129824d0492 0x10619c8040810b)) (q (w 0x1c5a086c49704e9 0x134a093c3c107c6 0x119a0a0c88b0bbe 0x5f626a83010342) (w 0x143a0d4c0510a1d 0x19e417f41b7805a 0x79609688668397 0x79e147829305c5)))) (q (q (q (w 0x11b20f5c35b0a79 0x1f820d0c1a1079a 0xcac3fc41f58332 0x3d4079815483ff) (w 0x8060cc87c481e7 0x1792113c335107d 0xc44306423f8cf6 0x17e211fc23f0cf6)) (q (w 0x115429742498e36 0xb401481ab0af2 0x14c283801f02ce 0x1dc0e842638622) (w 0x14bc0d981910256 0x141c26780290af2 0x8fc1888053096e 0x98c2d341d1858a))) (q (q (w 0x18a0e8c31103a2 0x26407685150292 0x105c1ad81bb086e 0x12a2031c38f0ce2) (w 0x26617c828904ce 0x3b615382a30951 0x19ec0a4c7cb0b25 0x1bec2c486690afa)) (q (w 0x19940e882c28377 0x5220ddc1bb0b22 0x6ec24d85910932 0xda42c084f68293) (w 0x192a11fc58307ba 0x98e0d5816b084a 0x161c2a3878f01d5 0x19743cb838f047e)))))) (q (q (q (q (q (w 0x164c1b481490afa 0x16220a4c1bb0932 0xc220a4c1490e36 0x4ec0fa41bb87c6) (w 0x80c33581708277 0x8fe1b8836f0142 0xa060d984050905 0x163a141c13d02ed)) (q (w 0x106c25442898292 0xb0e23b862c852b 0x161216bc43b05d5 0xffa173c00500a6) (w 0xbae257849f0132 0x7d2031c063093d 0xdc33842f98262 0x1bdc25443618bfe))) (q (q (w 0xa8425443638542 0x161a1b2c31504ce 0xd942c2800506c6 0x192a1b1c26706c2) (w 0x16140028587086e 0x99c254831505f6 0x4bc2b1436586c2 0xb9c1264367887a)) (q (w 0xe0c05f84370b0e 0x14dc1ad83a9070e 0x14741b382870516 0x160c1b083650546) (w 0x105435b40bf86c6 0xbec16187f90b26 0x14dc10b8235046e 0x16441338099060e)))) (q (q (q (w 0x8d604c82e305d6 0x164a009c7090025 0xc5400987810f6e 0x164405f8235060e) (w 0x187c30c401385d6 0x164c2cb87f6846f 0xef4145851d046e 0xd2400984a901da)) (q (w 0x160c1b082670132 0x1472009c0bf046a 0xc54076809985f2 0x142c282eb0b22) (w 0xa241b080130b0e 0xa2c14382368027 0x8d621687f8817f 0x94a11bc0130db1))) (q (q (w 0xaac29b80530052 0x8dc2c2824b049e 0x212211bc5850576 0xb8c2be82030366) (w 0xcac10a859309b2 0xe441b482bb049e 0x161a125c58f093e 0x18ea129c0050cde)) (q (w 0x161c10e85370efa 0x1a1c2c9421d800a 0x19bc1898199043a 0x19ba10ec0050b0e) (w 0x14dc3f842c38436 0xbae002858705cf 0x1014226821106dd 0x16240d0818d08d2))))) (q (q (q (q (w 0x15fc129820305d6 0x66436582c703de 0x7be10e85830626 0x18e0a480630b1d) (w 0x8761ed85430b2d 0x12a2129c43b047d 0xe9c1f586a70f02 0x127c10d854306b6)) (q (w 0x164a175c1490b1e 0x127c1ed821d00ce 0xdba10ec1490b1e 0xab420582e10406) (w 0x125c181877885c3 0xbac24f8067078e 0xe22175c1490b1e 0x86c1ad83a70232))) (q (q (w 0xbee1f783f3086e 0x10ec11f814b05c5 0x6cc202857d066a 0x52e24384810356) (w 0x15f421d876702e1 0xdd40d581b30142 0x80c10d85891092 0x164c0a5832105c6)) (q (w 0x163c24f821d05d6 0x852031c0630292 0x4c1a7414b8666 0x127419a801386a6) (w 0x856230863d087a 0xef210ec69305a1 0xd342c482650496 0x19bc3258335086e)))) (q (q (q (w 0x218c18d80630572 0xa2421e82150b22 0x8fe18c84a8842b 0x1a62125c45d0911) (w 0x115c246836b0236 0x8fe18a823e8237 0x9960d983dd05f9 0x232144c4350949)) (q (w 0x5c2046c6c10812 0xb8c212820304aa 0xafc35a425585ca 0x2140a1872a857f) (w 0x1e60cc807885d7 0x15ba175c05105d5 0x1aea17ec56d0096 0x13bc1af43038332))) (q (q (w 0x15dc1d085d28693 0x142c3436182e6 0x18bc32143638b0a 0x21406180250cee) (w 0x178402585ec804b 0x112c059878286cb 0x4ec28d40b38326 0xd9e029824c8277)) (w 0xdae18a83190969 0xdc62b6802f0ad1 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6980034645),(3,163),(5,1148539965200261310),(6,119860593524871),(7,6174711827),(8,119860593524883),(9,140752387997748),(12,139102516093015),(13,4686017986905543950381),(18,9408879928965917499538),(19,9076694405056833142919),(28,69823015288879),(31,13893091473),(32,1695879),(33,113260906021007),(36,468425493705203782),(37,16979255381),(38,100067639189659),(39,16980582615),(47,1144014372185038888),(49,139101711269940),(51,140204713033943),(52,105015642783906),(54,855784546528010375),(55,140204712976574),(58,122060556312721),(60,8389361749),(61,17181671631),(62,17114800297),(63,127558852468911),(64,69826370822199),(65,140752388235469),(66,1196166),(67,140752388317397),(68,8389304380),(70,68723033874473),(72,38387305779778667034255366),(73,1315075283132653572),(74,102266259734690),(75,14295679029),(76,98965711200308),(79,98967590600869),(82,262472003637517751442032934956),(85,144297005627753958997277645950011090026500),(88,7181353014),(89,69827377479733),(90,69827176153135),(91,262470492295757778020965957638),(92,1148555359369806007),(93,950360138031841426),(95,9445881505704490705103),(98,609136625549358428175966994566),(99,1035923583082487942),(101,2287666511357753573417),(102,743151116342337574),(103,135254360342623),(107,69827377463351),(108,69827176546359),(109,572008284127944752),(110,38085074311363111413989420),(111,4612240021110173220910),(112,120960709107857),(113,554003234286264358),(114,51133398310982),(115,1153061707238965410),(116,572014334193680422),(117,14429601926),(118,981899629812654132),(119,990911779084845262),(120,1044949476249731207),(121,3557171245),(125,495453137709432877),(126,50583239622709),(127,1044951125181497512),(130,69822679752751),(131,69827176046639),(133,30239925592079),(134,140204712902875),(135,262470492295739760873408970758),(138,135252212621487),(141,77380661434359819607441570),(142,9408965512754081022142),(143,309521885379608565241174507566),(147,572025879132758064),(151,9150341722476839772177),(153,32040039506532928642973762),(157,92368641433640),(160,14905541226990418739244),(164,16711581748),(165,1148557008637190350),(173,1117012568382251128),(177,572023680378134576),(179,12752183462),(180,68727664771149),(183,135252682399925),(185,109962438058089),(186,1139528367697477686),(187,2150098843603716459575852614696964),(188,33249297426088228964261943),(189,999918976862666894),(190,8295815049779503161819818657005614),(191,572023680378134573),(196,1135034664614461636),(198,8389361723),(205,6752003784118224076863),(208,8389361709),(209,1139514621721690274),(210,16711606441),(211,69825095983126),(212,117659891974230),(219,117659086766166),(221,21104030009140724628202379155176013868),(222,12148088848),(223,1148522920622260386),(224,391858252457369607),(225,572024779621326918),(226,77380661434328480908484770),(228,126457259958377),(229,5704810549),(232,16711852156),(236,4685941425714160541758),(237,67),(238,16711868629),(239,69827176136751),(240,1144053409076641879),(241,434193),(242,68723637919785),(243,16040779983),(244,116009349562502),(245,1044962120432017574),(247,810716659383443508),(249,572016533283668015),(250,8389001233),(251,59380607877161),(252,1459212463857246212),(255,16510574807),(256,69827377422368),(259,3837386691975651647561),(262,8560280159230396629160),(264,33551491928950896100589612),(265,12027664488512367419431),(266,118211795648564),(267,8043748802220925706402),(270,66498779337593106599583814),(273,68725181481013),(274,963883583378350214),(275,968387183005417606),(277,544992183452041257),(282,136904097620183),(283,986403229439524916),(287,995412629463138356),(288,8560307180278673612964),(289,16711999657),(290,15053020595190753755202),(292,138555176222822),(293,77380661402825826122817742),(294,113810326306950),(296,50583239729157),(297,64986773391253539698565218),(298,609133602644351443406569668711),(299,119860593524899),(304,4021858626415561875526),(305,135254360121407),(306,572014334193360934),(309,2515291170608515828862765410648105),(310,1044959372592611492),(312,120410550632592),(314,140754468716763),(318,4685941425714898853961),(319,38387453479846891496267846),(320,69826371149879),(321,2150098842696874520912291057254404),(322,69824827482185),(324,9408911456361728368806),(330,8043739798320541237300),(347,119989355976491107170304004),(351,9335160511064878801074),(353,15503909065),(363,999917328870719671),(366,1121523864792793252),(368,74357129229002821289697363),(369,14899929286),(371,127008022888500),(372,14430101705),(373,15503646901),(376,633902377325937933076073472041),(377,6376087637),(379,572007736318550042),(380,1024017),(381,1144045711421718729),(382,1139528367697362984),(383,434226),(384,37782953658532082238308398),(385,8388943904),(386,8043730788922128744582),(388,2535563671855448907461402672087084),(392,16980582613),(416,9408965512754617868478),(420,8707908162163903733966),(424,103366375415977),(428,12147802196),(430,8389304373),(432,136352864993385),(433,963886880570277940),(434,1139547059529613432),(435,117111881220230),(437,995412629463040040),(438,69822142816288),(440,110512193568808),(441,77380661434355418943291554),(443,9335034403677772824780),(453,1035937876733272169),(469,69825901346871),(473,122060220833975),(478,8486484173537817460935),(480,57180980633648),(481,17114833079),(482,69822679785513),(487,15503909071),(488,37480722275684918933962796),(496,69823015346217),(503,139654017630414),(507,59380607868976),(521,138001461469350),(523,1035926878462746676),(524,572013783364026447),(529,8523825199),(531,136903426236500),(544,572013783632502857),(551,1044962119425269922),(553,1139532215988371540),(554,4161085457),(556,468422194901843975),(557,127007888842916),(559,1148555905367113890),(570,222108462850094),(572,1819512527802261548),(574,2150170653798250262905154383044652),(578,140204712976591),(581,572014334193565744),(583,1135026966690889852),(584,136901949841589),(586,999920070938132521),(591,1139528365549494324),(592,1148553160883396798),(593,1751958533056086060),(595,1787965337157812228),(596,981897982156111924),(597,1823994134176776196),(598,3318039),(599,1139532215585505332),(600,9224412492627606724791),(601,126457259827241),(602,981897982156013608),(605,122060421611662),(606,572025877991907383),(607,4027015221),(609,127006747828393),(610,1819512527668027438),(611,77077839584549018143350918),(612,8043735294171023548500),(613,1769972931565568044),(614,14352044320389790793794),(617,1819512527466643500),(619,14942340130748496445506),(620,122060220809399),(621,9076694401208206770322),(623,3252549),(624,126457260343401),(625,824228557777330270),(627,1108001519562055846),(628,32040297801484556246286402),(629,7181320242),(630,14610298737421724516418),(631,119861063303365),(634,3318097),(637,3318111),(638,1135026966891733116),(640,92368775725096),(643,138548264091772),(644,37480722203628425615786028),(647,117657543163990),(650,98965845491764),(651,968384433085546643),(652,262463237818372264577114382342),(656,1117012568181407864),(666,633901773896568274677445279828),(668,1153060607123661005),(669,139653480374441),(673,130857387614409),(674,572013781216305193),(675,1121522765482492051),(679,1148557009711120606),(682,572013783833829449),(683,1040435979809603719),(687,4058752127208774099017),(692,117109263745064),(698,8523211006501274165330),(704,8486403092793753395252),(710,69825901322327),(714,1491011),(715,1035926878865449012),(721,14905446623357811671084),(726,3557138473),(729,9445881522749001416894),(732,1139547059999326328),(733,38085258972461381534007340),(736,4161183785),(739,122058542555271),(744,468430991934488649),(757,900819989153259574),(762,77380661434359820748185790),(767,900818889641631796),(769,136352931922040),(775,463922444504809545),(776,1035927977974374454),(777,69827377741886),(784,1035920281392980070),(787,34088551882774),(789,6174728277),(791,119859049816219),(794,140204712886460),(797,17114521810),(798,17114521813),(799,544996034964226096),(802,17114259634),(804,1035941177416278159),(805,16510542034),(807,1153061709319864508),(808,14430052487),(809,69827176415287),(810,140202162593927),(813,17114521798),(816,572023680042401840),(817,262470492037476332793191841836),(818,17181909207),(819,1153031463823392840),(820,17181909175),(823,1761478),(824,810740300024455220),(826,139102919516314),(829,2089209),(830,140204712829116),(831,17181958352),(832,572008835561537558),(835,69827377725500),(836,69822679760934),(837,69827377725493),(839,130307027861709),(841,887266306565939270),(845,3837386691973973729321),(846,981897982156275784),(847,66527366406229),(848,105007051849766),(849,127558517031021),(850,108308070047826),(854,56630687998025),(856,103366375415972),(857,69827377856604),(860,76775866388575340004229286),(861,4026867744),(862,68723033899040),(864,8389607469),(867,4026982453),(868,8389058613),(869,68725651431484),(871,136351656640565),(873,140754200109239),(875,12012978229),(876,120960574963913),(877,9224480046622218576019),(880,572016533216559145),(881,14765711568),(882,120960709157063),(883,69827377668149),(884,8389320789),(885,17181909193),(886,16711868617),(889,69827176489054),(891,127008291610825),(892,118210789040275),(898,314470321470415540720478142508),(902,4058752127206894788649),(903,4685941425713019543593),(904,554003234286264390),(906,17181573215),(907,69827377872990),(908,17181630672),(909,2040039),(910,38085074455495893286748226),(911,69827377668156),(913,1035944471051493460),(914,1108013067185963143),(915,69827377815646),(919,4161241129),(920,572013782424223761),(928,69827377872958),(929,138550679412790),(930,138553900974141),(931,17114259637),(934,14831755346),(935,16912310332),(936,9408965508355497582782),(938,3837386676580274069545),(941,9150566960191495512184),(943,8523595835),(944,16711868585),(948,69826370846779),(949,127008492937417),(950,68725651497020),(952,981902380337037398),(953,14899929159),(967,14429905031),(968,116011966939282),(969,9076834030390317572230),(972,69825901346878),(973,118210989973599),(974,57179973738535),(975,136901480038575),(976,463922444504834121),(977,136905037242564),(978,122060556279953),(980,120960709206212),(982,14899929223),(983,463901001544704022),(984,8523849813),(985,12818284592),(986,140754200477897),(989,450613),(990,14899970129),(991,5172623582532897940777641599320134),(992,140754603065534),(995,69827377741879),(996,17114800360),(997,69827377815607),(998,16712007895),(1000,6308945987),(1001,77380661420850670529659086),(1002,1062976520820793545),(1005,16846143703),(1006,69827377815614),(1008,4026925073),(1012,968378385771675814),(1013,12818227241),(1016,15503909026),(1017,69822679760918),(1019,60480119447569),(1020,135254830178519),(1021,60480119504937),(1022,120960709206217),(1024,140204713017564),(1025,140204713017557),(1029,69826371084375),(1030,127008492937378),(1032,9408911461862038323398),(1039,1017926228882333860),(1044,2576128491667288936085707345477676),(1045,140204712845474),(1046,122604070322279),(1049,262460819745340580137078677510),(1050,1148557009912447198),(1052,122060220588179),(1054,14161526967),(1058,130857387352233),(1059,117661570236615),(1060,572014334193483838),(1061,4161241105),(1064,468430989786742825),(1070,16510542037),(1071,8389115952),(1077,14430150839),(1079,1148522370866495654),(1080,1004372540053184550),(1081,8523726907),(1083,69827377856572),(1086,8389115949),(1090,12818284576),(1091,563017031013433421),(1092,468426593351049284),(1093,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610983,get4 s2610983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d21bcc3ad089d 0x9bc0c4437b8256 0x8360fe820d06be 0x1184064835b074e) (w 0xde41b8426f80ae 0x9be00382c504de 0x46a1b8c4090d11 0x9741304379892e)) (q (w 0x1482024c0490d66 0x1882130c3150632 0xc6c22943838722 0x436196810c870f) (w 0x2fa11ac33f0469 0xd1c00540bf8686 0xcfe1dc83d08017 0x39a13ec39304f9))) (q (q (w 0xe4c0ec40e7800e 0xade3e882b683b3 0x15e2097c0c9025d 0x1402586e9073e) (w 0xe742ea4343806e 0xd742ba85fe868f 0xc4c0e4843d06c2 0xd0c02582af068e)) (q (w 0x13a42084343800a 0x26c120434789d6 0x160a120c35b0986 0x158a1d6c59905d6) (w 0xeb41d1856505d6 0x914225817c875b 0x1134177846882fb 0x6ac2488598848b)))) (q (q (q (w 0x1c6c2e687dd0f96 0x19ec2eb849b0baa 0x1f2c2ea42ef8b06 0x15c2e685c90096) (w 0x110c33385990856 0x19ec2eb82ef0cd2 0x1a72177c583087a 0x1c621dbc3150632)) (q (w 0x89a041c3350106 0x176a113c66f0042 0xd321dcc04b0032 0x5a21e3c2a30662) (w 0x9dc38b416984be 0x642b6427984f2 0x4441ba43d18af2 0xd0c30443758212))) (q (q (w 0x21e197808687b3 0xeae38d83ab0bf1 0xd4a1f8c0bf06a5 0x17e2133c34f04ce) (w 0x90c2f185d50d5a 0x17bc2bc81d1006e 0xeaa121c5790ec2 0xeae19d860d0642)) (q (w 0x9220e8c1d10bc5 0x4ae121812b0e62 0xa4124c0510a0d 0x19ec306812b0a5e) (w 0x106419180b68257 0x62205bc2af0f42 0x7b418387a30d1e 0xd6c1d282cb0c56))))) (q (q (q (q (w 0x180402d80b70bf2 0xeac3f982af0382 0x7440958591026e 0x4ae18c8354816f) (w 0x20c38c8287091d 0x17520e0c66f046a 0x17bc33d860d016e 0x169a0e0c6eb0382)) (q (w 0x90a0e0c1c10cd2 0x126430681b30b82 0x2a413241d18382 0x141a165c395050f) (w 0x59c0a383a5803e 0x10bc2e081ab02d6 0x74612181d10b4e 0x50c0b680510749))) (q (q (w 0x90e0e88149085e 0x175405b866f0bdd 0x1442838021005e 0x7440a482430b4e) (w 0x2de0e084990c1a 0x19120e0c3710905 0xc9408741d1883e 0xc5436c42438646)) (q (w 0x2dc1ec43a58576 0x50c02884da8757 0xac4159810e87b3 0x1eb2087c2cd0592) (w 0x178c1d585ef066a 0x18ea124c24900ae 0x8442af42b38582 0x11b4202844d0796)))) (q (q (q (w 0x1ecc249421188d2 0x1624092843107d6 0x11b4108844901be 0x15fc0d0818d08d2) (w 0x4440e9418d84e6 0x13cc0fa829f0802 0xf2c06f84cd024a 0x162c234846d089a)) (q (w 0x9cc0c680df8afe 0x8542c38307047e 0x1472088c1ef0b0a 0x160c092c2f90f4a) (w 0x163c173849e8343 0x19c40f741f58292 0x5242c782150b0a 0x8460fa85910192))) (q (q (w 0x5240fa849d0025 0x10942ab85148593 0x184c14a81ab00a6 0xb241908339065e) (w 0x16140fa85910b26 0x7d60a4858f0686 0x161a164c0c30a29 0x158a0fac21103ea)) (q (w 0x113a0fac1f50a76 0x12a2108c5370752 0x12c2166c4ef103e 0xd8a173c09508be) (w 0x163c24f8671041a 0xd6c10883a70292 0x6240f6822e841b 0x80c0618225048e)))))) (q (q (q (q (q (w 0x7d421c8811070a 0x8440ac83ad06b6 0x5242c78583093e 0xdfc1468288845f) (w 0xa260fa820d045e 0x2401284130681 0x10e41bf8289044a 0x2610681f5045e)) (q (w 0x1174166812d0199 0x145415e86db05ce 0x5641d683630ac6 0x83429b81f50422) (w 0x30405081490b1e 0x10e4004838d0186 0xe34061836706b6 0xd6c21c85370012))) (q (q (w 0x163c10683ad06c6 0x260a4821102b2 0x117425483d70691 0x30c1be85150db6) (w 0x7d41f5835b0872 0x1454036851c804b 0x104c43786db0fee 0x10e429b82e7004a)) (q (w 0x5641d6836306b6 0x241f683db0422 0x163c106858303ea 0xb240b840098292) (w 0x10e40048425057a 0x163c10683ad06c6 0x260a4821102b2 0xd1400485371019)))) (q (q (q (w 0x7d40e3800903ea 0x21240d582548013 0x80c05c85930b2e 0x192c19a866f083a) (w 0x16240a4858f0722 0xe441b1843b0012 0x242c481490b1e 0x20b40094025858a)) (q (w 0x12742c8844b0b12 0x163c2c28215093e 0x24012847b0292 0xd3414b821c8027) (w 0x82c0a4858f072e 0x942c282150b0e 0x30600485890642 0x164c06081990221))) (q (q (w 0x163c1cb83210026 0x30600485890292 0x1642066c31b06f1 0x10d419080cd0182) (w 0x942c280130b26 0x112405c40c18a6e 0x1644183819908d2 0x164c21a8321019a)) (q (w 0x14dc01285850026 0x3042c186d90012 0x37a060c0250b0a 0xc1c11f82730332) (w 0x9436c8584819b 0x2420b80cd0b06 0x161410a849f0b22 0x37e0a4858f004a))))) (q (q (q (q (w 0xa520b8c4350f7d 0x4c2c9832d066e 0x5c20fac0250b0a 0x82c307840b038e) (w 0x4c2c9841701be 0x16240fa85870182 0x942c282150012 0x158a009c1490b1e)) (q (w 0x4c15e85370176 0x3fa05dc0250b0a 0x1474076834d059e 0xaec11483b5025e) (w 0x5242c780c9082e 0x160c06681248183 0xb6419080bb0182 0x127c2c88587055a))) (q (q (w 0x942c280130572 0x5242c78009082e 0x2ec3c885808177 0x161c15e80090a6e) (w 0x942c280130572 0x4e41e84d88013 0x961cc87730e1d 0x5242c78067093d)) (q (w 0x10411b84a88177 0xd0c2c280530a2a 0x3060a4858f0b0e 0x164406082a70131) (w 0x2660a4858f093e 0xd34183818d047d 0x161424f85910332 0x160c04c85870686)))) (q (q (q (w 0xcec0a4858f0bfe 0x163c01a86708133 0x4440d040358292 0x8a419d8199006a) (w 0x163c24f85910132 0xbe42c840358292 0x14740a4858f093e 0x92a01ac593006a)) (q (w 0x12bc08d4099849e 0x14dc24b80bb051e 0x164c01a84330666 0x17fc10d84168177) (w 0x163c05d859103de 0xd431e85850292 0xd419982e30b26 0x19bc24f40358b26))) (q (q (w 0x2ee0a4858f0b22 0x2ec060c19901ad 0x2ee01a80090afa 0xd400480c10af9) (w 0xa5415e8514819b 0x161c1a18585074a 0x17fc10d8219043e 0x35e05d81490b1e)) (q (w 0x2ec11084af0f79 0x5242c7849f066a 0xd7a06fc0cd0b22 0x4bc13485630752) (w 0xd6c0f6851d0556 0xd3410180df045a 0x35c0318583066a 0x163c24f8221095e))))))) (q (q (q (q (q (q (w 0x3342c880bb0292 0x19d402682be80c7 0xd6c1a6806301da 0x10dc11084af066a) (w 0x240668591093e 0x13605d81490b1e 0xdba031c1ff042d 0x16242cb84170502)) (q (w 0xd405d8203009a 0x5242c780090afa 0xd614886488013 0xa4401a8257042d) (w 0xc5c18e8770809b 0x33619682748177 0x35e19683370ee1 0x37e0d980a90381))) (q (q (w 0x1bca076c2eb0011 0x14c04240ff8386 0x49609f82828223 0x4fe2f783ab0bc5) (w 0xfa405681050225 0x1fe2056c1b90216 0x42e2198105867a 0x144089c02f0109)) (q (w 0xdc28b80848293 0x67c43b4171805e 0x6861ae85d8831b 0x7062f883430bc9) (w 0x1be20e1c01f02cd 0x176a031c43b00c6 0x5520f7c5e70686 0x6760ce887701f2)))) (q (q (q (w 0x166a0fac3b90bcd 0xa9c25a420d86ba 0x58409281648423 0x32a092c1590b2a) (w 0x3ac1bb40cb826e 0xc7418d800d0022 0x6cc0c980ca81d7 0x8560cc85788197)) (q (w 0x866008800d0109 0xc1210ec4510265 0xa9410c400d801a 0x19e0f38066843f) (w 0x1a2c05b414b8296 0x88624d843e83cf 0x4ea112c7c90af5 0x15542bd422d8552))) (q (q (w 0x262117c3210676 0x8de38d8429065a 0x2211fc1070801 0xe9425a405780ae) (w 0x92e1b082a50542 0x221c19281b902f9 0x202c38b87410102 0x15404f41b98896)) (q (w 0xd7c0c483d70a02 0xe0c0fe845b06b6 0x1daa02ac577071e 0x27e2a182fb0526) (w 0x6262b680050add 0xd82122c2450651 0xd6c3ea405580aa 0x85438f42578792))))) (q (q (q (q (w 0x852139c46104d3 0x1264221427588c2 0x8fe1f2823e8503 0xa0e30080190bb9) (w 0x1322144c0f902c5 0xa6c119428d854e 0x55c004416982d2 0x5be0b7800882af)) (q (w 0x2202cc14d00b1 0x50c004405180a2 0x26e04d80088287 0x2204ec09d0011) (w 0x1d1c00442918d62 0x68e0d180088527 0x220e2c1c50011 0xd640044115822a))) (q (q (w 0xaa61a88008852b 0x7820dec1bd0011 0x904004414d829a 0x906124800883c3) (w 0x22124c3d90011 0x6a400441498292 0x178438d85da8013 0xab61ae813e8353)) (q (w 0x31a15fc01f0a1d 0x3560b6801f01aa 0xb260d4804b0bcd 0x3ba10fc2a1043d) (w 0x5dc06840ef8572 0xc54174801082ef 0x932008c7fd0632 0x1c10c83310f5a)))) (q (q (q (w 0x443fe8319062a 0xc5c18e82168023 0x93630785c8842f 0x6ac0d9806f0bc9) (w 0xa8602583aa80df 0x1ea15cc33307e1 0x91e123824f063e 0x4be1d1843d025d)) (q (w 0x1bac25982650be1 0x19a42ce80a90cf6 0x93e2b7871b0bce 0x5ac0b38147057d) (w 0x167421787dd0356 0x17c422583dd01b2 0x93c24d84990bde 0x51e2f6871b0bce))) (q (q (w 0x167424d87cb0bdd 0xec40d285f1088e 0x1c6c2f3814700fa 0x1440db407d8bda) (w 0x59e0178008828f 0x172c014812f0a4d 0x4be004807d02ce 0x4be09781470add)) (q (w 0x32089c0530225 0x1c42006c2bd0576 0x51e236846907ea 0x15a20b3c2a107a1) (w 0xd9a0d2c3350f5a 0x59a0dbc5330052 0x146c0d2856f05f2 0x7f407841b7836e)))))) (q (q (q (q (q (w 0x10f402a81730496 0xe3c0d2856f0032 0xcec3d2813a80ab 0x15bc0b381b706d6) (w 0x1c9c2b840f1834a 0xd2c12b832102e7 0x3c42bd849d10ee 0x9d41b58019087a)) (q (w 0x6942b78167036e 0x6942b78167045a 0xb440f6823281e3 0xbe428d82a7001a) (w 0x1540db829706d6 0x15bc078856b02ce 0xcec24e400d834a 0xdac21e8355069a))) (q (q (w 0x15bc00c800d036e 0x6d408f400d834a 0x21cc241858d064a 0x6942b785670de6) (w 0x1c6c2b883dd0896 0x118410a800d0aee 0x15ec24c834e80ab 0x3c6006857700aa)) (q (w 0xdac1a982a30275 0x1542bd849901e2 0xd3a02ac00d0aee 0x15405b849b0636) (w 0x15da02ac00d0aee 0x5ca078c00d0622 0x15e402a83210e36 0x15ec006857701e2)))) (q (q (q (w 0x50a006c0550676 0x743f488330036 0x10240d5805f0366 0x121c07f80a10212) (w 0xe44074875f0de6 0x6e1ee847b0ae6 0x6ac379840504a5 0x11ec1ee848700be)) (q (w 0x3e41fe401d8ade 0x1560c78129029e 0x342b682a10039 0x3a60c184be803b) (w 0x138200ec7270039 0x6c2bb801d0dda 0x15b439382a10ade 0x46a00dc369001a))) (q (q (w 0xbf424b84330666 0x12d200ec00d0a66 0x1d42198105078e 0xccc2bc82f90a36) (w 0x198c184876c81e3 0x15ec00e80f081f3 0x15da078c01b003b 0x342b683430886)) (q (w 0x1ed4307856a81ff 0xd0c2bb84290932 0x15ec078856f055e 0x6e006856d0036) (w 0xd840c485330fe1 0x15c4078c71b001a 0xd0c2b741058036 0x15b438d8577023f))))) (q (q (q (q (w 0x7ec0314129801a 0x1c9411c8501018a 0xd6c29986f7043e 0x4a410d8437074e) (w 0x6e00d8571020a 0x6c19085331019 0xfec07b84ca80c7 0xc9c14d84f90802)) (q (w 0xb4c2b385730266 0x1ef2062c3dd0726 0x3e2082c01b0642 0xfec07b833f039a) (w 0xbd424181050802 0x159c2b980c5047a 0x15c400d83dd0726 0x316006856d00c6))) (q (q (w 0x7b41ab86a307f5 0x31444482070532 0xe4c114801b076a 0x316031857107ba) (w 0x21240d5825500bd 0xc8413d83dd08f6 0x3e621685710726 0xbb41a683c70421)) (q (w 0x13e41698321064e 0xfec28d80f70996 0x1ef42b987f70802 0x6c19080c501f2) (w 0x18c2b883dd0726 0x15c41ee8872818b 0x8fc3ce80e281f3 0xe4c082812987ba)))) (q (q (q (w 0x18c07c80c50ae2 0x4e0098564818b 0x17e02f843b04a9 0xf743ee81ab0642) (w 0x18c2b8801b08f6 0x139410980e281f3 0x1da426584831092 0x41c08180e2820b)) (q (w 0x4e040801281c7 0x15cc08281ab00bd 0xf7423d82d30642 0x120c0d5801280bf) (w 0xdbc1fd8405067e 0x17c11d827b04ee 0x1b8a009c3dd0642 0xf7407b863f052e))) (q (q (w 0x6d4241405f82fe 0x58c12e850905ea 0x4c09480e304ee 0x6c2b383dd00be) (w 0x3e406280630ae2 0x6a009c0630706 0x4c2bb842d019e 0xb043cd81e88027)) (q (w 0x14cc062856b0026 0x47c009c01d0036 0x3fa00dc00d0ada 0x15dc2b784290932) (w 0x15ea00dc0130036 0xbf4150801b04d2 0x342b680130ade 0x15b43d882a08027)))))))) (q (q (q (q (q (q (q (w 0xd425d401b801a 0x8d4325866f0582 0x1c6c00d856f085a 0x7637482a08037) (w 0x3fc25a82b90add 0x10a424c82670132 0x6e38d801b0af6 0x1c6c2b8822f0add)) (q (w 0x6e2b5801b066a 0xc1c00680790ad9 0x19c2b7405f8026 0x18e006856d0686) (w 0x19e33782031091 0x342b683430ade 0xb8c026807280f3 0x15c41c580790356))) (q (q (w 0x15ec1a1856f0662 0x342b684b500c6 0x4c18e831701e2 0x6c2bb805f0af2) (w 0xebc13982248037 0x15b415083430aee 0x882006c01b001a 0x15ba026c3af085a)) (q (w 0x17e00d800d02e2 0x17c2b286c70291 0x12d202fc01b042a 0x4c18e831705d2) (w 0x17c00d800d0ade 0x4e18b80ea801b 0x5da00dc3a301a1 0x18d202fc1590b2a)))) (q (q (q (w 0x55a031c485070e 0x74c0b08181026a 0x8ac04581f500de 0x12c00c812d01a6) (w 0x1ebc03781f480f3 0x12c00c81370c4e 0x198a03cc3a300f2 0xa1417b82330536)) (q (w 0x18c25585e5002a 0x1ac0328195030a 0x5740e9818108ea 0x8ac06881f50146) (w 0x640ac859501a6 0x12c1d184610506 0x4b403c805d00b6 0xcec10582f0802b))) (q (q (w 0x1bc0e081f5092e 0x12c1d180190366 0x19400a81d680cb 0x5340f04015825a) (w 0x74c0c0806300cb 0x12c00c83a900de 0x193c1ea80e680c7 0x1be0e084970676)) (q (w 0x82c0e981811092 0x54006806303ea 0x1f0203cc0190452 0x5e40e083db092e) (w 0x1e4040c1ab0366 0x8a403181f50416 0x18e00a800d0032 0x33424283870a69))))) (q (q (q (q (w 0x641d4806508ae 0x4c40de40798096 0xe7403181cf0d8e 0x192031c015001a) (w 0x641d48079092e 0x1e600c808080cb 0x7540c081d900dd 0x1940fa820b00f2)) (q (w 0x54006839d00c6 0x17d200ac2290032 0x18e1b98435037e 0x221c43981b51051) (w 0x1b041ee87dd0e4e 0xc9413f40658896 0x32037c27907ce 0xaa40064079908a))) (q (q (w 0x179402585f08103 0xe1426383888117 0x166c1a1859c8133 0x182c2aa85f6818b) (w 0x12c29340cd8bda 0x26c006404b8a4a 0x33e21e807c8137 0x12071c3970ea9)) (q (w 0xe6400240e7873e 0xb6016800c81d7 0x1752078c71b0a8d 0xec400640f78226) (w 0x3fe12e833e81f3 0x40e1c9839d0bed 0x149c29683430a49 0x10bc02b8077020b)))) (q (q (q (w 0x50c014801f02da 0x104003802f044e 0x47e0288084820f 0x640ba4107820e) (w 0xccc06b41358b3a 0x4ee24c823681af 0x1f4a0a4c1f50591 0x1c406414f8e36)) (q (w 0x58e25e82a082af 0x77a04cc4310131 0x83c03741678896 0x5c61d4800c80df) (w 0x32018c0310019 0x2f40064037806e 0x2f606480c6801b 0xb8a063c2d30029))) (q (q (w 0x32621c84930702 0x18425c80030125 0x60c0c784ad0946 0x2bc0a88153098a) (w 0xe09b815f02c2 0x1af2030c03b0179 0x21dc2f840938262 0xc3418040af8bde)) (q (w 0x54e0e1808482a3 0x1f320afc0190b91 0xd1405c417381f2 0x1034350875082ef) (w 0x2a4386869b07b6 0xb8c01a807282ff 0x9643880248303 0xa820c1c0f9088d)))))) (q (q (q (q (q (w 0x96c38e41898d92 0xf740cd8848831f 0x62e0c584be8337 0x7aa08fc02d023d) (w 0xc0a0d2c00d02e2 0x44c2eb41b7820e 0xf601e8060837b 0x212030c3370431)) (q (w 0x714040402d805a 0x166c002859c8103 0x2060038080837f 0x4fa0e1c2b30059) (w 0x1eec0e180c50786 0xcec0e880b8838b 0x7161ae81c4839b 0xd0c097814b0481))) (q (q (w 0x664044414b838a 0x1b1c2cd414b8296 0x166a0e2c191039a 0x176424b80150102) (w 0x7540d5816e8103 0x9320e7c435020e 0x394233871d080e 0x174414d814707ea)) (q (w 0x16bc2ee817907be 0x1492072c5c90416 0x3940e981310062 0x176c23d81cf0b36) (w 0x17640e280810bc6 0x7240a585c90386 0x71404085e30332 0x2060a585c90386)))) (q (q (q (w 0x19fa072c21f0dc5 0x196a0a3c10d043e 0x52e00384330492 0x2020bcc39103e9) (w 0x18440df4081806e 0x1eec2f581be8387 0x5c43928098838b 0x266006843106b6)) (q (w 0x726040833302ad 0x26404041c5838a 0x71601b81c50392 0xd6c0b8809b04d9) (w 0x540a385c88393 0x7140e48080802b 0xf40214147806e 0x5dc00580730826))) (q (q (w 0x1074101817e8017 0xf621982e505c6 0xf6c08d82e10e99 0xccc21984970a9e) (w 0x169c0e3800a8087 0x51c1cc80430666 0x46405e400b800e 0x9e013849310de)) (q (w 0xccc01e835d0015 0x9a005c1470732 0x136420e84250fd6 0x10e19984330cb6) (w 0x10c08cc7bb0b3d 0x16ca005c1470016 0x2f2021c4970fd6 0xf0c15640bd822e))))) (q (q (q (q (w 0x1eec00581c30016 0xa6410482308017 0x32606487e8822f 0x2c08dc0070fe1) (w 0x5fe1e9880082ef 0x4c073804301ae 0xab42188485028e 0x472005c1770016)) (q (w 0xa7a021c72f0356 0x20ac12040d787ee 0x11843a18088823b 0x2c0a58007023a) (w 0x1d1420e80428113 0xccc219803d0c76 0xccc0a38157073e 0x10e003882b0112))) (q (q (w 0x18ec32d841d004d 0x4ba013c3330866 0x51c021800b01ce 0x6ac06480268017) (w 0x109441585e303ca 0x1c0a584d9083a 0x2c0a3859b0666 0xf43f885da804f)) (q (w 0x2c1cf8333000e 0x166a013c027028e 0x9c2ec83c3002a 0x2c2f1800b092e) (w 0x8e01180bc802b 0xf603980b90826 0x1164253804705fd 0x1c7426f82b703f2)))) (q (q (q (w 0xff412e829909da 0xbb425083db0ff6 0x6a021c39f08f6 0x10c317886f0142) (w 0x10e0f281ab086a 0xe7c021808f01a5 0x10c01985c88087 0xbe4292833b00e2)) (q (w 0x16bc2ee81e50356 0x51c01385d9002a 0x54364800b0b36 0x52019c147025a) (w 0xce0a38033036e 0xfdc236818f05b5 0xf34203844d03ee 0x10e09681970d82))) (q (q (w 0x11e0a3837b0029 0x912044c15d01a1 0x8142e4408f8782 0x119c18383010f4a) (w 0xb7c20382b50d96 0x2240cc808f05b6 0xe7c2ee847909f6 0x176400a833b025a)) (q (w 0x11ec0a385af004e 0x6c40d680470a4a 0x11e00580330b36 0x177402380890085) (w 0xcc2cd812d073e 0x16bc01385d9002a 0x217c23d81470016 0x2e0a38015025a))))))) (q (q (q (q (q (q (w 0x560f2810703ad 0x2c2013c63d0015 0xce1df83bb01b2 0x10e3fd85bb03c9) (w 0x1a404a814502d5 0x1f6c0a74047800e 0x1264199834b017e 0x2260d9806680d3)) (q (w 0x862047c3d30431 0x54a04ac2a3054e 0x286213801101e2 0x6ac050885d0b35) (w 0x28621685450fba 0x2dc05081dd0bb5 0x1792050c71b009e 0x28603480a103ba))) (q (q (w 0x1792029c0530059 0x6a4213859b0f96 0x28402780b700a6 0x13c05b406980d2) (w 0x1a618380690626 0x1c07286e5044d 0x1b1c2d2843b03fe 0xc1c19a82e30322)) (q (w 0xcc4077406980d2 0xf940dd40a18656 0x109401187e88173 0x862011c03505ae) (w 0x68a05ec2e903fe 0x1c10b40bf800e 0x1e00380628193 0x1822031c35d0bc1)))) (q (q (q (w 0x8c03940d386ba 0x122c0e6860a8047 0xa7409881030bee 0x16942e980310a5a) (w 0x8a072c11b0f76 0x20e421d81ff02f6 0x39419a82e3006a 0x1f8429640238d9e)) (q (w 0x64419a85b900ea 0x7fc1e78219025a 0x21ac2f080d30876 0x8e07286cf0046) (w 0x1d619a85b90699 0x1d603a86e70c11 0x182c32a82b30109 0xba400885e100ea))) (q (q (w 0x169421d80bd054a 0x1c62011c0230f76 0xc6410c4075893a 0x602050c3310142) (w 0x34e0d580bd866a 0x19bc38c80830779 0x79c11a871b0936 0x16405083b28107)) (q (w 0x3c43dd80830b52 0x1a60348023046a 0x8c03484990cc9 0x52011c0230dda) (w 0x56c1554015825a 0xc6c1aa807b0a72 0x1f1c04a871480d3 0x182410080770a5a))))) (q (q (q (q (w 0x17da041c08700d2 0x20c24e814d03b2 0x17b42e981890bc2 0x20e30581b30046) (w 0x182429680770125 0x21c33f806902b6 0x8c2f6801d0bc2 0xd5403d875a80d3)) (q (w 0x14c2f0407b810e 0x24e01185ed003a 0x1822041c0830b49 0x20c03484970d92) (w 0xe6c42840698b4a 0xf7419084948107 0x17b40a685f7019a 0x182c01180930742))) (q (q (w 0x6ac27340a18ba6 0x44416884390186 0x1ec19080cd002a 0x284304849d069e) (w 0x178401180690126 0x1a1c30440158ba6 0x64400a83070636 0x18ba00ac5e10c16)) (q (w 0x44401d855704e2 0xee0388073069a 0xec13080410221 0x24c19d81c7007a) (w 0x562f08069002a 0xd3c1aa832d0129 0x17b400e80148077 0x1b42ab40158046)))) (q (q (q (w 0x1a608983648083 0x1a2036c0770401 0x18a034c0150046 0x5403486090226) (w 0x142409181f2802b 0x163413586e080c7 0x60a034c12d07ba 0xc440a440718936)) (q (w 0x1ce00a80230e36 0x19fc41a828b029d 0x151404584570676 0x1c4039831102ea) (w 0x8c00a80b70936 0x14a403685fa80e3 0x1c6c2cf80310cf6 0x1f2c00e859a80db))) (q (q (w 0x99c14682aa80e7 0x4ec19d867f048e 0x1cc00e85e50932 0x1184036805300e7) (w 0x2541bd852880db 0x17ec24c813b0cfe 0x1ee38d859f0196 0x1dc28f80290221)) (q (w 0xa60c887cb0d76 0x25418c806106a5 0x147a01dc4990076 0x16a409d803b06f6) (w 0xa603d80290f76 0x7401480730bb5 0x1c6c038846100da 0xa6011807d002a)))))) (q (q (q (q (q (w 0x44400f86d702d9 0x74213842f0322 0x5400ec02300fa 0x1b4c038401f8052) (w 0x7c00a80b70936 0x7e089801e8047 0x7c014c7bb0419 0x5600a801d0046)) (q (w 0x112c18788290de5 0x7e07a80fa803b 0x1812011c1f50bf1 0xefc1dd80b101b2) (w 0x18603186628077 0xa6414d821d0f31 0xe7409481b50846 0x3cc144815480c7))) (q (q (w 0x1b61ee801f002a 0x1c1433183750e81 0x1bc2208049033a 0x540c5820b072e) (w 0x17ec01385e68093 0x167401385a880df 0x1ce09a85a680e3 0x148c29385430a51)) (q (w 0xcfc06b840280ef 0x172c15085c880f7 0x22e005808a80fb 0x175a049c15f0b95) (w 0x1792013c5cb004e 0x442cd40958016 0x10ec13140118b3a 0x2840c8884a8143)))) (q (q (q (w 0xc608c80310a52 0x10e4006807f0d71 0x1672006c35b02e2 0x179c23d800d0f76) (w 0x1214086808e801b 0x167436485ef1006 0x17c400581130132 0x3600a85e7001a)) (q (w 0x3600680310236 0x211a018c7bb00e1 0xdc03c81a5051e 0x4fa03cc015018a) (w 0x17940d9814d0166 0xd0c02980790016 0x1e600682d3002a 0x1e4169805303dd))) (q (q (w 0xda403cc015001a 0x23e3dd807280ff 0x2042f2869f0bf5 0x26600a807f00a6) (w 0x5402986c90189 0x1722047c015011e 0xdc2ee81db0092 0x14c00a80790686)) (q (w 0xe5c0cd40498132 0x8c15085c90416 0x5404c808f00fe 0x8e01b80530092) (w 0x12601180530341 0x4dc05685e90005 0x8c2f881b30bce 0x5403f80530102))))) (q (q (q (q (w 0xbcc03680a48007 0x18c0cd84e304f6 0x21cc2f485d903b6 0xc039801507ba) (w 0x8c2f885e70092 0x5403f80530102 0xc01b807c8007 0x1fc0bc804900a6)) (q (w 0x540248053027e 0xc16980308007 0x1a4c3d44023802a 0x19bc3718203052e) (w 0x4418380498b32 0xb1436481930d0e 0x32029c00305a6 0x18e00182d30112))) (q (q (w 0x169c18d80110091 0xc169805300c6 0x1982008c023058a 0xd3428f82970262) (w 0x19bc19a80c90f4a 0xc169800d002a 0x6040d580668047 0x8c029c3350093)) (q (w 0x3403f87bb0b4e 0x54018800305a6 0xa2011c00305a6 0x32008c0230022) (w 0xb4c00a80110722 0x1e4c016400d8006 0x3421d807f0f1e 0xe2001c0370006)))) (q (q (q (w 0x1464006c0030242 0x4600185ad03b6 0x114000840d0155 0x3a42d682ff0b3e) (w 0x6443dd80850022 0x80c0ed811b0042 0xb4c00180330cde 0x21ac41c80588003)) (q (w 0x619a80010023 0x4400a86c700e1 0xb4c19a80010322 0x60018015073e) (w 0x2c0e083c50005 0x25c0df80150002 0x5c04840118002 0x17a400181db0222))) (q (q (w 0x5e00081910bb2 0x404003817f0ee1 0x19f424b8803021a 0x176418d80170be2) (w 0x1e00085ef0022 0x1ec197825906ed 0x402582290f4a 0x97c1858060802f)) (q (w 0x1f40e580fd022e 0xfc27a80bb002e 0x24402581ab1116 0x4e42d6872f001a) (w 0x4b417f819103c6 0x17bc00382c50116 0x17a400a800303b6 0x3a40a040078002))))))))) (q (q (q (q (q (q (w 0xf34186813309ae 0x2bc34381270796 0x42f481db0be2 0x4b4003819f08c2) (w 0x10408840218006 0x71c011c33b007a 0xc0f185270022 0x1762010c0210002)) (q (w 0x1c0cf80210446 0x6407b40078002 0x542010c015000e 0x1a1c0b38127035e) (w 0x7940cf81db031a 0x1ef2014c003025a 0x62c01f8043076e 0xcec01e826f0a46))) (q (q (w 0x7940d58029037a 0x234008815903c6 0xc010819f0e9e 0x8600a80070032) (w 0x21c27e812b0431 0xb4011849c805b 0x1cbc29781ab007e 0x4421e81e30322)) (q (w 0x5400380190006 0x374084801a8047 0x794096802901d2 0x234010801102b2) (w 0xc011819f0e9e 0x4600a80070032 0x16b426984f5002d 0x6ac0d7803f0026)))) (q (q (q (w 0x644025800d0e5e 0x1794000809303c6 0x442f185dd0016 0x4b400a8007000a) (w 0x103402a400d8006 0x7bc391827d00d2 0x76c006814d050a 0x2c2f280030002)) (q (w 0x1c00280110bc6 0x2c2f28029002a 0x5400380050022 0x60018015073e) (w 0xe0d980a90049 0x4ba003c00100ad 0xf740dc400d8002 0xe7c0ac85950023))) (q (q (w 0x58416a83468027 0x5642ca817d027a 0x184c0b483230896 0xf9414280130896) (w 0x5642ca839f0372 0x560cc872e8027 0x5940b080a30b45 0x16541c88010802f)) (q (w 0xb2c2e6401182b2 0x11f400b4019804e 0x7c40ac859509ae 0x5e0d38681024a) (w 0x17da00dc001023d 0x8623d809f0596 0x142011c2a1019d 0x40a140258002))))) (q (q (q (q (w 0xb6000809c8053 0xa4a018c0010521 0x405f40338002 0xf600081148073) (w 0xbba01fc00101d9 0x412040418002 0x2600080088087 0x26a022c0010529)) (q (w 0x408340518002 0x15e00081c880ab 0x212000c00102dd 0x36a02cc0250ca2) (w 0x9404240618366 0x1c02b402f805e 0x18e1d0828680af 0x19e2ed872301bd))) (q (q (w 0xfbc22a80e100ed 0xc33782e90192 0x6c169847b0366 0x17a001c2290086) (w 0x6540358251001e 0x1cbc0eb803b030a 0x6cc09680670032 0xe7c169847b000e)) (q (w 0x82001c0030036 0x1042e9400f809a 0x8602785f68033 0x6c031800f0031) (w 0xc02180210086 0xf8c3fd40038236 0x2d2007c3a10532 0x860d980a306e2)))) (q (q (q (w 0xa01dc1b30029 0xdc2e440038182 0xd0c0064041800e 0x62020c0030082) (w 0xd9200cc041006e 0x112011c13f0046 0x115408240378056 0x6421e81b3006e)) (q (w 0xde00385c90006 0x1154025802b0011 0x172c003813f0366 0xc01b83430032) (w 0xd7c15886a48013 0x2e423283c90602 0x1d04093887d030e 0xd6c1d380090896))) (q (q (w 0xa1c010872f0bce 0x17a42e581b3025a 0x16541cf80370686 0x6a2004c0190006) (w 0x8a015c0070596 0x1c00c802b0076 0x7ba004c0030012 0x4fc2ee801100ae)) (q (w 0x8a400380c70686 0x46001800d0012 0x15c2fb81b303b1 0x8a4001800d0022) (w 0x3e416e40118012 0x8a400380510022 0x18408740118012 0x344007812d014e)))))) (q (q (q (q (q (w 0x4400483a1025a 0x1c00185d90bd2 0x4c23f8652801f 0x177409f844b0372) (w 0x16540038005018e 0x2400883a10006 0xc2412182c6800b 0x112c15780210ca6)) (q (w 0x61c02d805d02c6 0x242fe8595032e 0xc1b2813f0022 0x3c00380050bc2) (w 0x5c18482c68027 0x61c0cb80130042 0xabc0d9816307c2 0xd942f085fd027e))) (q (q (w 0x1654003800f000a 0x1600480110006 0x1c6c09f80630291 0xc0048011000a) (w 0xec0084003800e 0x2542f040038006 0x2f401a817a800b 0xccc114810b0cb6)) (q (w 0x8ac03740098566 0x4b400180270586 0xacc301400f8036 0xc007860b0ba6) (w 0xda406980e2801f 0x4633782030452 0xcd400881570bf5 0x3c00380030016)))) (q (q (q (w 0xda400440118036 0x17da004c0030c16 0x182c199800902ae 0x26001800f0022) (w 0x242f6800b0381 0xa82004c0070006 0x171c042400f802a 0x6ac17c8105004a)) (q (w 0xa84305833b001e 0x6c00482d30686 0x260038003000a 0x4b401780830bad) (w 0x2438d80030bf6 0xe004867b0036 0x17ac02b80530b3d 0x5cc2d2807100b2))) (q (q (w 0x1d2004c00305a6 0xa5c33786e30192 0xb0c2cf83dd0ff6 0x16940058071073e) (w 0x2416980070dda 0xda4024400f8006 0x440ab859e8023 0x16641d083350b52)) (q (w 0x260018009001e 0x2c21982810b49 0x2600180070012 0x8c33d87b10b51) (w 0x2406285a50b36 0x1c5a001c003000e 0x2623283cb1052 0xe4018802d008d))))) (q (q (q (w 0x2e001843b007a 0x18fc370801f01fd 0x15435d836d10e6 0x6c0018395025a) (w 0x664442400f87ba 0x621d80550002 0xa005c00b0085 0x182a000c00b0002)) (q (w 0xc01f85fb01d6 0x2e00380050036 0x2a000c0010019 0x1e7c06a400b8066) (w 0x194007400d888a 0x1784002801b072a 0x1c2ee85af0bb6 0x160008003007e))) (q (q (w 0x6bc360801d0011 0xf7422581d7036a 0x16f4150812d00aa 0x1407385f70bfa) (w 0x6c001803f0002 0x600180010016 0x10bc01f80290019 0x10006)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u112 (R u79 (R u76 Z810 76) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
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
  have u74 := (R (R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92) u108 108)
  have u68 := (R (R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92) u108 108)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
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
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s2610983 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1760 u66 66),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4158⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1972 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1111 85),(R u101 Z2320 101),Z3765,(R u85 Z1111 85)⟩,⟨Z1500,Z2639,Z4037,Z1500⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z1808,(R u121 Z2942 121),(R u68 (R u65 Z118 65) 68)⟩,⟨Z936,(R u112 Z2042 112),Z3318,Z936⟩,⟨(R u32 Z1187 32),Z2382,Z3905,(R u32 Z1187 32)⟩,⟨(R u14 Z1520 14),(R u56 Z2666 56),Z4059,(R u14 Z1520 14)⟩⟩,⟨⟨(R u79 Z344 79),(R u37 Z1880 37),(R (R Z3100 u92 92) u122 122),(R u79 Z344 79)⟩,⟨Z980,(R u121 Z2106 121),Z3500,Z980⟩,⟨Z1256,(R u79 Z2424 79),Z3992,Z1256⟩,⟨(R u79 Z1595 79),(R u101 (R u85 Z2736 85) 101),Z4099,(R u79 Z1595 79)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R u37 Z1911 37),Z3158,(R (R Z534 u12 12) u15 15)⟩,⟨(R u85 Z1061 85),(R Z2217 u108 108),Z3639,(R u85 Z1061 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R u114 Z2589 114) u122 122),Z4016,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u56 Z2813 56),Z4121,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1772,(R u57 Z2925 57),Z4165⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1986 101),Z3258,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1140 21),Z2335,Z3816,(R u21 Z1140 21)⟩,⟨(R u14 Z1506 14),Z2644,Z4043,(R u14 Z1506 14)⟩⟩,⟨⟨(R u76 (R u68 Z172 68) 76),Z1818,(R u121 Z3026 121),(R u76 (R u68 Z172 68) 76)⟩,⟨Z945,(R u112 Z2055 112),Z3322,Z945⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2406 u15 15) u48 48),Z3911,(R u56 (R u32 Z1197 32) 56)⟩,⟨(R (R Z1550 u78 78) u96 96),(R u114 Z2677 114),Z4064,(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),(R u101 Z1890 101),Z3105,(R (R Z429 u10 10) u137 137)⟩,⟨Z989,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3506,Z989⟩,⟨(R u121 Z1280 121),(R u112 Z2475 112),Z3996,(R u121 Z1280 121)⟩,⟨(R u79 Z1599 79),Z2753,Z4103,(R u79 Z1599 79)⟩⟩,⟨⟨(R u14 Z681 14),(R u101 Z1934 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u14 Z681 14)⟩,⟨(R u85 Z1068 85),(R (R Z2221 u75 75) u108 108),Z3661,(R u85 Z1068 85)⟩,⟨(R Z1389 u92 92),Z2594,Z4021,(R Z1389 u92 92)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2824,Z4127,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1785,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z32 65)⟩,⟨Z900,(R u101 Z1997 101),Z3262,Z900⟩,⟨(R u21 Z1144 21),(R u14 Z2347 14),Z3865,(R u21 Z1144 21)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R u56 Z2652 56),Z4048,(R u32 (R u14 Z1512 14) 32)⟩⟩,⟨⟨(R u76 (R u68 Z184 68) 76),(R (R (R Z1843 u4 4) u44 44) u164 164),(R u121 Z3036 121),(R u76 (R u68 Z184 68) 76)⟩,⟨Z957,(R u57 Z2070 57),Z3328,Z957⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u112 Z2413 112),Z3981,(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u32 Z1558 32),(R u114 Z2688 114),Z4082,(R u32 Z1558 32)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R u101 Z1896 101),(R u57 Z3117 57),(R u76 (R u74 Z488 74) 76)⟩,⟨(R (R (R Z1014 u4 4) u28 28) u148 148),(R (R Z2164 u108 108) u122 122),Z3522,(R (R (R Z1014 u4 4) u28 28) u148 148)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u112 (R Z2485 u80 80) 112),Z4004,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R (R u32 (R Z1627 u28 28) 32) u160 160),(R Z2778 u50 50),Z4109,(R (R u32 (R Z1627 u28 28) 32) u160 160)⟩⟩,⟨⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1957,(R Z3205 u122 122),(R (R u79 (R Z773 u75 75) 79) u80 80)⟩,⟨Z1076,(R u37 Z2284 37),Z3670,Z1076⟩,⟨(R Z1393 u75 75),(R (R Z2616 u59 59) u179 179),Z4027,(R Z1393 u75 75)⟩,⟨Z1725,(R Z2855 u120 120),Z4132,Z1725⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1797,(R u121 Z2938 121),(R u1 Z102 1)⟩,⟨(R u114 Z922 114),(R u56 Z2017 56),(R u112 Z3296 112),(R u114 Z922 114)⟩,⟨(R u85 Z1168 85),(R u112 Z2366 112),Z3899,(R u85 Z1168 85)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z2656,Z4053,(R u32 (R u14 Z1516 14) 32)⟩⟩,⟨⟨Z289,(R Z1865 u108 108),(R u121 Z3040 121),Z289⟩,⟨Z969,(R u121 Z2093 121),Z3488,Z969⟩,⟨(R u57 Z1242 57),(R u112 (R u79 Z2417 79) 112),Z3985,(R u57 Z1242 57)⟩,⟨Z1571,(R u37 (R u21 Z2710 21) 37),Z4092,Z1571⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u78 78),Z1905,(R u121 Z3137 121),(R (R u74 (R Z510 u66 66) 74) u78 78)⟩,⟨(R u21 Z1044 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3610,(R u21 Z1044 21)⟩,⟨Z1341,(R Z2511 u50 50),Z4012,Z1341⟩,⟨(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2803 u120 120),Z4114,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨Z830,(R u37 Z1961 37),(R Z3210 u122 122),Z830⟩,⟨(R u21 Z1083 21),(R u101 Z2304 101),Z3752,(R u21 Z1083 21)⟩,⟨(R u85 Z1481 85),Z2625,Z4032,(R u85 Z1481 85)⟩,⟨(R Z1737 u50 50),(R u56 Z2875 56),Z4152,(R Z1737 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1765,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4159⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1974 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1130 21),(R u101 Z2322 101),Z3769,(R u21 Z1130 21)⟩,⟨(R u32 Z1501 32),Z2641,Z4038,(R u32 Z1501 32)⟩⟩,⟨⟨(R u65 Z126 65),Z1811,(R u121 Z2943 121),(R u65 Z126 65)⟩,⟨Z941,(R u112 Z2046 112),Z3319,Z941⟩,⟨(R u56 Z1189 56),Z2394,Z3906,(R u56 Z1189 56)⟩,⟨Z1533,Z2667,Z4060,Z1533⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1885 37),(R (R (R Z3101 u92 92) u108 108) u122 122),(R Z349 u69 69)⟩,⟨Z982,Z2112,Z3501,Z982⟩,⟨(R u121 Z1265 121),Z2425,Z3993,(R u121 Z1265 121)⟩,⟨(R u79 Z1596 79),(R u101 (R u85 Z2742 85) 101),Z4100,(R u79 Z1596 79)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R u37 Z1913 37),Z3168,(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1064 85),(R (R Z2218 u75 75) u108 108),Z3641,(R u85 Z1064 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R u114 Z2591 114) u122 122),Z4017,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u56 Z2814 56),Z4122,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1773,(R u57 Z2926 57),Z4166⟩,⟨Z883,(R u101 Z1987 101),Z3259,Z883⟩,⟨(R u21 Z1141 21),(R u14 Z2336 14),Z3817,(R u21 Z1141 21)⟩,⟨Z1507,Z2645,Z4044,Z1507⟩⟩,⟨⟨(R u68 Z174 68),Z1819,(R u121 Z3027 121),(R u68 Z174 68)⟩,⟨Z946,(R Z2060 u120 120),Z3325,Z946⟩,⟨(R u32 Z1199 32),(R u112 Z2409 112),Z3913,(R u32 Z1199 32)⟩,⟨Z1553,Z2682,Z4079,Z1553⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R u101 Z1891 101),(R u57 Z3106 57),(R u74 (R u65 Z441 65) 74)⟩,⟨Z990,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3517,Z990⟩,⟨Z1282,(R u112 (R Z2482 u108 108) 112),Z3997,Z1282⟩,⟨(R Z1601 u96 96),(R u56 Z2767 56),Z4104,(R Z1601 u96 96)⟩⟩,⟨⟨(R u14 Z687 14),(R u101 Z1936 101),(R (R Z3183 u58 58) u190 190),(R u14 Z687 14)⟩,⟨(R u85 Z1069 85),(R Z2222 u75 75),Z3663,(R u85 Z1069 85)⟩,⟨(R (R Z1390 u75 75) u92 92),Z2610,Z4022,(R (R Z1390 u75 75) u92 92)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z2849,Z4128,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1787,(R u121 Z2935 121),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z906 u50 50),(R u101 Z1998 101),Z3263,(R Z906 u50 50)⟩,⟨(R Z1154 u151 151),(R u14 Z2348 14),Z3866,(R Z1154 u151 151)⟩,⟨(R u32 Z1513 32),(R u56 Z2653 56),Z4049,(R u32 Z1513 32)⟩⟩,⟨⟨(R u76 (R u68 Z185 68) 76),(R (R (R Z1844 u4 4) u44 44) u164 164),(R u121 Z3037 121),(R u76 (R u68 Z185 68) 76)⟩,⟨Z959,(R u57 Z2074 57),Z3424,Z959⟩,⟨(R (R Z1232 u96 96) u120 120),(R u112 Z2414 112),Z3982,(R (R Z1232 u96 96) u120 120)⟩,⟨(R u32 Z1560 32),(R u114 Z2689 114),Z4084,(R u32 Z1560 32)⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),(R u101 Z1898 101),(R u57 Z3118 57),(R u76 (R u74 Z489 74) 76)⟩,⟨(R (R (R Z1015 u4 4) u28 28) u148 148),Z2170,Z3524,(R (R (R Z1015 u4 4) u28 28) u148 148)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u112 (R (R Z2486 u80 80) u108 108) 112),Z4007,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u114 Z2796 114),Z4111,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1958,(R Z3206 u122 122),(R (R u79 (R Z775 u75 75) 79) u80 80)⟩,⟨(R u21 Z1077 21),(R u37 Z2287 37),Z3689,(R u21 Z1077 21)⟩,⟨(R u21 Z1458 21),(R (R Z2618 u59 59) u179 179),Z4028,(R u21 Z1458 21)⟩,⟨Z1727,(R Z2856 u120 120),Z4148,Z1727⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1799,(R u121 Z2939 121),(R u1 Z103 1)⟩,⟨(R u114 Z924 114),(R u56 Z2023 56),(R u112 Z3302 112),(R u114 Z924 114)⟩,⟨(R u85 Z1170 85),(R u112 Z2367 112),Z3900,(R u85 Z1170 85)⟩,⟨(R u14 Z1517 14),Z2657,Z4054,(R u14 Z1517 14)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1873 37),(R u121 Z3041 121),(R u79 Z331 79)⟩,⟨Z970,(R u121 Z2096 121),Z3495,Z970⟩,⟨(R u57 Z1245 57),(R u112 (R u79 Z2418 79) 112),Z3986,(R u57 Z1245 57)⟩,⟨(R Z1579 u15 15),(R u37 (R u21 Z2716 21) 37),Z4094,(R Z1579 u15 15)⟩⟩,⟨⟨Z528,(R u37 Z1907 37),(R u121 Z3138 121),Z528⟩,⟨(R u21 Z1046 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3613,(R u21 Z1046 21)⟩,⟨Z1355,(R u121 (R u114 Z2516 114) 121),Z4013,Z1355⟩,⟨Z1659,Z2806,Z4117,Z1659⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1969 37),Z3211,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1085 21),(R u101 Z2307 101),Z3755,(R u21 Z1085 21)⟩,⟨(R u85 Z1487 85),Z2626,Z4033,(R u85 Z1487 85)⟩,⟨(R u114 Z1750 114),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4153,(R u114 Z1750 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1770,(R u57 Z2923 57),Z4160⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1983 u167 167),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1131 21),Z2325,Z3773,(R u21 Z1131 21)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z2642,Z4039,(R u32 (R u14 Z1503 14) 32)⟩⟩,⟨⟨(R u65 Z127 65),Z1813,(R u121 Z2944 121),(R u65 Z127 65)⟩,⟨Z943,(R u112 Z2048 112),Z3320,Z943⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2399,Z3907,(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1544,(R u114 Z2675 114),Z4062,Z1544⟩⟩,⟨⟨Z406,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3102 u92 92) u108 108) u122 122),Z406⟩,⟨Z983,Z2117,Z3503,Z983⟩,⟨(R u121 Z1274 121),(R u79 Z2427 79),Z3994,(R u121 Z1274 121)⟩,⟨Z1597,(R u101 (R u85 Z2745 85) 101),Z4101,Z1597⟩⟩,⟨⟨(R u14 Z674 14),(R u101 Z1932 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u14 Z674 14)⟩,⟨(R u85 Z1065 85),(R (R Z2219 u75 75) u108 108),Z3644,(R u85 Z1065 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R u114 Z2592 114) u122 122),Z4018,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u56 Z2815 56),Z4123,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1774,(R u57 Z2927 57),Z4167⟩,⟨Z894,(R u101 Z1995 101),Z3260,Z894⟩,⟨(R u21 Z1142 21),(R u14 Z2339 14),Z3823,(R u21 Z1142 21)⟩,⟨(R u14 Z1510 14),Z2646,Z4045,(R u14 Z1510 14)⟩⟩,⟨⟨(R u76 (R u68 Z175 68) 76),(R (R Z1839 u44 44) u164 164),(R u121 Z3028 121),(R u76 (R u68 Z175 68) 76)⟩,⟨Z954,Z2064,Z3326,Z954⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u112 Z2411 112),Z3915,(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u32 Z1554 32),Z2683,Z4080,(R u32 Z1554 32)⟩⟩,⟨⟨(R u65 Z449 65),(R u101 Z1894 101),(R u57 Z3111 57),(R u65 Z449 65)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3519,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1288,(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3998,Z1288⟩,⟨(R u32 Z1608 32),(R u56 Z2768 56),Z4107,(R u32 Z1608 32)⟩⟩,⟨⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u101 Z1937 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R u79 (R Z771 u75 75) 79) u80 80)⟩,⟨(R u85 Z1073 85),Z2276,Z3665,(R u85 Z1073 85)⟩,⟨(R (R Z1391 u75 75) u92 92),Z2613,Z4023,(R (R Z1391 u75 75) u92 92)⟩,⟨Z1712,Z2850,Z4130,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1788,(R u121 Z2936 121),(R u1 Z45 1)⟩,⟨(R Z908 u50 50),(R u101 Z2000 101),Z3291,(R Z908 u50 50)⟩,⟨(R u85 Z1166 85),(R u112 Z2356 112),Z3868,(R u85 Z1166 85)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R u56 Z2654 56),Z4051,(R u32 (R u14 Z1514 14) 32)⟩⟩,⟨⟨(R u68 Z186 68),Z1845,(R u121 Z3038 121),(R u68 Z186 68)⟩,⟨Z962,(R u57 Z2076 57),Z3427,Z962⟩,⟨Z1235,(R u112 (R u79 Z2415 79) 112),Z3983,Z1235⟩,⟨(R u32 Z1562 32),(R Z2698 u120 120),Z4089,(R u32 Z1562 32)⟩⟩,⟨⟨(R u74 Z495 74),(R u101 Z1901 101),Z3129,(R u74 Z495 74)⟩,⟨(R u68 Z1025 68),Z2183,Z3525,(R u68 Z1025 68)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u112 (R (R Z2487 u80 80) u108 108) 112),Z4008,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u114 Z2797 114),Z4112,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u79 (R Z776 u75 75) 79),(R u37 Z1959 37),(R Z3207 u122 122),(R u79 (R Z776 u75 75) 79)⟩,⟨(R u21 Z1078 21),(R u37 Z2290 37),Z3694,(R u21 Z1078 21)⟩,⟨(R Z1470 u157 157),(R (R Z2619 u59 59) u179 179),Z4029,(R Z1470 u157 157)⟩,⟨Z1730,(R u56 Z2862 56),Z4149,Z1730⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1800,(R u121 Z2940 121),(R u1 Z104 1)⟩,⟨(R u114 Z927 114),(R u56 Z2030 56),(R (R Z3312 u96 96) u120 120),(R u114 Z927 114)⟩,⟨(R u85 Z1171 85),(R u112 Z2369 112),Z3901,(R u85 Z1171 85)⟩,⟨Z1518,(R u56 Z2664 56),Z4055,Z1518⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1875 37),Z3052,(R u79 Z334 79)⟩,⟨Z971,(R u121 Z2100 121),Z3496,Z971⟩,⟨(R u57 Z1248 57),Z2420,Z3990,(R u57 Z1248 57)⟩,⟨(R u79 Z1591 79),(R u37 (R u21 Z2719 21) 37),Z4097,(R u79 Z1591 79)⟩⟩,⟨⟨Z532,(R u37 Z1908 37),(R u121 Z3143 121),Z532⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3632,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1358,(R u114 Z2579 114),Z4014,Z1358⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u56 Z2811 56),Z4118,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1970 37),Z3225,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1107 85),(R u101 Z2311 101),Z3756,(R u85 Z1107 85)⟩,⟨(R u85 Z1490 85),Z2627,Z4034,(R u85 Z1490 85)⟩,⟨(R u114 Z1752 114),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4156,(R u114 Z1752 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1771,(R u57 Z2924 57),Z4161⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1985 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1133 21),Z2329,Z3774,(R u21 Z1133 21)⟩,⟨(R u32 Z1504 32),Z2643,Z4040,(R u32 Z1504 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1814,(R (R u121 Z2945 121) u122 122),(R u65 Z130 65)⟩,⟨Z944,(R u112 Z2052 112),Z3321,Z944⟩,⟨(R u32 Z1193 32),(R (R Z2404 u15 15) u48 48),Z3908,(R u32 Z1193 32)⟩,⟨(R (R Z1547 u78 78) u96 96),(R u114 Z2676 114),Z4063,(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u101 Z1889 101),(R (R (R Z3104 u92 92) u108 108) u122 122),(R u1 Z420 1)⟩,⟨Z985,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3505,Z985⟩,⟨(R u121 Z1277 121),(R u79 Z2428 79),Z3995,(R u121 Z1277 121)⟩,⟨(R u79 Z1598 79),(R u101 (R u85 Z2746 85) 101),Z4102,(R u79 Z1598 79)⟩⟩,⟨⟨(R u14 Z675 14),(R u101 Z1933 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u14 Z675 14)⟩,⟨(R u85 Z1066 85),(R (R Z2220 u75 75) u108 108),Z3649,(R u85 Z1066 85)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R u114 Z2593 114) u122 122),Z4020,(R (R Z1388 u75 75) u92 92)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2823,Z4126,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1782,(R u57 Z2928 57),(R u65 Z31 65)⟩,⟨Z897,(R u101 Z1996 101),Z3261,Z897⟩,⟨(R u21 Z1143 21),Z2346,Z3854,(R u21 Z1143 21)⟩,⟨(R u32 Z1511 32),Z2647,Z4047,(R u32 Z1511 32)⟩⟩,⟨⟨(R u76 (R u68 Z176 68) 76),(R (R (R Z1842 u4 4) u44 44) u164 164),(R u121 Z3029 121),(R u76 (R u68 Z176 68) 76)⟩,⟨Z956,(R u57 Z2067 57),Z3327,Z956⟩,⟨(R u56 Z1201 56),(R u112 (R u79 Z2412 79) 112),Z3916,(R u56 Z1201 56)⟩,⟨(R u32 Z1557 32),(R u114 Z2687 114),Z4081,(R u32 Z1557 32)⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z1895 101),(R u57 Z3112 57),(R u65 Z450 65)⟩,⟨(R (R (R Z1013 u4 4) u28 28) u148 148),Z2148,Z3521,(R (R (R Z1013 u4 4) u28 28) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u112 (R (R Z2484 u80 80) u108 108) 112),Z4003,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u32 Z1620 32),(R u56 Z2769 56),Z4108,(R u32 Z1620 32)⟩⟩,⟨⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u101 Z1939 101),Z3198,(R (R u79 (R Z772 u75 75) 79) u80 80)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2278 37),Z3668,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z2615 u59 59) u179 179),Z4024,(R (R Z1392 u75 75) u92 92)⟩,⟨Z1723,(R Z2853 u120 120),Z4131,Z1723⟩⟩⟩,⟨⟨⟨Z88,Z1796,(R u121 Z2937 121),Z88⟩,⟨Z920,Z2011,(R u112 Z3293 112),Z920⟩,⟨(R u85 Z1167 85),(R u112 Z2358 112),Z3871,(R u85 Z1167 85)⟩,⟨(R u32 Z1515 32),Z2655,Z4052,(R u32 Z1515 32)⟩⟩,⟨⟨(R u76 (R u68 Z187 68) 76),Z1850,(R u121 Z3039 121),(R u76 (R u68 Z187 68) 76)⟩,⟨Z967,(R u57 Z2080 57),Z3428,Z967⟩,⟨(R u57 Z1239 57),(R u112 Z2416 112),Z3984,(R u57 Z1239 57)⟩,⟨Z1566,Z2700,Z4090,Z1566⟩⟩,⟨⟨(R u76 (R u74 Z501 74) 76),(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),(R u76 (R u74 Z501 74) 76)⟩,⟨(R Z1037 u92 92),Z2188,Z3560,(R Z1037 u92 92)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2488,Z4011,(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u114 Z2798 114),Z4113,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u32 (R u14 Z791 14) 32),(R u37 Z1960 37),(R Z3209 u122 122),(R u32 (R u14 Z791 14) 32)⟩,⟨(R u21 Z1080 21),(R Z2299 u173 173),Z3750,(R u21 Z1080 21)⟩,⟨(R u85 Z1475 85),(R (R Z2620 u59 59) u179 179),Z4031,(R u85 Z1475 85)⟩,⟨(R Z1735 u50 50),(R u56 Z2863 56),Z4151,(R Z1735 u50 50)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z1801,(R u121 Z2941 121),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z930 u66 66),(R Z2033 u48 48),Z3317,(R Z930 u66 66)⟩,⟨Z1182,(R Z2380 u78 78),Z3902,Z1182⟩,⟨(R u14 Z1519 14),(R u56 Z2665 56),Z4058,(R u14 Z1519 14)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1876 37),(R (R Z3099 u108 108) u122 122),(R u79 Z335 79)⟩,⟨Z972,(R u121 Z2102 121),Z3498,Z972⟩,⟨(R u57 Z1251 57),(R u79 Z2421 79),Z3991,(R u57 Z1251 57)⟩,⟨Z1592,(R u37 (R u21 Z2720 21) 37),Z4098,Z1592⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u37 Z1910 37),(R u121 Z3144 121),(R (R Z533 u12 12) u15 15)⟩,⟨(R u85 Z1060 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3635,(R u85 Z1060 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R u114 Z2588 114) u122 122),Z4015,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u56 Z2812 56),Z4119,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1971 37),Z3231,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1109 85),(R u101 Z2317 101),Z3757,(R u85 Z1109 85)⟩,⟨Z1496,Z2630,Z4036,Z1496⟩,⟨(R u114 Z1755 114),(R (R u56 Z2882 56) u184 184),Z4157,(R u114 Z1755 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
