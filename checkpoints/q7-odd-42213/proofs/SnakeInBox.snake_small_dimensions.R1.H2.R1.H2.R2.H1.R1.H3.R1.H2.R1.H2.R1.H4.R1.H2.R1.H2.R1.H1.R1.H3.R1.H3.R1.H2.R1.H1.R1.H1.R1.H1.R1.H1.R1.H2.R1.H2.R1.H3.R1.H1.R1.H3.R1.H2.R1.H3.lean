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
private def s2516497 : Store4 := (node (node (node (node (node (lf 57349) (lf 53331750412361) (lf 1015892) (lf 57349)) (node (lf 6241394709) (lf 129757942939812) (lf 6241394709) (lf 6241394709)) (node (lf 16040583343) (lf 69827243663455) (lf 16040583343) (lf 16040583343)) (node (lf 4161241136) (lf 3187075) (lf 4161241136) (lf 4161241136))) (node (node (lf 13221666949) (lf 52232641372183) (lf 1925244) (lf 13221666949)) (node (lf 811043) (lf 8121032745) (lf 811043) (lf 811043)) (node (lf 92484965266054652776169490) (lf 3293443) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1630279) (lf 100066832859176) (lf 1630279) (lf 1630279))) (node (node (lf 13490266249) (lf 6241869909) (lf 13490266249) (lf 13490266249)) (node (lf 88859811120685952352403462) (lf 8523735143) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1499302) (lf 3227943) (lf 1499302) (lf 1499302)) (node (lf 468418346611146760) (lf 876596) (lf 468418346611146760) (lf 468418346611146760))) (node (node (lf 46732801122309) (lf 69825364418639) (lf 46732801122309) (lf 46732801122309)) (node (lf 10994736881380318609442) (lf 1007667) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 8389107765) (lf 3162443) (lf 8389107765) (lf 8389107765)) (node (lf 6241755205) (lf 14362894422) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 1106053) (lf 6510223437) (lf 15772336214) (lf 1106053)) (node (lf 122058542678170) (lf 61029808136231) (lf 122058542678170) (lf 122058542678170)) (node (lf 3288719401) (lf 69827176415294) (lf 3288719401) (lf 3288719401)) (node (lf 565315) (lf 9664364560) (lf 565315) (lf 565315))) (node (node (lf 4764917767) (lf 51682885550102) (lf 4764917767) (lf 4764917767)) (node (lf 10773096719422698307588) (lf 128108608430249) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 32988905898004) (lf 3178761) (lf 32988905898004) (lf 32988905898004)) (node (lf 56630687948871) (lf 126455112319016) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1204243) (lf 6510321749) (lf 1204243) (lf 1204243)) (node (lf 26940786663461) (lf 69826438291503) (lf 26940786663461) (lf 26940786663461)) (node (lf 499771) (lf 3260715) (lf 499771) (lf 499771)) (node (lf 1044949476249731208) (lf 17046683700) (lf 1044949476249731208) (lf 1044949476249731208))) (node (node (lf 1252030384766599174) (lf 15101321423) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 7315267629) (lf 67076786634802) (lf 7315267629) (lf 7315267629)) (node (lf 4228309039) (lf 3342667) (lf 4228309039) (lf 4228309039)) (node (lf 6376005711) (lf 17046683715) (lf 6376005711) (lf 6376005711)))) (node (node (node (lf 1597587) (lf 5839167571) (lf 15033262176) (lf 1597587)) (node (lf 794657) (lf 495453140528185382) (lf 794657) (lf 794657)) (node (lf 401453) (lf 2105568) (lf 401453) (lf 401453)) (node (lf 1614019) (lf 426019) (lf 1614019) (lf 1614019))) (node (node (lf 40134925950983) (lf 14899929286) (lf 40134925950983) (lf 40134925950983)) (node (lf 30239724216359) (lf 876643) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638307581975) (lf 3293463) (lf 34638307581975) (lf 34638307581975)) (node (lf 8486430125394151096454) (lf 12214255668) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 10403094675) (lf 8389369941) (lf 10403094675) (lf 10403094675)) (node (lf 468400752277356552) (lf 7315726385) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 4094074925) (lf 3277119) (lf 4094074925) (lf 4094074925)) (node (lf 1679555) (lf 123157516910646) (lf 1679555) (lf 1679555))) (node (node (lf 1310868) (lf 1843297) (lf 1310868) (lf 1310868)) (node (lf 11879686309) (lf 8523833435) (lf 11879686309) (lf 11879686309)) (node (lf 69823216672815) (lf 3228003) (lf 69823216672815) (lf 69823216672815)) (node (lf 5302181903) (lf 13422788680) (lf 5302181903) (lf 5302181903)))) (node (node (node (lf 2483200005) (lf 50583239802948) (lf 15435915366) (lf 2483200005)) (node (lf 15100813457) (lf 1908841) (lf 15100813457) (lf 15100813457)) (node (lf 3691421747) (lf 3219847) (lf 3691421747) (lf 3691421747)) (node (lf 46734143692805) (lf 14362632278) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 11342520455) (lf 6376087635) (lf 11342520455) (lf 11342520455)) (node (lf 56628540153895) (lf 8389501005) (lf 56628540153895) (lf 56628540153895)) (node (lf 34088551759894) (lf 3227941) (lf 34088551759894) (lf 34088551759894)) (node (lf 40136939708425) (lf 688180) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 46732801122323) (lf 53332690001999) (lf 46732801122323) (lf 46732801122323)) (node (lf 1044931881915957384) (lf 60480119504944) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8389107757) (lf 3293509) (lf 8389107757) (lf 8389107757)) (node (lf 1679437) (lf 139650191573046) (lf 1679437) (lf 1679437))) (node (node (lf 1270064576834265106) (lf 53332622835744) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4228243495) (lf 68727664902204) (lf 4228243495) (lf 4228243495)) (node (lf 12819292335) (lf 3342701) (lf 12819292335) (lf 12819292335)) (node (lf 14966972615) (lf 15435874388) (lf 14966972615) (lf 14966972615))))) (node (node (node (node (lf 155653) (lf 5436465225) (lf 17046683732) (lf 155653)) (node (lf 6241624097) (lf 1892455) (lf 6241624097) (lf 6241624097)) (node (lf 16040452239) (lf 69826438225983) (lf 16040452239) (lf 16040452239)) (node (lf 4161241120) (lf 3219847) (lf 4161241120) (lf 4161241120))) (node (node (lf 1543577607) (lf 51682885648454) (lf 1015928) (lf 1543577607)) (node (lf 1351717) (lf 66527500509225) (lf 1351717) (lf 1351717)) (node (lf 32988906012708) (lf 3318163) (lf 32988906012708) (lf 32988906012708)) (node (lf 47834058006599) (lf 13087604776) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 9731956871) (lf 8389369947) (lf 9731956871) (lf 9731956871)) (node (lf 127005875314855) (lf 7449927759) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228358203) (lf 3309863) (lf 4228358203) (lf 4228358203)) (node (lf 936859236700815496) (lf 1925172) (lf 936859236700815496) (lf 936859236700815496))) (node (node (lf 10000416900) (lf 12913288357932669026382) (lf 10000416900) (lf 10000416900)) (node (lf 1053944579064430754) (lf 811091) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 1564735) (lf 3195211) (lf 1564735) (lf 1564735)) (node (lf 7315497029) (lf 15033172035) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 1597573) (lf 6510223433) (lf 14362312790) (lf 1597573)) (node (lf 122058542678158) (lf 495453140528414790) (lf 122058542678158) (lf 122058542678158)) (node (lf 401455) (lf 69826371108926) (lf 401455) (lf 401455)) (node (lf 581699) (lf 123154966773776) (lf 581699) (lf 581699))) (node (node (lf 4765048839) (lf 14899929286) (lf 4765048839) (lf 4765048839)) (node (lf 10773132750418740527108) (lf 15638012073) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1499191) (lf 3211529) (lf 1499191) (lf 1499191)) (node (lf 56630687883271) (lf 11275165736) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 1543675923) (lf 8389402717) (lf 1543675923) (lf 1543675923)) (node (lf 468400752277372964) (lf 1076488969238724782) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 4094124085) (lf 3309867) (lf 4094124085) (lf 4094124085)) (node (lf 647245) (lf 109963377180726) (lf 647245) (lf 647245))) (node (node (lf 1252047976952643590) (lf 17114603743) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4094009381) (lf 8523849851) (lf 4094009381) (lf 4094009381)) (node (lf 8523341879) (lf 3211615) (lf 8523341879) (lf 8523341879)) (node (lf 7449747535) (lf 13422461000) (lf 7449747535) (lf 7449747535)))) (node (node (node (lf 873787397950718084) (lf 6107619411) (lf 15033368672) (lf 873787397950718084)) (node (lf 6509830161) (lf 130857454854310) (lf 6509830161) (lf 6509830161)) (node (lf 401449) (lf 3162371) (lf 401449) (lf 401449)) (node (lf 1630403) (lf 1335348) (lf 1630403) (lf 1630403))) (node (node (lf 40134925950981) (lf 1794139) (lf 40134925950981) (lf 40134925950981)) (node (lf 25841275035655) (lf 1007723) (lf 25841275035655) (lf 25841275035655)) (node (lf 34088551858214) (lf 3244315) (lf 34088551858214) (lf 34088551858214)) (node (lf 1646665) (lf 548916) (lf 1646665) (lf 1646665))) (node (node (lf 1220629) (lf 1826911) (lf 1220629) (lf 1220629)) (node (lf 97318121824421) (lf 60480388137040) (lf 97318121824421) (lf 97318121824421)) (node (lf 499765) (lf 3350935) (lf 499765) (lf 499765)) (node (lf 1695939) (lf 126456051843126) (lf 1695939) (lf 1695939))) (node (node (lf 1212552) (lf 53332690051153) (lf 1212552) (lf 1212552)) (node (lf 3288719399) (lf 8523833403) (lf 3288719399) (lf 3288719399)) (node (lf 11732696719070832541742) (lf 3309923) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 7449862223) (lf 139651399532616) (lf 7449862223) (lf 7449862223)))) (node (node (node (lf 4630683653) (lf 50583239802900) (lf 15436054630) (lf 4630683653)) (node (lf 303139) (lf 8121032807) (lf 303139) (lf 303139)) (node (lf 3959857203) (lf 3227907) (lf 3959857203) (lf 3959857203)) (node (lf 46734412128261) (lf 1335416) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 11342520453) (lf 4501428942933745877018) (lf 11342520453) (lf 11342520453)) (node (lf 56628540203047) (lf 8389500973) (lf 56628540203047) (lf 56628540203047)) (node (lf 12752183462) (lf 3309861) (lf 12752183462) (lf 12752183462)) (node (lf 468418346611163204) (lf 14362001460) (lf 468418346611163204) (lf 468418346611163204))) (node (node (lf 3556941829) (lf 69825498701911) (lf 3556941829) (lf 3556941829)) (node (lf 1044931881915941000) (lf 59380607877168) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1024061) (lf 3227975) (lf 1024061) (lf 1024061)) (node (lf 5436448837) (lf 13423370312) (lf 5436448837) (lf 5436448837))) (node (node (lf 4093861909) (lf 53332488618016) (lf 4093861909) (lf 4093861909)) (node (lf 7449468967) (lf 68727664771132) (lf 7449468967) (lf 7449468967)) (node (lf 140200551833775) (lf 3285391) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040714439) (lf 876628) (lf 16040714439) (lf 16040714439))))) (node (node (node (node (lf 155655) (lf 6510223439) (lf 123159664394326) (lf 155655)) (node (lf 6241624085) (lf 57731273252903) (lf 6241624085) (lf 6241624085)) (node (lf 1450033) (lf 69827176546398) (lf 1450033) (lf 1450033)) (node (lf 4161142816) (lf 3309947) (lf 4161142816) (lf 4161142816))) (node (node (lf 4764803079) (lf 51682885648406) (lf 17046683772) (lf 4764803079)) (node (lf 29140078370853) (lf 15638257865) (lf 29140078370853) (lf 29140078370853)) (node (lf 32988906012692) (lf 3326211) (lf 32988906012692) (lf 32988906012692)) (node (lf 56630687899719) (lf 109962437656616) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 13892722831) (lf 53332555767885) (lf 13892722831) (lf 13892722831)) (node (lf 127005875364007) (lf 8523735119) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228341811) (lf 3162411) (lf 4228341811) (lf 4228341811)) (node (lf 1044945627757707400) (lf 983092) (lf 1044945627757707400) (lf 1044945627757707400))) (node (node (lf 47832446984211) (lf 140202833862871) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288703013) (lf 811059) (lf 3288703013) (lf 3288703013)) (node (lf 4228341815) (lf 3244363) (lf 4228341815) (lf 4228341815)) (node (lf 5167947789) (lf 1597560) (lf 5167947789) (lf 5167947789)))) (node (node (node (lf 1204359) (lf 5436416017) (lf 139652339056726) (lf 1204359)) (node (lf 1318945) (lf 495453140528414758) (lf 1318945) (lf 1318945)) (node (lf 3288703017) (lf 140754602934462) (lf 3288703017) (lf 3288703017)) (node (lf 680003) (lf 9664692240) (lf 680003) (lf 680003))) (node (node (lf 13355786375) (lf 1818839) (lf 13355786375) (lf 13355786375)) (node (lf 11611218085) (lf 893035) (lf 11611218085) (lf 11611218085)) (node (lf 34638307680279) (lf 3211543) (lf 34638307680279) (lf 34638307680279)) (node (lf 98531217785703672605851654) (lf 11275305000) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 3422740499) (lf 68725718556749) (lf 3422740499) (lf 3422740499)) (node (lf 468396903785332744) (lf 1144045712696787118) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 68723570860085) (lf 3326251) (lf 68723570860085) (lf 68723570860085)) (node (lf 745549) (lf 12214501430) (lf 745549) (lf 745549))) (node (node (lf 10738630792) (lf 17114587355) (lf 10738630792) (lf 10738630792)) (node (lf 7315234853) (lf 8389615707) (lf 7315234853) (lf 7315234853)) (node (lf 8523341871) (lf 3293535) (lf 8523341871) (lf 8523341871)) (node (lf 6375989319) (lf 126457259802696) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 1409359877) (lf 5839151123) (lf 15033401440) (lf 1409359877)) (node (lf 1319057) (lf 1071984270166769830) (lf 1319057) (lf 1319057)) (node (lf 401425) (lf 3187075) (lf 401425) (lf 401425)) (node (lf 1613893) (lf 13423108168) (lf 1613893) (lf 1613893))) (node (node (lf 9740061023700435124228) (lf 6376104027) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628003282983) (lf 1958123) (lf 56628003282983) (lf 56628003282983)) (node (lf 34088551858198) (lf 3178789) (lf 34088551858198) (lf 34088551858198)) (node (lf 44535120453701) (lf 1597492) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 3556941843) (lf 53332690034775) (lf 3556941843) (lf 3556941843)) (node (lf 128104984289447) (lf 60480388137008) (lf 128104984289447) (lf 128104984289447)) (node (lf 8389107765) (lf 3178821) (lf 8389107765) (lf 8389107765)) (node (lf 1794243) (lf 12214689846) (lf 1794243) (lf 1794243))) (node (node (lf 1310856) (lf 53332622934096) (lf 1310856) (lf 1310856)) (node (lf 4228259887) (lf 114248139091603012690067514) (lf 4228259887) (lf 4228259887)) (node (lf 12819325111) (lf 3342691) (lf 12819325111) (lf 12819325111)) (node (lf 7449731087) (lf 14362001492) (lf 7449731087) (lf 7449731087)))) (node (node (node (lf 4630814725) (lf 46734747664404) (lf 139653412798566) (lf 4630814725)) (node (lf 319523) (lf 66527500755017) (lf 319523) (lf 319523)) (node (lf 3557187603) (lf 3252619) (lf 3557187603) (lf 3557187603)) (node (lf 11953832472922519257092) (lf 1335420) (lf 11953832472922519257092) (lf 11953832472922519257092))) (node (node (lf 11342585993) (lf 1810525) (lf 11342585993) (lf 11342585993)) (node (lf 56628540137479) (lf 13429788191944845393964) (lf 56628540137479) (lf 56628540137479)) (node (lf 12752183462) (lf 3326245) (lf 12752183462) (lf 12752183462)) (node (lf 468414498119122952) (lf 15033172020) (lf 468414498119122952) (lf 468414498119122952))) (node (node (lf 5704425477) (lf 69825498701903) (lf 5704425477) (lf 5704425477)) (node (lf 385069) (lf 1007715) (lf 385069) (lf 385069)) (node (lf 4094074925) (lf 3293511) (lf 4094074925) (lf 4094074925)) (node (lf 6241787981) (lf 688195) (lf 6241787981) (lf 6241787981))) (node (node (lf 6241624091) (lf 1013431976714698912) (lf 6241624091) (lf 6241624091)) (node (lf 7449600047) (lf 68726725247036) (lf 7449600047) (lf 7449600047)) (node (lf 17114325175) (lf 3252619) (lf 17114325175) (lf 17114325175)) (node (lf 16040714383) (lf 1925204) (lf 16040714383) (lf 16040714383))))) (node (node (node (node (lf 9518817198302440767492) (lf 5436448841) (lf 126458199326806) (lf 9518817198302440767492)) (node (lf 414364153214615564) (lf 61029808365639) (lf 414364153214615564) (lf 414364153214615564)) (node (lf 3288719401) (lf 69827176546366) (lf 3288719401) (lf 3288719401)) (node (lf 4026925088) (lf 9664102416) (lf 4026925088) (lf 4026925088))) (node (node (lf 2617434119) (lf 47834259308566) (lf 2617434119) (lf 2617434119)) (node (lf 29139809902597) (lf 15638257833) (lf 29139809902597) (lf 29139809902597)) (node (lf 29140413874196) (lf 3350935) (lf 29140413874196) (lf 29140413874196)) (node (lf 47833655336967) (lf 11274977320) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 7674638256168252833928) (lf 68725987057749) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1384489) (lf 69826438291535) (lf 1384489) (lf 1384489)) (node (lf 4094124085) (lf 3244331) (lf 4094124085) (lf 4094124085)) (node (lf 1044949476249747592) (lf 1015860) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 47832446984199) (lf 15101321431) (lf 47832446984199) (lf 47832446984199)) (node (lf 4094042157) (lf 679987) (lf 4094042157) (lf 4094042157)) (node (lf 8523341883) (lf 3293515) (lf 8523341883) (lf 8523341883)) (node (lf 5436465223) (lf 1015875) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 1597575) (lf 123709085524113) (lf 126458870415456) (lf 1597575)) (node (lf 270353) (lf 468430992672604198) (lf 270353) (lf 270353)) (node (lf 3288703017) (lf 140203706269886) (lf 3288703017) (lf 3288703017)) (node (lf 811075) (lf 11275624488) (lf 811075) (lf 811075))) (node (node (lf 1122313) (lf 1761478) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 909419) (lf 1368103) (lf 1368103)) (node (lf 30239992635415) (lf 3277079) (lf 30239992635415) (lf 30239992635415)) (node (lf 127008023060679) (lf 139649252048936) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 3025491222364862709779) (lf 6241820749) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 468400752277372936) (lf 7449976881) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 8389107771) (lf 3309875) (lf 8389107771) (lf 8389107771)) (node (lf 12175328519692063703106) (lf 117659958689846) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 10738630792) (lf 17114587351) (lf 10738630792) (lf 10738630792)) (node (lf 7315365933) (lf 8389615675) (lf 7315365933) (lf 7315365933)) (node (lf 69823216705591) (lf 3318163) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449731143) (lf 13422649416) (lf 7449731143) (lf 7449731143)))) (node (node (node (lf 4630585349) (lf 51132995510293) (lf 139653010145376) (lf 4630585349)) (node (lf 1843361) (lf 127558852591782) (lf 1843361) (lf 1843361)) (node (lf 97318390276241) (lf 3195139) (lf 97318390276241) (lf 97318390276241)) (node (lf 46734412161093) (lf 1335380) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 9740205138888510980100) (lf 8255152219) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239321546759) (lf 1941613) (lf 30239321546759) (lf 30239321546759)) (node (lf 30239925518358) (lf 3195173) (lf 30239925518358) (lf 30239925518358)) (node (lf 57729259987013) (lf 13422362676) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 5704425491) (lf 69825498701915) (lf 5704425491) (lf 5704425491)) (node (lf 1044928033423917192) (lf 495455339618631728) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 499757) (lf 3227973) (lf 499757) (lf 499757)) (node (lf 1053962173398220994) (lf 12214829110) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 10738630792) (lf 53332622934048) (lf 10738630792) (lf 10738630792)) (node (lf 7449485359) (lf 68727664902236) (lf 7449485359) (lf 7449485359)) (node (lf 140200551866551) (lf 3309933) (lf 140200551866551) (lf 140200551866551)) (node (lf 4058707078566841466894) (lf 15033172052) (lf 4058707078566841466894) (lf 4058707078566841466894)))) (node (node (node (lf 10000375941) (lf 1761367) (lf 1015915) (lf 10000375941)) (node (lf 417827) (lf 8121032777) (lf 417827) (lf 417827)) (node (lf 3691405331) (lf 3260675) (lf 3691405331) (lf 3691405331)) (node (lf 11953868503918561476612) (lf 11274715176) (lf 11953868503918561476612) (lf 11953868503918561476612))) (node (node (lf 13490069641) (lf 68725718605909) (lf 13490069641) (lf 13490069641)) (node (lf 88859811084653856798556166) (lf 1957999) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1556663) (lf 3211559) (lf 1556663) (lf 1556663)) (node (lf 468418346611163144) (lf 15435874356) (lf 468418346611163144) (lf 468418346611163144))) (node (node (lf 5704687637) (lf 69825364451415) (lf 5704687637) (lf 5704687637)) (node (lf 876589) (lf 1007699) (lf 876589) (lf 876589)) (node (lf 68723570810925) (lf 3342663) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315529805) (lf 1597524) (lf 7315529805) (lf 7315529805))) (node (node (lf 4093911061) (lf 13060772241828601151522) (lf 4093911061) (lf 4093911061)) (node (lf 11745419407) (lf 2089087) (lf 11745419407) (lf 11745419407)) (node (lf 34088887386144) (lf 3162491) (lf 34088887386144) (lf 34088887386144)) (node (lf 1712209) (lf 983124) (lf 1712209) (lf 1712209))))))
set_option maxRecDepth 65536 in
private def p2516497 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88a17ac2b305e9 0xbac1844427834a 0x10ae10882248853 0x4ca216c2df0611) (w 0x2a407081710162 0xc5418e8335068e 0x2c600383130636 0x4d2217c2c1060d)) (q (w 0xb9c112443185c2 0x10d608c81348867 0x1d221bc2110435 0x8441114439812e) (w 0x10f6137822c8877 0x4fa21fc17d0275 0x30c14b444182fa 0x11160d7822e8887))) (q (q (w 0xc12133c2670459 0xc22223c22305be 0xcb4034444982d6 0x112e08c8126865b) (w 0xd9a191c3230661 0x3840e7834b06de 0x7c40fa84468663 0x384193834c83e3)) (q (w 0xe6c1f2801283eb 0x5de0bb80e2869b 0x3821cdc2f10611 0x58417d434b8696) (w 0xfc03743e58496 0x111e17582fa80df 0x464091444d82aa 0x11460b08122889f)))) (q (q (q (w 0x88a229c2e105f5 0x82c13c445584b6 0x115e0a9818684f3 0xc6a22cc1190265) (w 0x116e003834706fa 0x1c18b83190659 0xc9619383248633 0xc9e18a83550339)) (q (w 0xbda22ec1cf06c2 0x17c10d445f85d6 0x61a231c24908c3 0xb3c17c446582aa) (w 0xc7418d800688cf 0xc760f182f68637 0x382069c0d30501 0x464092445b88b6))) (q (q (w 0x382235c15508d3 0xd940e74347868e 0x11b616f82fa86cb 0xb84184446f8432) (w 0x11ce122821888e3 0xc5618a8313000d 0xc4a23ac2490435 0x10da189c007064e)) (q (w 0x92413b43278492 0x9b6136830e88ef 0xc3a23cc211044d 0xbac1f2447b82fa) (w 0x114e229812487cb 0x9ea03bc04100ed 0x94421b40938126 0x11fe10681be88fb))))) (q (q (q (q (w 0xc12240c2510435 0x7ec16644838582 0xb1c164833083f7 0xb36171828e8593) (w 0x121616080b90521 0xc12243c2dd0515 0xb34113448985d6 0xc961928006859b)) (q (w 0x5da245c2650455 0x994116417782f6 0x4ec07f808a82f7 0x17c24040ff82f2) (w 0x123617583068903 0x6c2165c2b50595 0xad40fd41b18326 0xad615682bc83f7))) (q (q (w 0x2fa060c09d0181 0x27c090409d813a 0x4860c4819e817f 0x6b20cec1890339) (w 0xac413f419f8316 0x2a604d80a8835b 0x7c2055c09b0155 0xabc16441f184c2)) (q (w 0x2c604d80b084ff 0x1a15ec321000d 0xc7c00342c9862e 0xc5e1a280e0800f) (w 0x2fa070c34901c1 0xd840e740bf869e 0xc861b181ce863f 0x73a1a2c367039d)))) (q (q (q (w 0xdc40d641cf86d2 0xd3e1ba81ac8693 0xbd20d6c3730359 0xdfc17a4361870a) (w 0xc5e1c0831685eb 0xbd218fc381063d 0xe0c19b42f58702 0xb261c182c8866f)) (q (w 0xce2190c3830641 0xdf41a0433986fa 0xd5e1be83568683 0xd221adc37d06b5) (w 0xdec003434986fa 0x3861bd80e0800f 0xd721acc36f06b1 0xdbc1b6435d86de))) (q (q (w 0xaf61b782bc86c7 0xcf21a2c36f0689 0x74c009433d86a6 0x6460c8801283a7) (w 0x4a0c9c1930025 0x75400941d183a2 0xd4e1d1801283ab 0x4a1b3c3db0025)) (q (w 0xf84009436987be 0x4e1da801286db 0x75a008c01103ad 0x3c0eb400b8016) (w 0x75e050834e801f 0xd220d6c0a10359 0xe3c1a940a18142 0xd3e1ca83668693)))))) (q (q (q (q (q (w 0xdb21a9c39706d1 0xe4c00943678732 0xda60bb813e8027 0xefa1b6c05f0439) (w 0xc6a1b7c3b7034a 0x8941148215034e 0xdc616083be8453 0xdce15682af05a9)) (q (w 0xdd61a283770569 0x4da1bbc11f0269 0x8f410d437b816e 0x826104827a847b) (w 0xdf615682af05a5 0xbea17bc2b305ed 0xc1a0a7c14f05de 0x8621bfc0f501ee))) (q (q (w 0xc2a1c0c18d0312 0xbda07bc0f501ee 0x39c17e42f7855a 0x9c014828e8707) (w 0xacc1578304851f 0x59c1798308870b 0xe0e0748382871f 0x116a186c3110619)) (q (w 0xbb417d431182b2 0x41c086834a872b 0x2c0078366820f 0x5ca086c4090022) (w 0x1ec11d417386a2 0x2ce05980ce80f7 0xd1211dc24b04ed 0xd921a8c25d04ae)))) (q (q (q (w 0xf5a12bc25d04ae 0x6bc115425d848e 0x5a405d813286cf 0x7ac0f3828a8177) (w 0xc3c15f828c8733 0xbe2187c2fb05ba 0x24423b43a382aa 0x8b40fc81b0876b)) (q (w 0x7c40fb41b1845e 0x7de16281a303e3 0x5660ac8383030d 0x7e611a82390435) (w 0x49211cc467060d 0x2440c1438382a6 0xf7e02f838287b7 0x10403943e18232))) (q (q (w 0x6240c6836c80e7 0x2a222dc3b30813 0x25403744678672 0x123e01e806c80df) (w 0x5ac0c14095812a 0x124e17584488923 0x6360c6818b0445 0x612249c25b0925)) (q (w 0x61a24ac115011e 0x116c1ee4497811e 0x12660b5818088b7 0x126e08a820d05b1) (w 0x115a24ec11305b1 0x91c10c449f8122 0x128e06181408943 0x8ba038c09700e1))))) (q (q (q (q (w 0x10403a402d805a 0x5bc0b88330894b 0x1640308324894f 0x47400e83188953) (w 0x85c09281290232 0x12ae15384428633 0xce4033837b0151 0xce61a58347057a)) (q (w 0xb2a1bdc0ed05f9 0x48a081c10303fa 0x89a0fec15f06f6 0xb2e03381370056) (w 0x6ea062c0c50525 0xe4036437b83c6 0x12b60a981228073 0x12b2104c2450411))) (q (q (w 0x26e04f83910136 0x28204fc18f0359 0x63c0eb40a1831e 0x6b61568374831f) (w 0x75e101826103ed 0xa420fbc09b0625 0x69c1608227004e 0x73c1a28325013e)) (q (w 0x75e04d82e303ae 0x26006800900c5 0x36190836b04c5 0x18e032811f026d) (w 0x47e126831d0431 0x86417d801b0621 0x6fa09bc09b0436 0x9360d1843b03d2)))) (q (q (q (w 0x6b2188c0e50155 0xb4e16982d901d2 0x4d4099802700d5 0xbc412f830480d7) (w 0xc7621883068627 0x9f21afc35f033d 0x26c13f423d847a 0x9fe04d831484fb)) (q (w 0xb22003c09b000d 0x26c19242c98136 0xc6e04d831a862b 0xd2a15ec09b0579) (w 0x26c0fa43258136 0xd1e04d834683eb 0x38218bc09b062d 0x26c11440e18136))) (q (q (w 0xcc604d83308453 0x129a083c09b020d 0x26c18c434b8136 0xdd604d84a88633) (w 0xa4a04dc09b0671 0xca219cc0c3054e 0xaf419d439184fe 0xc540e744318152)) (q (w 0x8ee048823a894f 0x10c2254c20b08b9 0x12b609181250032 0x5ca196c2c90659) (w 0x9541b240e181c2 0x17c229417384b2 0x65c25344af84a2 0x86402e80570963))))))) (q (q (q (q (q (q (w 0x69c0d1821108fa 0xd941ad819e8967 0x286050836486b7 0xcc225ac0b9019d) (w 0x84423044b78576 0x117400e81288973 0xd7e18a835e8977 0x64a25ec0650449)) (q (w 0x4ca010c02100a2 0x10421c405188e2 0x88611081388267 0xda25fc1550301) (w 0x19c16640378722 0x88402841ab8356 0x88605c816b090a 0x48a069c0d501a5))) (q (q (w 0xbac17c40d58146 0xbe608d8122859b 0x6ea1c8c0c30275 0xc92242c1e903da) (w 0x10ba260c16d02ce 0x47a217c2c1090e 0x12bc1fe411f8422 0xf0e21083c302aa)) (q (w 0xa421fec0810305 0x11a2210c13b015e 0x14c03b44878102 0x13160b283308987) (w 0x44403380650959 0xd1a09ac181026a 0x2f40d5446788ce 0x6ae0b1813e817b)))) (q (q (q (w 0x60422c80c90245 0x1ac003832e8193 0x131e12382fa80d7 0x13261ef82e708c5) (w 0xb660f981e905b1 0x132e0c2807f0301 0xe52266c23705d1 0x51405f4395847e)) (q (w 0x34407980c0817f 0x3740604145819a 0x51418880ab019e 0x133e0ed827a8183) (w 0x302268c36105d1 0xb2415e833f0676 0x12d418880cc8183 0xaf41af833b0172))) (q (q (w 0x33418880ce8173 0x5c0dc81f68623 0x134e08a82da896b 0x1a226ac1db03ed) (w 0x68c25343238646 0x11f41e344d78332 0xdce089837289b3 0x2d60d480b50661)) (q (w 0x174120824f094d 0x136e02e832c894f 0x137600a801901a1 0x5ac18581ef094d) (w 0x88c014804b08b6 0x137e1c2842b0422 0x12c26e8323020d 0x136a191c32d0052))))) (q (q (q (q (w 0x88c014804b08b6 0xba226dc42b0422 0x63a270c2b30562 0x138417484a70352) (w 0x5fc0b2812d06c2 0x90404280810422 0x17415e831504a2 0xcb20bfc0290096)) (q (w 0x73a0c7c2230052 0x8440c74361832e 0xe6a0c7c45b0856 0x65c18884d70262) (w 0x88c01482bd0676 0x4a2271c42b0422 0xc8a272c0a502a2 0xe3c025802908b6))) (q (q (w 0xd7c01784e28647 0x25c0f7801b00da 0x88426f830b0432 0x14c025832302d6) (w 0x116c26c83c1077a 0x10ac10882230052 0x29407381288443 0x7bc17881ce8647)) (q (w 0xcb21afc30b0612 0x4741ef44df88b6 0x5bc1cd418f831e 0x2940fb80b109ae) (w 0xa408c80650896 0x8740f0842b0446 0x116c0c782110436 0x120c0a240b1870a)))) (q (q (q (w 0x39c07983470682 0x34406682e10236 0x5c22581270252 0xa410e80b1014e) (w 0xe1421582110446 0x2c402f82208163 0x6c06040b18442 0x88c0dc84e28183)) (q (w 0x6940a240e78422 0x184196416f8372 0x90405a418f8052 0xc8c1a38341028a) (w 0x7bc1a240b581e6 0xb842388305017e 0x39c26a40bf870a 0x116c124821904ea))) (q (q (w 0x8441118029070a 0x39e26d842b0096 0xd7c179810f03e9 0x3dc09882450612) (w 0x6426e80cd0432 0x136c07380150036 0x88c215845b09b2 0x39e05883850422)) (q (w 0x3ce17981430611 0x2c4108846301cd 0x33c07d82d68163 0x5bc0fb40e78212) (w 0x46c073834681ef 0x8dc11f82e9056a 0x69426b81b5013e 0xaf425a81f706f2)))))) (q (q (q (q (q (w 0x29c05283150636 0x39e0f0845b0422 0x784164833f01ed 0x88c014821b043a) (w 0x34207bc42b0422 0x3dc00b80cd016a 0x116c07381270236 0xa410d821d03c2)) (q (w 0x2d621582110446 0x2860d181a50141 0x68c050834509a1 0x33604f82e88143) (w 0xd541ac81a905ea 0x52c050819d08ba 0x47409284810482 0x78422d80b50006))) (q (q (w 0x844111821b043a 0xe05884d906e6 0x302050c14d05f1 0x63a05ac1a50372) (w 0x88c22d80c18096 0x3de02584de81cf 0x1332001c4db0005 0x8740f084d7013e)) (q (w 0x84408c84e10436 0x7840fb409f834a 0x112a084c21b043a 0x422087c061014e) (w 0x43c15e8211013e 0xd8410c409f80be 0x19422d809e821f 0x1384253409f80ce)))) (q (q (q (w 0x32c0dc812f0432 0x23c043412f81a2 0x73405c8079006e 0x5fc10c81f70396) (w 0x19418d83330422 0x60201bc45b00ce 0x8640dc83110262 0x2ac07580df094e)) (q (w 0x116c15e833b025e 0x27c26c81a30226 0x10ac03280670446 0xda03cc2110006) (w 0x13841a381e501d6 0x5a40b281f70196 0x132c10c8131025a 0x19418d821102fe))) (q (q (w 0x844111845b00ce 0x136403c81130856 0x10ac1088223013e 0x1ea01bc0b10006) (w 0x944108839505da 0x136402e803680f3 0xc2158223013e 0x46c08340038422)) (q (w 0x1ee0df819c806f 0x21e0cb81a709ad 0x54c1ef80370301 0x9cc13183450982) (w 0x6b419082db06d6 0x8740fc84e503c2 0x44c16c83730436 0xc22d821100be))))) (q (q (q (q (w 0x13e032804e806f 0x2ca04fc065044d 0xd141988031020e 0x7cc24e40b188ba) (w 0xbf40f180b103d2 0x89a058c14f072a 0x73c19781ed00d2 0x116c1088375000e)) (q (w 0x6f2003c05900c2 0xda034c1a70062 0x33201bc2110902 0xcea059c3010582) (w 0x6fc188819d06b2 0x7a41138023004e 0x89a05cc00103da 0x69c0188311004e))) (q (q (w 0x2e41a2845d0676 0x2d411340018002 0x6c22d8211065a 0x15c25340b583ee) (w 0x33601b83c68173 0x132a06fc06506ed 0x540e0412d8226 0x89c0128310802b)) (q (w 0xcdc1648067016e 0x2de0b5812c804b 0x38a042c08507f9 0xf0c0bb40e38786) (w 0x4be1e18368825b 0x3a005c3c30015 0xf0c008400f8786 0x24426781ce8023)))) (q (q (q (w 0x50e00d845b062a 0x2aa0a2c2f7083d 0x40c04540ab81da 0x50c0ac80b08207) (w 0x116c02b809102b6 0x514001825504b2 0x844250801b048e 0x78c00080b48163)) (q (w 0xf0410c839505fa 0x15c02e825102b6 0x116c01b80030422 0x89c0f6800c8003) (w 0x132c09880ca816b 0x89c19a81070156 0xb2c0f6827f057a 0xbf41b582e104c6))) (q (q (w 0x56c012839505f6 0x15c02e8251029e 0x116c01b80030422 0xbda001c0010162) (w 0x2001c00304a2 0xc92000c003016e 0x423e400382d2 0xd2c0064001819a)) (q (w 0xde05c821c804b 0x12a2055c1190595 0x2c60c4827b0412 0x98a05bc1fd0959) (w 0xc92065c1cb039a 0x46405b40cd82b2 0x1660aa80ab00b2 0xa0205bc14f0199)))))))) (q (q (q (q (q (q (q (w 0xbec15b82e101aa 0x61c07a8182819b 0xc3c1df40b7816e 0x10fc0ad80af0186) (w 0xbf206ac3c702fa 0xec41eb810782aa 0x86400d80b08263 0x96404884370422)) (q (w 0xb8409140b184aa 0x340ad83948287 0x78c0ad82fc828b 0xf4a0a5c2110432) (w 0x7cc140828b054e 0x48c051800d03da 0xbec1ca82e105ba 0xec40988155056e))) (q (q (w 0x116c05880010742 0x4c61088219032a 0x16610880590435 0x2dc047848f070d) (w 0x19c04b815b057a 0x8440f682270096 0x514000839f00a6 0x40988059077a)) (q (w 0x86400d845b0162 0x1660a582110436 0x23e0a381510649 0x86c02c805f078d) (w 0x50c17d40598422 0xa940df83a4816f 0xa2c14080230752 0x7a40f980a3044e)))) (q (q (q (w 0xb74006812303da 0xbec1ca800705c2 0x41c0aa82b703c6 0x6541c0812b073e) (w 0x16421b82110432 0xf22098c0010162 0x164098825301aa 0x8c1ac807a81ab)) (q (w 0x7a405482270676 0x340fe812303da 0xbec1ca800705c2 0x354083815503c6) (w 0x10dc10c83810036 0x4ac05880010422 0x11841e3400780b2 0xd2003c211000e))) (q (q (w 0x416c824d022a 0x16612480068037 0x3203dc251000d 0x1ec1e340b1846a) (w 0x684255836e80f7 0x4ae19a80a881ab 0x1c128844107ad 0x57402784308263)) (q (w 0x49410e801d00fa 0x46422d805f0896 0x84403d81310156 0x38a027c0070002) (w 0x2c203dc17902ea 0x1c127805907d2 0x128c20e407d809e 0xf7c18c82e5051e))))) (q (q (q (q (w 0x7b4113815306da 0x8441ec83c900fa 0xfa400083af000e 0x4cc1f94007809e) (w 0xca400d40b1882e 0x934242801704fe 0x89c03280670162 0xebc108807d03da)) (q (w 0x1c02783e90002 0xaac0e2400780b2 0x12cc0f181f68037 0x1740ad807905fa) (w 0x116c10d82190096 0x10ac10882230052 0x13e00383c704a2 0xda00dc0410035))) (q (q (w 0x90410881a3010e 0x740438108806f 0x1e602f804e80b3 0x90408e80590251) (w 0xa422d83df02a6 0x88c108821d0436 0x84403c80070856 0xaa42214007809e)) (q (w 0x16607c809c809f 0x43a03cc06301be 0x17402b80b9062a 0x67c01b821880af) (w 0xc84164835d0336 0xac04e833f0686 0xc7409c828901f6 0x12c201bc211044e)))) (q (q (q (w 0x81c00a407d8332 0xd740cd819f043a 0xcfc1a183210592 0x7bc14480fb013a) (w 0x194185805105e2 0xa4000816b0892 0x1c21582110446 0x97c0008036802b)) (q (w 0x5ac06f845b04c2 0x62422e4037800e 0x89c01181bc813b 0x1ec09d4023834e) (w 0x1f402b821c80f7 0x1c0b580df0422 0x85c09b40b180ce 0x13405f404b8096))) (q (q (w 0x8fc1ad828705d2 0x5b40f7804b086e 0xbac2148489023e 0x88c014818b071e) (w 0x12e003842b0422 0x97c1d9802300ad 0x844003821d04c2 0x15e03983b68047)) (q (w 0x84410e80530046 0x11fa011c001073e 0xec0098049010e 0x1b401c8387005e) (w 0xecc029802f812a 0x25c25283b704be 0xe7c003825b077a 0xba01cc0230002)))))) (q (q (q (q (q (w 0x25c25283b70766 0x7ec19c402f877a 0xa3c1df806d8956 0xecc17f807d03ae) (w 0x65c0cc8001073e 0x21e1088007044e 0xb5403d82b701a5 0xe1c0238105022e)) (q (w 0x2cc169849b03fe 0x134009803b003e 0x35411380870092 0x10dc128802f0012) (w 0xedc0cb83450072 0x84404b80ff094a 0xe4c000839f0766 0x98412f82530762))) (q (q (w 0x654003825b077a 0x6cc06a40098046 0x84411183b1073e 0xe7c02b80010012) (w 0x84410e80530002 0xe7c02980728027 0x7fc169401f8002 0xecc1b881c30626)) (q (w 0x10dc0f0804f0082 0x13c1df81a9003e 0x6cc02581950342 0x1c108822301aa) (w 0x4c000839f0762 0x12541c340098012 0x1dc029823d041e 0xef405883b7012e)))) (q (q (q (w 0x96c12f8261006e 0x240b5801504a6 0x410883b3073e 0x8441b64009800e) (w 0xb3c0c040138012 0xc0c16a4015860e 0x2a407680e50302 0x2400081530252)) (q (w 0x7840e7833d042e 0x624003826104be 0x12ea00fc0130332 0x78410b800902a6) (w 0x4c130801f0312 0x602009c00704be 0x12e4004401f86fe 0x30411140238026))) (q (q (w 0x844204842b043a 0xc62017c0230012 0x88c014818902a6 0x8c004842b0422) (w 0x39c2154029805e 0xa4108821b0046 0x7740dd40238012 0xd1c0b8835e8053)) (q (w 0x7407583150636 0x78418c812701e6 0x10ac032836d042e 0x2ac08c80130876) (w 0x24003845b0422 0x2410884610046 0x30c1468418800f 0x2615882af015e))))) (q (q (q (q (w 0x502009c3c1000d 0xba408c83d50012 0x4c15882110566 0x600380010756) (w 0x1c2003c1fb0525 0xae425b400980a6 0x760b6801e8027 0x113200fc2bf0529)) (q (w 0xd040b94023848e 0x7e0d0801e805f 0xce403681010275 0x59400140378186) (w 0xe60c4807c8007 0x201dc2a1073d 0x1c14b40478536 0x2c007834e800f))) (q (q (w 0x2bc00f40498022 0x12e0488186803f 0x11ea027c10b011d 0x48a02bc17d0206) (w 0xc4067406d814a 0x4e15680128063 0x12ba002c00500f1 0x7c185407182c2)) (q (w 0x7e12d845500a2 0x1460628101027d 0xfb2039c29b077d 0x6ac0c140778536) (w 0x61203dc15300f3 0x13e2608183009e 0x11613480450115 0xc9203ec1110981)))) (q (q (q (w 0x61a043c14902ae 0x23a03ec18300fa 0x13e027807d01ba 0x7a03ec11b0249) (w 0x7e0b5825b085a 0x116c08c80a50135 0x26e10a84bc811f 0xaf2052c113093d)) (q (w 0x88a055c05500b6 0xa7c03b40b185c6 0x60c088800280ef 0x20c24340b3830e) (w 0x21e04380b28107 0x6fc0dd80170241 0xb2410a809e8167 0x6fc00b80350656))) (q (q (w 0x116c0d280bd0376 0xd60be8390802f 0xf2a04fc35d0685 0xa7c1db40b9853e) (w 0xce01980d0817f 0xab41e083a3083d 0x82c1be40c18566 0x12a067c3ef018b)) (q (w 0x90c1b2404b8226 0x2c2068c45b0636 0xfaa058c39903d2 0x57c03640d3853e) (w 0x84c12f842680db 0xe5c038839281ab 0x8d411140dd873a 0x78401440e38426))))))) (q (q (q (q (q (q (w 0x39e00083528053 0xbac0b582390931 0x3740c9822e81d7 0x43415080e681e7) (w 0x7540e881d301e6 0x6a07dc34d01ba 0xd2402481930322 0x7540e881d301f6)) (q (w 0xa7c073401b81ba 0x3cc086801b069a 0x3740ea81d303a2 0xb6416284888037) (w 0x14017809a8093 0xbe0aa844e800b 0x61a073c113097d 0x125a074c0ef01d2))) (q (q (w 0x56c24840ef82b6 0x3be08a80ee81e7 0x3ee000843d0775 0x56c07d84470791) (w 0x65c23940fb84a2 0x2c60f380b081ff 0x4061dc80010775 0x55417580150745)) (q (w 0x3d40ef8330802b 0x53c0c3818305fa 0x27c02c40f582b2 0x77c1bd4059833e) (w 0x11204fc02908be 0xac02c40458132 0x1660c682288057 0xeb204cc2f701e9)))) (q (q (q (w 0xa6c20d40f58542 0x42601d80008207 0x65410b80cd020d 0x120408440cd82aa) (w 0x41e000821101ea 0x40c084c4c308f9 0x41a086c1070002 0xf5a084c3c70212)) (q (w 0x54c02f84690946 0x434083810900e2 0x374096405f812e 0x42614f83f0820f) (w 0x17c0848071017d 0x2c00d405f8002 0xbb411a82fa8017 0x1fc04084468037))) (q (q (w 0x7ac0f4848880ff 0x3e407e8290821b 0x43e02f842281f3 0x3d400f803707ad) (w 0xa6408784150206 0x7e21284230002 0x14c08783270829 0xac07f80048223)) (q (w 0x18c06f8479050a 0x16000821100ca 0xae08783b50829 0xe4031c1db0139) (w 0x11d410c809300ba 0x19c04a838d0492 0x1412a81110422 0x96420f83e7018e))))) (q (q (q (q (w 0x16015810f082a 0x24c02e81b700c5 0xe3412484750432 0x4108841f012a) (w 0xac12c82550222 0x43c20a800508f2 0xf5c01a8102800b 0x7c2118001000a)) (q (w 0x16211800101ea 0x3ea00fc2490801 0x31c1e283b90076 0x17c1dc402b878e) (w 0xac01b839e806b 0xf1401d81008057 0x9bc11680378946 0x1082015c0370056))) (q (q (w 0xdc41df83c50536 0x94c1da40378056 0xa6c0808267077a 0xe601583bf078a) (w 0xefc14d822b0201 0xe601c83c50056 0x6842178163006d 0xefc1e2829b0072)) (q (w 0x9bc18640378056 0x99c01b83c902fa 0xefc1e2829b0202 0x9ea015c3b90056) (w 0x92c0ad80378132 0xee0b483168073 0x9d202ec0fb078d 0x92c1de820504b2)))) (q (q (q (w 0xe2031c3bd078e 0xecc048823b04aa 0xe603183bd078e 0x18e1de83b50771) (w 0xf1405f836700e5 0x18c12980390776 0xeea01cc3b900ba 0xd61e28039006a)) (q (w 0x3ec05f81af00e5 0xd41dc83c5078e 0xf2401a82650456 0x56c07540358072) (w 0xac1d883c70073 0x14200402b806a 0x58416640058816 0x17603883f4806b))) (q (q (w 0x4a2031c05f07f1 0x1960af82cd01da 0x11ba033c0710799 0xb841d14073819a) (w 0x13e1a8804e8127 0x91c0aa807308a5 0x25608c80c880e7 0x2e008800f0015)) (q (w 0x3cc22380810249 0xea007c15b0232 0x554229401182ca 0xe8c07281428077) (w 0x2660a880e9030e 0x4aa04ec0710009 0xbbc23340118022 0xeb205fc2fb03fa)))))) (q (q (q (q (q (w 0x31e1d3802b00e2 0x9e22c80270869 0x80413a810b05b1 0x2a419a8317063e) (w 0x1cc05b80ff0532 0x131c16f82ed05de 0xee01d806102aa 0x131c01d82e103f9)) (q (w 0xa8c018403b82aa 0xb1c13081f08063 0x9741e64061821a 0x7e125801e8153) (w 0xf3a05bc0730805 0x3261e883cd00be 0x31a066c20d09a5 0x35c06340db81b6))) (q (q (w 0x76175801c81af 0x23a030c1a900c1 0xa9c063408f814e 0x39615580c681bf) (w 0x31a075c2a9018d 0x104063403d807a 0x30e06180c68083 0x31a056c0ad018d)) (q (w 0x24c22840c781b2 0x7a400d80368127 0x10406b403784f6 0x4e121801281af) (w 0x5206cc0c30281 0xac20a813f02c6 0x3b401c83d081db 0x25409a4039882a)))) (q (q (q (w 0xfda04ac1690232 0x104c15080ed8002 0x3d614c80ec81e7 0x25407dc44107a1) (w 0x10541f1802b02aa 0x1f207fc039082e 0x7b4112407d829a 0x38425f4101844e)) (q (w 0x24c15d80a1005e 0x28416880ec8143 0x3fc01c84110126 0x3d406d4039882a) (w 0x4541c5803d020a 0xf607980390146 0x11ac00c8081017d 0x55407f84110232))) (q (q (w 0xf423280f30072 0x4fc1e84039882a 0xf425f81630072 0xea01cc02b082a) (w 0xf2c1e683d70152 0x3ec060845b0882 0xf601c84048077 0xf3a01dc03b0055)) (q (w 0x2fa049c3cd0002 0x11ac05d8019003e 0x10041fc802f02aa 0x1dc06781190992) (w 0xf841fb401f8076 0xda00fc03b003e 0xaa01bc27702b6 0x264008401f803e))))) (q (q (q (q (w 0xf7412580368023 0x5ec00240378122 0x9ac02b403b803e 0xac038803a8133) (w 0x3f416184c48077 0x33424d81810576 0x99c00f40a1822a 0x25e04b80988147)) (q (w 0x2c4006809b01a1 0x38c01480a1002e 0x113c04a8019017e 0xf3408c80bd08d2) (w 0x9c417f8401012e 0xfd40d283dd07f6 0x54c1f5807707f2 0xec051801f0056))) (q (q (w 0x7e26483d0802f 0x10403a808d00f5 0xf8400f80170077 0x6ac1ed407782f6) (w 0x1bc1c4407b82a6 0x115c1c1811500a6 0x1ec1e681190122 0x5ec03b801707ee)) (q (w 0x4ba03bc09d00a7 0x61c08280db015a 0x10406e809102a6 0xe0a00bc01701ca) (w 0x2f404880870156 0x5c1e681190176 0xfdc1fc83dd07f6 0x5e03b805307ea)))) (q (q (q (w 0x25c1e6800908d5 0x2600b80770802 0xbb4112810104c5 0xfe414d8008802f) (w 0x10e2004c02b00ee 0xf8400f40538082 0xf8405c8092803f 0x2406c801e80ef)) (q (w 0x1de03b817b003f 0x1dc03dc0d90011 0x3c4083813c80ef 0x3ac02080d7018e) (w 0x6bc24540418186 0x1041f080c8810f 0x1dc00f808704e2 0x30c09d401f8012))) (q (q (w 0x7e00f802a8083 0x7c1fb80370802 0x20c008403782f6 0x11ac00c80bf010a) (w 0xfd41fd8155012a 0x464200845107ba 0x7c03d83cd006e 0x132407d40118056)) (q (w 0xac04e817b07c2 0x6402583f68033 0x7e01581530022 0x64200403782f6) (w 0x13602683828097 0x48403480f70636 0xd94006835700b2 0x127416a81df0406))))))))) (q (q (q (q (q (w 0xbfc119826d057e 0x13426f400d8542 0x90c05a404d81ee 0xe0c22982e70866) (w 0xdac00b405982aa 0x204164846d05f6 0xc4026805900aa 0x2c09e81d9015e)) (q (w 0x55423282ff001a 0xca005c0e702c6 0x2e150800b014e 0xfc0e48021038d) (w 0xfac10782a500de 0x22c02280430016 0xe2413580570112 0x39c046816301de))) (q (q (w 0xf741fd80dd08ca 0xfd400f804b04e2 0x641e68011006e 0x6c16c80248017) (w 0x23c1b1809b0196 0xbc04a81650006 0x1b4150815501ce 0xfec17f800b0232)) (q (w 0x7c025827107ba 0x4400c803707ea 0xe01580110226 0x100a005c29900e5) (w 0x36001827b0492 0x95c1ab82490165 0x31411881a10052 0x3413c827b04a6)))) (q (q (q (w 0x11da006c45b0416 0xfbc1f98209009e 0xc22d800d07d6 0x1c4084400d8122) (w 0x3600680d3001a 0x461ff80710845 0x46402a805b00d5 0xcc407c848c802f)) (q (w 0x35404f806504fa 0x1f40d2829d00c2 0xc1ec40198022 0x7e00184168037) (w 0x641a284c10109 0x18404f80d5088e 0x554008829d034a 0x6603f80188043))) (q (q (w 0x46422d80170705 0x10200bc16b004e 0x3c00a83cf02c6 0x1440034025880e) (w 0xf3a003c0df0186 0x101c17f8007002e 0x1c001840c800f 0x6a003c2670022)) (q (w 0x5c00f401b87c2 0x1c20780d907a2 0x36406440078022 0x54002401f8022) (w 0x7c001840302d6 0x87c01c801100be 0x18c01c4015800e 0x1e0088007002a))))) (q (q (q (q (w 0x440018493016d 0x54012840c802b 0x4414180070006 0x3200ac00501be) (w 0x1c00a800d888a 0x1200ac0110506 0x100c20680010016 0xf32005c0110006)) (q (w 0x1c00a80d90046 0xa0c003800b0506 0xa0c003800d000a 0x64074400b8022) (w 0x1072006c2cd0042 0x2c0048403008e 0x561f280098022 0xfec22d800d07d5))) (q (q (w 0xf402f805302aa 0x240088015000e 0x16002805d000a 0x1e002821f002d) (w 0xf5a004c01b0805 0x440018009000e 0x1c0078066800f 0x1e00880030012)) (q (w 0x23403c40098076 0x6c2003c00700ea 0x2c0a98007005a 0x294002c009000a) (w 0xfdc0388414800f 0x102c003c267000e 0x4a003c00700ba 0x111c00e804902ce)))) (q (w 0x39c0b0845b006a 0x1002004c0050226 0x100c00480070002 0x4400380010006) (w 0xac00280110542 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2516497 : (runProg 5 (evenMask 217) (s2516497,get4 s2516497 0) p2516497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h44 h56 h58 h59 h64 h75 h76 h78 h79 h92 h108 h114 h120 h122 h188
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2516497 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2016,(R (R Z4122 u106 106) u126 126),(R u1 Z3 1)⟩,⟨(R u14 Z684 14),(R u114 (R Z2590 u113 113) 114),(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u85 Z1170 85),Z3225,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3866,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z70 65),Z2188,(R Z4159 u126 126),(R u65 Z70 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u56 Z2665 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1256,Z3325,Z1256,Z1256⟩,⟨Z1765,Z4018,Z1765,Z1765⟩⟩,⟨⟨(R u76 Z187 76),(R u14 Z2336 14),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z962,(R u56 Z2811 56),Z962,Z962⟩,⟨(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123),Z3501,(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123),(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123)⟩,⟨(R (R Z1844 u44 44) u164 164),(R Z4044 u90 90),(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩⟩,⟨⟨Z479,Z2399,Z479,Z479⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2925 57),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u14 Z1519 14),Z3661,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u37 Z1910 37),Z4084,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u56 Z2025 56),Z4128,(R u65 Z19 65)⟩,⟨(R u79 (R Z773 u75 75) 79),Z2613,(R u79 (R Z773 u75 75) 79),(R u79 (R Z773 u75 75) 79)⟩,⟨(R u56 Z1189 56),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z3907 u106 106),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z906 u50 50),Z2683,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3351,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨Z1782,Z4027,Z1782,Z1782⟩⟩,⟨⟨Z406,(R u14 Z2342 14),Z406,Z406⟩,⟨Z990,Z2824,Z990,Z990⟩,⟨(R u32 (R u14 Z1503 14) 32),Z3522,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R Z1870 u108 108),(R Z4049 u90 90),(R Z1870 u108 108),(R Z1870 u108 108)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u79 Z2417 79),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u21 Z1080 21),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u32 Z1558 32),Z3670,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u37 Z1960 37),Z4101,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2067 57),Z4135,(R u65 Z32 65)⟩,⟨(R u32 (R u14 Z793 14) 32),(R (R Z2619 u59 59) u179 179),(R u32 (R u14 Z793 14) 32),(R u32 (R u14 Z793 14) 32)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z3983 u90 90),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z151,(R (R (R Z2222 u75 75) u105 105) u123 123),Z151,Z151⟩,⟨Z941,(R u37 (R u21 Z2719 21) 37),Z941,Z941⟩,⟨Z1358,Z3428,Z1358,Z1358⟩,⟨Z1814,(R Z4034 u90 90),Z1814,Z1814⟩⟩,⟨⟨(R u65 Z437 65),(R u14 Z2348 14),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u56 Z2872 56),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u32 Z1511 32),Z3610,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u101 Z1890 101),Z4056,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z2435,(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨(R u85 Z1103 85),(R u57 Z3117 57),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1571,Z3769,Z1571,Z1571⟩,⟨(R u37 Z1971 37),(R Z4112 u126 126),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z2138 u44 44) u58 58) u170 170),Z4148,(R u1 Z43 1)⟩,⟨(R u79 Z812 79),Z2647,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u57 Z1239 57),Z3320,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1727,Z3998,Z1727,Z1727⟩⟩,⟨⟨(R u76 Z175 76),(R u37 Z2287 37),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z945,(R u56 Z2767 56),Z945,Z945⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z3491,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨Z1822,(R (R Z4039 u90 90) u106 106),Z1822,Z1822⟩⟩,⟨⟨Z469,Z2387,Z469,Z469⟩,⟨(R Z1040 u92 92),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u32 Z1515 32),Z3639,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z1905,Z4064,Z1905,Z1905⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1140 21),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u79 Z1596 79),Z3817,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u101 Z1995 101),(R Z4117 u106 106),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z2017 56),(R Z4123 u106 106),(R u1 Z5 1)⟩,⟨(R u14 Z687 14),Z2594,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R u85 Z1171 85),Z3231,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z3868,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z4165 u124 124) u126 126),(R u1 Z90 1)⟩,⟨Z883,Z2667,Z883,Z883⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z3326,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1770,Z4021,Z1770,Z1770⟩⟩,⟨⟨(R u79 Z331 79),(R u14 Z2339 14),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z971,(R u56 Z2812 56),Z971,Z971⟩,⟨(R u21 Z1449 21),Z3505,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z1866 u108 108),(R Z4045 u90 90),(R Z1866 u108 108),(R Z1866 u108 108)⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R Z2406 u15 15),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2926 57),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1553,Z3663,Z1553,Z1553⟩,⟨(R u37 Z1911 37),Z4085,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z2028 56),(R Z4131 u126 126),(R u65 Z23 65)⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R Z2615 u59 59) u179 179),(R u79 (R Z775 u75 75) 79),(R u79 (R Z775 u75 75) 79)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3909,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z2218 u75 75) u105 105) u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z908 u50 50),(R u114 Z2689 114),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1341,Z3352,Z1341,Z1341⟩,⟨Z1785,Z4028,Z1785,Z1785⟩⟩,⟨⟨(R u1 Z408 1),(R u14 Z2345 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2855 u120 120),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u14 Z1506 14),Z3524,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u37 Z1873 37),Z4053,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R u79 Z2418 79),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u21 Z1081 21),(R u57 Z3106 57),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u32 Z1560 32),Z3752,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u37 Z1961 37),(R Z4103 u106 106),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2076 57),(R Z4138 u124 124),(R (R u65 Z34 65) u69 69)⟩,⟨(R u32 Z797 32),(R (R Z2642 u113 113) u123 123),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z3317,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z3984 u90 90),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z157,Z2276,Z157,Z157⟩,⟨Z942,(R u37 (R u21 Z2720 21) 37),Z942,Z942⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z3445,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1818,(R Z4036 u90 90),Z1818,Z1818⟩⟩,⟨⟨Z459,Z2382,Z459,Z459⟩,⟨Z1016,(R (R (R u56 Z2880 56) u64 64) u184 184),Z1016,Z1016⟩,⟨(R u32 (R u14 Z1512 14) 32),Z3613,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u101 Z1894 101),Z4058,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z2437,(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨(R u21 Z1130 21),(R u57 Z3118 57),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R Z1579 u15 15),Z3773,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u37 Z1972 37),Z4113,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z4152 u126 126),(R u1 Z44 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u56 Z2652 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u57 Z1242 57),Z3321,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1730,(R Z4012 u124 124),Z1730,Z1730⟩⟩,⟨⟨(R u76 Z181 76),(R Z2299 u173 173),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z954,(R u56 Z2768 56),Z954,Z954⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),Z3495,(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,⟨(R (R Z1839 u44 44) u164 164),(R Z4040 u90 90),(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩⟩,⟨⟨(R u14 Z476 14),Z2388,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1041 u92 92),(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z3645,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u37 Z1906 37),Z4080,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u14 Z677 14),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u21 Z1142 21),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1597,Z3823,Z1597,Z1597⟩,⟨(R u101 Z1996 101),(R Z4118 u106 106),(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z2019 56),Z4124,(R u1 Z9 1)⟩,⟨(R u14 Z690 14),Z2604,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨Z1182,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1182,Z1182⟩,⟨(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z3871,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z4167 u126 126),(R u1 Z92 1)⟩,⟨Z894,(R u114 Z2676 114),Z894,Z894⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z3327,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨Z1773,Z4022,Z1773,Z1773⟩⟩,⟨⟨(R u79 Z335 79),Z2340,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z980,(R u56 Z2814 56),Z980,Z980⟩,⟨(R u21 Z1458 21),Z3517,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R Z1868 u108 108),(R (R Z4047 u90 90) u124 124),(R Z1868 u108 108),(R Z1868 u108 108)⟩⟩,⟨⟨Z528,Z2414,Z528,Z528⟩,⟨(R u21 Z1077 21),(R u57 Z2927 57),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u32 Z1554 32),Z3665,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u37 Z1912 37),(R Z4098 u124 124),(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 Z2030 56),Z4132,(R u65 Z25 65)⟩,⟨Z777,(R (R Z2616 u59 59) u179 179),Z777,Z777⟩,⟨(R u32 Z1193 32),(R (R Z3260 u123 123) u125 125),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z3916 u126 126),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R Z2219 u75 75) u105 105) u108 108) u123 123),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u114 Z922 114),(R u37 (R u21 Z2710 21) 37),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1353,Z3424,Z1353,Z1353⟩,⟨Z1788,(R Z4032 u126 126),Z1788,Z1788⟩⟩,⟨⟨(R u1 Z420 1),Z2346,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2856 u120 120),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1507,Z3525,Z1507,Z1507⟩,⟨(R u37 Z1875 37),(R Z4054 u106 106),(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u79 Z2424 79),(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,⟨(R u21 Z1083 21),(R u57 Z3111 57),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u32 Z1562 32),Z3755,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u37 Z1969 37),Z4107,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z2080 57),(R Z4139 u126 126),(R u1 Z37 1)⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z2643 u113 113),(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z3318,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z1712,Z3994,Z1712,Z1712⟩⟩,⟨⟨(R Z162 u12 12),(R u37 Z2278 37),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z943,(R u101 (R u85 Z2742 85) 101),Z943,Z943⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z3488,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z1819,(R Z4037 u90 90),Z1819,Z1819⟩⟩,⟨⟨(R u14 Z465 14),Z2383,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1022,(R (R (R u56 Z2881 56) u64 64) u184 184),Z1022,Z1022⟩,⟨(R u32 Z1513 32),Z3632,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u101 Z1898 101),Z4059,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨(R u21 Z1131 21),Z3129,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u79 Z1591 79),Z3774,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u37 Z1974 37),(R Z4114 u106 106),(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z2141 u44 44) u58 58) u170 170),Z4153,(R u1 Z45 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2655,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u57 Z1245 57),Z3322,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1735 u50 50),(R Z4014 u126 126),(R Z1735 u50 50),(R Z1735 u50 50)⟩⟩,⟨⟨(R u76 Z184 76),Z2329,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z956,(R Z2778 u50 50),Z956,Z956⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3496,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨(R (R Z1842 u44 44) u164 164),(R Z4041 u90 90),(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩⟩,⟨⟨(R u14 Z477 14),Z2390,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u21 Z1044 21),(R u57 Z2923 57),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u14 Z1517 14),Z3649,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u37 Z1907 37),(R Z4081 u106 106),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u14 Z681 14),(R Z2483 u108 108),(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R u21 Z1144 21),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u79 Z1598 79),Z3854,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u101 Z2000 101),(R Z4119 u106 106),(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z2023 56),Z4126,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R u14 Z695 14) u142 142),Z2606,(R (R u14 Z695 14) u142 142),(R (R u14 Z695 14) u142 142)⟩,⟨(R u32 Z1187 32),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z3901 u90 90),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z897,(R u114 Z2677 114),Z897,Z897⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3328,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1774,(R Z4023 u106 106),Z1774,Z1774⟩⟩,⟨⟨Z405,Z2341,Z405,Z405⟩,⟨Z989,Z2823,Z989,Z989⟩,⟨(R u32 Z1501 32),Z3521,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z1869 u108 108),(R (R Z4048 u90 90) u126 126),(R Z1869 u108 108),(R Z1869 u108 108)⟩⟩,⟨⟨Z532,(R u79 Z2415 79),Z532,Z532⟩,⟨(R u21 Z1078 21),(R u57 Z2928 57),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u32 Z1557 32),Z3668,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u37 Z1959 37),(R Z4099 u126 126),(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2055,Z4134,(R u65 Z27 65)⟩,⟨(R u32 (R u14 Z791 14) 32),(R (R Z2618 u59 59) u179 179),(R u32 (R u14 Z791 14) 32),(R u32 (R u14 Z791 14) 32)⟩,⟨(R u56 Z1195 56),(R (R Z3263 u123 123) u125 125),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3982,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z141,(R (R (R (R Z2220 u75 75) u105 105) u108 108) u123 123),Z141,Z141⟩,⟨Z936,(R u37 (R u21 Z2716 21) 37),Z936,Z936⟩,⟨Z1355,Z3427,Z1355,Z1355⟩,⟨Z1799,Z4033,Z1799,Z1799⟩⟩,⟨⟨(R Z429 u137 137),(R u14 Z2347 14),(R Z429 u137 137),(R Z429 u137 137)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u56 Z2863 56),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u14 Z1510 14),Z3560,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4055,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u79 Z2427 79),(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨(R u21 Z1085 21),(R u57 Z3112 57),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1566,Z3756,Z1566,Z1566⟩,⟨(R u37 Z1970 37),Z4108,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2135,Z4140,(R u1 Z39 1)⟩,⟨(R u79 (R u76 Z810 76) 79),(R (R Z2644 u113 113) u123 123),(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,⟨Z1220,Z3319,Z1220,Z1220⟩,⟨Z1723,(R Z3996 u106 106),Z1723,Z1723⟩⟩,⟨⟨(R Z163 u12 12),(R u37 Z2284 37),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z944,Z2753,Z944,Z944⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z3489,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z1821,(R Z4038 u90 90),Z1821,Z1821⟩⟩,⟨⟨(R u14 Z466 14),Z2385,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1039 u92 92),(R (R u56 Z2882 56) u184 184),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z3635,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4063 u126 126),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R u21 Z1133 21),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1592,Z3816,Z1592,Z1592⟩,⟨(R Z1983 u167 167),(R Z4115 u106 106),(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2170,(R Z4158 u126 126),(R u65 Z66 65)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u56 Z2664 56),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u57 Z1251 57),Z3323,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z1737 u50 50),(R Z4017 u90 90),(R Z1737 u50 50),(R Z1737 u50 50)⟩⟩,⟨⟨(R u76 Z185 76),Z2335,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z959,Z2806,Z959,Z959⟩,⟨(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123),Z3500,(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123),(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123)⟩,⟨(R (R Z1843 u44 44) u164 164),(R Z4043 u90 90),(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩⟩,⟨⟨(R u14 Z478 14),Z2394,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u21 Z1048 21),(R u57 Z2924 57),(R u21 Z1048 21),(R u21 Z1048 21)⟩,⟨Z1518,Z3651,Z1518,Z1518⟩,⟨(R u37 Z1908 37),(R Z4082 u106 106),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u14 Z683 14),(R Z2511 u50 50),(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u85 Z1167 85),Z3211,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R (R u32 (R Z1627 u28 28) 32) u160 160),Z3865,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R u32 (R Z1627 u28 28) 32) u160 160)⟩,⟨Z2011,(R (R Z4121 u106 106) u124 124),Z2011,Z2011⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2516497 ok2516497)
