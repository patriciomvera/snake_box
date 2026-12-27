import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2756143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046986878) (lf 57349) (lf 57349)) (lf 8560118005452542083208) (lf 7047012421) (lf 16712016041)) (node (node (lf 79174032212100) (lf 126458870415456) (lf 79174032212100) (lf 79174032212100)) (lf 11879702697) (lf 8781650092566125265038) (lf 1859795)) (node (lf 1237127) (lf 136902151184565) (lf 14967070931) (lf 3178765)) (node (lf 417827) (lf 1564859) (lf 1013431976714764448) (lf 3211615))) (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 876635) (lf 16980484325)) (node (node (lf 13892722831) (lf 139653412798566) (lf 13892722831) (lf 13892722831)) (lf 3959857203) (lf 1008921229322190992) (lf 8523833403)) (node (lf 14698111123) (lf 12550824091) (lf 139103322218701) (lf 3211559)) (node (lf 88255274414894044026257412) (lf 35738289045536) (lf 486445941139456036) (lf 3244399))) (node (node (node (lf 13221666949) (lf 12885778496) (lf 13221666949) (lf 13221666949)) (lf 15906349229) (lf 6241755205) (lf 17114718439)) (node (lf 1204243) (lf 32988906012692) (lf 6174572564) (lf 563017030879117372)) (node (lf 12819112087) (lf 139101174472891) (lf 123710025195735) (lf 3227955)) (node (lf 10847144907794593103878) (lf 1630403) (lf 495453140528185382) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 1925315) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 6376005711) (lf 130857723298000)) (node (lf 172051) (lf 12416508055) (lf 999917878962077846) (lf 572024230268092478)) (node (lf 6510092321) (lf 69823350956091) (lf 1843297) (lf 3342663)) (node (lf 468400752277372936) (lf 5839118407) (lf 8121032807) (lf 14362001443)))) (node (node (node (node (lf 548871) (lf 13087604776) (lf 548871) (lf 548871)) (lf 483373) (lf 7046995977) (lf 909419)) (node (node (lf 95117487743109) (lf 138553498501216) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766697) (lf 53331750412305) (lf 2039929)) (node (lf 2214780949) (lf 4228358203) (lf 1810525) (lf 3293463)) (node (lf 1466531) (lf 17114325167) (lf 1859683) (lf 3342687))) (node (node (node (lf 2483101701) (lf 126455917625396) (lf 2483101701) (lf 2483101701)) (lf 4094042157) (lf 1794253) (lf 16980484269)) (node (node (lf 44532435656713) (lf 16913358972) (lf 44532435656713) (lf 44532435656713)) (lf 1482931) (lf 679955) (lf 17114816731)) (node (lf 12684845197) (lf 35738222026805) (lf 1135030266232520908) (lf 3326247)) (node (lf 125906229469349) (lf 7121298999747529801888) (lf 1062977070778040516) (lf 3252619))) (node (node (node (lf 2617319431) (lf 139650862661696) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 14027432133) (lf 17114718383)) (node (lf 3422740499) (lf 103916265447573) (lf 51682885648454) (lf 139105000063164)) (node (lf 12819030159) (lf 106115557138605) (lf 140202833862871) (lf 3178813)) (node (lf 15503532199) (lf 630853) (lf 131407143526599) (lf 138548129792016))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 7449862223) (lf 130857454665904)) (node (lf 434197) (lf 104465954128038) (lf 16644776150) (lf 140203706269886)) (node (lf 1581217) (lf 1432213955031851066) (lf 53332555735073) (lf 3260747)) (node (lf 128104447402149) (lf 6912794631) (lf 66527500738601) (lf 15301640227)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 876591) (lf 57179973910536) (lf 1958123)) (node (node (lf 11610988677) (lf 15772450916) (lf 11610988677) (lf 11610988677)) (lf 12953460909) (lf 12396644407632502292496) (lf 16711876792)) (node (lf 2147663892) (lf 8254906427) (lf 6510321741) (lf 3326241)) (node (lf 55528357437477) (lf 35738356260913) (lf 8634112179769926238370) (lf 3342691))) (node (node (node (lf 4630814725) (lf 138550545711156) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 1925327) (lf 130307497500845)) (node (node (lf 2951623176328392572936) (lf 139654620758136) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1466515) (lf 14430134419) (lf 2072701)) (node (lf 14832607373) (lf 68723839311925) (lf 53332690001999) (lf 3260715)) (node (lf 125905692565637) (lf 869299194036617376) (lf 1062977070777794724) (lf 10939924496))) (node (node (node (lf 4764917767) (lf 15033983072) (lf 4764917767) (lf 4764917767)) (lf 3154436111) (lf 15906480325) (lf 131407143362735)) (node (lf 14161191059) (lf 846777897163571348) (lf 119311441748167) (lf 2089087)) (node (lf 999887088542466190) (lf 139101174472877) (lf 17114603743) (lf 3211583)) (node (lf 15503515783) (lf 6778560517) (lf 1071984270166999206) (lf 12080021539))) (node (node (node (lf 2751537157) (lf 125358687682646) (lf 2751537157) (lf 2751537157)) (lf 35737416622097) (lf 16040730831) (lf 1007667)) (node (lf 98966046916740) (lf 104465551376534) (lf 8255152219) (lf 3195139)) (node (lf 15101075617) (lf 12953575611) (lf 53332488618016) (lf 3211601)) (node (lf 128105521160359) (lf 127008023109831) (lf 136904835916005) (lf 1925155)))) (node (node (node (node (lf 1204359) (lf 138549740404776) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 876621) (lf 68726792429645)) (node (node (lf 1216014783430647814) (lf 15435915366) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11879653521) (lf 15101206733) (lf 8523849851)) (node (lf 155037179535378) (lf 12685107355) (lf 12839492374438441861196) (lf 3260709)) (node (lf 55528894341157) (lf 292768064666468384) (lf 55531981545509) (lf 3309933))) (node (node (node (lf 10000375941) (lf 117660629778496) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 1679437) (lf 69826438291535)) (node (lf 7674566190327676371080) (lf 33538661834773) (lf 6241689621) (lf 68726792364093)) (node (lf 990895282853200012) (lf 11658900736126696767532) (lf 69825364418639) (lf 3211569)) (node (lf 1368103) (lf 581699) (lf 61029808136231) (lf 13087408144))) (node (node (node (lf 11208302727) (lf 15436636262) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 15906480269) (lf 16040960209)) (node (lf 14161240211) (lf 12416606375) (lf 122609976533143) (lf 69827176546398)) (node (lf 999903581216882830) (lf 16980091061) (lf 140202699579599) (lf 3326271)) (node (lf 22542605918217) (lf 125907840311429) (lf 1908841) (lf 548899))) (node (node (node (lf 2751602697) (lf 136353804124246) (lf 2751602697) (lf 2751602697)) (lf 35737416572945) (lf 13893165199) (lf 67076786634802)) (node (lf 1252047976952643590) (lf 12953526441) (lf 14967087323) (lf 3293443)) (node (lf 123708011454609) (lf 17114341567) (lf 123709890961569) (lf 3195229)) (node (lf 128105521225897) (lf 963883583311200390) (lf 136904835915945) (lf 16644333688))))) (node (node (node (node (node (lf 155653) (lf 98967321215016) (lf 155653) (lf 155653)) (lf 8560118009301034123400) (lf 4765294601) (lf 1117020816129425576)) (node (node (lf 92368171745412) (lf 15033262176) (lf 92368171745412) (lf 92368171745412)) (lf 106114751783057) (lf 1712209) (lf 1859763)) (node (lf 14429642887) (lf 136901614280873) (lf 14698569883) (lf 3244303)) (node (lf 811043) (lf 17114325179) (lf 1013431976714698912) (lf 3277151))) (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430754) (lf 12175328519692063703106) (lf 15906676941)) (node (node (lf 13892706439) (lf 16643981419) (lf 13892706439) (lf 13892706439)) (lf 3557187603) (lf 1728595) (lf 17114833147)) (node (lf 10805797013) (lf 16845856923) (lf 15101305037) (lf 3227943)) (node (lf 99517413531813) (lf 35738154827808) (lf 468429893160960036) (lf 3285391))) (node (node (node (lf 13221798021) (lf 15772155968) (lf 13221798021) (lf 13221798021)) (lf 15906218125) (lf 7315497029) (lf 16040911055)) (node (lf 1543675923) (lf 29140413874196) (lf 1761367) (lf 68726725247036)) (node (lf 10403111055) (lf 12685107381) (lf 140202833862875) (lf 3277107)) (node (lf 11745435815) (lf 1728707) (lf 495452590436827174) (lf 9664552976))) (node (node (node (lf 13355901063) (lf 16643981379) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 7449747535) (lf 130857723297968)) (node (lf 3556941843) (lf 12819259559) (lf 999917328870719638) (lf 140204511707358)) (node (lf 53330676293649) (lf 69823350956079) (lf 53332690051153) (lf 3162443)) (node (lf 468400752277356552) (lf 6912860231) (lf 66527500754985) (lf 14362632278)))) (node (node (node (node (lf 286739) (lf 117659019165736) (lf 286739) (lf 286739)) (lf 876589) (lf 57179973926980) (lf 876643)) (node (node (lf 112709673787525) (lf 139653010145376) (lf 112709673787525) (lf 112709673787525)) (lf 97318390276241) (lf 6510223437) (lf 136904835801273)) (node (lf 1543675913) (lf 4094124083) (lf 6510321755) (lf 3326231)) (node (lf 1859747) (lf 2089151) (lf 6913040483) (lf 3162467))) (node (node (node (lf 4630585349) (lf 12080472116) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 1925325) (lf 15906480301)) (node (node (lf 44533509398537) (lf 17046683755) (lf 44533509398537) (lf 44533509398537)) (lf 12550840499) (lf 6107619411) (lf 17114816699)) (node (lf 14832378005) (lf 68723839311931) (lf 1826911) (lf 3162411)) (node (lf 125905424130181) (lf 869299194305118384) (lf 1062977070778040484) (lf 3187075))) (node (node (node (lf 4764803079) (lf 14362001475) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 14832771277) (lf 16040714415)) (node (lf 5570224147) (lf 101716973625493) (lf 51682885648406) (lf 139104999932092)) (node (lf 14966841495) (lf 12953559221) (lf 15101321431) (lf 3244349)) (node (lf 127004935774343) (lf 6778626117) (lf 127008828350631) (lf 139647641436176))) (node (node (node (lf 2751537159) (lf 17046683715) (lf 2751537159) (lf 2751537159)) (lf 1450033) (lf 7449731087) (lf 129757943038128)) (node (lf 3556941829) (lf 104465954128022) (lf 16644833497) (lf 1148555359906676926)) (node (lf 1843361) (lf 1432213955031851054) (lf 53332622934096) (lf 3293515)) (node (lf 101716705222823) (lf 56630687948871) (lf 7047258153) (lf 15302156388)))) (node (node (node (node (lf 1204357) (lf 11275165736) (lf 1204357) (lf 1204357)) (lf 876603) (lf 647245) (lf 1925347)) (node (node (lf 13758472325) (lf 136354743648356) (lf 13758472325) (lf 13758472325)) (lf 11879686289) (lf 15101206735) (lf 136904768684216)) (node (lf 1476558856) (lf 3959840795) (lf 8389402717) (lf 3178789)) (node (lf 29139809902597) (lf 35738356260897) (lf 1876069) (lf 3178861))) (node (node (node (lf 10000343173) (lf 139650057355316) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 1794243) (lf 139104127393965)) (node (node (lf 2951695233922430500872) (lf 139654889193596) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12550824083) (lf 14698569875) (lf 68727732019293)) (node (lf 846764701211852940) (lf 68723839311917) (lf 69825498701911) (lf 3309867)) (node (lf 125906229436549) (lf 869298094524989600) (lf 1892455) (lf 92368640737296))) (node (node (node (lf 4765048839) (lf 15301640259) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 13758931085) (lf 140203773255855)) (node (lf 10403111059) (lf 828761849185206420) (lf 122610110881991) (lf 69827243663455)) (node (lf 999903581619568790) (lf 16980123837) (lf 140202699612375) (lf 3244351)) (node (lf 8486285992611741450374) (lf 6778626117) (lf 1044962122311188646) (lf 12080930868))) (node (node (node (lf 73733) (lf 126458199326806) (lf 73733) (lf 73733)) (lf 35737416605737) (lf 14027448463) (lf 811091)) (node (lf 1237015) (lf 12953526453) (lf 6376087635) (lf 3227907)) (node (lf 12953329809) (lf 140200686117051) (lf 123710025212121) (lf 3293521)) (node (lf 101716705222821) (lf 118211393151111) (lf 128108608659625) (lf 1335403)))) (node (node (node (node (lf 1335431) (lf 139649252048936) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 745551) (lf 68726792429613)) (node (node (lf 9731956871) (lf 15772467302) (lf 9731956871) (lf 9731956871)) (lf 12953460881) (lf 123709085556881) (lf 8389615707)) (node (lf 1269907) (lf 16845873339) (lf 139103322218715) (lf 3309861)) (node (lf 55528894275589) (lf 35738289143856) (lf 57731139018789) (lf 3342701))) (node (node (node (lf 11074117765) (lf 123158187999296) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 5436448837) (lf 69826438291503)) (node (lf 7674638256168252850316) (lf 29140480991253) (lf 6174687300) (lf 68727664902236)) (node (lf 990895282450497676) (lf 11658900734477227950124) (lf 12913153249393756520526) (lf 3326257)) (node (lf 56628003282983) (lf 680003) (lf 495453140528414790) (lf 117657408552976))) (node (node (node (lf 13355786375) (lf 876611) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 8707854109071898083468) (lf 16040960177)) (node (lf 7748434236364146507923) (lf 12416606359) (lf 999917878962176198) (lf 69827176546366)) (node (lf 1318945) (lf 16980091053) (lf 14967038159) (lf 3350935)) (node (lf 26940786647049) (lf 112163408068740) (lf 66527500755045) (lf 1597475))) (node (node (node (lf 335881) (lf 138552827412566) (lf 335881) (lf 335881)) (lf 11215841098488869093392) (lf 16040845519) (lf 2056419)) (node (lf 1237139) (lf 16711688377) (lf 14832853203) (lf 3318163)) (node (lf 1335331) (lf 12953575599) (lf 123709890896033) (lf 3277149)) (node (lf 6789194545579406164104) (lf 1035941177349128326) (lf 16712016101) (lf 16912449571))))) (node (node (node (node (node (lf 155655) (lf 105564391079976) (lf 155655) (lf 155655)) (lf 8560118009301034107016) (lf 7047012361) (lf 1925227)) (node (node (lf 1207006484530044932) (lf 15772418144) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12953460911) (lf 6510223439) (lf 1728691)) (node (lf 1761431) (lf 1116998273120764072) (lf 16846119067) (lf 3162391)) (node (lf 1351843) (lf 17114325179) (lf 1013431976446263456) (lf 3293535))) (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 1695949) (lf 15906676909)) (node (node (lf 13892968591) (lf 16644923512) (lf 13892968591) (lf 13892968591)) (lf 3959840787) (lf 712787) (lf 16980599003)) (node (lf 12684894363) (lf 9224227824150620029082) (lf 16980386013) (lf 3260711)) (node (lf 125905692598437) (lf 106115691421873) (lf 486445941139210276) (lf 3309935))) (node (node (node (lf 1105927) (lf 136352327729216) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 7315628109) (lf 16040911023)) (node (lf 3422724115) (lf 32988905898004) (lf 52232641470535) (lf 139104127525053)) (node (lf 12819062927) (lf 139100906021045) (lf 15101321435) (lf 3309875)) (node (lf 127005338443943) (lf 1859779) (lf 131407277777095) (lf 15771762704))) (node (node (node (lf 13356032135) (lf 16644595832) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 6375989319) (lf 1071986469257216176)) (node (lf 3556941829) (lf 12013854871) (lf 136904298930391) (lf 140204511707326)) (node (lf 1297089473536073744) (lf 1432179870104240174) (lf 53332690051105) (lf 3195211)) (node (lf 97318121824421) (lf 6912925767) (lf 7047274537) (lf 15033172003)))) (node (node (node (node (lf 548883) (lf 123156577386536) (lf 548883) (lf 548883)) (lf 385059) (lf 57179302821896) (lf 1007723)) (node (node (lf 11611021453) (lf 126459138850916) (lf 11611021453) (lf 11611021453)) (lf 11879686313) (lf 5436448785) (lf 16712007896)) (node (lf 2214780937) (lf 8254890043) (lf 68725987057755) (lf 3162395)) (node (lf 1351717) (lf 17114325167) (lf 106993846205060452603936802) (lf 3228003))) (node (node (node (lf 2483200005) (lf 15772057652) (lf 2483200005) (lf 2483200005)) (lf 4094009381) (lf 1695939) (lf 139104127590605)) (node (node (lf 44533509529617) (lf 17047576702) (lf 44533509529617) (lf 44533509529617)) (lf 12148170899) (lf 5839151123) (lf 16846119099)) (node (lf 12684796045) (lf 68723570860085) (lf 53332690034775) (lf 3195179)) (node (lf 99517413499013) (lf 869299194305118368) (lf 1044961022799544484) (lf 3219847))) (node (node (node (lf 1543626759) (lf 14362894422) (lf 1543626759) (lf 1543626759)) (lf 7449485359) (lf 15906513101) (lf 140203773452495)) (node (lf 10134659219) (lf 103915996881045) (lf 47834259308566) (lf 1139548160517701820)) (node (lf 14966841487) (lf 139101174472885) (lf 140202833862863) (lf 3277117)) (node (lf 11745419399) (lf 827461) (lf 131407143297191) (lf 11274616867))) (node (node (node (lf 73735) (lf 17047249022) (lf 73735) (lf 73735)) (lf 35737416622121) (lf 14027448519) (lf 1007715)) (node (lf 12147925139) (lf 101167016493206) (lf 1794139) (lf 3162371)) (node (lf 12953329809) (lf 1432213954964701230) (lf 53332622934048) (lf 3342667)) (node (lf 128104984289447) (lf 56630687883271) (lf 8121032745) (lf 15435874339)))) (node (node (node (node (lf 1335429) (lf 15771959336) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 630851) (lf 2056427)) (node (node (lf 13758734477) (lf 138553766936676) (lf 13758734477) (lf 13758734477)) (lf 106114751733905) (lf 123709085573265) (lf 136904768684216)) (node (lf 2147663880) (lf 4501284810151336230938) (lf 68725987057741) (lf 3195173)) (node (lf 55528894308389) (lf 35738356162593) (lf 59930162520133) (lf 3195245))) (node (node (node (lf 11074084997) (lf 12885450816) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 1925339) (lf 9298226494919463764140)) (node (lf 114910844559501) (lf 1482805) (lf 981902380672499858) (lf 68727732019261)) (node (lf 990879889287708812) (lf 68723570810925) (lf 69825498701903) (lf 3326251)) (node (lf 6641602578041397330052) (lf 1597507) (lf 61029808365639) (lf 98965710602256))) (node (node (node (lf 2582715319200744800263) (lf 15302418532) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 7449600047) (lf 15906611405) (lf 9372022478413690945710)) (node (lf 12013723795) (lf 846776247694688404) (lf 119311441649815) (lf 69827243663423)) (node (lf 999903581619568782) (lf 12685058221) (lf 14967070935) (lf 3277119)) (node (lf 1384489) (lf 5167947781) (lf 1071984270166769830) (lf 12885426211))) (node (node (node (lf 2751602697) (lf 14362173526) (lf 2751602697) (lf 2751602697)) (lf 26941055115281) (lf 14966972615) (lf 811059)) (node (lf 5838659603) (lf 12416622761) (lf 8255168603) (lf 3252619)) (node (lf 15100813457) (lf 12953575599) (lf 123710025179345) (lf 3342673)) (node (lf 101716168319113) (lf 127007486173319) (lf 16712016103) (lf 1925283)))) (node (node (node (node (lf 1597575) (lf 105565196386356) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 876623) (lf 13429720636300764741676)) (node (node (lf 96216999387271) (lf 136354877866086) (lf 96216999387271) (lf 96216999387271)) (lf 7084346957107568115856) (lf 14027432081) (lf 8389615675)) (node (lf 1532059) (lf 12819325083) (lf 15101305051) (lf 3326245)) (node (lf 88253503491431971867082756) (lf 35738289143840) (lf 59930162274341) (lf 3162479))) (node (node (node (lf 13221601413) (lf 125357211287616) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 6241787981) (lf 13503516619794991923246)) (node (lf 7674638256168252850312) (lf 33538661720085) (lf 6174687252) (lf 68727664902204)) (node (lf 990895282853150860) (lf 106115557187765) (lf 12913288357932669026382) (lf 3162419)) (node (lf 56627600613383) (lf 811075) (lf 495453140528414758) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 1925187) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 1695823) (lf 15906709681)) (node (lf 1220629) (lf 12819308711) (lf 999917878962176150) (lf 69827176415294)) (node (lf 4362346513) (lf 9298023808194401697964) (lf 17114587351) (lf 3211591)) (node (lf 468400752277372964) (lf 125357547602052) (lf 7047274597) (lf 1335363))) (node (node (node (lf 92918464454791) (lf 139652339056726) (lf 92918464454791) (lf 92918464454791)) (lf 11215908654132681342992) (lf 14966972559) (lf 2056403)) (node (lf 14429642899) (lf 16711622825) (lf 16846135515) (lf 3326211)) (node (lf 303139) (lf 140200686117039) (lf 1013431976714764496) (lf 3293533)) (node (lf 8560118009301034123428) (lf 1035945575395639430) (lf 15638241449) (lf 16912769148))))) (node (node (node (node (node (lf 286727) (lf 11274838056) (lf 286727) (lf 286727)) (lf 385069) (lf 5436383241) (lf 893035)) (node (node (lf 9731940485) (lf 136354475212896) (lf 9731940485) (lf 9731940485)) (lf 11879702673) (lf 5436465169) (lf 137454121795762)) (node (lf 14429642887) (lf 1531963) (lf 9224371956933029675162) (lf 3277079)) (node (lf 1368227) (lf 1564847) (lf 1013430876934635680) (lf 3318163))) (node (node (node (lf 1409359877) (lf 125356405981236) (lf 1409359877) (lf 1409359877)) (lf 3288703013) (lf 1679555) (lf 16980484301)) (node (node (lf 927837190414786694) (lf 16912449643) (lf 927837190414786694) (lf 927837190414786694)) (lf 11289668610479358230546) (lf 745555) (lf 16980598971)) (node (lf 10403094669) (lf 1548349) (lf 16980353229) (lf 3309863)) (node (lf 99517145063557) (lf 106115557171377) (lf 130307766132901) (lf 3342703))) (node (node (node (lf 1543577607) (lf 138551351017536) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 6241755149) (lf 17114718415)) (node (lf 1812127763) (lf 103916265447589) (lf 52232641372183) (lf 139105000063196)) (node (lf 14966546575) (lf 16980091067) (lf 123710025162959) (lf 3326259)) (node (lf 11342766215) (lf 1613893) (lf 128108608413863) (lf 136349106503696))) (node (node (node (lf 7305658333200028598407) (lf 16912449603) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 7449731143) (lf 130857723101360)) (node (lf 172037) (lf 12819161239) (lf 15034163414) (lf 140204511576254)) (node (lf 1319057) (lf 11732696719620923932718) (lf 53332689952801) (lf 3244363)) (node (lf 101716168335525) (lf 5839052807) (lf 8121032805) (lf 15033720928)))) (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483375) (lf 57179973926920) (lf 1941739)) (node (node (lf 13758505101) (lf 15301697636) (lf 13758505101) (lf 13758505101)) (lf 106114751766673) (lf 6510223377) (lf 16712007864)) (node (lf 2214764553) (lf 4228341811) (lf 8389369947) (lf 3211553)) (node (lf 29140078370853) (lf 1581121) (lf 15504023779) (lf 3309923))) (node (node (node (lf 4630683653) (lf 136351522422836) (lf 4630683653) (lf 4630683653)) (lf 3020201997) (lf 1794255) (lf 139104127590573)) (node (node (lf 1771031555610981269512) (lf 138555109113976) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1532083) (lf 14698602707) (lf 9372081034554964132026)) (node (lf 14832607381) (lf 35738221977645) (lf 69825498701915) (lf 3244331)) (node (lf 125906229502117) (lf 869299194305052832) (lf 1062975421309026468) (lf 9663963152))) (node (node (node (lf 2617434119) (lf 15033172035) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 14832738501) (lf 140203773452463)) (node (lf 10403094675) (lf 846777897163571364) (lf 51682885550102) (lf 139104060407996)) (node (lf 855771900466610318) (lf 12953559213) (lf 15101321423) (lf 3326269)) (node (lf 15503581351) (lf 565253) (lf 1071984270166999238) (lf 11275624488))) (node (node (node (lf 2751537159) (lf 123159664394326) (lf 2751537159) (lf 2751537159)) (lf 26941189333009) (lf 14966989007) (lf 1007699)) (node (lf 12147925125) (lf 104465954029718) (lf 6376104027) (lf 3187075)) (node (lf 15100813457) (lf 12953575611) (lf 53332622835744) (lf 3178833)) (node (lf 101716168335497) (lf 98531217821735768159698950) (lf 15638257893) (lf 15436374118)))) (node (node (node (node (lf 1597573) (lf 136350717116456) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 745549) (lf 1941613)) (node (node (lf 918828891648401540) (lf 139653278580836) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460905) (lf 14027448465) (lf 2056315)) (node (lf 2147647496) (lf 12819341499) (lf 8389369933) (lf 3227941)) (node (lf 55528088969221) (lf 35738221944865) (lf 59930162520101) (lf 3244397))) (node (node (node (lf 13221568645) (lf 13087801408) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 1053962173398220994) (lf 1957999)) (node (lf 6493974569610265067656) (lf 33538661834789) (lf 6241804309) (lf 68727731888189)) (node (lf 990895282853200020) (lf 11658630518499585720364) (lf 69825364451415) (lf 3178801)) (node (lf 8412490009117514285188) (lf 565315) (lf 61029808365607) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 15435874371) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 14832738445) (lf 16040960233)) (node (lf 14161207443) (lf 846777897163456660) (lf 118211661586583) (lf 69826438225983)) (node (lf 999903581619536014) (lf 139100905971885) (lf 17114587355) (lf 3309887)) (node (lf 26940786663461) (lf 6778560517) (lf 1071983720075411622) (lf 12886237248))) (node (node (node (lf 139273) (lf 15772336214) (lf 139273) (lf 139273)) (lf 35737416605713) (lf 16040714439) (lf 679987)) (node (lf 5838659591) (lf 16711622837) (lf 4501428942933745877018) (lf 3260675)) (node (lf 15101075617) (lf 1581247) (lf 123709890961617) (lf 3178845)) (node (lf 101716705222793) (lf 127008023044231) (lf 15638257833) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 745539) (lf 13429788191944845393964)) (node (node (lf 11745239183) (lf 138553901154406) (lf 11745239183) (lf 11745239183)) (lf 1466419) (lf 15101206673) (lf 8523833435)) (node (lf 1794203) (lf 16845889723) (lf 16980353243) (lf 3162407)) (node (lf 88255274378863047984037892) (lf 292768064666468384) (lf 486445941139456068) (lf 3211631))) (node (node (node (lf 11074183301) (lf 126456722931776) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 7315529805) (lf 13503584176538449985582)) (node (lf 7674638256168252833928) (lf 32988906012708) (lf 5503483924) (lf 68727664771132)) (node (lf 10805797015) (lf 12953559227) (lf 12913288357382577635406) (lf 3195187)) (node (lf 10846892702916925472774) (lf 1614019) (lf 468430992672604198) (lf 125353990062096))) (node (node (node (lf 13355835527) (lf 1597547) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 5436465223) (lf 15638077617)) (node (lf 3556941843) (lf 12819308695) (lf 972895731106496662) (lf 69826371108926)) (node (lf 6509830161) (lf 1564735) (lf 17114587343) (lf 3227975)) (node (lf 468396903785332744) (lf 1630279) (lf 57731273498665) (lf 1597603))) (node (node (node (lf 92918464454789) (lf 125359358771296) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783081) (lf 16040714383) (lf 2056371)) (node (lf 14429642899) (lf 106115288703145) (lf 14832853147) (lf 3350935)) (node (lf 319523) (lf 17114341567) (lf 8302034753247350751392) (lf 3342685)) (node (lf 8560081976655523119240) (lf 5436399685) (lf 136904835899561) (lf 17046683683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb5a45ac3e50991 0x22de07781ad06aa 0xb5a45cc2a905d5 0x1b7245dc0ef034e) (w 0x129426548bd8d32 0x8ec11e8132917f 0x1aec33784ba9183 0xdcc1be82229187)) (q (w 0x231633786dc86e7 0x153c0ab80630901 0xb02463c25904ba 0xf9426748c981d2) (w 0x233628a856c9197 0x1b8a467c6830ba1 0x1dc08a48d18cfa 0x153c2a2843691a7))) (q (q (w 0x235e35186c691ab 0x4ca46cc4a50979 0x1c9246dc11b01da 0x235c41947258f46) (w 0x188441348dd9062 0x5c442348df9062 0xdec11148e19112 0x162c2dd48e386e2)) (q (w 0x239e35186ca91cb 0x23a644381711089 0x239a475c7ad0ec9 0x15442c048ed869a) (w 0x23c61c6822291df 0x168a479c38b05dd 0xe2c17548f58ce6 0x23e631085a891ef)))) (q (q (q (w 0x1b2247dc8f71091 0xaa447b48fd8d46 0x6a4448822291ff 0x21fa480c1850346) (w 0x68c11149038bb6 0x241e1448222920b 0x1c22484c6210d9d 0x1e1c3b546fb8df6)) (q (w 0x1c2610a84230e66 0xb42485c1c705d9 0xa5c1d5490d855a 0x24460d182d6921f) (w 0x1cd610a86ff0e69 0x244e1bb81c705dd 0x1b2a48ac6750b45 0x1a9c111491786b2))) (q (q (w 0x1c2e37f870a9233 0x8a48dc2350445 0x1b3a432c7f910ca 0x247e293891d8c4e) (w 0xb42490c1c90ba9 0x70c177492386b2 0xe0e1c18222924b 0x12fa493c6170d9d)) (q (w 0x1a7c36e4929894a 0x24b631086609257 0x141a497c68505d9 0x147c21b49318d4a) (w 0x24d633b84be9267 0x245a399c7330429 0x11dc32a49378a4a 0x12cc09085069273))))) (q (q (q (q (w 0x12ce14b83b08243 0x24ee314828d0cd5 0x24f60c3818905d9 0x1992491c2a91245) (w 0x1a6435f493f8c2e 0x1a1a4a1c3311283 0x19c435f49458d5a 0x252633b82c0928f)) (q (w 0x1e7a4a5c5330991 0x18f44a6c42311d6 0x25460b1856e929f 0x19a24a9c6a30dc5) (w 0x1ea4379495584ae 0x2566007872f12af 0x256e1a283570445 0x108c00789570ecd))) (q (q (w 0x257630b86bc92af 0x1a1c175831f0d5d 0x2414169495f8562 0x258633685a0920b) (w 0xb4a4b1c3270d79 0xf3425d49658552 0x25a6252894a92cf 0x25ae08f851f0a0d)) (q (w 0x16aa4b6c327073d 0xd6c111496f8c5a 0x149c4994971868e 0x25ce0ca85a29267) (w 0x36a37ec6ff0df9 0x1eac3b146ff855a 0x25d604284230e02 0x1aea4bbc0dd0981)))) (q (q (q (w 0x19cc2cf49798c2e 0x88a4bec4bb12f7 0xb4c16883810476 0x1a1a4bfc2a91172) (w 0x12bc3568981855e 0x12ec1e385a89307 0x2436076890c930b 0x7724c3c0ed1245)) (q (w 0xabc1114989832a 0x263607789229317 0x88a4c7c6a50d0d 0x1a9435384370c66) (w 0x24cc4b886cf0d96 0x1aec30b86629267 0x264e19886be9323 0x6544cac5eb0b45))) (q (q (w 0x26662ae86e2932f 0x20744cdc1610ad9 0x267e1e6883c933b 0x12f24d0c6230b51) (w 0x144c4cd49a381d2 0x11b43158436934b 0x269e1e086690cc6 0x19824d4c62b0cc1)) (q (w 0x1b924d5c6690472 0x134c37149ad8716 0x1ba4269868c935f 0x19844d5863489a7) (w 0x1ba423a83f88c6b 0xb7434749b18782 0x171c03284c31362 0xb7426949b18b9a)))))) (q (q (q (q (q (w 0x26ce355822289a7 0x19a44d586e304ae 0x21dc1fc846d08ea 0xf044d8868f09a6) (w 0x17342e38065030e 0x58419883a29363 0xbec17b88391046 0x26d6236866904d6)) (q (w 0x13724dbc46d0cd1 0xd3c47149b98aaa 0x5a44ddc3b30762 0x238c19f83ac937b) (w 0x3cc08a49bf8446 0x270e2f581de9383 0x1aea4e2c4830ae1 0x25e42d549c78d32))) (q (q (w 0x272e33784bc9393 0x3a4e6c1690759 0x225a379c6f50de6 0x1bd60c681951392) (w 0x3a44e7c6770979 0x274437a82c293a3 0x171c40d89cb01d2 0x26c40e485130b96)) (q (w 0x26d434a46f581d2 0x15841e084e707f2 0x23642e685c700ca 0x13024dac0e90a26) (w 0x95c4c849cb879a 0x10dc35682229323 0x19a4331844d0c4a 0x10dc22a85a893a3)))) (q (q (q (w 0x10c01f803b0276 0x88c0da83230d5a 0x210c34389d1046a 0x1a3c0c382fb05b2) (w 0x1a344e484d11322 0x172c2e685c70782 0x272c41e413b87e2 0x274617d868e9323)) (q (w 0xad42e3813b1322 0x1a6435f8331064e 0x72407486f50a26 0x273c161413b936a) (w 0x97c12b83ae8deb 0x26d61bb82ea9323 0x45a4e7c4830cc1 0x17ac20649d382c2))) (q (q (w 0x275e17b882693ab 0x27524ecc2f71005 0xf344ec89d580f6 0x86c35749d793ae) (w 0x1a1c41681b50852 0x10c16c82f707b6 0x1aec30b85ab0b52 0x276635881870d32)) (q (w 0x144c4ec82f71065 0x276e08e815293b3 0x1a3427384d113b1 0x275c2e585610782) (w 0x171c4d881c90276 0xf34206413b87be 0x276603d85eb13af 0x4ee2e3813b0d1d))))) (q (q (q (q (w 0x2776021844907b5 0x10dc4a2c4af1289 0x183c31286230446 0x27861e6882693bf) (w 0x4424f1c7350f4d 0x110c35d49e581e6 0x73c4c582ea93cf 0xb8c4ef49e9830e)) (q (w 0x18940c381cf13d2 0x10ac4af42e38c1e 0x10c01183db0852 0xb8e17185a90b56) (w 0xb3a4afc04307b9 0x1ec0f049df8552 0x27b618f868693d7 0x13024f7c2a91059))) (q (q (w 0xd7c36d49f181d2 0x25664ac821493e7 0x25924fac1af13bd 0x1a5c35d49f785ee) (w 0x27ee247857093f3 0x3a44fec6710581 0x200c4c9c9930662 0x1cbc10a49ff900a)) (q (w 0x12f433786ba8e5f 0x280e336859e9403 0x108a502c07b0819 0xcf411147678ece) (w 0xd541a18222867b 0x2412503c8430687 0x241630a867f0636 0x12ec504c66f0d7d)))) (q (q (q (w 0x28361e689f09417 0x26be35189af0d19 0x2602269c4d30d1d 0x26ac12b82230d4e) (w 0x206a507c1870cd2 0xf3449981c513aa 0xf0445988ad112e 0x141a499c18707be)) (q (w 0x28463548557023e 0x17342e384d31265 0x1a408b493387e2 0x171c26988b29427) (w 0x18842d544d38b9a 0x18844ee85a8942b 0x13444568a15141e 0x24cc269868d135e))) (q (q (w 0x172c2e685c70782 0x24ce49a82c289a7 0x20a4d7c03f05a1 0x8ec16849dd806a) (w 0x286607482c2942f 0xb5250dc08d0489 0xbdc4ef4a1d853e 0x1ec03b87b2943f)) (q (w 0x288e17b88b89443 0x12fa512c62f0b55 0x8dc3674a27878e 0x18cc507844b134e) (w 0x1a9435384370446 0xf0416c86870c2a 0x17342e3868f030e 0xb660e783f10b96))))))) (q (q (q (q (q (q (w 0x171c16c84d10d19 0x18ce33886dc85b3 0x3a514c5110975 0x45a376c6ef0dda) (w 0xbdc41886ef81d2 0x61c1714a2b80f6 0xb8c4ec889485c7 0x28ac34984d509a2)) (q (w 0xf040b081c91032 0x172c2e3806507be 0xb8e26986d107e2 0xb8c42385c713a1) (w 0x13461bb83a885c7 0x4ee09d82d905c5 0x236216cc0d70d0d 0x134e28982e381d2))) (q (q (w 0x1baa515c0f3099d 0x18544d94a2d8716 0x5f40c08a189367 0x28c6295856c945f) (w 0x10da519c3c70975 0xabc1924a35823e 0x3cc06e8110946f 0x28ee35186e49473)) (q (w 0x171c51ec4e70d19 0x133209dc5610276 0xbec41c4a3f894a 0x290e1e083f89483) (w 0x95431e836113c5 0x270a4f1c6d90dba 0x1ec08a49c3832a 0x291e299856c948b)))) (q (q (q (w 0x2572524c0e5022d 0x1945214a4b8662 0x293e04680ba949b 0xb024a3c9470581) (w 0x1eac3864a518662 0x294e14980ba8e1b 0x254252ac48f0add 0x1ec08b4951891e)) (q (w 0x296603d89c294af 0x296e40585331035 0x201252ec3850dd5 0x33c0a84a5f8392) (w 0x298e28986be94c3 0xc8619183210d0d 0x1e02191c2790745 0x14fc475c42311d6))) (q (q (w 0xc6618c835c8a7f 0x29a1aec6ab14b9 0xd2419e4a5d84c2 0x299617b868e867b) (w 0x16b4533c18d0589 0x18844598331144e 0x225c07488490cc2 0xfe4252846d13b2)) (q (w 0xbec34684e510fa 0x206c53288330d1e 0xf7c4d8888b0392 0x172c2e380650782) (w 0x28d21fcc13b0b9a 0x23540ab815308f2 0x11442d545cb8782 0x19d42d049b18b5a))))) (q (q (q (q (w 0x11343314a358586 0x17ec3474a698cd2 0x29b6272869094d7 0xb3a537c5090b05) (w 0x8e4364867f046a 0x29ce14283b094e3 0x1a3a53ac09f0179 0x23409e4a778bea)) (q (w 0xaa44d78a1e94f3 0x12bc2a084da935f 0x3fc25884de94f7 0xde42a486e694fb) (w 0xd34454833c94ff 0xcfc1a782229503 0x2a162a886e69507 0x12fa543c3c70b5d))) (q (q (w 0x3cc47d4a89933e 0xaac0db82ce91f7 0x194176421b8436 0x18ec3844a8b80c6) (w 0x19cc2df4a8d8c72 0x2a462fa8694951f 0xff2549c58f0ba1 0x74a54ac3c109ca)) (q (w 0x1a1449782eb04be 0x2a660dc85bc952f 0x26ec1488285137d 0x2a6e142833c937f) (w 0x235254ec3ff0975 0x238a46ac821105a 0x2a7e1d683b30522 0x2a8625289e1097d)))) (q (q (q (w 0x2a8e24985470b09 0xbb2552c5230b0d 0x238a553c1b901e6 0x2aa61d683b3051e) (w 0x374365867f05a1 0x2aae25d84bf0a12 0xc92556c1cf05d1 0xde41744aaf823a)) (q (w 0xcc01a82d69563 0x2ad631086c89567 0x133255bc6c91151 0x96448d4ab987ca) (w 0xb4416b82ab1237 0x19ec3724abb8766 0xb3a55fc5d7157b 0x19043714ac18d06))) (q (q (w 0x2b1634182d29587 0x138237ec6fd001d 0x17bc2e94ac78a92 0x8e42d74ac98b1e) (w 0x2b3603c84109597 0xcf2567c1d105d9 0x2b461d983b106ea 0x2f2569c09f02ad)) (q (w 0xe241c14ad58136 0x2b5e0d982d28707 0xbb256cc26305d1 0x97e15488b904be) (w 0x16f256dc6a70446 0x285c1694add8b16 0x2b7e2a484dc942f 0x1a1a570c6210b5d)))))) (q (q (q (q (q (w 0x9840ab4ae38636 0xbba572c38705de 0xe0c45c4ae784ae 0x2bae24f80be95d3) (w 0x16fa576c03b0279 0x2bc61f28aef8b16 0x25fa579c6970d99 0xde445c497f84be)) (q (w 0x2bde4d986e495eb 0x2be602c805d016d 0xec257dc0d10d0d 0x28fa57ec17111c6) (w 0x1841744aff87ca 0x88c1ba8a729603 0x88a539c3510682 0x28ea581c3510682))) (q (q (w 0x173a582cb0304ba 0x2b9c1d84b078b1e 0xddc1774ae786ea 0x2c2e34c86da9613) (w 0x1ba437386491365 0x19041ae88f1161b 0x2b4454d8a9e91e3 0x2b4633d85ae9537)) (q (w 0xe143734b0f8d8e 0x1b22588c9b30446 0xb4455d867f0c1e 0x225255dc34d075a) (w 0x8f40db4b13879a 0x17452e4b158076 0x2c560c28b1494bb 0x1952357c6150d5d)))) (q (q (q (w 0xf041fd46558c22 0x16461e2859087f7 0xf6a25ac3c30969 0xefc1ee43db877e) (w 0x74e0c381d287bb 0x6da1fec3c107f9 0x6140da41b7830a 0x24e63088938836b)) (q (w 0x2bd24afc3bf12bd 0x61448d4af585e6 0x187e303861e9237 0x6fa30ec6070c39) (w 0x5fc0e041bf82fe 0x6060c082a68383 0x672153c3b907dd 0x182431f419d82fa))) (q (q (w 0x18f6304863c87df 0x67a2c6c60b0b19 0x5f40d0419f82fa 0x18fe08089128343) (w 0x26ba489c7d7140d 0x177457849af85ee 0x29c61ab8a70940f 0x172a4d3c21d134d)) (q (w 0x88410d45cb82d6 0x8860b68aa88437 0x231a546c6091519 0x1be4007425b84b6) (w 0x1bc6378800e8df3 0x852007c6f7001d 0x1cb410a46f78e56 0x85639882148e57))))) (q (q (q (q (w 0x602396c7410301 0x1cfc0c047318e86 0x1d063a281808e7f 0x60239ec73d0301) (w 0x1d8c21141818e8e 0x1d163b284228e87 0x108a3a3c7690845 0x1db421147638ed6)) (q (w 0x1d963c6858c8847 0x16323b4c7910b19 0x1e2c2c6476b8f1e 0x1c163d587048b1b) (w 0x1e7238fc7ab0e3d 0x1eac37b476d8f56 0x1cf63d5873c8def 0x16323a1c7ab0e85))) (q (q (w 0x1eb438a458d8f56 0x1de63d687788e2b 0x1bc23c5c7ad0f29 0x1eb439546f18f5a) (w 0x1cfe3d6873e8e57 0x1c5a3a2c7ad0e89 0x1ea439147178f52 0x1d7e3d4875e8e47)) (q (w 0x1d92396c7a90e59 0x1e8c38c47658f52 0x3e3d1800e8e33 0x1d1a10ac7a30429) (w 0x1e1c3b947478f46 0x1df63c3877c8ee7 0x1be23c2c7870f09 0x1e1c3b146f98f0e)))) (q (q (q (w 0x1d663ad87588ec7 0x1ca238ec75b0e39 0x1d6c3a747298eb6 0x1c463ad87108e9f) (w 0x60239dc75b0e75 0x218401141818eb6 0x10b621680228eb7 0x8a1e1c3c30045)) (q (w 0x1f6c01143bf877e 0x1e3642f80228f0f 0x8a1dac3b50045 0xf1401143c18782) (w 0x109e2138022878b 0x8a219c4330045 0x2154011478f9012 0x1e5641b80228f23))) (q (q (w 0x8a3cec8690045 0x213401147a390da 0x1eae42c80228f53 0x8a3d6c8510045) (w 0x1ee401147db9042 0x8601084368047 0x10da3dcc7df086d 0x7421b4017802e)) (q (w 0x10de3fa87b8803b 0x16423adc7f50eb5 0x5ec3c345918316 0x1e363f9878c8f0f) (w 0xf121dac7dd0769 0xbe431f43c58316 0x1da60c187688c7f 0x16323b5c1830ed5)))))))) (q (q (q (q (q (q (q (w 0x60c3b2458d8306 0x1e3e3e7878e8ecb 0x1e523c8c7eb0f21 0x1ff43ce47958fae) (w 0x1e8e40087a28f3b 0x1eaa3d4c7e30f51 0x1f9c3d647ab8fde 0x1ee63e987da8f5b)) (q (w 0xbba011c7b10045 0xe9458247b193d2 0x1f6e33a82c2874b 0x16ba3efc1951469) (w 0x202636187f58c2e 0xafa410c1950b49 0x21360ca8837922a 0x214615182a112b1))) (q (q (w 0x215616282c10326 0x5c00e802110c9 0x7242e94859914a 0x188c24c866090bf) (w 0x21a61c182ea90c3 0x181c11584430e11 0x20a2436c5a10b46 0xf9c37948c787ca)) (q (w 0x27a626584cf095a 0xb4a51ac3cd112d 0x2c161548af1834e 0xf0a58bc5e7112d) (w 0x209a58cc92f038e 0x179c44a4b1b8bce 0x19042fb88ce963b 0x2c860e485d0963f)))) (q (q (q (w 0x17f42c78b238c82 0xe941be83b0964b 0xdd41d8437d9606 0x2aa45818283074b) (w 0xdf61be83ac964f 0x2ca60838af905d9 0x1a5c2eb86370db5 0xfc1674b2b8cf6)) (q (w 0x88c10d82ab165b 0xecc1d68a7104b2 0x2c5409e421b9576 0x255a598c2d7165f) (w 0x168a599c4a9094e 0x37433982d7031a 0xb0259ac4c10976 0x8e448c4b37926a))) (q (q (w 0x256248cc6cf0d96 0x1b9a4acc1bb037a 0xd3410d4b398d46 0xfc11f81b68437) (w 0x1b2c33f82cf05a2 0x6e40ee4b3b8d9e 0x88a59fc18d167b 0x4e2147c28f0506)) (q (w 0x14bc4954b418a4e 0x1b5636a86789257 0x2aba063c0c70231 0xa3c35381198556) (w 0x5f40ee4b43875e 0x12bc4b54b4582fe 0x36a4b5c6a50aaa 0x46c15684b101fa))))) (q (q (q (q (w 0x3c38340db81da 0x38402782ad81f2 0x45c08a81e101ce 0x4144da4b45968a) (w 0x2d2615482f3168f 0x12fa5a5c5950cf1 0x56c4f24b4d81ba 0x13460ad84d093cb)) (q (w 0x15b25a7c50b0975 0x4425a8c50b0a5e 0x2ce25a9c1dd154e 0x14244934b558aba) (w 0xda4107836a96af 0xdae2cc867886d3 0xb525acc2f313bd 0x2d7606e8b5b831a))) (q (q (w 0x12fc2d18b5f8552 0xeec1db83bd10a6 0x2d8e35386ca96c3 0x2d9619d82150e99) (w 0xb440c680dd16a5 0x2d4e15482f313be 0x21625b3c1670f6d 0x1e525b4c55b0aaa)) (q (w 0x2dae00b801d0042 0x10425b6c087017d 0x2dc603d8b6f879a 0x22b400b801d0f45) (w 0x2dd628484bc96e7 0xea25bbc37f075d 0x23405b4b7985e6 0xbcc1754b7b8136)))) (q (q (q (w 0x2dfe5a4883c96fb 0x2de2268c2f309a1 0x22c05f4b8186ee 0x60c2d087e88117) (w 0x144c2b84b8382fa 0x183435e88a6970b 0x1d2419b4b878c0e 0x2e2e0d682449713)) (q (w 0x14fa5c6c60d0d75 0x1b6a5c7c6bf0d36 0x1d8c29f87330612 0x2e4e34e86be9723) (w 0x2e5607e810310c9 0x2e5e125824d0db5 0x2e661dd83b70975 0x2e6e125824d0dbd))) (q (q (w 0x2e7636d86370ccd 0x2e7e30686090db5 0x45a5d0c1691701 0xaa45ad4ba381ba) (w 0x2e9615482d496b7 0x4545d3c04f03bd 0x5a45bb4ba980d6 0x187c3c587389757)) (q (w 0x8ac21f8bad84fa 0x128c08284de975f 0x267c4ea84bb07be 0x5842b084eb1692) (w 0x1d0c3c9861e9763 0x181c115843f1767 0x2ede2538966976b 0x15b42308b99176a)))))) (q (q (q (q (q (w 0xf344be4bb58ae2 0x2ec65d88bb51773 0x103a5d9c6071765 0x8ac5d94bb587be) (w 0x2ef60c681de9777 0x2efe13e86f70e6d 0x187a5e0c7430edd 0xbcc1684bc38456)) (q (w 0xe2c59c4bc58552 0x2f260178116978f 0x287633c818d1439 0x3e4305870b0845) (w 0x1682385cba90b42 0x1cb43974bcb8c16 0x1b6a5e7c30f179b 0xd245864bd18c7a))) (q (q (w 0x2f4e17983790756 0x186413e873b0845 0x1aec5cb82290c0e 0x1a644a0852f0a6a) (w 0xddc1a58b7897ab 0x2f5e2b38b7096f3 0xef45df830b0cf1 0x8a41dd87d910b6)) (q (w 0x1a644a08bd5172e 0x2e363038b8c97ab 0x454003800b01f1 0x2f54195807b0e12) (w 0x1c1c4a08229172e 0x15c42308b8d0e8e 0x1a6435d86190a5e 0x165c2df863c8017)))) (q (q (q (w 0x2ea402780511722 0x45407080f9000e 0x2e5c0058075022e 0x1d1c38389410452) (w 0x14bc5cc87630f4a 0x118434c86bb0c32 0x19e2003cb8d0ae2 0x77a005c63d0b16)) (q (w 0x1b0a383c17f02fa 0x2f5630d8b918452 0x11845c68bb70a7d 0x25f25dbcb990ae2) (w 0x2edc5ecc61907a6 0x2f6e03d8706976f 0x2dda5eec32b1725 0x165c33c4b7782da))) (q (q (w 0x2f5c0038bb697bf 0x2d243ea40079762 0x22f45cd8309177e 0x15744244bb79282) (w 0x41425184dc97af 0x212427584bb0aba 0x56c2b08b79079a 0x57c5db826b02c2)) (q (w 0x2f54003856d02c2 0x16fa003cbb1171a 0x92456e4b7980a2 0x39c08b4bb1849a) (w 0x162c2d04bb780e2 0x24f454082d697ab 0x11a42dd4be185e6 0x2f225f2c46517c7))))) (q (q (q (q (w 0xd345e24bc980e2 0x2fa601f81b697cf 0x1b9a5bcc04f16f1 0x1a8c1c58beb8aba) (w 0x2fbe423884917db 0x8361068baf1705 0x167a5f8c6410cd1 0x1ec0ef4bf38b16)) (q (w 0xb525fbc1c117eb 0x211c3eb884312b6 0x277a5f0c2a917c2 0x21045fcc2f3069a) (w 0x3745f04bfb914e 0x2f8608a811701e6 0x19245fec3891475 0x1ce4288874497ff))) (q (q (w 0x2fec5f0824704fa 0x30060c6822703b6 0x824601c4451765 0x1692602c86d0b42) (w 0x1bca603c441088a 0x1b6a604c76701c2 0x9f431e820906ca 0x1d5439d87a5172e)) (q (w 0x1d1c21187630cda 0x2eec5ea85a10c16 0x13bc2b28c01180e 0x111c4ba473b8a6a) (w 0x2fec156804d0162 0x136061818d032e 0x1346038bbb0e15 0x45408b87070186)))) (q (q (q (w 0x14d439d807504ea 0x1362b2856309de 0x119c02a80e10dd9 0x19e42c5863d08d6) (w 0x1563b68113096e 0x73457c808d0445 0x36c5d280ef0f2a 0x211c42187b706b2)) (q (w 0x22e417882f3030e 0xd7c187805501e6 0xc1c35086dd0db2 0x2fec13e8bbf0e6e) (w 0x89c0ed81d7032e 0xaa4135818d02fa 0x8ac5d640559736 0x111e08282f08163))) (q (q (w 0x6e45fa446b8552 0x19b436e835f08d6 0x15460380b10b42 0x1565cd815b02be) (w 0x1b645e784630015 0x30c3b684b70dba 0x45408b87370d42 0x76c5fd827d177e)) (q (w 0x2e6c15a818d044e 0x1e9c3948bf68017 0x19b436c84630c7a 0x2c5d48bd50b42) (w 0x15bc5cd8baf041a 0x2c61ac8ba48017 0x2f8412f82f3108e 0x45c06e811501e6))))))) (q (q (q (q (q (q (w 0x19b4602420d80ea 0xbc41af892b0dba 0x8340c681df0372 0x122408a870701e6) (w 0x1542b7800b00ea 0x1c154804d1736 0x13631488e28017 0xb5402ac67f0d95)) (q (w 0x1e4c38280f8841b 0x167c1a6892684fb 0xedc1de8867106a 0x2e00385090016) (w 0x103a235c4451775 0x45c06182ad00a2 0x5840ed8197022a 0x1e7c5e844898ac6))) (q (q (w 0x182c384874506c2 0x301c2d08bd50cda 0x14d42358b830912 0x9cc136800709de) (w 0x1cd43cd44898016 0x1b62382c6071786 0x1c22383c60d0c12 0xe741b0850b090a)) (q (w 0x45c06e8ba5064e 0x9b40c6817d03b6 0x5842b7843d04e6 0xd84495470b8e0e) (w 0x278a235c70508d6 0x11ac2d08bd50cda 0x1c142d0446b8e0e 0x1b7c36c83610cda)))) (q (q (q (w 0x2f6c21e846b08c6 0x1c244856f0e16 0x2c139826d02c2 0xd8435086dc88d7) (w 0x2f0c13e81148913 0x10542d1859f03b6 0x2400683b7077a 0x2e005816108d6)) (q (w 0xbcc13ec34b05ad 0x11ae5a48bee882b 0x1ba2385c4450b3d 0x2c235473b8c82) (w 0x1db61ac82d488d7 0x8324bac58b16f1 0x12e44ea420d86b2 0x65c06182ad00a2))) (q (q (w 0x5840ed8115022e 0x7025d6c46b000e 0x1e6c3908bc317aa 0x45c06186fd0de2) (w 0xc9c1ce4baf83be 0x2ea403d8bae9777 0x5841368a45180e 0x1e4c38f81c0975f)) (q (w 0x16942d18bc30b16 0x2ebc0388bc903be 0x1c5d68ba9180e 0x11ae235826d02c2) (w 0x1c7e35186170d8d 0x1fee3fd87ff1706 0x219c435871f0b3d 0x1fec23583b7077a))))) (q (q (q (q (w 0x2e00385090016 0x1b62235c07b081d 0x1c7e29a856f08c6 0x1af23fdc6071795) (w 0xe723ffc61b0452 0x1acc5ef4b8386c2 0x280e50186bc975b 0xefa5bec2a916f9)) (q (w 0x1ae42d24baf8086 0x186c4b087fe9793 0x1c289800a8fff 0x2ea45ae8116800f) (w 0x38452b400b80d6 0x2edc42987e9055a 0x22541ac800b148a 0x12dc33c49618552))) (q (q (w 0x1b3c0268b4296bb 0x57c41e87bf06b2 0x22544b0815b02c2 0x22443f585090a26) (w 0x32c25e404d800e 0x6845d4496181c2 0x1ccc39786f90e2e 0xab41ac800a9687)) (q (w 0x25845a18bdd112a 0x214c3f4888f056a 0x29141548161176e 0x2dfc0b0827304da) (w 0x8400e879092c3 0x1344b04b43802e 0x8ac5c84007800e 0x258632086ea809b)))) (q (q (q (w 0x2d125c8c0dd14ad 0xe8c1938b6100f6 0x6e40f04b45800e 0xd343fe8a8096c3) (w 0x45c5af81e29503 0x211c1ac8b5f80f6 0x2d4a5d4c513000e 0x2d140038ba90696)) (q (w 0x2cbe5978ba4968b 0x2dc25a9c35f0db9 0x2eba5a2cb450ad2 0x210c5b54ba9830a) (w 0x10ec21f897c96d7 0x26604c80ae975f 0x12ec303804f1665 0x25f408a81e11732))) (q (q (w 0x39c2088baf090a 0xf340f1817d022e 0x2be5a2800700f6 0x2ebc242805312ad) (w 0x2dc420684a70952 0xf3403d81e10976 0x210403d81e3032e 0x2f2e0b088350faa)) (q (w 0x2f2a5e8c29b0f95 0x2d1400380af1692 0x181c305859e815f 0x2f2e35086da968b) (w 0x23f25efc64712a5 0x2fde1ab8be18c52 0x2fee05084970175 0x125c32183f10901)))))) (q (q (q (q (q (w 0x2d7a600c55b0142 0x1c0b083a3064e 0xeba003c0af107a 0xdfc0b48b0d0522) (w 0x1d8c3cc861c96bf 0x18f2605c233180b 0x18a41224c0d8f4e 0x30464718c0f811a)) (q (w 0x2bc003838f16fd 0x2be30b866a800f 0x1a5bfc6a7155d 0x1a6c35f40078bda) (w 0x103402882ac9827 0x45c0618bb7079a 0x1f842f4807b022a 0x305600388711096))) (q (q (w 0x1cca5c1c32b1705 0x1c2260bc26d04e6 0xe8c1d0833306c6 0x306e1b183a09833) (w 0x307632281cf0ba1 0x2c3260fc35911cd 0x2f4e1bc8bd30522 0x8400b801d0f51)) (q (w 0x29c45f44c2190ee 0x2fa65f38bf91742 0x1eec14d834b09a1 0x30540b0883902be) (w 0x1d541b64007800e 0x18ac1498b8a89a3 0x219442c8223010e 0x26c04f80a1023a)))) (q (q (q (w 0x59c276815702a6 0x14fc06d81050716 0x218c45288a30ff2 0x118429588b110f2) (w 0x122c24787c70ae2 0x2e3a5c5c0070ae2 0xc9c43188a30916 0x1c5c5857108c2)) (q (w 0x122c2b84b8b8ada 0x9b41398709171f 0x2f7443188a30fee 0x306260ac52f0a6a) (w 0x14bc60a85710916 0x218c45187f70a6a 0x3bc0994c1597ba 0x2e2c60a856c9833))) (q (q (w 0x2e2e00388450a26 0x1baa60ac07b0821 0xe0c3734c238cf6 0x2dc2612c6a317ee) (w 0x158c4498b718bd6 0x137425184ba984f 0x30ae2758c29879a 0x15842958105184e)) (q (w 0x309e00388791126 0x3022616c1b903bd 0x12140058117176e 0x1444285856f06b2) (w 0x22bc43188a30fee 0xaa403d88930bd6 0x30be24487088017 0x15b2618c4a70975))))) (q (q (q (q (w 0x1c5c58c270016 0x2e2e35386cc8017 0x2bda613c3731619 0x2bde148828506e6) (w 0x168a619c3d10819 0x2d2443c4c358b16 0x1aea005c0070016 0x5b41d74c37887e)) (q (w 0xf7c2704c398536 0x173c13182229877 0x18a433d86a70ba6 0x2ea61ec6cf0d96) (w 0x112c05d4c3f810e 0x4f427f81430a52 0x2e5407780870266 0x158435885131856))) (q (q (w 0x21625cac34b1126 0x22bc4b58c2b923e 0xa6c1a58c01172a 0x22bc60883ae9803) (w 0x227461a818d172a 0xd2c45287f91802 0x224c1e685eb0536 0x51c60c8082972b)) (q (w 0x127405d80bf0136 0x7545ca8b69011e 0x21143e3829b0696 0x2c0ad816102be) (w 0x1b22003c00710f2 0x2e8c4bf400b8d4e 0x2eec1684b69820a 0x17525cac11701ba)))) (q (q (q (w 0x18a43644ba38c8a 0x2e52600c22312b6 0x288c1af82a905ee 0xf1c2064b95820a) (w 0x1c03d8b949823 0x210c17b8b68972b 0x1c03d8b950fae 0x1b8c33d85d096d3)) (q (w 0x173a5cac5f50c82 0x4ec60cc6e30cf6 0x2e562fa8b950c82 0x1d8a620c38d1619) (w 0x1d9a621c5350a5e 0x15ba622c5350a5e 0x129c5a74c47890a 0x2e3e2888b8e969f))) (q (q (w 0x2dce456802116e5 0x15b2624c1d70b45 0xd6448f4c4b8a26 0x313e08288f6989b) (w 0x2e2628c4770dd5 0x2da20a0c1490282 0xa141114b699692 0x6141674c538522)) (q (w 0x2fdc1b94c558312 0x316633f82d298af 0x316e07983df09c5 0x317627186810ba5) (w 0x4144bf80dd1395 0x282a62fc8430fae 0x211a630cb35064e 0x244c28485131676))))))))) (q (q (q (q (q (q (q (q (w 0xbdc082825f18be 0x317e0b0883d03aa 0x1f12631c29b0765 0xecc54f8c658536) (w 0x57c0ad834b18aa 0x1c5b48c5f0602 0x317e14380ba96d3 0x2a5a2c8c6130b21)) (q (w 0xb4226bc4d7127a 0x12c41e14b2d965a 0x31a634c86d898cf 0x18d2635c2a9189d) (w 0x27c05d4c6d8c8e 0xe1c5564c6f850e 0x31ce273869098e3 0x1c2b08c7585ee))) (q (q (w 0x1174610400796d2 0x102c232856e96d3 0x31e638e819c98ef 0x45263bc48518ed) (w 0xccc1d14c7b80da 0x31fe5d883a098fb 0xf2e1e586190b3d 0x3206205806d054d)) (q (w 0x1042641c3e30815 0x2f942b74c819902 0x18641e988c2990b 0x118c22f85ba9187) (w 0x2b72642cc85190f 0x1f456a4c8987de 0x9de13b83a295ab 0x22e2645c1c305d1)))) (q (q (q (w 0x154c26d4a399472 0x323e118819c991b 0x1302591c5f71645 0x16f2648c3d701ce) (w 0x1a5c33686eb0c6e 0xfe42e84c938d7e 0x1af21fcc6d10b9e 0x11dc1fd4c958662)) (q (w 0x290a2e2c5c5192f 0x1366031847509b2 0x295264cc31f0d5d 0x9940534a5582be) (w 0x10bc2a2815302a2 0x327629586dc9937 0x1b1a64fc4b50d0d 0xde41be4ca18c42))) (q (q (w 0x29ce5398a9e86fb 0x16c257bc64115ed 0x5c3c74ca38c46 0x329e30b859e994b) (w 0x196c47e4ca98b16 0x28ec3248b030756 0x32b628988189957 0x137c26e847507f5)) (q (w 0x8400e8ca4995f 0x32ce2f088109963 0x2fa562cac50b59 0x2a3c45a4cb5811a) (w 0x3cc17781b9151f 0x178445e88cb06be 0x6bc2d54cb787ca 0x6dc16b4cb98c4a))))) (q (q (q (q (w 0x173c09d85d09977 0x32f62c785aa8277 0x16a265fc4a51169 0x2da660c5f10b1e) (w 0x2b62661c09f04ae 0x4043c74ad984ce 0x3b43c74cc581f6 0x281e0dc8a06998f)) (q (w 0x2c061548b011445 0xbba664c06103a5 0xa3c4de4ccb8372 0x163c09d433f867e) (w 0x8c45d94ccd8be2 0x3d407b86fc999f 0x33463b3842313d2 0x674669c7170ecd))) (q (q (w 0x88619f822099ab 0xeb4374825d1505 0xcfe4de816906fe 0x1ba43738ad91365) (w 0xf342d14cd78706 0x336e2c585dd19b3 0x246a66ec16902ad 0x95c0e94cdf86de)) (q (w 0x337e66f89de99c3 0x338e177805d02ad 0x27d2593c179164d 0x3bc56b49f586aa) (w 0x339e4bd84be99cb 0x15b2663c0ef198d 0x33ae2868ce98a5a 0x33b6199804d0745)))) (q (q (q (w 0x1bc428b83d50981 0x13cc25e43d58e8a 0x42c2664cef89de 0xedc1dd83b91252) (w 0x213c0bb8a9a99e3 0xbcc42e87dd0a26 0x219c1db83bb0976 0x33d607484be99e7)) (q (w 0x207a67bc3b70776 0x2aaa679ccf719e6 0xeec1798cf3069a 0x2aae67b881f076e) (w 0xecc1d6831d1235 0x33e62c7868699e7 0x2e6267dc6990cf1 0x19243744cfd8a26))) (q (q (w 0x34061a986ca99ff 0xb52681c49f0b05 0x2940ab4d058366 0xeec1dc894a9a0f) (w 0xeec1dc84cc9a13 0x191c2a686e89a17 0x161423981569a1b 0x343e2f6840c88e7)) (q (w 0x6d2688c3b70772 0xd4c3674d13847e 0x33ce67982d69a2b 0x345e0d482ff05ad) (w 0x201c68cc07b1a21 0x341e2a78d069a37 0x1ba268ec5510dd1 0x1b2268fc6470abe)))))) (q (q (q (q (q (w 0x348631786a306a2 0x137a691c077022d 0x213a692c4dd08ea 0x9e41d04d099a12) (w 0x34a62fa868c9a4f 0x160a695c5f10d19 0x17ec3464d2d82ee 0x136c03184dc9a5f)) (q (w 0x40c1f984e09a63 0x34d648f83da9a67 0x16b269bc4e50d19 0x12642c34d3987b6) (w 0x34f60b585809a77 0x16aa1fcc64107f1 0x19f43654d3f858e 0x350e33e8d309a83))) (q (q (w 0x35161fb81cb1591 0x19826a3c34b1a2d 0x1d408b4d4984ba 0x2e310800a9a97) (w 0x16b26a6c2590ccd 0x15044984d4f8b1e 0xedc1dc840c9aa3 0x11bc23886e89aa7)) (q (w 0xef41dd8cfa9aab 0x355e0b5858499f7 0x141a6acc4af1a61 0xcc415f45078a3a) (w 0x357628989929ab7 0x12746afc08f017d 0x358e1ac89089ac3 0x11c633584710cc5)))) (q (q (q (w 0x198a6b2c18d0b61 0x7543014d678c96 0x35ae28984ba9ad3 0xef41db85db0b3d) (w 0x26e625789b89adb 0x16a26b7c4af09b9 0x16c2689c5ad1a26 0x1a8c6504d718c4a)) (q (w 0x35d612983ee9ae7 0xbb26bbcb5305dd 0x14243664d798392 0x35f622486649af7) (w 0x2f7a6bfc5490dc5 0x8f40da4d818a9a 0x17c0b581569b07 0x361e31285aa9b0b))) (q (q (w 0x72413585f703fd 0x2c7e58f82f09b13 0x2f3c1ce830b1799 0x1f66006885b0fb2) (w 0xb425e6c38b05e1 0x6a44b24bcf85ea 0x346e68d8d8b85ea 0xeec1db84bf01ba)) (q (w 0x10326c6ccf7103e 0x219c5d687d9021e 0x8c40c682530162 0x2bbc6b685a30b76) (w 0xee46c688530bb6 0x2e6467b881f077a 0xeec1db84bf01ba 0x43c6c483a28fb3))))) (q (q (q (q (w 0x34646a9880700d2 0x63405888670d72 0x207c1de85a30b3e 0x12fc06e8b9919ee) (w 0x1f6442b83bb076e 0x346c42947d98bce 0x207c25f80dd0fb2 0x1f661db83bb19ee)) (q (w 0x1f663ec8aab1069 0x31b268dc3310739 0x462636c4250926 0x26cc1a18119870a) (w 0x362614982870446 0x138426e83f718cd 0x148c047813498cf 0x241e13f89069b1b))) (q (q (w 0x25c432282810cc5 0x13bc2114d8f8d9e 0x19042ea4d91888a 0x365602181b49b27) (w 0x16ac6cbc5a90476 0x188448486c70cf6 0x16fc12981be9b33 0x163c42f4d9b8b76)) (q (w 0x103c086856e9b3b 0x88c4b88b8a9b3f 0x38c07586fc9717 0x1a8c1c68bea9b43) (w 0x368e2898a0a97d7 0x3542530c0cd14c1 0x28ea6a8c51b095e 0xc5c1114da58706)))) (q (q (q (w 0x369e36586c70482 0x3232428c8510581 0xcd435f4c8d895e 0x36762f98d9c9b53) (w 0xcd415f82310d85 0x26561e689949b57 0x1e1a6d6c533117d 0x36be4d782d1019a)) (q (w 0x2bea6d8c1010f0d 0x88c3c38591063e 0x5ec0d181c70392 0x1e1a57dc2a90fe2) (w 0x3340808db381de 0x36de5ed87cc9b6b 0x16fa6dcc5d90bf2 0x1f846dc87ed07ca))) (q (q (w 0x5fc5328a6d0bb2 0x29120bfc2f70306 0x3cc0bf87e502c2 0xba41af839c8fc3) (w 0x1fb619382f70552 0x1e1c482859105b1 0x1fb403081c30392 0x1f843e68d8b034e)) (q (w 0x5fc3f2816102f6 0xbdc6da89f705a2 0xd2c3ea417f8552 0xaa40308daf02fe) (w 0xddc17442d985ee 0x1f5417b82a905b2 0x5ec1a1417f82fe 0xbdc12f82d98fe2))))))) (q (q (q (q (q (q (w 0x8f457c47e182fe 0x3b4111891b0f0e 0x56c0ae87af0702 0x1f320bdc7f102f6) (w 0x2bea0f4c1e91722 0x7a434747878352 0x26bc16782ed02f6 0x97c15487e105a2)) (q (w 0x5ee0bf8a2305ee 0x337c1d9815b14ad 0x1e1c3e6817b0faa 0x26bc16882cf01ba) (w 0x288c12f82ed0fc2 0xbdc15487f102fe 0x5fe284894082f7 0x17645ed85fd0f99))) (q (q (w 0x7a466c87e883d3 0x5f62ec818302fa 0xbb20c1c1071215 0x3b46d941e9820a) (w 0xbd415482ed038e 0x69c01982008f0f 0xbd40be82e71b62 0x1846d9417d819a)) (q (w 0x1e1c066817d05d2 0xbba0bec2f50552 0x1ebe0e18787870e 0xe1c17780fb1b61) (w 0xb4c0d382d90386 0x5f417a82a905a2 0xb660e78a9282fb 0x12ea3eac10509c5)))) (q (q (q (w 0x17b43e647e19af6 0x5ee0bd87f702fa 0x5ee0bd817d1b6d 0x28920bec62711f9) (w 0x190451d47cd835e 0x1fa6221840a8fcb 0xf6a3f6c6010d1d 0x19f427147f188a2)) (q (w 0x19f426e47f78dd6 0x1a6429986d8920b 0x2a4e28988d89217 0x318257dc61d0d79) (w 0x2e8a5c8c3cd0bce 0x56c5184ba3838a 0x2f6e23b8a429463 0x36be42f8cdf8ba2))) (q (q (w 0x16c26d8c3271755 0xbf43494db38356 0x5ec51787d08d27 0x1f4628984bc82f7) (w 0x249a517c5091465 0x14943654a33864e 0x36de3248b029b6b 0x19e26dcc46f0b0d)) (q (w 0x14cc4cd4dbb8d3e 0x36f61c381569337 0xabc557409d813a 0x37060b083a29b7f) (w 0x251a1fcc5f507f1 0xc9c5ab4dc38a26 0x371e02183da9b8b 0x372631384990cd5))))) (q (q (q (q (w 0x1daa6e5c353123d 0xef43b2476b877a 0x1da61de87688ecb 0x2c022c6c3bd0b19) (w 0xbd45824b0185ee 0x2bbe2ed8aee9b9b 0x25d26e7c5db15b9 0xa6c5bb4dd18bb6)) (q (w 0x36360ba8d8c96ef 0x2e8a6c8c6071b21 0x176c5ea4ba38bee 0x230e28b88c29ba7) (w 0x2a6a636c43118d9 0x5746934a9b85e6 0x1ffe11387fe9bab 0x2f626c7c5f71b1d))) (q (q (w 0x10f45d74bd98a2e 0x36662fd8d98975f 0x108a6ebc1a317f1 0x25ca6ecc50b0a22) (w 0x14946b149738b16 0x32ce2f68cb29ac7 0x21344b38dc51041 0x66c1614dc58bce)) (q (w 0x377625289669bb7 0x377e0de806b03bd 0x19aa6f0c2fd0d1d 0x2dd43634de38526) (w 0x1a9428f89169bcb 0x267c65486ce9bcf 0x283a654c83d0bd6 0x20fc61e85d108da)))) (q (q (q (w 0x242442187d71952 0x283e18188050c96 0x283c2fa8ca9107d 0x283e4848303100a) (w 0x88c50787ed1675 0x19ec33e86a70c52 0x1f5c48b89090d9e 0x2cd23f6c3591086)) (q (w 0x17642fd883d133e 0x1a1a48bca6506b2 0xbdc48b4a0f8b22 0x379c5b587ed0a12) (w 0x114436747ed989a 0x2cd617b8690922f 0x371a61ec07b0225 0x36846ec4c4d889e))) (q (q (w 0x32a60bd8967097e 0xf9425680f50999 0x37a63008de0895b 0x16ea6f5c4e90b01) (w 0x37be2c58ded87ca 0x1a1a5a1c8911685 0xd5c3674df18d46 0xfac4ab4df38c52)) (q (w 0x5ec45f84c901ea 0x1d143c0853c92af 0x37de43588ab1beb 0x12ea6fcc4af09c5) (w 0x6826fdc51713ce 0x8c430f4dfd844e 0x187e33985a30b3e 0x7400b80210045)))))) (q (q (q (q (q (w 0x36e42c04dff8f8a 0x380629286cc9b73 0x160a701c54909c5 0xbba702c4990a46) (w 0x2a12703c37705f2 0x7245584e0986fe 0xaa45e74e0b85f2 0x383619986be979f)) (q (w 0x138213bc15d04ed 0x1b62707c06100ca 0x15fa708c69f0a6e 0x14e43844e1396ea) (w 0x102a70ac17b0a6e 0xa844644e178bce 0x126c24a80169c33 0x15bc21e856c9c37))) (q (q (w 0x278e0bd89e29c3b 0x2152546c17b1519 0x5ec4ac485582f6 0x21b60bd886c92b3) (w 0x3a376c17b0dd9 0x5ec378400f82f6 0x2cce0bd8b328de3 0x1bca37ec17b0df9)) (q (w 0x5ec37c46f382f6 0x1cce0bd87328df3 0x1cba39ac17b0e69 0x5ec37b472f82f6) (w 0x1cae0bd872a8def 0x27a210ac17b0429 0x5ec15649e982f6 0x30be0bd8c2e855b)))) (q (q (q (w 0x305a384c17b0e11 0x5ec5df4c1782f6 0x2d960bd8b64977f 0x1c12604c17b1811) (w 0x5ec1ea470582f6 0x33460bd8cd087ab 0x3682428c17b10a1 0x17fc349417b82f6)) (q (w 0x387e37c87329b43 0x163c0e485f30ba1 0x388e32a86649c43 0x1a9c17681c30445) (w 0x8d43324e258cfe 0x1c8c0df4e27847e 0x162c66c4e298e5e 0x5c00e87ac9c57))) (q (q (w 0x108a716c8850042 0xf842054e2f8dfa 0x3fc26e4e31890a 0x113c48b4e338962) (w 0x38d60ca82c2922f 0x7f26dbcdb71475 0x1b1a71bc203006a 0x90409e4e398cfe)) (q (w 0x8e41d742438486 0x6c42d842398482 0x14e41f084c89c77 0x134610a84d09c7b) (w 0x1d9a71fc2f513bd 0x18f2720c5310a5a 0x70c4c54e43849a 0xbf417782eb1317))))) (q (q (q (q (w 0xbbc4c588689c8b 0x262e1c186ea90d3 0x265a723c3c91c5d 0x20524cbc2c30cea) (w 0x18543644e49852e 0x371c2d54e4b8c1e 0x184c307842b0b52 0x393e2f68e489c9b)) (q (w 0x78a728c05b1485 0x17bc2e84e5380f2 0x395e0ca81e29cab 0x18442e880650b9d) (w 0x178c7244e598c26 0x319603a8c649c93 0x2a1a72dc5fb1c99 0x183c0f18411031a))) (q (q (w 0x4146104a878c26 0xf1c177840d07ca 0x7840c681b90b5e 0x10d4218842b03c6) (w 0x9ac03c86130c1e 0xa6c6ff881506ee 0x392421584350862 0x20b272ece5b114a)) (q (w 0x2ccc5e284bf01d2 0x121c24681e1037a 0x1e40128041150e 0x217430283c707b6) (w 0x10d42188dff102a 0x63472940798856 0x184c30780790b5e 0x10d42188dff102a)))) (q (q (q (w 0x9ac72e83a70856 0x396c4528e490536 0x1236074811280f3 0x1b9203cc0791121) (w 0x37fe30a861106ee 0x2052724cc6503c5 0xbcc4164c6598ca 0x31940f18e53832a)) (q (w 0x1e440a85df04d6 0xba466482ea9cb7 0x177c1358e489993 0xb3a724c81500f2) (w 0x3924154818d0696 0x9ac63281e29c93 0x205403c81950bbe 0xa5c72d8e49105a))) (q (q (w 0x1a5617d869480f3 0x6e40ca89ef05d1 0x226a632c1e103c6 0x1a52724c0790bea) (w 0x4ec521888509ca 0x184472485cf1cb2 0x1e444d86130862 0x1dc14a87c48d2b)) (q (w 0x393c235840f102a 0x173a34ac695114a 0x184403c889b0c26 0x183c4e786949c93) (w 0x205234ac3df0c22 0x6e40e48e4f93d6 0x1a547244e598ba2 0x184c3088e588d2b)))))))) (q (q (q (q (q (q (q (w 0x39660b881569c93 0x30320f6c1ed1c9d 0xf7c5154e5b8e6a 0x394c6324e5d85e2) (w 0x17bc5a1807b03c6 0x226c1bb826b102a 0x10ac218843500f2 0x1e614b86950bb2)) (q (w 0x392a21ac04107b5 0x1a56454821f1502 0x31962d58d950b51 0x4ec442849f0cc1) (w 0x394e309860f0c22 0x184c30a84a30d0d 0x9ac2f68e489cbf 0xa7472988a5102a))) (q (q (w 0x392610f821d00f2 0x224440a83df13b1 0x27aa4ecce490bde 0x27642eb8e538372) (w 0x205413586130c22 0x1f124ecce490bb2 0x1b1a724c1630532 0x2c82730c60f0c2a)) (q (w 0xe82590c6130c22 0x38044544e6382c2 0x290a732c82d0662 0x24bc26e4e6789ca) (w 0x27642fb8b209cd3 0x210c724888493b3 0x5743e24b2180f2 0xe8c03c88430532)))) (q (q (q (w 0x1e4421826b1c93 0x2214284899a9cd7 0xcc44548e010d9a 0x3806193860f0c2a) (w 0xba2517ca2f0d99 0x6340f982bf053e 0x183c1cd835f0b56 0x1e4421826b0c26)) (q (w 0xf1c28489f083e7 0xcc445485a90d9a 0x183c30a81f3064e 0x7ce03c88430c26) (w 0xaf426085090d9d 0x162c2ed860f0b46 0x22a419389d91136 0x39b603c88430662))) (q (q (w 0x39b2737c5250d9d 0x7ce0f98891079a 0x1f14271809b07f5 0xbc40ab815d0d0a) (w 0x58444281050a96 0xe6c1d1835f02b6 0x2764135843103e6 0x3922738c0791086)) (q (w 0x1e4421826b1c02 0x380437288ac9c03 0x3806308861506be 0xc9c1988e6f1151) (w 0x183c700839b1c93 0x380603c884304d6 0x380444281f31b81 0x210c1358e7110ee))))) (q (q (q (q (w 0x69c3ad41f380f2 0x380615482e88eb7 0x397c738c0f31571 0x226c17a82a905da) (w 0x672739c87713b2 0x39cc4164e75805a 0x8cc2d04e7383e6 0x1d6c1004e77845a)) (q (w 0x3fc17a82a90306 0x20b417a82a905da 0x7a23adce7303e6 0x39cc3ad81f70552) (w 0x35fa0f9c1f3105a 0x22920fbc6110c2a 0x398a0f9c1f31bc2 0x414177475b84d6))) (q (q (w 0xa8c4ac4d7f86be 0x2dc44484e738542 0x183c30889cf1c9a 0x13820f9c1f3102a) (w 0xaa418249cf820a 0x25ca73dc2ef1cf3 0x3cc1784973879a 0x2a3a73fc35f1cfb)) (q (w 0x18544d64a8f87ca 0x1c5c39749ad8c22 0x143c35d4e81833a 0xe2c5424e838d36) (w 0x18441af8d1c9d0b 0x3a1e65f88769a3b 0xbdc416807b1cad 0x224440a85d904d6)))) (q (q (q (w 0x3772744c1f30bf6 0x3a1c295816f14de 0x224432f829d0986 0x87c03c821d0bf6) (w 0x8764ec889b03e6 0xd7c29988c51295 0x26b445683e505de 0x14cc51589d91136)) (q (w 0x226c4d688ad07ca 0x3a2410e888513b2 0x1ec377882c843b 0x17ec40a8161000e) (w 0x1e4421821d03e6 0x17641358e56843f 0x205403d85fb1122 0x2cd4416465f83e6))) (q (q (w 0x87c44284e50cbe 0x138a10ec21d10ee 0x87210fc105125e 0xe8210ec1f30c02) (w 0x374677465f82b6 0x37ec4168a8d05aa 0x1a64198832b1616 0x1a1425186c91152)) (q (w 0x226c42e860f0c2a 0x22b403c884313b2 0x8b40c68327135a 0x28ae03d81e2925f) (w 0x20b41548687125e 0x2ad445488bd0662 0x276430986150c06 0xc9c0f988150bb2)))))) (q (q (q (q (q (w 0x210c10e826b0736 0x24be4d688ad00f2 0x18541938331156d 0x39e41784a6f8c1e) (w 0x24bc1af8d7f020a 0x2c8210ec079043a 0x183c30a82a91cca 0x7a419380791086)) (q (w 0x7e46bf83a10736 0x210c0f9826b043a 0x37ec54641e980f2 0xccc1958b0b0a6e) (w 0x392c4548699117a 0xbc41af839b064e 0x9ac42e8e5f1ce2 0x7a443b89d91136))) (q (q (w 0x26b445680791086 0x87629588b483f3 0x1bcc36b80c31195 0x10340ec806f0b82) (w 0x1cbc2d783c707ca 0x63c1b083631122 0xe6c0c68193032a 0x20b453782bf0582)) (q (w 0x183c30288150552 0x1764135885d0c26 0x210c4ec889b03e6 0x21dc4d688ad00f2) (w 0x39ac0fc829f03d2 0x7a453789ee83d3 0x7a603c884303f2 0xfea0f9c6b916c9)))) (q (q (q (w 0x178444d41f980ca 0x39241d1492f93b2 0x1e4421826b0c1e 0x20b451c82d6935b) (w 0xe844d6832706be 0x7940f5826b0746 0x7a414c87c502ba 0x393a4d6c0791086)) (q (w 0x26b413581e90372 0x7b2497c885125e 0x17840f481b904d6 0xafa0f6c9d91136) (w 0x7b472649ad831a 0x7b4736889083db 0x24bc13583cd1b82 0x7b444880791086))) (q (q (w 0x210c0b0892e93df 0x1b344544a3980f2 0x3744e585090a26 0x2244307861505ae) (w 0x27bc416892f03da 0x7960f481e503d6 0x7941938a390745 0x79603c884304d6)) (q (w 0x27be03c81611085 0x37641f786d70ad9 0x95418487350f4e 0x6444f783a30742) (w 0x18140f2881503ba 0x2b74233826b10ba 0x210c49785db15de 0x226c0f6889100f2))))) (q (q (q (q (w 0x1e60f481b913b2 0x1e603c8de91149 0x6e413585e513d5 0x20544ec81e91136) (w 0x1a6435e407980f2 0x183c308866283cb 0x1be439341e980f2 0x143454641ed9b36)) (q (w 0x27660ca82be925f 0x2dc24f7c48308d5 0x180433388150906 0x7a403c860f0c22) (w 0x28e42fd88909473 0x129425d41e983d2 0x29be0748b369473 0x65e0cb83d10b45))) (q (q (w 0x12f255bc3270735 0x17c1fd4b218946 0x39261e684be9aff 0xf9443b4e4d81d2) (w 0x128403b81f7081e 0x120c218842b0f8a 0x1a644b18b5883ef 0x6342ce882d0d2a)) (q (w 0x175c0dc81df1386 0x1ec235841107be 0x17bc2fb8891102a 0x210c6ff88ad0c26) (w 0x199c24186630bb2 0x184e03c860f0c22 0xbe40b983770761 0x184433384310942)))) (q (q (q (w 0x1a5621580790c1e 0x18724b1c3531c95 0x1d0c3c98a870456 0x250435e850d0882) (w 0x5cc1bb83af064e 0xf8c4b188a90d32 0x1ec23585930822 0x128434a88150c06)) (q (w 0x1814218842b110a 0x7a46ff88ad10ba 0x120c33185d91086 0x1e430786110cce) (w 0x2d2443b442b9136 0x198c2ec840f07ca 0x127c3e280770906 0x1e430786110cce))) (q (q (w 0xebc19382c08863 0x56c15683770546 0x3a41e78113022e 0x103c20883e907ca) (w 0x1f1403b8431105a 0x184c44d842b093e 0x198c33385d90906 0x1e442e860f0c22)) (q (w 0x1ec5da442b9086 0x12862898b908863 0x373a309c533196d 0x32c33c46958372) (w 0x1bcc06f82a30226 0x167a421c41107a2 0xafa43bc5a3191e 0x18e436c49638542))))))) (q (q (q (q (q (q (w 0x210a5c8c535150f 0x9ec03b81151ba2 0x2e5c397872b0e72 0x21743028b830746) (w 0xcc435e861b0b16 0x210e34c81e9114a 0x2ed607483cd166d 0x168c1f1861b19a9)) (q (w 0x3184287840b0b3e 0x2dbc03982f5079a 0xf2c0ea885d0c0a 0x6721e5c82d0b16) (w 0x143c618482d8e36 0x387a65bc3cd191f 0x14c1b1802d0186 0x2e0c08a81170666))) (q (q (w 0xe8c4f583a103c6 0x11ac3e2827902ba 0x21743028483093e 0x1ec0f488a50bda) (w 0x229637b879283d3 0x305a66ac2a30559 0x9cc0f14dff8df2 0x2f042484e4f8322)) (q (w 0x37442638d9a9783 0x3840894e578b16 0xfb45774e5f81ea 0x108a735c1bd1ccb) (w 0x127c3e24e6d8a72 0x39e60b0815d110a 0x22b413c8d1d0741 0x39e424f81e90f8a)))) (q (q (q (w 0x1e430786110cce 0x1454232876683d3 0x22142b8856f0a1a 0x30c01786f303d2) (w 0x104408a811700a2 0x2174302846b00f6 0x39e424186630bb2 0x1e430786110cce)) (q (w 0x22b442183ca83d3 0x39e4241849f03ee 0x22442fb889b0bb2 0x199c0f488150bfa) (w 0x183c30880790cc6 0x7a45c2888483d3 0x184433384831cf2 0x7a621580790c1e))) (q (q (w 0x122c20884410ae1 0xd8c15e8b6483ef 0x45c0f18309045a 0x9e430283a30742) (w 0x34744b68e4a8797 0x1ec13c83cb115a 0x7a4454849f0f8a 0x39e433185d9102a)) (q (w 0x183c30886670856 0x142473043cb80f2 0x39e41e588850ae2 0x183c30886670906) (w 0x7a4454842b00f2 0x1f1403b8b6e8797 0x1b1a302c483093e 0x181444285710a12))))) (q (q (q (q (w 0x17f42418e791122 0xf2c33186670bb2 0x185421581e91152 0x1e603c860f0c22) (w 0x7820f4c5170d75 0x13bc35d43cb849e 0x42446c442b8d36 0x3dc37e4605917e)) (q (w 0xcb435e460f81ea 0xc9c36746118d3a 0x1f1617a88b88c2b 0x24a240ac0631485) (w 0x58468d4843878e 0x221617c83b090bb 0x1cca448c3e70de5 0x221244dc36306c2))) (q (q (w 0x29740ab488586ee 0x22b62528dfa9153 0x34524b6c4670845 0x6e42e04b6f8a4a) (w 0x34761e6884c9a37 0x16f2725c66d0b79 0xf6a730c24f04aa 0xf344cb4e79806e)) (q (w 0xf3447a4997832a 0xaf42d148f592ce 0x3a1e4b389cb0ce6 0x44a744c0eb0de5) (w 0x782745c06b01ee 0xc92746c04b00a6 0x8408d86ad0702 0x2843c783430446)))) (q (q (q (w 0x1f3c154809b013e 0x15445e34e8f80f2 0x3a4e01881e29d23 0x22fc74ac4650999) (w 0xc2411687329d2f 0x7840f186f9049e 0x42c07b83a10746 0xfb42664e998212)) (q (w 0x28fa74dc60f0dfa 0x6f41f681e1008e 0x17413081d29d3b 0x5ac5e6838b02ae) (w 0xc3c185839a9d3f 0x36442cf4ea18e82 0x13d43b383d30976 0x3a6445f84cd08ca))) (q (q (w 0x183407080e7094a 0x1be43798ea10cf2 0x38407384a51d36 0x7ca6c8c58b1d3a) (w 0x6ec1d083a30612 0x35b457781091c9e 0x216c5cc8d0b19e2 0x13da0f9cd910772)) (q (w 0x1c2c25d43138626 0x1cc433c44f787a6 0xfba385c60d0426 0x75c56e8aef08ce) (w 0x1e6c3d38bc31ba6 0xd6436747319762 0x35b443385090c2e 0x14dc2444cf19732)))))) (q (q (q (q (q (w 0x182431c87330846 0x2f0c6e981d715ba 0x3a6c37c879b0e62 0x33c4735826d04e6) (w 0x162c27b80e101ce 0x11a456e4bc3894a 0x168c3b3895703ae 0x1ccc5ee84b90a1e)) (q (w 0x162c1368273094a 0x38407386f30df2 0x39c252800f0e16 0x2bba0ebc58b01c2) (w 0x75c1dc83b71892 0x162c73584f71786 0x8325e1c2b5094a 0x42474b420d8a4a))) (q (q (w 0x143c1878767073a 0x1a745ee832b0cf2 0x129437c86f30e66 0x19e2624c0e101ce) (w 0x76456e4cf189e2 0x2f8a6b6c6090ff6 0x3a7a1f5c95707d6 0x119c63449578aa2)) (q (w 0x364629c84c917c7 0x37ac48f854f1961 0x1e40b583591bce 0x1c2c1f587669963) (w 0xfae252800f0de6 0x1dee3a3877b0a31 0x183c677877f0a31 0x11041db84cd0992)))) (q (q (q (w 0x3a5e25284bd097e 0x392274ec41b0a31 0x15446814e9f894a 0xad40f98e9e9d47) (w 0x13320f9ce9f1786 0x2f0e30786fd1d1a 0x83c127833b0731 0x42c72781e10382)) (q (w 0x143c27788bf0212 0x1bc4211874b0e42 0x27541f383e10de6 0xf344b38baf168a) (w 0x12943ec8bc316e2 0x3a3607080e7056a 0x1544752c38b0dd1 0xe2c3f24ea78c82))) (q (q (w 0x3aae7218bca9d53 0x1c2a756c89b0a72 0x3aac397470b8c16 0xcac35e4eab8f42) (w 0x1cbc0ef866d0b2e 0x1c8438581c11892 0x3dc37986f1001e 0x38407384a50216)) (q (w 0x2f72624c26d04e6 0x3abe3b3872f0a1e 0x1242758c50f1825 0xf9c1f086fd0eea) (w 0x2dc41e68baf13aa 0x3a3413c80e101ce 0x13bc60447758fb2 0x259c1f38baf168a))))) (q (q (q (q (w 0x39c2528b71079a 0xd645ad4e8d88ca 0x3c3858e9896b7 0x39c25280f71892) (w 0x1dd2624cbd901c2 0x1d9a0f9ce9f03e6 0x38742b6845f0a16 0x1dd6252856f0992)) (q (w 0x39046ec8baf0ae1 0x3c38587750a62 0x129407b860f0de6 0x5845228eb382c2) (w 0x168c5ad88669d6b 0x3ad41db83bd19fa 0x39c06e82b503e6 0x20620f9ce9f01c2))) (q (q (w 0x2d6e104820f1d5e 0x2cbe1ac8525165d 0xf84757ccb70845 0x204c40384a50992) (w 0x204c4038eae9d6b 0x3adc230840e9d6f 0x20645ec8eb5098e 0x42c307816b165e)) (q (w 0x39c40380dd0b26 0x2cba75ac1f31d3e 0x1bf47574b2f82d6 0x3ade30d86bc9d5f) (w 0x20645ec83e71d5d 0x22fc2668465165e 0x164c252880d1d6a 0x201c07080e701ba)))) (q (q (q (w 0x3ad60f98e9f1026 0x376421183d30975 0x12c298852d0dfa 0x3acc08a88bf099a) (w 0x201c4098eb502c2 0x3a7c07380e103e6 0x2d820f9c2b5094a 0x2e041bb82ef04d6)) (q (w 0x2d8642382f30696 0x1b8416782f31091 0x7840f185b9031a 0x247c2a78b6a859f) (w 0x18cc39846e19bd6 0xa7c1ac88e7059e 0xb3e08b815b16c2 0xd6459d82f30dc1))) (q (q (w 0x1b7442446e182d6 0x164c34486e08e63 0xd640b38b808dc3 0x1f9c3de883b051e) (w 0x2e02370c0790dc2 0x211c3e4834b0536 0xb3c03a86e111c2 0x19e43a0830f060e)) (q (w 0x142428584f10a1e 0x7cc15a84c3097a 0x132445f80f501e6 0x13b4252858b09ee) (w 0x13c450e85a2859f 0x1d02370c0dd0972 0x2f32189c6710626 0x2124154818d185a)))))))))) (q (q (q (q (q (w 0x19e434f8be7174a 0xad41ac86e10626 0x37425288bf01e6 0x211c0b48b608dc3) (w 0x1a6c1898678943b 0x42c3708a1d0a1e 0x183c37c83eb059e 0x12942c5819709ee)) (q (w 0x3d407981f3056a 0xf2a167c8bf01ee 0x3a4442443cb9736 0xc3c3a046e19076) (w 0x2d861bb8b7c943b 0x9240e04b9b908e 0x2c2616c1df03c6 0x1c84616818d01ba))) (q (q (w 0x42c07a80e70de2 0x22fc07b82cf1d3e 0x73c1a18ba49d67 0x20fc42482a9179a) (w 0x31a45b080790fae 0x2e6c5ec8eaf08ce 0x1c2c616818d1d66 0x42c378800f0e42)) (q (w 0xb3c74f80dd01ce 0x132407980f501ee 0x7cc15a84a5117e 0x108c3888164859f) (w 0x1d423285651ada 0x3d472f84cd0222 0xad425e8cef07d6 0x65c73582cf03e6)))) (q (q (q (w 0x2e6e252858b09ee 0x35b61ac8bc50dc1 0xba2757ceb1108d 0x6e46444eb185e6) (w 0x35b475783771d62 0xa7c3a0830b041e 0x13d429b879f0cf2 0x1bc437c841b0a5a)) (q (w 0x2e6c06e80e107d6 0x162c735819709ee 0xb3c0f982b5094a 0x1ddc232874287d7) (w 0x110467785191d2e 0x2e6e25284bd097e 0x14c4088860f1bb1 0x35b625284bd0aca))) (q (q (w 0x183c37e806b0225 0x1b8629c86e09cd7 0x1ac266805303bd 0x42c6164e9781ee) (w 0x3a3437884cd0e42 0x38407384a51d2e 0xc2c39e8b889d5f 0x16742cc86c10cf2)) (q (w 0x1b0627784f50976 0x12e42ce89c70a79 0xc245d686bc8e7b 0x1ccc31e8bcb143a) (w 0x2eb60c88699172e 0x1e7c39e84bb0a7a 0x1d143b18bc30f06 0x210407384230e8e))))) (q (q (w 0x3abc0c886c117b2 0x129415a8e9f01c2 0x1194230846a8d83 0x2582360c6c10e7b) (w 0x12ec1c5859d13f2 0x1b0429985131092 0x129441f80b1108e 0x3abc0c680dd0a56)) (w 0xb3c1f581f31d3e 0xd83 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026920227353051177),(5,139103590383803),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(38,68725651152941),(42,139102986404019),(60,235),(69,62871706577752443080212613),(76,5476443726140886613743508215889926),(78,8191142586632828493959),(87,127557308907629),(88,139100368961684),(99,155037179535383),(109,14429888659),(140,1148555356550946997),(144,1126021967399051411),(157,9187550532977523703905),(160,7674705805214861066376),(189,1842008535035191302),(190,140204712763580),(191,121504558719036),(192,1842004136921817106),(193,968375086901174407),(203,468429893160738821),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773348927599370608644),(218,810742502202318980),(219,1026915284316102788),(223,1324083581899038726),(224,1324114368627269638),(233,1035923583082487942),(235,11419141320611121080500901476092926902165389352966),(242,69827377856572),(244,68727664902221),(246,2109625644049131934415444317880324),(249,54710091988563472859979841),(251,468427692728123400),(252,126457663250599),(262,1139534412930908308),(266,1806001728584532012),(269,5132029054578151165235470724776096),(270,122602459422802),(271,999917328065298598),(272,1053948428026134673),(284,1067459227310989472),(289,1067474069577007252),(301,68009752131199995640807559),(303,101167217893526),(315,35738154803217),(318,869295895300309140),(327,8633945523490613641361),(339,12027736550504854511622),(342,3173137230899041058820),(359,3671532122687995655531927960043561),(364,1071984270167023791),(369,6174728245),(393,1000283964893958988116212998162),(396,9298023808193998979227),(400,124258908332187),(401,292766963879641105),(414,8633945525140149616802),(415,9408893441963420221602),(417,1053946228801650850),(430,140203706269883),(436,174830805057599),(437,4501460462632102674469),(441,9408893426020367302818),(446,77078356106882334946771104),(449,1148546560659128482),(466,869295894964854944),(474,80273342496835),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,38387232118904810627211272),(490,7971296491284782806717991546404870),(493,13691822212),(494,15302434948),(501,3671532122687995664542975505481769),(503,1648386740299874350),(508,140204444541154),(509,126457663250566),(510,126458200121478),(522,106115020128404),(529,15053020595190753755202),(531,923326993851793540),(533,68726725271643),(534,932334193106534532),(536,109408386940969),(537,986377388634980484),(538,13691822229),(539,119860593524899),(547,118210252128422),(565,57179973926953),(568,129757943029936),(569,68010268680582949835636886),(580,69825297129531),(582,3556950024),(592,6789217039385266790497),(598,6912925715),(601,869299194036560032),(602,119861130453138),(616,4649056922773817245740),(617,68725987008565),(619,69521167678161807784345734),(620,14966907031),(635,468429893161074765),(643,9224385468831423414426),(671,311992929939422362203222278210),(710,213861857525859),(712,15436906723),(738,131407277514886),(741,8634089648575770771606),(770,51683221233697),(775,1842020080779714564),(776,68726724976693),(777,55615273738284145050394711),(778,139104060407869),(782,1639370194458083372),(783,110016824845891427021455428),(793,69825297104947),(794,76171108339870595209101516),(798,1648378493358686254),(799,12953395335),(810,1144045712428351662),(815,88515048620080),(841,136904768684201),(842,752167665607172197),(855,1144052860663316666),(864,3894670828974691033367541201780777),(874,4685972948162437439538),(880,76471642072747396636991552),(886,1751936540138848260),(887,3557031944),(888,1769950938648330244),(889,1787965337157812228),(890,50581091942420),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,7748447747163028619411),(898,37480722140567033904218156),(899,8523702366),(900,262470492037476332793191841836),(901,1801498680323637266),(902,3186971),(904,3350817),(906,3219749),(907,3252517),(908,3285285),(910,3350821),(911,572024229395554336),(913,3252519),(914,3285287),(916,3350823),(917,1769972931565568044),(918,1787960941393371154),(919,1783483730447679532),(920,9371810747649425408062),(921,1819512527466643500),(922,1842030525603495980),(925,140203236507838),(926,57180980633641),(927,1769946542883889170),(928,1819486138784964626),(929,14352044320389790793794),(930,14499618272979467206722),(931,14794766178158820032578),(935,3350845),(940,3350847),(941,97313289150526),(943,3252551),(945,14942340130748496445506),(946,218259904036963),(947,14610298737421724516418),(948,224307217989731),(949,222108194734179),(950,1139510223473770644),(953,3318097),(954,119687567288492761461309472),(956,3219805),(957,307041169819187842248950251586),(958,3318109),(962,3318111),(963,101166815166614),(965,3219821),(966,80273342496875),(967,756685010740740136),(968,1026900988382969956),(970,864771401797632064),(974,1134987379439861884),(977,1143994578694602878),(980,963850593599782998),(981,1035908187637710950),(982,1008886589873487968),(983,101166815191190),(984,8634116662475946819734),(988,810728206269186100),(994,104465752727702),(998,9335097462319832539309),(1000,68725986967572),(1002,122060220809414),(1004,991299),(1005,54429382639636),(1007,3984965149811403989012),(1008,9335178530958864957508),(1010,140204712976574),(1012,490949539357368390),(1014,1139547607808778304),(1016,15906414724),(1018,1031448572636463213),(1019,77077802650529023699435670),(1021,58830852235300),(1023,563007134804353069),(1028,69219341984054532276715580),(1034,117661570228375),(1040,3984965149812410720297),(1046,14905203422929881440260),(1051,3837377668281373466660),(1057,13221158932),(1062,3837377668281373466665),(1064,2150098844208105591415719610859524),(1066,2150098844208105591415721020260358),(1068,1117012568181407864),(1070,563003284097843253),(1071,1044962122311188649),(1072,1071984270032773325),(1074,1116972980930379896),(1076,631420149206582900915682164886),(1078,17282012711237326575327518455906025508),(1083,722988418740655753939327975428),(1090,106114684625056),(1096,14647106646730057334788),(1101,14905541226988472623148),(1106,1643872141999194156),(1108,67102983902946036691419280),(1110,68727664730189),(1114,56631157776466),(1115,101167217877125),(1116,104465954152598),(1117,846777897163497605),(1118,69827377741886),(1119,6308945942),(1120,779213455983067284),(1121,8389435469),(1122,69825297276990),(1123,1035926876180766772),(1124,4026966066),(1125,56631157776406),(1126,563003286044123168),(1127,1071984270166614182),(1128,140203706269907),(1129,2147663889),(1130,1013432525396541492),(1131,140204713017564),(1132,6174728212),(1133,846776246486589580),(1134,8707854093673433104436),(1135,1067452076055625780),(1136,1134995625105686592),(1137,1053948428495978658),(1138,495453140528439366),(1139,140204712886460),(1140,1116981226327769152),(1141,12950091770787864870978),(1142,1148557007965921461),(1143,1148541614803320992),(1144,9408893446913168605346),(1145,140200081932438),(1146,57181383393316),(1147,140200082030742),(1148,1139538264443338948),(1149,7084378484500895105047),(1150,140204713017532),(1151,140200082055318),(1152,6863004042621361627236),(1153,8412724170455587283040),(1154,1130525566757953686),(1155,8633945523490613698722),(1156,139103590645948),(1157,572025879535558743),(1158,103366442524819),(1159,869299194305118377),(1160,6936804533563641110676),(1161,864795044452089920),(1162,468429891147554852),(1163,139101979844796),(1164,76473192157747075364536482),(1165,1053947328648847525),(1166,139102986543292),(1167,16980222140),(1168,1071984270166769833),(1169,139100570427540),(1170,855785096015585430),(1171,139102986403949),(1172,5839028244),(1173,69825498669118),(1174,1139541563179573456),(1175,21104030009139818081447655068085469228),(1176,9335052421375286984858),(1177,37386952409108),(1178,4563820564),(1179,139104999973045),(1180,1144045712428294318),(1181,1139538263033618601),(1182,12349366422),(1183,1071984268623085677),(1184,69827377725500),(1185,572025878327337013),(1186,1017933926738911410),(1187,563000534983155732),(1188,45633759518740),(1189,572010484829143110),(1190,13540387581146570522690),(1191,274854729019115366590001463342),(1192,53332622712849),(1193,140204713033950),(1194,1071984268623077543),(1195,9408875429213171417238),(1196,2150190453584585897409895756611588),(1197,9335106447525834768546),(1198,130300517498940),(1199,15302434981),(1200,1148555359436914878),(1201,32989308690468),(1202,101167217803412),(1203,6778749010),(1204,69825498636358),(1205,16980336855),(1206,123314529255307582965866562),(1207,9335097462319832735908),(1208,1139539361270186146),(1209,468430992873791529),(1210,468430992873545735),(1211,9999974468),(1212,130300517498972),(1213,486445941139333188),(1214,486445941139406916),(1215,8633904988344181506196),(1216,137454121795771),(1217,124259512541371),(1218,8707908163813707055186),(1219,139100570427539),(1220,3837377660034230853670),(1221,77078245444454833737531554),(1222,139100570427525),(1223,1139534965237235890),(1224,869298093920936096),(1225,68725651284021),(1226,55531914207268),(1227,55528894308372),(1228,140204511707351),(1229,572010485164728385),(1230,7084360425570017443892),(1231,125357211033664),(1232,1044961022799618244),(1233,6174687285),(1234,68725987065921),(1235,8781695134059420057773),(1236,1071984268623323309),(1237,130857454665901),(1238,90713736257586),(1239,136901815607429),(1240,1044961022799618212),(1241,1148555905367113890),(1242,106115221569686),(1243,1071984268556165296),(1244,120411020517526),(1245,8633945522391034904736),(1246,1053948428026249378),(1247,1053948428026134688),(1248,10133700616),(1249,454892702174330888),(1250,114905475416096),(1251,69827377856604),(1252,70126147164337935236415580),(1253,6778748948),(1254,106115624304824),(1255,122060287959238),(1256,16712007873),(1257,53330676187144),(1258,55530035380265),(1259,57181383213064),(1260,454896551270432809),(1261,999903583431557270),(1262,92370050818182),(1263,103366442524836),(1264,125356405727284),(1265,314473646127153998484904353836),(1266,10805764116),(1267,563017029805252677),(1268,14647138180723541983236),(1269,57177826205734),(1270,1017928977325973682),(1271,114905944997929),(1272,6174572597),(1273,105011884277870),(1274,125906430894253),(1275,136901345706132),(1277,53332488224785),(1278,67623992074260),(1279,7084360464604760604712),(1280,68726725246996),(1281,4612172464368527114300),(1282,57179302821929),(1283,91816133959767),(1284,68725651431484),(1285,68725651308604),(1286,6778748981),(1287,1126026365982359730),(1288,140202498285778),(1289,9194176532),(1290,1139538264443338916),(1291,828761849185280148),(1292,3557179428),(1293,8707709976289488437393),(1294,1819488887564034066),(1295,136901815607460),(1296,11275468809),(1297,136901949825174),(1298,9335097462319832473764),(1299,13221117972),(1300,53331817504836),(1301,57177826205732),(1302,140204511707358),(1303,9335178530959469805650),(1304,122606351818844),(1305,139102985756733),(1306,139653278580805),(1307,1126004373065261210),(1308,6174728260),(1309,140204713033918),(1310,136904768749782),(1311,5839044630),(1312,1121513967375269952),(1313,117661570228358),(1314,2751725590),(1315,572010485164728352),(1316,29139205685253),(1317,1067421839351357493),(1318,117661570228391),(1319,7674638263316085088398),(1320,562985691106394132),(1321,7674624745369370738828),(1322,6510329873),(1323,2751725588),(1324,55528894308390),(1325,9371909852130196578344),(1326,113260906021007),(1327,1040437078246555688),(1328,999887088206897294),(1329,68727664812092),(1330,16712007861),(1331,90713736257556),(1332,130857454641328),(1333,16711983288),(1334,136904298913976),(1335,4563894325),(1336,1139511872942645421),(1337,9335106449725059252384),(1338,7674638264415596716168),(1339,16711999672),(1340,8117414164280642797713),(1341,1013430327178879174),(1342,118761685827731),(1343,1148555359034204353),(1344,869298644079460476),(1345,1053948428361777314),(1346,140204511600830),(1347,572024229798330447),(1348,1026926273660190740),(1349,109413756452999),(1350,314470321470415540720478142508),(1351,468430992404308006),(1352,136904701575352),(1353,68725987008532),(1354,9187514500331274297478),(1355,69521019982594984262156422),(1356,752161617890566242),(1357,1053948427824808096),(1358,50583038468167),(1359,8633945524590595031200),(1360,1026919676925870100),(1361,1013428677844263072),(1362,1013428677374484640),(1363,101167015452695),(1364,70729281737446154495590545),(1365,1581123),(1366,1040435979876712623),(1367,1126004373065261234),(1368,1148524020201046182),(1369,846777897163235461),(1370,139105000005820),(1371,103908211408944),(1372,56630687973398),(1373,76471679362599595298521236),(1374,140203706310846),(1375,9408911461310067622054),(1376,1022420481855627428),(1377,140204511650014),(1378,70126147029240945290018964),(1379,9408852906269715513494),(1380,127008962560166),(1381,8449626707038779580580),(1382,468418346275381265),(1383,1040432680938946695),(1384,1130533264211607716),(1385,8191210148874247389329),(1386,7674638261117061832839),(1387,8449437547608159715461),(1388,131403989008559),(1389,626473528607488225424522363030),(1390,495453140528439334),(1391,9408852906269715611798),(1392,1139536614974324900),(1393,1017928977191755954),(1394,999900284091367574),(1395,869295894897623190),(1396,77077654905420954740211862),(1397,8301827554674377588872),(1398,8117414159882596286597),(1399,544992186539229222),(1400,6789217068525546537093),(1401,1139540462862303355),(1402,140200686035094),(1403,9408893446911222489250),(1404,6494006103054195196039),(1405,110016861820443817507520556),(1406,70730462351584870983368866),(1407,6912925718),(1408,136901949825159),(1409,9335106449725394895010),(1410,828761848581095557),(1411,1071984270167023814),(1412,106115221471382),(1413,69827377872958),(1414,1148539963522252962),(1415,9335115476717939490980),(1416,9408893441962145054882),(1417,138553766936645),(1418,125355601207437),(1419,1144039658134380649),(1420,63777626147688221615734916),(1421,1026919679208005684),(1422,1135032458745421929),(1423,9408879913570741305494),(1424,14160723988),(1425,140203236540585),(1426,140203236565161),(1427,76473192180267822750122129),(1428,532369834048249402894339637383),(1429,9261305965378909757502),(1430,846777897163571333),(1431,9335079445719279796372),(1432,564567155771016743521914978452),(1433,32039596730626465721270276),(1434,16711876789),(1435,37387422310420),(1436,140204712902846),(1437,76472970796818191319736488),(1438,752158315597078564),(1439,752191854459879465),(1440,9334975842585475760268),(1441,1026940575633997924),(1442,58830852235332),(1443,118210453504178),(1444,14429986997),(1445,4501496501875354673202),(1446,9999892548),(1447,6510305348),(1448,69825498669088),(1449,105011884277854),(1450,140204712845502),(1451,139100838273117),(1452,106115490029732),(1453,65801897374553348541827229589053071400),(1454,549493036850495509),(1455,1148539963723710626),(1456,12953493654),(1457,139102986404027),(1458,37480611392548597437677612),(1459,105563921317904),(1460,981902380201853007),(1461,981897982156210240),(1462,7674638256168252801157),(1463,139104060448961),(1464,6778650665),(1465,1144034165945630846),(1466,14831730708),(1467,140200686092433),(1468,468430992672219143),(1469,6494033124651959386247),(1470,106115624247446),(1471,1139515171947372722),(1472,869298094323663008),(1473,572025876515348512),(1474,68725986951200),(1475,16912310332),(1476,14314961665113761153068),(1477,76473266007791356970631330),(1478,8389484636),(1479,6510190624),(1480,572024229798355023),(1481,68725651243067),(1482,1148554809681100897),(1483,69827176046639),(1484,753731),(1485,307041169819196847798131785732),(1486,8707800048278948495422),(1487,8523702334),(1488,106115490029744),(1489,127006881996969),(1490,103366241058964),(1491,3837107434709061795847),(1492,108312969494662),(1493,140200686092464),(1494,2476786679356162294852360178148984140346417807482977296402),(1495,57181383303245),(1496,468430992873758767),(1497,37480722203628425615786028),(1498,6778486837),(1499,2751725573),(1500,59380608049244),(1501,103908211408928),(1502,743151115872550920),(1503,32038895664264827462058000),(1504,262472305868950137102397882384),(1505,8295763045718866702401844147273732),(1506,106115490029716),(1507,17114833118),(1508,37782769240639187515318308),(1509,69826370846779),(1510,140199679279254),(1511,103366241099924),(1512,1144020420103487504),(1513,1148539963723653282),(1514,486445941273698340),(1515,1004420927289540672),(1516,68726456885325),(1517,131406002446470),(1518,68725651284027),(1519,140204712902863),(1520,140204712624301),(1521,572025878461669447),(1522,468430992672809039),(1523,139101174407316),(1524,76472970675221001380733096),(1525,140204712845487),(1526,17114833111),(1527,968379481457655872),(1528,1148545463832150192),(1529,486445941273698372),(1530,57177356419108),(1531,140204712566957),(1532,139101174407332),(1533,932341890627543180),(1534,140204713033903),(1535,17114833071),(1536,76473782516606729610182818),(1537,37480722217145821701881900),(1538,269902968788186869195566759980),(1539,468429892825489444),(1540,262470492037476332790708486148),(1541,269902968788186869195566759997),(1542,1837529677708247086),(1543,9334899274795613192337),(1544,108308875231240),(1545,68725651497020),(1546,57179973910569),(1547,14905446628855839596585),(1548,9408911461862038290630),(1549,571992890025566240),(1550,127558852821167),(1551,140204712886453),(1552,981902380337037398),(1553,1148548762098712766),(1554,9408979016955356160162),(1555,9408893441963420123298),(1556,8191327264454120087644),(1557,9335169513865214394488),(1558,88859885123832280323784710),(1559,21103644601263457654040081686669410348),(1560,6174761028),(1561,468429891281420293),(1562,468430992873914404),(1563,563017029805285453),(1564,106115624304785),(1565,999917878961684551),(1566,2751643668),(1567,7674638256168252850309),(1568,1148539962515620002),(1569,122408425186410819356295234),(1570,119688342092277903713206338),(1571,53332622827552),(1572,170158465493470305395012922864297048203285),(1573,68725987065888),(1574,14832672933),(1575,140202162454706),(1576,9408965499558397796542),(1577,1053948428160475298),(1578,103366442524835),(1579,77078356106882335416688802),(1580,1130504673687797908),(1581,999917328869679127),(1582,70126220933327874010955926),(1583,7674633752568625479820),(1584,55617265986634759698874436),(1585,869298094524858513),(1586,71335183677961894102401192),(1587,69823657410009289765077124),(1588,69827377872990),(1589,140202162454709),(1590,9408974512256620175567),(1591,936844940499099788),(1592,127005942497455),(1593,136904231796920),(1594,136904231796917),(1595,468427692862636064),(1596,15089670863666976956420),(1597,2147663879),(1598,562985690770808864),(1599,31435871794158843363450912),(1600,98531291680774055686422596),(1601,468430991464718404),(1602,3837386691975785865248),(1603,468430992672694351),(1604,906210193757602915668940144678),(1605,855785096216961193),(1606,1148538315999994054),(1607,8389353540),(1608,6778748933),(1609,5172564151737207253092909745405990),(1610,563017030878896181),(1611,131407076188294),(1612,1144052860663316671),(1613,68010157747887788702957702),(1614,122604070322238),(1615,9224389970231691722898),(1616,139105000005852),(1617,1044961021390258340),(1618,579421832443704351003906195496),(1619,1067410293070250052),(1620,2150185511194489454754942872363014),(1621,77078356106882335349604514),(1622,1134999471584419880),(1623,8486475169637499846790),(1624,626472621581244268855000629288),(1625,126455112474729),(1626,7674638263316085088392),(1627,8389435483),(1628,1044961022799421613),(1629,564557484216872358152156381316),(1630,1062977070912282788),(1631,6912983127),(1632,1121526065091354820),(1633,6457112614906776092808),(1634,92369111253032),(1635,815243901531111464),(1636,8486358059002610696360),(1637,104465953898535),(1638,1121527164602982497),(1639,37480722203628425615786021),(1640,262471701406067351385574752260),(1641,10810269458237556883522),(1642,25994340330651076257693700),(1643,77077655076559390250467490),(1644,57181383442468),(1645,6913040420),(1646,999905232900243598),(1647,70126220951341722831732870),(1648,1035925232349929606),(1649,8191210153822049714311),(1650,1031425481885761669),(1651,486445941139210260),(1652,436899747497435168),(1653,563003285842878496),(1654,563000535318634528),(1655,6376087572),(1656,441403896880578610),(1657,579414275993158908073238290580),(1658,5503483957),(1659,548917),(1660,1126026915805282482),(1661,69827377520690),(1662,8389402691),(1663,140202632265903),(1664,139104999932097),(1665,1013431976714305681),(1666,8449455562006669197445),(1667,8301967182757513920662),(1668,123153825849411),(1669,5839020054),(1670,140202833731774),(1671,544974042382540808),(1672,66524950110216),(1673,70126147164355531113824388),(1674,139104060408001),(1675,8449478083853298245780),(1676,8120721449),(1677,752161617890566214),(1678,468429890610700329),(1679,17114456254),(1680,1148557008569901229),(1681,2147647505),(1682,972895731106570390),(1683,292768063391268881),(1684,16711999704),(1685,136904701681880),(1686,1013431976714698945),(1687,16711983320),(1688,999917878962176135),(1689,999917878962151559),(1690,139101442900100),(1691,136904768757975),(1692,8560320698774405283972),(1693,1013430876934611104),(1694,123709958095064),(1695,71335183677961894706487477),(1696,139102986592444),(1697,1130525566757953671),(1698,1040457422433755271),(1699,1031430429688012948),(1700,1062977069368352943),(1701,22542136016913),(1702,1071986467646464175),(1703,1044962122512498852),(1704,1139534415481462938),(1705,6979870728),(1706,140201759989950),(1707,123709958062288),(1708,999919528296767623),(1709,562985691106394148),(1710,68725986828341),(1711,7674768869354546274440),(1712,923334691372802184),(1713,139103590686901),(1714,1062977070777794597),(1715,1062977069301235887),(1716,1117020816129425449),(1717,68725986967620),(1718,32040113316027770568081412),(1719,999919528296767638),(1720,1044961020786090148),(1721,140204712960220),(1722,1648386740299874343),(1723,6789149499135154405470),(1724,1040432680939102358),(1725,1139548160517439581),(1726,8781713156154913759408),(1727,126457663250575),(1728,140204712927439),(1729,810740302977540228),(1730,8302034741700733354119),(1731,1044961022799356068),(1732,9408893419422357930129),(1733,125906229469332),(1734,1013422626436186257),(1735,76473266007797407371567266),(1736,572025877991931983),(1737,1148545463832068262),(1738,887308094182588581),(1739,584377824689863841435209760933),(1740,9335174023513095176360),(1741,88859885128367218314510342),(1742,127008962560169),(1743,3837359668177857462295),(1744,136904567357609),(1745,68725986852924),(1746,9408979019155184648354),(1747,76473782516625421978943650),(1748,563017029805056045),(1749,563000534513369133),(1750,69825498636310),(1751,70126220951341720818466950),(1752,140200685994045),(1753,8707908163811694420101),(1754,139104999973052),(1755,77078356106882335349645474),(1756,1013430876934627488),(1757,572011034853392434),(1758,999895335282327694),(1759,137451705696443),(1760,53330676514864),(1761,563003283762225172),(1762,76469022657599779916652585),(1763,13691822245),(1764,1139538264174731440),(1765,16980222145),(1766,99517144924293),(1767,544996034964398118),(1768,544992186538844167),(1769,544994935452770340),(1770,35738288988177),(1771,1139516820744937641),(1772,15053020599040051101762),(1773,454892702778163205),(1774,6778749015),(1775,468430988847120391),(1776,16712007849),(1777,1062977069368320145),(1778,1139548160516571156),(1779,16980336821),(1780,2039977),(1781,9150598492536652349600),(1782,495453140528414807),(1783,495453140528439383),(1784,1148557008368713906),(1785,139102986346669),(1786,311992929976338370547801489474),(1787,76771438557433324471173196),(1788,999919528229519510),(1789,68727664689229),(1790,10773348927599706152964),(1791,2150098845719447346883892655210500),(1792,104465954152614),(1793,9408852905719624155286),(1794,123709957972128),(1795,106114214838422),(1796,140204511600833),(1797,1148544911525953705),(1798,563017029805154349),(1799,999917878961823879),(1800,69826371084375),(1801,68010268680583497577545748),(1802,2576128491667288936085707345477676),(1803,544991085618315332),(1804,4027015221),(1805,8634089656273022886021),(1806,53332622811168),(1807,262463237744553761983627837444),(1808,130857387729065),(1809,628944875140655635248625090734),(1810,626473528607488220476518711446),(1811,1071984268623061157),(1812,32038674249289998237229062),(1813,57181517684772),(1814,1008926177124515936),(1815,262470492037476332790507159556),(1816,468427693399597124),(1817,122060287959187),(1818,454892702778335252),(1819,8560118009301034123397),(1820,139104060407987),(1821,8707908163811694452869),(1822,69824827506767),(1823,103366241099940),(1824,119687567288493311217205314),(1825,1648378493358686257),(1826,75264266203015660738723990),(1827,262470492037444807593115566084),(1828,6778667028),(1829,554003234286264358),(1830,6778667061),(1831,3837377666631099293704),(1832,117661570228361),(1833,91816200634409),(1834,1071983720276967590),(1835,5963328036398969960842355181682711),(1836,8302034738402198470798),(1837,33551602663459632861003820),(1838,7342659923133277651031),(1839,5838626824),(1840,468430992672546863),(1841,53330676531248),(1842,4464575992130506637319),(1843,9187491977934352736390),(1844,8191327264456402321558),(1845,123615875086324775312834564),(1846,1010197459362780703868869771330),(1847,139104060448956),(1848,83020040822866),(1849,2150190453584401461496005454520324),(1850,10773132750418941878293),(1851,468429893160902701),(1852,13691822217),(1853,74960485221613660066332822),(1854,104465551376407),(1855,97867675459607),(1856,262460819671553603842240454660),(1857,8389492827),(1858,17114808545),(1859,3837377681476049936437),(1860,14647012061239258005510),(1861,47831507435527),(1862,257522057053577592775167516693),(1863,505134246268209359946672799784),(1864,17114833121),(1865,3837233542096905895941),(1866,427889798859579414),(1867,3837314625581896466439),(1868,144297005303156175664515220951581633691652),(1869,123616465476733269268643844),(1870,12839492374438441771084),(1871,6778707988),(1872,14905261974123822055442),(1873,1148541614802862225),(1874,17114710238),(1875,17114652897),(1876,17114833127),(1877,8032148671856337681366504849129516),(1878,549957119701172210641203032638279221911596),(1879,2109623169076670160159439247933461),(1880,869299193835307174),(1883,563017030409093165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756143,get4 s2756143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ddc3cf8bad0a31 0x1d0c3a287631786 0x2d1429b85390846 0x38407384a50972) (w 0x16744e349f99d5e 0x3abc25289f90976 0x1a7419b49f997b2 0x1b025d6c6c30d76)) (q (w 0x374757818d082a 0xb3e16783eb1d3e 0x168c06e818d04f9 0xef441a82f3097e) (w 0x1294167827d876e 0xd2c5e242cf83e6 0x22fc0798b6087d7 0x105616781f3100a))) (q (q (w 0x331c1bb8cc519c5 0xd2c0bb8b3101de 0x7cc40282f30b26 0x203425e85090a56) (w 0x129425f83d71ada 0xb3c40384151026 0x2d861a68b3a8d83 0x2c540bb8cf30265)) (q (w 0x1e42c9834b05ae 0x20345e98a5a998b 0x14ac36080dd198a 0x1f3c26182f3082a) (w 0x7ce16781f3100a 0xb3e0bb85251bd5 0x1d0220ac7770a31 0x30b433c81a10412)))) (q (q (q (w 0x3344390871b09e2 0x1be43b4807b07c2 0x3dc07a860f0de2 0x1b0622084c90772) (w 0x331636686970db1 0x2f3444b8d631115 0x9cc3974ce38552 0x30b40f182490e46)) (q (w 0x1b04015803103be 0x33ce07b87070912 0x3d4007870b0d81 0x1b0626483b901ee) (w 0x2bea757c3e5079e 0x1d0c38487930d3a 0xaa45e64afb8a1e 0x1af275ac8b31d67))) (q (q (w 0x3abc25f4eb98d3a 0x129426482b5097a 0x18846624eaf917e 0x81c0e04ebb8a12) (w 0x30b46fe81a103c2 0x1be438d8cbf1d7b 0x13241dc86f10e42 0x3a6275fc2b5094a)) (q (w 0x3dc37c8489182e 0xdb41cc4ec181ea 0x6841048207045a 0x42c75f42079bfa) (w 0x3d40f98eaf01ce 0x1b021ccc8bf01ee 0x2c22360c4c907ca 0x77c0dc8b0985e6))))) (q (q (q (q (w 0x63417982d69d5f 0x78c1358ba09d7f 0x108a75fc34b1d7e 0x3c385846b08c2) (w 0x131c07a83b70c1e 0x210437087429d87 0x14e45cf87428dc3 0x1ddc370839519c6)) (q (w 0x1b862b286b10a32 0xc2c5e585b70cf1 0x2bec70a83090b6f 0x108c388816504ea) (w 0x255c42485390d32 0x210441d88470552 0x16cc1248565094a 0x105213ac1b90dc2))) (q (q (w 0xc5220ac74315f6 0x1e4c38686f7018e 0x19d433686bd0c3a 0x11a429c85bb1d6a) (w 0x9cc1ca8b87082a 0x3cc3708275072e 0x9240dc8565098e 0xc40f181df076e)) (q (w 0x11047618bb70056 0x7cc25f8cef1d16 0xe6425284bd056a 0x9d67598848818f) (w 0x1cac75c8ce31d69 0x9d41cb82730c3a 0x1e2c38587450a72 0x31c61687210e4a)))) (q (q (q (w 0x159407a80f3076e 0x77c12481b9176e 0x3b0c015803103c6 0x33bc74584bd0882) (w 0x12fc15a81f30732 0xac0188eaf094a 0x33bc15a80f31d86 0x12fc2208e8b0732)) (q (w 0x31e61e84a5097a 0x131c08584b90819 0x88c04e8096862b 0x8f408d811d0f2a) (w 0x4f405881370076 0x20ec423816b06b2 0xe7204ec0790fae 0x77c1b086a10b6e))) (q (q (w 0x2c674c8dfd182e 0xc5606383150731 0x20ec42482a912ad 0x78c13c8490882b) (w 0x14dc2358415040e 0x3cc7618e410836 0x1dc43a886f3098e 0x3af42d9800f0e16)) (q (w 0x1bc439086f90e36 0x211a103c2b501ee 0x2c441d809d0a4a 0x374295853d138e) (w 0x1c2c3c0810901e6 0x1be438d8ebd001e 0x3dc08586f10e42 0x10ec2218571056a)))))) (q (q (q (q (q (w 0x81c20984170872 0x7cc25283150976 0x42407080e70732 0x15c2007c0c70216) (w 0x2766ec84bb0876 0x42c06e8ebf001d 0x31c0858d11018e 0x1bf46fe8e96801f)) (q (w 0x3af2058c71d1786 0x1bc437c87210e36 0x133403d83e507ce 0x38400782079a16) (w 0x129415a80c701ce 0x384103400f83e6 0x220a063c4a501ce 0x37f40f042078afe))) (q (q (w 0x1da4678431583be 0x1dfc3a083e50a32 0x3d4220860f0df2 0x3a3c6de439981ee) (w 0x6bc08e808f0446 0x105616a8137027a 0xad425283cf0731 0x16d431e4399900e)) (q (w 0x108c3cf81810cf2 0x22f4233825507aa 0xe6434c850f18d2 0x201c0f982b50912) (w 0x12f425f84411026 0x3dc07a84a50992 0x1e3a0c0c00f117e 0x46c66383431a0a)))) (q (q (q (w 0x255c0a981d1039e 0x206c1c58bcd0aa2 0x203c3e7816b0302 0x22fc15480f303e6) (w 0x58403c800f101a 0x12fc2648403022e 0x46c6524181894a 0x54c0e8849b023e)) (q (w 0xe2c5e689570f66 0x103c40d8e1300ee 0x1174230853909d2 0x130c344860f0846) (w 0x12fc2208813100e 0x33bc29584a5097a 0x60426380f302d6 0xe6603c800f0552))) (q (q (w 0x1e415487cf0829 0x12fc1e7839887ab 0x100c0894399894a 0xac08b4415899a) (w 0x12f46b685650b6f 0x2032370c4a5097e 0x60420a86e10732 0x129425f8813100e)) (q (w 0x4740a74181801e 0x95c02e82230733 0x2e0417789f5198e 0x3cc1798bc506ee) (w 0x1c3603c834b0f9e 0x10562528415097d 0x1054386c1690e19 0x7cc4078181100a))))) (q (q (q (q (w 0x3a4440d4181801e 0x19e434d869f1032 0xf843b484230626 0xad425c83e50792) (w 0x132440386f91026 0x32c440c4313894a 0x287433c47118a2e 0x1544278881b0dba)) (q (w 0x120c21e857f0846 0xf8420884e90ed2 0xc4c25d850907ca 0x129426186890992) (w 0x201c37c8813056a 0x25a189c80d02d6 0x4f40d981af07aa 0x2064292835905aa))) (q (q (w 0x10e4221853d138e 0x5ac1548413082e 0x10aa1eac52b101a 0x206450ece0d0c3a) (w 0x15fc211852509ea 0x103c274848308c2 0x130c34484b907aa 0x1e2406e880f1026)) (q (w 0x20340b588070f36 0xc4c263840d0a56 0x274720431381e6 0x201418987750a62) (w 0x42c386860f0de6 0x201c25280f70212 0x39c0f9880f1026 0xc4e007818101c2)))) (q (q (q (w 0x206c3a08e9116b5 0x108c27a85370cf2 0x1be437e86f30ed6 0x201c25283e507ce) (w 0x201415a84651026 0x129426688bf0792 0x38407381f3101a 0xf5600783130302)) (q (w 0x1cb475082091d59 0x146429e86990cf2 0x1e0c3cf8e9b0eca 0x1d8c21187670eee) (w 0x201c3a187470e8a 0x201426684651026 0x12ec284871109de 0x130c344880d07aa))) (q (q (w 0x38407381f3056a 0x129418988bf0302 0x27421141f3801e 0x45402586fd013b) (w 0x20140f981610a5a 0x3840738813100e 0x129426684650302 0xfac0078313117e)) (q (w 0x20ca007c18101ba 0x1ae4162418191ee 0x3aec12981e083e7 0x59447d897104de) (w 0x22fc41e87d7108e 0xe6a189c079048e 0xc4c60b89eb049e 0xa7c15082b70e66))))))) (q (q (q (q (q (q (w 0x146421084f10cf2 0x45c3878e6b0efe 0x30b40c786f90ed6 0x100c378872107ca) (w 0x13241dc80f701ea 0x12fc25e86c10882 0x210215bc4a5117e 0x181c3068313992a)) (q (w 0xadc2878cd107ab 0x22fc74f86c107c2 0x12fc22084c90772 0x20ca15bc4a5097a) (w 0xfae41888251d22 0x1c3619c82150e99 0x286416282a10452 0x1b7a388c841103a))) (q (q (w 0xb141f58cf30b72 0x1c442648395072e 0x129425f84bd117e 0xd7c39847118492) (w 0x286417788f30ce2 0x3a8c3da4731903a 0x22f41628833104a 0x1cc40ae8395072e)) (q (w 0x78c0ad81b90e22 0xac0188bb703be 0x12fc28482b707ae 0x22fc07984a5097a) (w 0x20cc33f8e84856f 0x20744128ec10302 0xadc07480e71056 0xee445f80f3060a)))) (q (q (q (w 0x1a2400784a50992 0xade01087b88303 0x9bc0f082510165 0x13c433c82a10e66) (w 0x146404281650842 0xffc3b58c2d031e 0x1b04201811707ca 0x1dfc37c838f1d3e)) (q (w 0x1bc4390870f0c1e 0xee407a86ed0e02 0x110445f80f70992 0x21625284bd097e) (w 0x220c63488ef1155 0x33440ad84e90c12 0x143c201811707c2 0x12fc2848441010a))) (q (q (w 0xee42618689097a 0x25a042c4a50992 0x116414d8c53002a 0xebc09b813d023a) (w 0x14945b783530472 0xddc0b488251062 0xf8421140b380f2 0x20ac1dc850f02cb)) (q (w 0xc2412a83648473 0x9464a08c69117a 0x2f6411c89e10975 0x2f32137c4a50b26) (w 0x31a44198e090cfe 0xc5475e81b90b72 0x42c41280b304de 0x1c6c04280dd01d2))))) (q (q (q (q (w 0x183c37886f90e42 0x22fc07b80f501e6 0x21625284c90772 0x2ce07383cf097d) (w 0x3c2528181010a 0x56c1038422810b 0x13a408b848308c2 0x131c307807b08d6)) (q (w 0x10541db852b0986 0x12fc220850919de 0xfaa0c0c4a5097a 0x81e415860f1cda) (w 0x60604286890301 0x13dc136858b1d55 0x14e444d82071d32 0x1bcc1f58e4f0a6e))) (q (q (w 0x129407b810b0df2 0x3a4415881f01c2 0x81c74684cc840f 0x81e074881f094a) (w 0x3dc62481d71d31 0x75e5ec80e101d2 0x3a5c137c6f90e81 0x2f742ca859d0cf2)) (q (w 0x13bc27a842b0976 0x3ab429e43ff894a 0x1e0c3cf8273182e 0x1d143b18e9b1786) (w 0x11941ff84230e8e 0x81c5ec81d7099a 0x20ac40f80e1094a 0x11845b841d781d2)))) (q (q (q (w 0x207c3078cb70846 0xd3c58642079056 0x27e429e43ff96be 0x108c3a38e9b0f06) (w 0x81c2668465196e 0x2074167883117b2 0x1294261868903ae 0x20ac40f80e10a56)) (q (w 0x1ed20ebc0e9104a 0x5ac74c82791a06 0x20c4292882b103e 0x75c0634207904a) (w 0x3a4070852b040e 0x81e0b58dea818f 0x108a27bc8250a56 0x14dc29c8699115a))) (q (q (w 0x13bc27a8a1c8b2b 0x3a4058879b082e 0x14f2380c4a501c2 0x16543c487010e7a) (w 0x75c058881d018e 0x207c41584a501c2 0x604074800f010a 0x5c00e82b6818f)) (q (w 0x161427b844b1aaa 0x13b429b883309d2 0x20940bb852b0986 0x1cf421142b780f2) (w 0x14f227bc82b103e 0x1e2415b84f70826 0x20c42ca883306fe 0x75c05880c7059e)))))) (q (q (q (q (q (w 0x38440f882b104a 0x1294261818101d2 0x2142958689001e 0x21425280b2810b) (w 0x22fc1e686c0810b 0x2ce25284bd097e 0x9ac1bb8353075d 0x56c0b081e3103a)) (q (w 0x2cc0388bb70062 0x12f425f85131062 0x4243ba40b3894a 0x2cc07386f31056) (w 0x13241dc80f501ee 0x28a2059c8bf094a 0x2ddc45540c787a6 0x229c38387c306a6))) (q (q (w 0x183c0b241819082 0x92438641658772 0x77c0f182a10452 0x5940188a19058a) (w 0x45c0b0815f0302 0x142c28885130806 0x2cc07484bd097e 0x2ce25288bf0992)) (q (w 0xddc59c8bad1061 0x58425d881d0b3a 0x3a5c11381150aca 0x1d243078bc300d6) (w 0x39043a184230de6 0x14b4298852b094a 0x38407385331066 0x207c059882b0dc2)))) (q (q (q (w 0x15c2063c4a5018e 0x2ddc3da418182c2 0x1b0c2b8832702be 0x60440e8bc71062) (w 0x376425d843b0886 0x38406380b10846 0x20ac41986e101ce 0x14c429584a5103e)) (q (w 0x3c059852d0a66 0x2f1c45540b1810a 0x12f43708513114e 0x14cc0588cf701d2) (w 0x129404280b30a56 0x6641624085801e 0x13c44b640b1865e 0x2ce44d86dd0dbe))) (q (q (w 0x23dc40c829f14a1 0xd7c3d840c79d22 0xf9436e82251022 0x59437c84f10166) (w 0x110440988070c1e 0x1e407b80f501e6 0xb141c986328167 0x45c05980311432)) (q (w 0xc14063881b0806 0x3a425e84bf100a 0x3cc25284c91006 0x214344800f117e) (w 0x129472688028167 0x75e042800f0333 0x143c40c862116dd 0x2034220881302ca))))) (q (q (q (q (w 0x264417842b7901e 0x13c603c83af1232 0x2cc0eb83cf056d 0x12f425f88bf0992) (w 0x3c252880301d2 0x3a7a059c085101a 0xcc428c41d781d2 0x183c3bb8031058a)) (q (w 0x206c29c84230e86 0xc1420a80f3018e 0x11044098807100a 0x203425284bd097e) (w 0x200c07480b319de 0x31e344800f010a 0x14ac06381711bd5 0x1424261880d0166))) (q (q (w 0x21440180e9097a 0x2ce344800f094a 0x954211875906c9 0x1b643198467018f) (w 0xa8419388e71036 0x58450c82c50ce2 0x100c0b281170062 0x144c45f84c91032)) (q (w 0x110405986e10a16 0x3a425e84bf0a12 0x21440188071026 0x3ada007c4a5001e) (w 0x193c5fe40b38666 0xade0d081dc82cb 0x13de1e783e11c5d 0x3a4a319c30d0cf1)))) (q (q (q (w 0x1e456d46c18056 0x1c3e0e885d28e03 0x1c4634b8b5305d5 0xdbc1ba81870445) (w 0x1cc603c82eb05da 0x9e013802d03c5 0x19e239ecbc10821 0x30b23a0c60d0c16)) (q (w 0x271c45347498e42 0x1a7c21147658c0e 0x1b7c36e84670eeb 0x246611581e291df) (w 0x1b7c34f84670ef5 0x154278496d8dba 0x13c61e68dc480ab 0x1b72033c09b00cd))) (q (q (w 0x2c1a350c6a10612 0x29a4c8c5ef0c82 0x124c24f8499003a 0x29e03c858302ae) (w 0x14643bb83e10e85 0x1d8c3b547778882 0x28761f083e513f3 0x28ec6d283790fad)) (q (w 0x143c3b34a5180f2 0x149443f4adb8a2e 0x2d4e292883a95f7 0x3a724b1c32d12c5) (w 0x299c5874b5b8826 0x1884484832714cf 0x2d7e2928882961f 0x2dde1e483e709ed)))))))) (q (q (q (q (q (q (q (w 0x222a5cfc6211a29 0xec6c14bad978e 0x6240c382e88077 0x2ff6221861c9787) (w 0x190472a4c2d8d86 0xde43734c3d8b1e 0xf9c037840c9893 0x32c633d85a8994b)) (q (w 0x22644478c3d1155 0x33c62f785a899c7 0x33c2679c23103b9 0x1e41b94cf18b1e) (w 0x88e03c822286e7 0x1ec2471c07911c5 0x1e44bf47b180f2 0x26f603c89bc92ff))) (q (q (w 0xd0a4b8c07912e1 0x1e419e434380f2 0x2a0e03c8a82867b 0x18d22e5c0790b95) (w 0x1e44dd463580f2 0x2a7e03c8a9e9377 0x2a6a478c07911e1 0x1e448d4a9b80f2)) (q (w 0xe0e03c83829237 0x2c0a57ec07915f9 0x1e44ad4b0380f2 0x2c4603c8b1092b7) (w 0x5a574c07915d1 0x1e410d401780f2 0x2aa603c8aa88437 0x72147c079051d)))) (q (q (q (w 0x1e4010401d80f2 0x309603c8c248043 0x309a600c0791801 0x1e46554c2780f2) (w 0x314e03c8c529957 0x2bda62bc07918ad 0x1e45394af780f2 0xdf603c837c94e7)) (q (w 0x335a4dfc079137d 0x1e41104cd780f2 0xcfe03c833e8443 0x369a593c079164d) (w 0x1e46d24d0580f2 0x241e03c89069a17 0x3622688c0791b1d 0x1e45c54d6d80f2))) (q (q (w 0x360e03c8e1a9717 0x262a6c4c0791c89 0x1e46db498b80f2 0x21a603c88689b1f) (w 0x229a03cc0791c49 0x30f43f74da5971a 0x369e0c387eb1002 0x2f4a6dbc2330c39)) (q (w 0xd2c54f4dbd8fce 0x37f6463840c9b8b 0x1ee26decdbd1115 0x4041774e09802e) (w 0x20946de883a9c27 0x386e13786789b7b 0x3896129824f1615 0x2e225a5c6b31695))))) (q (q (q (q (w 0xd2c1d64b898dee 0x262e56c898a9c5f 0x86e1a68c550435 0x1e72722c16f1a05) (w 0x743d54e558042 0x212735c0170042 0x3a6c211408583aa 0x12ec5cc80e107a6)) (q (w 0x39b62528c91097a 0x3a3641f87ef17a5 0x2d9a705c2a91c15 0x382c4cf4b6782d2) (w 0x129425d8e6d1d1a 0x14b429885930a56 0x39b44504e0b801e 0xaa41bb8eb10392))) (q (q (w 0x14c40078e0b1092 0x11a44724e0b8a5a 0x2e641e98df508ca 0x38ba736c4a50976) (w 0x38be0b582ff06fe 0x3a347178a5f04e9 0x21407982b51b7a 0x3a3e1bb873a9b7b)) (q (w 0xaa4749c38b05d1 0x11946de84cc9d2f 0x9f425d83d31bea 0x9f629584a51cda) (w 0x9bc393820f037d 0x23942de83ed0df2 0x399413747278b16 0x1c9c1f7820f04a6)))) (q (q (q (w 0x12f40628e9b0f4e 0x21425286791922 0xa5c442420f8b16 0x83e15a820e8e4f) (w 0x3a3c52f82f51d2d 0x107c27a820f1d1a 0x14ac042827d0836 0x20040b88a9a841f)) (q (w 0x3c107888b1092 0xf7c266420f9c16 0x5a417c84b284fb 0x2a4c43386e08837) (w 0x3c1bb841a883f 0x2074074841e8837 0x2ac220dc20f0836 0x2a1419f867f030e))) (q (q (w 0x12f4074882505f2 0x14ac00784a506ee 0x207219fc41b041e 0x268c419441b9346) (w 0x83c20d833f0967 0x1184205420f894a 0xd241b9433f88ca 0xeb2442c3b10766)) (q (w 0x9fc144833d06e6 0xd3c1b94885910a 0x36f614b83b10766 0x17f45624e0b8fce) (w 0x5a44424ac58352 0x35ac1e38ac50fd6 0x37400782ff094a 0x22146a38894910b)))))) (q (q (q (q (q (w 0x107e20f800f01ba 0x2a4c1e380dd1589 0x107c45988971ad6 0x3c17f820f094a) (w 0x3746a3887e883f 0x225a442c00f1c5e 0x83c44280dd1a8e 0x129425e841f001e)) (q (w 0x2eac3248a82883f 0x1f4c1bf82970dd2 0x12cc007852b01d2 0x382220fc41f094a) (w 0x2b160108885803a 0x2eae2fe81a51b0d 0x107e252841f0979 0x351e0c4818505a5))) (q (q (w 0x35ae2fe81a51ae1 0x362a404c3271011 0x106c042880501ba 0x83c20f883d094a) (w 0x14f2107c4a5097a 0x83a20fc413082e 0x209229ec52b178e 0x241c1d44e09859e)) (q (w 0x5a4732c8e31c5f 0xb5c16881a30556 0x1b8417f880101ba 0xb3c4454e6d90d6) (w 0x14f4259834d1cda 0x14ac34484a50986 0x243a167c00f041e 0x14f61a68c5518ae)))) (q (q (q (w 0x315e00b80210f1d 0xecc1d6836f120d 0x2c0c48383a49cdb 0x248a1d2ce6d0682) (w 0x129420d890781ba 0x3a5e41a86e09d1b 0x201474b82f51d19 0x3a36252841b010a)) (q (w 0x106c74689371075 0xb3c42486a3094a 0xe3467f420f841e 0xe3622686c6859f) (w 0x88c157813f0649 0x38474d413f90d2 0x16c220dc4a51052 0x1afc30b8671135a))) (q (q (w 0x26b65bc8d9a90d3 0x1b0a746c59d033d 0x12c2664e978662 0x38430781150dfa) (w 0x108c74cc4a502c2 0xbc5cc852d0a62 0xafa74ec4a50976 0x10ec0c04ea18ce2)) (q (w 0x236425284bb1d3a 0x3a74ec20f0303 0x17cc6a74eab85ea 0x5c00e8e549a9f) (w 0xca419787329cab 0x3abe07488309d5b 0x1184266810b081d 0x2e6474e8df508ca))))) (q (q (q (q (w 0x335a758c8d9094a 0x1b0c19382d70346 0xf4c2218d47112e 0x14ac0078d8b1d62) (w 0x129425d88d901ba 0xb4266bceab0552 0x37475586bf064e 0x335c27a82a911b2)) (q (w 0x3ace074882499af 0x20a41c581c9163d 0x11a426688e501e6 0xf4c0748df508ca) (w 0x236425d8b991d3a 0x129466b84b3001e 0x107e3c4841e8967 0x106e1ef8d9d0836))) (q (q (w 0x106c266860f083d 0x3ac42218e97104e 0xbc5cc8e9d0966 0x83c46c84a50976) (w 0x278220dc00f19ae 0x3a425284bb0b26 0x20a220fccd711b2 0xf7c2638d9d1572)) (q (w 0x1872259c827094a 0x13343078b1f8f36 0x3834074841f0966 0x106c20b84f50856) (w 0x12ec0178b99001e 0x335c10788d9094a 0x107e75086be8837 0xd0c45d44b38b3a)))) (q (q (q (w 0x40407d81c30f3a 0xe2c47b8bc305d2 0x21440c8b998552 0x335e755841b1166) (w 0x106c66b89a31061 0x19244ad441b894a 0x23946ba8aee99af 0x17f431085b09d3b)) (q (w 0x3aac48384bc9d43 0x262a758c41b094a 0x130c103498b8d46 0x3ade2958eb58d12) (w 0x209a75dceb30a4a 0x60475d4ebd81d2 0x12941078eb1097a 0x147c71641818836))) (q (q (w 0x25c4314891f0d9e 0xe243f383830c8e 0x106e0738e98841f 0x351c50b898b12b5) (w 0x1b824c5c2a9179e 0x262c06e84bf076e 0x14ac252800f1732 0x262e75581810a26)) (q (w 0x22026a7c1a91a9d 0xba40dc81c90b82 0x37d41c5846508d2 0x6042778517109e) (w 0x2144068eab0552 0x307c4444e999316 0x262c0c085091d32 0x6042848eb49317))))))) (q (q (q (q (q (q (w 0x37d24c5c98b0a56 0x3a6627785130a2e 0x1b826fac4ef1be9 0x2f1c4184eb18836) (w 0x262c0c0852b0a26 0x36f617c8dbc9d6b 0x3ada6facdf50301 0x3ad44128ebb8a12)) (q (w 0x231a4c5c98b0302 0x214275ac3df1b3a 0xcc41d1827704e2 0x5a40b3883b0f7a) (w 0x44408b80f70056 0x382a138c84f02b6 0x7244404e0b85f2 0xa7c33a8bcd0b76))) (q (q (w 0x382c41d83310582 0x119423484cd01e6 0x3acc25f82711d32 0x213c4c582b5094a) (w 0x6042898085101a 0xa04146822284e3 0x33dc07486e09c17 0x14ac5d6498b9316)) (q (w 0x9c6138898b1112 0x4dc046811d0445 0x1e724c5c971027a 0x2eb640c88470c7e) (w 0x9c60c08ebb04e1 0x16741188713033d 0x19c401886bd0dda 0x3d453782c1058a)))) (q (q (q (w 0x3aee04280e901ee 0x20fa6dec1771b79 0x6a471f4ebf9b3a 0xe1c1c082229d83) (w 0xbbc762c9f51d87 0x170447281b9112e 0x13340798d791142 0xaa4400846508d2)) (q (w 0x3b262c58d9a9d8f 0x20cc7558ec71bed 0x21440d84ef094a 0x9c40c085130a2e) (w 0x7242e088a09bef 0xddc07982ef0372 0x3a642328469099a 0xbe44358181094a))) (q (q (w 0x3a6604282711036 0x3a52765cd9d1141 0x21ac2528df51d76 0xcc40c085170a26) (w 0x37dc1388e991092 0x18fc4c387a29beb 0xbe4154834d165a 0x37de42488b31066)) (q (w 0xbe474ac1770749 0x1b8474a888a9d33 0x212417c8df701d2 0x200443580851036) (w 0x1b861388df51166 0x37de2988eb11bb1 0x3743bd8441097d 0x13bc25289231d8e))))) (q (q (q (q (w 0x21ac042881b0302 0x3aac1388df51166 0x9c443586e11bee 0x2c3c44b4eb18302) (w 0x22cc2848b9b07ae 0x6044358df71bea 0x3a425f83c704e2 0x1b847588833094a)) (q (w 0x474717418184e2 0x1b861a9890e84e3 0x15b247dcaf511f5 0x307c5cc46058c0a) (w 0x243e2898509001e 0x207441883790dc1 0x1814289800f121e 0x3aac17c881c8dc3))) (q (q (w 0x1b8600786e1121f 0x106c30785b7097d 0x117c6ec441b894a 0xee40b0841b0ade) (w 0x181437088bf0992 0x4fa20dc181094a 0xde41d5827f0512 0x132407b84f6827f)) (q (w 0x33dc25f80f5094a 0x142c25280e9117e 0x60420d82e30a22 0x13de28f8b6a8837) (w 0x199a2dbc62911ad 0x256c70586058c92 0x1b1c364844b068a 0x38fa1a2c6a30c4e)))) (q (q (q (w 0x362c43f46e18346 0x1f4c6de48d7904a 0x60445f4b99903a 0x3cc15488fa9737) (w 0x23ec5cc882491f7 0x3c487841b1736 0x22fc07988fe91f7 0xe7e5d8839e91ff)) (q (w 0x81a47fc18111fd 0x142434484c30aa2 0x23cc0e488c69733 0x23fc45f80f30992) (w 0x23fe0078181094a 0x209c33c858b1051 0x1ba46b586970c82 0xf1c1378b0d150a))) (q (q (w 0x12f425d8bdd01ce 0x129426480510772 0x22fc2a880f50fa6 0x2e6c28482069737) (w 0x20941f585510716 0x1a2426188ff1d56 0x3c47d841b0302 0xfae2418410840f)) (q (w 0x23ee4408d9d10fd 0x13241ef83e5079a 0x6042528eb3097e 0x2144068207056a) (w 0x2e6425e441b8836 0x81c20d80e9094a 0x106e56d84ba840f 0x17dc320828d0cc5)))))) (q (q (q (q (q (w 0x2e6600e8c5691ff 0x217a5cdc3e51141 0x2ec66bc86830bee 0x3aac1548d791735) (w 0x21440d80f31066 0x60445f84a50992 0x3b2c51a4b9b840e 0x3a425f83df07ca)) (q (w 0x60425284c91736 0x60610380851036 0x108a103c2a91af1 0x2d4470e860f08be) (w 0x14cc08480e70ade 0x14cc45f8b9b8772 0x307e25281811296 0x334262bc923108d))) (q (q (w 0xee42998e3d079e 0x142c25f84411296 0x6042528c1f097a 0xee44488766983f) (w 0x38445685390a6e 0x22460c0869901ce 0x2aac6dec60f0b29 0x12940738891099a)) (q (w 0x22ec3ca48918302 0x81c63880fb1226 0x3a6c37e883f008a 0x165407080e70552) (w 0x3c2528891106a 0x9c409b48918302 0xd2c14b8b8084e3 0x39925c0c169001e)))) (q (q (q (w 0x40412f4df5823a 0x47408d82230f2a 0xb5c45d81370346 0xa9474d4df78fae) (w 0x2d2c30d8e15107e 0x244c35e824718e2 0x20f41eb8df7064e 0xedc34c84a51b16)) (q (w 0xbb2152c2a90a12 0x3bc3ca81c70202 0x5ac15482a501da 0xedc2ca8b811076) (w 0x129444884bf097a 0x1a644568c1f001e 0x37d409b42a58302 0x1bf41f384cc9123))) (q (q (w 0x129407080e71b7a 0xa940c0881f0b2a 0xd3c13f8afc9227 0x1ee21a7c7d31506) (w 0x4e40a98039019a 0xea413882891bea 0x142431f8377069e 0x20740b88913097a)) (q (w 0x129415287d3104a 0x243c2958c1f001e 0xa5404b4039801e 0x224409983a908ae) (w 0x2eb204bcdf511c6 0x2aec154873101f6 0xb5c0c281a3034e 0x3ec5788bac84e3))))) (q (q (q (q (w 0x2a040e182a91612 0x1ff2138c271069a 0x2a6c152c18517f2 0x115e01c834f82d2) (w 0xbbc08080fb0f29 0x2f3c4ad81c3070e 0x384a448c7d71b9a 0x33c0a94913838e)) (q (w 0x3b0c4898795019a 0x1f5c71f8b2d0346 0x22440b583590552 0x3c22b883b108e) (w 0x115e01c852b183e 0x115c40e8e091061 0x14ac60f86890986 0xe6007890f0072))) (q (q (w 0x1bcc3a98adb04a1 0x1441dc80c301ce 0x1a6436c8467117e 0x115e25281810992) (w 0x21417f816904e1 0x3c01c845701ba 0x19e42da876a84e3 0x1a8475c830f1696)) (q (w 0x31a187c6990db2 0x132436c8467076e 0x119c3b1830f094a 0x12fc26486d9076e) (w 0x22f446c85170a1e 0x31e0c084a50d32 0x9c601c8271069e 0x22fc1af80f30f89)))) (q (q (q (w 0xd3e06e8c57117a 0x70c06783250445 0x1e448982ef0f2a 0x38fc59681a31d86) (w 0x33e44882a90fae 0x115e4ad8ec31249 0x22fc07980cf06ae 0xd3c06388470fae)) (q (w 0x3c0c08271121e 0x8e412840cf8072 0x22b437984c90ea6 0x1a6445f80f70c1e) (w 0x20c211cc81f094a 0x38407382391d32 0x20c211cc81d0fa6 0x243c11c80c71d2a))) (q (q (w 0x33c3e98825103a 0x3c0c08c1f0072 0x31e50e86788073 0x1eb2067c3cf1c8d) (w 0x220211cc0fb0202 0x2c1411c820707ca 0x604299800f1d56 0x285c11c845684a3)) (q (w 0xaa43f38dcd179e 0x3cc103888084e3 0x94439484cd1cae 0x235c13888890b2a) (w 0x3c04284a51d56 0x9460c08533109e 0x9c607080e70df9 0x12fc5bb84031cbd))))))))) (q (q (q (q (q (q (q (q (w 0x165429b83e704e2 0x60425284cd0772 0x115e491889e869f 0x248c44a4595840e) (w 0x224611383a28ea7 0x10440ce810f045a 0x108c389843d180e 0x1d4c13886ed0976)) (q (w 0x38407383e716ee 0x14e429b8085094a 0x6047558d8b0772 0xd3c20a8039001e) (w 0x1dea1a7c4a5099a 0x354c6de48d78882 0xd3c0c0810b01ce 0xb5c08e8900921f))) (q (q (w 0x5ac5728343026e 0xedc6de83d71a8e 0x243c46c84bf0a12 0x9440c0852b094a) (w 0x3c755834f01e6 0xe74185873e84a3 0x1c8436b86d30cf2 0x115c72b88e50b16)) (q (w 0x21425281090ea6 0x42607a8eab098e 0x236425f83b711ad 0x362c10382510212) (w 0x12941a780f31d56 0x14dc299800f0072 0x33a084c1810a72 0x14dc20a80f501ee)))) (q (q (q (w 0x37425f83b70a72 0x4260848181094a 0x9464ad825903f5 0x31a185c2550c79) (w 0xee425286990a1e 0x108c073860e818f 0xee434c88ad0a1e 0x129425f84bb0992)) (q (w 0x16521a7c181117e 0x3cc75584bf01ba 0x22fc1f2834f094a 0x6042528e3d0992) (w 0x9bc3b48dba88af 0xf3c1e68b770c1e 0x3c1f2845701ea 0x132402883b90912))) (q (q (w 0xe408488bf094a 0x119c1a741098302 0x60425284c918d2 0x14cc75b8824869f) (w 0x60425d85090212 0x183c2664457894a 0xf244f084231d6a 0x115c40f84a5079e)) (q (w 0x21440185370a72 0x175a22bc1090302 0x384433c86370b12 0x10f40e48cd10d3e) (w 0xf7c40f8411118e 0x9bc3bf8b5b0992 0x2e6c073810b04e2 0x12fc25d834f0186))))) (q (q (q (q (w 0x4240428803103e 0x129426480510912 0x60401c8457117e 0xe475a89e08073) (w 0x200c25284570992 0x33d201cc0850212 0xe6a084c039094a 0x160a1a7c6db1c86)) (q (w 0x276c11144578926 0x2e5c1cd45959d86 0x61475087fc8c7b 0x2ddc15180c68da7) (w 0x1332063c3cd076e 0x14dc1e780c71b7a 0xedc2528699115a 0x8c40188e8c818f))) (q (q (w 0x1cfe19886bd058a 0x60401c80c70211 0x1d4e0b589be818f 0x129401c80c71345) (w 0x14dc29988d6818f 0x4241db81810a72 0x129401c89a3018e 0x240658183ac818f)) (q (w 0x38c07586f315b5 0xd92487c4bf0976 0x1c5c3a8830f0e7e 0x143c56d87450ec6) (w 0x95434c88ad0972 0x1446348467121e 0xc3e2528cf70992 0x1a8407180eb1c3d)))) (q (q (q (w 0xc3c4a084bd1b52 0x1324634805104aa 0x1a6445e8cf7117e 0xe40c08085094a) (w 0x3a6444f430f818e 0x1cfe0e48187107e 0x1ddc39f869f1aed 0x32c239fc561076e)) (q (w 0x243e65085fd0c42 0xd8c3078c0d1c21 0x11041db896d0eee 0x60471e83e5079e) (w 0x31c45f84a50992 0x3afc54447778ac2 0x248c17c873e9247 0xf7c07984b907ca))) (q (q (w 0x1c9a39fc4a50992 0x1cfa470c56111c2 0x31c0c088bf0eee 0x1b7a187c109061e) (w 0x142c668473f951a 0x38f41ef83e511f6 0xf3c1e684a50992 0xc3c0848441076e)) (q (w 0xe41718181018e 0x8b40cf400f801e 0x31e21e840a8073 0x2262084cc53075d) (w 0x1e342de80fb040e 0x9bc3928025037e 0x182410882130e16 0x20ac409885b0c16)))))) (q (q (q (q (q (w 0x1e340778b048303 0x367444c41bf8182 0x1fec1ef83ed111e 0x407b819d099a) (w 0x82c38581810e32 0xd7c48981bf1026 0x183425286790db6 0x214409860b0c12)) (q (w 0x606007882b1d56 0x6e40e485bd1131 0x167a0dfc60b0c12 0x3674447820b879a) (w 0x18243038ded1132 0x21400788130c16 0x204c0df8e9284df 0xaa40c088ab010a))) (q (q (w 0x606007882b1d56 0x22fc07981bf05d9 0xc3e042800f1026 0x144c42087531105) (w 0x181c35e86bb0662 0xba221ec60d0fe6 0x3a4445586db06be 0x204c0df86090c1a)) (q (w 0x14cc74988aa8e17 0x1c6438588828e33 0x204c0df843d114e 0x183433c829f010a) (w 0x3c25281810c16 0x183433c829f061e 0xc3e007860b094a 0x9bc1ef8e7d0999)))) (q (q (q (w 0x183433c81bf053e 0x214409860b094a 0x22ac36d835f001e 0x229c30488831d22) (w 0xc3c17c8841192a 0x18340c080851026 0x2f32137c00f0c0e 0x1594455811101e6)) (q (w 0x6fc14f826f0a66 0x21407488131346 0x182c252860d0cf2 0x22aa0c0c00f0302) (w 0x22fc36c80f3179a 0x19e414f81bf0302 0x182c304860d094a 0x3e042800f1026))) (q (q (w 0x39b44dd827f1505 0x1f4c4fb87f8810b 0x3b0c6454181830a 0xaa41688a170686) (w 0x40407d886484df 0xc3e66f85d284ff 0x10f60078de9105d 0x9be007818104dd)) (q (w 0x129445f8b9b0991 0x1c661198b888e17 0x144c523477784aa 0x244e443816111f7) (w 0xe1c76183430dc1 0x71c13f82ef0dc3 0x9bc07680ef10ca 0x942491c00f0ff2))))) (q (q (q (q (w 0x1b841744251859a 0xb3615483430386 0xb3453b8aff0fdd 0x38ac3d542cd81e6) (w 0x3b0c3c882e90392 0x68c154818d0202 0xb3450f8ec118aa 0x248c13780ed01de)) (q (w 0xbb40c386e084df 0x248c154826f1446 0x142446c426f887a 0x10f67288202859b) (w 0x1a3a370c9691049 0x69451245f98bf2 0xbf417a882e9247 0x3772137c00f04de))) (q (q (w 0x244404b496d8a12 0x174204bc34b1176 0x147442c49118c8a 0x160470284931347) (w 0x26cc08c49db8b0a 0x58c4fd41198446 0x289624f8586943b 0x2a06352854f1855)) (q (w 0x37aa55dc54f10b1 0x22bc1ac89371502 0x153c22b4a8182d6 0xa04325866695e3) (w 0x2a0257ec95b0d8a 0x155c42c4a818a4a 0x2d2e03e8b7a960b 0x2dee31085fd0b55)))) (q (q (q (w 0x31825c0c44f07b5 0x1fc42d54b898a26 0x25be4b783da9737 0x16b42d580410fe1) (w 0xaac0d182228fe3 0xd0c155c2d105ae 0x2d2e1458b4a975b 0x825e7c0ed0f59)) (q (w 0x2072606c51d0a46 0x47c42c4c1f86a6 0x315e0ae88d29857 0x2c42630c5251a79) (w 0x5dc0424c419882 0x2bf62498afc9917 0x1fc266fc2a50fad 0xf9444e858f0be6))) (q (q (w 0x268e29189a28be7 0x2c1267ac58f16f5 0x2b043f84b058abe 0x30344424ac19a2e) (w 0x1dc20748858a3a 0x354e2c783f89a2f 0x2b126bbc5890b3d 0x10f26d4c51b0a42)) (q (w 0xabc46784771c16 0x10f60e48d791762 0x2d3231ec3630c79 0x18dc2ea4b4d878e) (w 0x36f608d88649b77 0x2cda6c4cec31b11 0x2a2c1e04ded8062 0x131e26385be9beb))))))) (q (q (q (q (q (q (w 0x1c226fbc4c309cd 0x12fa704c5170a1e 0x229430e45998b32 0x385624c83da914b) (w 0x36e42a2849910b1 0x5ac27485870b02 0x130c13789930a12 0xe1c1784e1f801e)) (q (w 0x3c70f88869c57 0x35740078845115e 0x3c457826f108a 0x21644d18d3a9c3f) (w 0x5c44ed85450a9e 0x276e26184e9001e 0x9bc4ed84d3110d 0x142435d44d3801e))) (q (q (w 0x3c26988ae93b7 0xbe464544d39c3e 0x134e6f484d29917 0x12fa70fc33114dd) (w 0x154469e4e2f9626 0x17e617e85f89c87 0x2382723c4930ca9 0xf7c6dd48e1871e)) (q (w 0x394645a889c9b77 0xb04161832f033d 0x30ae61581529caf 0x235e25f88d70979) (w 0x88a72fc1d704dd 0x39b63678e658c52 0x39f6650867b16f5 0xd1c4b88e0b1acd)))) (q (q (q (w 0x2c7058470868f 0x21642fe8621068e 0x88a1a3c5270a3e 0x1a0c15784719222) (w 0x22c2746cec305e2 0x3a562958533178e 0x3a42528a27121d 0x224c3fc83471126)) (q (w 0x134c0078e5f068f 0x8b4386426f84de 0xbe40b483a489a7 0x1a8c09f4a278ff2) (w 0x103a09fc2f9074a 0x149c27b4e5f891e 0x3a6e0c28b7a89ef 0x3a425285931511))) (q (q (w 0x1b3c30b88209d57 0x11d423685829043 0x2b362478acc9d63 0x3ad62fa85fb1119) (w 0x327e00f8189193d 0x1a8c372847b1671 0x1b861f286e09d6f 0x237a75dcddd104d)) (q (w 0x1fb440e4ebf8b26 0x3b1e0af8d4a8fdb 0x2fa2639c2fb18e5 0x33a5f4c2fb069a) (w 0xa3a765c5390a6e 0x5b455483b10682 0x5c4539416d86ee 0x24021d8c7eb0683))))) (q (q (q (q (w 0xedc06749019786 0x392453583b0819f 0x3a425284c309ce 0x24021d8c2fb0d22) (w 0x3cc1bb817115ce 0xbec53b49019572 0x240648088289553 0x2fe45f485a716dd)) (q (w 0x1a3c2528aa91202 0x130c1d88c7305f6 0xde465543b19bd2 0xb1451987de8b4f) (w 0x28ce1d88eaa9203 0x3662554c07b0919 0x28cc41e82b5059a 0x1fb41d880e91bd2))) (q (q (w 0x18a41b943b18762 0x28ce32186688fdb 0x2162573c6430cc1 0x239c22a8be989f2) (w 0x3adc3278b0311fa 0x34841b98b391476 0xd4448b43738ff2 0x16ac0218d9507b6)) (q (w 0x163c31085ef0b52 0x32ae00582229477 0x19043f287ed0cc5 0x17ac44947ed95ee) (w 0x36560d98d349a43 0x3aae40685e910fd 0x1f3c2f48a150fd5 0x3b362ec81850316)))) (q (q (q (w 0x365267ac1a919e9 0x28ec2d585a9069a 0x203c6cac58f0c42 0x16a2767c5d91966) (w 0x2dec31081ab1a6a 0x1fb458b8d358b1e 0x19ec4c24ed18bb2 0x18844848ab50a12)) (q (w 0x3b4e3fc88e2930b 0x25ca76ac5b11125 0x1a9c51b4ed78bca 0x2d5c3ef4a37823a) (w 0x29c45d04b57897a 0xba20dbcbf9036e 0x7246eb8a7191c6 0x224a5d0c2ff0552))) (q (q (w 0x23f25abc0e916ae 0x2f1c5828b570c5a 0x27944924b05894a 0x2dd44874925874a) (w 0x243e2528929078e 0x249617c88e31249 0x224c0ea8a3b1ca1 0x20bc07484a51c92)) (q (w 0x3dc07a8ecb0762 0xf9455c85e5081a 0x218c4518a3b113a 0x3924449807b03aa) (w 0xec4252882f01d2 0x11ce2a7847293cb 0xec44f28a27102d 0x198c3228b0293cb)))))) (q (q (q (q (q (w 0x20a446f82971a6a 0x176435887d31636 0x10f4487888c91bf 0xe940ad811101e6) (w 0x3c2ec84c305f2 0x1fac4b786d2874b 0x1ac400a81850316 0x1b4c2f083a48da7)) (q (w 0x179c2ec85ed1d9e 0x3b3c46f80e9001e 0x3c2f685e70bc2 0x2c62943a593ca) (w 0x6bc47183ab0017 0xbcc3fc890f869a 0xaa459681b717f2 0xe941a681d505e6))) (q (q (w 0x6a456041b78762 0x2e8444e496f85fe 0x17644b788930bba 0xd340db881704de) (w 0x6de1d887f9074a 0x1b4c4b78ba11119 0x179c2f6834d1d9e 0x6dc00785e10bb2)) (q (w 0xd4c58241b7874a 0x224c1b9889d0bca 0x20bc07484a51c92 0xdce1bc8d8e84df) (w 0x1fe41378817027e 0x2f9c095837c84df 0x9bc47687f905e6 0x4ae0db83b11162)))) (q (q (q (w 0x369c768813f1141 0x6dc2f38ecf0bc2 0x4fe095800f0bda 0x4fc1a889251605) (w 0x17846d388df01d2 0x17b40db85e71d9e 0x225a09fc12b001e 0xd3417f896f0a7a)) (q (w 0x179c2ec8ecf027e 0x6dc095800f0bda 0x1a943218b6a8257 0x8d448b8ab50cc6) (w 0x16ac63285a90476 0x20f441f86210b1e 0x17640ea85e90bc6 0x146c2908b6a827f))) (q (q (w 0xf6c2278d10836f 0x163c5bd85a90356 0x178441e883f0c42 0x20142ec87d70bce) (w 0xec4422800f027e 0x18a447f413f8256 0xdf6313866a84df 0x21141d2c5e7001d)) (q (w 0x20fa29ec12b0762 0x16ac2c786d38bc2 0x18842f688050352 0x3c2ec853d107a) (w 0x4fc1d8812b108a 0x4fe2f6800e8257 0x19ec3538c1d1cd9 0x14f61438a748763))))) (q (q (q (q (w 0x2bc42ea88151d19 0x237e4b8816b039e 0x4f408f809510b1 0x36fc11148ed826e) (w 0xe2c5ff855f086e 0x23fe48f86a3178e 0x3b0c178826312a9 0x177c5ea42638446)) (q (w 0xd6c3248d0a924b 0x2fa4373495592e2 0x189c68583830c8e 0x1fe447e86cb0c52) (w 0x195c685496f8d46 0x289e15182c293cb 0x29d60ee8ec31995 0x31942d582350cd5))) (q (q (w 0x319411a85aa9583 0x2d5e3138de4960b 0x22824f2c62913c9 0x32fa4b9c89712e6) (w 0x27944a987ef0a56 0x28f42fa88fd0cae 0x12d25bac4c30ac2 0x7c0c486870a02)) (q (w 0x1a8c32b89e512a6 0x255428f8c9e8caf 0x1a8c5ba86570d8e 0x17d42c885d912e6) (w 0x25ce2618561147a 0x1b7436c83611519 0x392445a8eb493cb 0x25cc0748533094a)))) (q (q (q (w 0x25ce2618561147a 0x20cc284865711b9 0x25cc41486e11d76 0x130c51e85f50b22) (w 0x347232bc5610d62 0x329c33146e18bd6 0x25ce60e822291bb 0x98a5bac67b0d4e)) (q (w 0x1fac5ba888d1ce2 0x2a52131c6a70cfe 0x15f413485f5039a 0x29424082630cba) (w 0x3b0c249854f0c96 0x18a43138b430446 0x1b2c36786a50d4e 0x1fac43f8ebd059a))) (q (q (w 0x237a052c4a503ae 0xc9c37042638c8a 0x25c41ad82628cbb 0x372424c8d4884c7) (w 0x14642768b430c4e 0x223455c860f0efe 0x214c35884c304c6 0x5ac57887eb12e2)) (q (w 0x1a2c17546e190fe 0x189c24c8e390b0e 0x1dfc28c84ed1686 0x3ad455c80f30c1e) (w 0x5ac1c38af10dc2 0x12fc22083cf12e2 0x21fc75e82cd097a 0x29432e87eb10a6)))))))) (q (q (q (q (q (q (w 0x29632b86b1094a 0x17d429283b11b69 0x249c2cf42cd8fa6 0x3aec2c583b18a12) (w 0x17ac4f082cd1052 0x2b9c6d442cd904e 0x1a3413186c50aee 0x37f43e984c30bea)) (q (w 0x20944f0807b059a 0x195c05288270bd6 0x98e48b8dc6814b 0x2ad433d85a90b56) (w 0x28f2166c5fb0c42 0x36642fd84c30a4a 0x1a2e76181568caf 0x2e62052c6570149))) (q (q (w 0x195c40746c58d4a 0x32a2052c0a50332 0x17ac2528e31194a 0x66643188a3079a) (w 0xf342f5865d1041 0x6660cc88870a4a 0x16a42d5823b04c5 0x18842f7858f18ca)) (q (w 0x129474a88b484c7 0x224c131889d110e 0x29441788170332 0x12fc1e38b0e8caf) (w 0x149407484a50cbb 0x205c32b81991126 0x32f2052c0a5105e 0xf1c59b41998bde)))) (q (q (q (w 0x1b8676187b08caf 0x1d603a815d022d 0x1dfe31685270d8d 0x295a410c06b0229) (w 0xa8438448df82c2 0x249e2848d04922f 0xb6254ac1cf1c55 0x63c15f464f8c9e)) (q (w 0x36428184b495cf 0xabc4c0832501b3 0x140e03781e0864b 0x3a8a103c2f5040d) (w 0x62c74d4ba182de 0x2cce1dd8b3297ab 0x1c125f4c55d1849 0xd0c08c47058456))) (q (q (w 0x21617c80848233 0xaaa5d6cd471759 0x351c4bf42ab98aa 0x2dde1dc8b7692ff) (w 0x1c4204bc2ff012d 0xdfc1ff47118cfe 0x946164825087ff 0x23ba164c5f70879)) (q (w 0x1c1c4f1443d8772 0x278e2ee8dee91df 0x25a5a5c1671695 0x1c1c21e409782d2) (w 0xe161c28c00887b 0x30061ac85251675 0x300264fc4c318e9 0x29464f82f714d6))))) (q (q (q (q (w 0x1a9c7324c019bd2 0x25c4353c6cb0d9e 0x32a60ae8d22994b 0x2aea65ec67f05e1) (w 0x39241a34abb8a8a 0x3004052882f094a 0xb2423b8814868f 0x1b32164ce211b3a)) (q (w 0x32c628483c71962 0x300444388df0255 0x362c2f9894a9997 0x129474f88930352) (w 0x205c1a38c011162 0x17ce60088871996 0x300426186b11501 0x16522f9c5f3068e))) (q (q (w 0x342a540cec315a6 0x2fdc3fc896f19ae 0x30041a385f312df 0x5941c287e4868f) (w 0x47c0a941658d46 0x17ce0c982c2870b 0x2b4e2618c750149 0x14cc451870b068d)) (q (w 0x31d656988871162 0x2b4c63a896f0149 0x2b4e0b5858292df 0x25ba63ac4950b05) (w 0x2cba665c0a51ac6 0x25bc1a38cd781ba 0x126455d40a5814a 0x29666580a492df)))) (q (q (q (w 0x20bc665c0e9068d 0xbd40524d119802 0x241c1a340a59a22 0xaae4ad82aa868f) (w 0x30046658347105d 0x32c425e40a5814a 0x3c2ec84a51252 0x178c4404347814a)) (q (w 0x1c1c3854c01901a 0x2dd45174cb18a66 0x6643e685a9058e 0x1f3c40786210b1e) (w 0x12942f385ed1966 0xe3c182800f0bb2 0x28be05286890256 0x332e2f685e7101d))) (q (q (w 0x27f2688c0a5001e 0x17b440d49fd8726 0x1f8631087e09a3b 0x1f8269ac44907b5) (w 0xf1c3e6895b16ea 0x163c60e86210b52 0x363e34182ea9a93 0x1f861e383590fc1)) (q (w 0x365e2c78d970331 0x36d631085d91966 0x26146da8d491965 0x3b342ec84a51a22) (w 0x2c5a4c2c0a5001e 0x3446052800f1d52 0x9be3f2826f0705 0x217c07983df147d)))))) (q (q (q (q (q (w 0x3c2ec81c91d1a 0x9bc0c58b229a93 0x225c2ed88a084df 0xb1431386149b6b) (w 0x18562ed859b1cd6 0x16dc47f87eb12a9 0x24a425e85090c2a 0xe2c75b800f01d2)) (q (w 0x2942528bc70aae 0x209c2ed88288b6f 0x18542db8db48c2b 0x16de052800f1a22) (w 0x223230ac9031101 0xd7c36f48ff8bc2 0x1754341863705e2 0x132c1ef80f30ba6))) (q (q (w 0x21fc265c5331296 0x176425281c9074a 0x16dc481c985001e 0xe9405245b7814a) (w 0x14240b78a249a23 0x13a465484bd0f7e 0x1a2425284c301d2 0x4ac68888270b6e)) (q (w 0x23fc00745b7814a 0x16de05285b71a22 0x163c4918bd51a91 0x3c2ec85b7130a) (w 0x27143354923814a 0x3a82688c3a304d6 0xc9c1e382c5031a 0x26142528347097e)))) (q (q (q (w 0xd1e2db80e90c42 0xd1c2dbc5e11051 0xd1e052800f1246 0x39aa491c26f162d) (w 0xd14685847b0a02 0x35265fb87ef184a 0x342c23d85011685 0x176c3f58c25068a)) (q (w 0x36d46f88bf71a92 0x3c15489230b22 0xd161a38985014a 0xd122c8c5e710fd) (w 0x252a481c0a51206 0x58449481170806 0x18540958923894a 0xbd448380a5001e))) (q (q (w 0x240c1a28347130a 0x3a8433d87e08257 0x129409581a916f6 0x249a095c347130a) (w 0x217c59584bd0316 0x129451f83df1746 0x3cc052800f0bb2 0xaa4174835f040e)) (q (w 0x26141a382f50392 0x2e8c6a382aa8fc3 0x28fc3f083df01ba 0xd1c17a820701e6) (w 0x88a155c345130a 0x24da1a2c95b16c6 0x1a408980f300f2 0xd140e182810406))))) (q (q (q (w 0x1e66f982f50bb2 0x1f863f585db0fdd 0x1f8425e850900f1 0x3c25282ab120e) (w 0x26141a382f50256 0x179c47f4079814a 0x200432085d0814b 0xf12155c1870316)) (q (w 0x1f8600e8021002e 0x148433d8ab515fa 0x2f5473e8b7b0a36 0xd1c09580790352) (w 0x19ec3654079930a 0x200c2f588268257 0x23fe0ca8900868f 0x2c4162819b10a1))) (q (q (w 0x70602481c09203 0x26ea348c2fb0d21 0xa141d7490382e6 0xbc2483c353194a) (w 0x9b460d4927853e 0x1f7e2f487de9297 0x2e2370c93d0dc1 0x50e08f81431b06)) (q (w 0x26162a780a102ad 0x36ba4ddc2590445 0x1c142d04afd8392 0x17544678e5c9657) (w 0x231436c835f0c6e 0x132e29984cb0cde 0x2d8e33d818b1a09 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1026920227353051177),(5,9335083931727190958242),(7,8121024599),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,468400752277233669),(28,10773348932546904498180),(29,98967322140813),(38,68725651152941),(42,626464157919780223449618972822),(51,7305658333200229924999),(58,35736879530001),(60,2072663),(66,106114214805664),(69,62871706577752443080212613),(75,869294245227544724),(76,5476443726140886613743508215889926),(78,1010191112170163811342143209504),(82,126459139006569),(83,557140121178959017240054464662),(87,127557308907629),(88,454899300049461268),(89,563017030409134125),(99,468425493705179204),(103,3911115110478472429574),(108,14363025563),(109,14429888659),(132,7121298999747663904928),(140,1148517422460141730),(144,1126021967399051411),(149,139103456428220),(157,9187550532977523703905),(159,8120885289),(160,7674705805214861066376),(161,557121380430376494989277462661),(178,1148557008704020642),(182,1139516820946174097),(189,1842008535035191302),(190,140204712763580),(191,121504558719036),(192,89620130758708),(193,968375086901174407),(203,468429893160738821),(204,129757876101284),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773348927599370608644),(218,810742502202318980),(219,9335065932723052347456),(223,92919940604008),(224,1324114368627269641),(233,1035923583082487942),(235,6778708021),(242,69827377856572),(244,68727664902221),(246,2109625644049131934415444317880324),(249,4612176961917619044372),(251,468427692728123400),(252,126457663250599),(259,127005741097110),(261,59380608049250),(262,1139534412930908308),(263,9408979019704269529184),(266,1806001728584532012),(269,76472970675218802156044448),(270,122602459422802),(271,999917328065298598),(272,106115221438609),(273,102266259734690),(284,123155436830816),(289,1067474069577007252),(296,5131922579947303091869184766943368),(301,68009752131199995640807559),(303,101167217893526),(305,1139537714687148200),(311,140204712976553),(312,224854557237254),(314,7084364967106554347584),(315,35738154803217),(318,109407246106646),(319,136349576364152),(327,869296994543485073),(338,106115020120188),(339,12027736550504854511622),(341,127558852305022),(342,3173137230899041058820),(347,5922721126019523290836145675747332),(356,8523427204028574277794),(358,139104932896956),(359,17114579119),(364,1071984270167023791),(369,6174728245),(389,1648378493358686271),(391,8560329705974331129990),(393,7084112741335347060789),(394,722988418703555085364703068164),(396,9298023808193998979227),(400,124258908332187),(401,292766963879641105),(402,9224389968031057936571),(414,869298644079460514),(415,57180980633668),(416,1139534413736378530),(417,103915996954786),(418,9335043392732535292066),(419,1026919682362122292),(423,906210496653136089734894305340),(430,140203706269883),(436,174830805057599),(437,4501460462632102674469),(441,1148557006153949346),(446,1139538263033880752),(449,140200551743650),(450,999919526551486614),(454,1139548159443869901),(460,855786744276238478),(463,257522661737749244834262409248),(466,8121000023),(472,76471494534826903252738116),(474,80273342496835),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,38387232118904810627211272),(490,105561505751093),(493,13691822212),(494,15302434948),(501,114905944981512),(503,1648386740299874350),(508,140204444541154),(509,126457663250566),(510,126458200121478),(511,140202632290466),(522,5838651412),(525,119688268305293361396875330),(527,563000534983155748),(529,15053020595190753755202),(531,923326993851793540),(533,68726725271643),(534,932334193106534532),(536,109408386940969),(537,986377388634980484),(538,13691822229),(539,119860593524899),(542,15053115172981817532478),(547,118210252128422),(555,1013431976714690720),(565,57179973926953),(568,70126220951326327857004706),(569,8302007724501015724182),(580,69825297129531),(582,3556950024),(592,6789217039385266790497),(598,6912925715),(601,37782953708079374922121269),(602,119861130453138),(611,31435871780664538833403927),(613,8560329672983143260247),(616,4649056922773817245740),(617,37480611406061045989883941),(619,69521167678161807784345734),(620,14966907031),(632,9334597492382785511465),(635,1139532215585603648),(641,468400752277372935),(643,9224385468831423414426),(670,936844940499099784),(671,311992929939422362203222278210),(710,213861857525859),(712,1026943868463816800),(714,8191138089631076319382),(716,454917993693224980),(723,1148557006153908386),(731,1035926878462746676),(738,131407277514886),(741,1013422079700615318),(761,238718270792957957),(764,16711999657),(770,1148547661311639727),(775,1842020080779714564),(776,68726724976693),(777,55615273738284145050394711),(778,8486529217774857560160),(782,1639370194458083372),(783,110016824845891427021455428),(793,441397847553171506),(794,9298230997419579539660),(798,572024227247915055),(799,12953395335),(807,1148545463832322223),(810,1144045712428351662),(811,108305922301972),(814,9335083946563483377684),(815,88515048620080),(837,8191129076934129139854),(840,16711876801),(841,136904768684201),(842,752167665607172197),(848,69825297096763),(851,1139531664621682850),(855,1144052860663316666),(864,468412297619251205),(866,9335183018066892357672),(873,1035933475532513344),(874,4685972948162437439538),(880,127005942448278),(886,1751936540138848260),(887,3557031944),(888,1769950938648330244),(889,1787965337157812228),(890,50581091942420),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,7748447747163028619411),(896,76473819184912146277613718),(898,4575283464424686755886),(899,8523702366),(900,262470492037476332793191841836),(901,4685950429615350276117),(902,37480611406061045989883948),(903,1044962122311188615),(904,1130504671607119966),(906,3219749),(907,3252517),(908,32947139582506186584784942),(910,3350821),(911,572024229395554336),(913,3252519),(914,3285287),(915,12953395360),(916,3350823),(917,1769972931565568044),(918,1787960941393371154),(919,1783483730447679532),(920,869295895099048086),(921,1819512527466643500),(922,1842030525603495980),(925,140203236507838),(926,17614380552460606341468262458105921544),(927,2576121063724932449364843182899244),(928,7181320242),(929,14352044320389790793794),(930,14499618272979467206722),(931,14794766178158820032578),(932,118478567704390695104086022),(935,3350845),(937,123708011643042),(940,3350847),(941,97313289150526),(943,3252551),(945,14942340130748496445506),(946,138546988802140),(947,14610298737421724516418),(948,224307217989731),(949,222108194734179),(950,1139510223473770644),(953,3318097),(954,123315119627687931564097602),(955,274855635860936928313903366196),(956,3219805),(957,307041169819187842248950251586),(958,3318109),(959,139105000005837),(962,3318111),(963,101166815166614),(965,3219821),(966,80273342496875),(967,756685010740740136),(968,1026900988382969956),(970,864771401797632064),(974,1134987379439861884),(977,1143994578694602878),(980,963850593599782998),(981,1035908187637710950),(982,1008886589873487968),(983,101166815191190),(984,1040435979876663446),(988,810728206269186100),(994,104465752727702),(998,9335097462319832539309),(1000,68725986967572),(1002,122060220809414),(1004,991299),(1005,54429382639636),(1007,4464598510126361813012),(1008,124809201172684),(1010,140204712976574),(1012,490949539357368390),(1014,9408979015856448610466),(1016,1044961022799282325),(1018,1031448572636463213),(1019,77077802650529023699435670),(1021,58830852235300),(1023,563007134804353069),(1028,69219341984068278789578844),(1034,117661570228375),(1040,22542136033287),(1046,14905203422929881440260),(1051,3837377668281373466660),(1057,13221158932),(1062,3837377668281373466665),(1064,2150098844208105591415719610859524),(1066,2150098844208105591415721020260358),(1068,1117012568181407864),(1070,563003284097843253),(1071,1044962122311188649),(1072,1071984270032773325),(1074,1116972980930379896),(1076,574473396463276071850569334837),(1078,17282012711237326575327518455906025508),(1083,722988418740655753939327975428),(1090,8302030241950336450612),(1096,292766964148117536),(1101,14905541226988472623148),(1106,32947139744644019507281964),(1108,67102983902946036691419280),(1110,68727664730189),(1114,56631157776466),(1115,101167217877125),(1116,104465954152598),(1117,846777897163497605),(1118,69827377741886),(1119,6308945942),(1120,779213455983067284),(1121,8389435469),(1122,69825297276990),(1123,1035926876180766772),(1124,4026966066),(1125,56631157776406),(1126,563003286044123168),(1127,1071984270166614182),(1128,140203706269907),(1129,2147663889),(1130,1013432525396541492),(1131,307041169819174327052021547028),(1132,6174728212),(1133,846776246486589580),(1134,71939646349011352927617092),(1135,53330676359188),(1136,1135030814108885116),(1137,106115691282594),(1138,495453140528439366),(1139,140204712886460),(1140,1116981226327769152),(1141,12950091770787864870978),(1142,614084758006532751171349807224),(1143,38387896237737305700835372),(1144,1148544913472061602),(1145,140200081932438),(1146,57181383393316),(1147,140200082030742),(1148,1139538264443338948),(1149,572025878663061536),(1150,140204713017532),(1151,76472675126447617643716628),(1152,2150185501824687082370019671310342),(1153,869295894964748433),(1154,1130525566757953686),(1155,9335043399330678718624),(1156,139103590645948),(1157,572025879535558743),(1158,103366442524819),(1159,76473007568706949575123106),(1160,1044962122311000230),(1161,74961665529477910917472321),(1162,468429891147554852),(1163,2150158270771006118239079124811820),(1164,4021858607171692167176),(1165,105015844151461),(1166,139102986543292),(1167,16980222140),(1168,1071984270166769833),(1169,572010484829003796),(1170,486445391383175204),(1171,104464745938995),(1172,5839028244),(1173,69825498669118),(1174,1139541563179573456),(1175,21104030009139818081447655068085469228),(1176,9335052421375286984858),(1177,37386952409108),(1178,4563820564),(1179,139104999973045),(1180,1144045712428294318),(1181,1139538263033618601),(1182,12349366422),(1183,1071984268623085677),(1184,69827377725500),(1185,572025878327337013),(1186,1017933926738911410),(1187,563000534983155732),(1188,45633759518740),(1189,571992889958408224),(1190,13540387581146570522690),(1191,274854729019115366590001463342),(1192,53332622712849),(1193,140204713033950),(1194,140204712632482),(1195,9408875429213171417238),(1196,2150190453584585897409895756611588),(1197,1139514621721690274),(1198,130300517498940),(1199,15302434981),(1200,1148555359436914878),(1201,68723436593188),(1202,101167217803412),(1203,6778749010),(1204,69825498636358),(1205,16980336855),(1206,14831886423),(1207,1117016417612996728),(1208,139100905914530),(1209,8560329705972452130978),(1210,468430992873545735),(1211,9999974468),(1212,130300517498972),(1213,486445941139333188),(1214,486445941139406916),(1215,101167217688724),(1216,137454121795771),(1217,124259512541371),(1218,8301967182756507205777),(1219,139100570427539),(1220,3837377660034230853670),(1221,76472675441733133845823633),(1222,139100570427525),(1223,1139534965237235890),(1224,140203236565190),(1225,68725651284021),(1226,55531914207268),(1227,55528894308372),(1228,140204511707351),(1229,572010485164728385),(1230,7084360425570017443892),(1231,125357211033664),(1232,1044961022799618244),(1233,1117016417478754424),(1234,68725987065921),(1235,8781695134059420057773),(1236,1071984268623323309),(1237,130857454665901),(1238,88859885128367218314510359),(1239,136901815607429),(1240,1044961022799618212),(1241,1148555905367113890),(1242,106115221569686),(1243,1071984268556165296),(1244,120411020517526),(1245,860289795288826018),(1246,106115221553314),(1247,106115221438624),(1248,10133700616),(1249,454892702174330888),(1250,114905475416096),(1251,69827377856604),(1252,70126147164337935236415580),(1253,6778748948),(1254,106115624304824),(1255,122060287959238),(1256,16712007873),(1257,53330676187144),(1258,55530035380265),(1259,57181383213064),(1260,454896551270432809),(1261,121504424476780),(1262,92370050818182),(1263,103366442524836),(1264,125356405727284),(1265,60480052568151),(1266,2576168108166656024956687278940204),(1267,563017029805252677),(1268,14647138180723541983236),(1269,57177826205734),(1270,1017928977325973682),(1271,114905944997929),(1272,6174572597),(1273,105011884277870),(1274,125906430894253),(1275,136901345706132),(1276,262474119626695511910847709250),(1277,53332488224785),(1278,4538191810746502094868),(1279,7084360464604760604712),(1280,68726725246996),(1281,4612172464368527114300),(1282,57179302821929),(1283,91816133959767),(1284,68725651431484),(1285,68725651308604),(1286,6778748981),(1287,1126026365982359730),(1288,140202498285778),(1289,9194176532),(1290,1139538264443338916),(1291,828761849185280148),(1292,3557179428),(1293,8707709976289488437393),(1294,53332488495121),(1295,136901815607460),(1296,11275468809),(1297,136901949825174),(1298,1013430876934242449),(1299,29139474219027),(1300,53331817504836),(1301,57177826205732),(1302,140204511707358),(1303,139100637429847),(1304,122606351818844),(1305,1044962121103302832),(1306,139653278580805),(1307,139100973138107),(1308,6174728260),(1309,9335092958717990568104),(1310,136904768749782),(1311,5839044630),(1312,1121513967375269952),(1313,117661570228358),(1314,2751725590),(1315,572010485164728352),(1316,29139205685253),(1317,1067421839351357493),(1318,117661570228391),(1319,7674638263316085088398),(1320,1148557009173708864),(1321,7674624745369370738828),(1322,6510329873),(1323,2751725588),(1324,55528894308390),(1325,9371909852130196578344),(1326,113260906021007),(1327,1040437078246555688),(1328,999887088206897294),(1329,68727664812092),(1330,16712007861),(1331,626468994951359367653427159060),(1332,130857454641328),(1333,16711983288),(1334,136904298913976),(1335,4563894325),(1336,7121271972651402051746),(1337,1139516820946174112),(1338,455613924244684047221216583716),(1339,16711999672),(1340,8117414164280642797713),(1341,1013430327178879174),(1342,118761685827731),(1343,1148555359034204353),(1344,8191129076934129139857),(1345,106115557081250),(1346,140204511600830),(1347,572024229798330447),(1348,1026926273660190740),(1349,109413756452999),(1350,314470321470415540720478142508),(1351,468430992404308006),(1352,136904701575352),(1353,68725987008532),(1354,127005539819670),(1355,69521019982594984262156422),(1356,752161617890566242),(1357,106115020112032),(1358,50583038468167),(1359,869298094524874912),(1360,1026919676925870100),(1361,1013428677844263072),(1362,1013428677374484640),(1363,101167015452695),(1364,3557105686),(1365,1581123),(1366,1040435979876712623),(1367,1126004373065261234),(1368,1148524020201046182),(1369,846777897163235461),(1370,139105000005820),(1371,103908211408944),(1372,56630687973398),(1373,1117016417612955768),(1374,140203706310846),(1375,9408911461310067622054),(1376,71335183677961895981514920),(1377,140204511650014),(1378,981897982156111924),(1379,9408852906269715513494),(1380,127008962560166),(1381,8449626707038779580580),(1382,468427692124217361),(1383,1040432680938946695),(1384,1130533264211607716),(1385,123709958095056),(1386,7674638261117061832839),(1387,8449437547608159715461),(1388,131403989008559),(1389,14610384314611744227394),(1390,495453140528439334),(1391,9408852906269715611798),(1392,1139536614974324900),(1393,1017928977191755954),(1394,999900284091367574),(1395,270245118056177705),(1396,9408668239440653861014),(1397,8301827554674377588872),(1398,8117414159882596286597),(1399,544992186539229222),(1400,123709823770784),(1401,1139540462862303355),(1402,140200686035094),(1403,1148544911525945506),(1404,6494006103054195196039),(1405,1139536064882180192),(1406,8560329705974331154566),(1407,6912925718),(1408,136901949825159),(1409,1139516821281816738),(1410,71335183677961894102442152),(1411,1071984270167023814),(1412,106115020144790),(1413,69827377872958),(1414,1148539963522252962),(1415,9335083946571133788180),(1416,1148539962448511138),(1417,138553766936645),(1418,125355601207437),(1419,1144039658134380649),(1420,63777626147688221615734916),(1421,1026919679208005684),(1422,1135032458745421929),(1423,1837528578062385196),(1424,14160723988),(1425,140203236540585),(1426,140203236565161),(1427,9335065917328412917905),(1428,532369834048249402894339637383),(1429,2515276312909971341079932716826660),(1430,846777897163571333),(1431,9335079445719279796372),(1432,564567155771016743521914978452),(1433,3911083585281550499844),(1434,16711876789),(1435,37387422310420),(1436,140204712902846),(1437,76472970796818191319736488),(1438,752158315597078564),(1439,752191854459879465),(1440,9334975842585475760268),(1441,1026940575633997924),(1442,58830852235332),(1443,118210453504178),(1444,14429986997),(1445,95119098388615),(1446,13221666898),(1447,6510305348),(1448,69825498669088),(1449,1139532214645293120),(1450,140204712845502),(1451,1139548158436196372),(1452,106115490029732),(1453,1567320846489067599),(1454,549493036850495509),(1455,139103052849248),(1456,76472970796820940098805928),(1457,1139535515060002990),(1458,37480611392548597437677612),(1459,10805051408),(1460,981902380201853007),(1461,981897982156210240),(1462,7674638256168252801157),(1463,139104060448961),(1464,6778650665),(1465,1144034165945630846),(1466,9335183032362355490978),(1467,3911115115426409390098),(1468,468430992672219143),(1469,1139536614974103716),(1470,106115624247446),(1471,1139515171947372722),(1472,14832672900),(1473,572025876515348512),(1474,68725986951200),(1475,16912310332),(1476,55617265986634759698915396),(1477,9335115471767049961634),(1478,8389484636),(1479,6510190624),(1480,572024229798355023),(1481,68725651243067),(1482,1148554809681100897),(1483,69827176046639),(1484,981897982156013608),(1485,8560320698773935521924),(1486,8707800048278948495422),(1487,139103590645953),(1488,140202833838225),(1489,127006881996969),(1490,103366241058964),(1491,3837107434709061795847),(1492,108312969494662),(1493,125909249401001),(1494,828761848916811924),(1495,57181383303245),(1496,1040440377923149974),(1497,37480722203628425615786028),(1498,6778486837),(1499,2751725573),(1500,59380608049244),(1501,103908211408928),(1502,743151115872550920),(1503,32038895664264827462058000),(1504,262472305868950137102397882384),(1505,12752191651),(1506,106115490029716),(1507,17114833118),(1508,37782769240639187515318308),(1509,69826370846779),(1510,140199679279254),(1511,8264956578477043122272),(1512,1144020420103487504),(1513,1148539963723653282),(1515,1004420927289540672),(1516,68726456885325),(1517,131406002446470),(1518,68725651284027),(1519,140204712902863),(1520,140204712624301),(1521,572025878461669447),(1522,468430992672809039),(1523,139101174407316),(1524,1148557007630278818),(1525,140204712845487),(1526,17114833111),(1527,968379481457655872),(1528,1148545463832150192),(1529,486445941273698372),(1530,57177356419108),(1531,140204712566957),(1532,139101174407332),(1533,932341890627543180),(1534,1639370194458026028),(1535,17114833071),(1536,8486511172590022500448),(1537,37480722217145821701881900),(1538,269902968788186869195566759980),(1539,468429892825489444),(1540,262470492037476332790708486148),(1541,269902968788186869195566759997),(1542,123709890871443),(1543,9334899274795613192337),(1544,108308875231240),(1545,68725651497020),(1546,57179973910569),(1547,14905446628855839596585),(1548,9408911461862038290630),(1550,127558852821167),(1551,1139514621653680180),(1552,981902380337037398),(1553,1148548762098712766),(1554,1148557008100040866),(1555,1148539963723579554),(1556,8191327264454120087644),(1557,614085362469514625425823940728),(1558,110016861721360227189096492),(1559,21103644601263457654040081686669410348),(1560,6174761028),(1561,468429891281420293),(1562,468430992873914404),(1563,563017029805285453),(1564,106115624304785),(1565,999917878961684551),(1566,140203236565158),(1567,7674638256168252850309),(1568,140202632118434),(1569,122408425186410819356295234),(1570,119688342092277903713206338),(1571,53332622827552),(1572,140204511576257),(1573,68725987065888),(1574,14832672933),(1575,140202162454706),(1576,9408965499558397796542),(1577,106115355779234),(1578,103366442524835),(1579,4362256401),(1580,1130504673687797908),(1581,999917328869679127),(1582,70126220933327874010955926),(1583,7674633752568625479820),(1584,139103322226904),(1585,869298094524858513),(1586,71335183677961894102401192),(1587,69823657410009289765077124),(1588,69827377872990),(1589,140202162454709),(1590,9408974512256620175567),(1591,936844940499099788),(1592,127005942497455),(1593,136904231796929),(1594,8302034753246746378385),(1595,468427692862636064),(1596,15089670863666976956420),(1597,2147663879),(1598,562985690770808864),(1599,31435871794158843363450912),(1600,98531291680774055686422596),(1601,468430991464718404),(1602,3837386691975785865248),(1603,468430992672694351),(1604,906210193757602915668940144678),(1605,123708011520162),(1606,1148538315999994054),(1607,8389353540),(1608,6778748933),(1609,5172564151737207253092909745405990),(1610,563017030878896181),(1611,131407076188294),(1612,1144052860663316671),(1613,68010157747887788702957702),(1614,122604070322238),(1615,136904231526487),(1616,139105000005852),(1617,1044961021390258340),(1618,139102986289314),(1619,1067410293070250052),(1620,4362240017),(1621,9335083928977472323746),(1622,1134999471584419880),(1623,8486475169637499846790),(1624,69825498636309),(1625,126455112474729),(1626,7674638263316085088392),(1627,8389435483),(1628,1044961022799421613),(1629,564557484216872358152156381316),(1630,138001461330070),(1631,6912983127),(1632,1121526065091354820),(1633,6457112614906776092808),(1634,76473265944723366846775390),(1635,815243901531111464),(1636,8486358059002610696360),(1637,125355600846953),(1638,1121527164602982497),(1639,37480722203628425615786021),(1640,262471701406067351385574752260),(1641,10810269458237556883522),(1642,25994340330651076257693700),(1643,9335079445719279796245),(1644,57181383442468),(1645,6913040420),(1646,999905232900243598),(1647,99516742074432),(1648,1035925232349929606),(1649,747666814557536356),(1650,1031425481885761669),(1651,486445941139210260),(1652,436899747497435168),(1653,563003285842878496),(1654,563000535318634528),(1655,6376087572),(1656,129757876101316),(1657,4021858608821228085286),(1658,1139537714687156393),(1659,548917),(1660,1126026915805282482),(1661,69827377520690),(1662,8389402691),(1663,140202632265903),(1664,139104999932097),(1665,1013431976714305681),(1666,9335178522162974015650),(1667,8301967182757513920662),(1668,123153825849411),(1670,140202833731774),(1671,544974042382540808),(1672,71335183083413068291997728),(1673,70126147164355531113824388),(1674,139104060408001),(1675,57179973926929),(1676,8120721449),(1677,752161617890566214),(1678,1144006672785547369),(1679,17114456254),(1680,1117018059967373353),(1681,2147647505),(1682,972895731106570390),(1683,292768063391268881),(1684,16711999704),(1685,136904701681880),(1686,1013431976714698945),(1687,16711983320),(1688,999917878962176135),(1689,999917878962151559),(1690,14027366532),(1691,136904768757975),(1692,8560320698774405283972),(1693,1013430876934611104),(1694,123709958095064),(1695,71335183677961894706487477),(1696,139102986592444),(1697,1130525566757953671),(1698,1040457422433755271),(1701,22542136016913),(1702,1071986467646464175),(1703,1040457421158785193),(1704,1139534415481462938),(1705,140204444541157),(1706,140201759989950),(1707,123709958062288),(1708,999919528296767623),(1709,562985691106394148),(1710,68725986828341),(1711,7674768869354546274440),(1712,923334691372802184),(1713,139103590686901),(1714,1062977070777794597),(1715,1062977069301235887),(1716,1117020816129425449),(1717,125907236135081),(1718,1148517422661386385),(1719,999919528296767638),(1720,1044961020786090148),(1721,140204712960220),(1722,1648386740299874343),(1723,1022376496021151812),(1724,1040432680939102358),(1725,1139548160517439581),(1726,8781713156154913759408),(1727,126457663250575),(1728,140204712927439),(1730,8302034741700733354119),(1731,1044961022799356068),(1732,1121490876557967510),(1733,125906229469332),(1734,1013422626436186257),(1735,124807321944214),(1736,572025877991931983),(1737,1148545463832068262),(1738,9335097463419545591976),(1739,71335183686970743228629160),(1740,9335174023513095176360),(1741,88859885128367218314510342),(1742,127008962560169),(1743,3837359668177857462295),(1744,136904567357609),(1745,68725986852924),(1746,16912310364),(1747,89618654216292),(1748,9335065932723052249140),(1749,563000534513369133),(1750,69825498636310),(1752,140200685994045),(1753,8707908163811694420101),(1754,9371981942711529709673),(1755,1639370194458083389),(1756,1013430876934627488),(1757,1044962118283944007),(1758,1116977928732704888),(1760,53330676514864),(1761,563003283762225172),(1762,869295895300292768),(1763,13691822245),(1764,1139538264174731440),(1765,16980222145),(1766,99517144924293),(1767,544996034964398118),(1768,544992186538844167),(1769,544994935452770340),(1770,35738288988177),(1772,15053020599040051101762),(1773,454892702778163205),(1774,6778749015),(1775,468430988847120391),(1776,16712007849),(1777,1062977069368320145),(1779,16980336821),(1780,2039977),(1781,9150598492536652349600),(1782,270245117183557637),(1784,1148557008368713906),(1785,139102986346669),(1786,7342632901535245418628),(1787,15034163287),(1788,999919528229519510),(1789,68727664689229),(1791,2150098845719447346883892655210500),(1792,104465954152614),(1793,9408852905719624155286),(1794,123709957972128),(1795,106114214838422),(1796,309517049787010571166598676524),(1797,102266461036706),(1798,563017029805154349),(1799,999917878961823879),(1800,69826371084375),(1801,104465954029703),(1802,123709085491332),(1803,544991085618315332),(1804,4027015221),(1805,2474696632678618259810439525351428),(1806,53332622811168),(1807,68724040671285),(1808,130857387729065),(1809,628944875140655635248625090734),(1810,69827377356839),(1811,1071984268623061157),(1812,32038674249289998237229062),(1813,97868280283286),(1814,1008926177124515936),(1815,1135032458745102356),(1817,122060287959187),(1818,454892702778335252),(1819,8560118009301034123397),(1820,139104060407987),(1821,8707908163811694452869),(1822,69824827506767),(1823,103366241099940),(1824,119687567288493311217205314),(1825,140202833838296),(1826,123709958094993),(1827,9372022476214332170414),(1828,6778667028),(1829,554003234286264358),(1830,6778667061),(1831,3837377666631099293704),(1833,91816200634409),(1834,1135026966690889852),(1835,722987208486467894123423760388),(1836,8302034738402198470798),(1837,33551602663459632861003820),(1839,468427692258238472),(1840,468430992672546863),(1841,53330676531248),(1843,9187491977934352736390),(1844,8191327264456402321558),(1845,1035947774888738918),(1847,139104060448956),(1849,2150190453584401461496005454520324),(1850,10773132750418941878293),(1851,468429893160902701),(1852,13691822217),(1853,74960485221613660066332822),(1855,97867675459607),(1856,262460819671553603842240454660),(1857,8389492827),(1858,17114808545),(1859,3837377681476049936437),(1860,14647012061239258005510),(1861,47831507435527),(1862,8560329676284295921814),(1863,140203236507841),(1864,17114833121),(1865,140200082030758),(1867,563009333223759925),(1868,1139534413736255650),(1870,906210194384796718875747663942),(1871,6778707988),(1874,17114710238),(1875,17114652897),(1877,8412724196295184293984),(1878,14905446628856040955950),(1879,138550545711125),(1880,1013430876330582176),(1881,123157382692885),(1882,136904834859108),(1883,140204712779966),(1884,68726724984891),(1886,125356405981205),(1887,1067479017848799284),(1888,125906699329705),(1889,12819202210),(1890,1031429330377810082),(1891,53329065574417),(1892,88859885128368867581952006),(1897,1116998823279165560),(1898,74962108724252676436459620),(1899,56631627259945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217e1e283c110bd 0x50e043816b0285 0x66c6ed83d11229 0xf4615782f08337) (w 0xb1248ac2a10581 0xe72448c32f1122 0xeec2644bd582c2 0x1bc43a44c1b8772)) (q (w 0x43e08784108e93 0x31ea410c0f71041 0xd8460b4c7b81ee 0x82685c3a3073a) (w 0x255448f4d478242 0xddc0b489069a93 0xf401b80b8920f 0x262e0b3898a9b07))) (q (q (w 0x365a6d7c09b0171 0x36fe3108d978bde 0x78a6ebc6730991 0xeaa6f2c1950bd6) (w 0x1f1a6f7c29705fe 0x281c1744dfd80ee 0x38c62a18ac2940f 0x347a353cb030d4d)) (q (w 0xbcc5b04e5186fe 0x366433d8d3e96c3 0x18846508a6b1212 0x10dc1e14d3f8bf6) (w 0xd166f983449cbb 0x31926f9c9ab0705 0x242433d8351069a 0x28121a8c6211942)))) (q (q (q (w 0xa1c1114a0587ca 0x307e1ac8c1e9ccb 0x1f4a736c1d105d1 0x8543aa4c5598aa) (w 0x29260388a48842b 0x1b62738c7071155 0x17b4402430b8616 0x19cc4d684ce9cfb)) (q (w 0x226274ac8b507ca 0x344274dc8ab0fca 0x35cc55a8509064e 0xe8a688c6210d46) (w 0x13142dd40ab8156 0x35d42df44c58ce6 0x11242d444c5898a 0x179c41e444d889a))) (q (q (w 0x3a8632a86629aeb 0xbc2751c5e11141 0x363e3418d8f03ce 0x3982754c1711009) (w 0x4041784ebb8cea 0x30ce0398c329d97 0xfb607b83ed099d 0x7b61f284ad03d9)) (q (w 0x29362e78a4d0ba1 0x3b2a766ce7716c9 0xbd47004ecb83a2 0x179c3f54e018392) (w 0x9ec37b87369d9f 0x3b46245840e8e6f 0x14a276cc1610229 0x269c1114edb89fe))))) (q (q (q (q (w 0x1aa43558c1d0b9e 0x190457b86e50cf6 0x144c6d24edd86f2 0x3a6e74d8da5914e) (w 0x2c9659285ed1025 0x27d25a2c3cd1689 0x2d144478ce305ba 0x229c1c18c951056)) (q (w 0x181c32089530dd2 0x152444c860d0fe6 0xe2c74d4ce39156 0x338e4208ce31106) (w 0x3a6e43a88ab15ea 0x338e43a8ce31155 0x17bc44781950ff5 0x22643f98ce31dba))) (q (q (w 0x9bc45347fb9156 0x20ac17b8a7684df 0x26560ca899499c7 0x204c4ca8d53111d) (w 0x338c455860b0bf2 0x354e0828e9a99c7 0x22ac44c888f164a 0x2c8c4094e9b90ea)) (q (w 0x2c9474d882b0ff6 0x338c451888f0b1e 0x3b72592c8ab1132 0x226445587f30bee) (w 0x210464a826e9d37 0x181c3fd88131d36 0x9be44c88ab0c1a 0x226467185e71145)))) (q (q (q (w 0x354c41547fb964a 0x9be43a87fb04de 0x16f41ef81b9043d 0x178430586090b76) (w 0x41443a47fb8a92 0x1fcc4fa8ae8964b 0x178454c82ee95d3 0x229c64a884106f2)) (q (w 0x182c304860d0c0e 0x1fcc2d388409533 0x176468845a79156 0x18bc4b886c899c7) (w 0x6e417783830712 0x169c0b08ce30b7a 0x2ba44158a990d46 0x22ac30586090fe6))) (q (q (w 0x204c0df88f28b4f 0x176c3038dd3032a 0xaa434a82ec9533 0x169c4478a991056) (w 0x1fec4418609164a 0x169e43a88ab04de 0x204c4ca8a6b111d 0x20aa34ac60b1bd2)) (q (w 0x169c451869518d6 0x1e322d3c8ab10ea 0x1a5600e80170042 0xab23fdc0e911bd) (w 0x2fb46d249958196 0x2aa254cc8751156 0x16ec1ef8e0301e6 0x20ac409867d0bc6)))))) (q (q (q (q (q (w 0xbcc17c8a7f1146 0x2ba6305860905f6 0x148400e80170f19 0x1fcc7198d6f1a0a) (w 0x2c962a48b390d46 0x6e470186851799 0x17842dd85bd07be 0x182c30484e51146)) (q (w 0xe245924bed9106 0x15244a98b3908ee 0x178c2dd4b25958e 0xbd4451881319c7) (w 0x3446305860905ee 0x229c6888c951055 0x2fb456383df164a 0x2ba4420860d0c0e))) (q (q (w 0x169c54c81051106 0x9be13788ab10ea 0xc8a189c3131055 0x178c2de416382c6) (w 0x115a2d3c60b0c12 0x16f62b0816b16be 0x163c1f886430bad 0x204c44c888f0392)) (q (w 0x2a662f685e10bce 0xbc2563c643160d 0xaa408288131ca6 0x32541c8882b1d82) (w 0x2d144478d2d1082 0x181c30686bd064e 0x1d9436d835f0a12 0x124c45386090c1a)))) (q (q (q (w 0x124c6ab47659532 0x16f43b288a309ca 0x16022dec87504de 0xcc4415476582ee) (w 0x21045c38327135e 0x13945c685090eca 0xbec1894765914e 0x41c7078e6905ee)) (q (w 0x183430387650f1a 0xc4e45384e51c66 0x2ef23b2c9f305e1 0x204c2d6807b0bda) (w 0x170c44c81c90b8e 0xf7c34282f10372 0x182c30484e109ba 0x17b41c881e08b87))) (q (q (w 0x204c42081b900f6 0xaa43e28b7d05e2 0x1d643c445c786be 0x84c20e853b06ca) (w 0x3254108c4210422 0x171a109c60d0c0e 0x31a4109882b020a 0x18343038b0b0d7a)) (q (w 0x229c13788750c12 0x158443a83131146 0xc4e1fd84e28427 0x60c07f84b1040e) (w 0xba23acc2f50552 0x256c01981c304a2 0x1d643c68b2d1b9a 0xaa43f982f50306))))) (q (q (q (q (w 0x146c29086948307 0xbc40e7834484a3 0x18343f986db06be 0x1d923acc2a90c12) (w 0x1d6444c85a70372 0x41415486090c1a 0x60e12881831026 0xc143108e3905d5)) (q (w 0x181c0ea87df111e 0x169e1c7882b0d12 0x45c1e780470559 0x14641c984c10222) (w 0xa7c33c82c10952 0x1ac442d860b0832 0x14ec3c087790422 0x1084304860d0db6))) (q (q (w 0x20ac0748e71083a 0x1b442de82130306 0x10662b0887504de 0x7240df85e11131) (w 0x204c20c82f1037f 0x39c41af82110b4e 0x20ac07481050db6 0x1b44304860d0306)) (q (w 0x94443a826f0ac2 0x1a520c1c5bd0426 0x84633e84af071a 0x1764108843109b5) (w 0x15f434688130906 0x228c53684e505fa 0x16f410982510306 0x60e43a854b10ea)))) (q (q (q (w 0x84607f81070f19 0x1b6c1af810505d5 0x2262109c6090c1a 0x17b42f0881319ea) (w 0x1ec60885c284a3 0x1384409868107be 0x14ac1af82f509ba 0x94473886db0426)) (q (w 0x182430688a309d6 0x29aa128c2a90da2 0x414128838d85ee 0xbd44c6821084a3) (w 0x6e42ee8adc8423 0x8446bc82ed1132 0x223c003881305ea 0x220c154860904a2))) (q (q (w 0xbdc109421190ea 0x171c5c342138552 0x41410988a31616 0x21d43048211114e) (w 0x1a1427584dc8423 0xd7c34481bf05e2 0x14ac304860d0db6 0x6fe3688e71020a)) (q (w 0x159c109c0e914ad 0x17b43688e7108d6 0x106627584e084a3 0x6fc409825107be) (w 0x1a24738852b020a 0x84441588830da2 0x6fe13788750306 0x94641582131025))))))) (q (q (q (q (q (q (w 0x1f0c42082fb0441 0x1fcc128815f02c2 0xbec4da42219146 0x228c6f4822084a3) (w 0x10764a484bc8443 0x10c62848421864e 0x88228cc52b139d 0x60c4418211037e)) (q (w 0x11846eb418384de 0xa4c11141bf990e 0x88630086928423 0x190c26a8a8b1485) (w 0x9be2e885d305da 0x169e1e685dd17e5 0x103a2dec51b1a79 0x37aa2e1c11518b6))) (q (q (w 0x146c344816b12d6 0x11c0398cd48b8f 0x183608881170582 0x1a4e4f08ce7104d) (w 0x70c1308e590609 0x1a561c382f105d6 0x1d660c4818b0d0d 0x208a3b2c06505e1)) (q (w 0x150c624477980f2 0x216e03c87e28f13 0x34022e3c5450b8d 0x2fe24a4c6a50a36) (w 0x1ac415282f3121e 0x243e2a38456854b 0x1ec4e1824903c5 0xbec53649b5832a)))) (q (q (q (w 0x27ce1e68bf29387 0x6140fd80690225 0x3a40798297030e 0x3a6466f87d3127a) (w 0x7ee17c838f0d62 0x3740748be71045 0x56c6a54a9980f2 0xa94593821b0f76)) (q (w 0x7ec40587e305e6 0x319210dc0791532 0x21c211ec5ab047a 0x7ec40587df0c42) (w 0x2a6430b821b1046 0x273210dc07916de 0x21e417d835306ee 0x242210dc0790436))) (q (q (w 0x23fc44982c1064e 0x19dc32e47df81d2 0x3a447f88930fbe 0x270c179882f0a4a) (w 0x270c3fc83410436 0x2e5c0f043418436 0x7ec1a088168cbb 0x28ea1a0c21b1386)) (q (w 0xd042f2889d054a 0x86c4e181fb102e 0x7ec40b83411a42 0x25ea152c21b1386) (w 0xc9c36784bf0c2e 0x203c1e6834194de 0x2d0a3efcccb1006 0x5dc4a4890f123e))))) (q (q (q (q (w 0x25ee10d852506a6 0x1f7c4bd88ff0d25 0x14945b082a51996 0xa965b7861703f6) (w 0x116448780e91589 0x5dc15280dd027a 0x14945b0835316de 0x7ee10d81fb1292)) (q (w 0x10dc471810500a9 0x18b40bb821b1292 0x1561a98b6f0c5e 0x151c2c1846d0fa9) (w 0x5dc365867d00aa 0x299a02ac21b06a6 0x1b3c1938a6f078e 0x1540fd421b8c42))) (q (q (w 0x1e461040558a4a 0x11b400e83fa83f7 0x116624c8ac4854b 0xff22dec5410b79) (w 0xfc42e743fd89aa 0x36ec264464d8c9a 0x9cc63e469398d2 0x33b45ee872e8fbf)) (q (w 0xbc40f582ea91ff 0x2ce2487cec3020a 0x17c42e749498a92 0x19461e497b8b1e) (w 0xcd457349c39322 0x1a5c64e84dc939b 0x14342114a3b8cfa 0x14cc4cd8e1d14cf)))) (q (q (q (w 0x1d441b686990e3e 0xdb60b087350e56 0x12f4023802b1665 0x2a6608881170982) (w 0x454024804b0b7d 0x1a1426d4add9ba2 0xf041e184da95cf 0x1a342e284da95d3)) (q (w 0x3c41c45c589ca 0x2c1e2f885ac8d1b 0x2c9609d86371215 0x31a2191c15d0645) (w 0x160c31b8b278a56 0x3cc06e897e968b 0x1c9a5afc115022e 0x292c2d8472782e2))) (q (q (w 0xb14160818d0ce2 0x11247114b618662 0xd1c60a4b6f884a 0x174a5bec9e11006) (w 0x2b125dec1870316 0x344a5f3c5590aa6 0x147421b4bed8bf6 0x249411581dc97f3)) (q (w 0x61c2eb49258322 0x18840cc4c498316 0x2fe62918bf898b7 0x62c0c3801b061d) (w 0x31e22080c6861f 0x254a475c8eb0a75 0x321c6414c7d8a92 0x18b631685ae9907)))))) (q (q (q (q (q (w 0x2b8255ac6a31569 0x1c22570c18b030a 0x11fc3fb4c8788ca 0x3a2223fc15708f2) (w 0x12a425e47f781c6 0xea266ac0e3193b 0x191c1894cdf8536 0x339e37386e90cfa)) (q (w 0x282267ac46d07f5 0x37462a84bd064e 0x1f4c0c2818905a6 0x62c0c289b098ab) (w 0x3406621889a9363 0xd7c0c38189088d 0x344e07489969a23 0x374074876d0fa5))) (q (q (w 0xb023b6c1850312 0x217235bc6710d6e 0x4145e6485d86be 0x34f67588a429a43) (w 0x352e082837705e1 0x37c26a9c1051501 0x39c37c4d578552 0x27c5414d7981c2)) (q (w 0x8d611a8aca9b4b 0x2ac2565c5411a61 0xaa41798af500c2 0x162c730839e95eb) (w 0x76c1138e80873f 0xe8c1ce831110da 0x162c001800d073e 0x6740ec8c888623)))) (q (q (q (w 0x1bdc34c87a70e26 0xc340018b650e6a 0x162c7308c7e83b3 0x76435a85a0873f) (w 0xc3473b839f16ca 0x19e43a084f50622 0x45408880df018a 0xe7c38440c58b16)) (q (w 0x1cc03681ec83b3 0xc36720856c83db 0xc4624585150ae1 0x28121cfc3f1158d) (w 0xbec53545a18bca 0x21b62fd89a08d6b 0x88a4d0c531099d 0x1382398c731055e))) (q (q (w 0x45223dc47708f6 0xe8a502c06d009e 0x174a63fc2330456 0x34c0994c898b1e) (w 0x17b451540d3819a 0x4d418c813c9a63 0x36ee24185868633 0x225a6e6c4930af9)) (q (w 0xf1c1628b610b36 0x22c400789290bb2 0x2c1a2cdc33101d2 0x89c1624b078b1e) (w 0x17143744dd38452 0x19f46a18adf05be 0x3a14536854909ca 0x11bc2258ac48b8b))))) (q (q (q (q (w 0x2b343da4adf89f2 0x20c45f58778959b 0x2f9c5ef8ac497d7 0x2fac68285270a3e) (w 0x20c43bc86a30fa6 0x2f9e28f8ac497bf 0x20c43bc8bdf16a9 0x2fae24e8c6e97bf)) (q (w 0x9c46544dd7811e 0x388e5fd86549be3 0x2ba21bec49d06f9 0x3f6633810301fa) (w 0x198409d86171aed 0x149c5f34ae98bea 0x1f4c3218645194a 0x27841f58ae898cf))) (q (q (w 0x200c03d8827068e 0x33344188c671bd2 0xb321f5c83118ce 0x2b12574c83106a6) (w 0x1ed428f82871ace 0xc9c4b881630a4e 0x1f4c1668d990bf6 0x20744188de91006)) (q (w 0x318a143cebf15d2 0x307c17d8acd02e6 0xfac41485e5103a 0x27844188de91006) (w 0x9c408b4acd850e 0x122c1f48b510846 0x5845be89d5090a 0x207c4f0807b159a)))) (q (q (q (w 0x20a45ef88331056 0x209c6f4880307d6 0x17942df4287850e 0x34ec56243eb8b16) (w 0x16f62de8aa31b52 0x16f222cc49308b1 0x20c43bc84e502d6 0xe72143c287104a)) (q (w 0x22142c04acd8452 0x5ac442caa31c0a 0x160a574c4e50a96 0xfa4206417f82fe) (w 0x2af655e813a97bf 0xc82631ca83075d 0x15741ff40d981b2 0x319e17d882e87ff))) (q (q (w 0x2a0a128c10504a1 0x26f40b48a9f050a 0x319e63387d3153f 0x25ec2e880651a79) (w 0x319a4bdc5f10b1e 0x1f4c1ff4d3b827e 0x34ee69d88231066 0x2a1b7c36f07a1)) (q (w 0x33c2005c2851606 0x35641fd43d18c46 0x1b43794c8d991a 0x13ac4e74d3d80e6) (w 0x1a242368adf139f 0x15dc2bd85bc9ab3 0x1de42b08d588b7b 0x35642de88249ab3)))))))) (q (q (q (q (q (q (q (w 0x16f62258be70ef2 0x2f9e082816902a5 0x27126acc4eb1add 0x359e41289c58a12) (w 0xbe41d48da502a9 0x20743e9829506ee 0x56c0af87b502c2 0x112c29484ff1ace)) (q (w 0x359e41285bd15be 0x359e6b385ed1005 0x35be4c889c31485 0x359e6b3851d08b1) (w 0x208c26d83df1a2d 0x11643da84fb001e 0x2b7c2418577093e 0x17bc6d94d179ace))) (q (q (w 0x185c1e389e11006 0x271c205846b01fa 0x136c1ef8ac31066 0x13f427d84eb0fa6) (w 0x142456f88311ace 0x112c29486890906 0x208a27ecd170b7a 0x359c27e85bd801e)) (q (w 0x18c04d815089fb 0x13fc27d87d519ea 0x57c3da8497158a 0x15c40ad844b15be) (w 0x13f6284848309fa 0x20942bb857b1109 0x359c2de8adf09fa 0x116428e882489fb)))) (q (q (q (w 0x5845c244ff904a 0x5844e284fe8aef 0x13f427f8c67103a 0x13fe3128cf089fb) (w 0x15ee2aa855b1589 0x382c14682af121d 0x243e59f85aa910b 0xb9634282e509c5)) (q (w 0x12fa4e2c09308b5 0x15644a94adf8c3e 0xb425f4b3f8c8e 0x1cfa68bc1a1079e) (w 0xf24514473f8912 0xe7e2f7839e9453 0x102a185c30b0db9 0x14d424286d908ce))) (q (q (w 0x1442b4811488cf 0x354e0b38d529acf 0x14d46bbc4850ad5 0x1aec3bb8c689b33) (w 0x1a6445e89410612 0x46c06a814e8eef 0x14f461f807d0f72 0x1fc5b640d5813e)) (q (w 0x2db456a87b896db 0x1f4c06a82230566 0x161427e858081ab 0x39c59984ba95ab) (w 0x13743428d4a96db 0x5843bb4da59c1e 0xac407f82ec8eef 0x27ee4fd87b49b53))))) (q (q (q (q (w 0x26763448c671339 0x16926d9c5fd0cc9 0x398436d4e0f845a 0x1dde3bb856c9c67) (w 0x1a84384833306c9 0x1a6436e8c6904aa 0x2fea3abc7630eae 0x31bc1084e59811a)) (q (w 0x3372108c087187e 0x18fc0e483fb08f2 0x234a31fce0706ee 0x26c05d48d382be) (w 0x16c46c785a899bb 0x7663ff81d89b1f 0x254a3ffc62308b5 0x1a8c3738d0504ce))) (q (q (w 0xf422983da9a0b 0x6fe22f81be807b 0x8de18b82371375 0x59c14783710731) (w 0x175426c82f0851f 0xdc62fb81c9119e 0x4741788a5d029d 0x28840894399855e)) (q (w 0xf7c68d844688a7 0x41426e84e10d0a 0x132433989ac89b3 0x11d462849bb899e) (w 0xb8437f4a5d9486 0xbc237fc2a905a2 0x99e0e782d904ce 0x642c78bdb0ba5)))) (q (q (q (w 0xb741684bdb8962 0x16b2628c2a9062e 0xc9445c82c71736 0x12c433e80130b1e) (w 0x2f6c2e840d781ae 0x163c06880d718a2 0x11dc07f8a4281af 0x642e985d105e2)) (q (w 0xaa406b8687063e 0xb2c3f842c78b1e 0xb1c37f80cd1172 0x1a1c190831b063e) (w 0x35e154858f01ae 0x163c0e78cb90445 0x361a163c0d7003e 0x99c17682230596))) (q (q (w 0x35c00f82a9019a 0xb52190c58f058e 0x1bfe0d785ab0482 0x35c163832108e2) (w 0x35e154858f003e 0xb1e0d987f115ad 0x1ea43d189690f59 0x88c25a8ae28643)) (q (w 0x1fc4312842f05aa 0x440d985ab1486 0x5400d832088e3 0x174c0308ace95c7) (w 0x163c1638df50642 0xc8606b8ae30552 0x2dd43658b810b51 0x18c133895b0c42)))))) (q (q (q (q (q (w 0x1f3415481d10ba6 0x28bc3d446cb8b1e 0x1b2e17a80d70d96 0x36b2517c18518b5) (w 0x1ea43d187ad01e6 0xbcc73688b9058e 0x35c154858f06ee 0x1e8c48587ac95c7)) (q (w 0x37d42e981d10f52 0x35c154858f058e 0x242c09f880c9703 0x244c4224bdb85ea) (w 0x1c22489cae317b6 0x14bc29a83330622 0x312c1b083630d7e 0x21bc0b08b0b0a26))) (q (q (w 0x244c43a88391096 0x22c2489cae30d32 0x244c43e881b027e 0xf7c5de491385ea) (w 0xc8648983211702 0xc92489ca2f0ff9 0x31c44ad822316ea 0x163c3e68ec30552)) (q (w 0x194452185d2864b 0xb544ad81cf05b2 0x1b2c00881b30fe2 0xc96154858f064a) (w 0x14cc453870b1245 0x22cc43d88471112 0x2b8c1908913064a 0x74423883c08643)))) (q (q (q (w 0x17442e782d9030e 0xc9606b82a90b1e 0x1fc437f44718c82 0x1b2e154858f035e) (w 0xf6c2d486590af9 0x12d428084fb0852 0x13a4190831f0d0e 0x2a2c03182f705e2)) (q (w 0xaa42c781d10ba6 0x10a6192863701ae 0x1e3c532813f10c9 0x35c214885f0f52) (w 0x10a636584710446 0x5c28084fb0af9 0xc6c32186590d0e 0xf6416a832109d2))) (q (q (w 0x16b42d587f105ee 0x11c421481b3058e 0x18dc154858f0446 0x174a163c6cb064a) (w 0x73c3288267102a 0xc94154858f058e 0x2c2c73f8a3e84cf 0x1f8c5de891307be)) (q (w 0x18dc13381871b4e 0xaa42d98593064a 0x21942f68bf484cf 0x1ec68742c78f1e) (w 0xc961fb870e8643 0xefc1ec8643002d 0x6cc53282c68853 0x251421485ad031a))))) (q (q (q (q (w 0x6e40e786cb0446 0x174c6ce85cf177a 0x99c19280d70552 0x25144b942c78b1e) (w 0x6cc2d683d9002e 0x35c15486cb0782 0xb1c1f8858f064a 0x26c469c40d784ce)) (q (w 0x163c06b8015030a 0x99e257898e81af 0x6cc00b83d90c59 0x35e2f780d6858f) (w 0x10a60d7835705a9 0x238c19e81af16b1 0x140603c880a88e3 0x21e22bec5bd105d))) (q (q (w 0x39ec17845bd80f2 0x2c2c23486dc8c5b 0x194630e87930e86 0x93423484ef129d) (w 0x2e1c1cd86dd0db6 0x1a6464a84450d62 0x246a365c3311282 0x10fc38446ff855e)) (q (w 0xe8c1ce86c30496 0x1c62361cced17ba 0x313462d470f8612 0x253238cc62119e2) (w 0x250435e834f088a 0x1a6435f84ef0d32 0xd3e58588bd08d2 0xf7c1e689d50f9d)))) (q (q (q (w 0x19046248da70bee 0x2d5c21b47cd8556 0x6243ac82670946 0x6c03c87a90316) (w 0x2cfc3b6801f002a 0x7c35180790f52 0x369a133c01b002a 0x1fba3acc5e70bc2)) (q (w 0x10423e6c6d10f9a 0x12a42898d3d0922 0x9c46548e490982 0x1dc43cf8e9d07d2) (w 0x320c3b384230e8a 0xf345ec8cb70b16 0x8c2848e448fdf 0x1f9c2a48ca90982))) (q (q (w 0x5400f84c10a26 0x340c01147f18036 0x56c0ae85090a92 0x368c1ce8a0b0fce) (w 0x3a43e982d5064e 0x62400f87f101ba 0x1fc60c2801b002a 0x12e43e9880905a9)) (q (w 0x6140c480dd01d2 0x2802404c3c70316 0x62e0c581850fea 0x1f9c3fac5491c89) (w 0x8c0c585090a26 0x7c1e388091952 0x1fbc3f5801b002a 0x1f743f987590f9a))))))) (q (q (q (q (q (q (w 0x1ff41af87f10da2 0x3c3f1418b84ce 0x1b443eb87590316 0x35e42548e488317) (w 0x1cc389871b0dda 0x149468247cd80da 0x1fc65b684c08fdf 0x31c4e3843f0fd1)) (q (w 0x1fce12a8c688fd3 0x4740aa4815917a 0xff603183fc90bf 0x3912491c16f1309) (w 0x1aa43c4494d8a4a 0x25ce2f78ac68f13 0x11c24c2c4af1595 0x154470447186ea))) (q (q (w 0x263e2f389d691c3 0x2f9a23fc55f08fd 0x181c387455f86ee 0x275e3048e5a8e1f) (w 0x2dba517c1671501 0x177c492445188a2 0x26861f089a0924b 0x289a4f4cc1b13d1)) (q (w 0x1ec0f64a2781be 0x23fe5c688fe83db 0xd02540c5db15b9 0x1c1c3ab434181d2) (w 0x1b0e5c686c28eaf 0x2252563c5e1113d 0x2d82565c89f0bb6 0x210e00785d91086)))) (q (q (q (w 0xf1c25c88691d2d 0x8ec09e48698662 0x19e211dc03b0632 0x28fc1af80f3124e) (w 0x249e25286991616 0xf1c0798d6b1d19 0x3c2ec8929147e 0x1ff46ce83df0392)) (q (w 0xef44fc4add80f2 0x1a6449388ad0c16 0x129426485391c22 0x14742a28ad28c17) (w 0x5c1e0899095c7 0x2d5e5b98021003a 0x21225b6c6a91c61 0x178c44f459b8b36))) (q (q (w 0x2dce28e8d2c96df 0x6a46c58b4d0b61 0xc9c30b81e4969b 0x3aba5a6cec1169a) (w 0x9da5bac0dd1b16 0x62c1c142778666 0xbd45d6418b86fe 0x95c2e84b819746)) (q (w 0x2d0a5c6c67b1366 0x124c24c8b570bce 0x17643208b6d1356 0x1b9a10cc2190da2) (w 0x150c0ff820505ba 0xf6c00b80370d52 0x69433584930932 0x29414686251ad6))))) (q (q (q (q (w 0x8662ec82191966 0xe0a16ec4930901 0x3c10c86d10eb2 0x1d642a88219161a) (w 0x19e210cc00f0da2 0x2e6a3a0c74113f2 0x27e62c78d4f0352 0x38841ef8637124d)) (q (w 0x2dd456e49279b3a 0xb2417c859a95bb 0xb2603c84c31166 0xf7c31b860b15b9) (w 0x16cc03c8d9d1c42 0x6c34482c90b26 0x249a164c2190396 0x38f429b87630ed6))) (q (q (w 0x207c34c88ad0d26 0xb2441588331062 0x129403c81cb13f2 0x16cc10c800f0bb2) (w 0x2062164c5930022 0x35c401459b8bda 0xddc765460b8bda 0x1d0414f88431cfa)) (q (w 0x24a425e83b70a1e 0x1a6445685930b66 0x129403c859b1b22 0x108a3b5c00f0c16) (w 0x19e429b82b9170e 0x5ec3d387690616 0x3644305876b19ee 0x16cc2528699115a)))) (q (q (q (w 0xb242cd8593008a 0xb2468e800f00f2 0x2c6a15cc219001e 0x20f4103835f0d96) (w 0x16cc39381011d96 0x1d0414f88531996 0x22b42d985e710a6 0x1a4c29b8d910d32)) (q (w 0x1e458e85d9094a 0x86458b8ccb0396 0x33a103c2b9001e 0x143c51f87410192) (w 0x129449484bd0802 0xae600785e7115a 0x1e9c21185370615 0xb2413882b88593))) (q (q (w 0x36442f3888f10a6 0x2c7434c88ad094a 0x16cc0078b1700f2 0x3dc51f46938432) (w 0x1a4e349874187ce 0xae23b4cafd1025 0x364434c8929076e 0x2bf430542b9894a)) (q (w 0x130c3b482b901d2 0x17b42c785b30bb2 0x1d043498207001e 0xedc57e881a876f) (w 0x3c2ec84c30bda 0x1a4c2c782070432 0xb263ba82c8876f 0x163c2618afd0b35)))))) (q (q (q (q (q (w 0x81c00785d90d26 0xae2103c079076e 0x16dc074841501ee 0x12942f08899169a) (w 0x2b1c0528cb30bb2 0x3c1038ea300f2 0x13bc35f42078432 0x124c5a142198d36)) (q (w 0x1e443842b98932 0x254315845a876f 0x6407f8312812b 0xc4e1798a708033) (w 0x1a4e42282071071 0x238c541808d0271 0x17ec69b474186f6 0x9641498caa8ed3))) (q (q (w 0x96624f8667046e 0x317a3b5c2fb137d 0x14945124775893e 0x210e2a5894c8f4f) (w 0x373244cc07910e5 0x115c73549278a8e 0x22644b585250932 0x5ac2a585250b06)) (q (w 0x11945f149bf9132 0x118c2308c6893f3 0xabc5d5822288c7 0x8dc0aa4a718d06) (w 0x2986530811b0266 0x95612782550b81 0x2b762c0844b0b09 0x1d9c5998d3d17bd)))) (q (q (q (w 0x2bf625384a91906 0x20643008de11031 0x2d366898894962f 0x3cc57f8c71113d) (w 0x374168834312fe 0xaa417b887b0ffa 0x21ec44a8e9f050e 0x3b1445c4b5789ca)) (q (w 0x227c55c87fd01e6 0xa1c17b8b5701ae 0x2d5e272887b094a 0x2dd629b8539019d) (w 0x3dc07a8b87997e 0x255a5cdc5a115fe 0x22cc5d1ce850cfe 0x227c57f80f31736))) (q (q (w 0x21ec58b81d5114e 0x188c5604b9b89ca 0x75424f8ae31caa 0x163c2f882b5162e) (w 0x28ba5d6cb571736 0x190c4d585d105c2 0x2eb424a854f14ee 0x17c43fe815d0f92)) (q (w 0x211a5d6cb9b0b1e 0x2eb408b49d193a2 0x1ec5cd85f113a2 0x38bc5ab80e9162e) (w 0x21ec2528b5701d2 0x2cd414349d189ca 0x22544e88b171a26 0x135e54584d6962f))))) (q (q (q (q (w 0x2c5a5abc2f712fd 0x141a4e8c9d11a5e 0x13e42944507823e 0x9ba58bc13902a2) (w 0x81c457426f8392 0x229c3854b9b93a2 0x1c2e5cd88890a66 0x3c4948409022d)) (q (w 0x142c6044bad915e 0x22fc2b6805108be 0x229c2648e1d0ade 0x2e6c44484a510ce) (w 0x101451f48bf81ce 0x274007860f022a 0x39c45f85310a5a 0x129443388a7175a))) (q (q (w 0x2764578b9b1112 0xb3c53485571ca9 0xa6c7288a830c92 0x17641bf87fd1872) (w 0x584423815f0f92 0x3c5cd8889013a 0x10044b4409d915e 0x2224457800f1252)) (q (w 0x274459870b1736 0x10066388342813b 0x211c0b487fd0ed5 0x2e6c64f4405813a) (w 0x2af2385c09d050e 0x155c373476b8c82 0x3abc46f48bf8d52 0x1c2c15a8b9b1112)))) (q (q (q (w 0x140a202c819080a 0x37a404e470b837a 0x15543ea409d880a 0x12a40674405895e) (w 0x237e26084bd094e 0x22524b4c2a905d9 0x176c5f94abd8bde 0x39242228b329737)) (q (w 0x1ea25d6c3cd0982 0x3bc07683891602 0x1f8c4fb8a1f0686 0x180c0ca8823031a) (w 0x180e0ea85930b66 0x23925dec8751759 0x2f6e2f5863907c6 0x2f6c2f58bbd13e5))) (q (q (w 0x2f6e5d9859e977b 0x2ef443e86030d1d 0x13a42f58c35032e 0xf344ea83e90b16) (w 0x65e2748a7710e6 0x180e28785171781 0x208c27482f7032d 0x142447a41979a26)) (q (w 0x164c16b8b31031a 0x21bc0bb82f30696 0x17ac2c981d5000e 0x20e4074882301ba) (w 0x31c461a88729663 0x27dc168818d0686 0x27de3f182f70552 0x1d408a805104e1))))))))) (q (q (q (q (q (q (q (q (w 0x117c2118bc102ba 0xc845ec8cb716e2 0x2ef603d83cd0bd6 0x21d442589f710f2) (w 0x208c00383cd0bd6 0x27de06e85931a26 0x14742c2854f1841 0x1eec24f8a250a46)) (q (w 0x65c08b807502b6 0x1c437807b13ee 0x27de2c98d131046 0x1d40ad87a70f75) (w 0x21bc03d8197022e 0x164c6898823000e 0x21ec66b89f710f6 0x1c43781d513ee))) (q (q (w 0x1e9e2c98d131046 0x14240bb8dbb16e1 0x1c43783cd0982 0x65c68988230b26) (w 0x2cc20cbc7a71072 0x2e120cbc1970f4e 0x12940b084bb0876 0x1e9e4118779013a)) (q (w 0x20ac41086f30619 0x3843d38161103e 0x208c25284bd01ce 0x1e9e2998814861b) (w 0x28b2262c6730989 0x102c22186bb0d2e 0x1e7c3a285150916 0x14c4295881f1056)))) (q (q (q (w 0x110e29988330a5a 0x14cc419852b1d49 0xbc453888029043 0x278c0dc81bb104e) (w 0x91c41086370b82 0x20862f083e50fa6 0x17040dc8cbd0dcd 0x3cc29585e10c6e)) (q (w 0x20cc1f2838b1572 0x346c65e49e38a66 0x278c2218a2d07de 0x2ae4079838b1042) (w 0x130c3bc88310bc2 0x20cc298852b07ca 0x34f476844438a66 0x13143cf87a10e8a))) (q (q (w 0x14cc298852d0886 0xf942f0881f1056 0x15a43bb4443895a 0xbc4dd83ef14ae) (w 0x334420687230f4a 0x7b412987670ec6 0x367c2dd81bf0916 0x133c54786730956)) (q (w 0x207c4158443116a 0x1de441883e50bc2 0x144c18641bf8986 0x11646f986e483db) (w 0xfe43208b6d0cf6 0x1684414430d8fa6 0x27842e28823061a 0x16821f7c82f0b26))))) (q (q (q (q (w 0x13162c9844393c2 0x17d441485c51046 0x208a1f7c82f07de 0x20bc26284cf95d2) (w 0x207c1388aa08a5b 0x207c41582c90b26 0x18640f442c987ce 0x278416489d483d3)) (q (w 0xb2634c81e90b26 0x208c16483e113a9 0x20cc29689e115d2 0xb262c9882f07de) (w 0xc2c54685b91249 0x1e943c1853b18d2 0x34ec3b187470d32 0x32dc5b8881d08be))) (q (q (w 0x2ef4007898f1186 0x1ec2f5881f1056 0x3752164c2c90ac2 0xa4c73243e186c2) (w 0x19ac30b8eb887cf 0xf843da849f07ce 0x200c3e983070656 0x1a24633881d1bd2)) (q (w 0x276c2c143e1850e 0x5bc30b862311aa 0xc3441982870d32 0x127c560849f0bea) (w 0xfbe2c785f51bd2 0x188c14e8a331589 0x163c5718ac10c4a 0x8f421a813c853b)))) (q (q (q (w 0x25ec32c8cf11b2e 0x5ac14e849909fa 0x209c2c78c1d07de 0xc3441983e10592) (w 0x1a2463382870bea 0x8f66f488030986 0x20a42f288c713dd 0x6ec1178098853b)) (q (w 0x1c0c0f181e10342 0x3846bc86f30e36 0x1c2c03d881f01ce 0x377408b845d0bca) (w 0x2b8c2c18ac50a12 0x26646a807b02d6 0x5ac04c821d1c09 0x9e414e84a51052))) (q (q (w 0x1a24633881d02ba 0x396204ccde91006 0x3814562821d8526 0x5bc3e98ae3145e) (w 0x19544308826845f 0x153c0478c6f098a 0x5bc14e855111aa 0x200c41480990f6a)) (q (w 0x27742d842c99bd2 0x360c16e80b90cb6 0x2844138087187e 0x3ec5628ddd0f72) (w 0x381428483fd0202 0xb2456a8583045e 0x2643da816f15c6 0x8f46f48803053a)))))) (q (q (q (q (q (w 0x37a422188028133 0x2642fd823d1052 0x8be0b58aa48133 0x209204cc099099d) (w 0x319c40e80990eb6 0x144c143423d8d12 0x267414ec099104a 0x14ac164c099104a)) (q (w 0x1ec4e08c28861b 0x1a24633881d02c2 0xc341108803053a 0xf864138099104a) (w 0x115429443ef8bf6 0x12bc2d685a90476 0x59c4fd423b8d02 0x12ec06e83c70476))) (q (q (w 0x41426e84a3097a 0xc341f7816107c2 0x2094358829d0442 0x319c40e82870132) (w 0x7b440e423b8d12 0xa1c11d868918ce 0x200a0f6c099104a 0x28e20f6c1ed0442)) (q (w 0x226c45e42218a26 0x266c286871f0ec6 0x14cc466881f1056 0x20940b086990166) (w 0x1a24633881d0132 0x120c4d5423b850e 0x20cc2fa8b24861b 0x2094143882307f2)))) (q (q (q (w 0x38dc3dc43e18132 0x7246c48da9051a 0x17d43e9810505fa 0x310c44d86da87df) (w 0x1ec3ef84110916 0xc941f78803068e 0xf342fa813b0c6e 0x58440f882b0b26)) (q (w 0x1a643448c67103a 0x26441282c9050e 0x354c0b187b4868f 0x1b6c44d82250666) (w 0x207c41587d31886 0x209429582870d32 0x319c40e88030132 0x2e3c41241638d12))) (q (q (w 0x20740b081630132 0x18dc164868918ce 0x209c04c8825199a 0x17c419283ef068e) (w 0xf844198347104e 0xc342b7434787f2 0x19043b5852b0706 0x1f4c11d8833172a)) (q (w 0x207404c882502c2 0x17d4413868918ce 0x15745ca423b9046 0x19a2186c099104a) (w 0x1f5211ec35f047a 0x120c11e83e18b92 0x2094164852b0aee 0x1a24633881d0132))))) (q (q (q (q (w 0x8f614385f50d02 0x1ed41f383e10cd1 0x2abc2bb8483091e 0x250416483270a56) (w 0x207404c88250fa6 0x1a04341868918ce 0xc34419829d0bea 0x8ec11e867b050e)) (q (w 0x15c211dc3470b1e 0x34f408a423d890a 0xc362988c468593 0x20ac3f8806d17bd) (w 0x5842ee823d1186 0x1a24633881d050e 0xa744f08099104a 0xd1e11d8829104e))) (q (q (w 0x7b604c8df703d9 0xa342288e790409 0x1ebc6c481a51ad6 0x1f4c2ff82fd020a) (w 0x7b441183470476 0x11245088ac487c3 0x198c335864709fa 0x2eac6b5828d0d02)) (q (w 0x15741678b110c4a 0x17fc0f688230fa6 0x378a1f0c3e1068e 0x15741678b110c4a) (w 0x2a32167c5fb0fa6 0x58c4a0832b0666 0xb3c419856d0a5e 0x120c245848f0f6a)))) (q (q (q (w 0x58440f83e10ae2 0x319c40e8099104a 0xd1c11d88290d12 0xa1c0f68823053a) (w 0x108c30e8e828133 0x31fc0f241638f36 0x38741b6850d0eae 0x1e9c38f88bd0ada)) (q (w 0x14cc34c81611706 0x1d8c3d2830a83db 0x271c38786be8477 0x1e9c45e85130d32) (w 0x20ac40f81ed0a66 0x7b641980791062 0x294a143c5ed08d5 0x81c412429d811a))) (q (q (w 0x7b404c82cf905e 0xd1e0b780bc83db 0x385c241893f0b3d 0x1f4c0828e8d051a) (w 0xf7c0e485d10b12 0x278404c882f1636 0xdb62c985f71242 0x1ee408383f71761)) (q (w 0xbe414b8da91c6e 0x137a1f0c5f70392 0x1a041f7c54b09d6 0x263c1ef85d318ba) (w 0x226a1fec099105e 0x19cc36d8e491af2 0x278443b44438cda 0x1b43e684431636))))))) (q (q (q (q (q (q (w 0x3a3411283fd00e6 0x164c1b68637020a 0x75440f882b0fa6 0xf8440e85f70392) (w 0xbc21b6c099105e 0x12c407f82b113da 0x6ac0d287b90446 0x29c422341ab8fa6)) (q (w 0x316c4188b0b06be 0x351448886370356 0xdb4413858f1c42 0x208c3e981c90bee) (w 0x3a320d5c83303da 0x10341e3810509fe 0x322430583df00f6 0x264401882f0fa6))) (q (q (w 0x6621b6c8270bde 0x188c3dc8c650362 0x10143ea8ac50962 0x163c2f78325073e) (w 0x209a1f0cc690a56 0xf84418426384c6 0x209c1b685cd04c6 0x20cc0f688230c6e)) (q (w 0x118c0b142638356 0x316c0d088310e3a 0x63411383c9079e 0x77c0f08287081a) (w 0x17442e781b907be 0x98c305807b0bde 0x207c41588270b1e 0x6ac401882f1066)))) (q (q (q (w 0x2b424842638132 0x14c08a81e10ace 0x1dbc18582a700a2 0x1d9c3a187a50ebe) (w 0x32dc4ea845f0ec6 0x1a641e6807b16e2 0x207c41585e91186 0x2b604c882f0b66)) (q (w 0x187c1538d6712cd 0x1d8c3b387990ebe 0xdb65d7845f169e 0x1dec34f84ef11dd) (w 0x2ee46188bb287c3 0x15440e8e4f07c2 0x117c5d7836d104a 0x27845be807b13aa))) (q (q (w 0x164c2f480ad1062 0x7b40d5880304c6 0x20cc2d9881f1056 0x38ea056c099105e) (w 0x19cc43b41ab806e 0x45c72480730f9a 0xe2c1b886ea83db 0x2b459186410cf6)) (q (w 0x20bc2f4857c84c7 0x98e13188030132 0x26cc3128e270b55 0x35bc0e78a5d08da) (w 0x30f44e185ef1322 0x209c05687d30b1e 0x98e056864104c6 0x2b42ae873b0159))))) (q (q (q (q (w 0x2b6056838b04c6 0x209a131c03d0489 0x30144e3436d9756 0x2d445c8831119da) (w 0xdc634c81610a26 0x26441780ad0b6d 0xff62fe8d8e87c3 0x207c2c58a811c35)) (q (w 0x26441780ad1052 0x200c0d08dde880b 0x58c1fe871d04e2 0x185c1e38405104e) (w 0x1a6c2538e83169e 0x2a6429f80e701c2 0xc44676846117ba 0x58462585770a26))) (q (q (w 0x2b4414881f1056 0x20c4082882f001e 0x20cc2ae838b1672 0xff604c83e10afa) (w 0x19f465e81f909c5 0xff44128a851a3e 0x2b4419838b0aba 0x2641f0857d020a)) (q (w 0x37441b6859487fb 0x32a406182ad02d6 0x20a440f87d318ae 0x414417800f015a) (w 0x2641f0857d0a96 0x5bc0458ac486db 0x941b687b51246 0x71c0f581ef0f72)))) (q (q (q (w 0x1a541758459060a 0x1a0425884af05e2 0x152c082838f0d0a 0x9604c83e10afa) (w 0xfea045c4250b95 0x94271808b1b0a 0x15f42a58105015a 0x200a012c09907c2)) (q (w 0x9e41e389e11ad6 0x57403b83a1081a 0x7ae3128db28117 0x263c1b6c7cd10ed) (w 0x209c4f0858b1866 0x20bc40f81d503d6 0x2f7439a41eb8132 0x118c31d860302c6))) (q (q (w 0x189412c88311616 0xc844c7843b13c2 0x7ac401807b08d6 0x22c3da849f0526) (w 0x1f4c27183df1272 0x20bc414881f1056 0x209436880990afa 0x135a045c22506be)) (q (w 0x7aa12cc685060a 0xf7c49c82591c16 0x116405688290fa6 0x101604c857d095e) (w 0x1b1c38b8adb1061 0x185c0738509033a 0x39244b38c351906 0x209c4f0858b13e6)))))) (q (q (q (q (q (w 0x207c41581d51756 0xd1c3da4443844a 0x6e44f5826b04f2 0x2a5c10f805900ba) (w 0x10142218803060a 0x128c34084af08b2 0xe1c761808b0cfa 0x20942a580250702)) (q (w 0x2b4414838f0fa6 0x2641f0857d020a 0x1cfa012c3fd0da2 0x13ac5c784dd0a56) (w 0x5845a88561103e 0x2e440ec408b8132 0x1a641b888c31706 0x9620ecc16116a2))) (q (q (w 0x13f41ef893903d6 0x28ec39f86cd0a32 0x18a4275808b171e 0x9ac19381d91062) (w 0x3b0c7318bd5044a 0x20ac3e9835f070e 0x15f4082838f103e 0x2d442b086d107c2)) (q (w 0x2b4414802502c2 0x88a12cc3fd0132 0x33d423b81c303d6 0x7e41828aaf07be) (w 0xbc4175851900ca 0x2e3c51d86850e7e 0xc9c11484eb0116 0x1f4c7318bd504d6)))) (q (q (q (w 0x15f4082838f103e 0x5845a8856107c2 0x2640568829004a 0x2dea045c25907fa) (w 0xbc4175830503ce 0x3520f3c6850d02 0x120c34181671756 0x15bc31682f10f6a)) (q (w 0x349429581f914aa 0x209c0f384dd09be 0x20c438284eb13e6 0x207c415826b03b2) (w 0x4140568829071e 0x158404c83e10afa 0xd8412c802502c2 0x3561fe808b06c6))) (q (q (w 0x15b43138cbd1af5 0x3494295857b03f2 0x41405684dd09be 0x209c2c58ecc83b3) (w 0x20c427581d903ce 0x2b4414838f1056 0x2641f0857d020a 0x96401281610ac2)) (q (w 0xff4045836306c2 0xccc68041d9864e 0x3541d181d91896 0x5841fe881f1056) (w 0x5845c7808b004a 0x1b0c2b84025804a 0x3560df88228117 0xe84124824d0b81))))) (q (q (q (q (w 0x30dc2b541bf84aa 0x5a440e41d98a2a 0x35441441e7804a 0x372c41841eb815a) (w 0x9662bd85130453 0x3694270847907f5 0x2b404c815709d6 0x9440e83770ac2)) (q (w 0x1ddc1144347820a 0x15742bd88331056 0x9440e83470a56 0x26441781eb03ce) (w 0x207412c834683d7 0x20bc0f580d5004a 0x79c05688290132 0x94393881c81ab))) (q (q (w 0x2b441485e31006 0xb3a056c099105e 0x305204cc09901aa 0x6e41b741e78792) (w 0x7ae1358c5303c2 0x116425785050a0d 0x7ac1d7832702fe 0x414401815300f6)) (q (w 0x1f4c1bb87270a96 0x209402a8831015a 0x2644118025103a 0x9440e817701aa) (w 0x200a04cc0d5104a 0x20743e98d3b1916 0x3544128099004a 0x2660df86f6804b)))) (q (q (q (w 0x2422056c6230cc9 0x2ccc25f40d59b7e 0x7ae23c8d7e82ff 0x92114c54d08ad) (w 0x65c4384259867a 0xcf61a68024859f 0x2a0a1a3c44113cd 0x1534610434d8fc6)) (q (w 0x4a4637436f8a86 0xdc604f816702aa 0xf862a2854f1685 0xff62ad85551685) (w 0x96e24a825b0179 0x194c13480b50901 0x25c65d40b5912e 0x37475e82f30696))) (q (q (w 0x1f4444a40978fd6 0xf8443f84a500f2 0x25c04783fd10e2 0x20f204bc08d010e) (w 0x22542958097134a 0x21fc1fe887100f2 0x2aba04bc08f07c2 0x1ab409082b30262)) (q (w 0x26c5a182230f22 0x2343f580a1013e 0x48604b8087011e 0x96c43f8dad0169) (w 0x15c031806110e2 0x3cc5a187910206 0x55c08f811b0446 0x1fac090815510be)))))))) (q (q (q (q (q (q (w 0x21c047808d02ce 0x1fac0468ec3012e 0x21fc6ae8894812f 0x4e4283851f016b) (w 0x88c41e8317063e 0x25c0b387eb11c6 0x20f2090c14d013e 0x21fc098cd5d06ee)) (q (w 0x9428f8c0d112a 0x194464a425b81da 0x264c28b8853111e 0x225434b883d04d3) (w 0x24c46a38741112e 0x484112825b1422 0x59c3f58b4309da 0x534050835f0236))) (q (q (w 0x346076802501a2 0x88c12083dd08b5 0x303424d8139062e 0x4c609880248243) (w 0x4c444a89711681 0x3b4068812110fe 0x46c04b81670fd6 0x21fa068c09f0142)) (q (w 0x20f2090cc0d1aba 0x25c46068025016a 0x4cc09a83431506 0x1fac050809f01a2) (w 0x2d608d809702ce 0x2ec225846f1685 0x4cc09a823709f2 0xedc58b40d18fd6)))) (q (q (q (w 0x54404b83e107fa 0x4c444a414d82ce 0x534291852710fe 0x25c0a880d1025e) (w 0x126c1f0412f82ce 0x2ec03489d310fe 0x1d0411b883d016e 0x374076812f0272)) (q (w 0x1fac05a815101a2 0x2d608d809702ce 0x2a0a068c4951819 0x3b6441e412f86f6) (w 0x1a4068887f025e 0x298409a80b70176 0x5240a580cd01a6 0x59c3f580b501e6))) (q (q (w 0x2eea05ac11b012e 0x28409040d182c2 0x25c444a8343004a 0x59c08d814f013e) (w 0x2ddc25f41218fd6 0x264c28784a50992 0x357443f854b10e2 0x2254090813501ba)) (q (w 0x27c1a18971004a 0x3ec0a9814f0a56 0x25c0b387eb111e 0x30605a811b0182) (w 0x4d427c844b1685 0x53c05d80cd08de 0x2a0c04f828302aa 0x59c3f580c1107a))))) (q (q (q (q (w 0x30605a811b012e 0x15aa066c8d910e1 0x129c5008c0508c6 0x3342ae8897097a) (w 0x214c4478947066a 0x21fc5a184390a56 0x2d0c6068527112a 0x13e401280dd0142)) (q (w 0x4cc0a9814f0a12 0x304069813911b6 0x25c0b3811b016a 0x144c75e84bc816b) (w 0xa6c18c40c1856a 0xf7404a80cd81e2 0xf8424f85230176 0x25c0b380c110fe))) (q (q (w 0xad405a87910136 0x189c22d40c18d62 0x3c61ee80d3893a 0x1e443883fd0a4e) (w 0x30604b80c1112a 0xf7404b852701a5 0x304252887107fa 0x25406680ba8243)) (q (w 0xad404d8097093a 0x129443883fd07ba 0x2d43c881670182 0x357441e40cd8242) (w 0x33422580bb051e 0x152c43f8121112a 0x129443883fd0206 0x25c0b387eb0182)))) (q (q (q (w 0x2d605a87910136 0x21ea060c7d910c5 0x3a46e140cd813a 0x1e4549809c8243) (w 0x1302098c0e9025f 0x196c582414997fa 0x53672386628297 0x2e4a12dc5450a0d)) (q (w 0x11f40a74283865a 0xbcc012428f82a6 0xbce2a48c408567 0x21f218bc0e90de9) (w 0xf1c6b2431f840e 0x81c610437b8c2e 0x101654d802487fb 0x15e02c805705dd))) (q (q (w 0x92220c20710e5 0x129c602444397a6 0x65425e84c1068e 0x280435f86f50466) (w 0x2d2401244498d32 0x11b61a98c3888b3 0x17bc310800b0cd5 0x11be082863e8017)) (q (w 0x11f60748b2109b9 0xb121b2c75106c9 0xcd40f284c58462 0x135e6588a92899f) (w 0xeac6f78af719c1 0x13f60ca831689df 0x42227fc07910dd 0xd4c1bb8169146e)))))) (q (q (q (q (q (w 0x1e422387e28213 0xddc0848189030e 0x141628a892e8213 0x22f41b2c72b06c9) (w 0x146638c8d3e8a0f 0x3862294c0431c29 0x3ab4685452d8652 0x39406f86f91296)) (q (w 0x35c3fd80248a63 0x29c4137454d9032 0x244c2a682fd1b42 0x9be2c785f1183a) (w 0x922a6c6991929 0x9be13780d71aba 0x9bc28ccde90a31 0xabc4a2801684df))) (q (q (w 0x319411181b50c46 0x16a469a8ac08af7 0x27242bd86250362 0x307406b8d2b09ce) (w 0x211c34c87d70be2 0x163c1fc88490a32 0x4ec32185610d6a 0x211c289858f0be2)) (q (w 0x9bc6f486b50a32 0x9be2ab83848277 0x32522bdc3d9002d 0x2744444457d8ce2) (w 0x171623b8e668b6f 0x9441d854d1115 0x5c23c89728a9b 0x15e42b9851d10be)))) (q (q (q (w 0x15cc0b583188ae7 0xfc111854d1d86 0x185c31281850076 0x33045838bed10da) (w 0x30741fc86b501ae 0x14642db858f0be2 0x16ac2948ac08077 0x5ac06b8318807f)) (q (w 0x188c21a803d0a32 0x17c406b803f0c4a 0x13ec67c43198b1e 0xc6c09944fb8d5a) (w 0x15e427d84b51302 0xabc00980d90632 0x188c111843507b6 0xf4187803f0c4a))) (q (q (w 0x17c460e80d709ca 0x3acc59b40138b1e 0xf1c009883b0662 0x1ad406b80250076) (w 0x4ec69485190b6e 0x15f416040139bd2 0xfe2a58c608077 0x140406ccd1310e1)) (q (w 0xc3e689883c8277 0x2ab218cc34305a1 0x26843b3437586ea 0x12d606f810b1a7a) (w 0xc62003c0070049 0x344c43f431981ba 0x213228cc01309f7 0x2032294c3cd0662))))) (q (q (w 0x146628c854d9bd2 0x1f9c11c8401135d 0x146401282f70552 0x2b3c0778bce8803) (w 0x100415482f712fe 0x18d2200c519004a 0x109673384250926 0x381222dca4b08b5)) (q (w 0x1a0412d8017164e 0x174c31b86430cf6 0x109228cc16b0baa 0x9f428c44258b8a) (w 0xb8407980d9094a 0x17d4532802514ee 0x13ec1050026 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1026874047126208553),(5,9335092958718997307554),(7,8121024599),(9,16711999717),(11,119860593524869),(12,8486502191235264528531),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(18,1474612),(19,468400752277233669),(28,10773348932546904498180),(29,4612172442925298786324),(30,1613965),(31,139103322177751),(38,68725651152941),(42,16980385985),(43,104465953792135),(51,7305658333200229924999),(58,35736879530001),(60,2072663),(66,106114214805664),(69,2535541388632694783153534759567392),(74,990906280989720749),(75,125354057506916),(76,7890119810544699950081014011101216),(78,16912449623),(82,126459139006569),(83,557140121178959017240054464662),(85,2988665306904222900233),(86,8781695140107338227888),(87,127557308907629),(88,454899300049461268),(89,563017030409134125),(90,8412719680051911360565),(96,2031683),(98,17282053283485685419283165918626234387),(99,57180846399558),(102,16913186940),(103,3911115110478472429574),(104,103910358917182),(105,9335043405928150999180),(106,9335092958719802507432),(107,15504023733),(108,1026938368556441641),(109,14429888659),(120,76472970796827534550990980),(126,8523395679932774629508),(132,2072769),(135,468418346275315733),(140,1148517422460141730),(144,68725986787381),(149,139103456428220),(151,6510272532),(152,6510272565),(157,9335079439671092756533),(159,8120885289),(160,7674705805214861066376),(161,8301732974134400450693),(164,13429720633001692725268),(165,72241878042672865983471784),(166,628944875140655644594675253422),(177,1010196854899893407954611224620),(178,1148557008704020642),(182,1139516820946174097),(189,1842008535035191302),(190,140204712763580),(191,32039412254174128237494276),(192,89620130758708),(193,876630),(197,140200551743609),(203,117654522871849),(204,129757876101284),(205,468429890140667909),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773348927599370608644),(213,8707908163810150654085),(218,810742502202318980),(219,9335065932723052347456),(223,3837386676580475330592),(224,1324114368627269641),(233,1035923583082487942),(235,6778708021),(236,563017030140936269),(242,69827377856572),(243,57179973984297),(244,68727664844877),(245,15436669071),(246,257522056057358826755571580948),(249,4612176961917619044372),(251,468427692728123400),(252,126457663250599),(253,1139530566855147724),(259,15100485719),(261,59380608049250),(262,1139534412930908308),(263,9408979019704269529184),(264,62871005538427247334113413),(265,3557105696),(266,1436706559140151340),(268,68725852823612),(269,1139536614570500116),(270,113811064619153),(271,999917328065298598),(272,68725987008580),(273,102266259734690),(276,1148541614803247264),(279,123709555343565),(282,1031448572636569773),(283,105016045478050),(284,123155436830816),(285,2576168109073645555594934409068610),(286,53332488609824),(289,1067474069577007252),(296,136903627645106),(298,468430990793498671),(300,869298643609600052),(301,137454054760658),(303,101167217893526),(305,8707750515283405938852),(307,17114833059),(308,37885574055411651888499831880175493164),(311,1148538314254712982),(312,224854557237254),(314,7084364967106554347584),(315,68723839180817),(318,616563963331917071573681414185),(319,136349576364152),(321,68725651234869),(323,66525822763049),(327,932349587209011350),(334,936843840987472014),(338,1035947775090065607),(339,12027736550504854511622),(341,127558852305022),(342,3173137230899041058820),(345,12953526324),(347,5922721126019523290836145675747332),(348,1026944424730042468),(355,76473007717344430653874309),(356,1787965338097467410),(358,139104932896956),(359,125358687567913),(364,1071984270167023791),(366,8781663611061588770958),(369,6174728245),(370,999917328065257639),(377,1148541614467416226),(389,13503588686185123004494),(390,53332153065504),(391,1026926272452141097),(392,68725986926624),(393,7121258461852519940258),(394,722988418703555085364703068164),(395,6174449700),(396,6789217068525882195989),(399,1144038014772559993),(400,66525151658025),(401,35738154770449),(402,1044962122311327879),(414,139101174472756),(415,57180980633668),(416,9335043350396437823541),(417,103915996954786),(418,1139531664151920802),(419,68727664648261),(422,963876435814367318),(423,314474552821518694062750154812),(424,9335097462319429984424),(430,140203706269883),(434,3910998008641085620268),(436,174830805057599),(437,4501460462632102674469),(438,2109620692288901005924648429363204),(439,9408852910117939150934),(440,8191291221915823628433),(441,1148557006153949346),(442,1040437629144154287),(445,1044961014946766885),(446,1139538262832316561),(449,140200551743650),(450,999919526551486614),(454,16711983285),(460,7600914345112611504272),(463,127008962699471),(466,8121000023),(472,76471494534826903252738116),(474,80273342496835),(475,139103523487844),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,38387232118904810627211272),(488,127008962617540),(490,105561505751093),(493,13691822212),(494,15302434948),(496,1026944425065545828),(499,102266460979345),(501,463926291654320166),(502,56631157776391),(503,9150589481488435691670),(508,140204444541154),(509,126457663250566),(510,8302016735549635264633),(511,140202162528418),(512,136904701640800),(514,106113745027124),(522,5838651412),(524,9150593988936689303702),(525,119688268305293361396875330),(526,50581561843732),(527,563000534983155748),(528,103910023274516),(529,15053020595190753755202),(530,623997043992418863841178869894),(531,923326993851793540),(532,9335083925129450070164),(533,68726725271643),(534,932334193106534532),(536,121508718878740),(537,986377388634980484),(538,13691822229),(539,119860593524899),(542,15053115172981817532478),(544,1035951623715627110),(545,1148539963723497524),(547,118210252128422),(548,2576175536713512260924319757312020),(550,1044961022799651021),(552,76775349870719781284741294),(553,92368640589844),(555,1013431976714690720),(556,14429986868),(557,4462645157824390220962068162945077),(561,69827377635407),(563,4686022491057880162372),(565,57179973926953),(566,139101174481041),(567,999917328132481193),(568,1031430430359199906),(569,8302007724501015724182),(573,1076479072627450006),(574,8191327264454120013877),(575,9408807865323961450646),(580,69825297129531),(582,3556950024),(592,6789217039385266790497),(598,6912925715),(601,37782953708079374922121269),(602,2150175605558739445819580080103433),(610,490925348289355796),(611,31435871780664538833403927),(613,8560329672983143260247),(615,572025875709927444),(616,4649056922773817245740),(617,37480611406061045989883941),(619,69827377766487),(620,67103352950430142594613351),(631,5172492351217253351121109176828038),(632,9334597492382785511465),(635,1139532215585603648),(637,1026943866785669161),(638,55531511652393),(639,139103255052384),(640,139102583586856),(641,468400752277372935),(642,2576175538225075449395465035399212),(643,314474552821482664165749669932),(652,574474001996425829551942131837),(660,4612154448318334148649),(662,4362559541),(664,2576128482901764983543865538682886),(670,936844940499099784),(671,311992929939422362203222278210),(678,136904230830120),(687,122060220670106),(699,68725986951233),(701,1031444175261311109),(710,213861857525859),(712,1026943868463816800),(714,8191138089631076319382),(716,454917993693224980),(717,1134999473396588649),(720,56630687858729),(723,7248601189),(731,138555176222816),(734,139104865665144),(737,67103316034376716024807432),(739,139103322202233),(761,238718270792957957),(764,16711999657),(769,309517049897758597850946093072),(770,1148547661311639727),(774,3173137251242355195924),(775,1842020080779714564),(776,68726724976693),(777,55615273738284145050394711),(778,8486529217774857560160),(782,1639370194458083372),(790,9150449856153273024662),(793,441397847553171506),(798,572024227247915055),(806,9408884439714182652111),(807,1148545463832322223),(810,1144045712428351662),(811,108305922301972),(814,38387896246718663949074440),(815,88515048620080),(837,8191129076934129139854),(838,963875881494577216),(840,16711876801),(841,1117016417008877632),(848,69825297096763),(851,1139531664957227170),(855,1144052860663316666),(858,16711983297),(859,563017579627978772),(864,468412297619251205),(866,9335183018066892357672),(869,38388006918186353922916405),(873,1035933475532513344),(874,4685972948162437439538),(880,127005942448278),(886,1751936540138848260),(887,3557031944),(888,1769950938648330244),(889,1787965337157812228),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,105015374389413),(896,76473819184912146277613718),(899,8523702366),(900,262470492037476332793191841836),(902,37480611406061045989883948),(904,1130504671607119966),(906,3219749),(907,3252517),(908,139103724937437),(910,3350821),(911,572024229395554336),(913,3252519),(914,3285287),(916,3350823),(917,1769972931565568044),(918,1787960941393371154),(919,1783483730447679532),(920,7121271970452378763414),(921,1819512527466643500),(922,1842030525603495980),(923,32038674262801896899411984),(926,17614380552460606341468262458105921544),(929,14352044320389790793794),(930,14499618272979467206722),(931,14794766178158820032578),(932,2109623158496576760461501847879684),(935,3350845),(937,123708011643042),(939,314474552378742799696000467005),(940,89618654371945),(943,3252551),(946,896320791397974151),(947,14610298737421724516418),(948,136904567431383),(950,16979877909),(953,3318097),(954,8301823051074750234764),(955,38388006936217796809031732),(957,307041169819187842248950251586),(958,3318109),(959,139105000005837),(962,3318111),(963,101166815166614),(964,140202833830081),(965,3219821),(966,80273342496875),(967,756685010740740136),(968,1026900988382969956),(970,864771401797632064),(974,1134987379439861884),(977,1143994578694602878),(979,572025878663061551),(980,963850593599782998),(981,1035908187637710950),(982,1008886589873487968),(984,1040435979876663446),(994,104465752727702),(998,161085232005129),(1000,68725986967572),(1002,122060220809414),(1005,54429382639636),(1007,562985690569449504),(1008,124809201172684),(1010,140204712976574),(1012,572025879132741702),(1014,9408979015856448610466),(1015,1148557008301703330),(1016,3911124117678197342214),(1017,572025878461538351),(1018,1148541614803312785),(1019,1787965339506745350),(1021,53330676457513),(1023,8449599692039964360844),(1028,1031413933254680597),(1034,69827377741871),(1046,14905203422929881440260),(1051,3837377668281373466660),(1057,139103322169489),(1062,3837377668281373466665),(1064,2150098844208105591415719610859524),(1066,2150098844208105591415721020260358),(1068,1117012568181407864),(1069,16980295843),(1070,860256254814593077),(1071,999903583431557262),(1074,1116972980930379896),(1076,70126146709422142042578965),(1078,1121522216464916676),(1083,722988418740655753939327975428),(1090,118209379639458),(1096,292763115857379348),(1100,139103657705574),(1101,14905541226988472623148),(1106,32947139744644019507281964),(1108,67102983902946036691419280),(1110,68727664730189),(1114,56631157776466),(1115,101167217877125),(1116,104465954152598),(1117,846777897163497605),(1118,69827377741886),(1119,17114554558),(1120,779213455983067284),(1121,8389435469),(1122,69825297276990),(1124,4026966066),(1125,56631157776406),(1127,1071984270166614182),(1128,140203706269907),(1129,6509740049),(1131,307041169819174327052021547028),(1133,846776246486589580),(1134,71939646349011352927617092),(1135,477432143270805510),(1136,123708011520124),(1137,106115691282594),(1138,495453140528439366),(1139,140204712886460),(1140,1116981226327769152),(1141,262472306053458114634320543810),(1142,614084758006532751171349807224),(1144,1148544913472061602),(1145,140200081932438),(1146,57181383393316),(1147,140200082030742),(1148,1139538264443338948),(1149,572025878663061536),(1150,140204713017532),(1151,14610384306913283522592),(1152,2150185501824687082370019671310342),(1153,869295894964748433),(1154,1130525566757953686),(1155,139102986444962),(1156,139103590645948),(1157,572025879535558743),(1158,103366442524819),(1159,584377824689863829335480598569),(1160,1044962122311000230),(1162,32989308690452),(1163,2150158270771006118239079124811820),(1164,4021858607171692167176),(1165,105015844151461),(1166,139102986543292),(1167,16980222140),(1169,1013423728363749521),(1171,1013430876934693071),(1172,5839028244),(1173,69825498669118),(1174,1139541563179573456),(1177,37386952409108),(1178,4563820564),(1179,139104999973045),(1181,1139538263033618601),(1182,12349366422),(1183,1071984268623085677),(1184,69827377725500),(1185,572025878327337013),(1187,563000534983155732),(1188,1148557008301646014),(1189,571992889958408224),(1190,139103322226833),(1191,274854729019115366590001463342),(1192,53332622712849),(1193,140204713033950),(1194,140204712632482),(1195,9408875429213171417238),(1196,2150190453584585897409895756611588),(1197,1139514621721690274),(1198,130300517498940),(1199,15302434981),(1200,1148555359436914878),(1201,68723436593188),(1202,101167217803412),(1203,6778749010),(1204,101167217819798),(1205,16980336855),(1206,14831886423),(1207,1117016417612996728),(1208,139100905914530),(1210,468430992873545735),(1211,9999974468),(1212,130300517498972),(1214,486445941139406916),(1215,101167217688724),(1217,124259512541371),(1218,1013430327178879111),(1219,139100570427539),(1220,3837377660034230853670),(1221,9335043388883439091857),(1222,139100570427525),(1223,66527232049160),(1224,140203236565190),(1225,68725651284021),(1226,3173213815732541898756),(1227,55528894308372),(1228,140204511707351),(1231,125357211033664),(1233,1117016417478754424),(1234,68725987065921),(1235,8781695134059420057773),(1236,1071984268623323309),(1237,130857454665901),(1238,88859885128367218314510359),(1239,136901815607429),(1240,127558718431395),(1241,1148555905367113890),(1242,468429890140889129),(1243,1071984268556165296),(1244,120411020517526),(1246,106115221553314),(1247,139103657795686),(1249,140203236565127),(1250,8707854109071898083461),(1251,69827377856604),(1253,6778748948),(1254,562979093835259945),(1255,1117015867790123206),(1256,138555177050236),(1257,53330676187144),(1258,55530035380265),(1259,4095636594410358423596),(1260,454896551270432809),(1263,103366442524836),(1266,2576168108166656024956687278940204),(1268,1787980734951243780),(1269,57177826205734),(1272,6174572597),(1273,59380608065637),(1274,125906430894253),(1276,69827377619015),(1278,4538191810746502094868),(1279,7084360464604760604712),(1280,68726725246996),(1281,4612172464368527114300),(1282,2617507847),(1283,7010591508204513697879),(1284,68725651431484),(1285,68725651308604),(1286,6778748981),(1287,1126026365982359730),(1289,9194176532),(1290,1139538264443338916),(1291,828761849185280148),(1292,3557179428),(1293,8707709976289488437393),(1294,53332488495121),(1295,136901815607460),(1296,11275468809),(1297,136901949825174),(1299,3557064723),(1300,6510231629),(1301,57177826205732),(1302,140204511707358),(1303,999893686149103761),(1304,122606351818844),(1306,139653278580805),(1310,136904768749782),(1311,5839044630),(1312,1121513967375269952),(1313,117661570228358),(1314,2751725590),(1315,572010485164728352),(1316,29139809861637),(1318,8781695141208057888974),(1319,7674638263316085088398),(1320,1148557009173708864),(1322,6510329873),(1323,2751725588),(1324,55528894308390),(1325,9371909852130196578344),(1326,9408965495159814340742),(1327,1040437078246555688),(1329,68727664812092),(1330,16712007861),(1331,1010196854899879905402200621122),(1332,130857454641328),(1333,16711983288),(1334,136904298913976),(1335,4563894325),(1337,1139516820946174112),(1338,455613924244684047221216583716),(1339,16711999672),(1340,8117414164280642797713),(1341,1013430327178879174),(1342,118761685827731),(1343,1148555359034204353),(1344,4464575992131244785671),(1345,106115557081250),(1347,572024229798330447),(1348,1026926273660190740),(1349,109413756452999),(1350,314470321470415540720478142508),(1352,136904701575352),(1354,127005539819670),(1356,3911124117678197047316),(1358,50583038468167),(1359,12953518242),(1361,1013428677844263072),(1363,101167015452695),(1364,3557105686),(1365,1581123),(1366,1040435979876712623),(1367,1126004373065261234),(1368,1148524020201046182),(1369,846777897163235461),(1370,140204712960188),(1371,103908211408944),(1372,56630687973398),(1373,1117016417612955768),(1374,1135035214705164388),(1375,9408911461310067622054),(1377,140204511650014),(1379,1135033558257049705),(1380,127008962560166),(1381,9298194966416557285481),(1382,292768063928246304),(1383,1040432680938946695),(1384,1130533264211607716),(1385,123709958095056),(1387,8449437547608159715461),(1388,131403989008559),(1389,14610384314611744227394),(1390,1013431976446238880),(1391,110016824845891426551627796),(1392,139103590449315),(1393,15101288656),(1394,999900284091367574),(1395,999917878962077875),(1397,8301827554674377588872),(1398,8117414159882596286597),(1399,544992186539229222),(1400,123709823770784),(1401,1139540462862303355),(1402,140200686035079),(1403,1148544911525945506),(1404,6494006103054195196039),(1405,1139536064882180192),(1406,2150192940648704214791291052507140),(1407,6912925718),(1408,136901949825159),(1409,1139516821281816738),(1412,106115020144790),(1413,69827377872958),(1414,1148539963522252962),(1415,9335083946571133788180),(1417,138553766936645),(1418,125355601207437),(1420,63777626147688221615734916),(1422,1135032458745421929),(1423,1837528578062385196),(1428,532369834048249402894339637383),(1429,2515276312909971341079932716826660),(1430,846777897163571333),(1431,9335079445719279796372),(1433,3911083585281550499844),(1434,16711876789),(1435,37387422310420),(1436,140204712902846),(1437,76472970796818191319736488),(1438,752158315597078564),(1439,140204712845519),(1441,1026940575633997924),(1442,72241619747713540456177789),(1443,118210453504178),(1445,95119098388615),(1446,1135032458744864809),(1447,6510305348),(1448,69825498669088),(1449,1139532214645293120),(1450,140204712845502),(1451,136901345591444),(1452,106115490029732),(1453,1567320846489067599),(1454,549493036850495509),(1455,101167216721928),(1456,70126147029208501911461908),(1457,1139535515060002990),(1458,37480611392548597437677612),(1459,10805051408),(1460,981902380201853007),(1461,981897982156210240),(1462,140203236532443),(1463,9298194909241751183401),(1464,6778650665),(1465,1013431976647590081),(1466,38387305910397900708528134),(1468,468430992672219143),(1469,1139536614974103716),(1471,1139515171947372722),(1472,1040440377721823380),(1473,572025876515348512),(1474,68725986951200),(1475,38387305946426697727492102),(1476,55617265986634759698915396),(1477,9335115471767049961634),(1478,631425288912419899384035377314),(1479,6510190624),(1480,572024229798355023),(1483,69827176046639),(1484,981897982156013608),(1485,544994935452770372),(1486,8707800048278948495422),(1487,139103590645953),(1488,140202833838225),(1489,1148544363917541526),(1490,103366241058964),(1491,3837107434709061795847),(1492,108312969494662),(1494,32947139749148716095815684),(1495,57181383303245),(1497,37480722203628425615786028),(1498,6778486837),(1499,2751725573),(1500,59380608049244),(1503,32038895664264827462058000),(1504,262472305868950137102397882384),(1505,12752191651),(1506,106115490029716),(1507,17114833118),(1508,37782769240639187515318308),(1509,69826370846779),(1510,140199679279254),(1512,1144020420103487504),(1515,1004420927289540672),(1516,68726456885325),(1517,20605143555358485742725729717542469676),(1518,68725651284027),(1520,140204712624301),(1522,468430992672809039),(1524,1148557007630278818),(1525,923334141616988300),(1526,75264081897717705106325636),(1527,968379481457655872),(1528,1148545463832150192),(1530,57177356419108),(1531,140204712566957),(1532,123709890871459),(1533,932341890627543180),(1534,1639370194458026028),(1535,17114833071),(1536,8486511172590022500448),(1537,37480722217145821701881900),(1538,269902968788186869195566759980),(1539,468429892825489444),(1540,262470492037476332790708486148),(1541,269902968788186869195566759997),(1542,123709890871443),(1543,9334899274795613192337),(1544,108308875231240),(1545,68725651497020),(1546,57179973910569),(1547,14905446628855839596585),(1548,9408911461862038290630),(1550,127558852821167),(1551,139100905013300),(1552,981902380337037398),(1553,1148548762098712766),(1554,1148557008100040866),(1555,1148539963723579554),(1557,614085362469514625425823940728),(1558,110016861721360227189096492),(1559,21103644601263457654040081686669410348),(1561,57181383213061),(1562,468430992873914404),(1564,106115624304785),(1565,999917878961684551),(1566,140203236565158),(1567,7674638256168252850309),(1568,140202632118434),(1569,122408425186410819356295234),(1570,119688342092277903713206338),(1573,68725987065888),(1575,140202162454706),(1577,106115355779234),(1578,828751950023196724),(1579,4362256401),(1580,1130504673687797908),(1581,139103724937380),(1582,70126220933327874010955926),(1585,7121298993149788831904),(1586,71335183677961894102401192),(1588,69827377872990),(1589,140202162454709),(1590,9408974512256620175567),(1591,936844940499099788),(1593,136904231796929),(1594,8302034753246746378385),(1595,468427692862636064),(1596,15089670863666976956420),(1597,5838733319),(1598,1148557009174143191),(1600,98531291680774055686422596),(1601,468430992672677956),(1602,3837386691975785865248),(1603,2150170653798176453410861072367660),(1604,1044962122512515238),(1606,77077507502626044578029774),(1607,8389353540),(1608,6778748933),(1609,5172564151737207253092909745405990),(1610,563017030878896181),(1611,131407076188294),(1612,1144052860663316671),(1613,68010157747887788702957702),(1614,6174179347),(1616,139105000005852),(1617,1044961021390258340),(1618,139102986289314),(1619,1067410293070250052),(1620,4362240017),(1622,1134999471584419880),(1623,8486475169637499846790),(1625,126455112474729),(1626,7674638263316085088392),(1627,8389435483),(1630,138001461330070),(1631,6912983127),(1633,6457112614906776092808),(1634,76473265944723366846775390),(1635,815243901531111464),(1636,8486358059002610696360),(1637,125355600846953),(1639,37480722203628425615786021),(1641,10810269458237556883522),(1642,6174449683),(1644,57181383442468),(1645,6913040420),(1646,7674638256168252833927),(1647,7121298999747529670801),(1648,1035925232349929606),(1649,4464607518428148318249),(1650,1031425481885761669),(1651,77077507502623843809411206),(1652,436899747497435168),(1653,563003285842878496),(1654,563000535318634528),(1655,6376087572),(1656,129757876101316),(1657,4021858608821228085286),(1658,126457864577158),(1659,548917),(1661,69827377520690),(1662,8389402691),(1663,140202632265903),(1667,8301967182757513920662),(1668,123153825849411),(1670,140202833731774),(1672,14429741119),(1673,6778429481),(1674,139104060408001),(1675,10773348944092581953573),(1676,8120721449),(1679,17114456254),(1680,140202162405542),(1681,2147647505),(1683,292768063391268881),(1684,16711999704),(1686,1013431976714698945),(1687,16711983320),(1688,66523675041828),(1689,999917878962151559),(1690,14027366532),(1691,136904768757975),(1694,218257487446025),(1695,1139547610292125864),(1696,139102986592444),(1697,1130525566757953671),(1700,140204712763554),(1701,118210453455014),(1702,1071986467646464175),(1704,1139534415481462938),(1705,999917326320287889),(1706,140201759989950),(1707,1148557008368713909),(1708,9150593988936957878422),(1709,562985691106394148),(1710,68725986828341),(1711,7674768869354546274440),(1712,923334691372802184),(1713,139103590686901),(1716,1117020816129425449),(1718,1148517422661386385),(1719,1148544913942167758),(1720,1044961020786090148),(1721,140204712960220),(1722,1026926276277772352),(1723,53332622934095),(1724,222655533981702),(1726,8781713156154913759408),(1728,140204712927439),(1734,1013422626436186257),(1737,1148545463832068262),(1738,9335097463419545591976),(1740,69825498677327),(1741,88859885128367218314510342),(1745,68725986852924),(1748,118209849376915),(1749,563000534513369133),(1751,7674566190327542120583),(1752,140200685994045),(1754,9371981942711529709673),(1755,1639370194458083389),(1756,1013430876934627488),(1758,1116977928732704888),(1760,53330676514864),(1762,869295895300292768),(1763,13691822245),(1764,1139538264174731440),(1765,16980222145),(1767,544996034964398118),(1768,544992186538844167),(1769,29140346839060),(1770,35738288988177),(1771,112711687209105),(1772,15053020599040051101762),(1773,454892702778163205),(1775,468430988847120391),(1778,454892702644117512),(1779,16980336821),(1780,2039977),(1781,9150598492536652349600),(1782,270245117183557637),(1784,1842008535840464902),(1786,7342632901535245418628),(1788,999919528229519510),(1789,68727664689229),(1790,136349106503689),(1791,2150098845719447346883892655210500),(1792,127006345175209),(1793,9408852905719624155286),(1794,123709957972128),(1795,106114214838422),(1796,309517049787010571166598676524),(1798,563017029805154349),(1799,3984965149812410785837),(1801,104465954029703),(1803,544991085618315332),(1804,4027015221),(1806,53332622811168),(1807,68724040671285),(1809,628945781760990156851004973196),(1810,69827377356839),(1811,1071984268623061157),(1812,32038674249289998237229062),(1813,97868280283286),(1814,1008926177124515936),(1817,38387896273771601955930159),(1818,454892702778335252),(1820,139104060407987),(1823,103366241099940),(1824,119687567288493311217205314),(1825,140202833838296),(1826,123709958094993),(1828,6778667028),(1829,554003234286264358),(1830,6778667061),(1832,17114456257),(1833,91816200634409),(1834,1135026966690889852),(1835,722987208486467894123423760388),(1838,65894242622850078675615876),(1839,468427692258238472),(1840,468430992672546863),(1841,53330676531248),(1847,139104060448956),(1848,17046528094),(1849,2150190453584401461496005454520324),(1850,10773132750418941878293),(1852,13691822217),(1854,864783495552901184),(1857,8389492827),(1858,17114808545),(1859,3837377681476049936437),(1861,47831507435527),(1862,8560329676284295921814),(1863,140203236507841),(1864,17114833121),(1865,140200082030758),(1866,10847153946333620658216),(1867,563009333223759925),(1871,6778707988),(1872,76775497453693314715222190),(1875,17114652897),(1876,1013402285940146216),(1877,8412724196295184293984),(1878,14905446628856040955950),(1881,123157382692885),(1882,136904834859108),(1883,140204712779966),(1885,468430990323638319),(1888,125906699329705),(1889,12819202210),(1891,53329065574417),(1892,88859885128368867581952006),(1893,127006345150599),(1895,125355265302633),(1897,1116998823279165560),(1898,74962108724252676436459620),(1899,56631627259945),(1901,1135030266232406171),(1902,1148545463832027298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ce291851d002d 0xbdc03c80d90049 0x9f44e8868f1a6e 0x140213ec5f50026) (w 0x17d43478d3705fa 0x34a421285188af3 0x17d417080110026 0x146613e857913a2)) (q (w 0x75e40781d71015 0x146454884e50bf2 0x17d40098a65004a 0x364c40d427d84fa) (w 0x34a42fc82e1084a 0x17d4009857914ee 0x225a28cc27d0022 0x10946c985799a26))) (q (q (w 0x34dc17080d900f2 0x440098a771a52 0x17d4532802504fa 0x15e440d40d98a32) (w 0x1096031842484fb 0x10942e98ecb0789 0xb7c16d80d90d62 0x4c2fa8d2905c2)) (q (w 0x9403c813a81b3 0x274407d80d885b7 0x4c17e8d3705b6 0x201206cc5f514ca) (w 0x36453b4425861e 0x26a41c140d98802 0x19ec3728b430572 0x19045b68c6d1a26)))) (q (q (q (w 0x94009827d07f2 0x9a213ec5f514ca 0x1a641af8ec3044a 0x26aa134c9930a1e) (w 0xe121fcc16b168a 0x5ac24c82b907c2 0x3634020845a8573 0x4741cc8097016a)) (q (w 0xf8474681cf0446 0xae42c183f90a9e 0x142434c816b04d2 0x10940eb827d1326) (w 0xb6c4e8802505f6 0x299406c8a7705fa 0x344c20080130bea 0x2994012801303ae))) (q (q (w 0x34dc53b82fd0bea 0x1faa020c5f50802 0xbf402087cf1a26 0x4c532802514ee) (w 0x258c6ff40418bea 0x22546898818812f 0x1f3c2848ca4816b 0x36668980e91396)) (q (w 0x1a0c2ea84d51529 0x36460e8645039e 0x3643fd880e81b3 0x17e469484250082) (w 0x29940128a7705f6 0x17e405a80130bea 0x4c2fa8a65004a 0x34a4020856109ce))))) (q (q (q (q (w 0x3665028748816b 0x1040098d5d0849 0x2d453b82fb0bf2 0x4e2fa8a65004a) (w 0x10632183f10ba9 0x4ca05acd5d000d 0x65447a41d79db6 0x9f600b8e5c84d3)) (q (w 0x20e215cc46911d5 0x47c71642db80f2 0xfe61a1802487c3 0x38b2200c01d04f9) (w 0xc0c01244258aaa 0x116e2a588708607 0x2e8a28cc3c716c1 0x1294266801301e6))) (q (q (w 0x1336009881107ca 0x15f63d98a211cbd 0xffa2e2cbe90049 0x127c3d945c98f9e) (w 0xd2e1a580248b97 0x185c35c86cf1031 0x13044f983270a12 0x173607485dd176a)) (q (w 0x1aba180c3010049 0xbec54f45d58636 0x2e622fac7cf0be3 0x288420845f99546) (w 0x182e2848d148bff 0x149c28f8b3f1731 0x199c34b89788c3f 0xa6c6af46358dc6)))) (q (q (q (w 0x3b74659463f82e6 0x2cb401246518bb2 0x1f3c328800e8cb3 0x17242fa88171016) (w 0x39408945c99036 0x25ac5cc465180e6 0x182e30586270cb7 0x16743a68317066d)) (q (w 0x8cc1a38c050e8e 0x166450c433793e2 0x166607486750ce6 0x2fc24e8d591731) (w 0x354c046829317f6 0x1a451080f302ce 0x15843e781170222 0x1b4452d86890a56))) (q (q (w 0x32cc1cf8cca8ccb 0x2f461f80828d03 0x2dc02d8cf48d1f 0x2de0f5808d149e) (w 0x1a560f58cf50d1d 0xa94471811f029d 0x16c03180bd093a 0xa6c0b980b70d2a)) (q (w 0xf7c3e781eb0afa 0x1a6e007880a854b 0x1fa45318c0b138d 0x14d429786990a26) (w 0x1ab46ca88188d5b 0x204c403880f0bde 0x158c3f846af8b92 0x263c205806d0916)))))) (q (q (q (q (q (w 0x204c29a86af079a 0x1abe2fa88170b92 0x122c5998c091c91 0x2d3c205806d090a) (w 0x1b0e1e68c33131e 0x24fa305c60b1959 0x206463489c70c6e 0x182c2b584830016)) (q (w 0x1abc361880f0bde 0x3c40583f10536 0x15f43e78813100e 0x205c1ef85c9054a) (w 0x158c11d400b8bea 0xb1c3c7423b890a 0x5fa152c96b01b6 0x1b41e883c718ee))) (q (q (w 0x94074811700e6 0x25ac2c78b99054a 0x1b0c289880f1032 0x204c40383f107ee) (w 0x20141ef80c702c2 0x1a6c00988170016 0x2e92063c013102e 0x6cc0778c6f0686)) (q (w 0x202c40780fd010e 0x9400786c309d6 0x15843e78813100e 0x15b429585710906) (w 0x15f40b38161018e 0x4c40b800b100a 0x3a454c42a587be 0x121440982a5058f)))) (q (q (q (w 0x58406385710916 0x1992063c00b100a 0x2e3c211853f04e2 0x20140b08813100e) (w 0x8d405b42a58016 0xcfc1c18589078e 0xa9440d815717ca 0x444677866501e6)) (q (w 0x59c00781eb0f9e 0x31c40881610afa 0x201429586c3101e 0x201c40983df0016) (w 0x1e3c1f98b98854b 0x2e9440d81b302fa 0x1bcc06d8359188a 0x39c07480e1004a))) (q (q (w 0x202c4b582a501ba 0x203c0b08b8f001e 0xf7c00588050d86 0xa9640c88071026) (w 0x354c1e385890469 0x281434a840d0b7e 0x203c152804500da 0x204c40381670d86)) (q (w 0x31c40881610f9e 0xf7c00588050afa 0x8d6295800f1016 0x2e641af847510bd) (w 0x9ac1f3808f1cc6 0x59c4b580bd0172 0x31c0f587cf00d2 0x202c40c83df0afa))))) (q (q (q (q (w 0x8d42b78483001e 0x2e6005880502c2 0x2e420684b9022d 0x5841ef82350ada) (w 0x2ff205cc00b100a 0x1bcc215879b12ea 0x33b447f87090e6a 0x30c625856317ba)) (q (w 0x4540fb8485005e 0x6fc206840f022e 0x31430e402f82c2 0x34f4279842b0f36) (w 0x121424587090e6a 0x15c45ee8ced11fe 0x6fc289810b02c2 0x204405c802f02c2))) (q (q (w 0xf7c0058805018e 0x2da061c8071026 0xd7c1c183a104d6 0x59c33281571036) (w 0x15f406381eb0f9e 0x444079852b07be 0x2c40281610186 0xccc3ab84d08187)) (q (w 0xf9c1d18e63060e 0x12140b380bd04d6 0x15bc70e850d0906 0xbc03480c30ada) (w 0x201c2be80b9037e 0x5841ef87cf1026 0x7ac408800b100a 0x4c40b400b818e)))) (q (q (q (w 0x584402402f9022 0x124c2928d2c8173 0x353437240c38a8e 0x357440240c58c92) (w 0x334c43b40c78bea 0x8f4085ccb71922 0x201c1e685dd0b16 0x144c00988111026)) (q (w 0x201421c80c702c2 0x157462041bf8bea 0x6fc1c6880e83ef 0x31e40c80c7004a) (w 0x202a0dfc0f316ad 0x8d606e812f825e 0x9211ec331128d 0x48c0ab42a59446))) (q (q (w 0x128c3e8412382b2 0x2a2c4d2852b09c6 0xaa44b4825f03a6 0x201406e801305ee) (w 0x17d428989ff046a 0x374088881901e6 0x8d62fa880502c2 0x2d5a05cc5f50171)) (q (w 0x144c2fa89ff020a 0x3232183c2351032 0x2e621a1c42f0aa6 0x11d627c838d8ab6) (w 0x204401281bf1195 0x45225cc52b0026 0x108a25ac111096a 0x274c07286fd061a))))))) (q (q (q (q (q (q (w 0x145425a80f518f6 0x13ce0b08ceb0ada 0x13cc69e830d0ecd 0x15b428a84b501ea) (w 0x204c403816119d6 0x12d62fa88050a56 0x92c44889170581 0x15b2279c39d0746)) (q (w 0x12d425c45638a1a 0xc1c40582351032 0x296c35486ea846b 0xc642b6838715b2) (w 0x4bc4ff82f70552 0x4be5cc85f50f9e 0x291c40d838b1a3d 0x32b405c80c7025e))) (q (q (w 0xc1c4058819046a 0x31e4d780248173 0x92097c38b117d 0x6b4012423586aa) (w 0x68e0d18024835b 0x92169c2d30049 0x22e40124319916e 0xb46168802486ab)) (q (w 0x9217bc2f70049 0xb5401243498692 0xb5e16b802485ab 0x9225ac8db0049) (w 0x3bc01244b99176 0x3b6076802481df 0x92165c2cb0049 0x69c01242ff85fe)))) (q (q (q (w 0xbd617a8024834f 0x92154c2a90049 0x6bc01241a98352 0x6ce0d98024835f) (w 0x6d2182c2b50609 0xd6401241b5856a 0xd5e1ab802486b3 0x922bec9df0049)) (q (w 0xad44ff460b943e 0x1a564bf80248ccb 0x92357c98d0049 0x2acc01246c394ca) (w 0x1c0e50b80248deb 0x92382c95b0049 0x2b5c012425f84be 0x36e06d80248e17))) (q (q (w 0x92387cc250049 0x2d64012472797ee 0x1cfe5d280248e77 0x923a0cbc50049) (w 0x2c040124747926e 0x1d5e59d80248e9b 0x923adcc6b0049 0x27d40124763998e)) (q (w 0x1dbe67280248ed7 0x923bcc9650049 0x358c01247839ada 0x1e966f380248f43) (w 0x923d7ce3f0049 0x1f1401244a18942 0x1c0638080248f6b 0x92106c20d0049))))) (q (q (q (q (w 0xad4759427584ea 0x46608c80248f73 0x923e2c90d0049 0x2cbc01247d39d82) (w 0x200e15a8c648fb3 0x9240ec9870049 0x3804012416582ca 0xd161a28024903f)) (q (w 0x92410cb5f0049 0x2cd401248239b8a 0x209e15a8bec904b 0x92414caf50049) (w 0x35c012482b9aae 0x11c6238802481af 0x92417cb810049 0xc4c01244298852))) (q (q (w 0x35615a80d48627 0x92418c9690049 0xad40a5483398b2 0xad627780248297) (w 0x92277cb090049 0x6fc01248619712 0xf5c49a8dda804b 0xac0148932837f)) (q (w 0x1b6c15c88bc8057 0x27e420742b98d32 0x37b416243d788c6 0x151461048b781d6) (w 0x37ac2c38db90932 0x14745b484489173 0x202c45c85090a46 0x21d4344808509d2)))) (q (q (q (w 0x3340b8884b0fc6 0x23aa042c0e900aa 0x63c162444999de 0x40407d87a89177) (w 0x34342918c20918f 0xc7c45c83790f12 0x5c420284e9010a 0x1812042c7e30d12)) (q (w 0x29021d3ca83074e 0x3942f94605871e 0x18143f18a9e8be7 0xfe453c81188c0b) (w 0x150c28e8e449173 0x232e0b58e048a87 0x233635485530dc5 0x2722cdc8e10b35))) (q (q (w 0x11bc172409d80f2 0x41417c8e07168e 0x27ac40c42e58a96 0x2224423859b05ca) (w 0x11be08482e5819a 0xb6c2a581050b29 0x53449d459b8fae 0xbc41758a5f03e2)) (q (w 0x6da0a6c62903aa 0x1a1471c84e308f2 0x22142cd8629029a 0x152c0ab87d70da2) (w 0xb9441d82db020a 0x27aa0a6c83b02d6 0x11bc0a688051cfa 0x91c1b1824b049e)))))) (q (q (q (q (q (w 0x35c003414d86be 0x7c624f868e836f 0x23d2125c18f1231 0x1872172c3cd1792) (w 0x1afc64a846f888a 0x1c7c38444798662 0x221603581e28b37 0xc9c1988e6f10f5)) (q (w 0x21861e6886091ab 0x21a46d148d98bba 0x236e289823d0662 0x258c308819508dd) (w 0x2ccc72642098412 0x5a41a683ae88df 0x155c61048e186fe 0x2aba2abc49d1aaa))) (q (q (w 0x314c15786ab069a 0xd361bc87e311c2 0x240c193895d074d 0xde43f18c390aae) (w 0xe9c52a87ba874f 0x33fc295828510de 0xd3432486e50d2e 0x294443d8379010a)) (q (w 0x20e41a682170c92 0xa143028878850b 0x5c441142859072 0xd36031876482e3) (w 0xe9e31281af0b61 0xea2abc3830dc9 0x6b439f403b8662 0x1d96103880c8d57)))) (q (q (q (w 0x201c4f2822b1b82 0x1a6435f81e5088a 0x27448587649047 0x38a465985be91c3) (w 0x19cc25588230666 0x1b5c1f283ed0992 0x204c1b1836111c2 0x1d921f6c09d0b66)) (q (w 0x2741f688bd0a66 0xb540d7811887db 0x6b416a44ab87f2 0x208e0d782d48ecb) (w 0x166a470c08f18dd 0x1454286822b1706 0x32540b0863d0746 0x8ae34c83311282))) (q (q (w 0x24aa2b1c52f0ac5 0x301437b8c430fe6 0x18746cc87930f32 0x15541c6459b8d72) (w 0x157e08f855e871b 0xe3230ec3291229 0xd6c4b88a2f1bae 0x27440588190f9e)) (q (w 0x1da4183880c871b 0x9dc2e58660860f 0x199464a8e090c2e 0x18dc31c880d0d86) (w 0x31a41b085fb0172 0x205445e88170d32 0x202c28083ed013a 0xfb61c788071026))))) (q (q (q (q (w 0x35e40b180510fd1 0x315c654889b0e6a 0x32cc72287b304ee 0xd841b188071026) (w 0x20322e5c8190a96 0x205c31c85cb134a 0x206418388bd18d2 0x172e1f685b30b26)) (q (w 0x29543d981670d1d 0x2e2c12b8261039a 0x18843e78a8d044a 0x120c70e8b510912) (w 0x41431681610ade 0xe3c1f6835f100e 0xd62316c5cb1a7e 0x331433883271192))) (q (q (w 0x2b34731463d8db2 0x387431e8a8d0c5a 0x1884403816116a2 0x199a316c5cb0912) (w 0x138c0328cf519c2 0x18dc2a5810505e2 0x1a5c36e86d906be 0x20343638e390cfa)) (q (w 0xfb42e586210c5a 0x30c36240658b66 0x34b2061cca11b96 0x205c34d85470926) (w 0x32422943ed8bea 0x108c067867904e2 0xf241f485b51666 0x13b4208840f079e)))) (q (q (q (w 0x126424f8b991442 0x33e40388130906 0xfb4067854b1a59 0x206434c8c690c72) (w 0x16cc659869b0186 0x19440285f5102e 0xc24119859a819f 0x298c28989c703b2)) (q (w 0x2062138c699117a 0x33c4068271173e 0x201c4098065100a 0x269440c40658b26) (w 0x1724402881b1ae6 0x126456940cf80ca 0x12bc2e144538a92 0x8a40ae84831732))) (q (q (w 0x5ac3d98a210b06 0x20142d98cb31c8a 0x1da440b84530a92 0x1c247048c1288a7) (w 0x114e2e484528b87 0x33c40680651036 0x33e0748ca880cb 0xcc4074851914dd)) (q (w 0x19465f880a8b97 0x21c077813c80cb 0x8ec4b88af28c5b 0x1ecc2b6856f18de) (w 0x203452a8161169e 0x206c40387cf1026 0x35412e83448c7b 0x17bc2268dc9125a)))))))) (q (q (q (q (q (q (q (w 0x59c31e425d8b1e 0x9744068a550f66 0x10c1ed8439089a 0x33c440283c7007a) (w 0x35cc3108c5b06a2 0x20442f7858f0f9e 0x9c42e4425d80ca 0x201c40989a5100a)) (q (w 0x152c40543518b26 0x1354454444d840e 0xd7c31b85cf0ba2 0x160c24f88bd18d2) (w 0x11342c785c90b02 0x2034103880b073e 0x17bc12e881906a2 0x1944088013102e))) (q (q (w 0x13562e580d6889b 0x135440281770899 0x97440c8351101a 0x19603288110bde) (w 0x58a12ec8db01ad 0x190440d435188c2 0x201412e8818889b 0x35c196833684bb)) (q (w 0x271c1c788071026 0x172434c8a630a26 0x9742e4852f0a6a 0x3f212ec0651032) (w 0x316c021856109d6 0x163c00986210b52 0x1f3c032852b04ba 0x9766b9881a81fb)))) (q (q (q (w 0x163c16c89830445 0x1f3c31286231732 0xb662c785cf07e2 0x34d406b8e271005) (w 0xb642d485ab0086 0x7cc18b42d98b1e 0x113416c41f381d2 0x19140a58c62866f)) (q (w 0xd7c2e588051d52 0x163c3e783371616 0xb6431b80fd101a 0xf1c0c6893281fb) (w 0x52e07485a90b56 0x35607e80d51031 0x35a07ec6971941 0x1d7464040d581aa))) (q (q (w 0x3562f780d485b3 0x139453d898507f5 0xd7c27584d8866f 0x13564088bcb089b) (w 0x2c2c36d80fd1031 0x4141c280a681fb 0x3f41af83631d52 0x18ec12380650a56)) (q (w 0x1132053c0d51022 0x1a9c40c40fd8c76 0x14ac3e780fd1616 0x29c032863b048e) (w 0x2ada07ec0d51022 0x392c31086cd0492 0x2c2c36d88190d2e 0x18ec07e880506c6))))) (q (q (q (q (w 0x2e207ec0d51022 0x29c40680fd1a7e 0x3f669f8306814f 0xe6c11382bf06b1) (w 0x1b3451483270e12 0x1b6c33886970cde 0x135422688071026 0x158440888170bc2)) (q (w 0xf24245840a844f 0x13ac00584da857f 0x14ac33e8561102e 0xc1e40888170bc2) (w 0x1b5c18380d10d99 0x14d4297852b044e 0x34468a880481a3 0x205c2f080a700ca))) (q (q (w 0x188406a881101fa 0x89e06787b281a3 0x30c4028359129a 0x14ac068880d1212) (w 0x1fa41a840c380ca 0x1cd437983e9081e 0x3840738b830e5e 0x2884654815d04ee)) (q (w 0x204c4028e450f66 0x20642f0852b100e 0x11941e488ea81a3 0x2884276840f0822) (w 0x120c24c849f1732 0x204c06883ed1a5a 0x1942958593100e 0x205c2f080a70986)))) (q (q (q (w 0x30c06a881101fa 0x43c5c740a78ac2 0x237c60283c90916 0x1ab44e383e90466) (w 0x14bc29a851314c6 0x2032068c6990bc2 0x30c40c80d1014e 0x201c40980fd102e)) (q (w 0x35440880650b26 0x2e5c1248e4a814f 0x3460b3838c8187 0x8641188a291809) (w 0xcc474b8a09083e 0x144c2c988071026 0x91c45c40fd9032 0x383406e8167114a))) (q (q (w 0x14fc27a8cef1d06 0x206c40387cf1026 0x1724402851317ba 0x122c2bb410f9032) (w 0x28743d980fd021e 0x1942c988190a26 0x29c2e488050986 0x3f6053881b1ae6)) (q (w 0x2062087c0a704b9 0x3f4242810f0aee 0x3f605385c9100a 0x206c07e84531019) (w 0x29e06a8811014e 0x204206ac5e10d35 0x201446d80d501ae 0x176440685330b92)))))) (q (q (q (q (q (w 0x274032869b040e 0x1b0a06ac0a71016 0x14ac2fd8e45044e 0x2e440685f5100a) (w 0x29c28080d5102e 0x10bc19b406580ca 0xe7c40540a78026 0x14745cc8817040e)) (q (w 0x1b8a06ac0650a46 0x1afc40d86970ca6 0x1f3c19383f91282 0x43e0d782f281fb) (w 0x3743b1804511bd 0x18ec58542279026 0x97644d87330493 0x9de25880ff09c5))) (q (q (w 0x1e3c0228d7911bd 0x1a64706825d04ee 0x1cfc0d9810f1036 0x201c3e7881301fa) (w 0x2f74103880b0a8e 0x205c06a8811044e 0x2e6422e838f0cca 0x149440c85230a3a)) (q (w 0x1e3a022c0650a12 0x3f439f81b301b6 0x202c2a3804507e6 0x199440b8227040e) (w 0x14745cc845d071e 0x142429288190a46 0x1dac761404580ca 0x19943e782f70e9a)))) (q (q (q (w 0x19428485251032 0x9455c40d5871e 0x4c408880b094a 0x199402280d50ec6) (w 0x19428485251032 0x960228769071e 0x19428482270e81 0x129c1e48cd2808b)) (q (w 0x12f42608031033e 0x114018c0e9062e 0xc9c2c988071026 0x271c34c86bf0466) (w 0x20142e480650a12 0x20645cc845d004a 0x19429285230a3a 0x67c38e8b1e804b))) (q (q (w 0x19bc20f8a291d2e 0x3ac198859314c6 0x19c46d54045847a 0x1161988a63008a) (w 0x35601e844f03ad 0x250419387411009 0xcac188859a81fb 0xc411380fd02c2)) (q (w 0x25044e382331b32 0x14242c988071026 0x3f6012880d00ca 0x1cd412382a90955) (w 0x33b41138bdd02c6 0x5842b884850916 0x206c2e488050cca 0x201c3e7881301fa))))) (q (q (q (q (w 0x203403285090b26 0x187c03240fd804a 0x3f404e880b1032 0x27420c880a821f) (w 0x14242b5852b01fa 0x2c012880d00ca 0x147c2938b990d02 0x3f404e880b1032)) (q (w 0x94406881700ca 0x8f63fb88de83af 0x274405810503ad 0x159c16341d781fa) (w 0x976245845d1026 0x156c050800b0901 0x75c241848f0f66 0x27440586810c6e))) (q (q (w 0x19428f85271732 0x203440b80fd1032 0x2a742dd41d7804a 0x97436c866d0cde) (w 0xfa407488de84bb 0x149c5cc845d1026 0x8f2163c5090a3e 0x103c2e08c450092)) (q (w 0x9742b582c7057e 0x204c40b868103ae 0x944068509100e 0x2e641cf881108ba) (w 0x2064032851f0a4e 0x206c07e809d1016 0x41406841d7821e 0x20140748ca90f66)))) (q (q (q (w 0x202c0eb85f5059a 0x34607e8819013a 0x2b9c00583f11965 0x34cc3c781b305aa) (w 0x202c27580db08ea 0x3441138359013a 0x9440688171b32 0x2e64284810f1036)) (q (w 0x2064032851f0a4e 0xd64166400b81fa 0x3f440c80d10016 0x130421d8a988017) (w 0x1964bb82d4804b 0xcc474b84b31b45 0x37416a40d18a26 0x37407487d881fb))) (q (q (w 0x1d1416c410f8016 0x6fe07581be83af 0x2ffc0fb897117c1 0x7da11ec7cf0172) (w 0x196a12ec7cf06b6 0x97659f825d123e 0x1c4c3a1833f1aed 0x23d4199802d033a)) (q (w 0x3446d188c30982 0x2d3c12e88190a26 0x201411e88171996 0x201c40986d10b92) (w 0x8f6005880f079a 0x108c01682bd18f1 0x186c47a8b4f0982 0x25046cc8ccb0c32))))))) (q (q (q (q (q (q (w 0x2e42898817138e 0xf3440388131032 0x1bb212ec00b101e 0xafc38984110096) (w 0x12a45d9819d175e 0x259c11982bf805a 0x2d3c4be8d9911ea 0x1c7473a85a4858f)) (q (w 0xb662888dd91766 0x1a5c3368ca70d99 0xcde1198e0e860f 0x1d0c16c879315bd) (w 0x1424288830708ce 0xcdc1938b4f0d62 0xb6416384c085b3 0x19b423342c78d62))) (q (q (w 0xb662d285a31766 0x19bc339846717b5 0x144416c82bd097e 0x1ac419b82c71d0e) (w 0x8ec64042c7969e 0x27cc2cf875d0cda 0xb662888bb30e8a 0x366426082bf12cd)) (q (w 0x119a15fcb4f12fa 0xafc28482d9060e 0x75a15fcb4f0d62 0x14440ebc4670476) (w 0x27cc2cf8bb90cda 0x8c415f423b969e 0x301c33681d6857f 0xafc2d18c3511ea)))) (q (q (q (w 0xb1c53783590476 0x201c4098ccb169e 0x2c40783cd0986 0x75e11e881b04ba) (w 0x20440058cdb101d 0x8ee0eb88170026 0x1b24284867f00c9 0xd644f986170d9e)) (q (w 0x203c2ee825d079a 0x205c00988110016 0x63411e881b03ae 0x2c2e6880e847b) (w 0x8ec11e80131022 0x205c005880f079a 0x3a1c53741d783ae 0x2c40783cd088a))) (q (q (w 0x1d840bd8e488477 0x167c0258c810ce6 0x2ebc205841113e6 0xf3426188070476) (w 0x5ee209800b101e 0x8ee2eb82e109c5 0x19f45cc86450a8e 0x4ac3d28757068a)) (q (w 0x14943a3835907be 0x230c5d788191c2e 0xf343e78013102e 0x75c406800b101e) (w 0x634106423d8872 0x111440c822711ea 0x203c1e68b9b0c32 0x104c0eb880d0016))))) (q (q (q (q (w 0x2e640b58aa2844f 0x89c40b80a709ca 0x20340bd823d1022 0xba0bdc43903ae) (w 0x2c4078ccb0bba 0x17e20bdc17b005f 0x29c2a5816b1196 0x89e0eb880d09ca)) (q (w 0x8f60738d791059 0x97662b8ca91ba2 0x12fc08684a70e79 0x30d46e8823d03da) (w 0x2bf2086c58b1906 0x7b625f81130052 0x2bf440c87170835 0x7b4073810f033a))) (q (q (w 0x201c409825d021a 0x320c0bd81d7101a 0xbc61a82310b16 0x89c40b83cd1736) (w 0x12fa086c00b101e 0x43407481bf15fa 0x5ec1e688071026 0xbc005880f0b16)) (q (w 0xa4153898e821b 0x1c743ae88770002 0x336425384230e8a 0x117c4c7410f8ce6) (w 0x1f340ce41ed8822 0x43c0f68029044f 0x19cc66c859f0462 0xf3426188071026)))) (q (q (q (w 0x205c0bd800b101e 0xbc08688110026 0xf34403836c821f 0x2c4078e49005a) (w 0x2cc113423d805e 0xb4403823d0cda 0x20340c6820d1032 0x43c72480dd03ae)) (q (w 0x2ca113c00b101e 0x1c7443b819d0cda 0x323c11381ed0846 0x634016820d1032) (w 0x20341e688071026 0x392406e817b03ae 0x205c005880f021e 0xbc08688110026))) (q (q (w 0xa9c0288c56805b 0x67656d86030ebe 0x2aa106c3590d9d 0x6744c740a98152) (w 0x1dc464084910152 0x323c56d87450ebe 0x175c1738e028153 0x152432088d10dd2)) (q (w 0x2ae1ef89f91036 0x118c3d987f51035 0x2a40558e17090e 0x185c106881905ca) (w 0xb42d185a50b12 0x204c08784bb0a12 0x203c1e684c3100e 0x5ec0eb880d0016)))))) (q (q (q (q (q (w 0x4344088013102e 0xaec5ae402d805e 0x2cdc50585970d66 0xf341988a03106e) (w 0xb4017800b101e 0x206429283408153 0x203c1e6802d0152 0xbc0eb880d0016)) (q (w 0x2a635c84c0805b 0x20140bb854b1c09 0x2ae0eb880d005a 0x2dcc72284830bfd) (w 0xf341f68b990a82 0x2014017800b101e 0x2ac0eb880d005a 0x3a422e810a805b))) (q (q (w 0x20645cc86190b2e 0x14745dc88f50982 0x2ac01685090a4a 0x203c1e688071026) (w 0xbc0eb880d0016 0x108c39489ac805b 0x1a6429b853903d2 0x132455c84cd1036)) (q (w 0x201c409802f07ca 0x20442c584a5013a 0x202c10388170026 0xbe005880f005a) (w 0x2e440b8ccb0d35 0xb4280802f101a 0x17b4281400b8016 0xbe290891c805b)))) (q (q (q (w 0x2b82055c54f18e9 0x391205cc01507b6 0xf341a0410b8a56 0x124029898e821b) (w 0x1fc03e886480a7 0x734715410f8016 0x1f4c005417b820e 0x7362848634833b)) (q (w 0x4f20ebc5131401 0x15ec65140d581aa 0x12bc12d41e9802e 0xb342188d3e844f) (w 0x37a436180e90276 0x4ec2fd82ce8277 0xab209dcde90016 0x37a4005423d80a2))) (q (q (w 0x976302883884b7 0x308424c84e90b0d 0x4ec65086a515e2 0x21f2153c16b0a4a) (w 0x81400542bb850a 0xa5e14b800a840b 0x15b20d4c1a90015 0x27215fcb8f0a7e)) (q (w 0x32d408c42218442 0x3a163c53d0f06 0x3a16cc7910bd2 0x180400542e58bc6) (w 0xc1e312866685cf 0x26da100c2010015 0x26443208d6f15ee 0x19ec56143418bde))))) (q (q (q (q (w 0x9621a2c5590c9a 0xd4615983ab06ea 0xd021b6c55d1d1d 0x38b21a0c36d0fce) (w 0x2bdc5348bf11aaa 0xdfc37286a90fce 0x6e452c43758c82 0x3b2c1a88a43157e)) (q (w 0x2c372867f0fce 0xdfc3f38af71ca2 0xdb41a0887f0c82 0x2f2a1a0c3750bee) (w 0x3a1c42643518612 0x13c41e68997096e 0xe162ad842486eb 0x36f21c6c6a31331))) (q (q (w 0xfb60ab81530136 0x275a205c2910489 0xa9c438441188d2 0x21ba20dc5e70827) (w 0x3082212c1611d0a 0xfe2217c4f908aa 0xaa45e182e90386 0x145c15c443185ea)) (q (w 0x85c04d81d2889b 0xe2c2ae8d5302ae 0x1156154895688a7 0xaa422a82f511ed) (w 0x1196600800e88ab 0x1ed4229888710de 0x1ef41c58bcd054a 0x56c15484550fce)))) (q (q (q (w 0x21fa229c16102ba 0xaa4170876f140e 0x21bc11c838b1102 0x11944434455820a) (w 0xaa422a82e905ee 0x1156082886f0716 0x115417a84310971 0x1eba22ac2390716)) (q (w 0xba40e181190346 0xaa417a84311786 0x20c16344318716 0x34345d0849f17f2) (w 0xb1e218838b0046 0x343446588bf002d 0x40407d82c70aa2 0x58422984550716))) (q (q (w 0x3a9c163c15b02ba 0x21bc755800e8863 0x35c0098161110e 0x10c41c5881f020a) (w 0x3bc3b24453858e 0x1ef404684b50f5a 0x4641fc815d02c2 0x3b2c54a8bcd030e)) (q (w 0x56c15484310716 0x1f1a163c2c708a6 0x231a218c7bb040e 0x81c3d44453840e) (w 0x1bd40a1813288ab 0x31bc1fc4143810e 0x21c76183550286 0x11963f180ef0632))))))))) (q (q (q (q (q (q (q (q (w 0x1ea402cc0591b5d 0x3b0c1fc808d0f8a 0x231c1aa82ed04be 0xaa410387e308ca) (w 0x1a240ad8431093e 0x6345fa446582ba 0x2c642be800b1996 0xc643b58df50faa)) (q (w 0x97c0dc8ec307f2 0x36c49e883106aa 0xaa423281050a96 0x119e0b087bc88cb) (w 0x5843d682931651 0xd547618319011a 0xaa408280db127a 0x11940ae846702b6))) (q (q (w 0x2d2c5678c0088d3 0xc643e287ad001e 0xd5412f8ec307f2 0x20ba23ac7e70552) (w 0x28fc30a8eab07be 0x8e4077870b001e 0x11d6154847501e6 0x21ba243c00f10dd)) (q (w 0x119c234816108ea 0x2be2232c46502ba 0x2343d6860b1236 0xe0407780ed07f2) (w 0x1a54176825f1d86 0xaa43f38887054a 0x119c232815b02c2 0x330c174446982ba)))) (q (q (q (w 0x21c76183f9006a 0x3bc38182d105a6 0x11a40b087e70472 0x56c154815d08ce) (w 0x27c04387748473 0x70c12b81f085a3 0xe1c174809f0202 0x3bc0a141f18552)) (q (w 0x7ec64c8cc88287 0xf140098de90d0e 0x10cc1e18427085a 0xaa41fc814304fe) (w 0x50e07d8101020a 0x37a466480830281 0x127c009860b025a 0x540c287f90302))) (q (q (w 0xaa408081f10286 0x56c16384650472 0x1eec57f87c0825b 0x5743e381050026) (w 0x4b623280f3025a 0x182c3df818d19b5 0x97c76183f90ed6 0x4c15287c1127a)) (q (w 0x4b4232815d0f8e 0x74c58a80588283 0x182c24f8de914d6 0x24f4176825f07f2) (w 0x8e40ad82a90026 0x36ba0a1c141025a 0x28bc02b8abb011e 0x1fe404d829d1d86))))) (q (q (q (q (w 0x1f144324181893e 0xe1c76183f90632 0x50c3fc818106aa 0x119411c812d0282) (w 0x4141aa412d82b6 0x18641a38b9a8283 0x7c614982448287 0x741e0854b0fa9)) (q (w 0x189c00b81fb0042 0x834578867d0d4a 0x8e6292815b0e8e 0x1e401188430fc5) (w 0x8e400f80150036 0x3a0c226423982ba 0x10fc0f34257938e 0x32dc40487ea83cf))) (q (q (w 0x79c15c8cef191e 0x1b743ee82570bda 0x1fe43fe8d110d32 0x1f520f3c4c31002) (w 0x9f400b82578782 0xae4193821884bf 0x3bc04980c1027a 0x22f421c8523084e)) (q (w 0x354c04681348127 0x47c2198c9b01de 0x152c06d81050a3a 0xfe47618d0684fb) (w 0x341c2ca444d846a 0x3bc22686ab1d86 0x24c13e825f085a 0x36c26181830a96)))) (q (q (q (w 0xfcc16e4093820a 0x323a12fc54b0146 0x148c24c8095078e 0x3046fd84010572) (w 0x152c3ea84a3095e 0x9f634c84c30306 0x3041e38c8f0571 0x10e42918499012a)) (q (w 0x17c0a8811f003a 0x5ec2ca825f04fa 0xaa458586370126 0x60c2a580db020a) (w 0x15cc316405f8986 0x2fc5fd809b0106 0x127c1498235053a 0x24e2a58d53011a))) (q (q (w 0xe54060ce53088d 0x1f24154805f06be 0x60c0f380930bda 0xbdc0b082390986) (w 0x2c0ad815d058e 0x1f2c3e3812d05ea 0x130c0c181e70126 0x2c17b82c702b6)) (q (w 0x5840ae812d05ea 0x8d4316405f8472 0x2192049c3ed145e 0x31bc1fc862d00b2) (w 0x268c0498abb011e 0x127c15482f11246 0x5144d1813880b3 0x234149829d17f6)))))) (q (q (q (q (q (w 0x127c1c38ec307f2 0x18b413f80588127 0x23c55d40598126 0xfe41b8809f0eea) (w 0x217c10841e7893e 0x2aec49180a104fe 0x97e24f85231346 0x4de08d80ed026d)) (q (w 0x24c0f3825f00b2 0x26c0a740598f8e 0x4dc316845508a6 0x11540938cdc8127) (w 0x404491801c824f 0x4f4047845503cf 0x47c08e83e7024e 0x4dc316849f0126))) (q (q (w 0x4f409381388127 0x24c761808d0526 0x24e24f862d026e 0x175401083c30d0d) (w 0x1514047801d0fc2 0x27c3ba82d10a9e 0x8d41fc8ec306e2 0x542093c49f0552)) (q (w 0xf0209bc15505be 0x46c08e81e70422 0xb7414e81371d86 0x18dc29583fd0142) (w 0x1afc1c98b0b117a 0x148c066831f0d32 0x49c04985090a3a 0x57402c8239093e)))) (q (q (q (w 0x17c0ad812d05ee 0x4b417b8431058e 0x1f8a02cc05f02ba 0x17c02c87f9040e) (w 0x3c202cc12d05ee 0xd64293808f0c5a 0x38b410e8d5280bf 0x1f9c4b5805f070a)) (q (w 0x24e1af80c080bf 0x21bc02f8889117a 0x2c0ad82a9001e 0x164c0ae846705ea) (w 0x16444382c71116 0x3060b0812d05ee 0x7940dc8cf31c11 0xd7c1c984471282))) (q (q (w 0x31a445e863b0c72 0x2340f840f18912 0x6340dc84471d86 0x21bc3f38d3113d6) (w 0xd643108887001e 0x3c43780f11112 0x30443f80d71102 0x119c17a800b0552)) (q (w 0x222c441884f02ba 0xbdc02c8887058e 0x235a060c161025a 0x22046ef86391af2) (w 0x17c2c980d71a2e 0x1c4c4448883109e 0x231460b86f70d3e 0x13fc24486df0dba))))) (q (q (q (q (w 0x9cc1ca88bd1112 0x2c0ad80c104da 0x220c0ae846705ea 0x4b402c82c71116) (w 0x149c4c5405f82c2 0x9145fd82cb1c5a 0x85c314808d0526 0xd6427f896b1aa6)) (q (w 0x12741f040c18fce 0x9145ce82cb1182 0x25044e383930c2e 0x2345fd82350d32) (w 0xa72078c15b0526 0x47c04d801d093a 0x142431681390f5a 0x2341498bfb01e2))) (q (q (w 0x1f9c06d8d53046a 0x17c29580c11112 0x222c0ad815d08ce 0x5840968059058e) (w 0xbdc02c8887090e 0x300202fc161025a 0x221c02f8eab01ae 0xbdc17a816100b2)) (q (w 0x33bc29d4059825a 0x23f475b842e80bf 0x216c0c588e70e1e 0xfc411d40c18e4e) (w 0x23e2078c5470c86 0x151c21b41278bfa 0x26c41df412d8a82 0x26c41ed413787b6)))) (q (q (q (w 0x180c6f8842282a3 0x2f020aac7f1191e 0x1db465484bf094e 0x1e520c5c1550ffa) (w 0x117c1f4818b1a96 0xf6c21c8c15081a 0x17bc00587ab00f6 0x1e3409b85d90bfa)) (q (w 0x61c0c483c7076a 0x4de1ee8561077e 0x5420c5cde90ff1 0x1ea410387f90bf6) (w 0x4de1ee83bf026e 0x54638f8563185d 0x3f2032c32700c9 0x1946d140fd864e))) (q (q (w 0x62428989f10a26 0x58468a879480cb 0x2c227876d14ae 0x1ff45bd86210172) (w 0x4dc3d68ba9078a 0xf1c03283bf07ba 0xefc09b87ad1752 0x375442180228173)) (q (w 0x1c3d687d71a22 0x2e457087911a26 0x1e74005809d0f52 0xa6430b8b9c826f) (w 0x19cc011859f093e 0xf347248ca90cde 0x1e8c7678d110eda 0x2e4570879104ce))))))) (q (q (q (q (q (q (w 0x7c65d685a683cf 0x17dc3d5858b190a 0x1a4039829903fe 0x44408b8023008e) (w 0x3b3c0c381851952 0x1e340f387ad02c2 0x2b843c887d7026e 0x1e743b6879d0172)) (q (w 0x1e7442d81370316 0x15ba084c79d0212 0x4140fd4137880e 0x10b4213879d0866) (w 0xf0c1e084df0212 0x109c3ce843303f6 0x15842758109085a 0x49c3c8418b8d12))) (q (q (w 0xf142f685e70016 0x4343c841e78172 0x2e40748525161e 0x1e740f3818b0f5a) (w 0x2164689825a8317 0x10b421384330316 0x49c41341e78212 0x49c0f38790824f)) (q (w 0x2e41e2818b10b2 0x10b4213879d0866 0x1c3d641278212 0x42600f81088317) (w 0x231a0f3c54906dd 0x152c1c24211820a 0x8e647d809c843b 0x83211dc49d0c7d)))) (q (q (q (w 0x5bc055420d8a4a 0x5be625809c8157 0x26d212fc8ad0139 0xaa418942678bd6) (w 0x66258801884fb 0x1cc2163c35b181d 0x181c45242cb927a 0xb7e304894e85a3)) (q (w 0x30a189c6071809 0xe041cc40c3849a 0x7b62f381ec849b 0xad21b7c4d70139) (w 0x39c01542b5830e 0xdc62c58a808057 0x2a144c2890015 0xa34005428b8516))) (q (q (w 0x68e0d1800a851b 0x2a14ac2950015 0x17dc00543818bfa 0xbf617e800a870b) (w 0x2a17cc2f90015 0xa6400542ff85fe 0xa06140800a8533 0x2a03fc07f0015)) (q (w 0x69c005407d80fa 0xbd617a800a834f 0x2a0e1c1c30015 0x72c00541c5838a) (w 0x7260e4800a8397 0x2a0d2c1a50015 0x7d400541ef83de 0x71e0e3800a83eb))))) (q (q (q (q (w 0x2a181c3030015 0x80c00541fd83fa 0x2e0ff800a8407 0x6d20e9c1d503a5) (w 0x75404141b583aa 0x7560ea83048107 0x10b4219825703f5 0x1e7408483c3084e)) (q (w 0x1c17a871083ff 0x7fc295821d0422 0x10cc0fd868700f2 0x1e8c1548427085a) (w 0x4241e183c51056 0x1f52093c79d024e 0x16a42fd821107de 0x2e41e281270c42))) (q (q (w 0x7ec03c83c30782 0x424213842d0866 0x9c410e41278f3a 0x271c3d141fb8a56) (w 0x15740fd87a283ff 0xf041da878d0faa 0x49c2c984270786 0xcd412581e483f7)) (q (w 0x92e0d485ac83cb 0x6d212bc1c90ba5 0xc162d485ad047e 0x92a1ccc63b1c65) (w 0x26440ff424b8702 0x368c15e89ca83ff 0xed61e6851311ea 0x49c0fd87910bce)))) (q (q (q (w 0x61c0c48d4a877f 0x17ec18241898f2a 0x754082893c860b 0x7ec1828189071e) (w 0xf1405c8d130f22 0x4b472280808313 0x144c14b87ad0016 0x2d8450087950a12)) (q (w 0x185c311818701d2 0x2e40fd81850b62 0x20609381890702 0x173a096c5e70f21) (w 0xf1432082ab0782 0x2a45da41898f46 0xaae07483cd0b4e 0x7cc2ce80a914dd))) (q (q (w 0x166410580a981d2 0x2043c88127025a 0x1eac15581268417 0x219404087910026) (w 0x70c54140818416 0xddc49e82ef0752 0x622105c2f9020a 0x3a7c3c84189870a)) (q (w 0x1ea407482fd14d6 0x4c43d643db8102 0xf8604087a9040e 0xf6c1828d130f21) (w 0xf1405c83e110ca 0xf6e55383ea860b 0xbdc535879115fe 0x1eac1f283050552)))))) (q (q (q (q (q (w 0xb9c36143e18026 0xf86432830507c2 0x34dc3c888d90f59 0x49c17383030496) (w 0x1eac18283c50172 0x21941f087a90026 0x17ec0c285ac8607 0x21941e280b903f6)) (q (w 0x62a1f3c3e10f52 0xc143d482f714da 0x21941f3830307c2 0x295c07e839c8317) (w 0x13bc17a835f0f2a 0x6140c3893d05e2 0xaa42a584e30786 0x202419040fd860a))) (q (q (w 0x263c49e879105ea 0x3cc07e83df0782 0xc140938117022a 0x2e5c39b40fd8316) (w 0xe841af8140830f 0x1a645c180b3030e 0x92c3c881270f1a 0xc1417a80b9078a)) (q (w 0x50462787a28283 0xc1403b82a905ea 0x5063ca80fd00f6 0xbfc0bc834b0765) (w 0x8c14c83050282 0x8e07e807b00ee 0x1e5207ec30508b1 0x8c18280fd00b2)))) (q (q (q (w 0x118410c808a8047 0x4b443040fd8ae2 0xf1405c824b0f22 0x8c3d68127060a) (w 0x31540fd412d8316 0x144c261812d000e 0x8c3d68127060a 0x185c40481d6825b)) (q (w 0x7ec0c280650b5e 0x2e409682f5000e 0x49c2618305078a 0x7fa032c0230f5a) (w 0x61430b87ab0782 0x92c2d685a90bc6 0x176418283c50172 0x81c3d68513001e))) (q (q (w 0x49c03287a90316 0x1eac1b781888173 0x2e43c882d90bb6 0x62c00782070f5a) (w 0x2baa05cc0650f52 0x21c14c812782ea 0x7241c2800a810f 0x2c746448ac6825b)) (q (w 0x71c0e88b6e8283 0xa340d2800a82f3 0x16c0c2ce8d0017 0x2b1c0a085ed00c6) (w 0x16e3fe8179163a 0x18e08287fd0309 0xd40fa8da900c9 0x3a34312819880cb))))) (q (q (q (q (w 0x290c031810500ca 0x17b42c785d108ee 0x1ff458e8ac70282 0x3744024848c80c7) (w 0x38a419489008093 0x2bbc47282530092 0xf8c0f840498162 0x4f421c84348283)) (q (w 0xc9c25381750ef6 0xf1c01e8a6f097e 0x222407488a710ce 0x5e628480cf0f92) (w 0x61e06781750f91 0x222424d808f0ffd 0x142442380cf0f92 0x229c07483e911be))) (q (q (w 0x152c13b418987c6 0x74603e807f0f3a 0x12542ba8df91ca9 0x7ee14a820a83eb) (w 0x1c4a0b9c0cd02e6 0xb0472b822d0132 0x395a04cc6750fb6 0x7fe38a86f10546)) (q (w 0x7fc39080991b35 0x5cc423852d0092 0x1cc03b806d0f92 0x3a44538867022e) (w 0x2fc24d81f48093 0x23405b84e103a2 0x4142a58d530516 0x1240ad81611112)))) (q (q (q (w 0x1f242d980cd0ffa 0x11fc4544049819e 0x2660828bcd0716 0x224145807f017d) (w 0x16e02d80628113 0x327437c40638392 0xbfc1d541739af2 0xa34140822283a3)) (q (w 0x7400b818a83eb 0x2b7455180a70042 0x249a0ffc4e50d12 0x26c0e9421989ca) (w 0xce01980828497 0xa8c739804f0e91 0x65471a819b0226 0x44a0cdca5900f6))) (q (q (w 0x262025c04b00a2 0x1bfc10140998aba 0x62a129c2ef05da 0x23dc47982b1038e) (w 0x63c1398a748317 0x6a43bc4277844a 0x7241c28202852b 0xac619689148407)) (q (w 0x7f2129c2530401 0x92216cc2e9046e 0x3984643424986c6 0x2a3436d88e518d2) (w 0x220217fc6990b16 0xc0e445883b06da 0x7421b6c7e707fd 0x70c13e436f86fe)))))))) (q (q (q (q (q (q (w 0x31212cc34904b2 0x5f436387050896 0x2ce2062c6a30c4e 0x13fc2a988cd041e) (w 0x5f46a48e2c82fb 0x222427f8b3f0fce 0x2dac32488cc82fb 0xdcc59f80c50e0a)) (q (w 0x2cfc27b8d72841f 0x42213ecab506e6 0x1062084c0150036 0x320c667439d87f6) (w 0xece2c585a7186a 0x3341e0c10907fd 0xe140e289108787 0x740108022838b))) (q (q (w 0xf16290851b002e 0x16a450a8dc91b8d 0x328418d867b03ea 0x188435881091212) (w 0x162446e431b8702 0xe1432281c50502 0x86e074821a838b 0x129c64183371805)) (q (w 0x162c5da85a70982 0x86c41e899f1512 0x178441a86b101d2 0x10e02181b48437) (w 0x1fc402983e915dd 0x20f42c58bd91906 0x14e2f08841133e 0x19045f889ab1719)))) (q (q (q (w 0x6c41ec8ad0836b 0x7418241b18c62 0x3812140c0170042 0x1aa4140433782ee) (w 0xa062a48d0d0dce 0x191c33483071ad1 0x5dc63143078926 0x7400b80b887b3)) (q (w 0x29a424980178042 0x2db41c2829717e2 0x18ac333401d8c82 0x6c18240218932) (w 0xd3470143e1802a 0x35a40d88305020e 0xf84179862b0cd6 0x29fc00c867d0cfe))) (q (q (w 0x343400b84990a92 0xf82182c78906f2 0x27c12543e1803e 0xf9e17c87528497) (w 0x68c47143eb87c2 0xa5c12c81d10e76 0x234145824483a3 0x68c2be4245834a)) (q (w 0x11dc1a6839c84b3 0x137451684e10d0a 0x20c21f6c55d0716 0x41e17a81c7020e) (w 0x96617a835704b1 0x21c21abc6751cad 0x3c28980d1008a 0x350c64b84da808b))))) (q (q (q (q (w 0x34637386e90cfa 0xfbe0cf87170f2d 0x5a1f8cd1f002d 0xfc2137c47f04de) (w 0x4246a4838b025e 0x24141f641098d62 0xfb634481050aba 0x13ac1f680450199)) (q (w 0x1d6a022c1090d12 0xe9c0fb43ed85ea 0x37406a43a78702 0xf46d184c1064e) (w 0x21c206ac513078e 0xafc193819d196e 0x15dc289846101fa 0x21d442581611896))) (q (q (w 0x42402283ed019a 0x5a022c6d1001e 0x2943518b3f0efe 0x178443940fd8686) (w 0x236c563809d01fa 0xfe207ec0a50bb2 0xaa40ce82d90386 0x2940d485d905ea)) (q (w 0x11407e86d10eb2 0x397a022c68909d6 0x1dc29580f31876 0x2e207eca5511a6) (w 0x5c0f4849d19ba 0x6a41d3803d17f6 0xd0a084c2990702 0xecc21c8b6b09d6)))) (q (q (q (w 0x9f44cf883d169e 0x20d434486b1167e 0x20fc2f0868d0fae 0xdec26041e9808a) (w 0x144c074831703ae 0x36c5b3810884fb 0xe0413e80fd0f6e 0x144c275834300a6)) (q (w 0x178434681e9108e 0x1a2402287d7107e 0x21fc1c085ca808b 0x14e41d817d0556) (w 0x178400783ed10dd 0x116022888100a6 0x1a8c3f7877f03cd 0x4141c5826e80a7))) (q (q (w 0xf8c46f81790312 0x124074818707d2 0x81c0c1856100a6 0xf8c0df81f080a7) (w 0x124074889507d2 0x3f64df889e8093 0x1232084c21506cd 0x1c4c376806d16f2)) (q (w 0xb1433a82a3033e 0x22dc0748bb50582 0xf84179822519ee 0x5e4748889e82f3) (w 0x61e6c083c482f3 0xc6a0bcc1790089 0x1140528ac7030e 0xeda0bcc1790313)))))) (q (q (q (q (w 0x5e406682a7176a 0x1b3a0bcc045040e 0x6fe59f8629078a 0x6fc44f80530091) (w 0x114103818305e6 0x6240bc832707c2 0x88c18e8d508093 0xbc0df8649002e)) (q (w 0x14e4a48c7d167e 0x31020c4c523002d 0x2354017862903ce 0x5e41938049019a) (w 0xbe1f08045040e 0x1adc024c3ef08f1 0x3a45da8993058a 0xea0bcc331116e))) (q (q (w 0x3a40bcc179098a 0x5a017c02f0662 0xfb20dfcd0d117e 0x28400b402f805e) (w 0x7c6323863483d3 0x8a210ac6a9044d 0x5c2498647039a 0x15240b588cb042a)) (q (w 0x7de0fb828d039b 0x7c00a801b0045 0x147424983fc8047 0x5ac4658e430b0a) (w 0x1a2401784e90aa2 0xf1410d402f808a 0x1a4c3eb8b3f0b8a 0x7dc42342158d12)))) (q (q (q (w 0x1f5c349883f042a 0xbe3448045005e 0x13ac1bf855d01a1 0x14a022c02f0d12) (w 0x112068c02306e6 0xdba0fbc02f07d6 0x7dc01782970692 0x1142a48023184e)) (q (w 0xbe44de4023805e 0x1161f0802f052e 0xa14007875903a1 0x114011838f0da2) (w 0x1b445f74023805e 0xac4168803a805f 0x7463178244808b 0xac41608ebb09a1))) (q (q (w 0x5400d80b883ef 0xed44234015803e 0x1c646b9401b907a 0x8c0e48c3c803f) (w 0x7244678d20842b 0x89e01183850c82 0x125c2178b631499 0x1eec14c86690cc6)) (q (w 0xf342f381c512a2 0x254c00f852b10e2 0x274066886f0fca 0x357401183850c82) (w 0x3f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,1026874047126208553),(5,8560320669634796781608),(7,8121024599),(9,2040039),(10,163),(11,14631420108),(12,1035949974515990675),(13,76170739215767559131889717),(14,1148544913673560104),(15,631417127777193811865613279272),(16,1071980420131061933),(17,140203168571432),(18,3911124119327598706708),(19,468400752277233669),(21,3556843525),(22,544961945942671367),(23,1148536115365380160),(24,262473514868543210628915232808),(25,81922811281449),(28,10773348932546904498180),(29,563009331411722260),(30,1613965),(31,139103322177751),(32,1044962121573064870),(33,887303695665373225),(34,309515235771033296773925142548),(36,2535603288051588241590765597532164),(37,4764893191),(38,68725651152941),(41,9408979012007084130466),(42,16980385985),(43,104465953792135),(44,4362502177),(45,9298203939530951565417),(47,12913153249393488019476),(49,76170886965371531002978344),(50,7932847639952155000872),(51,7305658333200229924999),(58,35736879530001),(60,2072663),(62,79723788034088),(63,79723788017704),(64,968354193227153461),(65,75325540171817),(66,1013427576855535702),(67,1013389639879270440),(68,7674624745369370665000),(69,2535541388632694783153534759567392),(73,7932901649607612039209),(74,990906280989720749),(75,170158797070213363933195702056125531734020),(76,1148536114426151056),(78,1015895),(82,126459139006569),(83,136904298946775),(84,68726792429621),(85,123709823770769),(86,8781695140107338227888),(87,127557308907629),(88,454899300049461268),(89,563017030409134125),(90,8412278300897062690857),(91,8486398587000874860689),(92,9798992004),(96,77078356016807589391810612),(97,572014334193311791),(98,1148557006959034420),(99,136901815214132),(102,16913186940),(103,4362510353),(104,1148557008301646017),(105,9335043405928150999180),(106,9298167927778778783841),(107,15504023604),(108,17282032914403956932462165568325222404),(109,14429610036),(118,10000425012),(119,10000310324),(120,69823805024494279309516985),(126,126458937704550),(131,118206560108584),(132,38085074315869460088864812),(133,123709823262815),(134,1139531658983940149),(135,9150242665829321605160),(140,1148513574035144756),(144,68725986787381),(145,999903580948439182),(147,1013406682913538184),(149,139103456428220),(150,1040428281952796712),(151,2089179),(152,6510272565),(155,436900845532217353),(157,139104932773974),(159,8120885289),(160,32040334703969453666779140),(161,4612235524109293625421),(164,13429720633001692725268),(165,1062977070778040373),(166,4686031507602916499503),(168,1416267481563032150045984118791972550156320800),(170,20771337607266268759861519205131624454),(177,1010196854899893407954611224620),(178,1148557008703864884),(182,1139516820946174097),(183,53332622893088),(184,1013416031379800116),(185,1824008431049162756),(188,4611978785392072917012),(189,118209446797447),(190,140202765942880),(191,32039412254174128237494276),(192,614086268352024416779641086072),(193,876630),(194,574474002143855664755660357672),(195,1148557008301695191),(196,123709890969806),(197,9408668222395538931752),(203,117654522871849),(204,129757876101284),(205,262474724126350168241903837204),(206,125906698272808),(207,10773348923201055662084),(208,10773348927599370608644),(209,95118829191208),(210,125905692565544),(211,90718635196456),(212,125905154768936),(213,8707908163810150654085),(214,95118829854772),(215,125905692565556),(216,1130529414310109317),(217,125905155432500),(218,9408970008657193992354),(219,1040384846008320041),(223,140202833707198),(224,1324114368627269641),(225,11745419304),(227,11208286248),(228,15503515688),(229,127004801294376),(230,1148541614467448957),(232,9335083928977404993576),(233,1035923583015108649),(234,1116998273119723561),(235,68726725287956),(236,563017030140936269),(242,38388006927186405009727496),(243,1148541615004549206),(244,119860458823823),(245,15436669071),(246,544991085551190024),(247,101716033871912),(248,77077212291663870687158364),(249,68726792036388),(250,102266460979240),(251,20937876497287605657161592192580812820),(252,126457663250599),(253,968380033495343144),(254,8560118009300832780328),(255,1121520017173307552),(256,8560118003803140194344),(257,1040432680804614184),(258,8560118009300698333224),(259,15100485719),(260,13429792686745225437225),(261,968380034569207848),(262,139104060448820),(263,77078356021311741526278196),(264,10134519894),(265,3557105696),(266,140203101462568),(268,1121520017039089871),(269,76472675522775383324229685),(270,122609976574048),(271,999917328065298598),(272,6510272580),(273,102266259734690),(275,140202161938472),(277,38388006936217794929762357),(279,123709555343565),(282,12684992564),(283,105016045478050),(284,69825498636320),(285,112712895045768),(286,3173159772537013551108),(289,1067474069577007252),(292,572025879065534511),(293,1035919733248090153),(294,927844338314166416),(296,136903627645106),(297,8560118003802200670248),(298,468430990793498671),(299,1044962122311188520),(300,139099831173160),(301,2039848),(302,136903559659584),(303,8187994189),(305,8707750515283405938852),(307,55528894357545),(308,468429892758183977),(311,9408807863674694008982),(312,38388006936219446277816386),(314,7084297404314439647284),(315,455610901487205965856250372137),(318,1044961016020738101),(319,136349576364152),(320,9408852905719221436469),(321,68725651234869),(322,140202094542912),(323,66525822763049),(324,106114751766568),(325,97318390079528),(326,11879686184),(327,932349587209011350),(330,1031425479670136872),(331,12953460776),(332,11879456808),(334,936843840987472014),(338,136901949571124),(339,1139536614907363414),(340,1466420),(341,68726389776437),(342,3173137230899041058820),(344,68723436593172),(345,12953526324),(346,631407757716949871962086228020),(347,5922721126019523290836145675747332),(348,2576175536713659888931101622157374),(349,117656200593472),(355,1139507474359156881),(356,1787965338097467410),(357,869295894830612630),(358,139104932896956),(359,125358687567913),(360,4021840609816753848364),(361,828760198978109492),(362,846774597487591476),(363,846777896022474804),(365,139102583783488),(366,8781663611061588770958),(367,33551455035463848864268334),(369,6174728245),(370,66527366406185),(371,16712015912),(377,1148541614467416226),(378,12415565864),(379,16711622708),(380,12953526312),(382,16711622696),(383,172884213733463819398723349341585698930732),(384,136902151184436),(385,8265109688217842221120),(386,5172628536712198137777280455712809),(387,631424381922875744841203294249),(389,13503588686185123004494),(390,53332153065504),(391,1026926272452141097),(392,68725986926624),(393,32946918338680239438708780),(394,722988418703555085364703068164),(395,6174449700),(396,101166680678452),(397,1139536614907412520),(399,1144038014772559993),(400,66525151658025),(401,35738154770449),(402,1044962122311327879),(411,123709957972161),(414,139101174472756),(415,57180980633668),(416,1148544913606451296),(418,1148545463832207567),(419,68727664648261),(421,12953559092),(422,109414159106183),(423,314474552821518694062750154812),(424,69826370838587),(426,104465953898548),(427,722987209740900535980469157892),(428,16980090932),(430,140203706269883),(434,3910998008641085620268),(436,174830805057599),(437,4501460462632102674469),(438,1148541064711774304),(440,544992186538917895),(442,9334597494033328021545),(446,1139538262832316561),(448,15638241320),(449,140200551743650),(450,15638257704),(454,140204713033943),(460,4686022491058282971183),(462,614087780985317719877992235142),(463,127008962699471),(466,8121000023),(472,76471494534826903252738116),(475,139103523487844),(479,532363183775460735137344135221),(480,140202162528380),(481,140204645556348),(482,1139534415615680718),(485,38387232118904810627211272),(488,127008962617540),(490,105561505751093),(491,572025879132758024),(492,8301904132362797957282),(493,55617155207089474291179543),(494,15302434948),(499,123708011462696),(508,103915527094324),(509,126457663250566),(511,140202162528418),(514,106113745027124),(517,8707732500884695056524),(520,4095636603756207259692),(521,1139534415144976470),(522,5838651412),(525,9335065928869056684118),(526,50581561843732),(527,563000534983155748),(528,103910023274516),(529,15053020595190753755202),(530,9408965495152230015009),(532,9335083923479846879284),(533,68726725271643),(536,1117016417008484368),(542,15053115172981817532478),(544,1035951623715627110),(545,1148539963723497524),(547,118210252128422),(548,262472306053440095837630251028),(552,76775349870719781284741294),(555,1013431976714690720),(556,14429986868),(557,1026944425064693846),(561,69827377635407),(565,57179973926953),(566,139101174481041),(567,32040260813413118392713220),(568,1031430430359044148),(569,8302007724501015724182),(573,1076479072627450006),(574,8191327264454120013877),(580,69825297129531),(582,3556950024),(592,6788964835605768577076),(598,6912925715),(611,31435871780664538833403927),(613,8560329672983143260247),(615,572025875709927444),(616,4649056922773817245740),(617,37480611406061045989883941),(633,17614096554156082120668584334258864148),(637,1026943866785669161),(638,55531511652393),(639,139103255052384),(641,468400752277372935),(642,2576175538225075449395465035399212),(643,314474552821482664165749669932),(652,70126146709422142042578964),(660,4612154448318334148649),(664,2576128482901764983543865538682886),(671,311992929939422362203222278210),(673,140202833830033),(678,136904230830120),(683,1148555359906267298),(687,122060489285825),(699,68725986951233),(700,1144039658133823529),(710,213861857525859),(712,1026943868463816800),(714,8191138089631076319382),(716,6778806325),(720,56630687858729),(723,7248601189),(731,138555176222816),(734,139104865665144),(737,2535563667321644988466722431680556),(738,1148557007630123060),(739,139103322202233),(741,1044961016020475957),(760,16711688354),(761,29140413915141),(773,136901815468084),(774,3173137251242355195924),(775,1842020080779714564),(776,68726724976693),(777,55615273738284145050394711),(782,35738087759892),(793,441397847553171506),(806,9408884439714182652111),(807,1148545463832322223),(808,3556950021),(810,1144045712428351662),(811,108305922301972),(812,846777896961876020),(814,38387896246718663949074440),(815,88515048620080),(837,8191129076934129139854),(838,963875881494577216),(840,16711876801),(841,1117016417008877632),(848,69825297096763),(855,139100570034228),(858,16711983297),(864,468412297619251205),(865,16712007732),(869,38388006918186353922916405),(873,1035933475532513344),(874,4685972948162437439538),(880,127005942448278),(887,3557031944),(889,1787965337157812228),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(896,76473819184907197804101684),(898,1139514621251829812),(899,8523702366),(902,37480611406061045989883948),(903,1148557008099885108),(906,3219749),(907,3252517),(908,139103724937437),(910,3350821),(913,3252519),(914,3285287),(916,3350823),(917,1769972931565568044),(918,1787960941393371154),(919,1783483730447679532),(921,1819512527466643500),(922,1842030525603495980),(925,106115489890356),(930,14499618272979467206722),(935,3350845),(937,123708011643042),(941,140202162454580),(947,14610298737421724516418),(948,136904567431383),(949,125906430828596),(951,1031425481684066356),(953,3318097),(955,38388006936217796809031732),(958,3318109),(962,3318111),(963,101166815166614),(965,3219821),(976,139103590686772),(978,16980336692),(979,572025878663061551),(984,1040435979876663446),(988,123151745196053),(1000,68725986967572),(1002,122060220809414),(1007,562985690569449504),(1014,9408979015856448610466),(1021,53330676457513),(1038,139100570148916),(1040,101158559678472),(1041,8449455560357066211380),(1042,16711876660),(1044,140200685658164),(1048,101166211055668),(1049,1130504672546816052),(1057,139103322169489),(1062,3837377668281373466665),(1064,2150098844208105591415719610859524),(1066,2150098844208105591415721020260358),(1068,1117012568181407864),(1070,860256254814593077),(1076,70126146709422142042578965),(1078,1121522216464916676),(1090,468400752277356551),(1096,292763115857379348),(1100,139103657705574),(1101,14905541226988472623148),(1114,56631157776466),(1115,4026966021),(1117,270245117720600596),(1118,69827377741886),(1121,8389435469),(1125,15101313229),(1126,140203706245335),(1127,1071984270166614182),(1128,140203706269907),(1131,307041169819174327052021547028),(1135,477432143270805510),(1136,936861434180272273),(1137,106115691282594),(1140,1116981226327769152),(1141,262472306053458114634320543810),(1142,614084758006532751171349807224),(1144,1148544913472061602),(1147,140200082030742),(1155,139102986444962),(1157,572025879535558743),(1159,584377824689863829335480598569),(1167,16980222140),(1169,1013423728363749521),(1172,5839028244),(1177,37386952409108),(1184,69827377725500),(1185,572025878327337013),(1187,563000534983155732),(1189,571992889958408224),(1190,139103322226833),(1194,140204712632482),(1196,2150190453584585897409895756611588),(1199,15302434981),(1200,1148555359436914878),(1201,68723436593188),(1205,16980336855),(1206,14831886423),(1207,1117016417612996728),(1208,139100905914530),(1220,3837377660034230853670),(1223,66527232049160),(1224,140203236565190),(1225,68725651284021),(1226,3173213815732541898756),(1227,55528894308372),(1231,125357211033664),(1233,1117016417478754424),(1234,68725987065921),(1235,8781695134059420057773),(1241,1148555905367113890),(1244,120411020517526),(1246,106115221553314),(1247,139103657795686),(1249,140203236565127),(1250,8707854109071898083461),(1251,69827377856604),(1253,6778748948),(1254,562979093835259945),(1255,1117015867790123206),(1258,55530035380265),(1260,454896551270432809),(1266,2576168108166656024956687278940204),(1268,1787980734951243780),(1269,57177826205734),(1276,69827377619015),(1278,4538191810746502094868),(1286,6778748981),(1287,1126026365982359730),(1289,9194176532),(1290,1139538264443338916),(1293,8707709976289488437393),(1299,3557064723),(1301,57177826205732),(1303,999893686149103761),(1304,122606351818844),(1306,139653278580805),(1310,136904768749782),(1314,2751725590),(1316,29139809861637),(1319,7674638263316085088398),(1323,2751725588),(1324,55528894308390),(1326,9408965495159814340742),(1327,1040437078246555688),(1329,68727664812092),(1331,1010196854899879905402200621122),(1332,130857454641328),(1333,16711983288),(1334,136904298913976),(1335,4563894325),(1337,1139516820946174112),(1342,118761685827731),(1345,106115557081250),(1347,572024229798330447),(1354,127005539819670),(1356,3911124117678197047316),(1359,12953518242),(1364,3557105686),(1365,1581123),(1366,1040435979876712623),(1368,1148524020201046182),(1370,140204712960188),(1373,1117016417612955768),(1374,1135035214705164388),(1377,140204511650014),(1379,1135033558257049705),(1380,127008962560166),(1381,9298194966416557285481),(1393,15101288656),(1394,999900284091367574),(1398,8117414159882596286597),(1400,123709823770784),(1405,1139536064882180192),(1407,6912925718),(1409,1139516821281816738),(1413,69827377872958),(1414,1148539963522252962),(1415,9335083946571133788180),(1417,138553766936645),(1429,2515276312909971341079932716826660),(1433,3911083585281550499844),(1435,37387422310420),(1436,140204712902846),(1438,752158315597078564),(1439,140204712845519),(1446,1135032458744864809),(1447,6510305348),(1448,69825498669088),(1449,1139532214645293120),(1450,140204712845502),(1453,1567320846489067599),(1454,549493036850495509),(1458,37480611392548597437677612),(1459,10805051408),(1462,140203236532443),(1464,6778650665),(1466,38387305910397900708528134),(1468,468430992672219143),(1471,1139515171947372722),(1473,572025876515348512),(1474,68725986951200),(1475,38387305946426697727492102),(1477,9335115471767049961634),(1479,6510190624),(1480,572024229798355023),(1483,69827176046639),(1491,3837107434709061795847),(1498,6778486837),(1499,2751725573),(1503,32038895664264827462058000),(1507,17114833118),(1512,1144020420103487504),(1515,1004420927289540672),(1516,68726456885325),(1518,68725651284027),(1522,468430992672809039),(1525,923334141616988300),(1527,968379481457655872),(1528,1148545463832150192),(1542,123709890871443),(1544,108308875231240),(1546,57179973910569),(1548,9408911461862038290630),(1550,127558852821167),(1551,139100905013300),(1553,1148548762098712766),(1555,1148539963723579554),(1557,614085362469514625425823940728),(1558,110016861721360227189096492),(1564,106115624304785),(1566,140203236565158),(1569,122408425186410819356295234),(1570,119688342092277903713206338),(1573,68725987065888),(1577,106115355779234),(1581,139103724937380),(1582,70126220933327874010955926),(1588,69827377872990),(1591,936844940499099788),(1593,136904231796929),(1597,5838733319),(1598,1148557009174143191),(1609,5172564151737207253092909745405990),(1610,563017030878896181),(1616,139105000005852),(1618,139102986289314),(1620,4362240017),(1623,8486475169637499846790),(1627,8389435483),(1630,138001461330070),(1631,6912983127),(1642,6174449683),(1646,7674638256168252833927),(1647,7121298999747529670801),(1649,4464607518428148318249),(1651,77077507502623843809411206),(1652,436899747497435168),(1653,563003285842878496),(1656,129757876101316),(1659,548917),(1661,69827377520690),(1662,8389402691),(1668,123153825849411),(1670,140202833731774),(1673,6778429481),(1676,8120721449),(1679,17114456254),(1680,140202162405542),(1681,2147647505),(1683,292768063391268881),(1686,1013431976714698945),(1687,16711983320),(1694,218257487446025),(1696,139102986592444),(1705,999917326320287889),(1709,562985691106394148),(1710,68725986828341),(1712,923334691372802184),(1716,1117020816129425449),(1720,1044961020786090148),(1721,140204712960220),(1722,1026926276277772352),(1724,222655533981702),(1726,8781713156154913759408),(1734,1013422626436186257),(1737,1148545463832068262),(1740,69825498677327),(1745,68725986852924),(1748,118209849376915),(1752,140200685994045),(1754,9371981942711529709673),(1755,1639370194458083389),(1760,53330676514864),(1767,544996034964398118),(1768,544992186538844167),(1769,29140346839060),(1770,35738288988177),(1775,468430988847120391),(1778,454892702644117512),(1781,9150598492536652349600),(1790,136349106503689),(1794,123709957972128),(1798,563017029805154349),(1801,104465954029703),(1803,544991085618315332),(1804,4027015221),(1807,68724040671285),(1809,628945781760990156851004973196),(1810,69827377356839),(1812,32038674249289998237229062),(1824,119687567288493311217205314),(1826,123709958094993),(1833,91816200634409),(1835,722987208486467894123423760388),(1840,468430992672546863),(1841,53330676531248),(1848,17046528094),(1852,13691822217),(1858,17114808545),(1861,47831507435527),(1862,8560329676284295921814),(1864,17114833121),(1865,140200082030758),(1866,10847153946333620658216),(1872,76775497453693314715222190),(1878,14905446628856040955950),(1882,136904834859108),(1889,12819202210),(1891,53329065574417),(1892,88859885128368867581952006),(1893,127006345150599),(1897,1116998823279165560),(1898,74962108724252676436459620),(1899,56631627259945),(1902,1148545463832027298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756143 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc00782150b21 0x20e200fc227003e 0x89c00f883b0262 0x193424c8016803f) (w 0x1524561867b036a 0xa3401041b596da 0x19ec371855703ce 0xe1432081c90ba2)) (q (w 0x54011801f040e 0x23341a28016803f 0x3a40eb41c58c82 0x1a5c2958ac283af) (w 0x33428986bb0ad6 0x1fb42418617038a 0xd045f8866314d2 0x5414b8641070a))) (q (q (w 0x7c00e801f0046 0x233400b401d8046 0x2fa00fcb3f018a 0x2fe0b3808d0516) (w 0xaa417a81c91d25 0x540b280cc818b 0x8c00e80c482cb 0x1f40818066803b)) (q (w 0x269a011c3f70396 0xd744788c1903ea 0x2db41c286410aa2 0xb60de802c80cf) (w 0xd34375847b0739 0x1374270867d0d0a 0x71613081d28207 0x72e196869d14c5)))) (q (q (q (w 0x79e0778aed05a9 0x286a0fac2351045 0x8561ac81af0c5e 0x263c0f6805102a9) (w 0x1ec1e68b71022a 0x40e275810280a3 0x24ca0aac05d0389 0x3ae0c980eb0d82)) (q (w 0x5f20e2c5ed0039 0xcea0f6c01d0ff6 0x8b40d087170e96 0xaa469081b903ba) (w 0xc9c1848ab5019a 0x5846e08593176e 0x89e00e809d000e 0x8a643785c51111))) (q (q (w 0x7b411481c5044d 0xa120f6c09d002a 0x211a017c09d005e 0xf045f742278786) (w 0x1b4404e81ed050a 0x202114cd5d03db 0x17bc32789b30362 0x2622040c9611386)) (q (w 0x20465e887f0372 0x9dc0fb408192c2 0x20444081d50f72 0x56c0a9826f0236) (w 0x5436886890746 0x220c198838f06be 0x4142ae81ed003a 0x20600e85ed0452))))) (q (q (q (q (w 0x17a4494851910fd 0x21bc00780e90bb2 0x740f682290102 0x93c38e82b68103) (w 0xc4423084d102c6 0x2e1462585930666 0x2d46e08161176e 0x144c5ee8cfd0306)) (q (w 0x17b400e86d1001e 0x54e040801d03da 0x17a444080d710fd 0x394c69041b18bc6) (w 0xaa40d8800f10de 0x20600e808102a6 0x19b40c78e610211 0x1f420a9c6bf083e))) (q (q (w 0x39840ee8673057a 0x54c19a810912b2 0x144c66a80eb0396 0x110c51884048213) (w 0x93c0e04153802a 0x6c60ca898903c6 0x75c07483350291 0x33dc08481b10242)) (q (w 0x1e2c26181830a26 0xda43aa87250ea2 0x7b400e86d10102 0x682084c01d0bda) (w 0x784649822d00e2 0x20fc2c981b903ba 0x2f5c0db800704ea 0x743688153020a)))) (q (q (q (w 0x4242f680718986 0x1b441b487510e2a 0x144c040835f003a 0x4fc142410983da) (w 0x426040801d0212 0x178c007836d10dd 0x42441d83411102 0x368a040c01d0102)) (q (w 0x1302084c513185a 0xb42013c6c1004e 0x52635f86bd0a2e 0x5a0d8ce910199) (w 0x152437386a91196 0x232c0df41c19a1a 0x2041af8551037f 0x110c14883048103))) (q (q (w 0x7400a8689108e 0x257c04a41e38a92 0x7b62a48b0c812b 0x1620fbce6302f9) (w 0xe6c0fb82298662 0x89a122c0810742 0x100c2df422796aa 0xaf425e84c10ce6)) (q (w 0x25640ee81e11926 0x144c66a80eb0396 0x6e4281817281d7 0x41403882750e36) (w 0x7436880eb004e 0x144c41a800f0306 0x30f430b890e804f 0x7400d86bb0bde)))))) (q (q (q (q (q (w 0x1a5c0db85130d62 0x20fc32089611846 0x3c00e883b004e 0x1afa00dc245044e) (w 0x1b9c34b85131b62 0x6c1b68c270522 0x15741228227002a 0x9e1b6883a8037)) (q (w 0xba038c379108d 0x8a41cd402f86ee 0xe2c00d40eb8742 0xa14731886e8037) (w 0x6e00780810036 0x2041cd833303ed 0xbc11341f78036 0x107a017c00f050a))) (q (q (w 0x63c0178513066a 0x9c1424227803a 0x8b46494027801e 0x20fc13a81b903ba) (w 0x54c0db810517ae 0x89c289801d0da2 0x3c1428027005e 0x6e1c5801b03ee)) (q (w 0x9e35f82330d75 0x1524140865f1c09 0x54e00d80810716 0x2040a980590741) (w 0x1a8c21283a082a7 0x3c0408153019a 0x78a040c08101d6 0x2ce40f686e90c82)))) (q (q (q (w 0x83a075c549002a 0x61c0298d73061e 0x3aa068c01501a2 0x1c600e80d100e2) (w 0x20400781c10509 0x6e0e2838b0036 0x112040c2130039 0x12140b140458a2e)) (q (w 0x4241cb83110ae2 0x2f7437b87350f26 0x40a068ccfd0a26 0x3ae34481050aba) (w 0x19d415083d31655 0x40e0ca89d9109a 0x3aa084c00f0169 0x3b5c06040eb8716))) (q (q (w 0x3344aa8ab5076e 0x30600e800f002a 0x30406885930169 0x21cc437826d04e6) (w 0x3c0c180eb050a 0x742f6801b003a 0x7c3248704816b 0x9b4068401f956a)) (q (w 0x202026c513009a 0x30605a80d702c2 0x202075c6410719 0x3ac44a8103072e) (w 0x7413680c1016a 0x3c00e80070036 0xdd443840818182 0x30404080cd02ca))))) (q (q (q (q (w 0x5f400780b5003a 0x164c084402f805e 0x60c136827301a2 0xf4400b4081801e) (w 0x120c05640c18d52 0x14ac2a9856b002e 0x5c3128d7c815b 0x258435489b30182)) (q (w 0xe7c05680150c9e 0x2d432085130bde 0xa141c5801b04d6 0x7400d802f0102) (w 0xffc41e40ad801e 0xa14289801509fa 0x7400d802f0102 0x2b400380ad001e))) (q (q (w 0x25a040c00f003a 0x21a420681db00de 0x1144a3406f81c6 0xf7c19888b700de) (w 0x164c2f7899101ae 0x9cc1368883109e 0x1162d986d10606 0x230c441884f00a1)) (q (w 0x11443f852900b2 0xc0c00e802f0036 0x21bc05a85b30da2 0x742f6800f0102) (w 0x35cc72287c8805f 0x14740c440458a92 0x9ac3448307008a 0xbcc00d801d04f2)))) (q (q (q (w 0x2252022c015005e 0xbc2a48045178e 0x6d463e8abc808b 0xbc00a80450c82) (w 0x21c415380cc808b 0x1160178207008a 0xc9c0298ed7113d 0x2ba028c26d0206)) (q (w 0x127c2c985a71ad2 0x144387889f0f92 0x9e413580150d12 0x1524022801b003a) (w 0x3744194051805e 0x5c52b823f01e2 0x127c01080590cce 0x19ec3e483831a26))) (q (q (w 0x2b0c63e86e911a2 0x1524028864116da 0x9e4017826b002a 0x6c4022801b003a) (w 0x1c41424021805e 0x82022c02f040e 0x732010c045038a 0x116010801b04d6)) (q (w 0x7c400b4051805e 0x9ac6f58e050a12 0x150c0ba849f0042 0x9e434480510862) (w 0x1544017801b003a 0x114142401b805e 0x6e017801b040e 0x6fa00ec3df0641))))))) (q (q (q (q (q (q (w 0x18427140218716 0x2dc3ea402f83f2 0x34f401c8a26808b 0x14d4622846f0e2e) (w 0x5fa01cc06d0056 0x1462b78485080e 0x22ca029c1e90179 0x121400b8b8512d6)) (q (w 0x14fc09b406188ba 0x2a64599850b097e 0xa640b38d6100c2 0x6c26188ab0f96) (w 0x1a45c780e919ee 0x186036807700e6 0x130c30681830071 0x3a408b8b8f19ee))) (q (q (w 0xe473880508073 0x45c039806d00c2 0xe600d80e9171e 0x14a028c2970415) (w 0x5a029c1671ac2 0xa646b08053092e 0xefc1ef8a7c80c3 0x1a403e807f081e)) (q (w 0x7ec3e5406f80c2 0x1a8470c40719092 0x56c2b4806e80ef 0x4144dc815f0f6e) (w 0xc2037c01502c2 0xc5c20e89cb045a 0x33dc074806f1b32 0x57c03884c30306)))) (q (q (q (w 0xc600d815b02c2 0xc401c815b00a1 0x158434484eb0072 0xe60d282048063) (w 0x1b7a037c1c31605 0x16c2038c6d913fa 0x18940d2840b007a 0x12a420484be807b)) (q (w 0x45c023802b055a 0xc40b08cf70222 0x612015c0e90986 0x17646ba86d30392) (w 0xa5c01c4047802a 0x7240e180a50596 0x1a402382f904a6 0x1764088811701e6))) (q (q (w 0x19462d403981d2 0x7240238023108e 0x1b4c08287b704fa 0xe40af85d91aea) (w 0xac01c815b00a2 0xd44386402b8062 0x4a45f580168063 0x27c6a9814f0ab6)) (q (w 0x4144b8835b070e 0xe600a896b02ce 0x28414e855b0d15 0x540b38105092e) (w 0x16c42f78cae808f 0x1f4466e818d0946 0x127406a81d703e6 0x5c4598623011e))))) (q (q (q (q (w 0x2f4402389b908da 0x5a408288970f96 0x3a46898ec706ee 0x1a243fd884909d6) (w 0x14601585610036 0x338a03fc18f0671 0x2e4431c83e30cda 0xb0403f82c28103)) (q (w 0x134c1e5843c80ff 0x289c03f82c10e9e 0x12c1e782ad0546 0x15942358c1500ee) (w 0x1ec5548a570ad2 0x144c28887fb01d2 0x41423e404b8306 0x1974269407f8a56))) (q (q (w 0x107446f804f0cde 0x2aa418b8077097a 0x1fc13880e900f6 0x12c6cc82690ff6) (w 0x1584344805109d6 0x130c0c1802b1a32 0x27344ec82d08097 0x1465bc80f8809f)) (q (w 0x1a403bc16700c1 0x25ac65481170f8e 0x1fe0b0825b01d2 0x22ba04bc85d088d) (w 0x1fe03f809f8a26 0x18940d282630b61 0xabc17540ad851a 0x2be00a8ec30446)))) (q (q (q (w 0x32f203fc25b00fd 0x1b9c673867d005e 0x4c1c581051a3e 0x17bc310814a805f) (w 0x10c2d440b58b1e 0x1884650867b142a 0x157401740438bf6 0x1fe3fd807e805f)) (q (w 0x29c00b8499045d 0x2de27280a78432 0x198205ec35b03a1 0x23c3118c6f0caa) (w 0x3a82060c167093a 0x354c10b82930c4a 0x5402380c1043a 0x1d43de85fb0026))) (q (q (w 0x344c43f87b90da2 0x344017888a81a3 0x15540228d5281a3 0x11600a8167095e) (w 0x96a024c3cf0091 0x29a068c07f01a2 0x29e06884e50a12 0x5ac4658457002d)) (q (w 0x210c3e340d18a96 0x1fc44380d5819e 0xfec10f40e3814e 0x2b940c0804703a6) (w 0x3ae0b5854b020a 0x17bc081c1ab0105 0x3ac312809b024e 0x354c14e8293011a)))))) (q (q (q (q (q (w 0x33c44987c7093e 0x221c2a5816b1a26 0x29c1c781d500fe 0x1f405c409b802a) (w 0x354c00c80bf0112 0x152c24f8015008e 0x33c3e3401982d6 0x1fc443801900fb)) (q (w 0x3b5200cc0a70136 0x90470f83c7079a 0x19405c811b0272 0x72405f8089011a) (w 0xe1424f854b1aa6 0x5ac03e80190046 0x22bc284807f110e 0x5404d80a701c6))) (q (q (w 0x1f60af8d228033 0x1fe41d8513108d 0x85c12d8043061d 0x10e00a8509194a) (w 0x10c044c015120d 0x1fa021c5090032 0x6402180150be2 0x2bc0e182ee8087)) (q (w 0x5417e81051d86 0x29e19a88ba8137 0x10c42285090111 0x5a410540898032) (w 0x27a071c297015f 0x10e02188870112 0xddc08282890f61 0xf9a044c2f9015e)))) (q (q (q (w 0x157c42c409f802a 0x142419b8d2d0926 0x152c0218019108a 0x142402180b70086) (w 0xbbc03783aa8033 0x5417c810506ee 0x1be0e382ec8087 0x182057cdfd022d)) (q (w 0x4144dc81671426 0x58427580e9015e 0x1860718887108a 0x21141a983771871) (w 0x129c1e48312815f 0x2de25e84c10d76 0xd408e840b0445 0x31bc01980830266))) (q (q (w 0x1274047862319ba 0xd600a829b0476 0x3ae02389b9002d 0xc9c55480f3006a) (w 0x1f1c05788af0242 0x224c109815b02be 0x221c03084eb1a26 0x18444387fb108a)) (q (w 0x1a140aa82f0806b 0x88a030c1eb0faa 0x5447140af802a 0x46e00a89bc8213) (w 0xfe2094c01512e1 0x545414133802a 0x4e600a8c52826f 0x2e2a0a5c01514e5))))) (q (q (q (q (w 0x54380414f802a 0x55600a8ec282a7 0x1d4a08cc0150231 0x540b64165802a) (w 0x5d600a859482db 0x32920bfc0151d19 0x545174185802a 0x62600a8edc830f)) (q (w 0x11c20d5c0151aa5 0x5411b41b1802a 0x6de00a8a9e836b 0x5c20dfc01505e5) (w 0x541ec4171802a 0x19e00a80668383 0x3b4a00ac015003d 0x28344498381007a))) (q (q (w 0xebc0748947064e 0x5dc0748947064e 0xd402a88af0032 0x18200fc845052e) (w 0x232c0ab8859073e 0x152c1bb81050abe 0x5dc00f8d131126 0x6aa00fc035108a)) (q (w 0x264c457403d8a96 0x7c06a8034838b 0x7e00f8019038a 0xeb201ac06102ad) (w 0x46c0b482890212 0xd6082803480c3 0x3560dd80c303c1 0x8142d884511cf1)))) (q (q (q (w 0x85c1468625034a 0x4c17382fd0136 0x42612d801e8137 0x6da0ddcd131119) (w 0x73600f81c585f6 0x2da01cc0390599 0x1a640908b91066a 0x57c3db8039108e)) (q (w 0xc3c2c980e914ae 0x212408488350032 0x7c00981cd107e 0x20ec3b4830e8073) (w 0x42400f81cd0072 0x16da01cc01f005e 0x264c2db41099286 0x26e3fd809a8243))) (q (q (w 0x1ee409084210599 0x61a04dc7690136 0x1162aa80450526 0x7c01c87fb04b5) (w 0x13ec272803e8243 0x15e4084825b0136 0x7c12d809b0242 0x227a00cc0390032)) (q (w 0xbc00c40399aba 0x92c0ab4019803e 0xb24720401f85c2 0x3a420a403f8aca) (w 0x21e204dc01910f2 0xea2084c0190262 0x932090c169026e 0xa6c09c811d051e)))))))) (q (q (q (q (q (q (q (w 0x30aa08ec16906ee 0x25bc2c34137866e 0x23a423989a3026e 0xddc0798109110e) (w 0x6427488450136 0x42608e81c08137 0x357408ec5bd115d 0x4de00c809b110e)) (q (w 0x233c1a6867b14b9 0x7241c58d930ba2 0x6408e41398c82 0x3034274857e823b) (w 0x2fc527810f0142 0x271442c4157830e 0x90c09a8037023e 0x49c4d180330106))) (q (q (w 0xa4c527808d0142 0x9fc0878086806f 0x5ac0ab408381f6 0xb141188048810f) (w 0xcc401d8b37176a 0x51c09a80dd0077 0x2aec4d1808f0176 0xa6404180870a9e)) (q (w 0x1bbc0ae87c7093e 0x26c08e80190d32 0x82024c13702d6 0x12445880218aa2) (w 0x14c408b4049826e 0x5ac01b408798f6 0x23840e94037893e 0x61c37082ef1576)))) (q (q (q (w 0x5ac0c0803702aa 0x3cc2464037893e 0x21c0ae87c7006e 0x6443c88a310c6) (w 0xe3c02481d5026e 0x8409b40378136 0x61a01bc0371162 0x1dc05f80830a8a)) (q (w 0x37f424f807b00d2 0x5fa01bc137006e 0x71c17740498392 0x21e09d887a8107) (w 0x26e01b801904b9 0x2202050cd5d10dd 0x3ec05c40398072 0x2ee0c581010316))) (q (q (w 0xee07486990075 0xbf453582ab10e1 0x64043801310e6 0x30400b40fb806e) (w 0x391405585450183 0x33c28487bb0157 0x28400986d11326 0xb3c2fd80870136)) (q (w 0x3ee01b801901f6 0x28407d802110f9 0x6401b80870136 0x26e12d8036810f) (w 0x3a2c07a8b751169 0x12940748aff0b42 0x3ee0e280368143 0x18940468e230cc5))))) (q (q (q (q (w 0x20fa080c2170526 0xdc00981bb0d6a 0x1a4416d410f8136 0x3ec03f82e2823b) (w 0x139c0438037023a 0x5ba07dc5610032 0x21c29980fb02c2 0x210435a888e81f7)) (q (w 0x43c07489970142 0x286043809b006e 0x6ec75a80ab0f81 0x1b4401b80130072) (w 0x142403a899700f2 0x3a40508331128e 0xe604d8087013a 0x220c383810b0f85))) (q (q (w 0x168474580f5170e 0x251c284803915fe 0x274074833100ea 0x28407d809b010e) (w 0x1d629c8a868073 0xc3c01084e71a5d 0xdc00c81c51092 0x220203cc0390136)) (q (w 0xdc00988a10042 0x21c04e8d5d0072 0x248c06040a180f2 0x127c0808ae302aa) (w 0x33c2fd816b0f96 0xdc00985791116 0x1e404e8d5d0072 0x26c0438aff01e6)))) (q (q (q (w 0x139c33d8e848073 0x347c00b8d2f10da 0x13ea055c12f0716 0xdc00c80ab0042) (w 0x21c04e8d5d0136 0x16841e3803900f2 0x6604d80870142 0xde1f4806d081d)) (q (w 0x227a01cc04b0031 0x3e432840799132 0x1cc42840878006 0xba204dc11700da) (w 0x21c0cf40a18386 0x1664054859e810f 0x22f42088b0a8153 0xac43940ab86ca))) (q (q (w 0x1eea060c0191102 0x3ee00c87bd0056 0x20f426085990761 0x25ac0684101933e) (w 0x2282087c5250217 0x12c43e411d8036 0x12e00c801b1116 0x12208fc8430f95)) (q (w 0x289c0c6812d051a 0x1b403980f3055a 0xe1408b811100d2 0x45411e840c825b) (w 0x149c24e8094825f 0x12407580bd058e 0x3ec14c8385020a 0x3a4444883b1952)))))) (q (q (q (q (q (w 0x13ac060802b0112 0x52a04ac0190d12 0x56c0b0883905f2 0x1e443d80e9025a) (w 0x1e604a886f1096 0x3a453783270201 0x25343df4095933e 0x34205ec10d08b6)) (q (w 0x10400c83c50b8e 0x35c2068c3850392 0x263c2068895078e 0x3174034806507be) (w 0x4140d58023017e 0x127c0e483850a96 0x34442380cf0f92 0x1e407e80190112))) (q (q (w 0x21c4292810c8047 0x1e4011887b054e 0x2b1c4df80c08047 0x1c6418d40658032) (w 0xdf42a08016817f 0x33c3df8299129a 0x72404480411aea 0x179c2ec841b017e)) (q (w 0x19403c80630032 0x8e01185d90032 0x8a020c01b1165 0x17b401c4023813a) (w 0x21cc00c802300c7 0x19407e888080cb 0x6e41ef8ac880cb 0x6341e381df0642)))) (q (q (q (w 0x17b43108c5b19e2 0x292406c407980f6 0x296403d8d190bda 0x2fe00c8195144e) (w 0x1e427d80630031 0x18e03280190046 0x8c03180b5059d 0x33c05e406380ca)) (q (w 0x158400c85ed15f6 0x1e402a80951a26 0x19403180190bda 0xe444440558046) (w 0x21ec00c80230bda 0xddc084406380aa 0x19655480f3108e 0x18940468103024d))) (q (q (w 0x7543e486e10526 0x3cc032838f019e 0x17bc60e83251552 0x6443d86890b1e) (w 0x15444f8063169a 0x2da011c09d0046 0x144c2678d991396 0x20d202ac69901d2)) (q (w 0x724044829f012e 0xef442b884b0cf2 0x15634c80550776 0x16741ef84831c2d) (w 0x356c12b82d10cd6 0xa7c3418225051a 0x111408284470092 0x32544a0835f0c2e))))) (q (q (q (q (w 0xcc4365836306c2 0xe140e480891076 0x154427888110de 0x15600c80230d32) (w 0x65413389630155 0x642f6807b03ca 0x2e5c71281e080c7 0x72c05540658d32)) (q (w 0x1940f28d190456 0x1e600c85ed00f6 0x18440c686170331 0x18c055887f12c6) (w 0x17b403d806503ca 0x25603c88810032 0xbac222829f009d 0x32540ea894106be))) (q (q (w 0xe3c19886cb06c2 0x1a643448105012a 0x17b403d80651a32 0x1e443780230032) (w 0x13e01180550306 0x15600c80851071 0x18940348c110b61 0x2a2005c00b034a)) (q (w 0x2e005883d133e 0x189419386570b61 0x2c6ba80ad034a 0x4140248c5d07be) (w 0x3a41c28a5f0032 0x15404f883f0a96 0x8c01d804f0046 0x1e4c2c68b5c8017)))) (q (q (q (w 0xa8415882830412 0x79434c80630156 0x642f6807b00ca 0x12600580230306) (w 0xb446f28395017d 0x1b2c4a0844506c2 0x1940248331192a 0x17b468c807b03ca)) (q (w 0x6401186990016 0x133c15880aa8017 0x297c1c284ca8093 0x482027c83f1076) (w 0x1561bb82f9048e 0x18e304890b1105 0xa5c02a80e90091 0x2c0118063009e))) (q (q (w 0x12404f86928093 0x2c26180190d12 0x1260058019027e 0x2c024813f0075) (w 0x2122005c0230032 0x22443e40498036 0x6402483850312 0xe601c82ba80ab)) (q (w 0x19600c80550bda 0xe7c19b855f002d 0x6c005854b0af2 0x154032888b0032) (w 0x47402482bb0036 0x222a02ac0190016 0x646ae80658036 0x172c51a8b3680f3))))))) (q (q (q (q (q (q (w 0xcc403c806701d2 0x1e600c811d070a 0x6c2bc85ef0b95 0x1e600c8079023a) (w 0x152042c01b10f9 0x156005802300f2 0x2124098809f1115 0xa5c17c811a80f3)) (q (w 0x4e204ac83f0113 0x1542618095070a 0x1e602a800b00f2 0x37c307803f13d1) (w 0x108c045876701ca 0x33ac186831109e6 0xcc442b888102c2 0x222a01fc38f07aa))) (q (q (w 0xfc1c281390262 0x154261800b0046 0x110400c402380f2 0x130c18f8022807f) (w 0x19c00c800b00aa 0x1542618023007e 0x15409f80188017 0x84450400b8016)) (q (w 0xbe40b687ba8047 0xac074887b00fa 0xac41c403f8032 0xfe00c803f0057) (w 0x21bc41d82970085 0x27c01fc03f1112 0x645a9821a8087 0xfc02188470ac2)))) (q (q (q (w 0xdc043403f8016 0x310c4e3848b0c32 0x1c5c58588bd0a0a 0x1ccc39783650df6) (w 0x133c15881830bc2 0x14408940378032 0x1ccc39786fb1a7a 0x289c16186750732)) (q (w 0x10e0c180190bc2 0xb0419382f90751 0xe64585867506be 0x2d9c02180370c76) (w 0x1f414b86990bc2 0xfc00584cf0562 0xe6471440378032 0xee400483bd0b7e))) (q (q (w 0x178415884cf006e 0xfc0c186990032 0x21ba004c0e90016 0x2604f800901c6) (w 0x17a015c02b0031 0x2c2c45e87850c72 0xb0201bc3650e66 0x2b473083270cea)) (q (w 0x91c31d81751616 0x5ac41e8381006e 0x1784082854b0556 0x133c15888411072) (w 0x3a4015883b0032 0x2601f800b0012 0x6415d80e30091 0x1b5473140098012))))) (q (q (q (q (w 0x395c13d858b1b9e 0x1cac71487170e72 0x398a015c0190e5e 0xaa01bc0c306c6) (w 0xab419482a30196 0x44465481830136 0x45c039806d1122 0x642f0803702c2)) (q (w 0xd5c5bc402b99ee 0x44c07c80011ba2 0x1c5c00c85e11a7a 0x395c0a08ec88003) (w 0x400180050546 0x1cbc37d87170e46 0x2400585e10e66 0x2f9446b40018032))) (q (q (w 0x1b6c336866f0d3e 0x178431d814d0dbe 0x2400581830056 0x18740c180010032) (w 0x7bc03b40018012 0x414223896b05d6 0x2f2001c8890f7a 0xf43e44005961e)) (q (w 0x12f41e38509000a 0x24654800314de 0x17841608677053e 0x21ba001c0190016) (w 0xd7c001887b0826 0xcbc0588dd30736 0x240158001044a 0x5a000ccf70016)))) (q (q (q (w 0x3a4000400395e2 0x12a000c0090076 0x1600c85e10ac2 0x21f2015c17d1115) (w 0x140158e91023e 0x2c00c80411952 0x21ba000c0010012 0x5e2002c87d0042)) (q (w 0x600480010662 0x2004c01b10d5 0x1784007400181d2 0x600580010032) (w 0xa840618dd30e19 0x64c2f98a2b058a 0x6452b81610bc2 0x1c342da86328057))) (q (q (w 0xb040c780378062 0xab41518a270196 0x34640c181130056 0x5842f0807b01aa) (w 0xae1f4801914ae 0xd940f085b91615 0xac15880a7177e 0x178403d80d50306)) (q (w 0x6452b816100fa 0x19d435082c08057 0x17840168b79177e 0x1a84386403b8032) (w 0x28aa01dc03b10aa 0x141a01fc18f1ba6 0xa1c2b3803b0562 0x295c03e81610056)))))) (q (q (q (q (q (w 0x34640c1803f0226 0x642f0807b01aa 0xee34f853a8057 0xa842f98995006d) (w 0xfa442a81130e1a 0x60c03d80d5007e 0xde00c85e11a32 0x16e4038803b0db5)) (q (w 0xe4c1cb878513d6 0xf8c42a80371d5a 0x60c01f8a5707d2 0x178403d80d51a32) (w 0x2de201bc02b0032 0xee42a82c10cea 0x1c3431c84490d41 0x35401d802b0062))) (q (q (w 0x1ec089803f0306 0xa1c21d85e11a32 0xc600c80370642 0x1bcc2488b5b19a9) (w 0x1dcc3be802d0d82 0x187475683970e5e 0xc8421d80311952 0xac52b8037050e)) (q (w 0xfc0c180d50076 0x178468c807b0226 0xb44215402d8032 0x1e1431c853b082e) (w 0x1ccc1b286dd0db6 0xb4198832d0d32 0x3540cd802b0076 0x1ec0898d190306)))) (q (q (q (w 0xae00c85e1007e 0x6401585e10071 0xc62a58034805b 0x6c016888b06ee) (w 0x56c2d982bb0092 0xb600c802b14ae 0x33740a280331b19 0x293c0298017006a)) (q (w 0x1142a58293011a 0x222c24f803d008e 0x584002801b0f96 0x3cc015802d1952) (w 0x16cc52b811302b6 0x403d80190016 0x2c2f0800f01d2 0x55422340018032))) (q (q (w 0x2e28a8a66800b 0x385a00cc5e710e1 0x3052015c9f908c6 0x9c189843f068e) (w 0x9e2f68699138e 0x1ca416f85e11d29 0x1e9c031800b0a1a 0x242c0ec856d061a)) (q (w 0x2e34c85610a66 0xf5c3bb852f004d 0xb600085ed00f6 0x7f410081b500ad) (w 0xce00081c705ea 0xde00082b302e1 0xe635d8db70d7d 0x8e201dc6251435))))) (q (q (q (q (w 0x411a403f82c2 0x11600081ac8087 0xc62024c00105a5 0x41aa404b8002) (w 0x14e000830080a3 0xb5202ac0010565 0x416b40578002 0x19e00082a880bf)) (q (w 0x6ba036c0010341 0x40d940718002 0x1de000833c80e7 0x182a03cc00106b1) (w 0x4152407d8002 0x22e00086ae810f 0x31a046c0010265 0x436140958002))) (q (q (w 0x26e0008458812f 0x1cb2053c00101b5 0x439d40a98002 0x2b60008b648157) (w 0x1a058c0010695 0x432c40078002 0x2de000875a816b 0x1dba05ec0010ed5)) (q (w 0x43d040bf8002 0x30e00087a48183 0x54a063c0010941 0x418a40cb8002) (w 0x3460008c1e819f 0x207206ac0010231 0x441040d98002 0x37e000882481b7)))) (q (q (q (w 0x6c2071c0011051 0x421440e58002 0x35e00080d681d3 0xad207cc0011061) (w 0x407640fb8002 0x3f600082f681db 0x6a2077c00101dd 0x410641018002)) (q (w 0x42600081a68207 0xbd202cc00100b1 0x40d1410d8002 0x466000819c8227) (w 0x96208dc0010529 0x4083411f8002 0x560008014820f 0x7d2090c0010429))) (q (q (w 0x40f341278002 0x600080c4825b 0xebc03d826b03c1 0x592062c1770162) (w 0xccc208405380a6 0xd3c45e8b0b0656 0x28c1fa82dc8263 0x2e2051c54f0c86)) (q (w 0x304423413381de 0x105c28b80268183 0x1bf40de80ce804f 0x143c01c40cf8e3a) (w 0x33a01cc79b0846 0x1bf2067c0e701c2 0xf3c1e48039095a 0x1a6403a8e8b0b42))))))))) (q (q (q (q (q (q (q (w 0x4d612f803881cf 0x22ba09bc0e7019e 0x19444341398b6e 0x216042887880cb) (w 0x19c05f80ed0171 0xe04019810d0236 0x108a019c1190202 0x295c0408b8f019e)) (q (w 0x219c5a8808180f6 0x60c02c85931112 0x40601985e30986 0x20208cc18d1bbd) (w 0x20601985e30b26 0x60c02c8b511a32 0x15a08dc0330986 0x38403c82ad0232))) (q (q (w 0x1ec52b811501ba 0x40408d884f0233 0x2edc26180670bc6 0x2e9a080c0590066) (w 0x1e402b82ad031a 0x295c52280dd01c2 0x215c44f85ed00f6 0x35c0338bb70202)) (q (w 0x40626180590066 0x2e40bd8b7f015d 0x53a057c067014e 0x1274293808f18de) (w 0x188407581670242 0x9ac13c87c7020a 0x1641d040eb8066 0x13ac2f280eb0126)))) (q (q (q (w 0x35c44e803300ce 0x462049c101115e 0x47400485e3176e 0xcc06b80670082) (w 0x3ae261809300b2 0x3ac45780151161 0x55401840158126 0x295c06e812702d6)) (q (w 0x16406b80670127 0x295a00ac0150066 0x5ac01840eb9af2 0x3ae07580328203) (w 0x221408cc3910261 0x1b439980eb1bbe 0x130c0c1872f0e2e 0x1a642c98149176e))) (q (q (w 0x1644a58b830fbe 0x2a467d411b8066 0x252c397811b001a 0xcc02c8b830fbe) (w 0xcc2f684c30306 0x33c2018254801b 0x398c0b18b4f09a2 0x2f7423080250a7e)) (q (w 0xc442bb8c4b009a 0x240c185930a26 0x1f7c261811d0bc6 0x16401980d7001a) (w 0x9606e81268013 0x19c004809300c9 0x34019805901ae 0x1c401d4009802a))))) (q (q (q (q (w 0x9ac13c87c70356 0xe84006c0090066 0x15b44a0852b064e 0x221c00a851300b2) (w 0x59c00f403b8012 0x1f1c2b6852b009b 0x111c019805904f2 0x19c01d835f05d6)) (q (w 0x35c00a8513020a 0x1b2038c009110e 0x1c5c0ee81e10052 0x383401985930e5e) (w 0xd8422381b900e2 0x144c01d835f06c6 0x130c0c18067110e 0x5600480150d32))) (q (q (w 0x152c01e80430019 0xcc13c87c7002a 0x3602c83a10012 0x54006835f0201) (w 0xcc2f2803301ae 0x3606b8009113a 0xe2c690855d003d 0x9e43e38167016e)) (q (w 0x22c401980d700ce 0x221c7318009001a 0x48c09340158012 0x19c0e980d500ba) (w 0x15a00fc03301ae 0x48c0ac8073024a 0x7c0bd82610172 0x34840828099014e)))) (q (q (q (w 0x1574026855d00ce 0x541af80b71a42 0x22c401980d700ce 0x9200ac009001a) (w 0x540df8a5700ce 0x3445880590066 0x3bc02b40098012 0x2f40aa400d80e6)) (q (w 0x2407e8105010e 0x228417288b08013 0x29aa00ac03301ae 0x2d44040401f81fa) (w 0x16406682a709fe 0x35c439884b0306 0x96004808510f2 0x1c5c0368ddf01d5))) (q (q (w 0x1f7c5c1872f0e66 0x178c4a58bb7004a 0x1642c98879010a 0x35c439884b0306) (w 0x2600f80330012 0x24012c13f0065 0xa401f88868053 0x19c00640298012)) (q (w 0x164c03d8136801b 0x27434c80750066 0x228c06b889d10c6 0x17940048029040e) (w 0x35c0148207113a 0x45a014c0090066 0x33a41888423019e 0x144c03d85e5061a)))))) (q (q (q (q (q (w 0xcc02c8593110e 0x35c44e8863013a 0xa400a801b1146 0xa400a80210012) (w 0x1a32004c01f0012 0xa641f88450bc6 0xee03c8155015d 0x3b1c3db82930241)) (q (w 0x3401d80e901ba 0x24019806700f2 0x211c03f802c801b 0x20d40c18593001a) (w 0x2441d80331072 0xb600480c0801b 0xf5c06e80270891 0x55403d88bd024e))) (q (q (w 0x164c0b5803106be 0x178c41a818300ce 0xb42b08033107e 0x35c0048839001a) (w 0x6341358a2a801b 0x2c40b480ab0752 0x21cc2f1805501ca 0x3404d803301ae)) (q (w 0x211404d8878801b 0x26c43e402d8012 0xb400d800d1092 0x35c014400d8012) (w 0x3426180090066 0x96012800c8013 0x57c3e380b119bd 0x594443823902b6)))) (q (q (q (w 0x2402a80e5001a 0x2fc13f4029804a 0x94014801511ee 0x19c006800900aa) (w 0x4240244009803e 0x32dc46182b8801b 0x2e40258154802b 0x19c08280a705d6)) (q (w 0x1c00fc107021a 0x2e2014c009004b 0x12016c0d90116 0x8941398191167a) (w 0x4b41ee403180ce 0x5c293808f01a6 0xc8c3de804702ce 0x222403c896b015a))) (q (q (w 0x12fa019c00900ce 0x44425480c906d6 0x7740358d790de6 0x118c235403b83c2) (w 0xec1c885c313f2 0xd7c178803b8372 0xcc34c88bd1186 0x41401887330e5e)) (q (w 0x213c43f80670912 0x1644a58bb70bda 0xf3400e40318012 0x14ac004887f139e) (w 0xa400f81830062 0x74012883a803b 0x94443401d8012 0x20a00ec009003a))))) (q (q (q (q (w 0x22c01681550422 0x332012c10d023e 0x4340128029818e 0x21e4438886f000e) (w 0x18200ec009003a 0x72012c07705f2 0x3b409940318136 0xbe401488708067)) (q (w 0xc400e886f000e 0x21bc00380250012 0xa6004801d0062 0xa444380070111) (w 0x21a00ec009003a 0x254089821102aa 0xe1c174402980fa 0x19c014808d0386))) (q (q (w 0x1c014c01d05fa 0x3f400e40318012 0x1ec02c80da807b 0x20ec01e8029007f) (w 0x7600e81c50062 0xa608681c30f0d 0xc608681c71c25 0x33408f8155005a)) (q (w 0xb600e810d0986 0x740b08d090015 0x13c08686128017 0x2e016800b003a) (w 0xb400589a51089 0x28f2005c01d0a66 0x2c00e84c305ce 0xb604e801c8017)))) (q (q (q (w 0x7643d387df02a1 0x342403185330d32 0x1a3201ec161003a 0x2441e88450bd2) (w 0x74261802d007a 0x1ec06d402d8016 0xb4005816101fa 0x2c65f883e8017)) (q (w 0x74299802d0026 0x2c02a81b68017 0x241db88948017 0x6e426388bc805b) (w 0x3cc04382ed06be 0x21fa01ec0fd00ce 0x24005801d074a 0x1242a688868093))) (q (q (w 0xf457f404d8016 0x177c00e809d0b16 0x221c0098881009a 0x24005887f0092) (w 0x158457d810a8017 0x24438800b0012 0x29b200ec009112a 0x130c016403d81fa)) (q (w 0x7c438401d803a 0x9c01c402d8012 0x1f7c03d873507ae 0x2e0c12480a5005a) (w 0x1a64447885300b2 0x9e00485b3003a 0x9c01cc09b1079 0x28aa013c00910e2))))))) (q (q (q (q (q (q (w 0x1c5c03685ed0232 0x1f7c4a581490e5e 0x1645c1802d176e 0x9c34c888f10a6) (w 0x21c401c8009003a 0xf444940278012 0x240058871004e 0xb6103800a804f)) (q (w 0x1d409a4039804e 0xb9c073807b019e 0x223c42980970bb2 0x224c009888d0d32) (w 0x2400e80270072 0x9e04f800a803b 0x36a406581c9141d 0x2d405c84b101fe))) (q (q (w 0x19c0868107023e 0x70c09440398012 0x19c08f8039000a 0x295c070812e800b) (w 0x1645898bb700f6 0x7c087800910ce 0x72456540398016 0x1400485d900b6)) (q (w 0xe600e80390bd2 0xdc417f850f02e5 0xec22340499186 0x1cbc024813106be) (w 0x2e0c4a58bb70e66 0x230c68c806700b2 0x60c00e80b3003e 0x3e201cc0390d32)))) (q (q (q (w 0x29408681c9020a 0x2400e80390bd2 0x27c00288468073 0x9940788aac800b) (w 0x151c3258481107e 0x4ac30b80170b4e 0x30c48f81851a82 0x15840688b530206)) (q (w 0x275424183df00ce 0x14423899f16e2 0xdc004800b003a 0xd2002c0390016) (w 0xc2c2a5835f0b66 0x1e7c29d816b002a 0x32dc01587450f02 0x158441a801f133e))) (q (q (w 0x1a640c180390016 0x2400e800517b2 0x312013c027002f 0xd7c634830b0b72) (w 0x1d143cf801511d6 0xf3465b802b13aa 0x2f6400b8aab004e 0x2c2b080050d32)) (q (w 0x742f38183003a 0x247c0b58002800b 0x2c29280790186 0x80a001c00510f6) (w 0x4541d0806904d6 0xd7c17680f300b2 0x19c08681c905d2 0x50c65b82fe802b))))) (q (q (q (q (w 0x21d4425801510e6 0x20e405980591706 0xc00c81970d32 0xdc0048005003a) (w 0x43c09c40038016 0x1600580030ac2 0x4e4002813b10f1 0x16001800b0ac2)) (q (w 0x279200bc16b03fd 0x2e200cc50f0d32 0x23b409e80a30122 0x227454a808d02ea) (w 0x218c52b801901ba 0x2cc005816b00ce 0x145c28480590d32 0x6419f88ea8033))) (q (q (w 0xf34431800b0ac2 0x4142a585170a1e 0x66005801f014e 0x11c0d589a311d9) (w 0x25041938d270f8e 0x26c42280590a96 0x9e005801f02d6 0x2340ba804500ad)) (q (w 0xd476581cf0172 0x374013835f088e 0x7c03d8019022e 0x152c0c180a702d6) (w 0x164005810500ce 0x152c00b809b108a 0x7400280030016 0x742f5801e800b)))) (q (q (q (w 0xb3c1734005800a 0xc43c8009012e 0x160168003800a 0x17c028810904fd) (w 0x9fa00bc0310066 0xcc0468029001a 0x360338031002e 0x17c13f806f0065)) (q (w 0x55408980430096 0x140868067001a 0x5e45e809c801b 0x3dc07a8bb70df1) (w 0x4440358d788033 0x2cc44d8019022a 0x74001809d0d32 0x127c4b6857e8033))) (q (q (w 0x5c3e3852b09d2 0x1640b580191baa 0x228c4318037108a 0x74005800d000a) (w 0x96c002c0030986 0xf342d08002801b 0xfc0064003803a 0x20fa00bc00501fa)) (q (w 0x3400b8003006e 0xe00580050026 0x43403383890141 0x3c00f887c800b) (w 0xc2d9801b1b6a 0x23402f400b8012 0x43405d400d8066 0x5e001800b1162)))))) (q (q (q (q (w 0x5c00881090019 0x43400588b1000a 0xc08e40058006 0x2272005c005002a) (w 0x1400588b10002 0x102000c25b0006 0x225c17c80c7004a 0x2400180011092)) (q (w 0x2122002c0031162 0x222c0018001013e 0x2112002c003000a 0x14000801b0112) (w 0x130c003400184b6 0xc0038064800b 0x8f2003c0010012 0x295c4c7811501c2))) (q (q (w 0x3c02c8bb700f6 0x225c42488b10bd2 0x24001800110d6 0xf3411080068017) (w 0x2c00d88871126 0x1e00580210012 0x1600480050001 0xc002803d1115)) (q (w 0xbc0034005800e 0x139c06f4005800a 0xb3a005c007000a 0x160048001000a) (w 0x240058021112d 0xf941ed400d8006 0x403380fd15fe 0x8c0028007001a)))) (q (q (q (w 0xc00580070026 0x224a003c38f000b 0xc00488970036 0x3c04d80848013) (w 0x400488b10bd2 0x3ea000c0050006 0x19c558837901c6 0x2c4002800100aa)) (q (w 0x19c1284001800a 0xc00280010576 0x130c6394003800e 0xe00280010006) (w 0x400180530009 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h12 h15 h28 h36 h42 h44 h58 h59 h64 h76 h78 h79 h91 h100 h106 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2756143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4016,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1039,(R u36 Z1821 36),(R u120 Z2691 120)⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4134,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u120 Z1215 120),Z2009,(R u121 Z2942 121)⟩,⟨(R u91 (R u79 Z555 79) 91),Z1433,(R u101 Z2313 101),Z3372⟩,⟨(R u21 (R u1 Z847 1) 21),(R u91 (R u79 Z1591 79) 91),(R Z2484 u128 128),Z3752⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R u37 Z1885 37),(R u120 Z2790 120)⟩,⟨⟨(R u79 Z335 79),Z4153,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1242 57),(R Z2059 u100 100),(R u57 Z3118 57)⟩,⟨(R u78 Z651 78),(R u85 Z1490 85),Z2369,Z3500⟩,⟨Z908,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4073,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1111 85),(R u37 Z1910 37),(R u120 Z2837 120)⟩,⟨Z406,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z756 79),Z1530,Z2409,Z3557⟩,⟨(R Z962 u27 27),(R u101 (R u65 Z1698 65) 101),(R (R Z2619 u59 59) u179 179),Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4094,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R u37 Z1960 37),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u42 (R u12 Z463 12) 42),(R u91 Z1375 91),(R Z2221 u123 123),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u12 Z796 12),Z1557,Z2435,Z3651⟩,⟨(R (R Z1014 u28 28) u148 148),(R u36 Z1770 36),(R u36 Z2655 36),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4021,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1046 21),(R u36 Z1834 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z285,Z4139,Z285,Z285⟩,Z1219,Z2020,Z3052⟩,⟨(R u12 Z566 12),(R u21 Z1449 21),Z2329,Z3428⟩,⟨(R u85 (R u65 Z873 65) 85),(R u91 Z1597 91),Z2488,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4043,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1078 21),(R u101 Z1891 101),(R u120 Z2794 120)⟩,⟨⟨Z371,Z4159,Z371,Z371⟩,(R u121 (R u91 Z1265 91) 121),(R u57 (R u42 Z2074 42) 57),(R u121 Z3143 121)⟩,⟨(R u78 Z705 78),Z1501,(R Z2376 u106 106),Z3506⟩,⟨Z924,Z1653,(R Z2588 u122 122),Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4078,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),(R u101 Z1932 101),(R u120 Z2841 120)⟩,⟨(R u1 Z420 1),Z1326,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u79 Z767 79),Z1537,Z2414,Z3598⟩,⟨(R u91 Z971 91),(R u42 (R u36 Z1723 36) 42),Z2632,Z3916⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,Z1180,(R u37 Z1972 37),(R (R u120 Z2910 120) u128 128)⟩,⟨(R u42 (R u12 Z475 12) 42),(R (R u91 Z1389 91) u123 123),(R (R (R Z2273 u76 76) u100 100) u106 106),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R Z1576 u15 15) u27 27),Z2450,Z3666⟩,⟨Z1019,(R u36 Z1775 36),Z2662,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1052 21),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u78 Z290 78),Z4143,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u120 Z1223 120),(R Z2035 u56 56),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u21 Z1462 21),(R u42 Z2340 42),Z3475⟩,⟨Z896,Z1608,Z2537,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4048,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),(R u101 Z1896 101),Z2798⟩,⟨⟨(R Z375 u136 136),Z4166,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u121 (R u91 Z1277 91) 121),(R u121 Z2106 121),Z3158⟩,⟨(R u78 Z717 78),Z1513,Z2387,Z3522⟩,⟨Z928,(R Z1657 u128 128),(R Z2593 u122 122),Z3899⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4086,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1141 21),(R u101 Z1937 101),Z2851⟩,⟨(R u65 Z441 65),(R Z1337 u122 122),Z2198,Z3211⟩,⟨(R u79 Z772 79),Z1541,(R u79 Z2418 79),Z3608⟩,⟨(R u91 Z982 91),(R u36 Z1728 36),(R Z2642 u123 123),Z3983⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4125,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1190,(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨(R (R Z509 u76 76) u106 106),(R (R u91 Z1393 91) u123 123),(R u37 Z2284 37),Z3319⟩,⟨(R u79 Z813 79),(R u79 Z1582 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩,⟨Z1024,Z1808,Z2675,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),(R u37 Z1876 37),Z2770⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4148,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u120 Z1227 120),(R u120 Z2051 120),(R u57 Z3106 57)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1481 85),(R Z2353 u14 14),Z3493⟩,⟨Z901,(R (R Z1627 u28 28) u160 160),Z2551,Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4069,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1106 85),Z1905,Z2823⟩,⟨Z401,Z1294,(R u42 Z2135 42),Z3178⟩,⟨(R u78 Z721 78),(R Z1524 u14 14),Z2399,Z3546⟩,⟨Z936,(R u37 (R u1 Z1672 1) 37),Z2613,Z3905⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4090,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R u101 Z1941 101),(R u120 Z2888 120)⟩,⟨(R u65 Z450 65),(R u91 Z1369 91),Z2214,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z776 79),(R u78 Z1545 78),Z2425,Z3612⟩,⟨Z992,Z1757,Z2647,Z3989⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4130,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1199,(R u101 Z1997 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 Z1425 91),(R u101 Z2304 101),Z3325⟩,⟨Z823,(R u91 Z1586 91),Z2474,Z3743⟩,⟨Z1033,(R Z1813 u100 100),Z2682,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4017,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1040,(R u36 Z1822 36),(R Z2697 u100 100)⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4135,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1216,Z2011,(R u121 Z2943 121)⟩,⟨(R u79 Z556 79),Z1435,(R u101 Z2320 101),Z3385⟩,⟨(R u21 (R u1 Z849 1) 21),(R u91 Z1592 91),(R Z2485 u128 128),Z3754⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2791 120)⟩,⟨⟨(R u79 Z344 79),Z4156,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1245 57),Z2064,(R u121 Z3132 121)⟩,⟨(R u78 Z698 78),(R u85 Z1493 85),(R u78 Z2370 78),Z3501⟩,⟨Z920,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1112 85),(R u37 Z1911 37),(R u120 Z2838 120)⟩,⟨(R u1 Z408 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2170,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z761 79),(R u78 Z1532 78),Z2411,Z3559⟩,⟨(R u91 Z967 91),(R u101 (R u65 Z1703 65) 101),(R (R Z2620 u59 59) u179 179),Z3912⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4097,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R u37 Z1961 37),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u42 Z469 42),(R u91 Z1378 91),(R Z2222 u123 123),(R (R Z3258 u123 123) u128 128)⟩,⟨Z797,Z1562,Z2437,Z3661⟩,⟨(R (R Z1015 u28 28) u148 148),(R u36 Z1771 36),Z2656,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4024,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1048 21),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z286,Z4140,Z286,Z286⟩,Z1220,(R u36 Z2022 36),Z3098⟩,⟨(R u12 Z567 12),(R u21 Z1452 21),(R u42 Z2330 42),Z3430⟩,⟨(R u85 (R u65 Z875 65) 85),(R u91 (R u79 Z1598 79) 91),(R u57 Z2490 57),Z3765⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),(R u101 Z1892 101),(R u120 Z2795 120)⟩,⟨⟨Z372,Z4160,Z372,Z372⟩,(R u121 Z1268 121),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨(R u78 Z710 78),Z1504,Z2382,Z3517⟩,⟨Z925,(R Z1654 u128 128),(R Z2589 u122 122),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4083,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),(R u101 Z1933 101),(R u120 Z2842 120)⟩,⟨(R u1 Z421 1),Z1328,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u79 Z769 79),(R u78 Z1538 78),(R u79 Z2415 79),Z3601⟩,⟨Z972,(R u36 Z1724 36),Z2636,Z3917⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4101,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1182,(R u37 Z1974 37),(R (R u120 Z2911 120) u128 128)⟩,⟨(R u42 Z479 42),(R (R u91 Z1390 91) u123 123),(R (R (R Z2275 u76 76) u100 100) u106 106),(R Z3263 u123 123)⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R Z1578 u15 15) u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨Z1020,Z1782,(R u36 Z2663 36),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1057 21),(R u37 Z1873 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u78 Z291 78),Z4145,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u120 Z1224 120),(R u120 Z2045 120),(R (R Z3102 u122 122) u123 123)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u21 Z1464 21),(R u42 Z2341 42),Z3488⟩,⟨Z897,Z1609,Z2541,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4049,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R u101 Z1898 101),Z2799⟩,⟨⟨(R Z376 u136 136),Z4167,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u121 Z1280 121),(R u121 Z2109 121),Z3166⟩,⟨(R u78 Z718 78),Z1515,Z2388,Z3524⟩,⟨Z929,(R Z1658 u128 128),Z2594,Z3900⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4087,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),(R u101 Z1938 101),Z2852⟩,⟨(R u65 Z443 65),(R Z1338 u122 122),Z2201,Z3225⟩,⟨(R u79 Z773 79),(R u78 Z1542 78),Z2420,Z3609⟩,⟨Z985,(R u42 Z1729 42),(R Z2644 u123 123),Z3984⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4126,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1193,(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨Z512,(R u91 Z1421 91),(R u37 Z2287 37),Z3321⟩,⟨(R u78 Z817 78),Z1583,Z2462,Z3694⟩,⟨Z1026,Z1809,Z2677,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R u37 Z1879 37),Z2771⟩,⟨⟨(R u79 Z331 79),Z4149,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1228 120),Z2052,(R u57 Z3111 57)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1482 85),Z2358,Z3495⟩,⟨Z903,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2557,Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),(R u37 Z1906 37),Z2824⟩,⟨Z403,Z1296,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z722 78),(R Z1525 u14 14),(R Z2404 u15 15),Z3551⟩,⟨Z943,(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4091,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1158 85),Z1957,(R u120 Z2889 120)⟩,⟨Z455,(R u91 Z1370 91),(R Z2217 u123 123),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z777,(R u78 Z1546 78),(R u79 Z2426 79),Z3613⟩,⟨Z1001,(R (R Z1760 u100 100) u106 106),Z2649,Z3990⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4131,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R Z1205 u56 56),(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u91 Z1427 91),(R u101 Z2307 101),Z3326⟩,⟨Z830,(R u79 Z1587 79),Z2476,Z3746⟩,⟨Z1036,(R Z1814 u100 100),(R u120 Z2684 120),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4019,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1041,(R u36 Z1828 36),Z2700⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4136,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u120 Z1217 120),(R u36 Z2016 36),(R u121 Z2944 121)⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z1446 u76 76),(R u101 Z2322 101),Z3422⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1595 79),(R Z2486 u128 128),Z3755⟩⟩,⟨⟨⟨Z35,Z4041,Z35,Z35⟩,Z1076,(R u101 Z1889 101),(R u120 Z2792 120)⟩,⟨⟨(R u79 Z346 79),Z4157,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1254 57),(R u57 (R u42 Z2067 42) 57),(R u121 Z3137 121)⟩,⟨(R u78 Z700 78),Z1496,(R u78 Z2371 78),Z3503⟩,⟨Z922,Z1634,(R (R Z2567 u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨Z88,Z4076,Z88,Z88⟩,Z1128,(R u37 Z1913 37),(R u120 Z2839 120)⟩,⟨(R u1 Z414 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2181,Z3204⟩,⟨(R u79 Z764 79),Z1533,(R u79 Z2412 79),Z3560⟩,⟨Z969,(R u101 (R u65 Z1704 65) 101),Z2626,Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),(R u37 Z1969 37),(R u120 Z2908 120)⟩,⟨(R u12 Z473 12),(R u91 Z1381 91),Z2255,(R (R Z3259 u123 123) u128 128)⟩,⟨(R (R Z801 u14 14) u15 15),(R (R Z1574 u15 15) u27 27),Z2439,Z3663⟩,⟨Z1016,(R u36 Z1773 36),(R u36 Z2657 36),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4025,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1049 21),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u78 Z287 78),Z4141,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u120 Z1221 120),(R u36 Z2024 36),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R u12 Z570 12),(R u21 Z1456 21),Z2332,Z3441⟩,⟨Z883,(R u79 Z1599 79),Z2511,Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4045,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1081 21),(R u101 Z1894 101),Z2796⟩,⟨⟨Z373,Z4161,Z373,Z373⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨(R u78 Z714 78),Z1507,Z2383,Z3519⟩,⟨Z926,(R Z1655 u128 128),(R Z2591 u122 122),Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4084,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1133 21),(R u101 Z1934 101),Z2849⟩,⟨(R u65 Z434 65),Z1331,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨(R u79 Z770 79),Z1539,Z2416,Z3602⟩,⟨(R u91 Z979 91),(R u42 (R u36 Z1726 36) 42),Z2639,Z3981⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4102,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1187,(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨(R u78 Z491 78),(R (R u91 Z1391 91) u123 123),Z2276,Z3317⟩,⟨(R u79 Z811 79),(R (R Z1579 u15 15) u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩,⟨Z1022,Z1785,(R u36 Z2667 36),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1874 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u78 Z293 78),Z4146,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1225,Z2046,(R (R Z3104 u122 122) u128 128)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1470 u157 157),Z2343,Z3489⟩,⟨Z898,Z1614,Z2547,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4065,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R u101 Z1901 101),Z2804⟩,⟨Z395,Z1288,(R Z2112 u106 106),Z3167⟩,⟨(R u78 Z719 78),Z1518,Z2390,Z3525⟩,⟨Z930,Z1659,Z2606,Z3901⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4088,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1144 21),(R u101 Z1939 101),Z2858⟩,⟨(R u65 Z446 65),(R Z1339 u122 122),Z2205,Z3226⟩,⟨(R u79 Z774 79),(R u78 Z1543 78),(R u79 Z2421 79),Z3610⟩,⟨Z989,(R u42 Z1730 42),(R Z2645 u123 123),Z3987⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4127,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1194,(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨(R u12 Z516 12),(R u91 Z1422 91),(R u37 Z2290 37),Z3322⟩,⟨(R u78 Z818 78),(R u91 Z1584 91),Z2466,Z3696⟩,⟨Z1029,Z1810,(R u120 Z2678 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4035,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),(R u37 Z1880 37),(R Z2776 u56 56)⟩,⟨⟨Z332,Z4151,Z332,Z332⟩,Z1229,(R u120 Z2053 120),(R u57 Z3112 57)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1487 85),(R u78 Z2359 78),Z3496⟩,⟨Z904,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2560,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R u37 Z1907 37),(R Z2829 u56 56)⟩,⟨Z404,Z1305,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z723 78),Z1527,(R Z2406 u15 15),Z3553⟩,⟨Z946,(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4092,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),Z1958,(R u120 Z2898 120)⟩,⟨Z459,(R u91 Z1372 91),(R Z2219 u123 123),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z794 12),Z1548,(R u79 Z2427 79),Z3644⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z1762 u100 100) u106 106),(R u36 Z2650 36),Z3991⟩⟩,⟨⟨⟨Z173,Z4132,Z173,Z173⟩,(R Z1206 u56 56),(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨(R u79 Z551 79),(R u91 Z1429 91),(R u101 Z2310 101),Z3327⟩,⟨(R u21 (R u1 Z836 1) 21),Z1588,(R Z2482 u128 128),Z3747⟩,⟨Z1037,(R Z1815 u100 100),(R u120 Z2686 120),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4020,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1044 21),(R u36 Z1831 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u78 Z284 78),Z4138,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u120 Z1218 120),(R u36 Z2018 36),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u91 Z558 91),Z1447,Z2325,Z3427⟩,⟨(R u85 (R u65 Z868 65) 85),(R u91 (R u79 Z1596 79) 91),(R Z2487 u128 128),Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1077 21),(R u101 Z1890 101),(R u120 Z2793 120)⟩,⟨⟨(R Z349 u69 69),Z4158,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1256 u27 27),(R u57 (R u42 Z2070 42) 57),(R u121 Z3138 121)⟩,⟨(R u78 Z702 78),Z1500,(R u78 Z2375 78),Z3505⟩,⟨Z923,Z1643,Z2580,Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4077,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,(R u37 Z1914 37),(R u120 Z2840 120)⟩,⟨(R u1 Z417 1),Z1325,Z2188,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u79 Z765 79),(R u78 Z1536 78),Z2413,Z3561⟩,⟨(R u91 Z970 91),Z1712,Z2630,Z3915⟩⟩,⟨⟨⟨Z139,Z4099,Z139,Z139⟩,(R u85 Z1170 85),(R u37 Z1970 37),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u42 (R u12 Z474 12) 42),(R u91 Z1384 91),(R (R (R Z2271 u76 76) u100 100) u106 106),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z1575 u27 27),Z2444,Z3665⟩,⟨Z1017,(R u36 Z1774 36),(R u36 Z2661 36),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4026,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1050 21),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u78 Z288 78),Z4142,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1222,(R u36 Z2029 36),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨(R u12 Z576 12),(R u21 Z1458 21),(R u42 Z2335 42),Z3470⟩,⟨Z894,Z1606,(R u121 Z2516 121),Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4047,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1082 21),(R u101 Z1895 101),Z2797⟩,⟨⟨(R Z374 u136 136),Z4165,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u121 (R u91 Z1274 91) 121),(R u121 Z2102 121),Z3155⟩,⟨(R u78 Z716 78),Z1511,Z2385,Z3521⟩,⟨Z927,(R Z1656 u128 128),(R Z2592 u122 122),Z3898⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4085,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),(R u101 Z1936 101),Z2850⟩,⟨(R u65 Z437 65),(R Z1336 u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u79 Z771 79),(R u78 Z1540 78),(R u79 Z2417 79),Z3604⟩,⟨(R u91 Z980 91),(R u42 (R u36 Z1727 36) 42),(R Z2641 u123 123),Z3982⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4124,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1188,(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨(R u78 Z502 78),(R (R u91 Z1392 91) u123 123),(R u37 Z2278 37),Z3318⟩,⟨(R u79 Z812 79),(R u91 Z1580 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨Z1023,Z1791,(R u120 Z2674 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4031,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),(R u37 Z1875 37),Z2753⟩,⟨⟨(R Z296 u69 69),Z4147,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1226 120),(R u120 Z2047 120),Z3105⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u85 Z1475 85),(R u42 Z2346 42),Z3491⟩,⟨Z899,Z1620,Z2548,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4066,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨Z400,Z1293,(R u42 Z2124 42),Z3168⟩,⟨(R u78 Z720 78),(R Z1521 u14 14),Z2394,Z3545⟩,⟨Z932,(R u37 (R u1 Z1666 1) 37),Z2607,Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4089,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R u101 Z1940 101),(R u120 Z2886 120)⟩,⟨(R u65 Z447 65),(R Z1340 u122 122),Z2211,Z3231⟩,⟨(R u79 Z775 79),Z1544,(R u79 Z2424 79),Z3611⟩,⟨Z990,(R u42 Z1732 42),(R Z2646 u123 123),Z3988⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4128,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1196,(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨(R u12 Z521 12),(R u91 Z1424 91),(R Z2299 u173 173),Z3323⟩,⟨(R u78 Z819 78),(R u91 (R u79 Z1585 79) 91),Z2472,Z3742⟩,⟨Z1032,Z1811,(R u120 Z2680 120),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R u37 Z1882 37),(R Z2777 u56 56)⟩,⟨⟨(R u79 Z334 79),Z4152,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1235,(R u120 Z2057 120),(R u57 Z3117 57)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1488 85),(R u78 Z2365 78),Z3498⟩,⟨Z906,(R (R Z1630 u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R u37 Z1908 37),(R Z2830 u56 56)⟩,⟨Z405,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z751 79),(R u78 Z1529 78),(R Z2408 u15 15),Z3555⟩,⟨(R Z957 u27 27),(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4093,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),(R u37 Z1959 37),(R u120 Z2904 120)⟩,⟨(R u12 Z462 12),(R u91 Z1373 91),(R Z2220 u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z795 12),Z1553,(R u79 Z2428 79),Z3645⟩,⟨(R (R Z1013 u28 28) u148 148),Z1765,Z2651,Z3992⟩⟩,⟨⟨⟨Z179,Z4133,Z179,Z179⟩,Z1213,(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨(R u91 Z554 91),Z1431,(R u101 Z2311 101),Z3328⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1589 79),Z2483,Z3749⟩,⟨Z1038,(R u36 Z1819 36),Z2688,Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
