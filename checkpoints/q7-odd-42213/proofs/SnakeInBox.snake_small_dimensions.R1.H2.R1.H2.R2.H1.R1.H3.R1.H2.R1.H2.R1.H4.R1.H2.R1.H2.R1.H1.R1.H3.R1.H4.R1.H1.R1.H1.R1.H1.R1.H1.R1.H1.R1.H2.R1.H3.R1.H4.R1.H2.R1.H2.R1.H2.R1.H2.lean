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
private def s2755941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772450916) (lf 57349) (lf 57349)) (lf 4094042157) (lf 15906611405) (lf 8389615707)) (node (lf 1207006484530044932) (lf 12550824083) (lf 999917328870719638) (lf 3326231)) (node (lf 1543675913) (lf 106115557187765) (lf 15101321433) (lf 3228003)) (node (lf 99517413531813) (lf 6778626117) (lf 136904835899561) (lf 126455112319016))) (node (node (node (lf 1597587) (lf 139654620758136) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 16040714383) (lf 68727664902236)) (node (lf 927837190414786694) (lf 846777897163456660) (lf 9224371956933029675162) (lf 3162411)) (node (lf 990879889287708812) (lf 69823350956079) (lf 55531981545509) (lf 3219847)) (node (lf 10846892702916925472774) (lf 118211393151111) (lf 13429788191944845393964) (lf 138550545711156))) (node (node (lf 13221798021) (lf 35737416605737) (lf 15101206673) (lf 2089213)) (node (lf 3422740499) (lf 16711688377) (lf 1826911) (lf 3244349)) (node (lf 6509830161) (lf 17114325167) (lf 495453140528414790) (lf 11275624488)) (node (lf 468400752277372964) (lf 647245) (lf 16040911055) (lf 15033983072))) (node (node (lf 13355901063) (lf 11879686289) (lf 6174572564) (lf 1843393)) (node (lf 3556941829) (lf 16845873339) (lf 140202699612375) (lf 3293515)) (node (lf 811043) (lf 7121298999747529801888) (lf 57731273498665) (lf 1925155)) (node (lf 8560118009301034107016) (lf 1925339) (lf 811091) (lf 125358687682646)))) (node (node (node (node (lf 548871) (lf 15435915366) (lf 548871) (lf 548871)) (lf 7315365933) (lf 6376005711) (lf 17114833147)) (node (lf 11611021453) (lf 29140480991253) (lf 16644833497) (lf 3178789)) (node (lf 1476558856) (lf 16980091067) (lf 123709890961569) (lf 3195245)) (node (lf 125906229469349) (lf 112163408068740) (lf 893035) (lf 138549740404776))) (node (node (lf 2483101701) (lf 7449468967) (lf 5436465169) (lf 68726725247036)) (node (lf 44533509529617) (lf 12416508055) (lf 8389369947) (lf 3309867)) (node (lf 10403111055) (lf 1432213955031851054) (lf 486445941139456036) (lf 105562780467216)) (node (lf 127005338443943) (lf 1035941177349128326) (lf 16980484301) (lf 117660629778496))) (node (node (lf 4764803079) (lf 11215841098488869093392) (lf 745555) (lf 17114800353)) (node (lf 14161191059) (lf 136902151184553) (lf 69825498701911) (lf 3244351)) (node (lf 1319057) (lf 35738356260897) (lf 495452590436827174) (lf 12886237248)) (node (lf 97318121824421) (lf 876623) (lf 131407143362735) (lf 15436636262))) (node (node (lf 2751537159) (lf 12953460881) (lf 51682885648454) (lf 3195139)) (node (lf 1237015) (lf 9224227824150620029082) (lf 17114587351) (lf 3293521)) (node (lf 1859747) (lf 680003) (lf 8121032805) (lf 16644333688)) (node (lf 385059) (lf 6241787981) (lf 2056419) (lf 136353804124246)))) (node (node (node (node (lf 1106053) (lf 139653412798566) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 7449862223) (lf 17114816699)) (node (lf 13758734477) (lf 29140413874196) (lf 6376087635) (lf 3309861)) (node (lf 1269907) (lf 12953559213) (lf 1859683) (lf 3162479)) (node (lf 125905692565637) (lf 6912860231) (lf 1941739) (lf 13087703092))) (node (node (lf 4630814725) (lf 12819226791) (lf 6510223377) (lf 69827243663423)) (node (lf 7674566190327676371080) (lf 104465954128022) (lf 8389369933) (lf 3326257)) (node (lf 855771900466610318) (lf 12953575599) (lf 1062977070778040484) (lf 125353990062096)) (node (lf 11745419399) (lf 5436399625) (lf 139104127590573) (lf 12885778496))) (node (node (lf 4765048839) (lf 106114751783057) (lf 14698602707) (lf 2072825)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 12913153249393756520526) (lf 3350935)) (node (lf 15100813457) (lf 35738289143856) (lf 1071984270166999238) (lf 1597603)) (node (lf 101716168335497) (lf 1695949) (lf 1958065) (lf 1925315))) (node (node (lf 73733) (lf 3557187603) (lf 119311441748167) (lf 3293443)) (node (lf 1237139) (lf 68723570860085) (lf 53332690051105) (lf 3293533)) (node (lf 29139809902597) (lf 1728707) (lf 15638257893) (lf 17046986878)) (node (lf 10994736881380318609442) (lf 7315628109) (lf 1859763) (lf 126458870415456)))) (node (node (node (node (lf 1204359) (lf 16913358972) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 14966972615) (lf 68727732019293)) (node (lf 11745239183) (lf 846777897163571364) (lf 14832853203) (lf 3227943)) (node (lf 12684894363) (lf 16980091053) (lf 8634112179769926238370) (lf 3309935)) (node (lf 8412490009117514285188) (lf 56630687948871) (lf 1941613) (lf 126455917625396))) (node (node (lf 11074117765) (lf 16040583343) (lf 14027448465) (lf 69827176415294)) (node (lf 1204243) (lf 12953526453) (lf 15101305037) (lf 3277107)) (node (lf 999903581619536014) (lf 1564859) (lf 1892455) (lf 136349106503696)) (node (lf 1384489) (lf 57179973926980) (lf 69826438291503) (lf 139650862661696))) (node (node (lf 13355786375) (lf 97318390276241) (lf 6241689621) (lf 16980385985)) (node (lf 3556941843) (lf 3959840795) (lf 123710025162959) (lf 3162443)) (node (lf 1335331) (lf 35738154827808) (lf 1071983720075411622) (lf 15033720928)) (node (lf 8560118009301034123428) (lf 1695939) (lf 1071986469257216176) (lf 16913031292))) (node (node (lf 335881) (lf 12550840499) (lf 999917878962176198) (lf 3178765)) (node (lf 14429642887) (lf 68723570810925) (lf 53332622934048) (lf 3293535)) (node (lf 55528894275589) (lf 6778626117) (lf 15638257833) (lf 13087604776)) (node (lf 1925295) (lf 15906513101) (lf 16711884985) (lf 138553498501216))))) (node (node (node (node (node (lf 155653) (lf 136354743648356) (lf 155653) (lf 155653)) (lf 7315267629) (lf 8707854109071898083468) (lf 8389615675)) (node (lf 9731940485) (lf 1482805) (lf 136904298930391) (lf 3162395)) (node (lf 2214780937) (lf 12953559227) (lf 15101321425) (lf 3309923)) (node (lf 95119098552453) (lf 5167947781) (lf 16712016041) (lf 11275165736))) (node (node (node (lf 873787397950718084) (lf 139654889193596) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 8781650092566125265038) (lf 68727664902204)) (node (lf 1187857) (lf 12416606375) (lf 1810525) (lf 3195179)) (node (lf 990895282853200020) (lf 1432179870104240174) (lf 57731139018789) (lf 10939924496)) (node (lf 10847144907794593103878) (lf 127007486173319) (lf 16980484325) (lf 139650057355316))) (node (node (lf 1105927) (lf 26941055115281) (lf 1008921229322190992) (lf 17114833121)) (node (lf 5570224147) (lf 16711622825) (lf 53332690034775) (lf 3277117)) (node (lf 6510092321) (lf 2089151) (lf 495453140528414758) (lf 12080021539)) (node (lf 468396903785332744) (lf 630851) (lf 16040911023) (lf 15301640259))) (node (node (lf 13356032135) (lf 106114751733905) (lf 1761367) (lf 1144052860462039232)) (node (lf 12147925139) (lf 16845889723) (lf 14967070935) (lf 3342667)) (node (lf 1351843) (lf 1597507) (lf 8121032807) (lf 1335403)) (node (lf 385069) (lf 1053962173398220994) (lf 811059) (lf 126458199326806)))) (node (node (node (node (lf 286739) (lf 15772467302) (lf 286739) (lf 286739)) (lf 11879686309) (lf 7449747535) (lf 16980599003)) (node (lf 13758505101) (lf 33538661720085) (lf 1794139) (lf 3195173)) (node (lf 2147663880) (lf 106115557138605) (lf 15101305041) (lf 3244397)) (node (lf 125905424130181) (lf 125357547602052) (lf 909419) (lf 139649252048936))) (node (node (lf 4630585349) (lf 7449600047) (lf 53331750412305) (lf 1139548160517701820)) (node (lf 2951623176328392572936) (lf 12819259559) (lf 6510321741) (lf 3326251)) (node (lf 12819062927) (lf 1432213954964701230) (lf 468429893160960036) (lf 13087408144)) (node (lf 11342766215) (lf 5436399685) (lf 16980484269) (lf 123158187999296))) (node (node (lf 1543626759) (lf 11215908654132681342992) (lf 679955) (lf 2089185)) (node (lf 12013723795) (lf 1116998273120764072) (lf 69825498701903) (lf 3277119)) (node (lf 1581217) (lf 35738356162593) (lf 128108608413863) (lf 548899)) (node (lf 101716168335525) (lf 745539) (lf 140203773255855) (lf 876611))) (node (node (lf 73735) (lf 7084346957107568115856) (lf 51682885648406) (lf 3227907)) (node (lf 5838659603) (lf 1548349) (lf 17114587343) (lf 3342673)) (node (lf 1351717) (lf 811075) (lf 66527500738601) (lf 16912449571)) (node (lf 483375) (lf 7315529805) (lf 2056403) (lf 138552827412566)))) (node (node (node (node (lf 1204357) (lf 16643981419) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 7449731087) (lf 16846119099)) (node (lf 918828891648401540) (lf 32988905898004) (lf 8255168603) (lf 3326245)) (node (lf 1532059) (lf 12685058221) (lf 6913040483) (lf 3211631)) (node (lf 125906229436549) (lf 6912925767) (lf 1958123) (lf 117659824472116))) (node (node (lf 10000343173) (lf 11745419407) (lf 12396644407632502292496) (lf 69826438225983)) (node (lf 7674638256168252850316) (lf 101167016493206) (lf 12839492374438441861196) (lf 3162419)) (node (lf 999887088542466190) (lf 1581247) (lf 1044961022799544484) (lf 126453501706256)) (node (lf 15503581351) (lf 7047012361) (lf 130307497500845) (lf 15772155968))) (node (node (lf 2582715319200744800263) (lf 12953460911) (lf 14430134419) (lf 16980582593)) (node (lf 1220629) (lf 8254890043) (lf 12913288357932669026382) (lf 3211591)) (node (lf 15101075617) (lf 35738289143840) (lf 1071984270166999206) (lf 14362001443)) (node (lf 101716705222821) (lf 1679555) (lf 1941737) (lf 16643981379))) (node (node (lf 2751602697) (lf 3959840787) (lf 119311441649815) (lf 3318163)) (node (lf 14429642899) (lf 35738221977645) (lf 53332689952801) (lf 3342685)) (node (lf 55528894308389) (lf 1859779) (lf 136904835916005) (lf 98967321215016)) (node (lf 1433773) (lf 6241755149) (lf 1728691) (lf 15033262176)))) (node (node (node (node (lf 1335431) (lf 17046683755) (lf 1335431) (lf 1335431)) (lf 8707709976289488437388) (lf 16040714439) (lf 68727732019261)) (node (lf 13892722831) (lf 846777897163571348) (lf 14832853147) (lf 3260711)) (node (lf 10403094669) (lf 9298023808194401697964) (lf 1876069) (lf 3342703)) (node (lf 1368103) (lf 56630687883271) (lf 68726792429645) (lf 12080472116))) (node (node (lf 13221601413) (lf 1450033) (lf 15101206733) (lf 69826371108926)) (node (lf 1543675923) (lf 12416622761) (lf 16980386013) (lf 3309875)) (node (lf 999903581216882830) (lf 17114325179) (lf 61029808365639) (lf 138548129792016)) (node (lf 26940786663461) (lf 57179302821896) (lf 13503516619794991923246) (lf 14362001475))) (node (node (lf 11208351879) (lf 11879686313) (lf 6174687300) (lf 2040033)) (node (lf 3556941829) (lf 4501284810151336230938) (lf 15101321431) (lf 3195211)) (node (lf 303139) (lf 106115557171377) (lf 1908841) (lf 15301640227)) (node (lf 8560081976655523119240) (lf 1794255) (lf 1007715) (lf 17046683715))) (node (node (lf 92918464454791) (lf 12148170899) (lf 999917878962176150) (lf 3162391)) (node (lf 1761431) (lf 11658630518499585720364) (lf 53332622835744) (lf 3318163)) (node (lf 88253503491431971867082756) (lf 827461) (lf 136904835915945) (lf 117659019165736)) (node (lf 1053944579064430754) (lf 14832738501) (lf 136904768684216) (lf 139653010145376))))) (node (node (node (node (node (lf 155655) (lf 138553766936676) (lf 155655) (lf 155655)) (lf 4094009381) (lf 1695823) (lf 8523833435)) (node (lf 95117487743109) (lf 33538661834789) (lf 15034163414) (lf 3211553)) (node (lf 2214764553) (lf 12685107381) (lf 123709890961617) (lf 3342691)) (node (lf 125905692598437) (lf 6778560517) (lf 1117020816129425576) (lf 15771959336))) (node (node (lf 1089541) (lf 4228243495) (lf 1712209) (lf 68727664771132)) (node (lf 44532435656713) (lf 12819308711) (lf 6510321755) (lf 3244331)) (node (lf 990895282853200012) (lf 11732696719620923932718) (lf 59930162274341) (lf 92368640737296)) (node (lf 11745435815) (lf 127008023044231) (lf 15906676941) (lf 12885450816))) (node (node (lf 1543577607) (lf 35737416605713) (lf 1728595) (lf 17114833089)) (node (lf 10134659219) (lf 106115288703145) (lf 69825498701915) (lf 3326269)) (node (lf 53330676293649) (lf 1581121) (lf 468430992672604198) (lf 12080930868)) (node (lf 468400752277372936) (lf 745549) (lf 17114718383) (lf 15302418532))) (node (node (lf 7305658333200028598407) (lf 12953460905) (lf 52232641470535) (lf 3162371)) (node (lf 12147925125) (lf 12550824091) (lf 17114587355) (lf 3178833)) (node (lf 1368227) (lf 565315) (lf 66527500754985) (lf 1925283)) (node (lf 483373) (lf 1679437) (lf 679987) (lf 14362173526)))) (node (node (node (node (lf 548883) (lf 136354877866086) (lf 548883) (lf 548883)) (lf 12685025453) (lf 6375989319) (lf 16980598971)) (node (lf 11610988677) (lf 32988906012708) (lf 6376104027) (lf 3227941)) (node (lf 2147647496) (lf 12953559221) (lf 15101272273) (lf 3309933)) (node (lf 99517413499013) (lf 1630279) (lf 876643) (lf 105565196386356))) (node (node (lf 2483200005) (lf 11879702695) (lf 6510223437) (lf 2089087)) (node (lf 2951695233922430500872) (lf 12819161239) (lf 8389402717) (lf 3178801)) (node (lf 14966546575) (lf 12953575611) (lf 486445941139210276) (lf 117657408552976)) (node (lf 15503532199) (lf 7047012421) (lf 15906480301) (lf 125357211287616))) (node (node (lf 2617434119) (lf 106114751783081) (lf 6107619411) (lf 2089153)) (node (lf 14161207443) (lf 1531963) (lf 69825364451415) (lf 3309887)) (node (lf 1843361) (lf 35738221944865) (lf 127008828350631) (lf 1597475)) (node (lf 101716705222823) (lf 876635) (lf 9372022478413690945710) (lf 1925187))) (node (node (lf 2751537159) (lf 1466419) (lf 47834259308566) (lf 3252619)) (node (lf 5838659591) (lf 35738222026805) (lf 1843297) (lf 3178845)) (node (lf 29140078370853) (lf 1614019) (lf 7047258153) (lf 16912769148)) (node (lf 876591) (lf 6241755205) (lf 2056371) (lf 139652339056726)))) (node (node (node (node (lf 1335429) (lf 16644923512) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 14027448519) (lf 9372081034554964132026)) (node (lf 9731956871) (lf 103916265447589) (lf 4501428942933745877018) (lf 3162407)) (node (lf 1794203) (lf 139100905971885) (lf 106993846205060452603936802) (lf 3244399)) (node (lf 6641602578041397330052) (lf 5839052807) (lf 1925347) (lf 123157382692916))) (node (node (lf 11074084997) (lf 16040452263) (lf 15101206735) (lf 69827176546398)) (node (lf 7674638256168252850312) (lf 104465954029718) (lf 15101305051) (lf 3195187)) (node (lf 999903581619568790) (lf 17114341567) (lf 1062975421309026468) (lf 9664552976)) (node (lf 15503515783) (lf 5436383241) (lf 1957999) (lf 136352327729216))) (node (node (lf 10134560903) (lf 11879702673) (lf 981902380672499858) (lf 2072801)) (node (lf 3556941843) (lf 4228341811) (lf 12913288357382577635406) (lf 3227975)) (node (lf 12953329809) (lf 292768064666468384) (lf 1044962122311188646) (lf 14362632278)) (node (lf 101716168319113) (lf 1794253) (lf 1941681) (lf 16644595832))) (node (node (lf 139273) (lf 11289668610479358230546) (lf 118211661586583) (lf 3326211)) (node (lf 14429642899) (lf 68723839311925) (lf 53332555735073) (lf 3211615)) (node (lf 55528088969221) (lf 1613893) (lf 128108608659625) (lf 105564391079976)) (node (lf 1532077) (lf 14027432133) (lf 137454121795762) (lf 15772418144)))) (node (node (node (node (lf 1597575) (lf 17047576702) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 13893165199) (lf 68727731888189)) (node (lf 13892706439) (lf 828761849185206420) (lf 16846151899) (lf 3309863)) (node (lf 12684845197) (lf 1564735) (lf 59930162520133) (lf 3252619)) (node (lf 56628003282983) (lf 98531217821735768159698950) (lf 68726792429613) (lf 15772057652))) (node (node (lf 11074183301) (lf 35737416622121) (lf 123709085556881) (lf 572024230268092478)) (node (lf 3422724115) (lf 16711622837) (lf 16980353229) (lf 3326259)) (node (lf 1318945) (lf 17114325179) (lf 61029808365607) (lf 139647641436176)) (node (lf 22542605918217) (lf 57179973926920) (lf 13503584176538449985582) (lf 14362894422))) (node (node (lf 13355835527) (lf 106114751766673) (lf 6174687252) (lf 2040001)) (node (lf 172037) (lf 12819341499) (lf 15101321423) (lf 3244363)) (node (lf 319523) (lf 12953559217) (lf 66527500755045) (lf 15302156388)) (node (lf 8560118005452542083208) (lf 1925327) (lf 1007699) (lf 17047249022))) (node (node (lf 92918464454789) (lf 1532083) (lf 972895731106496662) (lf 3277079)) (node (lf 14429642887) (lf 11658900736126696767532) (lf 53332488618016) (lf 3342687)) (node (lf 88255274378863047984037892) (lf 565253) (lf 16712016101) (lf 123156577386536)) (node (lf 1417261) (lf 15906480325) (lf 2056315) (lf 126459138850916))))) (node (node (node (node (node (lf 286727) (lf 139653278580836) (lf 286727) (lf 286727)) (lf 7315234853) (lf 5436465223) (lf 8523833403)) (node (lf 112709673787525) (lf 33538661834773) (lf 16644776150) (lf 3326241)) (node (lf 2147663892) (lf 139100906021045) (lf 15101305049) (lf 3178861)) (node (lf 99517145063557) (lf 125907840311429) (lf 1925227) (lf 136350717116456))) (node (node (lf 1409359877) (lf 3154436111) (lf 6510223439) (lf 563017030879117372)) (node (lf 44533509398537) (lf 12819308695) (lf 68725987057755) (lf 3260715)) (node (lf 990895282853150860) (lf 1432213955031851066) (lf 486445941139456068) (lf 98965710602256)) (node (lf 96218610196615) (lf 963883583311200390) (lf 15906676909) (lf 13087801408))) (node (node (lf 2617319431) (lf 35737416572945) (lf 712787) (lf 2089209)) (node (lf 10403094675) (lf 136901614280873) (lf 53332690001999) (lf 3211583)) (node (lf 1297089473536073744) (lf 35738356260913) (lf 495453140528185382) (lf 12885426211)) (node (lf 468400752277356552) (lf 745551) (lf 140203773452463) (lf 15435874371))) (node (node (lf 1122313) (lf 11879653521) (lf 52232641372183) (lf 3187075)) (node (lf 98966046916740) (lf 16845856923) (lf 14967038159) (lf 3211601)) (node (lf 1466531) (lf 581699) (lf 7047274537) (lf 16643981347)) (node (lf 876589) (lf 5436448837) (lf 67076786634802) (lf 15772336214)))) (node (node (node (node (lf 9518817198302440767492) (lf 138553901154406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 7449731143) (lf 17114816731)) (node (lf 13758472325) (lf 32988906012692) (lf 8255152219) (lf 3260709)) (node (lf 155037179535378) (lf 139101174472885) (lf 8302034753247350751392) (lf 3342701)) (node (lf 125906229502117) (lf 5839118407) (lf 1007723) (lf 12080144436))) (node (node (lf 4630683653) (lf 12819243183) (lf 5436448785) (lf 69827243663455)) (node (lf 6493974569610265067656) (lf 104465954128038) (lf 68725987057741) (lf 3211569)) (node (lf 14966841487) (lf 12953575611) (lf 1062977070778040516) (lf 123154966773776)) (node (lf 127004935774343) (lf 4765294601) (lf 139104127590605) (lf 126456722931776))) (node (node (lf 4764917767) (lf 11879702697) (lf 5839151123) (lf 17114603713)) (node (lf 14161240211) (lf 4228358203) (lf 69825364418639) (lf 3326271)) (node (lf 12953329809) (lf 292768064666468384) (lf 131407143297191) (lf 1335363)) (node (lf 128104984289447) (lf 12175328519692063703106) (lf 1958125) (lf 1597547))) (node (node (lf 2751537157) (lf 3959857203) (lf 51682885550102) (lf 3260675)) (node (lf 1252047976952643590) (lf 68723839311931) (lf 53332690051153) (lf 3277149)) (node (lf 55528357437477) (lf 1630403) (lf 8121032745) (lf 17046683683)) (node (lf 876603) (lf 7315497029) (lf 1859795) (lf 125359358771296)))) (node (node (node (node (lf 1597573) (lf 16912449643) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 14966989007) (lf 2072701)) (node (lf 96216999387271) (lf 101716973625493) (lf 14967087323) (lf 3211559)) (node (lf 10805797013) (lf 16980091061) (lf 15504023779) (lf 3285391)) (node (lf 8412526040113757855906) (lf 6912794631) (lf 2056427) (lf 125356405981236))) (node (node (lf 13221568645) (lf 12819226767) (lf 123709085573265) (lf 69827176546366)) (node (lf 7674638256168252833928) (lf 104465551376534) (lf 16980353243) (lf 3227955)) (node (lf 999903581619568782) (lf 12953575599) (lf 1062977070777794724) (lf 15771762704)) (node (lf 8486285992611741450374) (lf 7046995977) (lf 69826438291535) (lf 138551351017536))) (node (node (lf 11208302727) (lf 106114751766697) (lf 6241804309) (lf 2072769)) (node (lf 172051) (lf 8254906427) (lf 15101321435) (lf 3293511)) (node (lf 15100813457) (lf 35738289045536) (lf 1071984270166769830) (lf 15033172003)) (node (lf 101716705222793) (lf 1925325) (lf 1908913) (lf 16912449603))) (node (node (lf 2751602697) (lf 1482931) (lf 122609976533143) (lf 3350935)) (node (lf 1237127) (lf 68723839311917) (lf 53332622934096) (lf 3277151)) (node (lf 55528894341157) (lf 630853) (lf 16712016103) (lf 11274838056)) (node (lf 1925293) (lf 14832771277) (lf 2039929) (lf 136354475212896)))) (node (node (node (node (lf 1335443) (lf 138555109113976) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 16040845519) (lf 68726792364093)) (node (lf 13892968591) (lf 846776247694688404) (lf 14698569883) (lf 3326247)) (node (lf 846764701211852940) (lf 69823350956091) (lf 59930162520101) (lf 3187075)) (node (lf 56627600613383) (lf 127008023109831) (lf 13429720636300764741676) (lf 136351522422836))) (node (node (lf 13221666949) (lf 26941189333009) (lf 14027432081) (lf 1148555359906676926)) (node (lf 1812127763) (lf 12953526441) (lf 1135030266232520908) (lf 3178813)) (node (lf 4362346513) (lf 1564847) (lf 61029808136231) (lf 11274616867)) (node (lf 26940786647049) (lf 57179973910536) (lf 17114718439) (lf 15033172035))) (node (node (lf 11208417415) (lf 12953460909) (lf 5503483924) (lf 16711950529)) (node (lf 434197) (lf 12685107355) (lf 17114603743) (lf 3260747)) (node (lf 417827) (lf 12953526449) (lf 7047274597) (lf 15436374118)) (node (lf 8560118009301034123400) (lf 1794243) (lf 1007667) (lf 123159664394326))) (node (node (lf 92368171745412) (lf 1466515) (lf 999917878962077846) (lf 3293463)) (node (lf 2214780949) (lf 11658900734477227950124) (lf 123710025212121) (lf 3162467)) (node (lf 88255274414894044026257412) (lf 6778560517) (lf 15638241449) (lf 125355600674856)) (node (lf 3288703013) (lf 13758931085) (lf 8523849851) (lf 15301697636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41a412c39308d1 0xc4c150482781be 0xac2414c0e5031a 0x61c150482b84ee) (w 0x17fc31c482d81ca 0x20c6223846a905f 0x20ce31085dd08b5 0xa3a41ac5dd0c71)) (q (w 0xe4c237483781be 0x20ee25784f89073 0x42a41ec5f10aa5 0x135c1f1483f80ea) (w 0x111c22e484189ba 0x444071811e9087 0x1a6e38b869a908b 0x211e3d085a30f2d))) (q (q (w 0x21263fc81530f6d 0xcbe197833703f5 0x1b6a19bc5130a81 0xd0c15a484b8e42) (w 0x213e2f0852a909b 0x1ee4428c3430561 0x215613b885090a7 0x6040c4880103f5)) (q (w 0x1834174485782c6 0x216e2ae87ee90b3 0x7ea42ec18103f5 0x19cc33f485f84ae) (w 0x1aa437d86e08ce7 0xaca33fc1f1079e 0x9ec14d48618356 0x7c433b86aa90c7)))) (q (q (q (w 0xccc0d582b48d57 0x219e2f1852a90cb 0x7ea340c6770d01 0x1f5401148698416) (w 0x6b42ab47d58ed2 0x21b618b829a90d7 0x7ea437c1a50569 0x111c22f433b8676)) (q (w 0x21ce302863890e3 0x117a43ac5f30565 0x1aa40f848778bca 0x21e620d85cc8d53) (w 0x21ee0b281670565 0x1ea2436c27710d9 0x16642ec487d8cba 0x22062ff862490ff))) (q (q (w 0x184c2fa488385ea 0x221e2ef8624910b 0x11a2444c5e5051d 0x212c389488b8992) (w 0x223e2dd888d879e 0x1a94448c71d0cd5 0xc540fd4893801e 0x224436e4307860e)) (q (w 0x188a448c3cf001e 0xb8c30a48958b32 0x225e13f85f50562 0x14a242ec85d0539) (w 0x9dc14e48998bb6 0x22761bd845a9137 0x128244fc4471115 0x7ea250c115096e))))) (q (q (q (q (w 0x14aa184c3090632 0x19dc33a48a182e6 0x19de13d80d08ceb 0xf3c33c871f0db1) (w 0x34c23048a38102 0x229e2cc8620914b 0x22a622d85e10a4d 0xa6c19c821103f5)) (q (w 0x22ae13b882b053a 0x17d2456c0e30045 0x38c43148af84fa 0x22c6071886c90c7) (w 0x7ea459c1730381 0x39443648b584fa 0x22e617a8624916f 0x22ee0b9856d0a55))) (q (q (w 0x1e3445ec14309f1 0x23061bd87ac917f 0x1172461c5a50a5d 0x12b445e48c581be) (w 0x184630881fa918f 0x42a464c4e308f5 0x15b40e148cb81d2 0x233e21284fc919b)) (q (w 0x3a468c5ff0c41 0x1172335c66d0cd6 0xdec230466d8bca 0xa4246ac7ad11a7) (w 0xccc158466d8cda 0x1e42b683ba91af 0x236e089813491b3 0x15b446ec37b0775)))) (q (q (q (w 0x23863cb88df80f2 0x176402083f50711 0x114444248e38a62 0x16940fd83e3110b) (w 0x14ba472c5910b4e 0x6cc15188e511c6 0x1040ca42a382ca 0x14c429782bd0416)) (q (w 0xa8e0b282a30baa 0x1dca2eac37b0f2d 0x12b445c838d11c2 0x238e355871a91c3) (w 0xdbc15182bd11c1 0x17fc2a6854f0a96 0x1882151c1ad073e 0x233c2ec48e187de))) (q (q (w 0xd5c11d88a711cf 0x23a62ff84ad0286 0x5940d988b50561 0x23b6453852e91d7) (w 0xdd4256854d0a96 0x20ac23985fa91df 0x23a418e88ef0baa 0x17fc2a7854b1172)) (q (w 0xaac47248e9895a 0x169c0b281b311d6 0xf5c44b42ab8b22 0x104011838907aa) (w 0xaac44bc52f0a62 0x17ec23984710557 0x152c031816506de 0x18b430b839f0a9a)))))) (q (q (q (q (q (w 0x23be020838a91cb 0x7ea473c4ad11cd 0x17d4415859705c6 0x65e105819704ee) (w 0x1182478c2770531 0x1e40e248f3895a 0x1e5c3b9856d11eb 0x83447888f301be)) (q (w 0xb8c2fa48f38476 0x7ec475827d11ef 0x1e7247cc1b302ca 0x165c2fa88b904ee) (w 0x239c0cb88f311f2 0x66c0b2847308e2 0x12b42a6854f0a96 0x65e0d981ad0286))) (q (q (w 0xa6c416827b0045 0x152c0cb85fa91e7 0x229c47288e90bfe 0x65e25685ff0546) (w 0x1182151c65d0f19 0x23a615188e581be 0x17ec2398471112d 0x17fc476489786de)) (q (w 0x12b447448ed895a 0x7c2474c8ed06ea 0x197446a48939126 0x23b625680df11ab) (w 0x15342a588e90546 0x63c47842a3832e 0x59415e889691d3 0xaf444d489780c6)))) (q (q (q (w 0x17fc25688a691f3 0x152c31682a3112e 0x225a453c6170a9a 0x17f431048978c8e) (w 0x114c13d85f511f7 0x5941b781930046 0x13f247ec59900c6 0xfc47c48ff8862)) (q (w 0x23f429983fd0712 0x225e30b836f112e 0x37c47ec5df051d 0x1dcc45cc8b905ea) (w 0x191c3dc49018eea 0x241625688b91207 0x2414483c6470f45 0x152c45388970cba))) (q (q (w 0x240a44bc4ad0a9a 0xa0c45c82a30cba 0x1a940f848a7895a 0x11742ee86208d4b) (w 0x24262ed8526920b 0x12b432388d3100d 0x243603c83ba9217 0xf3a46ac4ad11a9)) (q (w 0xc040fd46dd8dba 0x242c0cb88d48603 0x23643ba48d5912e 0x197446087ad071a) (w 0xc4c18281fa9217 0x6a416388f3121f 0xa8c32e87b31216 0x18c0b2836f032e))))) (q (q (q (q (w 0x65e46a80d3112e 0x2072151c7b3121d 0x2172485c90f0c8e 0x21762cb85ed05c2) (w 0x6a4163890b11e5 0x23ce031816506de 0x116c485c5dd0c49 0x201c46f878a9223)) (q (w 0x34c1c688f30c8e 0x229c46a8197120e 0xdec4724197912e 0x191c3288822912f) (w 0x2356033810c914f 0xa42479c5a30a61 0xf414d491390ee 0x245e108829a922b))) (q (q (w 0x86a48cc0df0521 0x9b414f491b8112 0x247e15e88f0923b 0x248603c80750e49) (w 0x14c2491c2bd1055 0x177c31c49258b62 0x24a6255845a924f 0x19963338665001d)) (q (w 0x1e84333c0df0219 0xaaa495c079057a 0x237c40242ab82ca 0x17ec23984710556) (w 0x50c0d687891256 0x152c031838d06de 0x229c316839f0a9a 0x11c632e87b68557)))) (q (q (q (w 0xccc1b042ab8556 0x65c32882aa8a9b 0xa6c01e88ac832f 0x9dc15e890f123e) (w 0x22b606685f48557 0xdbc155c1b30555 0x229a495c06302ca 0xd82496c38d1116)) (q (w 0x111c496492f85d6 0x210a496c1970fd6 0x3a4237493181be 0x24d61a1863e9267) (w 0x22e443e49378982 0x18462cb86109273 0x191c40e82ab0f45 0x222c031816506de))) (q (q (w 0x2462155c447071a 0xaaa49dc15b02be 0x24e2155c4ad1262 0x24e60cb82ab095a) (w 0x24e43c987e71255 0x65e0cb892d0556 0xf8a155c4850bf5 0x34c083492b822a)) (q (w 0x19440cb492d81d2 0x24e6223846c832f 0x238a1d3c36f074d 0x18e411585bb063e) (w 0x13b424248e38c6a 0x23360b988cc927b 0x13e249fc0790215 0x36c08649418992))))))) (q (q (q (q (q (q (w 0x225617a88949287 0xa3a4a2c0890165 0xbd41474887910e 0x1a0e38f8682928f) (w 0x13ea4a4c2610165 0x1e4086494b8862 0x253e03c88cc929b 0x25463bd84c90f15)) (q (w 0x18924a9c1ad0ee9 0xb942fa4955895a 0x91c1ac42e585ce 0xf3c42586f485cf) (w 0xc6a26ac4d51097 0x8cc05042df85be 0xc0618583008637 0x24aa185c5990c51))) (q (q (w 0x210409c8135083a 0xff4298484186de 0x196c3fd492b8a66 0x2566323819712af) (w 0x49a4adc0990169 0x245448f495d8112 0x114c23e491584ee 0x2064180495f81ea)) (q (w 0xc440fd4961861e 0xdd429a43038606 0x2596460845e92c7 0xaca429c0e910a5) (w 0x19fa4b3c06100c6 0x15124b4c5b70b72 0x145c2a9496b8bc2 0xac411881b692db)))) (q (q (q (w 0x116a4b7c5f310ea 0xc7441749718756 0x66c07482b292e7 0x25de0d982ae92eb) (w 0xaba4bcc11305d1 0xd41504335866a 0xe4c236497b8066 0x21a6117886892fb)) (q (w 0x3a4bfc5f10539 0x15c42aa46758cea 0x83c29a49818a2e 0x260e0da82b2841f) (w 0x2d24c2c0990271 0xd0419d4987812a 0x26260c9829c8677 0xaca11ac235055d))) (q (q (w 0x262e13b882b0462 0x150a4c6c60d03f6 0x245c14e498f8a26 0x26462d18534922f) (w 0x17d24c9c6550f6d 0x8cc09c499585c2 0x2da4cbc33f056a 0xe409349998882)) (q (w 0x267628985449337 0x17f4315499f8726 0x22ae4c588aa9343 0x268e02b805b015d) (w 0x24e24d2c0c90be9 0x145c2a849a78726 0x26ae19982b49353 0x14d24d6c5ff0c6d))))) (q (q (q (q (w 0xdec40249af8bd2 0xe410981989363 0xc6e02d831a9367 0x18524d9c1631365) (w 0x164c2e646158b2e 0xea61b783a88b9b 0x115228cc3730a31 0xdb41c4445586e2)) (q (w 0xe2e1b6838a8713 0x6620dbc165036d 0x58c0ca419982c6 0x21e62c98878832b) (w 0x21a2477c36d11dd 0x16242d0486982c6 0x167e2c4859e8b43 0x68a0d0c15d0341))) (q (q (w 0x57c13a41a382ba 0x9d61b3839c82bf 0x16f20bdc15b02f5 0x162c2dd439d8b16) (w 0x14562c685148b77 0x5fa0bec15b02f9 0x3dc432417f82b6 0xa8e3a482a28b7b)) (q (w 0x267a432c2bd1229 0x53442049158abe 0x25a62c589689083 0x3a338c671001d) (w 0x19bc00746698cd2 0x19be35081f0801f 0x7c2350c6a303e1 0x1adc0af41f18d4e)))) (q (q (q (w 0x1a9e35c815e8d47 0x57a35ac6b502bd 0x1acc0af46b78d76 0x57e35e815e8d67) (w 0xf3a35cc6d9079d 0x1b7c1e746bb8db6 0x1b6637083ce8d7b 0x14521e7c6e3079d)) (q (w 0x1c1428a46db8e02 0x1b8638185148dbf 0x19ea28ac6ff0a29 0x1c7c34a467b8e3e) (w 0x1b8e38f87108d2b 0x1aca337c71f0cdd 0x1c7c35c46b38e3e 0x145638f85148d73))) (q (q (w 0x1c22345c7210d15 0x1c8433446ff8e42 0x1a8639086a08cd3 0x1aea35ac7210d69) (w 0x1c7434646bb8e42 0x1a6638e86988d1b 0x1a8a36ac71d0da9 0x1c7436d46a38e3a)) (q (w 0x1a3e38b868e8db7 0x7c2007c717001d 0x1c5c35e41f18e2e 0x1b5e37d86d68d7b) (w 0x1bc2374c6fb0dd1 0x1bec37c46f18df6 0x19c637d86708df3 0x1b3a36cc6fb0db1)))))) (q (q (q (q (q (w 0x1b4434946cf8da2 0x1a7e368869e8d27 0x1a1a362c6d10d89 0x1b4435846878da2) (w 0x57e368815e8d63 0x8a368c7d10045 0xdc401143d987b2 0xdb61b6802286e3)) (q (w 0x8a37dc74d0045 0xd8c01147018f9e 0xdbe1b7802286c7 0x8a1b9c3730045) (w 0xf7c01143d387a6 0x1c0e3bc802287bf 0x8a382c7c50045 0x1f6401147098f4e))) (q (q (w 0x1c5e3ee80228e23 0x8a38ec7bd0045 0x1f04011471f8f92 0x1d363c880228e43) (w 0xf8a011c72b0045 0x1d441f140218042 0x5e00b83e28e57 0x1caa00ec01d07c5)) (q (w 0x1d9436843e38eca 0x14660b485188da3 0x1c0237dc1590df5 0x1d3c1b147018ec6) (w 0xdce0b4837286c7 0x1b7a2dec2bf0b79 0x58437046df82c2 0x14560b085148dc3)))) (q (q (q (w 0x1c0a36dc1610db5 0x1d7438247038e82 0x1c263a487088e0b 0x1c5a388c76d0e21) (w 0x1d5438e47178ee2 0x1c7e3af871e8e3b 0x1d32390c7590e41 0x1c8c011472b8e8a)) (q (w 0x1c8e47582b48047 0x1d3631485990a69 0x5cc3a8c8670519 0x9c413788928ecb) (w 0xa4c14781710ef3 0x7401087d48f23 0x15523d3c815002e 0xfbc33f47bd835a))) (q (q (w 0x14a429585890406 0x1f161c987988f83 0x11bc22783950cd5 0xdec40347c988d6) (w 0x1f460c3829c8f9f 0x15a440347d984ee 0x21d40d583708fbb 0x267e2b4879691d7)) (q (w 0x20f24dac5691009 0x154a4dbc5bf0af2 0x26ee2df89b9835a 0x26f607e89a30565) (w 0x49a4dfc03d0531 0x112444849b39366 0x5ac29549c18896 0x116c06985e10542))))) (q (q (q (q (w 0x21dc14749c388c2 0x6740cf8892938b 0x271e0cd81c09127 0x9440fd49c982d6) (w 0x1314439425184ba 0x18c631885e684bb 0x25e205fc0bf021d 0x56c0e0410f84f2)) (q (w 0x1144250487382ba 0x342250c60b09c6 0x44413d845301e6 0x3c33e40d181c6) (w 0x35c026827b81de 0x43408581c501ba 0x3ec46b460b90e6 0x179a439c2770572))) (q (q (w 0x34c22f48d78a3a 0x153609e854c9397 0x13e24e6c4a508b5 0x41a4e7c4a5098a) (w 0xca24e8c1c112ea 0x179a193c32703d6 0xae447843298a42 0x27560b5829e93a7)) (q (w 0x276613b89d781a6 0xdac3e1845f0a56 0x1b0a4edc36906ca 0x6624eec2ff03e2) (w 0x34c4e849df8416 0xae4478829b02d6 0x52439449d184ee 0x139c27187a693c3)))) (q (q (q (w 0x279604180b693c7 0x1e44f3c37b077d 0x27ae251845c93d3 0x2ba4f6c2b906c1) (w 0xac24f7c0950112 0x21cc3d649f18572 0x153615c854c93e7 0x2da4fac33313d9)) (q (w 0x14a43ad4087810e 0x13f24fbc15b02c2 0x188c40b49f9895a 0xbea4fdc5890b1e) (w 0x63410d49fd8d7e 0x28062c7862093ff 0x280e312860109a9 0x135435482cf0c6d))) (q (q (w 0x180c3124a058db2 0x3cc07c87d4940f 0x88411186369413 0xda41b2845a9417) (w 0x884111863a941b 0x163c2c58636941f 0x284e0a589f49423 0x275250ac0d30219)) (q (w 0x9dc14f49d584ee 0x286602681c2942f 0x1aba50dc0690216 0x287612585a10dfe) (w 0x11f250fc20307d6 0x116c1c6844501f6 0x122443988c111b2 0x1682510c14309da)))))))) (q (q (q (q (q (q (q (w 0xfac511c6b90e0e 0x2272512c5890406 0x28345128a278892 0x289627e84f90812) (w 0x2894514c37b1151 0x16245114a219442 0x28961c683bc9447 0x70a515c2031445)) (q (w 0x19bc3564a2d82d6 0xbc2964a2f8496 0x28ce35c86e49463 0xa6a51ac2030b41) (w 0x43251bc2770572 0x5ac48e4a39805e 0x1a041e7491d8bce 0x286c29480ef0b1a))) (q (q (w 0x28ee2c685288d03 0xb5451ec6a30d49 0x29062dd8636947f 0x166c12586b1079d) (w 0x188450582010b12 0x17fc44084c50996 0xccc18689ec9487 0x291627989e893db)) (q (w 0xdac51782d10bcd 0x8041b4874b0f96 0x17fc4408a431416 0x28062c48a009487) (w 0x42c003800b01dd 0x290c17780790cfe 0x19f444082011416 0x13f42048a010d7a)))) (q (q (q (w 0x17fc310859b098a 0x147c2a285ba8017 0x286c026804f140a 0x42c06b80ef000e) (w 0x282c0058073021a 0x1af433e88810402 0x131450686d90e32 0x10242ff86210b36)) (q (w 0x179a003ca0109fa 0x70a005c5bb0a26 0x18a20aec15d02b6 0x28162ce867d8402) (w 0x10245008a2709a9 0x22a2513ca0d09fa 0x289c521c59b0702 0x291e03c815c944f))) (q (q (w 0x1882524c2ef140d 0x292e2cd83e71212 0x289a526c51f0bcd 0x1e5108a45000e) (w 0xb3c51788730e8d 0x289e440882f141e 0x11ea522c4e90f71 0x116c27480fb088a)) (q (w 0x27b41bd87b90912 0x8ec0a1813d09da 0x13e40a18141144e 0x28845008a05000e) (w 0x27b60278544800f 0x2816111821f131d 0x288603780dd0219 0xa82513c5130a51))))) (q (q (q (q (w 0x293e15c887b12c2 0x1034528c4110a81 0x28e60378a3894a7 0x27b252ac30f146d) (w 0x287c4fb49ed809a 0x144c29341e983d2 0x296603c81c294af 0x5d45184a5b8346)) (q (w 0x1ecc183829e9463 0x9dc52787b70e92 0xae418788f0949f 0x297e40b87b114bb) (w 0x43407480d3149d 0x12ac35d4a4f8216 0x293c10e824b0d5e 0x5ac0ff81bf14be))) (q (q (w 0x7941f88a2294c3 0x14b2531c7c10a52 0x19aa532c3ed07e2 0x18da533c6dd01ae) (w 0x92c2dd81e50646 0x1b2c35887191416 0x1af41e786d90bb6 0x28ac51385290b1a)) (q (w 0x12342788a6114ca 0x195c3d246b18996 0xfcc4514a618fae 0x297c13d804b0156) (w 0x12e05d816b02ea 0x12c5328a2b0d01 0x42c086815d0176 0x132c35880730486)))) (q (q (q (w 0x12e27884ef091a 0x103c02980d70cc9 0x179c28985bb0826 0x14e371810908ae) (w 0x6c44d1808903f5 0x34450b80e50e12 0x1edc3d98729062e 0x20ac15b82b902ca)) (q (w 0xc7416a805301d2 0xb3430386390c6a 0x297c1258a2f0d5a 0x7fc0df81bb02ea) (w 0x9dc11d816b02b6 0x80c50e4053941e 0xfce07d82b68157 0x66c52c441384ee))) (q (q (w 0x176c31c831d0826 0x14c53280ab0a52 0x14e507813d0282 0x18d451f840b0015) (w 0x2ec37184570c72 0x42c08686ad0c0e 0x6fc52f824b145e 0x283c141816b03fe)) (q (w 0x1c6c34f8a5a8017 0x176c31a840b0b76 0x2c50d8a270a52 0x13ec5078a1f03d2) (w 0x2ae18b8a168017 0x293c4c582b90f6e 0x434069810b01d2 0x176c53141e980e6)))))) (q (q (q (q (q (w 0xadc18e825d0c72 0x7a40b581c30336 0x10ac085815d01d2 0x14c27d800b00e6) (w 0x1c13b804b141e 0x19ec077400b94c2 0xfc4515404b8e0e 0x9ec02783bc80a7)) (q (w 0x5d4085810d0176 0x5762778143037e 0x1aec18f87131481 0x289c2ed858d0cfe) (w 0x27dc0ae8a650a52 0x1c24684cb00a6 0x5760058241047a 0x162451a86ab0e1d))) (q (q (w 0x163c2c5863483d3 0x1294213867e8497 0x285c1758353063e 0x56c0df810d01a6) (w 0xfa4120823d02d6 0x104e125814309f6 0x7a4029831f04b9 0x289c2ed88e280a7)) (q (w 0x14e12580530a52 0xc7c2ed81e90a51 0x14c205863b0c6a 0x13ec2098a4707d2) (w 0x8f40a1800702ba 0x18e2029c00b0482 0x42a0aec31f0c0e 0x149c0df8a350096)))) (q (q (q (w 0xd941b583c30a56 0x50c0298009001a 0x195c3dc400b8016 0x1934411404b8c82) (w 0xa82025c04b0f6e 0xf0e15c8053861a 0x12a209c3f10a4d 0xc5c14f442b8016)) (q (w 0x1a0628989ec8cf7 0x9ec027845911b1 0x42c08681750176 0x10ac0038143037e) (w 0x28d451381a28d63 0x19d4334870f0d2e 0x1b8e0e1810d0176 0x1b8a451c2eb06a5))) (q (q (w 0x24fc5328a1b00f2 0x68a371c143047a 0x28d428987070d2a 0x28e40e1852d0a56) (w 0x286c53286e300de 0x8f40a180070d62 0x19043b7442b8856 0x19043ed46958ed6)) (q (w 0x2c34a842b0fae 0x10ae03c83bc8017 0x18d234ac59d0a59 0x1ac626584fb0816) (w 0x188a371c5891475 0xd4a4fbc59d0402 0x18645264a1d863e 0x24264848622943f))))) (q (q (q (q (w 0xdb24f8c27713e1 0x187c2964a2b8082 0x28ee21883be9473 0x22662ce889913ed) (w 0x1e00384ad0015 0x1a450d89d70219 0x9ec06b894c8017 0x24fc51087c30eb6)) (q (w 0x9dc40283170016 0x115e22b85e693af 0x275c0a186570f59 0x275e00384ad100a) (w 0x27de06b80c308b9 0x19c4346817f1435 0x2a50dc6a90d4a 0x2924402827b062e))) (q (q (w 0x1ffc14189f71436 0x50c51087c30eb6 0x90411e893f04ee 0x1c124fbc9f30286) (w 0x286e00b8021003a 0x1e00389d713ed 0x18fa33ec2030cf9 0x1e430549d78b7e)) (q (w 0x1c1ac82eb13b6 0x27de0cd81c493b7 0x2586187876d12c1 0x1e408689d9038d) (w 0x1c3db831713b3 0xc344e84a41895a 0x27464ed80071482 0x18e24d9c9b3142d)))) (q (q (q (w 0x13d44f449db863a 0x58c51549d193a2 0xf9c1f588a89457 0x162402689c09483) (w 0x42c0e28a0d08b6 0xefc52084271152 0x71c0ad810d01ba 0x2744003807906f6)) (q (w 0x109c0288890949b 0xeec224844b1482 0x1e40e2845b13d2 0x1e40e3817506f6) (w 0x50c3d287470f62 0x296e134873c949f 0x1c5268873149d 0x163429349d193a2))) (q (q (w 0x181c31b4a4d8b12 0x26c21c80b2949f 0xd6417589d894bf 0x27443d680070286) (w 0xf9c1f58832800f 0x1b64386859e93b3 0x16ea531c20914c3 0x16ac10d4a698e36)) (q (w 0xd144f94a6b8112 0x25e2003c9d1000e 0x15bc00349d18c1a 0x27ce3008624800f) (w 0xdec1dd804f04f5 0x42c08680bb1442 0x1eec3a9856b00f2 0x2872536c0070fc2))))))) (q (q (q (q (q (q (w 0x9043544a1d85de 0xc8433f4a6f847a 0x29c61ac835705ee 0x154a539c32106ad) (w 0x1c7253ac5c30366 0x1f9c0108017003a 0x9a4186854c94ef 0x50c3d481410e5a)) (q (w 0xcaa003c00714da 0x9844ff454d8d96 0x1e9c0fd80830b5a 0x26404d81130faa) (w 0x122c09c8135012a 0x34407d83430292 0x2054409876909aa 0x130441087e90fa6))) (q (q (w 0x10c439c84fd0812 0x122e00384fd085a 0x1f4c409842d1405 0x122c27e840905d6) (w 0x13f2245c4f9000e 0x90433f89ff885a 0x1f4c4098767047a 0x280e26284cb1492)) (q (w 0x280c27e842d14e1 0x204c3b384cb098a 0x47a501ca490fa6 0x280c27c4a6d81ca) (w 0x1c3da84ad0916 0x280e03c83be8917 0x27a2538c5e90c7d 0x13bc40189e98ada)))) (q (q (q (w 0x11ec222845a94f3 0x29f62448a7b86f6 0x13b426080fb14f2 0x29e600387e91006) (w 0x299a53fc19b0385 0x109c005810d1442 0x12ac25284fb062e 0x207c3e988130ece)) (q (w 0x9dc03c88030ada 0x2a060ae867e8017 0x13e2541c44908b5 0x1c2458a790016) (w 0x122e19c81fa8017 0xeea53cc60d0c55 0x144c2954a8586fe 0x2c43987e8950f))) (q (q (w 0xfac310400b800e 0x2a2e1c6847e9513 0x2ca546c0830165 0x126c09484bf07ee) (w 0x394041811f024e 0x185c2568a7d1412 0x29f6186880309da 0x9a453e8657103d)) (q (w 0x4b4536807e94fb 0x10fc05980b7012a 0x6e453e89e30116 0x1ed439c8269061a) (w 0x2c09e81430282 0x22aa003c0070fd2 0xa6a005c0fb142a 0x278e08680d31146))))) (q (q (q (q (w 0x278a50ac5c30aad 0x248c18e8277057a 0xdd41dd49e381f6 0x1a560b7869494db) (w 0x10b434a89cf0cfd 0x1a562b683bf084e 0x292434a823d0c15 0x278a305c56d095a)) (q (w 0x2a34ac00700f2 0x1a543a487b3057a 0x1b62005c00700f2 0x1b7234ac4cb098a) (w 0x13ea4f1c4cb098a 0x11244e64a7d884e 0x27fe25589fe939b 0x13e2547c1bb0a55))) (q (q (w 0x3ec4284a91895a 0x2a5620d863e9527 0x7ea005c8730015 0xa62129c25f04a6) (w 0x155254bc16702c6 0x244254cc4810bde 0x15b44e1c9c305d6 0x19443db82bd095a)) (q (w 0x50c3d688c10286 0x2e00580070cba 0x2ca54dc2690e6d 0x165428c4a9d84aa) (w 0x11d443d896e8a33 0x26fe4df829a88eb 0x18d254fc45306e1 0x9dc5494aa18bfe)))) (q (q (q (w 0xaf446588509547 0x1ea403c814304ee 0x2ca552c0070016 0x25da553c2550132) (w 0xdec3054977867e 0x1eec3a980790286 0x1fb43f087a90fca 0x1faa305c00b154a)) (q (w 0x1c30587538ca2 0x1e003865d0016 0x13ea005c0751475 0x5ea305c3b9081a) (w 0x109c3054a3b8d26 0x2a96035810a8c17 0xd5a554c2f706b1 0x166c2934aab940a))) (q (q (w 0x1ac13a4aad86f2 0xe441dc4aaf8772 0x2abe55783be9563 0x20ca559ca5309f5) (w 0x1502419c59b0702 0x2acc55ac40b080e 0x2ade1ce898e9567 0xd624c3c07b130d)) (q (w 0x24b44154245848a 0x2ae62708478925b 0x26ea55dc20702f5 0x37423049bb8af2) (w 0x16d42a14abd870a 0x18942fe85db0c7e 0x15444ac8552957f 0xbd431149598c5a)))))) (q (q (q (q (q (w 0x106423b83a69583 0x5044a5447780c2 0x4cc11b80a09297 0x2861ed84d7026a) (w 0x14da11bc4c10c71 0x5c3814ac38b4a 0x2b1e2cc8526958b 0x1e22564c1970565)) (q (w 0x10641d44acb895a 0x114c566c47d08f6 0x2b462b18780959f 0x14ca569c6570ee9) (w 0xc441b0497f92fe 0x25ae4b588248623 0xc7407482b50336 0xe4c2b1882f1072))) (q (q (w 0x169c0c785309073 0x15440cb855295ab 0x2b5e28b8530832f 0x14ba56cc4471049) (w 0x2ba56dc5730a2e 0x8d256ec099045a 0x38c38142358472 0x2b860cd891495bf)) (q (w 0xad2571c05f036d 0x145c0cb4ae58336 0x3b433a4ae78ae6 0x1b741e787c901d6) (w 0x2bae34686dc95d3 0xdec2954aed82f6 0x2bc6289855f15df 0x53e0a7825106c1)))) (q (q (q (w 0x2622474c31311d1 0x39456f4af381ca 0x2bd626184f895bf 0x19f41ac4af7894e) (w 0xe0c2304af985ee 0xe0e35d86690962 0x2bee246849108b9 0xd9c438810108d9)) (q (w 0x1efa57ec36506d2 0xda422d84ad0cc2 0x117a57fc7d706ca 0xd941b48b0181be) (w 0x2bfe32b8afe9607 0x179a582c5170be9 0x12b45064b078bfe 0x2c2e0c9829e9613))) (q (q (w 0x222a04fc09f0271 0x11b2586c36906ce 0xeea587c36906ce 0xd941b38b118ade) (w 0x2c5610a81949627 0x2c5e0c482c50541 0x1ddc58cc0791625 0x27e26e809e9637)) (q (w 0x11f258ec0750219 0x1efa58fc47b0832 0x91c1ab4b0d961a 0x11e4030847a9643) (w 0x3e41d0847e9647 0x2c9e1c48532964b 0x26024acc5bf12b1 0x2c5a594c3a5035e))))) (q (q (q (q (w 0x1cc0864b17861a 0x2cb628b85329657 0x2cbe1b283670775 0x2c1e1b58369160d) (w 0x22e2591c4511645 0x22c05b4b31895a 0x14da59ac43f1667 0x12b422d4b3782d6)) (q (w 0xd942ae85269673 0x11444644b3b86d6 0x2cf6228847a9193 0x2c562998b150a5d) (w 0xe7259fc5a70a6d 0x276c15a4b418452 0x2d0e0d682b293b7 0x17625a2c4a30c55))) (q (q (w 0x84c0ca4b4787ea 0x1740a681389693 0x2d36374869c9697 0x76a5a7c5a70a61) (w 0x2d460d6823b0af2 0x28f24dbc9b7056d 0x1d2c51f835305a2 0xada3a5c00d0f96)) (q (w 0xaec14d4a3d8686 0xaec0c4889a947f 0x34c58dcb1b16a7 0x1e3c1b4836508be) (w 0x4141dd4b559606 0x2ac3eb8a1f0e96 0x1504103816b0452 0x15744ce8b3b0a56)))) (q (q (q (w 0xdac1b38b550f86 0x34c5068b030f1e 0x1d2e1b4836508be 0x19c0828b5106b1) (w 0x187c58c8b2f0eee 0x149c0b580ab0fae 0x2c0c3c7836b0a56 0xd9422f80d3141a)) (q (w 0x15a43a587c706d2 0x1d2c58d87c28e97 0x2c0c3c7845f01a6 0x1e923a5c36506d2) (w 0xd4a3a5c74b15fe 0xcf40874b1b85ea 0x11ec1d28a9e821f 0x22c090433d88fe))) (q (q (w 0x93442f4a9f8972 0xfc424683ce849b 0x2d462df855690bf 0x6825aac0410329) (w 0x2d5e2a085450452 0x13ea5acc5170f79 0x29e25adc3bd0206 0x19d253cc1fb0612)) (q (w 0x24425aec0d901c2 0x1de41474b5f895a 0x2ae62288ab88ef3 0x2d625b0c2f90c49) (w 0x81c3144b598aea 0x20c25b1c2f9051a 0x25cc4914b658992 0x19443b58b6501d2))))))))) (q (q (q (q (q (q (q (q (w 0x31437d476b8992 0x1a5b2c8650536 0x3dc37d476b8ed6 0x146417189a496cf) (w 0x6ac0d681fb0df6 0x9dc3b081590302 0x2da607286fa934b 0x1cfa5b5c0c501ee)) (q (w 0x50c49f4b6d948e 0x2dbe074865b0eae 0x9dc157831d06a5 0x22b25b8c2eb057a) (w 0x6b437d885d0a32 0x61c5b8805f034a 0x5645b7873f16a6 0xa6c32d87570286))) (q (q (w 0x9dc15e8b6b11f2 0x1bec18687468df7 0xaf413b805f16ca 0x217419982ae90bb) (w 0x1bec3a382bd04ee 0x1d840ac890e8df7 0x1bec15e898b0e8f 0x22b60c489a490bb)) (q (w 0x1d840ac818f0915 0x262c13b885d0532 0x56637d8923057a 0x191c3ab876b0edd) (w 0x22b439f81590cb6 0xa6c43282990566 0xaf44c5827710ba 0x1cfa0acc6fb1246)))) (q (q (q (w 0x122e2ad8a470afe 0x56c2458aef0eb5 0x21820adc55b02c2 0x3ec159416181fa) (w 0x6ac0718b688917 0x1bee15d82770566 0x1d5e0c3803303b9 0xaec0ad82ad16ce)) (q (w 0x17c5b4415b818a 0x1bec062815b055e 0xad20adc2bb04ee 0x1bee0d282ad867e) (w 0xcfc15a80f116cd 0xa740c38747034a 0x56c15d82770536 0x1d1e0d9896c82b7))) (q (q (w 0x116a3adc0fb0901 0x15bc39f4761968a 0x5660ac876702b6 0x5660ac815b16d9) (w 0xee20adc18f1249 0xff41c4473f87de 0x18fc2f584808ecf 0x1dbe2f5847a8ed7)) (q (w 0x21762ff84c90c69 0x188a430c4ad1085 0x15a44e148ad8b3e 0x6a450a496d86f6) (w 0x269620d83a68353 0x14da50ac7bd0aa6 0xb0c2fd4a478316 0x56449d874296cb))))) (q (q (q (q (w 0x1d0e256845c82b3 0x22f249dc6050bcd 0xcfc09c48bd8992 0x222a04bc09716cf) (w 0x2da635884070bba 0x25625b5c14306b1 0x12b444349598aee 0x2dbe020838896db)) (q (w 0x1b6a370c36b0dc1 0xdac36f46db86d6 0x14561b585148dbf 0x26725b8c2bb0fb1) (w 0x15744c7499d8aba 0x2dd62ae868096e7 0x217a54fc157153d 0x15e40d4485f8b12))) (q (q (w 0x289e2ae8a268353 0x2b3a419c4b11065 0x4fc5904acf8032 0x22660ff889896ef) (w 0x2902521c4b11485 0xfa45254a4187d2 0x276625889d89497 0x2de625284ab079d)) (q (w 0x28ba450c5131141 0x2dee0ac82f105f2 0xa42568c56f15a1 0x111c44e4b7d82f2) (w 0x67c03481c296ff 0x146628c85f49703 0x2de25c1c0790211 0x56444e845f16ba)))) (q (q (q (w 0x113c075846c970b 0xe4c2a0444f8726 0x286a5c4c513170f 0x11c0d04a1b9002) (w 0x3ac1cc88909717 0x22460ac883108d2 0x2e3635d86f509a5 0x116a5c7c7db1036)) (q (w 0x5fa5c8c4b111c2 0x81c2d04b9383fe 0x16862f0852b0a4e 0x7400b80210045) (w 0x12ec3154b958e6e 0xafc0d68334972f 0x28fe13b8a3e866b 0x9125ccc2f70c49))) (q (q (w 0x18c23f4245827e 0x133431a405f80be 0x27ac2874b9b8c0a 0x1334267867e93d7) (w 0x15a41dc4b9d82b2 0x2e861378836973f 0x10de21e8437002d 0x2e8e27d83e909f1)) (q (w 0x25a2471c15911c5 0x5643c8496982b2 0x224e0ac88928f23 0x19923e0c1590f81) (w 0x564007466582b2 0x19a60ac8668801f 0x19d24e0c1591381 0x564335467582b2)))))) (q (q (q (q (q (w 0x19c60ac86708cd7 0x1aaa354c1590d51 0x56435246ab82b2 0x19be0ac866e8d4b) (w 0x7c2350c1590d41 0x5643e441f182b2 0x9ee0ac827a8f93 0x19fa540c1591501)) (q (w 0x564537467f82b2 0x28be0ac8a2e94df 0x299a4eec15913b9 0x5640f44a6782b2) (w 0xe0e0ac838283d3 0x1de2574c15915d1 0x5645ae477982b2 0x2d762c08b6482b3))) (q (q (w 0x1aa25d2c0e908d5 0x15d42a94ba78ce2 0x17625d4c517035a 0x6940fd45cd8b9a) (w 0x2eae2f6860d0566 0x2eb610a820b0bb1 0x2ebe35286990341 0x2ec626184a509f1)) (q (w 0x8400b801d0e41 0x19d41e74bb38fea 0x109c1c783b8976b 0x114c07a847a976f) (w 0x2eee0b982909773 0x2ef60ef803503b1 0x86610c8217024d 0x11a25dfc1910a6d)))) (q (q (q (w 0x15325e0c4cf071e 0xaec478454d83e2 0x131c26186dc9787 0x2f1e11185ba978b) (w 0xad415881a51169 0xcec31f48b58586 0x2f2e1bb8bb49793 0x22ee14885e31175)) (q (w 0x14c25e6c2650f09 0x16441eb852f16de 0x15bc5e64b6f8b2a 0x2f4602c83a6979f) (w 0x71a5e9c5371001 0x15c42a94bd580ee 0x2f660b981c697af 0x2f3250dc1731435))) (q (q (w 0x1cc54d4bcd8aca 0x2f6e2be8b6e9537 0x71c1df816b12c5 0x29da4b1c5950b22) (w 0xad41dd839301f6 0x5ac0cd853506ea 0xf741eb81c7038a 0x1dc2ca859107c2)) (q (w 0x2e543c283330476 0xf5c1f083dd04d2 0x2f765ed8815179a 0x28dc22f80df0f39) (w 0x10bc0e2819f1382 0x9401f89630852 0x161c1ba838900ee 0xf745ca87850f9a))))) (q (q (q (q (w 0x2f5203bc3d707c2 0x164403b853502d6 0xf745ca87850b2a 0x2f741ad83d707c2) (w 0x20545e682690476 0x37c084407797b6 0x1de03b880086b7 0x1e12214ca9b038d)) (q (w 0xae43ce442f9536 0x8ec21781c702e6 0x2a6e03b87850ac2 0x1dc2b0823b0851) (w 0xc3414c44298f0a 0x2b8c1574b9582d6 0x2e52571c27713e2 0x71a214c42904ee))) (q (q (w 0x5cc2b0823b085e 0x10a43ce878500ee 0x202a03bc2651536 0x1fd2214c0770aee) (w 0x164c21481970cbe 0x10a603b880b0b2a 0x6b4217c8f50f09 0x16542c985530336)) (q (w 0x2e560a981389537 0x29a25e6c1cf085d 0xe344994bd58d56 0x286c3ce4bdb856e) (w 0x5ac41e82990a62 0x1e40e281c70336 0x8ec5e782650f0a 0xd742ca85910b26)))) (q (q (q (w 0xf84214881506be 0x1dc40583d707ba 0x2d5429740778bae 0x16440fb835d8a62) (w 0x196c3fa435f8b2a 0x16542c9819707c3 0x165c22285f48853 0x15bc54d4a1b8b2a)) (q (w 0x10a440a87850476 0xdd41bd8bd28853 0x165c49b4a9b8b22 0xe3446f49378b26) (w 0x10a42b888010f0a 0x2f3e0cd88f496ab 0x16542c98b550ab2 0x10a42ad87850476))) (q (q (w 0x16542c989b88853 0x2d560a183569373 0x26e25e9c87508f5 0x10a62148bdd8af2) (w 0x1ecc133813f0e6d 0x22f25efc35900ee 0x2e5c31587f50946 0x16442cb82f51032)) (q (w 0x9b41574b9785d6 0x14c40b581d3051a 0x16542c88351063a 0x74e03b87b30476) (w 0x18ac1ba84a311c9 0xbac17a88190a5e 0x16542c8859703a6 0x288a0e9c0770f66))))))) (q (q (q (q (q (q (w 0x50c5594be18f9a 0x10a440580770f66 0x2f862248be097c7 0x2f845f186550fe9) (w 0xa2c22f846107e2 0x144c2ae852b0a4e 0x206417984291016 0x2f8603b87b305ea)) (q (w 0x74e0e9880106f6 0x1cdc24080950751 0xadc09c813f0be6 0x50c3fa80fb09b6) (w 0xd441ac831d027a 0x10a411d83dd03a6 0x2f7a5f1c0770f66 0x1dc3d9823b172e))) (q (q (w 0x2e5c325881c972f 0xbd432a8818972f 0x1fd40e98b6a97bf 0x8ec5f187e7172e) (w 0x1b420e9c0770f66 0x9dc1574b97830e 0x286c074897c97c7 0x202c15d82770566)) (q (w 0x5ea5f2c7e70852 0x2f943ce4be7805a 0x8242944be583a6 0x2e5c0ee4be9840a) (w 0x3d415d827702c2 0x1e7415d82770566 0x122a5cbcbe503a6 0x2f945cb81d704ee)))) (q (q (q (w 0x209a0e9c1d30f3a 0x196c40a41d78286 0x3ec15a448b83a6 0x8ec2428357063a) (w 0x50c0e988150586 0x122c3fa80770f66 0x209e49982b48917 0x74c40a848b16c9)) (q (w 0x9bc138889283a7 0x24ce33589e28917 0xd7c03c8bd91001 0x159c11d82bd0f3a) (w 0x2e5e3c284291016 0x1e725ecc9e91001 0x2f9600384ad1172 0x25cc4134beb96de))) (q (q (w 0x20645f584c90726 0x2e5c214880b0ca2 0x1dc3d981d30f0a 0x12a45cc482787c2) (w 0x1b9c18f86a10d76 0x14fc4ec8433135a 0x2a6c1dd83bf0722 0x7140e3819d02d6)) (q (w 0x8ec3e6858700f2 0x10a440585650bfe 0x11fa4b9c0770f66 0x25cc40c4a9b81f6) (w 0x209c40a87f50caa 0x7dc03b826b0146 0x9ae0e9878503f2 0x25ce15a82770595))))) (q (q (q (q (w 0x67c05d802d04f5 0x7140e3810b021a 0x2e5e2b2814300f2 0xd7c400837b1141) (w 0x10a440582770f3a 0x118c5cb48a18f0a 0x1e1413587cd0476 0x1ecc413881503a6)) (q (w 0x2e5e214880b00ee 0x4340e3802d15d1 0x16dc0a180791746 0x20942ee844d0c6a) (w 0x9ac5cb87e70992 0x161c41388150aca 0x1dc3d9823b0f9a 0x74c3c284291016))) (q (q (w 0x209e07482b684d7 0x42c4508b97863a 0x8ec0a1807906ae 0x10a440587850aca) (w 0x74e03b87b303a6 0x1fd2450c39312d5 0x9ac40e864b03a6 0x74c323881483a7)) (q (w 0x74e2eb826b103a 0x9ae0bd868d0d49 0x175e30084a90c41 0x21d607d88750901) (w 0x14c24b5c079038d 0x16542c881cf0392 0x187c4ee4beb83a6 0x2fbe03183a897db)))) (q (q (q (w 0x2fc621485631015 0x1ecc11d8bdf06b1 0x24b41504bdf80ee 0x2f7c175831d0f3a) (w 0x73411d835906ae 0x99c39b813f0392 0x24b603b87b303a6 0x8ec0e9819b085d)) (q (w 0x10be3fa8bf1125a 0x74c0cd823b1799 0x24b6214880b0ac6 0x2dba5e6c16b0519) (w 0x2f84400492d925a 0x8ec1bd8b6b125a 0x200403b87b3085e 0x50c2174bdf925a))) (q (q (w 0x20625f0c0770f66 0x234c25184ad0c56 0x16442cb82a101a6 0x1e74217892d1002) (w 0x74c0e481cd17be 0xbac5f0835897bf 0x1dc3d9823b17be 0x1dc0a187b297bf)) (q (w 0xe7431984f897c3 0xb3c355871b16f2 0x2f841ac83570456 0x2f7c3c281c102de) (w 0x103c11d87cd0b0e 0x10bc2ae899d131e 0x24b440080770f66 0x74c0cd84291016)))))) (q (q (q (q (q (w 0x32407286d0885f 0x165c13b88f90bea 0x10bc40a81c90b2a 0x7260e981ab03a6) (w 0x22e4368c6511031 0x10bc40a81c90f3a 0x1b4203bc0770f66 0x120c3fa8077095a)) (q (w 0x202a03bc42f102a 0x74c0cd8429122a 0x1dc3f38beb1002 0x10bc5b2881480ef) (w 0x1de03b81d3039e 0x66c11d856711e9 0x1e1421481d31016 0x17fc311407780ee))) (q (q (w 0x2d5c338869c8393 0x164c0a188e6839f 0x19743d980770b22 0x74e1f086511032) (w 0xa321f0c4a712d1 0x111c22d442982e6 0x1b4606f89c4885f 0x239e0e985830f09)) (q (w 0x5d60ba837f0a55 0x13e425386dd0cd6 0x42c41d80ed01d6 0x1f342c380790286) (w 0x156c264885d0b6e 0x144c473865d0f66 0x196c3fa85771016 0x194440c8647103a)))) (q (q (q (w 0x24560e9857d1002 0x239c32e8be50f65 0x194440c865b0fea 0x74e48a81d30afa) (w 0x1172473c2eb06a1 0x1741d44915888a 0x2f7e1bd845e925b 0x11fc3f34be181be)) (q (w 0x1b7425384f697cb 0x2fae3e6858713c6 0x15442b780791449 0x16542c989b90f0a) (w 0x25b2512c1d3102a 0x132441c496d895a 0x19ac06a82929073 0x22025f8c37f0a4a))) (q (q (w 0xd841758bf3895a 0x1dc15f8bf582aa 0x2dec5f84bf78666 0x289c0e3819d17d6) (w 0x161c0b988cd06f2 0xe5c03c83bf0f9a 0x193440e842b0722 0x74c40a85630f66)) (q (w 0x2fc41af880097e3 0x2fdc3c280a30f3a 0x202c1eb83dd0886 0x1dc2ec8425144a) (w 0x193440e85910b26 0x19843fa86571032 0xae457140a38f66 0xccc5fb80a306bf))))) (q (q (q (q (w 0x17642128443144a 0xf741eb81f90b26 0x193440e80770b22 0x195c40c86610fea) (w 0x30c2f340a38f66 0x19ac06a82710212 0xa3a1ebc3bf06fe 0x3541388155125e)) (q (w 0x1c403a866b0e6e 0xe5c1c88beb07ae 0x2ab42ff80770f9a 0xf5e40e880b0a26) (w 0x16dc5ab869917d5 0xf5c1de854100d6 0xccc4058513155a 0x2fd439b43d7903a))) (q (q (w 0xccc15f83d70862 0x156c40e81b900ee 0x14ac55d852687af 0x1e74162896c87bb) (w 0x15e42bf880107ae 0x1fd432686571032 0xf5e0e988150cc2 0x35417882f91125)) (q (w 0x70c148828d004a 0x161c0fb816b032a 0x7de3ce87850f9a 0x110e2f284ad1189) (w 0xdd422181f70a69 0x1e42ca8591077e 0x18d20fbc79d0f0a 0x17fc27784a712d2)))) (q (q (q (w 0x1a542dc86348887 0x167c383870d0cde 0xbc417c84430c42 0x2fcc2ff87cd0b0e) (w 0x20643ce81f7085a 0x1fd4326881d0cae 0x14e42c2851b0cc2 0x7de1eb81d30ab6)) (q (w 0x28bc221c26f0519 0x1b5413a45e596f6 0xde426489e3009e 0x252c21586b10216) (w 0x179421881410016 0x5cc0e38a0b1132 0x7dc40585711002 0x17fc3e685870f3a))) (q (q (w 0x207432b88190ab6 0x1e433087f50c9a 0x1ecc05183d70f0a 0x7e4199835e8017) (w 0x2e920fbc7b30a72 0xae413b82b11436 0x1c264882f063a 0x2c0fb880b0ae2)) (q (w 0x206405183d70f0a 0x1fd4326881d0cae 0x18d2005c7b30cc2 0x7de26580a38b6e) (w 0x50c33189371521 0x2c30b834509da 0xe4c5f241f983a6 0x20542b183bd071a)))))))) (q (q (q (q (q (q (q (w 0x26e4405435f83a6 0x4fc08580e906be 0x1434220873700ea 0x164c2ec84250a06) (w 0x27121afc0770b22 0xbd41ebc0df06f6 0xe442ce8aec8a07 0x12a41dc85270a56)) (q (w 0x1c415d837b1386 0x6e43e6858713ce 0x14363ce8513155a 0x16742f2c69102f5) (w 0x374293852b0ce2 0x43405d8b7506f6 0x74c40a87cd0216 0x2d5a3d9c8010a26))) (q (q (w 0x1ac1d88433169a 0x144c55a8aad00ea 0x2a0a3d9c8010f66 0x24de1bd892f8952) (w 0x4fc21986e70d76 0x140c2868ab50f66 0x202c4008513155a 0xd7c2ad85790afe)) (q (w 0x1fd43e685870372 0xb405d8ba686bf 0x43417b80510642 0xd5c0e38a1d0216) (w 0x91c09f835911ea 0x1094220842b0e6e 0x20542b787cd0b0e 0x1c1a286c07903a6)))) (q (q (q (w 0x167c50587378cde 0x188c1ac83f10406 0x28742ff85871102 0x26b429f83ba8f67) (w 0x71c4498347005e 0x1e7450b816b0386 0x1ecc17582f505ee 0x42c08680bb01a6)) (q (w 0x2c3e68587143a 0x1e40e988150ade 0x9ea3d9c51b0f0a 0x14fc0e149b984e2) (w 0xd2c29a89ad02d6 0x10ac1df896306ea 0x20542b785950b22 0x1aea4b1c07903a6))) (q (q (w 0xe4421986e7125e 0x279e3e685870756 0x188c2db84a914c1 0x9041a689ad1102) (w 0x14d40b581c70696 0x27644f383bb06ea 0x1f342ca85910b0e 0x74c40a856f0bfe)) (q (w 0x1ecc09f89630a36 0x1e40e985390b0a 0x20743c2850d0bb2 0x164c03b800b0fea) (w 0x19c453745858b22 0x66c53788f48f67 0x118c13a85590dae 0x15bc2ca85870b26))))) (q (q (q (q (w 0xe3440581d3102a 0x5bc12081c68b2b 0x238c23387e68daf 0x161c02784070b2a) (w 0x287408589e911be 0x15c440086d70bfe 0x1dc28685d91016 0x15bc03c85910b26)) (q (w 0x2f622cac1d3102a 0x1dc2ec880b0ae2 0x1fd428685910b26 0x237e51984328fcf) (w 0xdec49b88d9080e 0x1f9c52587cd0b0e 0x15c44008595027e 0x14342ec85851016))) (q (q (w 0x20741af87850ade 0x164c0fc87f50c96 0x205400580770b22 0x119c5ab41f983a6) (w 0x4221afc51316ea 0x2672286c0eb01ae 0x16560cf85858736 0x24ca3f3c4cf079d)) (q (w 0x13f427c8b81085a 0x18ac50b84a302d6 0x288406f879d062e 0x1f342c885870b2e) (w 0x2ec0698641103a 0x1e42b7810b021a 0x19543fa81430f0a 0x205400581f91032)))) (q (q (q (w 0xfb427e459783a6 0x23324b1c42d077e 0x28c43ce866b009a 0x13244f18a23000e) (w 0x1f342c384c50996 0x200405d856f00f2 0x29ca3cec1d3102a 0x181436c8a8114de)) (q (w 0x57427d842711c6 0x15c440086d70f3a 0x1f342c385971016 0x4340858641103a) (w 0x1e1403c856f12c6 0x2c0a181d3102a 0x7e440c86550fea 0x13c01789328b2f))) (q (q (w 0x109421583bf09f6 0x2ec4b185970bb2 0x1e42b7810b021a 0x195440e87f50286) (w 0x16442c385930c82 0x205400580770f9a 0x1e140fc881903a6 0xdfc016852a80ef)) (q (w 0x4345ba80bb0cd6 0x74c40a87cd0216 0x35c22f45918a26 0x1f342c389c106f6) (w 0x1644038806b0cd6 0x164e3e6858713c6 0x10b41bc841309f9 0x1ac1d88b5686f3)))))) (q (q (q (q (q (w 0x1b6436e869d0b22 0xde42c984fb139e 0x1f342c385131566 0x15fc5b743798286) (w 0x2f7440543b19002 0x20740dc83b106f2 0x206432a87f50c82 0xde42b483b086f3)) (q (w 0x7e403b81d3102a 0xc7c527400b8016 0x74e258862080ef 0x18820fcc2250389) (w 0x210a1bcc601091a 0x19d21d8c83101fe 0x188a2c3c0eb01da 0x20aa2c8c60305e2))) (q (q (w 0x9c33545938576 0x1e1603083a68b2f 0x2c6a3cec37510e1 0xe5433547cd8286) (w 0xc8418f86a88feb 0xc6e18d81389003 0xf3a405c4471721 0x66c2a34815881e)) (q (w 0x20762ed85429033 0x24ce112822b0a85 0x22ea4f3c0370711 0x213a45dc17306f6) (w 0x14aa427c89d06f6 0x227446985e10516 0x2896070866a9437 0x28c603480ed0211)))) (q (q (q (w 0x28ce02480510389 0x444309833905d1 0x1c0c48781fb0042 0x9dc04a80990136) (w 0x71a309c00b0e82 0x10342364a4b8062 0x1aa255dc831155b 0x19c411282cf040a)) (q (w 0xd5c1ac81c5038e 0x2b8e07f810101da 0x161c33a839b08d9 0x714022893895db) (w 0x6da58dc19f0736 0xd0c09c805b0466 0xd425a6c14d147a 0x2dbe35b82d505a2))) (q (q (w 0xe0422d885f0a4d 0x11b420684930dba 0x3742238ae31062 0x2dbc2f3858f01ae) (w 0x111c57686710cd6 0x144c58d80d701ba 0xd641678bec90bf 0x3fc36b819d06ae)) (q (w 0x2c3c57e8b3b133a 0x217c1b387cb141a 0xb6616c849490bf 0x104e1c0841308b5) (w 0x163c0f786a70bcd 0x2674207839c892b 0x28d451381bb131e 0x1a9e502870f0e36))))) (q (q (q (q (w 0x1aa41e784cd02b9 0x6ec4c7858b0b6e 0x1c3c3538a35144e 0x8f41208aed0ce2) (w 0x19543eb4a278b2a 0x35c06e8a270f7e 0x289e22385130826 0x22440dd8411131d)) (q (w 0x1164254852b0dba 0x90422386a91492 0x19ac3388513047a 0x3c24a80d701ba) (w 0x144c06b80dd088e 0xd94547899c8377 0x104c51381bb06ce 0xa0c22385130b2a))) (q (q (w 0xd4c07f8aba944f 0x179c25482d50dba 0x1aa43018a4905de 0x37422386710cd6) (w 0x123c2f34a3581ae 0x1b8c0de898e951f 0xe645284abb8b16 0x137c5a643999122)) (q (w 0x29462078aa09123 0x1b7257ec4cf08d2 0x3c33584950732 0x1bbc2594399888e) (w 0xf1c25946ef8d7a 0x2cee2238bde9637 0x2cec513828310be 0x19d4519846c90bf)))) (q (q (q (w 0xbfc1a74a278b0e 0x7140d181eb044a 0x20c407f81010dae 0x1b0434b84a9091a) (w 0xe3c3358669079e 0x290452688d9072a 0x289c4f4837b113a 0x37414184470e96)) (q (w 0x2f1c5274a3381ae 0x2dee40084cf169b 0x1a9224ac58d0929 0x188a5a6c715169a) (w 0x70c2ed851f05de 0x12540d18a350d4a 0x19ac334800f0d2e 0x374223810101da))) (q (q (w 0x28d611e824101ae 0x1b7435284a91491 0x2f6625489f2974b 0xe3c33a86eb0865) (w 0xdec52088d9072a 0x91c06b80dd13d2 0x299a375c74b1466 0xe545208a4d091a)) (q (w 0x111c4f4837b113a 0x2752519c40d01ba 0x125457149d5862e 0x111c0768a35001e) (w 0x28d652180d701ba 0x1bae59d885f0dd5 0x13e420384a50db9 0x111c27d84691746))))))) (q (q (q (q (q (q (w 0x2de452084fc90bf 0x125442f84c7178a 0x3b42c3866b001e 0x24fc5eec143088e) (w 0x27543eb4be58286 0xd941b58b090a56 0x34c14186eb17ca 0x1bae59d80d701ba)) (q (w 0x7940f58ba50f11 0xc5c25d89b293ab 0x2e9649b83ce9367 0x1ddc2238469071e) (w 0x1ddc5d24be58f06 0x10241de4beb8f06 0x290c5f2846717d6 0x161c0a689b30f12))) (q (q (w 0x1ddc069851b0202 0x2f963758b3b01ba 0x2e924d9c14d1365 0x16743114ba58cea) (w 0x290c1ca8ba497d7 0x11b420689b30f12 0x111c3be8be51062 0x35c06e80d30a36)) (q (w 0x1bac59d87830eee 0xf3c1c0845a97cb 0x131c261867516f2 0x42c418846d0092) (w 0x1e0c5f2814317ba 0x37406b86eb0eee 0x1bae14184471676 0xccc15a823b13ed)))) (q (q (q (w 0x1edc15c830d13ea 0xa6415c87b893ef 0x71c29f816b0c7a 0x249c353463d838a) (w 0x9b418b86430c7a 0x27d407289de8c7b 0x1eac18b8a5514ba 0x43409e89f70c7a)) (q (w 0x18e43dc463d8a36 0x277e32186590d4f 0x94418b814913e9 0x277c3ac872f0f56) (w 0x9a44fa42518016 0x21243db873b061a 0xb3431e807304a2 0x12a42f386b705aa))) (q (q (w 0xa0c22e84a5091e 0x20c407580e90dd6 0x111c289841308d2 0x123c48e852a84a3) (w 0x1ada31ec0d308b2 0x28f216cc5df05b2 0x1ee413b816b14fe 0x179c3028a55142e)) (q (w 0xa0c18b863d05b2 0x34c223883101d2 0x1edc0a589f68c7b 0x180416c85e69093) (w 0x40431e88490952 0x161c338839904a2 0x111c28981750826 0x3ac07486eb0506))))) (q (q (q (q (w 0x7e2128c83101da 0x190c3dc41f9941e 0xb5435b463d8f56 0x247619989f09093) (w 0x87c0d149df8f6e 0x2aa4fbc1c3038e 0x1a5c4fb816b01a6 0x40407580dd0cd2)) (q (w 0x20c407682511676 0x6cc4878a16941f 0x1ebc3dc8277147a 0x2a8448e800b0e92) (w 0x277c5218ba5081e 0x12544fb816b141e 0x404334800f0d2e 0x94459d80d301ba))) (q (q (w 0x11a407480eb01da 0x1bac14184471062 0xf3c343814684a3 0x1cc20684f11576) (w 0x3ac286846d020e 0xa0c22e8afb0732 0x5d42ca82510dd6 0x277e22385130826)) (q (w 0x283e18b8a370c79 0xaba53fcbd90f6d 0x66c55b4abb8572 0x283c53f83331576) (w 0x9b435b82d103d6 0x124c26687130bce 0x19a433883c70986 0x277c06980d70732)))) (q (q (q (w 0x144c2ca81750826 0x9443758283088e 0x41c2c38b7882eb 0x111c22e84f1098e) (w 0x19d403481088733 0x133c31e45958b0e 0x11b402881c28c7b 0x27da4efc0ed00d2)) (q (w 0x19a423686970202 0x37422389df1466 0x1acc4fe4a0f81ae 0x148431385e705a2) (w 0x1234249845b0a4a 0x149446884d28c4f 0x287c31146b388b2 0x16ec5278849059e))) (q (q (w 0x5bc2ff8a0b0d52 0x1acc22d84d3143f 0x1b6451386f70e26 0x3741e786bd0d76) (w 0x5bc3138a430f62 0xa0c59d80d7141e 0x10242154627888e 0x189e31386b3881a)) (q (w 0xd0c29288fb13ad 0x132425687b908b6 0x1ebc05587b70c4e 0x5ac06984c1088e) (w 0x5d43758b3b141e 0x287c259462784a2 0x1b6451386ed0e26 0x133c1e786b90d76)))))) (q (q (q (q (q (w 0x111c22c8a4d099a 0x23ee50780d701ba 0x23ec22d852511a1 0x23ee5218a0f088e) (w 0x18a4310860305f5 0x5ac1e18626943f 0x5d459d80d3141e 0x5ac029417584a2)) (q (w 0xae422f852b01a6 0x14e1b2836b0f4a 0x5d6375844702ea 0x2472128c30d146d) (w 0x1bac3ba883101d2 0x19344a843c382ea 0x118c1e186610efa 0x5d60ba86eb0eea))) (q (q (w 0x1ada1e1c6ed0965 0x27dc2f3817f03ca 0x2ba434b8691091e 0x19c436f8079071e) (w 0x3b407585870cd2 0x189e1f6846906ce 0x1bae31585fd0c69 0x9dc51e86550ff5)) (q (w 0x1a6412086a4923b 0x70c4fb81c7043e 0x574313802b0062 0x189a507c0ed0496) (w 0x3b4075800f092a 0xdf4313c46906ce 0x180c4564a4d8726 0x12a435c867f0e0e)))) (q (q (q (w 0x29fe13b8a3c915b 0x180c3114ba59046 0x1174526845e97b3 0x20c422384690506) (w 0x128c2d186ea949b 0x7140f181a297bb 0x2f964fb8b9302fe 0x1a5c338869115b2)) (q (w 0x111c23483670cd2 0x29bc5714bed8506 0x3ac076867102ba 0x814195834e97e3) (w 0x2e4c0bf81e503c6 0x3740808bec83c7 0x3b40758175149a 0xc3c4fa434f9062))) (q (q (w 0x11a41c98626949b 0x26ae15c89aa8c4f 0xa825f6c1c30336 0x284a5f9c16b0572) (w 0xc345f981c70476 0x10ac20483ce9427 0xd942c3800f092a 0x1ae25f9c46701d6)) (q (w 0x1ae231ec7b10c7a 0xd2c48e84cf1422 0x185c25986ed0c7a 0x14f42f3463d89e2) (w 0xb3c29ec2d1149e 0x51c12188ad173a 0x133c2ff83cf0d0e 0x1edc13b88910f72))))) (q (q (w 0x13c422387b10f56 0x66c31e8539043e 0x1ae445683c28487 0x19bc05f82da8787) (w 0x188c2cf87070d06 0x15045d285e30bb6 0x27ec1e18411099e 0x90c1a682410696)) (q (w 0x13c423380e90c7a 0x70c1b2821f0336 0x28840158031038e 0x2bec51883ed17e6) (w 0x1174141817508be 0x5fc34f088e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026920227353051177),(5,235),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(37,8456732736),(41,6678189784574944895040),(47,999917878961823879),(59,69826370871355),(67,62871706577752443080212613),(75,8191142586632828493959),(79,8301967182757513920662),(80,68010157747887788702957702),(81,572024229798330447),(85,139100368961684),(95,31905143430960668945355904722564997140),(104,14429888659),(135,1148555356550946997),(167,579414276066963901516975718545),(172,1842008535035191302),(173,9335097462319832539309),(174,69825297129531),(175,1842004136921817106),(176,968375086901174407),(186,6678478025947689558103),(189,10773132750418941878276),(190,10773348923201055662084),(191,10773348927599370608644),(202,810742502202318980),(203,9187550532977523703905),(204,1026915284316102788),(208,1324083581899038726),(209,1324114368627269638),(212,127006881996969),(219,1035923583082487942),(221,11419141320611121080500901476092926902165389352966),(228,69827377856572),(231,2109625644049131934415444317880324),(233,68727664902221),(235,53330676457494),(241,6450529249029026816333893475762180),(244,37480722140567033904218156),(248,1806001728584532012),(251,572024229798355023),(252,38387232118904810627211272),(263,8449626707038779580580),(268,1067474069577007252),(282,131403989008559),(283,122604070322238),(290,35738154803217),(293,8523702366),(294,8633945523490613698722),(296,12953493652),(297,1053948428160475298),(302,69825498669118),(309,262460819671553603842240454660),(314,12027736550504854511622),(317,3173137230899041058820),(337,864795044452089920),(341,1121523865598214328),(342,101166815166614),(364,1000283964893958988116212998162),(367,9298023808193998979227),(370,124258908332187),(371,292766963879641105),(384,8633945525140149616802),(385,1053948428361777314),(387,9335106447525834768546),(388,1139539361270186146),(389,130300517253180),(392,7121298997547969650848),(397,67102983902946036691419280),(403,174830805057599),(404,4501460462632102674469),(407,1053948428495978658),(410,1148544911525953705),(411,495453140528439366),(413,1148546560659128482),(414,69823657410009289765077124),(423,54710091988563472390217769),(429,3556950024),(430,71335183677961894102401192),(431,5963328036398969960842355181682711),(433,80273342496835),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(444,68726725271643),(449,7971296491284782806717991546404870),(452,13691822212),(453,15302434948),(460,32040113316027770568081412),(462,1648386740299874350),(467,117661570228358),(468,126457663250566),(472,51683221233697),(487,15053020595190753755202),(489,923326993851793540),(491,6778486837),(492,932334193106534532),(494,722988418740655753939327975428),(495,986377388634980484),(496,21104030009139818081447655068085469228),(497,119860593524899),(505,118210252128422),(521,468429893161074765),(532,454896551270432809),(533,57179973926953),(535,6174728260),(539,8634089656273022886021),(545,32989308690468),(551,6912925715),(554,119861130453138),(555,549493036850495509),(568,138555176222784),(570,69521167678161807784345734),(571,14966907031),(581,2150190453584401461496005454520324),(586,1801498680323637266),(592,16980336855),(618,311992929939422362203222278210),(641,68726255263797),(646,5838626824),(650,213861857525859),(652,1126026365982359730),(670,314473646016383444456772689959),(678,4649056922773817245740),(706,4464575992130506637319),(707,1842020080779714564),(712,68726724976693),(713,104465752727702),(714,123615875086324775312834564),(715,14647012043646870560774),(719,1639370194458083372),(720,110016824845891427021455428),(733,1648378493358686254),(734,12953395335),(742,628944875140655635248625090734),(746,125356405727284),(747,8389492827),(754,14905203422929881440260),(773,468427692862636064),(776,1148555905367113890),(777,505134246268209359946672799784),(778,1144052860663316666),(787,141574081895834498136901388285279197126660),(792,4685972948162437439538),(818,1751936540138848260),(819,3557031944),(820,1769950938648330244),(821,1787965337157812228),(822,50581091942420),(823,1751958533056086060),(824,1823994134176776196),(825,3318039),(826,1842008532686258180),(827,7748447747163028619411),(829,1139510223473770644),(830,68725651152941),(831,262470492037476332793191841836),(832,468430992873545735),(837,3219749),(838,3252517),(839,3285285),(841,3350821),(842,122408425186410819356295234),(844,3252519),(845,3285287),(847,3350823),(848,1769972931565568044),(849,1787960941393371154),(850,1783483730447679532),(851,9371810747649425408062),(852,1819512527466643500),(853,1842030525603495980),(856,572024229395554336),(857,57180980633641),(858,1769946542883889170),(859,1819486138784964626),(860,14352044320389790793794),(861,14499618272979467206722),(862,14794766178158820032578),(866,3350845),(871,3350847),(872,4563894325),(874,3252551),(875,3837377666631099293704),(876,14942340130748496445506),(877,218259904036963),(878,14610298737421724516418),(879,224307217989731),(880,222108194734179),(881,58830852235300),(884,3318097),(885,76473265944723366846775390),(887,307041169819187842248950251586),(888,3318109),(892,3318111),(893,101166815191190),(895,3219821),(896,80273342496875),(897,756685010740740136),(898,1026900988382969956),(900,864771401797632064),(904,1134987379439861884),(907,1143994578694602878),(910,963850593599782998),(911,1035908187637710950),(912,1008886589873487968),(913,8634116662475946819734),(917,810728206269186100),(923,1643872141999194156),(927,490949539357368390),(929,68725986967572),(931,1071984270167023791),(933,991299),(934,69219341984054532276715580),(936,3837377668281373466660),(937,136903559970902),(939,70124486754712069675851909),(941,122060220809414),(944,9335178530958864957508),(946,3837377668281373466665),(947,15906414724),(949,77077802650529023699435670),(951,1130525566757953686),(956,2150098844208105591415719610859524),(962,117661570228375),(968,2150098844208105591415721020260358),(974,13221158932),(979,1117012568181407864),(985,2150098845719447346883892655210500),(990,1044962122311188649),(992,17282012711237326575327518455906025508),(994,1035926876180766772),(996,14647138180723541983236),(998,563003284097843253),(999,139653278580805),(1000,6789217068525546537093),(1002,1116972980930379896),(1004,828761848581095557),(1006,1144039658134380649),(1011,1010197459362780703868869771330),(1018,14647106646730057334788),(1024,14905541226988472623148),(1029,68727664730189),(1034,123314529255307582965866562),(1036,752161617890566214),(1038,554003234286264358),(1042,56631157776466),(1043,104465551376407),(1044,101167217877125),(1045,104465954152598),(1046,846777897163497605),(1047,69827377741886),(1048,6308945942),(1049,8389435469),(1050,69825297276990),(1051,4026966066),(1052,55615273738284145050394711),(1053,563003286044123168),(1054,1071984270166614182),(1055,2147663889),(1056,8634089648575770771606),(1057,6174728212),(1058,846776246486589580),(1059,1067452076055625780),(1060,1819488887564034066),(1061,12950091770787864870978),(1062,140200081932438),(1063,57181383393316),(1064,140200082030742),(1065,7084378484500895105047),(1066,140200082055318),(1067,6863004042621361627236),(1068,9334908288592877338778),(1069,8412724170455587283040),(1070,572025879535558743),(1071,119687567288492761461309472),(1072,68725987008532),(1073,103366442524819),(1074,136901815607429),(1075,468429891147554852),(1076,1053947328648847525),(1077,1071984270166769833),(1078,139100570427540),(1079,855785096015585430),(1080,5839028244),(1081,14429986997),(1082,999917328065298598),(1083,4563820564),(1084,1144045712428294318),(1085,12349366422),(1086,136903559659584),(1087,1071984268623085677),(1088,69827377725500),(1089,572025878327337013),(1090,1017933926738911410),(1091,563000534983155732),(1092,45633759518740),(1093,572010484829143110),(1094,13540387581146570522690),(1095,274854729019115366590001463342),(1096,9408875429213171417238),(1097,2150190453584585897409895756611588),(1098,1067421839351357493),(1099,6778748981),(1100,563007134804353069),(1101,101167217803412),(1102,6778749010),(1103,69825498636358),(1104,468430992404308006),(1105,103908211408928),(1106,9999974468),(1107,16711139452),(1108,486445941139406916),(1109,8633904988344181506196),(1111,137454121795771),(1112,139100570427539),(1113,3837377660034230853670),(1114,75264266203015660738723990),(1115,139100570427525),(1116,68725651284021),(1117,55528894308372),(1118,572010485164728385),(1119,7084360425570017443892),(1120,125357211033664),(1121,1044961022799618244),(1122,6174687285),(1123,68725987065921),(1124,120411020517526),(1125,10133700616),(1126,454892702174330888),(1127,114905475416096),(1128,69827377856604),(1129,6778748948),(1130,9194176532),(1131,4501496501875354673202),(1132,55530035380265),(1133,999903583431557270),(1134,57181383213064),(1135,262472305868950137102397882384),(1136,563017029805252677),(1137,314473646127153998484904353836),(1138,6174572597),(1139,103908211408944),(1140,125906430894253),(1141,63777626147688221615734916),(1142,9187505438148383998005),(1143,15302434981),(1144,103366442524836),(1145,1139538264443338916),(1146,57177826205734),(1147,1017928977325973682),(1148,136901345706132),(1149,1416267478572188039795634276340411332596932629),(1150,67623992074260),(1151,53332488224785),(1152,7084360464604760604712),(1153,136902083592256),(1154,68726725246996),(1155,136901278285876),(1156,4612172464368527114300),(1157,68725651431484),(1158,57179302821929),(1159,1053946228801650850),(1160,68725651308604),(1161,37386952409108),(1162,14160723988),(1163,828761849185280148),(1164,3557179428),(1165,8707709976289488437393),(1166,9334867744099119644768),(1167,136901815607460),(1168,11275468809),(1169,136901949825174),(1170,9335097462319832473764),(1171,69825297104947),(1172,53331817504836),(1173,1044961022799618212),(1174,126457663250575),(1175,8389353540),(1176,6174728245),(1177,468430992672546863),(1178,140204511707358),(1179,8389435483),(1180,5839044630),(1181,572011034853392434),(1182,14564376673),(1183,2751725590),(1184,572010485164728352),(1185,29139205685253),(1186,7674638263316085088398),(1187,562985691106394132),(1188,7674624745369370738828),(1189,6510329873),(1190,2751725588),(1191,55528894308390),(1192,9371909852130196578344),(1193,1040437078246555688),(1194,68727664812092),(1195,139654687866976),(1196,140204444541154),(1197,7674638264415596716168),(1198,8117414164280642797713),(1199,118761685827731),(1200,869298644079460476),(1201,468427692728123400),(1202,1026926273660190740),(1203,109413756452999),(1204,314470321470415540720478142508),(1205,57177826205732),(1206,6789217039385266790497),(1207,69521019982594984262156422),(1208,50583038468167),(1209,74960485221613660066332822),(1210,101167015452695),(1211,127005942497455),(1212,1126004373065261234),(1213,846777897163235461),(1214,56630687973398),(1215,70126147029240945290018964),(1216,127008962560166),(1217,1040432680938946695),(1218,8191210148874247389329),(1219,7674638261117061832839),(1220,8449437547608159715461),(1221,101167217893526),(1222,626473528607488225424522363030),(1223,495453140528439334),(1224,1139536614974324900),(1225,123707944042560),(1226,1017928977191755954),(1227,999900284091367574),(1228,8301827554674377588872),(1229,8117414159882596286597),(1230,544992186539229222),(1231,1026919679208005684),(1232,1139540462862303355),(1233,6494006103054195196039),(1234,131406002446470),(1235,6912925718),(1236,1071984270167023814),(1237,106115020144790),(1238,69827377872958),(1239,1130533264211607716),(1240,138553766936645),(1241,9335079445719279796372),(1242,1135032458745421929),(1243,9408879913570741305494),(1244,25994340330651076257693700),(1245,140203236540585),(1246,532369834048249402894339637383),(1247,846777897163571333),(1248,32039596730626465721270276),(1249,55617265986634759698874436),(1250,37387422310420),(1251,752158315597078564),(1252,752191854459879465),(1253,9999892548),(1254,6510305348),(1255,69825498669088),(1256,1139515171947372722),(1257,106115490029732),(1258,65801897374553348541827229589053071400),(1259,1148555359436914878),(1260,8389271629),(1261,6789149499135154405470),(1262,37480611392548597437677612),(1263,3837314625581896466439),(1264,105563921317904),(1265,119688342092277903713206338),(1266,7674638256168252801157),(1267,13691822217),(1268,6778650665),(1269,68010268680583497577545748),(1270,468430992672219143),(1271,6494033124651959386247),(1272,106115624247446),(1273,68725651497020),(1274,869298094323663008),(1275,88859885123832280323784710),(1276,68725986951200),(1277,16912310332),(1278,14314961665113761153068),(1279,6510190624),(1280,8389484636),(1281,57179973910569),(1282,468430992873758767),(1283,68725651243067),(1284,1117010915222388856),(1285,69827176046639),(1286,753731),(1287,11601829023916188466112098646230065616289890902039),(1289,7121258445355281096712),(1290,70126220951341720818466950),(1291,103366241058964),(1292,3837107434709061795847),(1293,3837377681476049936437),(1294,572025876515348512),(1295,95509751922013473775976492),(1296,2751725573),(1297,37480722203628425615786028),(1298,14647012061239258005510),(1299,8295763045718866702401844147273732),(1300,59380608049244),(1301,108312969494662),(1302,743151115872550920),(1303,32038895664264827462058000),(1304,47831507435527),(1305,257522057053577592775167516693),(1306,170158465493470305395012922864297048203285),(1307,106115490029716),(1308,37782769240639187515318308),(1309,15089670863666976956420),(1310,140199679279254),(1311,103366241099924),(1312,57181383303245),(1313,68726456885325),(1314,1004420927289540672),(1315,8707908163811694420101),(1316,68725651284027),(1317,3837233542096905895941),(1318,1139516820744962208),(1319,69826370846779),(1320,572025878461669447),(1321,468430992672809039),(1322,139101174407316),(1323,486445941273698372),(1324,57177356419108),(1325,1144020420103487504),(1326,139101174407332),(1327,932341890627543180),(1328,269902968788186869195566759980),(1329,269902968788186869195566759997),(1330,468429892825489444),(1331,262470492037476332790708486148),(1332,1837529677708247086),(1333,9334899274795613192337),(1334,108308875231240),(1335,14905446628855839596585),(1336,1148548762098712766),(1337,571992890025566240),(1338,127558852821167),(1339,981902380337037398),(1340,76473266007791356970631330),(1341,8191327264454120087644),(1342,53332622827552),(1343,140199880605846),(1344,21103644601263457654040081686669410348),(1345,6174761028),(1346,468429891281420293),(1347,468430992873914404),(1348,563017029805285453),(1349,999917878961684551),(1350,7674638256168252850309),(1351,441403896880578610),(1352,68725987065888),(1353,140202162454706),(1354,9408965499558397796542),(1355,103366442524835),(1356,70126220933327874010955926),(1357,122060287959238),(1358,7674633752568625479820),(1359,1013422626436186257),(1360,69827377872990),(1361,140202162454709),(1362,2147663879),(1363,936844940499099788),(1364,562985690770808864),(1365,31435871794158843363450912),(1366,427889798859579414),(1367,98531291680774055686422596),(1368,468430991464718404),(1369,3837386691975785865248),(1370,468430992672694351),(1371,906210193757602915668940144678),(1372,1148538315999994054),(1373,869299193835307174),(1374,6778748933),(1375,5172564151737207253092909745405990),(1376,563017030878896181),(1377,1044961021390258340),(1378,579421832443704351003906195496),(1379,1067410293070250052),(1380,75264155563090212801396833),(1381,1134999471584419880),(1382,8486475169637499846790),(1383,1035946675980648595),(1384,126455112474729),(1385,139099495727144),(1386,1044961022799421613),(1387,1062977070912282788),(1388,6912983127),(1389,1121526065091354820),(1390,6457112614906776092808),(1391,815243901531111464),(1392,91816133959767),(1393,144297005303156175664515220951581633691652),(1394,104465953898535),(1395,1121527164602982497),(1396,262471701406067351385574752260),(1397,10810269458237556883522),(1398,123616465476733269268643844),(1399,57181383442468),(1400,6913040420),(1401,1031425481885761669),(1402,436899747497435168),(1403,563003285842878496),(1404,563000535318634528),(1405,6376087572),(1406,572025877991931983),(1407,1581123),(1408,5503483957),(1409,548917),(1410,1126026915805282482),(1411,69827377520690),(1412,8389402691),(1413,8449455562006669197445),(1414,123153825849411),(1415,5839020054),(1416,544974042382540808),(1417,66524950110216),(1418,70126147164355531113824388),(1419,1031430429688012948),(1420,8120721449),(1421,12839492374438441771084),(1422,2147647505),(1423,972895731106570390),(1424,292768063391268881),(1425,999919528296767623),(1426,999917878962151559),(1427,8560320698774405283972),(1428,1040457422433755271),(1429,22542136016913),(1430,1044962122512498852),(1431,6979870728),(1432,68725986828341),(1433,7674768869354546274440),(1434,923334691372802184),(1435,1062977070777794597),(1436,68725986967620),(1437,6778707988),(1438,999919528296767638),(1439,1044961020786090148),(1440,1648386740299874343),(1441,1040432680939102358),(1442,1139548160517439581),(1443,8781713156154913759408),(1444,810740302977540228),(1445,8302034741700733354119),(1446,8032148671856337681366504849129516),(1447,1044961022799356068),(1448,1148545463832068262),(1449,125906229469332),(1450,53330676531248),(1451,88859885128367218314510342),(1452,127008962560169),(1453,3837359668177857462295),(1454,136904567357609),(1455,68725986852924),(1456,563017029805056045),(1457,563000534513369133),(1458,136904768684201),(1459,999895335282327694),(1460,4685909891720273322016),(1461,53330676514864),(1462,563003283762225172),(1463,14905261974123822055442),(1464,99517144924293),(1465,544996034964398118),(1466,544992186538844167),(1467,35738288988177),(1468,15053020599040051101762),(1469,549957119701172210641203032638279221911596),(1470,454892702778163205),(1471,6778749015),(1472,468430988847120391),(1473,2751643668),(1474,2150185511194489454754942872363014),(1475,495453140528414807),(1476,495453140528439383),(1477,1324083581899038729),(1478,311992929976338370547801489474),(1479,76771438557433324471173196),(1480,68727664689229),(1481,10773348927599706152964),(1482,8302034738402198470798),(1483,97867675459607),(1484,563017029805154349),(1485,69826371084375),(1486,2576128491667288936085707345477676),(1487,544991085618315332),(1488,4027015221),(1489,53332622811168),(1490,9297974255951700541564),(1491,262463237744553761983627837444),(1492,130857387729065),(1493,626473528607488220476518711446),(1494,1071984268623061157),(1495,32038674249289998237229062),(1496,53332421566496),(1497,1008926177124515936),(1498,262470492037476332790507159556),(1499,468427693399597124),(1500,122060287959187),(1501,454892702778335252),(1502,8560118009301034123397),(1503,8707908163811694452869),(1504,69824827506767),(1505,103366241099940),(1506,119687567288493311217205314),(1507,1648378493358686257),(1508,77078245444454833737531554),(1509,262470492037444807593115566084),(1510,90713736257586),(1511,91816200634409),(1512,117661570228361),(1513,8191327264456402321558),(1514,33551602663459632861003820),(1515,1071983720276967590),(1516,68726724984891),(1517,7342659923133277651031),(1518,76473007546157610591567965),(1519,6778667028),(1520,6778667061),(1521,104465954152614),(1522,48855051566222284086320996748709904388),(1523,10773132750418941878293),(1524,468429893160902701),(1525,563017030409093165),(1526,58337349193357661999235080),(1527,126457663250599),(1528,172881056776384247378441491193513656885252),(1529,1159768072578602085236933277283186641096196100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755941,get4 s2755941 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755941 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e92121ca7f0f71 0x167c3508bd9123a 0x133c121834d0482 0x1a6c37f84950d76) (w 0xd9405f89f70d2e 0x288427880eb01d2 0x71c0e1821f0336 0xfb45f9802b0062)) (q (w 0xd3c57d8a3108ba 0x111c22f828302ea 0x2fcc015803117da 0xd3c57d828301d2) (w 0x117422f83ed1462 0xeea05fcb83088e 0xb6e233810108b2 0x1c240fd80970125))) (q (q (w 0xe410981110226 0xc5c09380ab0246 0x1d243d587b7029a 0x14f41a940978016) (w 0x29bc0e1831f0c0e 0xd3a055cae31726 0x2242109c0bf05b6 0xb6e3d587b904ee)) (q (w 0x78c0e382470865 0xf1c266842b05b6 0x119c0748bf3178a 0x125437386c70cd6) (w 0x1a445f28539001e 0x3b433486970ce2 0x12ec3db41e38506 0x234405587ab012e)))) (q (q (q (w 0x3a406984c109a6 0x3c24a86f501fe 0x1a5c338869117ca 0xa0c07681010cd2) (w 0xf941f383ef09fa 0x116c0f183c1078a 0xd3c0ba84470426 0x40407f80d701ba)) (q (w 0xf9c27e400f817e 0x3a04bcb7908b6 0x2fc08080d31426 0x3e05f81011626) (w 0x289c33a8b9313bd 0x1a445f240ab8d26 0xe5433486710d2e 0x2c3c23680790726))) (q (q (w 0x2fc06e80d7001e 0x3e0ba84470506 0x71205fc50f0fe5 0x2a3a0f1c1c31726) (w 0x1adc1c984b30dbe 0xfb42c386710de6 0x2d9a109c0ed01d6 0x44c04581fb0c26)) (q (w 0xa7c0918127031e 0x111c1be821285b7 0x16ea109c7770506 0x1c4c0af85e70a76) (w 0x103c1158383079e 0x17fc2548aa1105e 0x5d4141815d0426 0x117c1f687830eee))))) (q (q (q (q (w 0x3ac223846908ba 0x57e007883101da 0x2b7c4878b0b0e05 0x4d40da81b30222) (w 0xd0c51e84df1122 0x1d040a6815f0f16 0x9dc07481750efe 0x2c007877d1062)) (q (w 0x11a41d7810d0286 0x2b120afc44708be 0x6d421e81150222 0x28f44488725026a) (w 0x1e2c4f580750686 0x10242678487077a 0x17dc2c383cf080a 0xfb43c1877708c6))) (q (q (w 0x1304223845d08be 0x119c074814d15f6 0x2c007827702be 0x9dc3a082da8427) (w 0xdf410942db8016 0x422109c44708be 0x4321a7c46d075e 0xe6427883838056)) (q (w 0xe66223845f08ba 0xd3c1cc82130ef9 0x117c3c1877702be 0x4c20afc00f088e) (w 0x8b402d81fb0226 0x27d415a88e915be 0x3a415c8a370666 0x84e005830d0e82)))) (q (q (q (w 0xd3e223834f08bd 0xd3c109c14b0425 0x5d43bf815f0eea 0x190c3c5415f801e) (w 0x179c30086050f12 0xe3c36f83cf05b2 0xa0c22c839306ee 0x11a43bb86710f06)) (q (w 0x19543c442d9888e 0x179a21ec4b10787 0x123c3c586391092 0xfa428783cf09be) (w 0xefc24386df084a 0x116c2518393071e 0x118c2fb846905b2 0x19c43c18283088e))) (q (q (w 0xb663be814d0eee 0x64c0c782db0125 0x12ec18b829f024e 0xfbc26988d10f12) (w 0x9dc1e083c507ca 0x24e260877d029a 0xb6e5cc859f06f1 0xf3c25d84930f12)) (q (w 0x121c21284090a1e 0x17dc22c8093077a 0x34c3bf878308c6 0x5343bb870f0dfa) (w 0x119c1dd84c10efa 0x2f12049c0e905b2 0x24c42f84c7012e 0x84c2c3866b0eea)))))) (q (q (q (q (q (w 0x111c07680ff0202 0x5d43bf87830eee 0x3c0af80d701ba 0x1adc32189d48127) (w 0x124c26685e70f16 0x19d433586e1079e 0x111c1c983950ce2 0xa0c20687830eee)) (q (w 0x11b441883770eea 0x3740ba877d088e 0x3c049815f01ae 0x2dbc0f28b7a8427) (w 0x134c2ff85e70d46 0x1c4c57686db0966 0xf3c36e86ed0dee 0x1ae435e86bb0db2))) (q (q (w 0x11b420687830eee 0x116c21e848d0eea 0x5d4141877d0426 0x20c40af80d701ba) (w 0x5d600784470126 0x19d404bc097079d 0x50c261810b0092 0x1e0c3bb877502ea)) (q (w 0x10340af80d701ba 0x24c418844708da 0x57c0698251001e 0x24e30f8292801f) (w 0x8fc5ee82290389 0x1edc0a388530612 0x87441887ad0e92 0x8941a8415f8016)))) (q (q (q (w 0x1aa40af8a6f11ea 0x179c136826f050a 0x1bcc25983cd091e 0x1b8408686850b2a) (w 0xe4c4fb816d0ce2 0x3ac1d786690d2e 0xfb4234836701da 0x20c422f845d0c4e)) (q (w 0x2b043d8415f888e 0x84e2c4858f02eb 0xe3c0af84a915d2 0xd9c4188b3b0c4e) (w 0x117422f83ed08d2 0x190c3d1415f888e 0x1b0a128c7a10f2a 0x804142c2fd03e2))) (q (q (w 0x1e3448c829304de 0x14fc31d42d98f62 0xd341498251141e 0x20c416c84690696) (w 0x87c223845f08ba 0x177c18e86a685b3 0x1e3448c82b5109a 0x137e3258794887b)) (q (w 0xd3441782930f46 0x66c16c843d0696 0xc451081c3038e 0x117c0af83850056) (w 0x57e41880e9088e 0x1e545f8864b0f45 0x37c06e879b0f1a 0xd9c41882cb02be))))) (q (q (q (q (w 0x17dc007844708d2 0x71411380ac82bf 0x179c13786a9047e 0x2040a383cd091e) (w 0x1b844fb816d0966 0xebc08683930756 0x19c41a28b3b0c4e 0x1a5c34285870de6)) (q (w 0x3ac33286790cd2 0x20c4076846906ce 0x111c22e845f07da 0x2a84327881a8103) (w 0xe3c574858b0fe6 0x117c1f680810952 0x111c234836708ba 0x2b632c87a08103))) (q (q (w 0xe3c1e741478f2a 0x1e6c1b384a9044f 0xb3c1158322847f 0xb664408aa1105e) (w 0x290c11f85d508b5 0x1e8a1d5c4470a36 0x14fc550843d8c9e 0x51c1d581e317ca)) (q (w 0x20406f81010f2a 0x19a433886970d22 0x20c407680eb0b0e 0x206223846906ce) (w 0xeae06e837d08bd 0x3c223815f0102 0x4f405f83ce8103 0x121c08684250812)))) (q (q (q (w 0x119c2c380790856 0xd3c1b284c108c6 0x117c1f684a315f6 0x94205fc44708ba) (w 0x57e3cd85870fce 0x2fe04085f7017d 0x104c11e85131699 0x133c400815f15c6)) (q (w 0x19ac12886d7099a 0x111c07681010ce2 0x37c3cd878f01ae 0x57c519846c82bf) (w 0x57e06f878f088e 0x3b451a81bb15c5 0x6ee52180d701be 0x277c128c6710d6d))) (q (q (w 0x292428e85250bce 0x1234249837908b6 0x2dec2694413888e 0x1bdc389824114de) (w 0x1aec36c8aed144e 0x103420983cf0d7a 0x57c52181bb08da 0x1e6c3c780d7088e)) (q (w 0x10244f4415f81be 0x1e3c2c38937079e 0x23ec26941bb8f36 0xf3c35e8aed0dee) (w 0x6ec236840d126e 0x1e3432c87a11486 0x1e3c06b844702be 0x57e06f87950f36))))))) (q (q (q (q (q (q (w 0x6ee3ca86550f41 0x202c1e7441381be 0x147626684cf0bfe 0xf14246849305b5) (w 0x35c06f80ab0e1e 0x1acc26942db888e 0x104c28e86fd05b6 0x35c0af80ab0f1a)) (q (w 0x2043c7879b088e 0xb6e05f80df001e 0x104e3ca84cd0879 0x1e6c3c786b3079d) (w 0x10f41e084d2887b 0x1e8428e86fd0826 0x57c05582db0cb2 0x35c3c7879b0f2a))) (q (q (w 0x3c22380bf01be 0x111c1d540818102 0xdec31340818102 0x111c22e845f1062) (w 0x50c32b878c817f 0x12b43d080bf1442 0x217a05fc44708ba 0x374335879b01fe)) (q (w 0xd9c07580ed017e 0x2fe418844708d2 0x206a0afc3811251 0xb6e3d8824b0c9a) (w 0x89e1b38587044d 0x9bc100821f0509 0x246414981c3038e 0x50c16d82270062)))) (q (q (q (w 0x12ac25683af021a 0x37c22e845f094a 0x111c4188469017e 0x191450f87a0817f) (w 0x50c22d878d0a4a 0x277c0ff810b09e2 0x1afc2c38a2700d2 0x2f1435c83cf0cd6)) (q (w 0x1e8c26184c7088e 0xe6406b80dd0992 0x57c3c780bf0f36 0x50c27e415f888e) (w 0xb6c326878c85b7 0xf3c5bc845b07ce 0x37406b815f0156 0x1e3c3cd87a30732))) (q (q (w 0x130c26484c7088e 0x2ae040800f017e 0x3a413682cb10a1 0x206c08385e70c8a) (w 0x13c42c7858d102e 0x37c22e8399095a 0x2fc26480ab1606 0x17dc00784470102)) (q (w 0xbcc0bb82928103 0x18ec24788148157 0x251a05fc8010c72 0x190c428878904da) (w 0x1e0418e872282bf 0x2fc1c9863903fa 0x161c1138671091e 0x3a41f687830eee))))) (q (q (q (q (w 0x2fe00580ed01d6 0x24641498349124d 0xebc08680bf0062 0x1dd4165815f0f16) (w 0x1dcc06f845d08be 0x20c4074844708d2 0x2fe04085f7001e 0x89c25486590f11)) (q (w 0xdf43be83ed0f06 0x117c4188469017e 0x111c3b980df08ba 0x2fe040877d001e) (w 0xc414982f50965 0xf3c35c85870dda 0x3a40af878b099e 0x1ddc3ba82cb069e))) (q (q (w 0x117422f83ed0f06 0x2fc57d877d088e 0x3c040877301be 0x16c15b415f8bee) (w 0x246413681110e06 0x1ddc2c380250062 0x193c3c5417781d2 0x4e40bb83cf099e)) (q (w 0x3a40a98333026a 0x130457d815f069e 0x1e0c3bb877d017e 0x37c22e845f07da) (w 0x3c22380810ee6 0xf3c3678322817f 0x249c20781538456 0x9bc322878b0c6a)))) (q (q (q (w 0x50c48c87750bbe 0xebc113810d0062 0x12b441884690f12 0xfb405f8399094a) (w 0x1e0c06f845d08be 0x3c04087730eee 0xbdc5f5400f888e 0x57e0bf81c0817f)) (q (w 0x5de1be838f1769 0x292a113c2d30bcd 0x2c4c643ab8056 0x10f60da85548827) (w 0xcb4198816503f5 0xcb600582b10566 0x9e013802d038d 0x179a247c8df077d))) (q (q (w 0x27da29ec58f0b1a 0x18141e745958d2e 0x184e31d8639081e 0x1bba313c203038d) (w 0x18e431d8605081e 0x19604a80648c7b 0x181e30382cf0c71 0x19e62b885bf1351)) (q (w 0x12cc376838f0d71 0x1b6437044b387da 0xe3e1c783930d07 0x1a1625884a90db9) (w 0x2c6a221c2f10885 0xe540bb46878782 0x195c3d546a786ee 0xe45a446b38caa)))))) (q (q (q (q (q (w 0x1ade32c87fa8073 0x1afe0b38165055d 0x1b6e32286430f55 0x1b6e36d86b70f71) (w 0x18a4376c3ef0b3d 0x145c2df8bd68def 0xe5403683ba8fcf 0x1eac52e8794902b)) (q (w 0x17a429748498ff2 0x217e2b8852e90a7 0x217a456c2070381 0x1e64423885f8a2e) (w 0x2c0fd48478f2e 0xcbe005832e83f7 0x22aa391c00b0e45 0x2c18448ab8016))) (q (q (w 0x23ee005890e8613 0xc0a180c00b0601 0x2c42043038016 0x21a600588689083) (w 0xc1a19dc00b0675 0x2c00b43078016 0x76005801c802f 0x94a010c00b0041)) (q (w 0x2c0a742538016 0x936005824c829f 0x10da487c00b14f1 0x2c45a44378016) (w 0x24760058bc8916b 0x205a005c00b1755 0x1f9c3af49479402 0x1d7e0b2875d0ee2)))) (q (q (q (w 0x1fea4c6c2090b3d 0x5c39549d58c9a 0x27ae07b82b493bf 0x179a4eac9d50f55) (w 0x8944d649f784a2 0x186446b4a0f8452 0x27f633789fc91af 0x20211ac2351239)) (q (w 0x2bb41e740818372 0x116c50680d70702 0x28462238abd08ba 0xcd2509c64d0f5d) (w 0x52c4f0433584ee 0x284c19a88c093c3 0x146c223845b1422 0xcd600784c3098e))) (q (q (w 0x2aec0d68a111021 0xcd43dc82770666 0xcd626184c7001e 0x2e342068411066d) (w 0x111c22d8a0d0702 0x193c4a982429423 0x20407489d51426 0x289e1a182ae943f)) (q (w 0x287c2364a3384ee 0x116c1c08b8d081a 0x14e2238a1100a6 0x94434e81eb0341) (w 0xcdc2a1839b0ce2 0x1614128469d8a26 0x1a741ce81eb0452 0x117405e8aed0e36))))) (q (q (q (q (w 0x20422385e7157a 0x28ca0f5c2830a26 0x284c32789530576 0xf2c24981eb13aa) (w 0x14e0408053078e 0x1fec0f5c6610f71 0x14e19a800f00a6 0x37c43087d70731)) (q (w 0xcd6029864d0f1a 0x117406f864f0f29 0xcd619a8053088e 0x1e8a1e3c8c50f19) (w 0xf1c19a83cb918a 0xee2029c44700a6 0x25fa19ac40d0812 0xdd406981890afe))) (q (q (w 0x208c4038b3910c2 0xb1402984470c9a 0x2c5c3f74585801e 0x193e007864f01a6) (w 0x193c0698b17100d 0x11742c2800f00a6 0x19341e54585888e 0x277a2c2c585088e)) (q (w 0x2d3a327c021003a 0xa7234ec57f030a 0x2cfa4bfc16702c6 0x1d324efc57f030a) (w 0x34c5a9474d85d6 0x111c1e380810eea 0x117402985850f5a 0xf142694053888e)))) (q (q (q (w 0x191402943c18782 0xcbc126836089a7 0xa6c0c082790296 0xb143b880d30542) (w 0xc3c35b87db0732 0x14c22384d30796 0x8438144d3801e 0x34c4364585802e)) (q (w 0x284622383c70d6f 0x284250fc7a50731 0x2043ba8a1f0576 0x134c36d8447078e) (w 0x35c576405380a6 0x14da1e3c4470f32 0x18942cc85df179a 0x28464f68b5689a7))) (q (q (w 0x18a250fc52502f9 0x1242364a3385ea 0x35c2c3810b0cea 0xf3c51ac4470286) (w 0xbc50684c3098e 0xa32525c44708b6 0xf9c16d4a5d8bbe 0x210c223845b1496)) (q (w 0x3a53cc0531497 0x15d45964a7f8576 0xbb417986a8951f 0x2af606f87a09577) (w 0x102423681010779 0x283453c8b8d081a 0x1fba562c843088e 0x2b141c088070c96)))))))) (q (q (q (q (q (q (q (w 0x34c53c800f16a6 0x2b8e223845b1086 0x29fc31282eb0535 0x124c13b884301a6) (w 0x37c3ca4ae395c6 0xd0c0d689b69617 0x11b419b80e90f32 0x37c5c6840d0822)) (q (w 0x116c5068a790702 0x2b8c1e5800f1086 0x1bf41e049b7888e 0xe345ac83c70783) (w 0x11b42c383c0878f 0xfbc5198797078e 0x283453c89b7158a 0x210c223845b005e))) (q (q (w 0xf060078ae300a6 0x111c22d851b0ba9 0xf1e571884301be 0x119c5ac897d0f31) (w 0x26de3cb8447071a 0x161c53cc70f0b3d 0x37c1e389b708da 0xf1424983791732)) (q (w 0xbc506800f0782 0x14c421844708b6 0x297431243c195c6 0x20b24dbc525078f) (w 0x3c40d2871111f6 0x214435f82af01ee 0x1e24506c2770686 0x29fc1e088230102)))) (q (q (q (w 0x297446287a094bb 0x14da1e0c4470782 0x117252ec57f0b46 0xf042238a7f0d6e) (w 0x8d63048234958b 0xf2c52586431615 0x111c0298ac508ba 0x37451a40538782)) (q (w 0x245c11a83068783 0x8d613b8a3f12fe 0x34c22f83650731 0x111c0078a0d046a) (w 0x29fc02984ad0982 0xf2e0c48a8e846b 0x66c0d685470fe1 0xd0c2068411055e))) (q (q (w 0x123425887bf171a 0x1df453f827700a6 0x1fe2304c2350102 0x8d43048a358c82) (w 0x12c45c642358c96 0x2e32304c48d095a 0xf041cc4a4b891a 0x12b432087a0951f)) (q (w 0x14a562c23500a6 0x2b1426f4a4b9496 0x2d643e24235846a 0x6b43f84ac5871a) (w 0x9b42f18a3d0a82 0x19343d582f5051e 0x1034208846d01d2 0xa0c2238b0b0c12))))) (q (q (q (q (w 0x2043be87bf046a 0x7ea571c053095a 0xe62587c24f04b6 0x28d411a8b0301be) (w 0x44c0fd423595c6 0xc2409381230112 0x1edc2de871095c7 0x192c11a4b138f12)) (q (w 0x81c344817c846b 0xc431186650a4a 0x1b4414782930bbe 0x20406f80ed01d6) (w 0x2c6e5ac87ae962f 0x7ea596c1891785 0x23a459cc33f0672 0xcdc0cd8807056a))) (q (q (w 0x3a45a188110a8e 0x1dc4206841108da 0x144c5ab4b4984ee 0x29fc5a48b8e969b) (w 0x1e2c24684470f46 0x14c25684b10102 0x151c4084b49846a 0x3a415a819b035a)) (q (w 0x1034208846d0666 0x1f6c02984470c12 0x20411a878b057e 0x2d5e5ac88108c13) (w 0x111c5258b171559 0x14c25884ad0fb6 0x8d430487b905ea 0x22c438b46099692)))) (q (q (q (w 0x9dc18789bf0b7a 0x1ee441187a3057e 0x37c1cc86da9497 0x1f6c040878b1496) (w 0xe6611a86091046 0x1b6e2638a8f16f1 0x1fec30486551045 0x8d402987db0db6)) (q (w 0xec427c40538732 0x3c3208a0c846b 0x19143d04399895a 0x8d425683990f1a) (w 0x29fc15f878c8733 0xe6600783990763 0xf042c3838308bd 0x101c5bc4383888e))) (q (q (w 0xd9c0a1838309f6 0x8d41cc883108d2 0xc4211ac053088e 0x3b40bb431184ae) (w 0x117c075844708d2 0x111c06f88311606 0x8d449884ab094a 0x2d4c3f7417780a6)) (q (w 0x3a442a42358f2a 0x28141aa43839062 0xe0e029838286ab 0x11a442681ad0f89) (w 0x111c1c1883101d2 0x137a1c1c00f00a6 0xe0e0bb838314fe 0xe663f88b590fdd)))))) (q (q (q (q (q (w 0x11a41c6839306f6 0x14c2238b0b08be 0x2043be83830506 0x116a0bbc64b02ee) (w 0x742c243838d0a 0x16161c988108783 0x2d0c2f885790f79 0x9dc5a185848c13)) (q (w 0x1e2c07487a314fe 0x20c422384690102 0x1f3a2c2c17700a6 0x117c1c6839316ae) (w 0x111c234858501be 0x5dc040878b00a6 0x5de13b8b4280a7 0x2e8c2c38407079d))) (q (q (w 0x3fc06e84fb139e 0x20c42c2c3670992 0x111c029888b0992 0x1b6e43687b68c8b) (w 0x13245e0837d15d1 0x117c1f6888b06ce 0x111c322845d094a 0x1fd436e464580a6)) (q (w 0x202c26784cd06ce 0x14c2ff80dd01ae 0x21562c3851c8feb 0x3743fa846d15fe) (w 0x1c223fac053088e 0x25dc07882a3105a 0x19d43d7804302ee 0x35c06e827715da)))) (q (q (q (w 0x111c3fa87a50a3a 0x27d23fac053001e 0x52c007830d04ca 0x1c2407b898a940b) (w 0x604089811103f6 0x1d24150882d0246 0x1ebc1398aec941b 0x25dc46b859d173a)) (q (w 0xbac1518623043a 0x2d4c3d68385141a 0x128c1b285ff088e 0x3dc159427384ee) (w 0x38c07287090356 0x1eac0a6827704e6 0x11741b2851d140a 0x3c22387f508be))) (q (q (w 0x14c2ff880b0c8a 0x1e54330878c84e7 0xec432282730547 0x29543fc4273801e) (w 0xcb40788b128feb 0x6040c3865904ee 0x1f445894a058542 0x69413b89ab01e2)) (q (w 0x1f46502830f12c2 0x21624b0c0810fea 0x61c390824d018e 0xccc13b8a4d061e) (w 0x1d643fc88490b7a 0x9364b0814b0cc2 0xc3e007864504e6 0xad407b80f10e11))))) (q (q (q (q (w 0x28fc18381a5067e 0x27aa2dec74916e2 0x31c09a48498356 0x2ce44248709018a) (w 0x1d245e189bf0302 0x16f40a6831704ee 0x3c18787ab0f6e 0xc3e13984c10c8a)) (q (w 0x191418781470f19 0x51e00783b104e6 0x19ac364868505b1 0x13c1b380bb01ba) (w 0x17fc31a840f1062 0x9ce223805308d2 0x2043fa82c50fa1 0x51c322827301a6))) (q (q (w 0x14ec3704273801e 0x2f6416a88d70bce 0xb562ff86350c0e 0x18d4207836502a5) (w 0x1b6416a844708d2 0x11a431a8365081e 0x210c25884a908be 0x14c22385ff105e)) (q (w 0xb14322824c82a7 0x51c1398153001e 0xc740748592849b 0x34c36d882f1062) (w 0x31c17481fa84e7 0x212415a8709034a 0x26fc0c08b390016 0x16f413b87491786)))) (q (q (q (w 0xc1c59c886e8017 0x3a40058315018f 0x54c3db87491062 0x14c12683b104e6) (w 0xb62005c147001e 0x19ac23486c9047e 0x20c407685871016 0x2b43c784470bfe)) (q (w 0x8fe3c680d701ba 0x1e3411f81530159 0x19140a3800b0f2a 0xe3c2f3400b80a6) (w 0x51e1be8bca815b 0x54e07880f70e41 0x54c0bb83930fe1 0x13240078a7f0fb2))) (q (q (w 0x54c063423f80a6 0x1d645b88a3f122e 0x5dc3f840c784ee 0x1a7c236835f01d2) (w 0x31c3fc851d047e 0x2042238a7f046a 0x14c26487bf001e 0x35c06e8674818f)) (q (w 0x1a9c1d7850c846b 0x13341ca823508be 0x111c23683670a3a 0x21b4407423f80a6) (w 0x2012139c177049b 0x7fc1ac42c590da 0x5ec082820505b3 0x1a241f48a65077e))))))) (q (q (q (q (q (q (w 0x8d4332845b079e 0x3741ca86a7058a 0x1334040844701ae 0x29fc5a98367099e) (w 0xd3c005800f00a6 0x8fe223846d047e 0x2152187c3ed0ddd 0x14c08080dd165e)) (q (w 0x44c42b438f847e 0x265c47d81230542 0x21541c2897f029a 0x210c22f84a306ca) (w 0x14c2608447071e 0x29fc11f80e9018e 0xb4435a40c7801e 0x18cc31785e706a6))) (q (q (w 0xd7c19b85130d2e 0x111c07f82c5049a 0x3ac53f84670102 0x117c1b2830e81ff) (w 0x5dc06380ff1086 0x8fc0748a7f16a6 0x1324007800b088e 0x31e02984cf099a)) (q (w 0xd3c07580ed028d 0x117c1b284cf099a 0x31c029844701a6 0x11b402283ba818f) (w 0x8ac2dd40ff872a 0x17fc25480ac847f 0x161a056c367088e 0x202c25483cf01ba)))) (q (q (q (w 0x116c23483670bfe 0x14c418844708be 0x117c0698272849b 0x93422380e914fe) (w 0x2f0423488310726 0x24ea139c053088e 0x1a9c2c382510dbe 0x9cc075837d06f6)) (q (w 0xd9c0ae800f0726 0x20c42238469009e 0x31e029800b018e 0x11a4550840f0499) (w 0x6ea126c053088e 0x1e3c07f82350a3a 0x14c22f80c70992 0x161c23640ff888e))) (q (q (w 0xddc2ea83cf158a 0x3fc3c7844706fa 0x2043b984cd099e 0x156207fc0c700a6) (w 0x2e6c2f385b50a22 0xfa40d68ae90c0a 0xe343c783bf0f8a 0x944379868708d2)) (q (w 0x161406e8101046a 0x117c22d824d0176 0x31c04087730f1e 0x111c234804f02ba) (w 0x14c00580ff1062 0x2c56285d48017 0x1dcc22380ff08d2 0x2c02005c081018e))))) (q (q (q (q (w 0x3fe00580c7888e 0x6ee31b8bc706a1 0x93659c88db03f5 0xd42139c6611325) (w 0x9c405642c59416 0x2b61bd83650d4e 0xdf4056885508d9 0x111c2ff880b099a)) (q (w 0xc450f40ad86ca 0xbd43118293040e 0x2c05680fe85a3 0x111c00588c500a6) (w 0x1334264830e815b 0x3fc1b28053099e 0x111c00588c5015a 0x3843358684815b))) (q (q (w 0xd7e22f845b01b2 0x1b1c16a82d10645 0x1a1435d86d90d1a 0x17fc40584590952) (w 0x2a84207835f0456 0x111c5818469009e 0x3640708ba685a3 0x220422e8b610c0e)) (q (w 0x2a84027822b05a2 0x20bc581883108d2 0x14c04084470bfe 0x203a168c0ad0016) (w 0xb560d687af0cb2 0x12cc16a860513b5 0x2e6a16ac4ed06ca 0x12cc190858714d2)))) (q (q (q (w 0xdf41f683650c7a 0x11a40298bc10726 0x13b40568831088e 0xe3e58d896486bf) (w 0xe4c1c782bf05a9 0x11a41c680e908b2 0x14c418835f088e 0xb4607f82d1015a)) (q (w 0x2ba216ac9690c75 0xe341c98399094a 0xdec22384691782 0x3fc1f6836506fa) (w 0x24c402980ad05a2 0x5f2005c00f0016 0xfa41dc400f840a 0x3c40bb880880a7))) (q (q (w 0x940d087010a86 0x7bc24a82510d36 0x1f2c2c6858b03da 0x1f62056c79b0f06) (w 0x2e605c870101ca 0xe6c3ff8b591011 0x5ec23686e3071a 0x2b4347800101da)) (q (w 0x2e43c181e7092a 0x179c31b831d1092 0x16342c5858f088e 0x1e6c53f80810f06) (w 0x150c40440ad8016 0x16342c5819b035a 0x3fe1bd85268173 0x2e1c4048b590ffe)))))) (q (q (q (q (q (w 0x1e0c2c6858b0b12 0x289a0d0c0810016 0x206c04087830172 0x1e6c53f8277015a) (w 0x2e415940ad8016 0x2c3c1883101d2 0x19843f941e78102 0x188417a84ad0f62)) (q (w 0x9462c785890c46 0x206c31b831d055d 0x2e42c5858f0c86 0x289c40d42d18f06) (w 0xb443f9435f8992 0x2e4128881706be 0x179c13680810f06 0x111c056858d0b1e))) (q (q (w 0x179c13681e70016 0x2c2c684470b1e 0xe34413846c83cf 0x179c05c826d0342) (w 0x1e0c2c684470b1e 0x18dc18e800b0102 0x162c3f986431036 0xafc3d88ac1102e)) (q (w 0x2b4040878303ce 0x68600585890b1e 0x206c08380e91479 0x9b40d084c909e2) (w 0x37c3c188c50172 0x111c2c785e70102 0x2b600580ad0b1a 0x18d40748a3d1035)))) (q (q (q (w 0x9b405c80ad1062 0x162c2c784470bce 0x20400587830b1a 0x3dc07887d48017) (w 0x2b632887a08103 0x111c418858508d1 0x79e10489fc8343 0x12b44a042518456)) (q (w 0xd7e5e881de85a3 0x8e420d81fb04b6 0xad42bd883d0f7a 0xe3e159827d0be2) (w 0x2dfa1ccc1851249 0x170c2a943b18946 0x11b625a87a687d3 0x43e0fd8611021d))) (q (q (w 0x1e9a24ac14511fd 0x195440f44b389ba 0x147603d89ee8a1b 0x150e2d1857f0a61) (w 0x14c22acc4ad1385 0xfc3b345858ece 0x7ea01fc5330a62 0xa6c15082790302)) (q (w 0x96428e45bb91f6 0x39407187108a3b 0x18be07187208b7b 0x18f625a84b90041) (w 0xfa321c13f107d 0xe4c40685170aea 0x11b625c846c8aeb 0xef2322c5170a85))))) (q (q (q (q (w 0x2c3c1af468f80ea 0x182413e883d0836 0xb121afc1ad1686 0xdd44e542c58642) (w 0x1ad62da85568d4f 0x1f521c7c1ad071d 0x2ce445a46c98222 0x1b8e01889c48db7)) (q (w 0x1512379c96706dd 0x118c242446788ce 0x3c407b87108ecf 0x1f2e2e88bbc8f8b) (w 0x1f4625884a90cfd 0x1b6a290c52108bd 0xb2616483330622 0xb22188c7370b3d))) (q (q (w 0xcfc15b42c98296 0x4be09780b28e6f 0x7623ecc2f50da1 0x203a3fac16302ca) (w 0xd141394827904a 0x1ad61c686b49087 0x2032424c6570f69 0xbcc0be4855904a)) (q (w 0x117242bc28f0522 0x2122187c45f061e 0x69415b41d783ae 0x14bc59c890f0be2) (w 0x11741ba84a313be 0x111c2bf85a308be 0x3a440180df0ed2 0xfa40fd41d783ae)))) (q (q (q (w 0xadc2f8827d10b3 0x814142486d9672 0x22d621883bc90df 0x150a1c7c2c3071d) (w 0x50459548c582c6 0x51e1b2814691af 0x1fba46dc07906b5 0x1d72492c77d0ad6)) (q (w 0x5a43a0856b11e6 0x1912479c55b02c6 0x14dc40146458312 0x9b45cb89269277) (w 0x21c429189191062 0x249e06f800b0992 0x1eba4b0c5690015 0x254c49349658ac6))) (q (q (w 0x2c2ae87af0ad6 0x1ed430b804b0d66 0x249e32b878d0ca2 0x1ed44e1c56f0015) (w 0x17624e5c6570ca2 0xfd448785c3049e 0x14bc0c5838907f6 0x1ebc28b83990a86)) (q (w 0x168c4e587750ac6 0x1ed4005855b0e92 0x195c49387ad0ca2 0x1eb432287ae849f) (w 0x1ed400585690ac6 0x272c3ba824f0ca2 0x9544ad424f8cae 0x45404887a68b87))))))))) (q (q (q (q (q (q (q (q (w 0xa42493c123024e 0x2ce4572495b84e2 0x82c29849cb8382 0xc7c4b449db86ba) (w 0x7ea4f7c6390c6a 0x17a430689fd94ea 0x281659c81388c1b 0x111c5db88151709)) (q (w 0x1f4c409837b0ada 0x283632a87f6902b 0x16d43754815902a 0xe241fa84bd0bb2) (w 0x14c44ed83190082 0x15c428b835d0a5e 0x132442a84c90b46 0x111c3fb86411042))) (q (q (w 0x1e7c3c388151006 0x2b5a40ac6550ca2 0xdd44e248558ae2 0x287e59c872293b7) (w 0x1ce039813f0219 0x253251fc0690215 0x9bc33f4a4b8286 0x29560d98736949b)) (q (w 0xa322e3c5c70e8d 0x127c22a4a6982da 0x9f445782e9019e 0xba603681c4819f) (w 0x23120bbc2bb02ed 0xda44e0449f82d2 0x7a610181e8915f 0x43a423c617108d)))) (q (q (q (w 0x25fc2dd410f91f6 0x22ae4bf88aa8b77 0x184a1afc57906bd 0x92c471461386ce) (w 0x238e2af8b88918b 0x184a28ec1490a39 0x4fc58e46138496 0x27062f682b692ff)) (q (w 0x75a259c4d70965 0x1e7c22387f717be 0x75e32a8651102a 0x2d641af841b0f09) (w 0x214c315435f9752 0x93a40ac4a306ea 0x214e32887f71496 0x6245a985751115))) (q (q (w 0x20842238b3b1006 0x214c3c381d70ca2 0x14320ebc6510fee 0x75e0eb86510c2e) (w 0x143659c89850499 0x4d20ebc64103ad 0x5c41484575822a 0x204c0d081d690a7)) (q (w 0x19443fb88210992 0x11720ebc6550c82 0x156c2238871102a 0x1fc240ac1d70016) (w 0x6824c2c77d0aca 0x1dfa53fc4c90496 0x2c547c56f0ad2 0xd2447e4aad83ae))))) (q (q (q (q (w 0x2b162b7878a91fb 0x231256bc1d70016 0x132444586eb081e 0x18ac2fe824f088e) (w 0x1d862d1876095cb 0xdd40ad83070c1a 0x145c53a85a30a5e 0xc1e3208ad682b7)) (q (w 0x844572856f0ef9 0x128c42a853903fa 0x145c297837508b6 0x2c2ad8aad0b46) (w 0xc1e0eb8307088e 0x156c479815b1559 0xd7422381d70016 0x2c2ad8517060e))) (q (q (w 0x56e55685a303ae 0x2b42183c5f10561 0x56e0eb800b02b6 0x18361ba83170ec1) (w 0x1f720adc65502b5 0x1d860eb800b0c82 0x1ef4074838d1271 0x2c2ad81ad10da)) (q (w 0x201c2ae881091e7 0x216e42d87f0955b 0x18ea3fec5630ff9 0x17c42da82b7063a) (w 0xe3407485550aae 0x11ae264888b08d6 0x111c0d689610fde 0x1d840ad800b0ab6)))) (q (q (q (w 0x25840eb4ad783ae 0x2bb632a8ad695cb 0x2bb457287fd0015 0x127c4794ae583ae) (w 0x2b940ad85170732 0xe660eb800b0ab6 0xdd4149816b14b9 0x111c40a845f05d6)) (q (w 0x1c5a24fc5a302b6 0x37c24f481581ee 0x158c3cc449f95ca 0x2c1cc849f11e7) (w 0x15a43f7439983ae 0x4341d7888a893f 0x93c223814310e2 0x1adc0eb800b10b6))) (q (q (w 0x1d841cc815b0576 0x17a430641d795ae 0x75c0c4854314ba 0x56e1cc815b088e) (w 0x154a0ebc5690ff9 0x5940b487710b7e 0x8400b8372849f 0x19540ad4399803a)) (q (w 0x1dcc2b6879682b7 0xa4c0bc87788c1b 0x11c0d140ab8156 0x1ade13682b68347) (w 0x287a3b0c23d14e5 0x10dc05847fd90f6 0x4e2094c1150252 0x7ea21bc4dd0136)))))) (q (q (q (q (q (w 0x6b450a422f845e 0x28560f485289117 0x16d42ab883d17b5 0x177441a8635063a) (w 0x1ef2235c4c908d6 0x4a250fc37306de 0x219a094c083029a 0x5e60bc8b7d06fe)) (q (w 0xdfe0d6857908d5 0xa4a433c26f051d 0xd4a16cc2f305b2 0xda42344a5d8286) (w 0x19a42ca4a7386ce 0x41608283be8b2b 0x2a92334c0ed147d 0xc7c5374a3f81da))) (q (q (w 0x2b8a552c35906a6 0x2540584ad78292 0x2b962f0846895c7 0x2bb60b9856d038d) (w 0xaba57fc0750e71 0xf8c1b84ae195c2 0x24361c9890c87c7 0x1d1212ac25503f5)) (q (w 0x7c43654a97952e 0x2c06037894283e3 0x206a589cb6909f5 0x13245894b178496) (w 0x8fe11f86349627 0x11ba58dc56f0ee9 0x20941c985e11422 0x2cbe320881a9657)))) (q (q (q (w 0x1502053c0a706b1 0x19c2232c5e108ca 0x2d042a249439286 0x3c440a446588ca) (w 0xfe41fa852e902b 0x2cee2b487ac87f3 0xada5a0c5631021 0xc1e2f883070396)) (q (w 0xada5a4c5e31265 0x1c45424b5781ee 0x3b41cd846e950b 0xe4c22781ce8737) (w 0x2d865f489dc839f 0x2f8a5abc1b516ad 0x1d725b3c1ad0576 0x19444244b698ad2))) (q (q (w 0x92433786ac96df 0x2dee21683bc8d5b 0x251a5c1c49b097d 0x251e5978817095a) (w 0x1fca597c64b1035 0x205a4a3cb2f128e 0x37c5254b2f8ca2 0x2e1e061827a970b)) (q (w 0x1e6a5c4c5650a81 0x514173417582ea 0x26a62e089a8828b 0xbac43282f50f35) (w 0x205c32f87b113f6 0xaf416081748cbf 0x1c0407e805f17a6 0x2ee42c785890cbe))))) (q (q (q (q (w 0x28b20bac8170906 0x1e0c29980790ade 0x152440481ad0a96 0xe342f982b70336) (w 0x16342c5847f08f6 0x15bc1a381c48907 0x1e0c3d8819b00f2 0x9dc2c989f1056e)) (q (w 0x1b3c37e4549863a 0x7bc1e484d10646 0x162456083cd03da 0x3ec2a441ed8b1e) (w 0x188c55081ed0f36 0x162c2c78589135a 0x204c40b89470fca 0x5d627687e502ea))) (q (q (w 0x5d20f6c3a90901 0x158c40441758caa 0x5d205cc1ad0172 0x1c020bac7e509b6) (w 0xac20f7c0f501fa 0x163c31b831d01f6 0x191440443c98b16 0xf362b785630f06)) (q (w 0xe3403c8a6d0905 0x11ec23f87830bde 0xf24260831d0576 0x12241e68b170c6e) (w 0x18b42c5858f1026 0xf3607d865104ee 0x7be15d88b703dd 0x20240cd855f131d)))) (q (q (q (w 0xaec0f78b430566 0xf343ff80070f06 0x1f943f982770b16 0x9dc15e83c883df) (w 0x26b42a489fa8793 0x205c07d83c91026 0x7be3f2858b03de 0x17cc1e4c48908f5)) (q (w 0xc742fb80b9056e 0x13042c5858f0c6e 0x2e63168b1701f6 0x13cc1e6c0df1299) (w 0x15bc3168b170856 0x1526244847e8907 0x2e43c18483071a 0x17dc58b84c101f6))) (q (q (w 0x7bc3cd87f30c5a 0x2e64a387e502ea 0x120e3cd83cd0f05 0x53c40b82eb16d9) (w 0xccc158827d0ca6 0x50c39a87b10582 0x1d8c07d84830282 0x53e3cd80df1026)) (q (w 0x1ec2160cb31165d 0x1d8c07d82c10592 0x53e409879b029e 0x2a6a160c88908b9) (w 0x2e40a742c98982 0x251c0ba87f303de 0x196c3fc40b98fca 0x2ad42048ae4829f))))))) (q (q (q (q (q (q (w 0x7be13081fa82eb 0xe9a241c58316c9 0xacc2e0847312ce 0x295a2a5c5530aaa) (w 0x26e22c7c37b0abe 0x434147804500e2 0x2e541654645820e 0xadc15881a50466)) (q (w 0x18c15b465f867e 0x1bf60ad87928d9f 0x1e4466821f038d 0xdec52b473582e6) (w 0x222650581c48ec7 0xea2466c15b14ed 0x193a4a3c415003a 0x3d41b6498f8876))) (q (q (w 0x1ad423449b981fa 0x90455446b59542 0x2be452486a493e3 0x19e403187e6945b) (w 0x29a617c8a689553 0x17ac2fe823708f5 0x2b9625383ce846f 0x1ac426488bd1746)) (q (w 0x1a84363832b0bfe 0x22ba195c1430d56 0x118422e80450056 0x1512597c107021a) (w 0x2dd408580470092 0x2e3e2f98478971b 0x2e4e1b7837108f1 0x14ca5cac00b0f51)))) (q (q (q (w 0x16d442e4b9d8ae6 0x4fc1734ba5832e 0x3a406988aa85cf 0x14da5d3c10b021a) (w 0xa3c0b585df112a 0x17325d5c2f50526 0x280a1fac3d107ea 0x17362ea87730c1a)) (q (w 0x2ed60b281690aa9 0x215258ac57d1629 0xfb40294bb78b46 0x212e42584d080a7) (w 0x14d2558cab51561 0x58c4c845af8b5e 0x103433f499182d2 0x1074210876a956b))) (q (q (w 0x36451244218272 0x2896225845c8ed7 0x9a41b04bc381b2 0x2f2620a83a8978f) (w 0x2a5c22e82eb1215 0x58c0b3829d01a6 0x58c4954a978e8a 0x1a54400492b82d2)) (q (w 0x5940b383f29797 0x37c45d4bcd863a 0x37c33d87449177 0x19ee0b1816701a6) (w 0x18762ef861d051d 0x28f25e8c31d0f99 0xccc15b4bd381f6 0x3ec2864bd781f6))))) (q (q (q (q (w 0x35c06e867097b3 0x2f7604c830297b7 0xd52105c20b041d 0x9aa107c5131266) (w 0xb5c3e081bf03fe 0x34107835906a6 0x2ada107c5130006 0x1c6c344817b037a)) (q (w 0x2774355866f0bfe 0x2aaa0dec2d30006 0x14a2135c5131266 0x9ac4ee81bd0c36) (w 0x124c10782d317d2 0x35405e85e70a7a 0x2f6289810b020e 0x6f60ad84ad1045))) (q (q (w 0x73a107c26b0cfd 0x13e20e7c07100d6 0x2054159426b978a 0x10b425784fc85a7) (w 0xd561cf89a885af 0x230a294c5671219 0x9f40fd461b8afa 0x107c23f432d865a)) (q (w 0x134085441f8836 0x80c1ac47c180d6 0x145c2aa48158412 0x24362b7896a9187) (w 0xb7e09082df024d 0xa4c5d58523100d 0x2c438855b06ea 0x148e17a80df1042)))) (q (q (q (w 0xa4a555c5171739 0x193a55bc20103fe 0x105e24b841707ee 0x25fa5cec4b70c9d) (w 0x3cc5c94be3846a 0x1512079c33d01f2 0x263a5c9c5130ace 0x8041a9498f886a)) (q (w 0x2fa61cb83ba97cb 0x217a5f5c65d0f3d 0x2c8c1d44bed8b4a 0x1ac3354ab99572) (w 0x122454d4b2380e2 0x17dc20a84171537 0x1e525f8c6fd09da 0x2e745f8850b8a16))) (q (q (w 0x122459e4b9d87ee 0x233e25188ce967b 0x2f7409b4bf18f2a 0x98c19982bf06c2) (w 0x1c9c0a1878d0e8a 0x126c5f8813d0282 0x2e7420b83f7097e 0x15bc3b94bdd8f2a)) (q (w 0x2aa41d34bdd97ba 0x12d44c74bf18cf2 0xe343474bdd97ba 0x1264005879308f2) (w 0x1414220898f0e4e 0x14165ee8417084a 0x291a16dc2db0f19 0xdd42ea87730ae2)))))) (q (q (q (q (q (w 0xee421580f30b32 0xb6c32687a311a2 0x12243a28479071a 0x1e845ee87950932) (w 0x17dc21284a3082e 0x14145ce83f7097e 0x1416005879285b7 0x4ca16dcbdd05b6)) (q (w 0x1d6c5e48061012a 0x10e4327849b0932 0xfdc20b81410e4e 0x109416d84fd027a) (w 0x2f74282850b0946 0xfde0a189f885b7 0x1e340a188cf0a15 0xb6e16d850b17d6))) (q (q (w 0x193a20bc5a710bd 0x14c224cc4e309ce 0x23c201449b9392 0x1a3e2d0845e8a17) (w 0x5fc1be802d08bd 0x27260ae82d4919f 0xd52494c3771251 0x8fc31c43558ae2)) (q (w 0x18d420783b8847f 0x42a207c4cb084e 0x2f62523c04f09ea 0x109c27b4b9d8292) (w 0x2a825eec4cb17b3 0x2204167862104a2 0x4c2128c5ff105e 0x1ec39581110196)))) (q (q (q (w 0x32e04c85c3151a 0x1caa2e1c07d13c9 0x7ec14085c3130e 0x116a065c7450196) (w 0x2f5a140c0dd115e 0x17e02f847b0be6 0xaca128c14304a1 0x1c9a2e1c27f01ea)) (q (w 0x2fac45f48ff91fe 0x15fc2ec48bf8bee 0x2796102852c930f 0x13e25f9c9330c6d) (w 0xbdc191425184a2 0x2a8411586070cfe 0x1b6436685ff0c72 0x2fd60448a5e8d9b))) (q (q (w 0x20c5468aa703dd 0x20fe0a0883e83df 0x14ba5fbc0950165 0x83a183c537060e) (w 0xffc1c4420f9132 0x101c0ba403b8076 0xb74106822e82eb 0x15ec3ab88f8841b)) (q (w 0x8be0c381ad0576 0x20f42ab8477056d 0x2d0a1ffc579035a 0x20641f9447781f6) (w 0x11ec23f85f3071a 0x1784508455781f6 0x2a522bdc46f08d2 0x19da3abc3a70832))))) (q (q (q (q (w 0x19de13b829b0552 0x6cc3a38239056d 0x145c4d285548473 0xa6a44cc4530032) (w 0xa9613b82dd054a 0x20ac14a85850a65 0x17ac0098517019e 0x154a009c0cd08a6)) (q (w 0x32400982a51132 0x3d41d340138a2e 0x15542a982b70836 0x4c2fa82e30032) (w 0xfa064c51704ee 0x19dc062882b052e 0xb9417082e30192 0x9dc28b80130bea))) (q (q (w 0x6cc56a81fa8027 0x326009801f0a2e 0xacc0fd8297169d 0x7c13b80c50472) (w 0x31628b80c90026 0x63c2988217053d 0x3240628859019b 0x9dc28b801f0026)) (q (w 0x7ec22a89948027 0xfc2d383db053e 0x440c98531074e 0x1db40b18bb6818b) (w 0x6d4062836e8193 0x154c2a8874702ca 0x31600982770a2e 0x145c0c7803f0199)))) (q (q (q (w 0x173c297403f84ee 0x11541ea8389019b 0x18415b82e30bea 0x9dc28b81b50aaa) (w 0x332067c0c50026 0x4c28b80cf06da 0x33e01f81fb018a 0x33c0c985cf0a61)) (q (w 0x1552067c0c50a2e 0x6cc2e482390f0a 0x31413b8517019e 0x26b45cb8938819f) (w 0x1d545da80c9071a 0x16d406781650ebe 0x9dc29c851b018a 0x33e03c8b10818b))) (q (q (w 0x5a11cc3a50879 0x3341b683870b82 0x6cc01f81fb110a 0x9dc2aa8551176a) (w 0x145c06282390026 0x5c44289fc819b 0xdbc0c98533070e 0x8e40098277007e)) (q (w 0x314066839f0a2e 0x58c4958b268027 0x4e28b8013002a 0x64c00b83870b5d) (w 0x4e2b88012807f 0x3160c78315053d 0xcbc180818f13a5 0xa5607e8982819b)))))))) (q (q (q (q (q (q (w 0x1e7a152c15b0ef5 0x56c3f442dd8a0a 0xb964b982b685c7 0x88c208848d111d) (w 0x27ec1a886390c6e 0x17fc56083f10c2e 0x21a2180c2f51102 0xfac33f443d84fa)) (q (w 0xd641a986290442 0x79a22acaf91492 0xfc444641e7859e 0x17fc44086230376) (w 0x10442ff8625091a 0x1d7a0ddc9ad105e 0xa7a282c5690ac6 0x37c22c87450e9a))) (q (q (w 0x5a40b1816701a6 0x112c5ef416986ea 0x1a24348866517b6 0x11822d7c06b00e2) (w 0x80c31142818502 0x1cfa2e4c2f706a2 0x18a602988d107d6 0x20bc33bc22b1541)) (q (w 0x1d1e08981368e7f 0x26a221bc151086d 0xcc4066474d8ae2 0xcc62b488dc819b) (w 0x79a210c4eb0841 0x162c5ea41e78b12 0x14360a4850c89d7 0x1f221fac3fd07e9)))) (q (q (q (w 0x3544ad43fd94e6 0x73e03c81ce8ebf 0x2e323c2ca011459 0x92c36647c98aba) (w 0x115650084548497 0x2012366c563101d 0x2eaa42cc80f0aba 0x1e76005855b0f3a)) (q (w 0xdd422c84d31465 0x84409344d385ea 0x179a108c03905be 0x24e418e80e90d6e) (w 0x1ade22385ff135a 0xdd407489df10d9 0x2c2ad88711272 0x1db45ac838d035a))) (q (q (w 0xdac341488d82b6 0x17fc35b880b0b1a 0x111c23484cf1736 0x148e29187b88b1b) (w 0x14da44cc565101d 0x1a9e0c48b530d4e 0x1a9c17585990391 0x2d4c55e46a7965a)) (q (w 0xbdc12248dd81a6 0x6a415d85ba848b 0x10d621a84228353 0x14f629e86830bcd) (w 0x145c1e581890b09 0xe342da86b68797 0x22322c2cb591752 0xafc29145bb91ba))))) (q (q (q (q (w 0x56c231882306be 0x16d42c685ba86bf 0x56c5ac8ba9071a 0x17dc1af851b0a72) (w 0xd7e32581af0036 0x133436c86e10b09 0x17fc40586b51782 0x1e6c3d187a10f1e)) (q (w 0x56c0d783cb06be 0x192c005855b088e 0xd7e28d80110a72 0x1dca1e5c56f0f11) (w 0x2d5a291c56f0026 0x9b43ce8b1b0666 0x11741b284a90a7a 0x202c28d853910e2))) (q (q (w 0x56c1e58afd0bfe 0x16160058523088e 0x133414389fb079d 0x1c6c36f823f0bce) (w 0x148c2c28b0302b2 0x111c2ff880b15fa 0xf2c28d80430a72 0x2b14005815b06be)) (q (w 0x566325800b06be 0x5dc18e8301133d 0x198407b8b570f5a 0x9b43e18a8f0a72) (w 0x14e42b487c30a7a 0x133457e85ff1016 0x26d42ad84470d6a 0x1f7454781af02b6)))) (q (q (q (w 0x5660ac800b0c96 0x24e429e80c1028d 0x21c422e83ad0952 0x2c2b4880b088e) (w 0xf3c266823e82ef 0x8d40bb42878e36 0x15a43ff87c3050e 0x17fc405844715fa)) (q (w 0x2c3ee815b136a 0x24e2143c64b0a72 0xa1c1afc39501da 0xe564458782850f) (w 0x17fc438836502ed 0x148a0bbc44715fa 0xe540bb80df1116 0x145c29c855b08c6))) (q (q (w 0xa1c0ac800b0ade 0x222c3c5435f86be 0x156c231856f06be 0x145c0ac864b0016) (w 0x222c1e5435f850e 0x156c143851708c6 0x56c1af81590016 0xd3c076817682b3)) (q (w 0x202435388f301be 0x2b442ad84470ac6 0x2d040ad86cd03ae 0x566325800b02b2) (w 0x5de300848d0c49 0xa1e04885ad0805 0x7b600c80f503d9 0xd3e3da81590f51)))))) (q (q (q (q (q (w 0x1f8a1afc4411539 0x1034528436582b6 0x102c2048aa0872b 0x9f434e81fa8797) (w 0x8ac2a3440b8be2 0x2c8c5f4422b844a 0x112c55886dd115e 0x13b40a7453d8892)) (q (w 0x163645d88048b0b 0x16b626684cf028d 0x259c23a45bb95b2 0x1a0e15e88aa88eb) (w 0x203a2a5c1ad0a95 0x1db43eb838f05aa 0x1fe441184c908c6 0x56440f42d58b0a))) (q (q (w 0x205c0d0438f8b0a 0x6861c787f90992 0x2c43883b70219 0x12945334585903e) (w 0x20c427c804f080e 0x205c2348ba309f6 0xe3c3fc84470fae 0xecc49c46a781ba)) (q (w 0x25c00585870216 0x37435384c70986 0x111c3eb88170b0a 0x25e40f838f0ff2) (w 0x50c1d9c62d0095 0x25e1c787f9012e 0x2c43883ad113d 0x6841c787f9103e)))) (q (q (q (w 0x1fe204bc0971046 0x23ea0d0c38f1626 0x161614d83ad92ee 0x209a238c471012d) (w 0x132404b84470aee 0x118c155838f0ff2 0x25c45380ad057a 0x2af452542ab871e)) (q (w 0xaac141838f0ff2 0x17ea155c78908e2 0xbb416a46a7857a 0x7f436c880106a6) (w 0x3a425586db0342 0x13245d8810709f2 0x205c0a186471046 0xe3c3fc876d0fae))) (q (q (w 0x11c406f82ab012e 0xacc0d585bc8343 0x2b413b82ab058e 0x1f1216ac0970342) (w 0x68405682d501ca 0x2dc43e242d5812e 0x2b416382d51156 0x25e15580970342)) (q (w 0x68622884e30eb5 0x1174224844b028d 0x9dc159414788c2 0xb562ae8a568557) (w 0x11845ef83f1115d 0x288c293438f86f6 0x12a425888de88e3 0x42c02782348b7b))))) (q (q (q (q (w 0xf3c46f813f00e6 0x290c49b89e9080e 0x1e41bd856d019e 0x1ad432d87e88d6b) (w 0x1c3ef87e50f76 0x1ad628d88bb0f26 0x1c35bc6550fbd 0x1fac28d88bb0f26)) (q (w 0x19843ef46b58d6a 0x22ec3c9851b000e 0x27e235ac6b50f52 0x111c0a1845b07ce) (w 0x1b7e3c986fd012e 0x1e6c334866b04d5 0x35c36f81430f1e 0x1e4c223845d01ba))) (q (q (w 0x19a64ce879684d7 0x119236fc4c90e7d 0x17f449a44658bc2 0x10b41dc83ef0c42) (w 0x1e6c38986bb095e 0x130c26384c10f1e 0x19a21f7c4c90f46 0x66c3cf82cb0d3a)) (q (w 0x2704323864d10a2 0x24d42f485ed0c22 0x1e8c26087450686 0x3a410e83930992) (w 0x102c3b945ed92fa 0x66c0ce8797056e 0x17b42da854711c6 0x158c1c98745043a)))) (q (q (q (w 0x102c32682ca8bdb 0x66c3cb82b7109a 0x16d42e2854711c6 0x3a42b185f70e8a) (w 0x1e8c1c9834312fa 0x20644e045c58992 0x17141f78935073a 0x25f407483430bda)) (q (w 0x118c37e87a10ac6 0x1e8c26384c10726 0x2c8c5bd43ef8992 0x119438987150d76) (w 0x132426384c307de 0xe4c2b1878f0f36 0x13d412843ef889e 0xbc2bd839d129a))) (q (w 0x2ba41dd86990e32 0x73c11486dd0db2 0x2d6c2a08175085a 0x11bc45085e1089a) (w 0x1e3c3cd83ef104a 0x1bf43d083930ac6 0x17588c6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1026920227353051177),(5,8121024599),(7,10773348932546904498180),(9,15504023733),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,468400752277233669),(28,98967322140813),(29,1613965),(31,76473007717344430653874309),(37,8456732736),(41,57180846399558),(47,8191327264457006170247),(50,7305658333200229924999),(57,35736879530001),(59,69826370871355),(64,136349576364152),(67,62871706577752443080212613),(73,4612176961917619044372),(75,16912449623),(79,8301967182757513920662),(80,68010157747887788702957702),(81,572024229798330447),(83,2988665306904222900233),(85,2150185501824687082370019671310342),(86,136901278269492),(92,876630),(94,17282053283485685419283165918626234387),(95,563017030409134125),(98,9335083925129450070164),(99,5839028277),(100,127008962273404),(101,34563781993945026580072813165427171380),(102,1031430430359199906),(103,66525151658025),(104,14429888659),(121,8523395679932774629508),(127,59380608049250),(130,468418346275315733),(135,1148517422460141730),(148,8301732974134400450693),(151,67405289149334536252956812),(162,436884902009708561),(163,477432143270805510),(167,138555176222816),(169,123155436830816),(172,15100485719),(173,2072663),(174,69825297129531),(175,5922721126019523290836145675747332),(176,968375086901174407),(180,1031413933254680597),(186,6641372858721709514804),(187,68725852823612),(188,468429890140667909),(189,10773132750418941878276),(190,10773348923201055662084),(191,10773348927599370608644),(202,810742502202318980),(203,9187550532977523703905),(204,1026915284316102788),(208,14698602694),(209,1324114368627269641),(212,1040440377721823380),(219,1035923583082487942),(221,314474552821518694062750154812),(222,1143983581094977623),(228,69827377856572),(233,68727664902221),(235,126459139006569),(241,722988418703555085364703068164),(243,4021678473083544305710),(244,4575283464424686755886),(245,139653077254208),(246,8486502191235264528531),(247,62871005538427247334113413),(248,1436706559140151340),(251,572024229798355023),(252,38387232118904810627211272),(253,102266259734690),(261,1031448572636569773),(262,105016045478050),(263,11419163622717781669795143494039650787678883291168),(264,623988277804270927761212965012),(265,105561505751093),(268,1067474069577007252),(275,441397847553171506),(277,468430990793498671),(279,1121523312956350597),(282,224854557237254),(283,9261238420729274294334),(284,1044962122311327879),(287,13503588686185123004494),(289,7084364967106554347584),(290,68723839180817),(293,314474552378742799696000467005),(294,8191138089631076319382),(295,127558852305022),(296,38388006936217796809031732),(297,106115355779234),(298,837766849014022289),(302,69825498669118),(309,64684172614148942037680169),(313,15100510272),(314,12027736550504854511622),(317,3173137230899041058820),(320,3911124117678197342214),(322,37480611406061045989883948),(323,990906280989720749),(330,1040449723772059783),(337,98962489475124),(338,139102583586856),(341,101167217819798),(342,101166815166614),(352,50581561843732),(354,572024227247915055),(356,118761685827679),(360,572025878663061536),(361,9371774749643564417150),(362,544994935452770372),(363,68725986926624),(364,292763115857379348),(365,121510062096436),(366,1117010367412502580),(367,623988277804270929959900577932),(369,139104865665144),(370,9150449856153273024662),(371,35738154770449),(372,468400752277372935),(384,38388006918186353922916405),(385,106115557081250),(387,71335183677945402099048598),(388,139100905914530),(389,130300517253180),(391,307041169819174327052021547028),(392,32947139744644019507281964),(397,67102983902946036691419280),(403,174830805057599),(404,4501460462632102674469),(405,20771337609743961784390301584445521964),(406,7121271970452378763414),(407,106115691282594),(408,66527232049160),(410,57180980633668),(411,495453140528439366),(413,140200551743650),(414,69823657410009289765077124),(423,1117016417008877632),(426,127008962699471),(429,3556950024),(430,71335183677961894102401192),(431,8301823051074750234764),(433,80273342496835),(434,139103657705574),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(444,68726725271643),(447,1040424431178752087),(449,119688268305293361396875330),(452,13691822212),(453,15302434948),(455,32947139749148716095815684),(458,69827377619015),(460,124809201172684),(461,56631157776391),(467,117661570228358),(468,126457663250566),(469,468412297619251205),(470,8523247043550603788450),(472,14831886423),(473,17113776192),(480,981897982156013608),(481,123706333429800),(483,563000534983155748),(484,9150593988936689402006),(485,69827377635407),(486,3557105696),(487,15053020595190753755202),(489,923326993851793540),(491,6778486837),(492,932334193106534532),(494,722988418740655753939327975428),(495,986377388634980484),(496,21104030009139818081447655068085469228),(497,65894242622850078675615876),(500,1044962122311000230),(505,118210252128422),(506,76775349870719781284741294),(507,68725986951233),(508,1044961022799651021),(510,1787980734951243780),(511,1071983719874019497),(517,1031422732636856482),(519,4686022491057880162372),(521,76473819184912146277613718),(523,127008962543789),(527,1076479072627450006),(528,9408807865323961450646),(532,454896551270432809),(533,57179973926953),(535,6174728260),(538,8781663611061588770958),(539,1013423728363749521),(542,105015374389413),(545,68723436593188),(551,6912925715),(554,2535529008627506978150144409042976),(555,549493036850495509),(563,31435871780664538833403927),(565,8560329672983143260247),(566,1117016417478754424),(568,20605143555358485742725729717542469676),(570,69521167678161807784427688),(571,1040449723772059817),(577,16711876777),(581,2150190453584401461496005454520324),(583,17614380552460606341468262458105921544),(586,53332488495121),(588,1004420928095289396),(589,584377824689863829335480598569),(591,1026943868463816800),(592,16980336855),(601,1117016417612955768),(617,70126146709422142042578965),(618,311992929939422362203222278210),(623,140199812923444),(629,4095636594410358423596),(641,68726255263797),(642,89618654371945),(645,8707854109071898083461),(646,999893686149103761),(650,213861857525859),(652,1126026365982359730),(654,95119098388615),(656,454917993693224980),(657,8523427178735578456116),(660,56630687858729),(670,2150192940648704214791291052507140),(673,1139536614974103716),(676,9150593988936689303702),(677,70126220951343371092639913),(678,4649056922773817245740),(683,67103352950430142594613351),(684,55617265986634759698915396),(698,999919526551486614),(706,8523224523902998036628),(707,1842020080779714564),(710,1135032458744864809),(711,7248601189),(712,68726724976693),(713,104465752727702),(714,2109623158496576760461501847879684),(715,14647012043646870560774),(719,1639370194458083372),(720,110016824845891427021455428),(726,38387305910397900708528134),(727,161085232005129),(733,38387305946426697727492102),(734,309517049897758597850946093072),(737,118209849376915),(739,1148545463832322223),(740,563017027993190445),(742,1026919682361917492),(746,125356405727284),(747,8389492827),(754,14905203422929881440260),(771,69825297096763),(772,1040440377923149974),(773,468427692862636064),(774,1026919682362122292),(776,1148555905367113890),(777,15053115172981817532478),(778,1144052860663316666),(781,1121522216464916676),(782,563017579627978772),(787,4021858607171692167176),(788,572025879132741702),(791,8264956578477043122272),(792,4685972948162437439538),(798,123709890871443),(801,4362256401),(802,3173137251242355195924),(807,981897982156111924),(815,74961702850838263399571606),(818,1751936540138848260),(819,3557031944),(821,1787965337157812228),(822,50581091942420),(823,1751958533056086060),(824,1823994134176776196),(825,3318039),(826,1842008532686258180),(827,572025878461538351),(828,140203236565190),(829,16979877909),(830,68725651152941),(831,262470492037476332793191841836),(832,468430992873545735),(833,136901345591444),(834,14610384314611744227394),(835,1567320846489067599),(837,3219749),(838,3252517),(839,110016824845891426551627796),(841,3350821),(842,122408425186410819356295234),(844,3252519),(845,3285287),(846,125909249401001),(847,3350823),(848,1769972931565568044),(849,1787960941393371154),(850,1783483730447679532),(851,136904768684213),(852,1819512527466643500),(853,1842030525603495980),(854,32038674262801896899411984),(856,572024229395554336),(857,16979329088),(858,117654522871849),(859,139102582997078),(860,14352044320389790793794),(861,14499618272979467206722),(862,14794766178158820032578),(863,12752191651),(866,3350845),(868,1116977928732704888),(870,1135033558257049705),(871,896320791397974151),(872,4563894325),(874,3252551),(875,3837377666631099293704),(876,14942340130748496445506),(877,1121490876557967510),(878,14610298737421724516418),(879,572025878663061551),(881,270245117183557637),(884,3318097),(885,76473265944723366846775390),(886,1639370194458026028),(887,307041169819187842248950251586),(888,3318109),(889,7342632901535245418628),(891,110016861721360227189096492),(892,3318111),(893,101166815191190),(895,3219821),(896,80273342496875),(897,756685010740740136),(898,1026900988382969956),(900,864771401797632064),(904,1134987379439861884),(907,1143994578694602878),(910,963850593599782998),(911,1035908187637710950),(912,1008886589873487968),(913,1040435979876663446),(917,810728206269186100),(922,468429890140889129),(923,97868280283286),(929,68725986967572),(931,999903583431557262),(933,991299),(934,127008962633926),(936,3837377668281373466660),(937,136903559970902),(939,9408965495159814340742),(941,122060220809414),(943,3557064723),(944,571992889958408224),(945,59380608065637),(946,3837377668281373466665),(947,15034163287),(949,1787965339506745350),(951,1130525566757953686),(956,2150098844208105591415719610859524),(962,14610384306913283522592),(968,2150098844208105591415721020260358),(979,1117012568181407864),(985,2150098845719447346883892655210500),(990,1044962122311188649),(992,2617507847),(996,4464575992131244785671),(997,8818588603513128140933),(998,563003284097843253),(999,139653278580805),(1000,309517049787010571166598676524),(1002,1116972980930379896),(1004,68724040671285),(1011,140203236565158),(1018,1044936280432255139),(1022,127005942448278),(1024,14905541226988472623148),(1029,68727664730189),(1034,59927746158624),(1038,554003234286264358),(1042,56631157776466),(1044,101167217877125),(1045,104465954152598),(1046,846777897163497605),(1047,69827377741886),(1049,8389435469),(1050,69825297276990),(1051,4026966066),(1052,55615273738284145050394711),(1053,563003286044123168),(1054,1071984270166614182),(1055,6509740049),(1056,1013422079700615318),(1057,15101075580),(1058,846776246486589580),(1059,9334935305786890158132),(1060,139104864895040),(1061,262472306053458114634320543810),(1062,140200081932438),(1063,57181383393316),(1064,140200082030742),(1065,238718270792957957),(1066,129757876101284),(1067,722987208486467894123423760388),(1068,9298194966416557285481),(1069,8486529217774857560160),(1070,572025879535558743),(1071,129757876101316),(1072,68725987008532),(1073,103366442524819),(1074,136901815607429),(1075,32989308690452),(1076,105015844151461),(1077,1071984270166769833),(1078,8560329676284295921814),(1079,37480611406061045989883941),(1080,5839028244),(1081,14429986997),(1082,999917328065298598),(1083,4563820564),(1084,1144045712428294318),(1085,12349366422),(1086,136903559659584),(1087,1071984268623085677),(1088,69827377725500),(1089,572025878327337013),(1090,1017933926738911410),(1091,563000534983155732),(1092,38387896246718663949074440),(1095,274854729019115366590001463342),(1096,9408875429213171417238),(1097,2150190453584585897409895756611588),(1098,1067421839351357493),(1099,6778748981),(1100,9298194909241751183401),(1101,101167217803412),(1102,6778749010),(1105,103908211408928),(1106,9999974468),(1107,16711139452),(1108,486445941139406916),(1109,101167217688724),(1110,4021858608821228085286),(1111,3911083585281550499844),(1112,139100570427539),(1113,3837377660034230853670),(1114,468427692258238472),(1115,139100570427525),(1116,68725651284021),(1117,6778429481),(1118,572010485164728385),(1119,9187289249972906328116),(1120,125357211033664),(1121,1044962122512515238),(1122,38387896237737305700835372),(1123,68725987065921),(1124,120411020517526),(1125,10133700616),(1126,1139530566855147724),(1127,10773348944092581953573),(1128,69827377856604),(1129,6778748948),(1130,9194176532),(1131,53329065574417),(1132,55530035380265),(1133,3557105686),(1135,262472305868950137102397882384),(1136,563017029805252677),(1138,6174572597),(1139,103908211408944),(1140,125906430894253),(1141,63777626147688221615734916),(1142,9187505438148383998005),(1143,15302434981),(1144,103366442524836),(1145,1035926878462746676),(1146,57177826205734),(1147,1017928977325973682),(1148,136901345706132),(1149,103915996954786),(1150,4538191810746502094868),(1151,6641476438214268321824),(1152,7084360464604760604712),(1153,136902083592256),(1154,68726725246996),(1155,136901278285876),(1156,4612172464368527114300),(1157,68725651431484),(1158,66523675041828),(1159,9335115471767049961634),(1160,68725651308604),(1161,37386952409108),(1162,14160723988),(1163,828761849185280148),(1164,3557179428),(1165,8707709976289488437393),(1166,9408965508355497230498),(1167,136901815607460),(1168,11275468809),(1169,136901949825174),(1170,8412724196295184293984),(1171,614084758006532751171349807224),(1172,6510231629),(1173,127558718431395),(1174,126457663250575),(1175,8389353540),(1176,6174728245),(1177,468430992672546863),(1178,140204511707358),(1179,8389435483),(1180,5839044630),(1181,74962108724252676436459620),(1182,14564376673),(1183,2751725590),(1184,572010485164728352),(1185,122406174444907307244519430),(1186,7674638263316085088398),(1187,1035947775090065607),(1188,7674624745369370738828),(1189,6510329873),(1190,2751725588),(1191,55528894308390),(1192,9371909852130196578344),(1193,1040437078246555688),(1194,68727664812092),(1195,139654687866976),(1196,140204444541154),(1198,8117414164280642797713),(1199,118761685827731),(1200,8121000023),(1201,468427692728123400),(1202,1035933475532513344),(1203,109413756452999),(1204,314470321470415540720478142508),(1205,57177826205732),(1206,6789217039385266790497),(1207,69521019982594984262156422),(1208,50583038468167),(1210,101167015452695),(1212,1126004373065261234),(1213,846777897163235461),(1214,56630687973398),(1215,4362240017),(1216,127008962560166),(1217,1040432680938946695),(1218,8486511172590022500448),(1219,8781713154505847472297),(1220,8449437547608159715461),(1221,101167217893526),(1222,1639370194458083389),(1223,1013429776953016372),(1224,139103590449315),(1225,123707944042560),(1227,999900284091367574),(1228,8301827554674377588872),(1229,8117414159882596286597),(1230,544992186539229222),(1231,1026919679208005684),(1232,1139540462862303355),(1233,6494006103054195196039),(1235,6912925718),(1237,106115020144790),(1238,69827377872958),(1239,1130533264211607716),(1240,138553766936645),(1241,9335079445719279796372),(1242,1135032458745421929),(1243,37782953708079374922121269),(1244,968382232652865668),(1245,140203236540585),(1246,532369834048249402894339637383),(1247,846777897163571333),(1248,138001461330070),(1249,8120885289),(1250,37387422310420),(1251,752158315597078564),(1252,2576121063724932449364843384258604),(1253,455613924244684047221216583716),(1254,6510305348),(1255,69825498669088),(1256,1139515171947372722),(1257,106115490029732),(1258,123153758814272),(1259,1148555359436914878),(1260,8389271629),(1261,108305922301972),(1262,37480611392548597437677612),(1263,125907236135081),(1264,10805051408),(1265,119688342092277903713206338),(1266,3984965149812410785837),(1267,13691822217),(1268,6778650665),(1269,104465954029703),(1270,468430992672219143),(1271,2576168108166656024956687278940204),(1272,562985690569449504),(1273,68725651497020),(1274,869298094323663008),(1275,2474696632678618259810439525351428),(1276,68725986951200),(1279,6510190624),(1281,57179973910569),(1282,8191129076934129139854),(1283,68725651243067),(1284,1117010915222388856),(1285,69827176046639),(1286,139104864895072),(1287,69827377356839),(1288,88859885128367218314510359),(1289,140203168415808),(1290,2515276312909971341079932716826660),(1291,103366241058964),(1292,3837107434709061795847),(1293,3837377681476049936437),(1294,572025876515348512),(1295,70126220694607953212260484),(1296,2751725573),(1297,37480722203628425615786028),(1298,6174179347),(1299,140200082030758),(1300,59380608049244),(1301,108312969494662),(1303,32038895664264827462058000),(1304,47831507435527),(1305,563009333223759925),(1306,140202765942880),(1307,106115490029716),(1308,37782769240639187515318308),(1309,15089670863666976956420),(1310,140199679279254),(1311,5838733319),(1312,57181383303245),(1313,68726456885325),(1314,1004420927289540672),(1315,3579087229599984189447),(1316,68725651284027),(1317,53330676359188),(1318,2150158270771006118239079124811820),(1319,69826370846779),(1321,468430992672809039),(1322,127005539819670),(1324,57177356419108),(1325,1144020420103487504),(1326,53330676531260),(1327,932341890627543180),(1328,269902968788186869195566759980),(1329,269902968788186869195566759997),(1330,468429892825489444),(1331,262470492037476332790708486148),(1332,562979093835259945),(1333,9334899274795613192337),(1334,108308875231240),(1335,14905446628855839596585),(1336,1148548762098712766),(1338,127558852821167),(1339,981902380337037398),(1340,1837528578062385196),(1341,8191327264454120087644),(1342,53332622827552),(1343,69825498636309),(1344,21103644601263457654040081686669410348),(1345,6174761028),(1346,57181383213061),(1347,468430992873914404),(1348,563017029805285453),(1349,999917878961684551),(1350,7674638256168252850309),(1351,125355600846953),(1352,68725987065888),(1353,140202162454706),(1355,828751950023196724),(1356,70126220933327874010955926),(1357,1117015867790123206),(1359,1013422626436186257),(1360,69827377872990),(1361,140202162454709),(1362,122106193731489567527477280),(1363,936844940499099788),(1364,140203236565127),(1365,1121523316177797284),(1366,9371981942711529709673),(1367,98531291680774055686422596),(1368,468430992672677956),(1369,3837386691975785865248),(1370,2150170653798176453410861072367660),(1371,29140346839060),(1372,77077507502626044578029774),(1373,14905446628856040955950),(1375,5172564151737207253092909745405990),(1376,563017030878896181),(1377,1044961021390258340),(1379,1067410293070250052),(1380,75264155563090212801396833),(1381,1134999471584419880),(1382,8486475169637499846790),(1383,1035946675980648595),(1384,126455112474729),(1385,139099495727144),(1387,9335043388883439091857),(1388,6912983127),(1389,1121526065091354820),(1390,6457112614906776092808),(1391,815243901531111464),(1392,7010591508204513697879),(1393,7674566190327542120583),(1394,1010196854899879905402200621122),(1395,1121527164602982497),(1397,10810269458237556883522),(1398,454892702644117512),(1399,57181383442468),(1400,6913040420),(1401,1031425481885761669),(1402,436899747497435168),(1403,563003285842878496),(1404,563000535318634528),(1405,6376087572),(1407,136349106503689),(1408,29139809861637),(1409,548917),(1410,1126026915805282482),(1411,69827377520690),(1412,8389402691),(1413,123157382692885),(1414,123153825849411),(1415,102266461036706),(1418,75264081897717705106325636),(1419,17046528094),(1420,8120721449),(1422,2147647505),(1423,972895731106570390),(1424,292768063391268881),(1425,218257487446025),(1426,999917878962151559),(1428,1040457422433755271),(1429,10847153946333620658216),(1430,125906699329705),(1431,3911124117678197047316),(1432,68725986828341),(1433,7674768869354546274440),(1434,923334691372802184),(1435,1062977070777794597),(1436,12819202210),(1437,1026926276277772352),(1438,9150593988936957878422),(1439,1044961020786090148),(1441,1040432680939102358),(1442,1139548160517439581),(1443,8781713156154913759408),(1444,468430990323638319),(1445,8302034741700733354119),(1446,88859885128368867581952006),(1448,1148545463832068262),(1450,53330676531248),(1451,127006345150599),(1454,136904567357609),(1455,68725986852924),(1456,2515281265576933626857288125284398),(1457,563000534513369133),(1458,136904768684201),(1459,127006345175209),(1460,125355265302633),(1461,53330676514864),(1462,563003283762225172),(1463,16979525696),(1465,544996034964398118),(1466,544992186538844167),(1467,35738288988177),(1468,15053020599040051101762),(1470,454892702778163205),(1471,6778749015),(1472,468430988847120391),(1473,1135030266232406171),(1474,53330676457513),(1475,3173213815732541898756),(1476,4464607518428148318249),(1477,1324083581899038729),(1479,999917878962077875),(1480,68727664689229),(1481,463926291654320166),(1482,963875881494577216),(1484,563017029805154349),(1486,999917326320287889),(1487,544991085618315332),(1488,4027015221),(1489,53332622811168),(1490,616564265785070670788873166935),(1491,101167216721928),(1492,130857387729065),(1493,70126147029208501911461908),(1494,1071984268623061157),(1495,32038674249289998237229062),(1497,1008926177124515936),(1499,139103724937380),(1500,122060287959187),(1501,454892702778335252),(1502,8560118009301034123397),(1503,8707908163811694452869),(1505,6174449683),(1506,119687567288493311217205314),(1507,7121298999747529670801),(1508,126457864577158),(1509,2576128492272046993798201755557932),(1510,14429741119),(1511,91816200634409),(1512,860256254814593077),(1513,140202162405542),(1515,118210453455014),(1516,53332622934095),(1517,222655533981702),(1518,69825498677327),(1519,6778667028),(1520,6778667061),(1521,1842008535840464902),(1522,292768063928246304),(1523,10773132750418941878293),(1524,468430990658830343),(1525,106114952658996),(1526,127008962617540),(1527,126457663250599),(1528,1148544913942167758),(1529,38387896273771601955930159),(1530,932341891500081297),(1531,7674638256168252833927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755941 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74a0e7c4ad04d5 0x98412a41d38b36 0x9561308bf48453 0x196c3ca84ad0159) (w 0x196c3ca88bf04d7 0x29ea1f7c4c1073b 0x1e340a180791196 0x1dcc13585f717d6)) (q (w 0x196c3ca83ef0906 0x11be2be84658f2e 0x14bc1088401097d 0x8462f784510a66) (w 0xdd4108814911fd 0x111422e845b01a6 0x50c23280fb08f6 0x9ac24183ef08de))) (q (q (w 0x2b432d87950c2e 0x8462fb8beb0f1a 0x17dc5f581cf0f19 0x196c3ca80ad0422) (w 0x73c2418772839f 0x846256842e839f 0x1ac436c8801105d 0x1e3c3cd88bd094e)) (q (w 0x17fc05f84c91076 0x1e3432d87950286 0xfbe05685f717d6 0x25643d185771749) (w 0x196c3ca80ad0f26 0x96c5de872a8803 0xb0c0d686db0b86 0x10be2bb874501f6)))) (q (q (q (w 0x10b434a88010c6d 0x183403c89f1077e 0x16d411c842f0ee6 0x146c1bd8577032e) (w 0x1e340a1878f0f36 0x2b42ff85f717d6 0x119632d8795073a 0xbdc5ce81450e4d)) (q (w 0x1a5431b880103fa 0x17fc3c7879b0e8a 0x196c3ca84c1015a 0x17dc5f5878d0ee6) (w 0x196c4ff8794828b 0x2fac3c68143028a 0x2b9c2da839d0bee 0x11943cb865b0f2a))) (q (q (w 0x1e5c2b98239085e 0x256420087a308ca 0x1e5c1f789068803 0x2b243ad43ef8f26) (w 0x17e41ce84c101f6 0x17bc2f8865b0f2a 0x100428b83ef039e 0xfbe21384fc873b)) (q (w 0x29f2200cb230215 0x1ac5f4442f898e 0xfbc419879b0502 0x1e3405681430abe) (w 0x196c3ca85f717d6 0x1e643cb826b0baa 0x1d9c0e743ef873a 0x279c0f041cf8cb6))))) (q (q (q (q (w 0x6144ef825b07ea 0xb0c07d86fb0db6 0xfbc1ce87450b02 0xfbe32381cf0f26) (w 0x220417782f712d1 0x1e8c27c84c5028a 0xfbc27e842d0c8e 0x196c3ca81430f1e)) (q (w 0x1e642fb8beb0f1a 0x73c3c9826b073a 0x167c2eb40ad815a 0x7220a2c70f079e) (w 0xcac253824b102a 0x1ac441784f91746 0x17fc0a18a1d0dbe 0x1c6411f41cf8992))) (q (q (w 0x79c312426b8db2 0x20bc25685ff11a2 0x1e3c0e784c90dbe 0x1e8c0ad87a10f36) (w 0x79e2b7842a839f 0x1e52195c0891291 0x73c056879f02b2 0xe760a880b4839f)) (q (w 0x2e7c212887f0a4d 0x1d1407d886d04b6 0xe340d685530a22 0x1754056879f133e) (w 0xfbe28d857910d6 0x1cac07e83a50c11 0xafc13285c3177a 0x11f2232c579035a)))) (q (q (q (w 0x2a642f784db0912 0x1e7c198838d0aaa 0x2f6c400446f815a 0x176c2f0863717be) (w 0x267c2ea83dc8907 0x1c403585af0906 0x3ec43681fd08de 0x1d1428d83ef0b6a)) (q (w 0x6b40dc878f0f36 0x1e7c232878d0af2 0x23dc15b43ef815a 0x7ec22980f504fe) (w 0x1d140c581850e56 0xc7420583f28317 0x62c5db87a1135a 0x2ea459483e90b6a))) (q (q (w 0x15e41f787970a2e 0x73c3c98745035a 0x105c436418b8f46 0x1e41dd837501f6) (w 0x1d144618523071a 0x15c405687730f3e 0x64442a43e98f2e 0x114c2d2872b06ba)) (q (w 0xd540d0875b0c9e 0x130428b85710472 0x12244af41a19542 0x211c5db8a2b0caa) (w 0x15c411c8539015a 0x1e821f7c7970a2e 0xfa42a783ef0342 0x73c3c985b50f2e)))))) (q (q (q (q (q (w 0x5120d0c18b0f46 0x5fc3d086930796 0x7fc1bb837d176e 0x7140f383bb02d6) (w 0x15440cd838d0386 0x148c03c85710aa6 0x1e6c3cb85170342 0x1dcc3cf87a30f1e)) (q (w 0x10ca0d0c0ad0316 0x42c0e284f30152 0x8fc13a804f00a2 0x1ae438c86d50dca) (w 0x236420386d90dba 0xdec03c89e9126e 0x1e6c2b588330bfe 0x2b43cf85390f1e))) (q (q (w 0x9d4523889c8153 0x1b7438686d50b42 0x290420389cd0db2 0x181424688c487d3) (w 0x2a0c51143ef8dde 0x1e3436b83ef1452 0x29041f487950cb2 0x173403c88d9080e)) (q (w 0x15ac05487a10baa 0x62c3b981a10a36 0x14e43c7879b039e 0x2a6056879f0f46) (w 0xf720c5c037177d 0x2f7c03885af0bc2 0xffc31f41a1821a 0x26ec2df85e90686)))) (q (q (q (w 0x15ac16e41cf8152 0x73c3b980ad0f3e 0x169c5d68530839f 0x6cc3ab84150c22) (w 0x2aa42b8867917e2 0x2a43a285170fce 0x2a42df81cf0f2e 0x2b42f583c8839f)) (q (w 0x16fc31f81cf0c96 0x13a40e780fb0152 0x2a41a181cf0152 0x73e01d821a8153) (w 0x23421e4c69d0f2d 0x7dc16b8af914c2 0x17fc0a184ad139e 0x1e7c05488f287d3))) (q (q (w 0x15fc18343ef815a 0x144c3e489f6860f 0x1e7c05487990f1e 0x5fc5c043ff815a) (w 0xc1c34982350ee6 0xdd41ff8797028a 0x11242eb89cd0b32 0x135406e80d70c02)) (q (w 0x2be42048a49165e 0x2a441fb84ad05ae 0x1e643c7879b0286 0x3ec3cf800b0152) (w 0x1e8c1a186410f42 0x137c05683ef05ba 0xf2412643078f46 0x2ec13d814d16ea))))) (q (q (q (q (w 0x1e3c3a2864312fe 0x1e7c00580a90f32 0xfbc16e84db01f6 0x21c32743c9815a) (w 0xf24393843702a2 0x7340e8872b004a 0xac44c782cb0356 0x114c22882b70cbe)) (q (w 0x3ec1a285f30bde 0x2b41f782dd09b6 0x21e1e88840804b 0x12040438b4b0751) (w 0x136c07d80a9004a 0x9605683ef05ba 0xdd42ea89df0ee5 0x1d41ab83bb048e))) (q (q (w 0x169c4c34087827e 0x7362d783dc82a3 0x17542898a850662 0x1e3c0dc81510f2e) (w 0x1aaa0a8c0ad0f3e 0x16e42de81451492 0x19543d089ad0796 0x10ac067833107ce)) (q (w 0x9840a8877300f2 0x21e404387270882 0x1e3c3cd8481071a 0x2b416e879f0f32) (w 0x7f418e87950c5a 0x17cc1658474810f 0xf2458781508793 0x1e643a2838d10f2)))) (q (q (q (w 0xb74228898f0152 0x1a143d043d1815a 0x3740bd86550d1a 0x2f7c44e8a871562) (w 0x1a743cb85d50a26 0x7f43c7879b0372 0x91c1ce872687ff 0x16c0cd88f50476)) (q (w 0xb2c4b7887500ae 0x263c1e883ff0ee6 0x21c22285ef08a2 0x9419c833f1672) (w 0xd143a2879509b6 0xb7407d80a90f32 0xc1c31680ad07de 0x11ec26089c8804b))) (q (q (w 0x13b43c7848913fe 0x21e0568143139e 0x20cc50e81f7041d 0x50c4e785ff07d2) (w 0x21e40a883c8841f 0x18ac16482db071a 0x21c4ff82371392 0x83c3d085ab0912)) (q (w 0x29740fe823b05d6 0xc7419f8b3916aa 0xd143c7879b0e8a 0x18b41f782dd01f6) (w 0x940a189cf09da 0xc1c05680a90f32 0x6940a881fa85b7 0x25e41c68bc90836))))))) (q (q (q (q (q (q (w 0xb240318bef0596 0x17cc4e482b70562 0x122404389ff046e 0x297411d82eb0402) (w 0xd143c7874516aa 0x13b41f782dd01f6 0x1e640128143139e 0xb6c18380ad0152)) (q (w 0xb2c0e5854280c7 0x17cc2f782b70562 0x52434e80ca810f 0xadc39384250be2) (w 0x2fbc4a584fb05ca 0x11ec23e8b1f0982 0x12243b18797010e 0x8ec10787a103d2))) (q (q (w 0x1e641a2878f0f36 0xfbc16e80fb0152 0x940a184ed015a 0x18c190831f05b6) (w 0x27045a240cb860e 0x12645f784f90b52 0x11ec23e8b1f0982 0x2d820a8c0fb0152)) (q (w 0x54404387970a26 0xd143cd87a10912 0xb7407d80a90f32 0x50c27680ad07de) (w 0xc8418f82db004a 0x21e175830700c6 0x21c54882f71795 0x1e3c3cd80cb06b2)))) (q (q (q (w 0x18c0128143060e 0x96012814313fe 0x1e4a031c45509f9 0x88c2a3408782ea) (w 0x32e1158357043e 0x5462578a8909ed 0x5d6012814b0f19 0x21e05480870f31)) (q (w 0x12b40e5c6570f41 0x11fc20e83a883d3 0x2b409c848900be 0x1e3419984ed0152) (w 0x72a02fc0fb004a 0x13a43d1879b04a2 0x943c6805f0982 0x2b43cf808702ea))) (q (q (w 0x940f4878c80bf 0xddc501405f80be 0x17c01282a2810f 0x17e2d285d8804b) (w 0x24b2054c8af08bd 0x1ad43f040ad883a 0x72e1f688e082eb 0x52409b811d154d)) (q (w 0x50c451411d8132 0x10fc2d4840283d3 0x1f4a107c38b0403 0x25c3f542378e96) (w 0xb2606f8b6c8547 0xb6e0ad8861012d 0x1bb423042dd81be 0xe761788a06860f))))) (q (q (q (q (w 0x19b215cc2b90049 0x5643f643c981be 0x16641ba8b3687a3 0xfb60ac8a7687d3) (w 0x15602b80550569 0x11ea1f7c8730049 0xc8a1ffc0df122a 0x81c14943238d8e)) (q (w 0x105e17c81c9082b 0xf2222aca7f10c1 0x56c3ef446582e6 0xf8625783e088df) (w 0x20bc191c6a10645 0x1d8455d8aa488eb 0x36c06a86710907 0x4c5c280248933))) (q (q (w 0x102c2a544bf8f12 0x12fc1618b5d0817 0x145c2b98a750192 0x17443fa840a8193) (w 0x145c2b98a750586 0x12fe2ff8ac08817 0x4c261cb310049 0x127430a40c98192)) (q (w 0x32632880c8893b 0x28ac13f84531609 0x131e2b985170472 0x1854263885d0f51) (w 0x1041c481f507aa 0x173c297853106ba 0x1ee42b981970b6a 0x1edc009851712b2)))) (q (q (q (w 0x2d721eac65d0ca2 0x65c1ea840b8816 0x32606485730a2e 0x5a1eac4e50ae9) (w 0x177c56044df870e 0x1eac25f87fa89cb 0x10743a644bf804a 0x13fc25a8747002e)) (q (w 0x53416f441d8a12 0x7ec25f8b39083a 0x169c0b18039007a 0x2aac58a861b0b32) (w 0x256432e801315b6 0x53c28b857314ea 0x2c2c4e240398ca2 0xdd432d87ab05ea))) (q (q (w 0x197400980250072 0xcf201cc651029e 0x10426389b9093a 0x7d42d3852f0a62) (w 0xf628b89590ae6 0x169413e88851765 0xd5401e835d03f6 0x145c2b98a750026)) (q (w 0xe432d87590ca2 0x145c44a835c8073 0xf600980250f56 0x169c2978375018d) (w 0xe43ef85ff007a 0x53c28b89590ff6 0x9432e85730ca2 0xe6064865b0026)))))) (q (q (q (q (q (w 0xe601c840b1751 0xa3a01ec2f70d55 0x22ec3d640c789ca 0xcf600380248193) (w 0x1d921aec8bb0fdd 0x53a205c37b05ea 0xe43f786510a06 0x107432e87aa883b)) (q (w 0x54c1d68864883b 0x9415e82770eb2 0x39431743ad883a 0x9dc15e88ab1306) (w 0xeb620e8025075a 0x107625c84b5002d 0x1dd224ec8bb100d 0x196c1d644bf8192))) (q (q (w 0xd4c19080aa875b 0x20043e640ab85ea 0x2ac06d80d50ce2 0x2ae05f8143147e) (w 0x1652263c4430f65 0x1ac427544e58f82 0x5cc42e80bf0886 0x942ff81430ec2)) (q (w 0x2ec4a1848289ff 0x1f0c3ff810b1496 0x940a184ff147e 0x324012448380f2) (w 0x13fe32e8039057a 0x9400387670bf5 0x15dc01c84ff097e 0x6e432e83ad09da)))) (q (q (q (w 0x15dc2428b64897f 0xdba27fc3ad09da 0x1ef411c85d1177a 0x170c1d68577032e) (w 0x1f2c43541978586 0x2d0c0b08473143e 0x170c0cb85f116ca 0x1dd44a982c309fe)) (q (w 0x19743a48577097e 0x13fc35a877a82c3 0xcf2239c0390fc2 0xeb401c84bf9662) (w 0xbac56f829a89ff 0xaf413b82951102 0x58432e84ff1202 0x152a27fc3ad095a))) (q (q (w 0x8bc5b2829506e6 0x6b42e1857704ee 0x17c40cb42958586 0xa54261419788ee) (w 0x11cc27f8161075a 0x1c45d8024852b 0xeb43288039100a 0xb0c0d68196800f)) (q (w 0x1db43f580070f12 0xdfc003c651052a 0x25c0034197875a 0x2ac3bf42958ca2) (w 0x65c3bb85ff0f06 0x58401c85390906 0xeb40038283052a 0x17ec49e83ac8157))))) (q (q (q (q (w 0x1c2318577057a 0xeb2003c0ab004a 0x15dc35380251662 0x191c00387b9114e) (w 0x34c2c240ab8cba 0x111c01282770e86 0x15dc1278b31097e 0x2ac2fc8039114e)) (q (w 0x1c32e87b9075a 0x8bc16940398c8e 0x6b4598802504ee 0x2ac2fc80390f16) (w 0x191c00388a70f72 0x47a003c3ad0cba 0x225c40340399706 0x5860b9884e8157))) (q (q (w 0x212a0cbc01707c5 0x56c3d4422f8822 0xb4e47d8024852b 0x2eca1bfc01d032d) (w 0xb1c01243ad89c6 0xf8e1ba8baa858f 0x11ce39289211169 0x1852186c30d0049)) (q (w 0x9a459942e185c2 0x26fc012447782aa 0x130e326878a8907 0x13fe03880db0211) (w 0xbea281c34515a5 0x1af429286c30792 0x239410481cb14c2 0x1784290891885f7)))) (q (q (q (w 0xf02284c0df0bc6 0x297c05b843f167a 0x5245ce808904c2 0x41c033892101d2) (w 0x13042768741021a 0x148631689510bee 0x148e5688355151d 0x152e05a8a8d00fd)) (q (w 0x251405780591791 0x152a057c0ad0112 0x4c22a7c0ad1792 0x10fc4a3832f022a) (w 0x153c02c8061016a 0x11cc1348155015e 0x5561c68741015a 0x23422aac00b0ef5))) (q (q (w 0x12b4314895514c6 0x15ce26584c50bfe 0x15cc2bac6570f11 0x15de26187830eee) (w 0x1ac21684ef0501 0x15dc1bd83310772 0x1e1c26187830996 0x299c5ef45778cba)) (q (w 0x1ac213842d115e 0x2a1419889cd0772 0x140c565457b86f6 0x23442da887e8a07) (w 0x109432b87891542 0x1dfc2b8850309ee 0x1ddc13485770af6 0x130c0aa84730f06)))))))) (q (q (q (q (q (q (q (w 0x55632e8787071a 0x9ae21384ef04d5 0x1284068803f0e05 0xdd430580a8807f) (w 0x434038806b17da 0xf0401f802501be 0x1dfc3c484a10a2e 0xe7c1d2857b095a)) (q (w 0x14c0a187830eee 0x1e1c0aa8775071a 0x1c3c38555000e 0x2a9c47d8a16807f) (w 0x3cc041819301ca 0x15ec244877b0efe 0x1e0c3bb80250016 0x13f421284ed0e82))) (q (q (w 0x50c01f84f90982 0x5543ba84730292 0x14e1c680070f0e 0x14c281c0df165d) (w 0x13f421684270f06 0x5543ba8143007e 0x135411a8520807f 0x1e0c3bb89ff079e)) (q (w 0x14e0aa87750286 0x14441ba820b015d 0x4e452983350676 0x148407480530f16) (w 0x2b43a0810715f6 0x50c23981490016 0x15ec3bf803f0f02 0xe340aa87750982)))) (q (q (q (w 0x1e2a029c7770f06 0x19ac4f182358c82 0x27fc02980dd01ae 0x1e0c0aa87750286) (w 0x82a029c7890eee 0x15145ce83750a22 0x1ac3e0854f0776 0x15ec3bf80530086)) (q (w 0x1d043c187770292 0x11cc01f87810286 0x1dec1c681550eea 0x1d1a029c4c10016) (w 0x2d541e0831d0832 0x2c411d82290116 0x19c0a484a1016a 0x11cc01f80ad0e82))) (q (q (w 0x2c3bd8789071a 0x50c02984fb084a 0x432058c1550eea 0x13e405883bb08b2) (w 0x1dd40a1838d00a6 0x1a04376405382aa 0x1aac33583790e1e 0x292457c87850cfe)) (q (w 0xbc05d8a9109de 0x4340858963084e 0x50c06583bb077a 0x1c3c05e859e805f) (w 0x1aac591849106f2 0x1e14213842d0cfe 0x50c27e8a4915f2 0x50c06584ad0202))))) (q (q (q (q (w 0xfc3c08053005e 0x1e0c1c681550eea 0x8ec05740b18eee 0x1e2c18e833b06ae) (w 0x1d040a485210272 0xe34239803f015a 0x2c408380e90982 0x2c60aa87750286)) (q (w 0xb3417b824b0a99 0x8ec114835916aa 0x10942138149016a 0x13e427d8ba3094e) (w 0x32c01780670162 0x1e0c3bb847300a6 0x1dd40a1838d0e82 0xfc056878102aa))) (q (q (w 0x1e040038786805f 0x14e0a18774807f 0x2c606982db0ef5 0x9205dc2f5110d) (w 0x45c09c40bd9246 0x11143a140cb8276 0x259c46384c10902 0x9dc155898b036e)) (q (w 0x1dd40698007057a 0x197425689010162 0x34c083878901d2 0x2c632e87750286) (w 0x1a0a029c65d00a5 0x12b432e890101f6 0x2ae2058c0b10f12 0xf02080c3db09c2)))) (q (q (q (w 0xa3a08bc49709ce 0xd6411082d9149a 0x129c27c415586a6 0x2504323878a8417) (w 0x2c43bd8acb00a6 0x886432802480a7 0x92125c3130049 0x604012418d831a)) (q (w 0xa6614c80248303 0x9214ec29d0049 0x20ac01242cd9052 0xa6e14d802485b7) (w 0x9215ec2bd0049 0xa84012429f853e 0xc4e42280248543 0x39a1edc82d0049))) (q (q (w 0x39401240e78506 0x38e071802481cb 0x9214bc2970049 0xaec0124187830e) (w 0x9de13b80248577 0x9213cc2790049 0x6240124305860a 0x63e0c780248313)) (q (w 0xb2a0c9c1930049 0xa0c0ca42cb8506 0xc5e18b8024832b 0x9218ac3150049) (w 0x247c012441991e2 0x1246141890088e7 0x9224bc8ab0049 0x23e401244ef916e)))))) (q (q (q (q (q (w 0x14864bd80248a23 0x922a7c9170049 0x262401245779316 0x34606880248af7) (w 0x922c0c9d30049 0x28dc0124585942e 0x16a64fa80248b43 0x922e2caa30049)) (q (w 0x23a401245cd95be 0x175657980248ba3 0x922ecc89b0049 0x164c01245ed92da) (w 0x104e20980248b27 0x2c2a121c2430049 0x43c01245ef8506 0x17ee4318024821f))) (q (q (w 0x92300cb2d0049 0x22c401246099366 0x18365b380248c17 0xb7a30acba70049) (w 0x4c01242838506 0x33606680248027 0x920d4c1a90049 0xaac01240c5818a)) (q (w 0xb7e35380248557 0x9230dc9ab0049 0x21dc5be40258ab2 0xa44894385870a) (w 0x8bc417402b8056 0xef2117c5ff0c6e 0xa4a2acc3cb072a 0x212a317c0e10dc6)))) (q (q (q (w 0x5b4149464f95f6 0x3dc078871c8cb3 0x19a606d88528cbf 0x19b6169895d021d) (w 0x25a01ec2ef0079 0x210c3db409782b6 0x1eaa340c6570ff2 0x1a06190868104e6)) (q (w 0x1202341c0130679 0x152a280c47d0a02 0x5b4313469d8882 0xdec51c884e8c4f) (w 0x1af61f8859e8d4f 0x1b0e17a86251582 0x71a36bc6b10cfd 0xdec01246d980d2))) (q (q (w 0x2d7a370c55f0db7 0x12b405d82f509a6 0x16440b986bc8dc7 0x2f820f2c1e50886) (w 0x19343d446bd915e 0x1b3e03086ce8dcb 0x1bbe2d3818f0a6d 0x31a185c30b0a6d)) (q (w 0x6342c240c785ea 0x91428687248df7 0x1df2122c74103fa 0x80c5b586fd82b2) (w 0x7241f8877713de 0x1bf238ac5ff0c4a 0x151238cc09710ba 0x1c5417b8baf15a2))))) (q (q (q (q (w 0xe6c23485e1089a 0xc7c38c86330726 0x25c29c87830642 0x20bc26486fc8737) (w 0x43a1cdc0970736 0x1136169829f031e 0xa7a37ec18d053d 0x22c5534715831e)) (q (w 0x80c50e86d68e33 0xb141ac84af094e 0xbd44408ac10286 0x131410542038bfe) (w 0x1a5433b825c8417 0x1c1c3868a610cde 0x97630f859f17ba 0x1df2162c2ed10cd))) (q (q (w 0x1df2058c65b0162 0x19de3c380530cb6 0xe6e3bd82a50736 0x2e4442084450a01) (w 0x1e0c355814507ca 0x9143c485ff0eee 0xc8418e878909b6 0x1df2122c0fb063e)) (q (w 0x2a842db8245118e 0xe6c28d8789105e 0x1c940a4854a848b 0x8b411981b11296) (w 0x1d044b481fd121e 0x2e8c4e7815d0b46 0xb940a184fb084a 0xe6c18e877701f6)))) (q (q (q (w 0xb961228651068a 0x177c1758837062d 0x2d521cdc6350dd6 0xe6c4b482e517ca) (w 0x1ddc0a189cf1746 0xb96122815d0b46 0xb941cdc6550ef9 0x19843ba4245848a)) (q (w 0x972280c24505cb 0x23440a882cf0412 0x17fc4178955095a 0x14043be85750a97) (w 0x1ddc3c182450eea 0x231c3c442458a36 0x130c3ba878b0c82 0x1f444f94501848a))) (q (q (w 0x192c3c546d78cfe 0x14043be82450dd7 0x140606f897e848b 0xbd406f83e30da1) (w 0x20c07281268e1b 0x9ac18489a08e37 0x1c9427c84fb154e 0x1df44a58143139a)) (q (w 0x1e2c3bb87410f06 0x1df44a587250292 0xe241f283f90caa 0x1dd41ba803b0082) (w 0x168c5db865710be 0x1e042b885170c82 0x152c26143f9848a 0x1ddc3c188c70eea))))))) (q (q (q (q (q (q (w 0x19843be47278a36 0x1c9e1fc87890e4e 0x1dd2395c70d0025 0xfe43c4872b0e4e) (w 0x91612287810ae2 0x1dd43c486e30025 0x4c17882fa87f3 0x23441a287770f06)) (q (w 0x130c2ff8955095a 0xfe426184c50996 0x3ca17dc2450f12 0x2edc02084ed0912) (w 0x145c00385a30a5e 0x1d0412284c105f6 0x37c04983c88083 0x1df438682e48127))) (q (q (w 0x5ac48940f38082 0x37c297853106ea 0x1df407983c285f7 0x2aba020c0130082) (w 0x15c402040f38da6 0xc7424485568083 0x155e3c08a4f07f3 0xb92393c9ad0785)) (q (w 0x1e042dc87270642 0x16e41fc47278082 0x1cac4d685748e57 0x1c9c12285b90982) (w 0x239a2bac0410f02 0x20742d1862b043e 0x26b431b87890bfa 0x16e42ba87750642)))) (q (q (q (w 0x14a2bac0410f02 0x1c9c3be85750ca2 0x2c632880b08aeb 0xd440ff828d062d) (w 0x18ac49482eb0cfe 0x18dc2ef85fd0bba 0x155c1fc87770f06 0x13b43c087870ac6)) (q (w 0xddc21683b883ff 0x12240178478851b 0x13042f584ed0f0e 0xee63c087870ac6) (w 0x18cc1dc81e90c55 0x132c26284c103fe 0x158c2ba824515a6 0x1043c080b10f0e))) (q (q (w 0x27fa0f4c39b0b46 0x29841bb842d020a 0x23441cb8209028e 0x132c25689550ae6) (w 0x4162ff8563098a 0x112c1df83970b2d 0x118422d89d90c52 0x158c46886ed0b3e)) (q (w 0x151c5c583bc83ff 0x1f444b4840d0812 0x1a5c0ff84b1091a 0xf435086a50e1e) (w 0xf62b182ef05ee 0x151c13b819b07e5 0x105c2e4831d0c66 0x104403b41ff8bfe))))) (q (q (q (q (w 0x7fa03bca610622 0x212c206833508b2 0x5dc44084b100ee 0x19843ba803d0392) (w 0x7a43c481050efa 0x2c43c385630aea 0x91428d87770f06 0xf6020878108c6)) (q (w 0x106505821f1039 0x5dc103892914c1 0xbd4519890b078e 0x12b428d87770f06) (w 0x87433640778f12 0x2e6406981490622 0x13542498afb0bae 0x1e2c3bb87410f06))) (q (q (w 0x130c3ba84ad1492 0x10b41fb41058f12 0x12543928077020a 0x91428d8789095a) (w 0xf4261877508c6 0x1de01e878b0c82 0x1e22082c03d0469 0x1dc213810507ee)) (q (w 0x1de01e84c30eea 0x1e2c03b864b0ef9 0x158c2aa403d807a 0x1dc009878080ef) (w 0x132426187750dc6 0x15540ac855b0efa 0xf43bd8097048a 0xf601e82a50cee)))) (q (q (q (w 0x34c2e68043028d 0x16e44d640438f06 0x416283803c80ef 0x1e2c2fe85cb1239) (w 0xb4c12588810c4a 0x1c0c0c9858505d6 0x128c24887411772 0x4145928345007a)) (q (w 0x5643bd84d90086 0x12d41e084050f0e 0x12ec3c484910972 0x196c1a2803d0946) (w 0x128c02185a0820b 0xddc57541e9807a 0x1184018817d0892 0xc606f83c908ba))) (q (q (w 0x146c3bb878303d2 0x17fc312820905d6 0x130c01e84a311a2 0xf0420281050eea) (w 0x12ec25c84b50f12 0x1a4c53c4105807a 0xf1c4948a3302fa 0xbd428d89550bba)) (q (w 0x2d8a05dc0bb01c2 0xbd44aa80bb0bbe 0xec1fd80388177 0xbac2d087748073) (w 0xb5c12e41e99102 0x10c0f4814305de 0x23441048bdd0062 0x146c3bb87831102)))))) (q (q (q (q (q (w 0x4143be803d0946 0x87413b844c83d3 0x10c52481450d56 0x13f4213842d15f2) (w 0x130c3ba84910286 0x1d043c181e90f16 0xf4251851b0eee 0x1e220f4c1050efa)) (q (w 0x1dea0ffc1e90c82 0x13040f480970a92 0x1df401e84a309ee 0xf04291802f020a) (w 0x1dec3c484b7097a 0x1e1c01e81e9012e 0x51a10fc1050efa 0x3ec10f42358ed6))) (q (q (w 0x87e0f480970ef6 0x10143c184f30a05 0xbc2114245885a 0x10c439284e70136) (w 0x148c2da821f084a 0x12f41e080970ef6 0x7a43c4803d096e 0x87e082877d0f0e)) (q (w 0x176c2ee89710a81 0x51a122c2450c6a 0x10143c1839701be 0x128c25b84bd0782) (w 0x278c023823484bb 0x97414683bd0a8e 0x148c10f824509ee 0x128c3bb87830f0e)))) (q (q (q (w 0x1e0420281050efa 0x12dc25e83c106aa 0x25c3bd8789007a 0x19440ff878b03d2) (w 0x2b4210fc1e90f12 0xa7c5c7802f073e 0x45c59287030326 0x25c3bd848901a2)) (q (w 0x2f7410f8043062e 0x1e2c082877d0f0e 0x12f41e084a303fe 0x7a43c4803d096e) (w 0xbe0f487890ca2 0xf623083e7165d 0x2d7a021c8a5053d 0x12b417a8a33136e))) (q (q (w 0x45e069829e820b 0xbc06980df0c11 0x3ce35d80f283d3 0x2f620ffc0e10709) (w 0x5ec34486b9066a 0x118442782f7005a 0x12b40828b5f1066 0x2a3c4e686410f12)) (q (w 0x130c3ba86470f0e 0xdec3bb87830c5a 0x28ea10fc02f0efe 0x11841e7802d0516) (w 0x166c2ce884f139a 0x23444408bdd151e 0x1e2402984ad0f0e 0x1dfc1bd87770f06))))) (q (q (q (q (w 0x1243324235805e 0x29041468689077e 0xb42258a2302f6 0x213c44e8209048b) (w 0x9764e688a917ba 0x288c3498be70a59 0x18aa146c4ab16f2 0xe162fe85db158e)) (q (w 0x1a3a1cdc20913c9 0x103c35c828d0e0e 0x185c25184ab070a 0xa361cd82eb139a) (w 0x185c146825d08c1 0x288c2ed840e84bb 0x11c2146c52d0a56 0x117c2ee85e1081e))) (q (q (w 0x286c255828d0516 0x273430b839b04ba 0x176c1358aae84bb 0x1aec3b185270da6) (w 0x2272146c4ab1446 0x22a45ee8461048a 0xe142074245939a 0x185c12284a3051a)) (q (w 0x9ac0794245939a 0x176c25580f3881e 0x27343b185271452 0x916103824484d7) (w 0x213c53285db01e5 0x9ac122852b150e 0x273412e86d1062e 0x118c3bb8783151e)))) (q (q (q (w 0x8d4017877f06f6 0x8d2079c21f0f16 0x1e2c07987870ca2 0x20cc1e140f3843e) (w 0x3cc3be802f0efe 0x2a3c2af803e843f 0x179201fc02f0efe 0x2dd411ac0dd17b6)) (q (w 0x123a122c64312fe 0x68422f81030892 0x2ac45438b75046a 0xa429e41038a26) (w 0xe0a0d0c45f0212 0x5ec29e87890d1a 0x40c0d080dd03d2 0x1df43bb8783048a))) (q (q (w 0x144c558821f01e6 0xb5401f8a87040e 0x1dfc058878706f6 0x14f422f40b1805e) (w 0x1e0c05880df03fe 0x144c10f837b0eee 0x2c601f802f0efe 0x401482750661)) (q (w 0x1aec34986d307ba 0x17845778449079e 0xefc20383308207 0x7a62d7817a8343) (w 0x81c08181a10052 0x1e0c2f08aef0a4e 0x1dfc1bd84630eee 0x1c3c3821f005e))))))))) (q (q (q (q (q (q (q (q (w 0x40e01f80b10f02 0xb41bd87770399 0xfc017877f17be 0x176c05f81e8839b) (w 0x1e240168777039a 0x2f7c079877d0caa 0x736017877f0206 0xf740bd85db017d)) (q (w 0x7340d083cf0d26 0xb432a8789125e 0x1df41bd87770f06 0x40c5ef821f01e6) (w 0x1c3c3802f0efe 0xb601f80b10f02 0x1b5413a804f0c85 0x29a0bdc6850b7a))) (q (q (w 0x5ec19840a5814a 0x1b9c5578433014a 0x24bc34286bb0daa 0x29e1ca86ea814b) (w 0x29c5cf83cb0dd5 0x19543c486a7014a 0x1e0c081845b005a 0x1dfc1bd84630eee)) (q (w 0x87c079877d005e 0x2c43c080070f0e 0xa2422b402d807e 0x2714488851f0c32) (w 0xdec17a89090ea2 0xb401f802f0efe 0xb6079877d0786 0xb92052c61f08c1)))) (q (q (q (w 0xb6079877d005a 0x74c1e7869f1421 0x1e2c2ff84cd099e 0xe4c234897d0c92) (w 0x25c3bb8783007e 0x1c3c08513088e 0xb43bd81590f0e 0x155201fc02f0efe)) (q (w 0x1df40298787151e 0xbc01682a5007e 0xbe2b782e8805b 0xfe02380510661) (w 0xb403e807b0fa9 0x3f40d88736808f 0x14e300802c80a3 0x49a053c4ad1209))) (q (q (w 0x137c56140398072 0x13c13d40b1802e 0x40e37287ec81e7 0xb20bdc1e10059) (w 0x62401641b184ca 0x27fc26a84f88313 0x74e1088096839b 0x786382856b0015)) (q (w 0xb20f4c5650015 0x77401641ff8b06 0x8461678a4e83bb 0x1b2210fc4e70759) (w 0x8d609c8135012a 0x13aa122c25f0435 0x694169425d8822 0xaec13b86bf055e))))) (q (q (q (q (w 0x9ae258822e84cb 0x4e40f98095036d 0x9d61a184e9173a 0x2142144c2771121) (w 0xa2613b82890576 0x1f7c146c9850015 0x2f42c982750fee 0x1d643978343147a)) (q (w 0x4fc09e82770512 0x2b843f742758286 0x1fc413b82a90baa 0x3ec3ef81530686) (w 0xaf414687f68513 0xd0c13b8289055e 0xf6a144c0fb0fbe 0xd0c14482bb04ca))) (q (q (w 0x50c13a864b02a6 0x1f7c492800a84cb 0x4c00381430fee 0x192c1a1860d01f6) (w 0x39437e427584ca 0x1cbc04483130e42 0x43c169813f0286 0x2d5c52a8a3d02ca)) (q (w 0x4f413b864b0686 0x1ce2132c26504ea 0x197a13ac72d02b2 0x56438e428982b2) (w 0x1484094811e851b 0x2a9c16941298106 0x20c59c82db0252 0xa963aa80e5059a)))) (q (q (q (w 0x1c74172c05715c5 0x2ce416980890bf6 0x197c16d82b30aee 0x9dc0ac8755054a) (w 0x17dc09e82750882 0x5ac52c42a5827e 0x23ac20c802d151e 0xb342e886f30eb6)) (q (w 0x15dc0cd8b3905a6 0x34443d82ab05b6 0x9dc15280fb09b6 0xc4e0a1872e854b) (w 0x50c39082611379 0xb6c59c82cd0112 0x9dc07d80d110f6 0xa9409f8313027a))) (q (q (w 0x14744c189848707 0xb342fd87210016 0xb6c2bb8b3905a6 0x6a21c2c75904ee) (w 0x24e442d8925071a 0x54c072857b0016 0x1f7c13b838501d2 0x4fc18983830286)) (q (w 0x21a44d141a9854a 0xb4c044872108e6 0x2ce419c80e501c6 0x2f424b82b30aee) (w 0x50c13b87590fee 0x4fc18981a9027a 0xd456e82ae854b 0xa740418b3905a6)))))) (q (q (q (q (q (w 0x54c072854f0536 0xc4c15281430eb2 0xa6e09e8277027e 0xa9604c808306bd) (w 0x3dc0d2822d0d39 0x9dc19f82af0132 0x4a60728128845b 0xb4c094865b0101)) (q (w 0x4a432d87688253 0x4f40d4829b045a 0x1cb44d387328253 0x4fc39c80fb000e) (w 0x4a60d480e90252 0x11cc398816b15e1 0x15dc59c82d30ba2 0x1c05e873310f6))) (q (q (w 0x4a40d4813f0e72 0xce632d829a845b 0x154259808b15c5 0x2541958b390a1a) (w 0x1f521c1c4410ed2 0x2ce416982cd0bf6 0x1da41c182db067e 0xa6c094822d0672)) (q (w 0xb6a094c13d0352 0x72c16a41a981f6 0x98410d422d8b36 0x23442eb826a8537) (w 0x21e1f5808684d7 0x24bc49b81690eb9 0x15bc043822f15f6 0x17fc31c874f04d6)))) (q (q (q (w 0x1dc43b4876d179a 0xdbc3ad408788c6 0x5da0cbc197002e 0x8dc093822f05d6) (w 0x12e41e980e5011e 0x482047c82f07ca 0x2840728b9d0112 0x3ec25a811507be)) (q (w 0x27a050c4db01a2 0x9ae12582d31672 0x1bec59c809f0499 0x65c1ec80e504d6) (w 0x2e426d808f0142 0x23e07d80d108c6 0x136c04e83a10869 0xa1c1ba892e813f))) (q (q (w 0xdfc11784b90876 0x111422882371722 0x118c05c84db0eb6 0x24bc11740a18bfe) (w 0x10ec143823706ea 0x45400e83e50972 0x27c050805d0266 0x16d40478051049a)) (q (w 0x34407d8277135a 0x17623180b909b6 0x25403f841d0e35 0x92c19580b714be) (w 0x2e74044844104c2 0x2f3c1f9408f89b6 0x17418e834b013f 0x23c2b7873b04ee))))) (q (q (q (q (w 0x195423180b9010e 0x4fc13282bd0286 0x4a415d802d027a 0x21c047873d0e72) (w 0x99409e84630172 0x4a415d802d057a 0x17632a8143027e 0x8d4286824b0e35)) (q (w 0x1c6c17287d4810f 0x12cc0458aa705a6 0xadc21b846d010e 0x492043c44104ee) (w 0xcac52f812b08da 0x2ce4169808904c2 0x21a047c441067e 0x21e047871b0102))) (q (q (w 0x2641af808b0965 0x28622082d3023a 0x26c040874703dd 0x12e423684b3086e) (w 0x38c09141978882 0x65c04381238222 0x21e39c808f0142 0xa3414480950261)) (q (w 0x2fda047c1230e36 0x72050c28d0236 0xa3408dc0f7086e 0x8a405081270116) (w 0x110404781150226 0x492047c1230e36 0x22413081270142 0x1c6c091808f1672)))) (q (q (q (w 0xdc42fa408f8882 0x741cc82e10042 0xa9426e84d70116 0x2ce408e809906be) (w 0x110413b824b05a6 0x4dc15381328143 0x46c0f7836e823b 0x47459c81110226)) (q (w 0xfb404d84350656 0x26b441785b50982 0xf442ff86250692 0x128c25a84b90546) (w 0x195422080a1011e 0x4a415e813f010e 0x9d4132805d027a 0x17409f8129057a))) (q (q (w 0x1da40ac8754810f 0x4a415e805d010e 0x22c38d820e80bb 0x2e72043c317097a) (w 0x21c10f8bb304aa 0x27a043c7590942 0x1fe4417808f863a 0x9dc00587df010e)) (q (w 0xc4c15d802d027a 0x9943fd851b027e 0x4a415e805d0fee 0x22b43e8409f8286) (w 0xfcc44081c90336 0x16e42db831d0692 0x2860ae8aa1105e 0xfcc59c80890535))))))) (q (q (q (q (q (q (w 0x243447a816b0336 0x1fdc00587df0eb2 0x2843fc83170b46 0x4c3f8800b0fbe) (w 0xb413b809f0fde 0x1efc09f83130576 0x1fdc13287fb0fe6 0x50c09482bd00ba)) (q (w 0x16dc5ed830e813f 0x4c46787f11702 0x1fcc3df80870a36 0x19bc30286890ff2) (w 0x18ec31c883514de 0x20bc3fc846f02ba 0x27c11e82410696 0xc4c15d802d027a))) (q (q (w 0x9943fd87f3027e 0x21e0a1812900ba 0xa5c5d984bd15ad 0x224130821b14be) (w 0x12845ce81f30b56 0x27e3ac831708de 0x130404f83450cc5 0x4f409f8313010e)) (q (w 0x4a415e805d04ca 0x4c4c240878286 0x1743fb8087124a 0x4a415e82bb0286) (w 0x21e57d84d080bb 0x27e1c4892b06d9 0xf3a050c92b0711 0xa0449785bd17c6)))) (q (q (q (w 0x117c22488de8237 0x46c3b6867b12fe 0x4745eb8708823b 0x280c1dd8407072e) (w 0x1c7c03c838907ca 0x156c2bf8571005a 0xdd41b18701013e 0x13b41b6816502ce)) (q (w 0x19443b4409f8716 0x1da42be80a0823b 0xdb404f871d02b2 0x82c540409f8716) (w 0xbac02140a18d62 0x45e17581168247 0x2394256812316bd 0x1c22091c167095a))) (q (q (w 0x19ec4a681430cae 0xdcc3b68543005a 0xe2c04f87211456 0x28ac1ba812306da) (w 0x27e1b6809f0e42 0xcf4094c6550e41 0x27c4c887051176 0x4c6388802d012e)) (q (w 0x2acc09bc38f0b1d 0x76c2bc871f0a26 0x114033807104ce 0x25fc083810d0046) (w 0x50c5b4816502c6 0x4c438086550e42 0x27c4c887050e92 0x474388867b0e22))))) (q (q (q (q (w 0x8e38886570e22 0x233208ec3b509f5 0xf4c38883df01f6 0xdbc23e802307b2) (w 0x1c441ef88cd06e2 0x122401183d907a6 0x1c4409485f709da 0x4a432887a68253)) (q (w 0xf641e9871107be 0xcf439040238046 0x4c62738b248253 0x87a0cbc0fb0cbd) (w 0x1c56741ef89b6 0x83e16880968417 0x25a10fc43f08ed 0x202c04b42299522))) (q (q (w 0x8de2b68734846b 0x29aa0f6c45303d9 0x21ec19642558632 0x9ae2c4831084cb) (w 0x298213ac58b111d 0x88c02042898b12 0x6862b481a08083 0xaa111c455012d)) (q (w 0x144c3e4402b81ba 0x95e12b802c851b 0xb212cc2590059 0x60c016425b84b6) (w 0x6060c0802c8307 0xb2131c2630059 0x15e401642978afe 0xa96161802c8537)))) (q (q (q (w 0xb2153c2bf0059 0x1f4016426784ce 0x1ee03d802c80fb 0xb20c3c1870059) (w 0x69401642bb8576 0x69e0d3802c834b 0xb20d7c1af0059 0x61401641ad835a)) (q (w 0x7460e8802c830b 0xb20eac1d50059 0xb1c01641ab8356 0x7660ec802c857f) (w 0xb20efc1df0059 0x6e40db402d83b6 0x6660dc8198836f 0x1fa0cac1b90329))) (q (q (w 0x6e4165407f8372 0x13042a581ee8373 0x7be468871683b7 0x1d6c27481db0e2d) (w 0xdc41b783630e02 0x76e011851b07a6 0x72617c86270391 0x652161c1890a65)) (q (w 0x6562978533042a 0xb0a10ac5b917e5 0x19e40f742c7852e 0x2d7c14588d283df) (w 0xb2e1bd84ad109e 0x8c0ed87050ad2 0x5940b38bd685a3 0x15f40ca41678e12)))))) (q (q (q (q (q (w 0x6e407d887a832b 0x76c0ca8167068a 0xdcc04f88bb0e0a 0x12b4330872082cf) (w 0x37c5d589050e12 0x76c0b185370b32 0x8c0b38297013e 0x6562b4870482cf)) (q (w 0x16fc127836f0aa1 0xf5a127c71706e6 0x37c1bd858f014a 0x149405286d085ab) (w 0x3fc052c0df0126 0x1c1401181950a12 0xb5401140ff82ce 0x59c38280070e3e))) (q (q (w 0xc0a07fc0ff0faa 0x21ec15a8361034a 0x59e15380fb0666 0x1c82127c29b049d) (w 0x19743848b310cb6 0xb7439042e18046 0xb9607f871d02b2 0xb8617282e10fa9)) (q (w 0xb7a172c9751725 0x12145bf87050afa 0x1c84256846305c2 0xc463ea80230cb6) (w 0x196c38286e10e41 0x27c01182bf058e 0x1c38f82e106e6 0x58c29942bf8faa)))) (q (q (q (w 0xdcc04f81db0afa 0xc4e188871d0faa 0xc44170865b0251 0x4a63ea8313057e) (w 0x1c244a6811706a5 0xadc30d82bb063a 0xdc40b1816510f6 0xb8413b84db0902)) (q (w 0xaec0b480ce822f 0xdbc198887b0e0a 0x42c0748117071a 0x4a41708023021a) (w 0x59650586ac822f 0x5941ab831d0351 0x1c042ff8a1d017e 0xdcc16387050046))) (q (q (w 0x59617082bb013e 0xaec0b28a930e2d 0x1e4170807504ee 0x45e3308709022e) (w 0x1c220b2c2e107dd 0x45c170816500ba 0x10240bb8062822f 0x65436d416589fa)) (q (w 0xdcc04f82c70e0a 0x45c390802305c2 0x2a5c0ed41778252 0x12b42318177067a) (w 0x45c390802305c2 0x16640b480a682ef 0x76c0b181230a6a 0x27c0bb82bb067a))))) (q (q (q (q (w 0x8c23182e106e6 0x7ba08bc1170e42 0x58c2cc871f06de 0xb1c299852f0aca) (w 0x156c1708373013e 0x56439084ad0016 0x8c08b871d0252 0x1c7c111824e8047)) (q (w 0x8c38281e10aba 0x4a400581590e42 0x2662011c1170e3a 0x20c133809f82ae) (w 0x6b414d802c8107 0x26d446186cc8247 0x6ac0da889882af 0x96c0c2802c82c7))) (q (q (w 0x1640b4c86d005b 0x1b340ab856f00c2 0x1663b68163136a 0x18607d876d02d1) (w 0xd40ea85c3022d 0x21b42d38854822f 0xe9c03080fb022e 0x15bc28b85530836)) (q (w 0x1db44da86cd02ae 0x4de1c8813680c3 0xc6a0abc26302cd 0x3ec51e83430842) (w 0x96403e80b682c7 0x1640304085810a 0x19c2030c1ad00b3 0x5ea0bbcbdb144a)))) (q (q (q (w 0x2540db419584b6 0xce019807e8353 0x6d60d580fd0569 0x9c4245804d0b29) (w 0x5cc5dd81790212 0x4220bcc94f00f2 0x58a024c049009e 0x8c40db416389d2)) (q (w 0x9fc07a85c30562 0xacc21e81de83ab 0x7fc0ca41db856a 0x9fc0d58128832b) (w 0x272a094c851109a 0x7860fe816d0482 0x77a0f7c1890bb1 0x219a0efc1ad0536))) (q (q (w 0x2ce416d422385e2 0x1d640c3818102a6 0x76e0ed81dc82a7 0x8c6157820d03b1) (w 0x2ad203bc32100ed 0x18dc19b8aa11266 0x93e2ff851312d2 0x1522131c64d0f55)) (q (w 0x6040bd42bf8752 0x15e0d3805703f6 0x69e14b81890a6d 0xa0401f83971339) (w 0x1eb42898a431562 0xfe2b187b11182 0x16cc0c88387135d 0x15e02b81d88323)))))))) (q (q (q (q (q (q (w 0x8400e80170045 0x760568132802f 0x86a010c0990351 0x2660c2808904b2) (w 0xafa099c1810831 0x11fc2f9841b0d9e 0x13a41a1847b126a 0x6ac07e82aa8353)) (q (w 0xc5409940fd8576 0x178c42b41338576 0x41405d87e08437 0x1c2a05dc00b095a) (w 0x5a082c17d0d1a 0x6a2140c42107aa 0x17dc07d84e90ede 0x6a405d82a28353))) (q (q (w 0x2ee32085f70912 0x18fa0d4c2bb0b89 0x1bbc2f4833b0b9e 0xa5c27482c3034e) (w 0xbac0698038834f 0xdd401d8b5f08c2 0x24dc3f04039895a 0x5940e682eb00a6)) (q (w 0x2a441fb84ad0812 0xa8c3f287bb0286 0x2c32080bb0352 0x190436640bb8c5a) (w 0x5960eb855b0dc6 0x14c11881a505a5 0x6242ad82bb04ee 0x594316850503ae)))) (q (q (q (w 0x2a2c45a40bb8176 0x20fc03a84c101d2 0x2fdc01141659296 0x297c00b80b1087e) (w 0xa5c0c481a70076 0xfa4230403b84ce 0x12b406f83c9014e 0x3444f0803a8163)) (q (w 0xa5c05881650e52 0x12b42448101007e 0x158c5ca86410f6e 0x17dc05d87490f5e) (w 0x1fbc14b870c8077 0xfe3d58a3505aa 0x158c00581a90fbd 0xee01d87f1007e))) (q (q (w 0xc9201fc655101d 0x41436140bb83e2 0x22e4149861d0203 0xbd431780df07ae) (w 0x41420a80c6820b 0x59604d8016820b 0xee326864b0075 0x69e111826b018d)) (q (w 0x153204cc5b10131 0x6a6111828f1692 0x14c41ba85f10085 0x8a021c5990a6e) (w 0x5600f80150036 0x6e48883750615 0x1eda00fc2eb0085 0x1f9a021c7ad0596))))) (q (q (q (q (w 0x2f4a0e6c03b035a 0xa6c2df81ad107a 0x190415141f18076 0x127a161cb310463) (w 0xb0c3ef800b039a 0xb743d441cd83e2 0x192c0f881cd0f56 0x29e06f80a6839b)) (q (w 0xa620e6c64d0399 0x96405b41f184f2 0x289a05bc1490112 0x96613b82bb035a) (w 0x19201dc03b039a 0xe940d7807b01f2 0xbe0cf802e80cb 0x1b3c31f841f057d))) (q (q (w 0x11ec23f85eb0be6 0x6be11981b681f3 0x736178860312a9 0xa66072899b053d) (w 0x246a15fc24b0e29 0xb0e18b818f0b62 0xcc40d0804f0235 0x1e41bd89e90216)) (q (w 0x3e624480f8809f 0x244a08dc05b035d 0x3860b880e10756 0x28d20d0c56f0075) (w 0xbfa0d7c03b170a 0x8140bf868d0d82 0x9dc5e9819b0382 0x288416786410546)))) (q (q (q (w 0xcf40a18b6b0a36 0x28d40d0803b012e 0x12e316804b035e 0x64407f41af9662) (w 0x2aa42b885c70c22 0x66c459419193ae 0x275c0c889c10fde 0x17bc0f081a88323)) (q (w 0x4440c887f10372 0xd6409e81350502 0xc7400a862d0bee 0xec3f982f5068a) (w 0x6bc07d84e90096 0x1fba09ac03b0ade 0x156c2b5887107c6 0x4d43ef800b01be))) (q (q (w 0x4d601d804b035e 0x514112869302bd 0xbdc16b84090a9a 0x28844fc8a910a36) (w 0x2e425f8b6b0286 0x2c2568a491612 0x12c2b7803b0c5a 0x1fba0afc1350076)) (q (w 0x15942b587f10026 0x1f7c5e78bd28323 0x57c13b81910016 0x2ea09ac03b026a) (w 0xf1c2ed816d1266 0xa2c3a1415f8c4a 0x224c49981c10bc2 0x7340af82f90176)))))) (q (q (q (q (w 0x2ee2568bc301c2 0x22cc0e382250345 0xbe4183415f82e6 0x57c16480a701be) (w 0x2e42568b030176 0x1a6c36386ff08c6 0x18b409a83270d96 0xec2b7804b0076)) (q (w 0x814037817e8177 0x66c0e081c5157e 0xcf412187af0a36 0x193407d8a450d06) (w 0x1be231803b0c5a 0x1b1c34580bb0ade 0xc7401d862d064e 0x12e02584ad026a))) (q (q (w 0xec02589c30dc9 0x12e09a8263026a 0x2ee25686f716bd 0x9e1d5802708c1) (w 0x189431184b104d5 0x12e325804a826b 0x28d20afc8ef050d 0xbd402e419196aa)) (q (w 0x12c1ab83510322 0x17841d785448347 0x2afc145845d08c2 0x73444981c1038a) (w 0x3862568bc301c2 0x1a440cd82e902ed 0x9c07d806f0486 0x2e401d862d01c2)))) (q (q (w 0x9e25687a50016 0x15c43f385990935 0x185c01d80430c42 0x29c42fe8683095a) (w 0x9c3d785bf13ae 0xecc005803b0f56 0xd0c274864d0346 0x1b945aa87de804f)) (w 0x9e005804b004e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,2040039),(5,8121024599),(7,10773348932546904498180),(9,15504023604),(10,163),(11,14631420108),(13,8560320664684242632764),(14,8486502182435815637142),(15,70126146885084519554588724),(16,1035919733248090153),(17,9798992004),(18,55615199856721262518239284),(19,9408848350435835510828),(21,3556843525),(22,8560320669634796781608),(23,544992182982221831),(24,262473514868543210628915232808),(25,81922811281449),(28,9298167927778778783841),(29,17113751592),(30,3911124119327598706708),(31,126458937704550),(32,572014334193311791),(35,9150242665829321605160),(36,4764893191),(37,140195853230128),(39,20771641868175169613806342611721855008),(40,118209446797447),(41,125906698272808),(42,104465953792135),(43,4705979597358883394684320961953832),(44,9298203939530951565417),(46,4362502177),(47,8781695140107338227888),(48,76170886965371531002978344),(49,2535541388632694783153534759567392),(50,1040449721154461736),(57,35736879530001),(59,572025879065534511),(61,79723788034088),(62,79723788017704),(63,75325540171817),(64,136349576364152),(65,1013389639879270440),(66,7674624745369370665000),(67,12913153249393488019476),(71,7932901649607612039209),(73,68726792036388),(75,1015895),(76,9335083928977404993576),(79,1013406682913538184),(80,1416267481563032150045984118791972550156320800),(81,572024229798330447),(82,68726792429621),(83,68726725287989),(84,32039412254174128237494276),(85,1144039658134143029),(86,15436669071),(87,8486398587000874860689),(88,1044961016020738101),(91,936843839980765224),(92,876630),(93,13429792690596066328620),(94,136901949571124),(95,563017030409134125),(98,9335083923479846879284),(99,563009331411722260),(100,1026926272452141097),(101,999903580948439182),(102,1031430430359044148),(103,66525151658025),(104,14429610036),(113,10000425012),(114,10000310324),(115,81923415244853),(121,3173159772537013551108),(124,631424381922871249490530517142),(126,118206560108584),(127,968354193227153461),(128,2535603288051588241590765597532164),(129,117656200593472),(130,4611978785392072917012),(135,1148513574035144756),(139,7932847639952155000872),(141,126455045546025),(142,436900845532217353),(145,1040428281952796712),(148,9408668222395538931752),(151,67405289149334536252956812),(152,118761685901447),(153,139099831173160),(154,37783433318904098818736172),(155,32040334703969453666779140),(162,1010196854899893407954611224620),(163,477432143270805510),(167,138555176222816),(168,563017030140936269),(169,8264970098069467463720),(170,17614096554156082120668584334258864148),(171,968380033495343144),(172,15100485719),(173,2072663),(174,69825297129531),(175,8412706203892545069221),(176,468429892758183977),(177,1148536114426151056),(178,119860458823823),(179,968380034569207848),(180,574474002143855664755660357672),(186,125358687567913),(187,1824008431049162756),(188,262474724126350168241903837204),(189,8560118009300698333224),(190,10773348923201055662084),(191,10773348927599370608644),(192,95118829191208),(193,95118829854760),(194,125905692565544),(195,90718635196456),(196,125905154768936),(197,8707908163810150654085),(198,95118829854772),(199,125905692565556),(200,9408848352082485821488),(201,125905155432500),(202,9187307306157555646504),(203,10134519894),(204,1026915284114505769),(208,17113751657),(210,11745419304),(211,309515235771033296773925142548),(213,11208286248),(214,15503515688),(216,12953460776),(218,968378385838432296),(219,1035923583015108649),(220,1116998273119723561),(221,314474552821518694062750154812),(222,1143983581094977623),(228,38388006927186405009727496),(229,68727664648261),(230,68725986779189),(231,8707750515283405938852),(232,101716033871912),(233,6510272580),(234,8486470648991214256169),(235,126459139006569),(236,8560118009300832780328),(237,8560118003802200670248),(238,8560118003803140194344),(239,1040432680804614184),(241,722988418703555085364703068164),(242,13429792686745225437225),(243,66525822763049),(244,66527366406185),(245,139653077254208),(246,1035949974515990675),(247,1031425479670136872),(248,846779546632224820),(251,572024229798355023),(252,38387232118904810627211272),(253,102266259734690),(255,16712015912),(256,9335043405928150999180),(257,38388006936217794929762357),(261,1121515068900688019),(262,105016045478050),(263,69825498636320),(264,69826370838587),(265,105561505751093),(266,4686022491058282971183),(268,1067474069577007252),(269,722987209740900535980469157892),(271,112712895045768),(272,136901815214132),(273,68723436593172),(275,441397847553171506),(276,53332622893088),(277,468430990793498671),(278,4612235524109293625421),(279,2576175536713659888931101622157374),(280,17114513532),(282,8187994189),(283,55528894357545),(284,1044962122311327879),(287,13503588686185123004494),(289,7084297404314439647284),(290,8707732500884695056524),(293,12684992564),(294,8191138089631076319382),(295,172884213733463819398723349341585698930732),(296,38388006936217796809031732),(297,106115355779234),(298,1139507474359156881),(299,106114751766568),(300,140203235115048),(301,11879686184),(302,4095636603756207259692),(305,140202765713472),(306,869295894830612630),(307,11879456808),(309,4021840609816753848364),(313,15100510272),(314,33551455035463848864268334),(315,1466420),(316,12550823988),(317,3173137230899041058820),(321,623988277804234894565006475317),(322,37480611406061045989883948),(323,990906280989720749),(324,32946918338680239438708780),(326,544992186538917895),(330,139102583783488),(331,15638241320),(332,8117414167029421744180),(333,15638257704),(334,828760198978109492),(335,846774597487591476),(336,846777896022474804),(337,16913186940),(338,16711622696),(339,12953526312),(341,101166211055668),(342,101166815166614),(348,12953526324),(349,12415565864),(350,16711622708),(351,1031422182813761588),(352,50581561843732),(353,9335083922380335226932),(354,35738087759892),(356,68725986787381),(358,101166680678452),(360,532363183775460735137344135221),(361,103915527094324),(362,68726389776437),(363,68725986926624),(364,292763115857379348),(365,104465953898548),(366,6510272565),(367,136904768684084),(369,139104865665144),(370,55617155207089474291179543),(371,35738154770449),(381,1062977070778040373),(384,38388006918186353922916405),(385,106115557081250),(386,12685107252),(388,139100905914530),(390,12953559092),(391,307041169819174327052021547028),(395,16980090932),(401,3910998008641085620268),(404,4501460462632102674469),(405,936843840987472014),(407,106115691282594),(408,66527232049160),(410,57180980633668),(414,1026874047126208553),(423,1117016417008877632),(426,127008962699471),(429,3556950024),(430,1026943866785669161),(434,139103657705574),(444,68726725271643),(449,614086268352024416779641086072),(453,15302434948),(458,69827377619015),(462,68725651234869),(468,126457663250566),(469,468412297619251205),(472,14831886423),(473,17113776192),(483,563000534983155748),(484,6174449700),(485,69827377635407),(486,3557105696),(487,15053020595190753755202),(488,1144038014772559993),(491,6778486837),(496,2576175538225075449395465035399212),(503,14429986868),(505,118210252128422),(506,76775349870719781284741294),(507,68725986951233),(510,1787980734951243780),(511,8191327264454120013877),(512,1787965338097467410),(517,4612154448318334148649),(521,76473819184907197804101684),(523,572025875709927444),(532,454896551270432809),(533,57179973926953),(535,53332153065504),(538,8781663611061588770958),(545,68723436593188),(551,6912925715),(555,549493036850495509),(562,55531511652393),(563,31435871780664538833403927),(565,8560329672983143260247),(566,1117016417478754424),(567,139103255052384),(569,136901815468084),(570,314474552821482664165749669932),(577,846777896961876020),(588,2576128482901764983543865538682886),(590,1144039658133823529),(592,16980336855),(601,1117016417612955768),(607,8412278300897062690857),(611,170158797070213363933195702056125531734020),(617,70126146709422142042578965),(618,311992929939422362203222278210),(626,17282032914403956932462165568325222404),(631,139100570034228),(639,3556950021),(640,4362510353),(644,6778806325),(645,8707854109071898083461),(646,999893686149103761),(648,136900204724276),(650,213861857525859),(652,1126026365982359730),(660,56630687858729),(677,38388006936219446277816386),(678,4649056922773817245740),(684,572025879132758024),(704,106115489890356),(707,1842020080779714564),(710,1135032458744864809),(711,7248601189),(712,68726724976693),(724,869298093987987508),(726,38387305910397900708528134),(733,38387305946426697727492102),(737,118209849376915),(738,140202162454580),(739,1148545463832322223),(744,125906430828596),(746,1031425481684066356),(758,6788964835605768577076),(759,123151745196053),(771,69825297096763),(773,139100570148916),(776,1148555905367113890),(777,15053115172981817532478),(778,101158559678472),(791,4026966021),(792,4685972948162437439538),(798,123709890871443),(802,3173137251242355195924),(807,262472306053440095837630251028),(812,270245117720600596),(819,3557031944),(820,29140413915141),(821,1787965337157812228),(823,1751958533056086060),(824,1823994134176776196),(825,3318039),(826,1842008532686258180),(828,140203236565190),(830,68725651152941),(831,262470492037476332793191841836),(832,572025328839942191),(833,1040384846008320041),(835,1567320846489067599),(838,3252517),(841,3350821),(842,122408425186410819356295234),(844,3252519),(847,3350823),(848,1769972931565568044),(849,1787960941393371154),(850,1783483730447679532),(852,1819512527466643500),(853,1842030525603495980),(857,16979329088),(858,117654522871849),(859,139102582997078),(861,14499618272979467206722),(862,32040260813413118392713220),(866,3350845),(870,1135033558257049705),(871,109414159106183),(875,2535563667321644988466722431680556),(876,468400752277356551),(878,14610298737421724516418),(879,572025878663061551),(882,140202094542912),(884,3318097),(888,3318109),(892,3318111),(902,1044961016020475957),(908,936861434180272273),(913,1040435979876663446),(929,68725986967572),(937,136903559970902),(939,9408965495159814340742),(941,122060220809414),(943,3557064723),(944,571992889958408224),(946,3837377668281373466665),(956,2150098844208105591415719610859524),(968,2150098844208105591415721020260358),(979,1117012568181407864),(999,139653278580805),(1004,68724040671285),(1022,127005942448278),(1024,14905541226988472623148),(1042,56631157776466),(1047,69827377741886),(1049,8389435469),(1052,55615273738284145050394711),(1054,1071984270166614182),(1060,139104864895040),(1061,262472306053458114634320543810),(1064,140200082030742),(1066,129757876101284),(1067,722987208486467894123423760388),(1068,9298194966416557285481),(1070,572025879535558743),(1071,129757876101316),(1078,8560329676284295921814),(1079,37480611406061045989883941),(1082,999917328065298598),(1086,136903559659584),(1088,69827377725500),(1089,572025878327337013),(1091,563000534983155732),(1092,38387896246718663949074440),(1107,16711139452),(1111,3911083585281550499844),(1116,68725651284021),(1117,6778429481),(1120,125357211033664),(1123,68725987065921),(1124,120411020517526),(1128,69827377856604),(1129,6778748948),(1130,9194176532),(1131,53329065574417),(1133,3557105686),(1142,9187505438148383998005),(1146,57177826205734),(1150,4538191810746502094868),(1153,136902083592256),(1159,9335115471767049961634),(1165,8707709976289488437393),(1171,614084758006532751171349807224),(1176,6174728245),(1177,468430992672546863),(1179,8389435483),(1181,74962108724252676436459620),(1183,2751725590),(1186,7674638263316085088398),(1190,2751725588),(1191,55528894308390),(1193,1040437078246555688),(1195,139654687866976),(1199,118761685827731),(1200,8121000023),(1202,1035933475532513344),(1205,57177826205732),(1215,4362240017),(1216,127008962560166),(1222,1639370194458083389),(1225,123707944042560),(1227,999900284091367574),(1235,6912925718),(1238,69827377872958),(1240,138553766936645),(1249,8120885289),(1250,37387422310420),(1251,752158315597078564),(1254,6510305348),(1255,69825498669088),(1256,1139515171947372722),(1258,123153758814272),(1259,1148555359436914878),(1261,108305922301972),(1262,37480611392548597437677612),(1264,10805051408),(1265,119688342092277903713206338),(1267,13691822217),(1269,104465954029703),(1270,468430992672219143),(1271,2576168108166656024956687278940204),(1272,562985690569449504),(1276,68725986951200),(1279,6510190624),(1281,57179973910569),(1282,8191129076934129139854),(1284,1117010915222388856),(1285,69827176046639),(1286,139104864895072),(1287,69827377356839),(1289,140203168415808),(1290,2515276312909971341079932716826660),(1292,3837107434709061795847),(1294,572025876515348512),(1296,2751725573),(1297,37480722203628425615786028),(1303,32038895664264827462058000),(1304,47831507435527),(1306,140202765942880),(1311,5838733319),(1313,68726456885325),(1314,1004420927289540672),(1316,68725651284027),(1321,468430992672809039),(1322,127005539819670),(1325,1144020420103487504),(1332,562979093835259945),(1334,108308875231240),(1352,68725987065888),(1356,70126220933327874010955926),(1357,1117015867790123206),(1359,1013422626436186257),(1363,936844940499099788),(1366,9371981942711529709673),(1371,29140346839060),(1373,14905446628856040955950),(1375,5172564151737207253092909745405990),(1376,563017030878896181),(1382,8486475169637499846790),(1388,6912983127),(1394,1010196854899879905402200621122),(1398,454892702644117512),(1402,436899747497435168),(1403,563003285842878496),(1407,136349106503689),(1408,29139809861637),(1409,548917),(1411,69827377520690),(1412,8389402691),(1414,123153825849411),(1419,17046528094),(1420,8120721449),(1422,2147647505),(1424,292768063391268881),(1425,218257487446025),(1429,10847153946333620658216),(1431,3911124117678197047316),(1432,68725986828341),(1434,923334691372802184),(1436,12819202210),(1437,1026926276277772352),(1439,1044961020786090148),(1443,8781713156154913759408),(1446,88859885128368867581952006),(1448,1148545463832068262),(1450,53330676531248),(1451,127006345150599),(1463,16979525696),(1465,544996034964398118),(1466,544992186538844167),(1467,35738288988177),(1471,6778749015),(1472,468430988847120391),(1474,53330676457513),(1475,3173213815732541898756),(1476,4464607518428148318249),(1482,963875881494577216),(1484,563017029805154349),(1486,999917326320287889),(1487,544991085618315332),(1488,4027015221),(1495,32038674249289998237229062),(1499,139103724937380),(1505,6174449683),(1506,119687567288493311217205314),(1507,7121298999747529670801),(1512,860256254814593077),(1513,140202162405542),(1517,222655533981702),(1518,69825498677327),(1526,127008962617540),(1531,7674638256168252833927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755941 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c1a882f70321 0xbe41e34043804e 0xec0b683b3095a 0x7041028abe8097) (w 0x29143d782430336 0x18b4326868301f6 0xecc02584ad0076 0x10c00586e504c6)) (q (w 0x1882013c343004e 0x9a021c6250412 0xea013c1a10c96 0x12c40d3404b879a) (w 0x13f4213814480df 0x1c1c05d834d05ae 0x12b4524866f0d56 0x13a407c40bb9612))) (q (q (w 0x2852070c5f701f6 0x1d942f1826f0702 0x12fa07cc1730852 0xd0c07041918016) (w 0x2ec28d84be81c3 0x1f7c11e82410462 0x2c05c80e10dca 0xec2b780270076)) (q (w 0x19f411e80ba81c3 0x50c02541a1895a 0x12a0d1c0e10026 0x190440280f9069a) (w 0x9c01d823d0346 0x68c005803b067a 0x642025c3b3146a 0x8f412080bb0a36)))) (q (q (q (w 0x5a05dc00b0172 0x17a07cc60f17da 0x138427b8017084a 0x169c5a3405f8982) (w 0x183c30880f9002e 0x17c00a85c713ae 0x16fc256857106aa 0xd0c013823b01c2)) (q (w 0x9c02580bb0dca 0x1eb202fc00b0076 0x2ec25684650c9a 0x17c01d80270096) (w 0x2c01d805f067a 0x6fc03684c680bf 0x1b606c84d30776 0x18bc036806f110d))) (q (q (w 0x19e4009838d05ea 0x1fcc3df851b0ae2 0x18b44ea8241047a 0x1fcc3df804e80db) (w 0x1fbc205805d1066 0xec025802700da 0x17c070862d13aa 0x9e325803b0ade)) (q (w 0x1d6a01dc38d019d 0x3c3af404b815e 0x278c35e868d1646 0x3e035802b0996) (w 0x13ec21383b50151 0x17e0b280b4809f 0x5c4fc84a11045 0x472036c405084e))))) (q (q (q (q (w 0x22bc252845f09aa 0x52459a806d165e 0x118c40d873d04ce 0x27fc06f8b03004e) (w 0x1ac03a807100ce 0x191405c800e80db 0x4344ff8b0308c6 0x2c5c027400f81be)) (q (w 0x1c4035806d001e 0x9c06f89ff021a 0x13e0d88166801f 0x17e0a48b3500bd) (w 0x2cd402f8439002d 0xe344af406d84ce 0x1ec03e83bd05a2 0x1cf2037c06d00ce))) (q (q (w 0x2e8203ac7b902ae 0x13d403740a98c0e 0x23240a08729027a 0x1be00a814301f6) (w 0xb0446982050061 0x37c0378bdd0792 0x1d423180b91606 0x9c09e81430282)) (q (w 0x3c09e804e8063 0x17dc244800f0062 0x6140bd400f89da 0x18d447e863a8063) (w 0x112c1db845e80df 0x434022802b04f6 0x3c0a18b03020e 0x5a2015c0df08c6)))) (q (q (q (w 0x156c59d8965035a 0x6c40184045802a 0x6b40d281d704ca 0x19c02282a703b6) (w 0x156c083810d01d2 0x45c5db403181be 0x6b402280650f6e 0x259407d87290162)) (q (w 0xc40a0855b1676 0xac018813d009e 0x844142400f801e 0xcac2738a048057) (w 0x52407d84390136 0x15c45664031802a 0x2fdc0b584450a6e 0xe405380930e86))) (q (q (w 0x208c2d2808b087e 0xc44648657002e 0x3ec403873d14b6 0x37c45d88d70296) (w 0x17dc5c287b90912 0xe600784ed004e 0x2e22022c16d05f9 0x7dc2db83910bb6)) (q (w 0xa3c0228290809f 0x21bc0fc8612808b 0x1d7c022828f0d8a 0x1241be827b04e2) (w 0x13c42158a030152 0x1e446d894d09ea 0x12b42558b8501be 0x3ec1ff40458172)))))) (q (q (q (q (q (w 0x222443740498982 0xb040a3804d0bba 0x236c1e480a908ba 0x1242a580df00f2) (w 0x1145ee8161170a 0x13b42fb80390912 0x118c05c800f1632 0x29a4214826a8073)) (q (w 0x1264f680ee808b 0x19c026c14900d9 0x12844bf810d0e72 0x18ea03ac65101be) (w 0x1d2049c4cb0b6e 0x2f441f940758286 0x2a6256881e814f 0x191c41140af80ea))) (q (q (w 0x6140e785368163 0x65205ac25b0b4e 0x7ec086818300ce 0x9fc13e81a501fe) (w 0xc740da82b1056a 0x2ee00a82a50286 0x2ce40fd827d0561 0x163c40240d9802a)) (q (w 0x19fc10e80d9016a 0xb1417582f31446 0x3ec05d83530126 0x205c3eb81ff054a) (w 0x37c0a18007101e 0x12b405884a50956 0xbea03ac075015e 0x24e28b85710b46)))) (q (q (q (w 0x1fea03acb8500e9 0x140439740af8c8e 0x26618c80988163 0xe1c13080e70505) (w 0x22c553840307ea 0x52400b85a5087e 0x82c46480bb8062 0x1cbc2be800701f6)) (q (w 0x128c45d87ef0a02 0x386057862d068a 0x66003801903a9 0x138c08a801d0eb5) (w 0x17e400c80bb08a2 0x15f4003814901f6 0x128c31680730e5e 0x22ec3f785ef068a))) (q (q (w 0xac200cc0af01c2 0x9fc21f808b025e 0x1c05d801703da 0x76018814901f6) (w 0x1144271804b1739 0x362025c0150292 0x1f4553838b050e 0x1b400e843f0116)) (q (w 0x524018804b002e 0xa940ff800704ce 0xdf4080401d81f6 0xd1400e80b080e7) (w 0x2bc00c84a30c5a 0x6632d80750ca2 0x7600c80751419 0xc40db83a910e9))))) (q (q (q (q (w 0x136c07d89970706 0x62c03f407d829a 0x25404f8571015f 0x984044807d0b4e) (w 0x1ce42208b9d0656 0x53445d85011006 0x6e403a87f709b6 0x1f600a8019068a)) (q (w 0x2dc042807b0045 0x540188b9d03da 0x1ee0a684db0882 0x1ec04ac5010e71) (w 0x6403e80750fee 0xdd41bd893a80f7 0x44409282170fb2 0x21404481170046))) (q (q (w 0x136c5ce81ad016e 0x1ec032829b0882 0x1d43fb814d012a 0x6400e881f0946) (w 0x2c7200cc01500fa 0x12b43db401d8282 0x645b740758f56 0x1ec32e807480f7)) (q (w 0x69415a407b8032 0xa9407d8b3901b2 0xbe432c407d802a 0x6403d8848810b) (w 0x2c60a58166812b 0x25405440bb8362 0x1c8a03dc07b0fee 0x2c419980fb04ae)))) (q (q (q (w 0x19843da4095854e 0x1ec32d807b0032 0x1ee0d582b28033 0x1b2054caff0219) (w 0x3ec464814911aa 0x50c24480df0152 0x1b605d87f70f6a 0x188422483770511)) (q (w 0x7ea054c45d08c2 0x47c01a8113048a 0x2fdc553803300fe 0x87c21f808b0b4a) (w 0x5a01ac01504d2 0xd4058c0311192 0xb2417588db01d2 0x50439c8b6f103e))) (q (q (w 0x22ec40183cd027a 0x1ed43fb806d0912 0xd603687f7170a 0x1d6c2f9811b056d) (w 0x540fd406d815a 0x36600a832e815b 0xb4a070c0150611 0x5418140e7802a)) (q (w 0x3fe00a825281f3 0x104a080c015121d 0x5459c4111802a 0x43e00a810e8227) (w 0x21b208dc0150499 0x54286411d802a 0x49600a8b9c823f 0x832066c0150199))))))) (q (q (q (q (q (q (w 0x5402b412f802a 0x1ed43308034802b 0x51e26d812480af 0xd20abc8b9103d) (w 0x15c00c81570caa 0x3ec0368138806b 0x67402081c480af 0x14dc1fa89e680db)) (q (w 0x96c2d3818502f6 0x7fc152807d03e6 0x19443db407d800e 0x19743d741578cba) (w 0x23b40ab4161800e 0x1eb20abc03500fa 0x1c32e87af05aa 0x55c328814f00fa))) (q (q (w 0x55e01a8647006a 0x2a20b2c65d0069 0x17fc16481f705f2 0x146c06f86510f6e) (w 0x55c3d280190192 0x1c0b287af0f72 0x196c3d540c9806a 0x191c01a81650192)) (q (w 0x22e40a740c9806a 0x1f65c2807c82af 0x1f603e865102ad 0x138c0258261023d) (w 0x37c46988048097 0x55e03e86511662 0x19440a788830155 0x32400c807d02ae)))) (q (q (q (w 0x2cc44074019806a 0xd4323801880fb 0xaa401081388033 0x13c42008bc48043) (w 0x6416e87e8806b 0x52c07c83608157 0x2ac33087f68193 0xb8c40f40ab8f6a)) (q (w 0x2ac3fb8b3101f3 0x17a43ab41398032 0x2d442a9883d0d9e 0x55e2df81ad0686) (w 0x143a07cc01901f1 0x11c04d863d090e 0x59608f80b7128a 0xdc08a850b0f4d))) (q (q (w 0xcc03f82190242 0x22404d809f08da 0x20a01bc261128a 0x11e0788081008e) (w 0x1ca03fc14d02c9 0x27141eb8293040e 0x34c039c2f5018e 0x22c059812d0242)) (q (w 0x1fc26e84b308da 0x1ce42208267008e 0x642ff8667027e 0x4e40a680ab01f2) (w 0x1fc325882080ff 0x1264086407f8272 0x53401b4083947e 0x1c640db40378882))))) (q (q (q (q (w 0x47c3fe82b50966 0x5341c180370226 0x3a41ad40378882 0x20c09f8739006e) (w 0x643f488130fa6 0xd1403f81b90272 0x192c09c40378156 0x47a01bc0371042)) (q (w 0x13405b804709ae 0x2bfc220807900ce 0x47201bc139006e 0x6ac15a4047835a) (w 0xdc00c887c80ff 0x26e59887de8107 0x8a03ec07d0fe1 0x4a407b812901e2))) (q (q (w 0x37c2ff80728157 0x31e32387ec8167 0x1d4c041865b0135 0x1172041c0370032) (w 0x37c32d865d00ea 0x20c01b815b088e 0x1ce06f80728137 0xdc32880190545)) (q (w 0x17fc039809a81f3 0x2cc4453407381f2 0x191c039865b0ff6 0x2092039c09b006e) (w 0x14a451880eb0b5a 0x3e622380df134e 0xda08ac65d006d 0x194c14a411d82c2)))) (q (q (q (w 0x45403a8930823f 0x640418037023e 0x50c114401989da 0x6604184c90032) (w 0x47407c865d0f61 0x3e60418073006e 0xdc003865b00f9 0x1f604180f902b6)) (q (w 0x3ac2dd865b0fe5 0x1f44d385291462 0x1cc041803701be 0x133c05140198032) (w 0x644ab803680e7 0x20c04d80971662 0x6432380368033 0xe5c03583bc8033))) (q (q (w 0x1f601c8018806f 0x13fa041c365101d 0x1de204dc00301de 0x28e086806b00e2) (w 0x5f207cc1a5055d 0x294293409b8136 0x9744d640a58a12 0x1f8a08ac323105e)) (q (w 0x47600c87f1001e 0x64397800f0e59 0x4860138810823f 0x9c3fd80390fd9) (w 0x96c02340398032 0x9ec3af816b0246 0x19c035807101d2 0x48e14d810d020e)))))) (q (q (q (q (q (w 0x4a608580f30775 0x95425e843f02bd 0x3ec02380b10132 0x25fc08f82670536) (w 0x25406f87f90f56 0x17dc244811d001e 0x195c3d440998032 0x1fac06f81230286)) (q (w 0x2643ef87bb0106 0x20141ba8b3e8107 0x45c1c683310776 0x19405b8a9900ce) (w 0xa6c26d80fb024a 0x140439d8441035a 0x6404a86550f6e 0x1faa032c083007e))) (q (q (w 0x19604180650caa 0x6436686550239 0x20c32a80608133 0x1942ad80190132) (w 0x196013882280c3 0x1f2030c09700c1 0x6403080838ade 0xfc3f840998fc6)) (q (w 0xe344c0403f8132 0xdd40e180cf0336 0x168c5db885f02d6 0x139204cc0790ade) (w 0x1e458c856f1602 0x640b9875f129e 0xd740418018816f 0xfc00c80610132)))) (q (q (q (w 0x20c04981748107 0xfe32a803f00c2 0x1842b7807d0ff1 0x20e01f87eb0032) (w 0x169c04480af013d 0x6e439d87fd04c2 0x3a413983450a02 0x145c2b8823911b6)) (q (w 0x163400c87eb0bee 0x18401f880f0106 0x234c054403f812e 0x37c256841717ba) (w 0x29c3d240618bfe 0x179c0d6809504da 0xda41b587c70f76 0x198a030c5ff00c2))) (q (q (w 0x1843f887df012a 0xfc31686170bee 0x110c08a40618032 0x1e40e48173046e) (w 0x712041c0190ade 0x24e2ff8a0b141e 0x2c6410181cd0229 0x15bc03c80930392)) (q (w 0x166442a40998032 0x1fbc221859102d6 0x24c0e48083022a 0x1fc400c856f00f2) (w 0x9b4022409f8132 0x220418e82b107e2 0xc0418f8ac10372 0x3ec04f834505ea))))) (q (q (q (q (w 0x24c58c85ff0bee 0xfc00c856f00f2 0x18405c80990fbe 0x19843d44045807e) (w 0x19c536853680c3 0xb601681850b4e 0xb43d688c10149 0xbac4ed8536805b)) (q (w 0x2cec05a81850b4e 0x11c54c838d005a 0xa6c4a9801901f6 0x19843d784db01be) (w 0x2cc022803f00c2 0x145422b402d807e 0x88c1ce81e50e0e 0x17fc041811504de))) (q (q (w 0x15bc03c80930392 0xb401f80b90032 0x2bb41a580b6808b 0x22041f8831f04d6) (w 0x11417a8ac10602 0x2c6403c81c90126 0xfc2ff802d0ade 0x88c08a402d8032)) (q (w 0xa6c2354045882e 0x11e3d787ab12a6 0xccc153821d0191 0x162c42e87f280c3) (w 0x18406f80448107 0xfc04180470362 0x19841a74045805a 0x118c00c85f7008a)))) (q (q (q (w 0xb400c89c3005a 0x1144e180b2808b 0xb601f8019005a 0x1fb2022c0270f71) (w 0x64022864d012a 0x1f603e810280c3 0x18600c80610ade 0x184049c6610ff5)) (q (w 0xb40908045004e 0x9c3fd40618032 0x26600c8b31012b 0x37c38687cf1389) (w 0xa6c17a80990c96 0x1c3204cc0190242 0x484013849d0ae2 0x1fb204cc0190132))) (q (q (w 0x264030409f804e 0x24a030c02d007e 0x55a049c7b905ba 0x1842318a130536) (w 0x24e030802d0126 0x3542c3803507f9 0xf3c03186dd01b6 0x2bdc21782d702aa)) (q (w 0xbd43e387f10286 0x1fea01ac3450426 0xd414d815705ba 0x184231802d007e) (w 0x118c1e880358126 0x192c00c802d00c2 0x270c00c402d806a 0x2042016c02d00c2)))))))) (q (q (q (q (q (q (q (w 0x195c3f540358c96 0x1ea201fc019001e 0x6401f800f801e 0xfc35987f8807f) (w 0xdc04d403f84e6 0x1a54468842d0b36 0x1a344d6882f07c2 0x1aa435283230ce6)) (q (w 0x105c11180b90ac6 0x12408440378032 0x1aa435286731646 0x1d7c14885e3042a) (w 0x12605c80190ac6 0xa3c17582a706c1 0x8544d685e3063a 0x278402480370b72))) (q (q (w 0x740d885ff0ac6 0xfc01684170446 0x8545d740378032 0xd9c004836b0a8a) (w 0x158c1118417006e 0xfc05c85ff0032 0x1f7a004c0df005a 0x2633080090176)) (q (w 0x21a007c00f0031 0x26b441786f90b6e 0xa3a01bc3230d52 0x2d449982eb0bc6) (w 0x8742dc811b135a 0x5343d68297006e 0x158c07d84db05aa 0x105c11187b10f52)))) (q (q (q (w 0x37c00787ab0032 0x2601f802d0012 0x6408180bb0089 0x18c45aa40098012) (w 0x215c124851316e6 0x1a845d7868d0d5e 0x2d52007c0190d4a 0x3a01bc0410642)) (q (w 0x9ec17682710186 0x41c4bf80b90146 0x434038806b05b2 0x642b180370286) (w 0x86c4f6400f9606 0x424077800116ea 0x1a3400c85631646 0x215c09b8b4c8003))) (q (q (w 0x4001800504e2 0x1a94339868d0d32 0x2401685630d52 0x294c18740018032) (w 0x18dc2ed85dd0c0a 0x158c2dc86810c76 0x2401680b9001e 0xb1405c80010032)) (q (w 0x74402640018012 0x3ec1f984a10562 0x1cea001c7f90e5e 0x25fc0018655028e) (w 0xe147826d0012 0xc7400186b70fd5 0x7f41798ab706a2 0xb4004800f0002))))) (q (q (q (q (w 0x2405980df1606 0x158c27680388003 0x28d43fd40038032 0x6403280030caa) (w 0x1f7a000c001005a 0x412001c7ed0c96 0x6004800105ea 0x2002c0270fb5)) (q (w 0x158c005400181be 0x601680010032 0x9bc0208ab70509 0x5c4334896b0526) (w 0x644a681430ac6 0xa1429d82268013 0xa3c0b6800f8056 0x9ec138875f0186))) (q (q (w 0x2c6405c81090012 0x50c2b1807900da 0x261cb8019129a 0xc8c0e2853f1359) (w 0x241118085145e 0x158c03c806d0172 0x644a68143003a 0x178c303828e8013)) (q (w 0x158c01789ed145e 0x181c14240378032 0x25aa01bc0370f22 0x11d201cc16d156e) (w 0x79c27980370446 0x253400e81430012 0x2c6405c80390212 0x642b1807900da)))) (q (q (q (w 0x7630284d08013 0x9bc3348b87001d 0xe5c3c88109050a 0x2e403c806d0072) (w 0x3e00c85631632 0x14fc037801d0c6d 0xd241a686f911ea 0xe443c8800f1576)) (q (w 0x2e401c894d072e 0x158c03c806d1632 0x27b2007c0090032 0x763c8828f0bc6) (w 0xa142db864f0c0d 0x1b400e80090056 0x1e408480390172 0x79c1f385631632))) (q (q (w 0xae00c800f019e 0x19ac21986871785 0x1ba4378802f0756 0xb1455d834d0d4a) (w 0x33c1f3802b12fe 0x244a6800f03ce 0xe405c806d003a 0x158c58c80790212)) (q (w 0x9ac1bc400f8032 0x1be42db84d1078a 0x1aa419186390c6e 0x3c17a82f10bfe) (w 0x1b40bc8009003a 0x1e40848b190172 0x2600c85630072 0x64004856300f9)))))) (q (q (q (q (q (w 0x7626d8056801f 0x9c00787fb0666 0x4f429c8103008a 0x3e00c8009129a) (w 0x2fdc0958033153d 0x251402f801700ae 0x12c26d82610112 0x1fec22081470062)) (q (w 0x50c00180270e7a 0x3a4004800f12fe 0x14e44a68109027a 0x403c8019005a) (w 0xb42b1800b01be 0x44c1f940018032 0x262578ae48007 0x2e7a007c5690fc1))) (q (q (w 0x280a00cc3950796 0x10c14483eb0396 0xae2b785ff11a2 0x1a7c13a85631655) (w 0x1b7c0418009094e 0x21740a884f9085e 0x262ff84ed0992 0x156412884c50055)) (q (w 0xb6000856f00f2 0x7640ee812f00a9 0xbe00081ab0576 0x400d801f11a1) (w 0x18844c686248037 0xce2d3891a803f 0xde000830503e1 0x92a01cc143041d)))) (q (q (q (w 0x40c6403f8002 0x10e000829c8083 0xb6a022c0010599 0x415c40498002) (w 0x136000829e8097 0x9da02ac0010541 0x413c405f8002 0x18e000817e80c3)) (q (w 0x64a035c001031d 0x418b406d8002 0x1c6000847280df 0x13ba03ec0010179) (w 0x407340858002 0x2260008510810f 0xfba049c0010441 0x406840998002))) (q (q (w 0x28e00086a28137 0x2772052c0010b01 0x42d440a78002 0x2be000830c8153) (w 0x120a059c0010679 0x42e240b58002 0x2ee00085d0816f 0x17b205ec0010ba9)) (q (w 0x408840c38002 0x33e00081e28193 0x182a068c001021d 0x430a40d58002) (w 0x33600080cc81b7 0x4a062c0010189 0x415540138002 0x39e00082de81bf))))) (q (q (q (q (w 0x92071c00101c5 0x415e40258002 0x39600080e481df 0x61a081c0010311) (w 0x402e41058002 0x42600082ba80bb 0x14a087c0010301 0x40f740538002)) (q (w 0x45600081328223 0x5208bc00102a5 0x407e40158002 0x47600082c281fb) (w 0xa6208fc001057d 0x412c41238002 0xbbc17b825c8003 0x4ae0dd882f135a))) (q (q (w 0x170404e83a30869 0x394011409d89ba 0xf14258802a825b 0x19d40cf80ce8057) (w 0x12a400f40cf8d26 0x33a00fc70f079e 0x19d2067c0dd01ae 0xdf41bb801f089e)) (q (w 0x17fc0398a310a52 0x33c11a801e81bb 0x53c40f40dd81ba 0x25604a87f6825f) (w 0x8a04fc09f0fd1 0x44402f80bd01c6 0x40c14b802f0212 0x33c1e7405380a6)))) (q (q (q (w 0x1e44a6804f13fe 0x1fe43eb89cf009f 0x118c05c805d0a36 0x2e02081c0530aca) (w 0x146c027411182d6 0x2c64027c0530aca 0x118c05c805d139e 0x444026413380a6)) (q (w 0x34c06b806f04f6 0x44603c894d0216 0x159408181330f7e 0x14c510846300be) (w 0x5ac50c410380ba 0x35c037804d04f6 0x1e44a6893f01a6 0x40c3e3880f0ade))) (q (q (w 0x14c009805f1442 0x2b2081c46300ba 0x26c011805113a2 0x2a9c08040ad80be) (w 0x47421f84bd0116 0x3ec2d180b10292 0x14c11d82470e72 0x23c02e83568163)) (q (w 0x17c24485670162 0x207c009880d00a6 0x2884088408f8206 0x19409080050aca) (w 0x174029801300be 0x2082058c463011e 0x23c058881f0c82 0x534089801c811f))))))) (q (q (q (q (q (q (w 0x2c64a680d3023e 0x14c02e801300be 0x2f6c4a6408f811e 0x40e0a6801c8203) (w 0x4aa080c10100a5 0x2e0436c8111868e 0x1a3403186a90202 0x288423180b90d4a)) (q (w 0x27c42ff851b026a 0x14c02e8761143a 0x340518b068267 0x27c43b086a50266) (w 0x2e4029805d143a 0x36029856f08c6 0x153406783af0455 0x13545aa8145139a))) (q (q (w 0x6845248409007a 0x12b416b83f71522 0x159400280b90a36 0x344f884630242) (w 0x1602e80530026 0x17c00280b10129 0x34029805d0026 0x1ac0194005811e)) (q (w 0x8ec1238739024a 0xd5c006c00500a6 0x13e444084c105d6 0x1fdc04784ad00ba) (w 0x5240104033800a 0x1ce427c84c1007b 0xfcc029805d048e 0x17c019831d0562)))) (q (q (q (w 0x4c04784ad01f6 0x18a035c0050fee 0x1a340e081c50052 0x2e64029851b0d4a) (w 0xc7c1f9819b00d6 0x12b4019831d0642 0x118c05c805f0fee 0xa6002808f0bfe)) (q (w 0x136c0a3803f0019 0x14c12387390052 0x3602e8357000a 0xa4006831d0205) (w 0x14c2b380530026 0x360098005101a 0xd0c5e984e90041 0x91c39c8149016e))) (q (q (w 0x2084029801300be 0x1fdc5aa8005001a 0x32c08f4021800a 0x17c0db80d100b6) (w 0x132014c0530026 0x32c09d806d0232 0xa402882330046 0x2f4c07d81630136)) (q (w 0x13a401e84e900be 0x8418e80b717a6 0x2084029801300be 0x20843258005001a) (w 0x132002c005001a 0x44a006c06d01ca 0x3ec010c07d0176 0x2082002c00501de))))) (q (q (q (q (w 0x14c009881103d2 0x11bc4e7804e8053 0x2e402e82a30caa 0x1fa400987e30f76) (w 0x402019c005013e 0x1aa434680631702 0xcc4f88a1d0d4a 0x27c2b287611442)) (q (w 0x2e402e851b0fd2 0x1400987e30f76 0x3bc010403380a6 0x65c036801a8043) (w 0x196c3ef84ad0042 0xcc3a980c70afa 0x270c0294005800a 0x1fda019c0050037))) (q (q (w 0xce00280330072 0x372006c05f0019 0x1cc029851b00f2 0x20343e980970bfe) (w 0xcc0ac88130026 0x5644068567000a 0x1402980130066 0xf3c067810c8067)) (q (w 0x159c2178af505ae 0x146c3fb84ad00f2 0x1f4c04b805300ba 0x9c4098013101a) (w 0x192c00280330052 0x1600280330052 0x3dc07880bd0045 0x86077805f0042)))) (q (q (q (w 0x15945ca4005800a 0x2b2019c7af0f6a 0x47201cc06f0226 0x34c46b872904c2) (w 0x1bc0068039018a 0x36002805300be 0x343db80750059 0x1ea43d280b90a36)) (q (w 0x3600287ab00a6 0x193a016c0051325 0x47c2ac80d30056 0xc740898079105e) (w 0x17c28d814d003a 0x1ebc2b287a50172 0x3401684ed00a6 0x3600980050f52))) (q (q (w 0xd840b5823b12d5 0x334057814b014a 0x4c3f185650096 0x36006809900a6) (w 0x143da80990fd1 0x1ee404c87ec803b 0x1400e8027001a 0x14c0098032801b)) (q (w 0x160068463000a 0x2f1a009c01b0019 0x4f40a08739015e 0x3433087f7041e) (w 0x4c002804b019a 0x214405e80808037 0x12c009801b0052 0x8402f800d000a)))))) (q (q (q (q (q (w 0x3605a8198800b 0x8ba009c1050085 0xda00dc9371066 0x360028061001a) (w 0xac401180450225 0x42402f80fb0136 0x86059801d81fa 0x2140114029800a)) (q (w 0x271c001402d81aa 0x17c0fe824102de 0x804091838a8067 0x52400b84bd0116) (w 0x29c173872f0062 0x17c3fc806f0942 0xca422f4037800a 0x19ac083844b0182))) (q (q (w 0x7140e0806917b6 0xe541e5842a8073 0x66c01c83470dae 0x20cc18e82b70073) (w 0x1a9401b85ff105e 0x57407d80330d52 0x15bc3df87ef00be 0x1402e87611442)) (q (w 0x2a6c1bd803a8067 0xcc26080050fde 0xa6014801d0172 0x1401480210f55) (w 0xa401087f68053 0x65c03f4021800a 0x454042802d0226 0x30c15140298212)))) (q (q (q (w 0x2cc08480290067 0x843f487e10fbe 0x3641b04021800a 0x82014c0af0296) (w 0x38c09640378132 0xa9c01987e08077 0xdc01087df0166 0xce0108657000a)) (q (w 0x174c00b80910489 0x5450481311192 0x7d408780450046 0x2bc014809b0912) (w 0x1fdc05981b1054e 0x1401080330fd2 0x65c089807c802b 0x5e0388093021e))) (q (q (w 0x21c0d2833f055d 0x54152805f002e 0x8600280b3002f 0x36a014c0ef0029) (w 0xa400b807900ba 0x5432e80210f56 0x4240d282ac802b 0x4240d589ea802f)) (q (w 0x454089802d0043 0x5408484630546 0x50c58680088053 0x42441c4009802a) (w 0xa40048015008e 0x2446387b48013 0x2600a84c90052 0x118c0ff848501cd))))) (q (q (q (q (w 0x52004c009002a 0x27c40504029812e 0x13242ff81510dbe 0x50c00a8b0d0106) (w 0x1ed42b58b94805b 0xa401680050f5a 0xa6004801508c6 0x50c077807901b5)) (q (w 0x1eba004c0290012 0xa4003800915b2 0x32004c0150992 0x2a40d880ff04be) (w 0x3602580af0296 0x119c41740098012 0x1f4159831d0336 0xa6077805f01d2))) (q (q (w 0x2400a89610fdd 0xbc01d402d800a 0x7fc08b808900e2 0x2401687f701de) (w 0x144c01489a6805f 0xbc2b08015012e 0xb43fb80070fe2 0x2600280090fde)) (q (w 0x1440280158caa 0x1400e87e08053 0x1564015801e805b 0xb44f880790d56) (w 0x17450e807703ae 0xa42ff87ff0f86 0x1eb200fc0050a72 0x1f8400f802b8132)))) (q (q (q (w 0x4444b5401f800a 0x1a9434680630ade 0x28844f88761026a 0x1f0c02e8a1d005a) (w 0xa400f85ff0ffe 0x143f0802b000a 0x7c32d8802803f 0x2200fc0050012)) (q (w 0x7e00f802982b2 0x200c015c65b0011 0x2200fc005003e 0x6b428c402d8cc2) (w 0x114c07a85c30192 0x3f408a80b50046 0xbe002805f0212 0xbc00181a501c1))) (q (q (w 0x4a2001c05f022a 0x288403c894d01ae 0x143eb805d1362 0xbe004801d0caa) (w 0x156c02c81ad10b1 0xbc2b58003000a 0x12a40bb4003803e 0xbe419828d049e)) (q (w 0x4ac18e803907e5 0x288435486a5005e 0x17c02e8a1d0ec2 0x2fc00e88331632) (w 0xc2ff80b9003e 0x6b407d80de8007 0xc2b581d70212 0x22001c005003e))))))))) (q (q (q (q (q (w 0x15a017c00304e6 0x8fc26d831d0a72 0x1c4c268814d0036 0x24dc00c86bb0dea) (w 0x13b43d2801d1182 0x17fc05c80030012 0x1400f802f1486 0xe00f8569005a)) (q (w 0x5600180150fd5 0xd5c033823b03bd 0xacc074805d0216 0x4240d682af063a) (w 0x24dc127401980be 0x1eec00c87e3045a 0x2fc02e8a1d0fca 0x3c35a85ff0f52))) (q (q (w 0x14001801f002a 0x4ba001c0090cc2 0x2400184ed0caa 0x12a42ff89ee801f) (w 0x2740468022802b 0x21c08d8927024e 0x54069880d14aa 0x53402f87d3129a)) (q (w 0x1742ff80bf0012 0x212a00ac4b10946 0x242768015066a 0x12c4254837b0fa6) (w 0x7404d80fb09b6 0x11b449340158012 0x2c8439c8031024a 0x17426d888105d6)))) (q (q (q (w 0x740a680990f6a 0x104026401b8012 0x6cc01180870236 0xc741f9805716ae) (w 0x5408680d30036 0x26c0a6801d00f2 0x3ec02f84db0172 0x2643da805d0012)) (q (w 0x3c00180090cb6 0x15b400e400f803e 0x1fa2007c00f003e 0xe00780030056) (w 0x414040400f8052 0x8401d80550092 0x5c0098080802b 0x8400a803b010e))) (q (q (w 0x1ec01d401380be 0xfc02280550102 0x17c0098113021e 0x25a009c00f0212) (w 0x28843384015905e 0x2f6a00bc0ed01d6 0x5c085810700d2 0x25c2ff80bf1002)) (q (w 0x143a00bc01f0006 0x130424384410762 0x5c5bb80150e72 0x19843da805d029a) (w 0x4c00788130fa6 0xc231801f0012 0x3e2001c0090cb6 0x26084805f0682))))) (q (q (q (q (w 0x2ab4005801d0fd9 0x140018539004e 0xec0438054801f 0x208408480aa8027) (w 0x4a00ac003001e 0x2400a8011020a 0xc084800f1042 0x6400181208013)) (q (w 0x4406400f8012 0xc004800f1042 0x194401288228003 0x20442af87cf054a) (w 0xc4038001000e 0x260008647000a 0x243fd865b0001 0x600086470006))) (q (q (w 0xa9c061865700c9 0xc00087b9100e 0x260018821000a 0x1fec001800103d5) (w 0x1ed2004c0030012 0x2400080270c9a 0xc00089030013 0x432e80088003)) (q (w 0x2623180b28003 0x1400180b30129 0x35c079400f8002 0x1e44a683310216) (w 0x15ac005805d1442 0x1f6c40387b91042 0x2e00280030002 0x200c1bd81d3001d)))) (q (q (w 0x1400580270fee 0x2005c00b0c96 0xc4ab80050012 0x191c00540098016) (w 0x6f45bf40098012 0x2440387ed0ff6 0x2c32380050006 0x40048174801f)) (q (w 0x192c4034009800a 0x160018005001e 0x3bc4d3839305c9 0x2c002800100be) (w 0x2c00380350012 0x68003001e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s2755941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4143,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1078 21),(R u101 Z1939 101),(R u57 Z3111 57)⟩,⟨(R (R Z272 u5 5) u14 14),(R u121 Z1280 121),(R Z2222 u123 123),Z3430⟩,⟨(R u12 Z567 12),Z1527,(R u128 Z2467 128),Z3769⟩,⟨Z920,(R u42 Z1729 42),Z2688,Z4027⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4166,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z349 u69 69),(R Z1340 u122 122),Z2325,Z3517⟩,⟨(R u78 Z719 78),Z1562,Z2551,Z3868⟩,⟨(R Z957 u27 27),Z1809,(R Z2777 u56 56),Z4048⟩⟩,⟨⟨(R u65 Z71 65),Z1193,(R u120 Z2057 120),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u1 Z420 1),(R u91 Z1427 91),Z2382,Z3601⟩,⟨(R u12 Z795 12),(R u91 Z1597 91),(R (R Z2615 u59 59) u179 179),Z3982⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1873 37),(R u120 Z2838 120),Z4086⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1224 120),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u42 Z479 42),(R u85 Z1482 85),Z2420,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),Z1653,Z2651,Z4006⟩,⟨Z1041,(R u101 Z1901 101),(R u57 Z2926 57),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4148,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1085 21),(R u37 Z1960 37),(R u121 Z3132 121)⟩,⟨(R u78 Z287 78),Z1296,(R (R (R Z2275 u76 76) u100 100) u106 106),Z3488⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u78 Z1536 78),Z2474,Z3811⟩,⟨Z924,(R (R Z1760 u100 100) u106 106),(R u37 (R u21 Z2710 21) 37),Z4032⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1142 21),(R u36 Z2018 36),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z373,(R u91 Z1375 91),(R u42 Z2335 42),Z3524⟩,⟨(R u79 Z761 79),(R (R Z1578 u15 15) u27 27),(R (R Z2563 u58 58) u178 178),Z3903⟩,⟨Z969,(R Z1814 u100 100),(R u120 Z2793 120),Z4069⟩⟩,⟨⟨(R u1 Z92 1),(R Z1205 u56 56),(R u57 (R u42 Z2070 42) 57),(R u128 Z3296 128)⟩,⟨(R u65 Z441 65),Z1438,Z2388,Z3609⟩,⟨(R u79 (R u78 Z805 78) 79),Z1609,(R (R Z2620 u59 59) u179 179),Z3988⟩,⟨Z1016,(R u37 Z1880 37),Z2851,Z4090⟩⟩,⟨⟨(R u12 Z149 12),(R u120 Z1228 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3319⟩,⟨Z512,Z1496,(R u79 Z2427 79),Z3694⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1677 1) 37),(R u36 Z2661 36),Z4012⟩,⟨(R u21 Z1049 21),(R u37 Z1907 37),(R u121 Z2939 121),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4153,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u121 Z3144 121)⟩,⟨(R u78 Z293 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3495⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1540 78),Z2488,Z3818⟩,⟨Z928,(R u36 Z1771 36),(R u101 (R u85 Z2736 85) 101),Z4037⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1166 85),(R u36 Z2029 36),Z3226⟩,⟨Z401,(R (R u91 Z1390 91) u123 123),(R u42 Z2346 42),Z3551⟩,⟨(R u79 Z771 79),(R u91 Z1584 91),(R Z2589 u122 122),Z3910⟩,⟨(R u91 Z979 91),(R u36 Z1825 36),Z2797,Z4073⟩⟩,⟨⟨(R u1 Z104 1),Z1216,(R u121 Z2102 121),(R u128 (R u120 Z3301 120) 128)⟩,⟨Z455,(R u21 Z1452 21),(R Z2404 u15 15),Z3613⟩,⟨(R u79 Z812 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2641 u123 123),Z3992⟩,⟨Z1023,(R u101 Z1889 101),(R u128 (R u120 Z2894 120) 128),Z4094⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u57 Z1245 57),Z2198,Z3325⟩,⟨(R u91 (R u79 Z550 79) 91),Z1507,Z2439,Z3747⟩,⟨Z897,(R u101 (R u65 Z1703 65) 101),(R u120 Z2674 120),Z4016⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R u121 Z2943 121),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4159,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),(R u101 Z1995 101),Z3166⟩,⟨(R u79 Z334 79),(R Z1336 u122 122),(R u101 Z2307 101),Z3501⟩,⟨(R u78 Z700 78),(R u78 Z1546 78),Z2537,Z3824⟩,⟨Z932,Z1782,Z2753,Z4043⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1170 85),(R u120 Z2047 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z406,(R u91 Z1421 91),(R u78 Z2370 78),Z3559⟩,⟨(R u79 Z775 79),(R u91 (R u79 Z1591 79) 91),Z2594,Z3915⟩,⟨Z989,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2824,Z4078⟩⟩,⟨⟨(R u65 Z118 65),Z1220,(R u42 Z2135 42),(R u128 Z3306 128)⟩,⟨(R u42 Z469 42),(R u21 Z1464 21),Z2413,Z3661⟩,⟨Z830,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2646 u123 123),Z4000⟩,⟨Z1037,(R u101 Z1894 101),(R u120 Z2908 120),Z4100⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u121 Z1268 121),(R Z2217 u123 123),Z3372⟩,⟨(R u79 Z556 79),Z1518,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3755⟩,⟨Z903,(R u36 Z1724 36),(R u120 Z2680 120),Z4021⟩,⟨(R u85 Z1068 85),(R u101 Z1934 101),(R u128 Z3097 128),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4145,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1080 21),Z1957,(R u57 Z3112 57)⟩,⟨(R u78 Z284 78),Z1288,Z2255,Z3441⟩,⟨(R u12 Z570 12),(R u78 Z1529 78),(R u128 Z2469 128),Z3773⟩,⟨Z921,(R u42 Z1730 42),(R u120 Z2691 120),Z4028⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4167,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1133 21),Z2009,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z353,(R u91 Z1369 91),Z2329,Z3519⟩,⟨(R u78 Z720 78),(R (R Z1574 u15 15) u27 27),Z2557,Z3899⟩,⟨(R Z962 u27 27),Z1810,(R u120 Z2790 120),Z4049⟩⟩,⟨⟨Z88,Z1194,(R Z2059 u100 100),(R u128 Z3293 128)⟩,⟨(R u1 Z421 1),(R u91 Z1429 91),Z2383,Z3602⟩,⟨(R u12 Z796 12),(R u91 (R u79 Z1598 79) 91),(R (R Z2616 u59 59) u179 179),Z3983⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1874 37),(R u120 Z2839 120),Z4087⟩⟩,⟨⟨(R u65 Z130 65),Z1225,Z2170,(R u128 Z3313 128)⟩,⟨(R u78 Z491 78),(R u85 Z1488 85),(R u79 Z2421 79),Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),Z1659,(R u36 Z2655 36),Z4007⟩,⟨(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4149,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u121 Z3137 121)⟩,⟨(R u78 Z288 78),Z1305,Z2276,Z3489⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1537,(R u128 Z2475 128),Z3813⟩,⟨Z925,(R (R Z1762 u100 100) u106 106),(R u37 (R u21 Z2716 21) 37),Z4033⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1144 21),Z2020,(R Z3209 u122 122)⟩,⟨(R Z375 u136 136),(R u91 Z1378 91),(R u42 Z2340 42),Z3525⟩,⟨(R u79 Z764 79),(R (R Z1579 u15 15) u27 27),(R (R Z2565 u58 58) u178 178),Z3905⟩,⟨(R u91 Z970 91),(R u36 Z1819 36),(R u120 Z2794 120),Z4070⟩⟩,⟨⟨(R u1 Z99 1),(R Z1206 u56 56),(R u57 (R u42 Z2074 42) 57),(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u65 Z446 65),(R Z1446 u76 76),Z2390,Z3610⟩,⟨(R u79 (R u78 Z806 78) 79),Z1614,Z2630,Z3989⟩,⟨Z1017,(R u37 Z1882 37),Z2852,Z4091⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1229,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3321⟩,⟨(R u12 Z516 12),Z1500,(R u79 Z2428 79),Z3696⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),Z2662,Z4013⟩,⟨(R u21 Z1050 21),(R u37 Z1908 37),(R u121 Z2940 121),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4156,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u37 Z1974 37),(R u121 Z3150 121)⟩,⟨(R Z296 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3496⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1543 78),(R u57 Z2490 57),Z3820⟩,⟨Z929,(R u36 Z1773 36),(R u101 (R u85 Z2742 85) 101),Z4040⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1167 85),(R Z2035 u56 56),Z3231⟩,⟨Z403,(R (R u91 Z1391 91) u123 123),(R Z2353 u14 14),Z3553⟩,⟨(R u79 Z772 79),(R u91 (R u79 Z1585 79) 91),(R Z2591 u122 122),Z3911⟩,⟨(R u91 Z980 91),(R u36 Z1828 36),Z2798,Z4074⟩⟩,⟨⟨(R Z113 u131 131),(R u120 Z1217 120),(R u121 Z2106 121),(R u128 Z3303 128)⟩,⟨Z459,(R u21 Z1456 21),(R Z2406 u15 15),Z3644⟩,⟨(R u79 Z813 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2642 u123 123),Z3997⟩,⟨Z1026,(R u101 Z1890 101),(R u128 (R u120 Z2896 120) 128),Z4097⟩⟩,⟨⟨(R u12 Z158 12),(R u57 Z1254 57),Z2205,Z3326⟩,⟨(R u79 Z551 79),Z1511,Z2444,Z3749⟩,⟨Z898,(R u101 (R u65 Z1704 65) 101),Z2675,Z4017⟩,⟨(R u85 Z1060 85),(R u37 Z1914 37),(R u121 Z2944 121),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4160,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1128,(R u101 Z1996 101),Z3167⟩,⟨(R u79 Z335 79),(R Z1337 u122 122),(R u101 Z2311 101),Z3503⟩,⟨(R u78 Z702 78),Z1548,Z2541,Z3825⟩,⟨Z936,Z1785,Z2770,Z4044⟩⟩,⟨⟨(R u65 Z68 65),Z1182,(R u120 Z2051 120),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),(R u91 Z1422 91),(R u78 Z2371 78),Z3560⟩,⟨(R u79 Z776 79),(R u91 Z1592 91),Z2606,Z3916⟩,⟨Z990,(R (R (R u36 Z1842 36) u44 44) u164 164),(R Z2829 u56 56),Z4083⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1221 120),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u128 (R u120 Z3307 120) 128)⟩,⟨(R u12 Z473 12),(R Z1470 u157 157),(R u79 Z2415 79),Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),Z1643,Z2647,Z4001⟩,⟨Z1038,(R u101 Z1895 101),(R u57 Z2923 57),Z4101⟩⟩,⟨⟨Z173,(R u121 Z1271 121),(R Z2219 u123 123),Z3422⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z1521 u14 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩,⟨Z904,(R u42 (R u36 Z1726 36) 42),Z2682,Z4024⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),(R (R Z3102 u122 122) u123 123),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4146,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1081 21),Z1958,(R u57 Z3117 57)⟩,⟨Z285,Z1293,(R (R (R Z2271 u76 76) u100 100) u106 106),Z3470⟩,⟨(R u12 Z576 12),(R u78 Z1532 78),Z2472,Z3774⟩,⟨Z922,(R u42 Z1732 42),(R Z2697 u100 100),Z4029⟩⟩,⟨⟨Z35,(R u21 Z1140 21),Z2011,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z371,(R u91 Z1372 91),(R u42 Z2330 42),Z3521⟩,⟨(R u78 Z721 78),(R Z1575 u27 27),Z2560,Z3900⟩,⟨(R u91 Z967 91),Z1811,(R u120 Z2791 120),Z4065⟩⟩,⟨⟨(R u1 Z90 1),Z1196,Z2064,(R u128 Z3294 128)⟩,⟨(R u65 Z434 65),Z1431,Z2385,Z3604⟩,⟨Z797,Z1606,(R (R Z2618 u59 59) u179 179),Z3984⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1875 37),(R u120 Z2841 120),Z4088⟩⟩,⟨⟨Z139,(R u120 Z1226 120),Z2181,Z3317⟩,⟨(R u78 Z502 78),(R u85 Z1490 85),(R u79 Z2424 79),Z3689⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1666 1) 37),Z2656,Z4008⟩,⟨(R u21 Z1046 21),Z1905,(R u57 Z2928 57),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4151,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1104 85),(R u37 Z1969 37),(R u121 Z3138 121)⟩,⟨(R u78 Z290 78),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3491⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u78 Z1538 78),(R u128 Z2478 128),Z3816⟩,⟨Z926,Z1765,(R u37 (R u21 Z2719 21) 37),Z4035⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1156 85),(R u36 Z2022 36),Z3211⟩,⟨(R Z376 u136 136),(R u91 Z1384 91),(R u42 Z2341 42),Z3545⟩,⟨(R u79 Z765 79),(R u91 Z1580 91),(R (R Z2567 u58 58) u178 178),Z3908⟩,⟨(R u91 Z971 91),(R u36 Z1821 36),(R u120 Z2795 120),Z4071⟩⟩,⟨⟨(R u1 Z102 1),Z1213,(R u57 Z2076 57),(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u65 Z447 65),Z1447,Z2394,Z3611⟩,⟨(R u79 (R u78 Z807 78) 79),Z1620,Z2636,Z3990⟩,⟨Z1020,(R u37 Z1885 37),Z2858,Z4092⟩⟩,⟨⟨(R u36 Z151 36),Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3322⟩,⟨(R u12 Z521 12),Z1501,Z2435,Z3742⟩,⟨Z894,(R u101 (R u65 Z1692 65) 101),(R u36 Z2663 36),Z4014⟩,⟨(R u21 Z1052 21),(R u37 Z1910 37),(R u121 Z2941 121),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4157,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),(R u101 Z1985 101),Z3155⟩,⟨(R u79 Z331 79),Z1325,(R Z2299 u173 173),Z3498⟩,⟨(R u79 (R u78 Z648 78) 79),Z1544,Z2511,Z3821⟩,⟨Z930,(R u36 Z1774 36),(R u101 (R u85 Z2745 85) 101),Z4041⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1168 85),(R u120 Z2045 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z404,(R (R u91 Z1392 91) u123 123),(R u78 Z2359 78),Z3555⟩,⟨(R u79 Z773 79),(R u91 Z1586 91),(R Z2592 u122 122),Z3912⟩,⟨(R u91 Z982 91),(R u36 Z1831 36),Z2806,Z4076⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1218 120),(R Z2112 u106 106),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u12 Z462 12),(R u21 Z1458 21),(R Z2408 u15 15),Z3645⟩,⟨(R u78 Z817 78),(R (R Z1630 u64 64) u160 160),(R Z2644 u123 123),Z3998⟩,⟨Z1029,(R u101 Z1891 101),(R u128 (R u120 Z2900 120) 128),Z4098⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R Z1256 u27 27),Z2211,Z3327⟩,⟨(R u91 Z554 91),Z1513,Z2450,Z3752⟩,⟨Z899,Z1712,Z2677,Z4019⟩,⟨(R u85 Z1062 85),(R u101 Z1932 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4161,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,(R u101 Z1997 101),Z3168⟩,⟨(R u79 Z344 79),(R Z1338 u122 122),(R u101 Z2316 101),Z3505⟩,⟨(R u78 Z705 78),Z1553,Z2547,Z3854⟩,⟨Z943,Z1791,Z2771,Z4045⟩⟩,⟨⟨(R u65 Z69 65),Z1187,Z2052,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u1 Z414 1),(R u91 Z1424 91),(R u78 Z2375 78),Z3561⟩,⟨Z777,(R u79 Z1595 79),Z2607,Z3917⟩,⟨Z992,(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z2830 u56 56),Z4084⟩⟩,⟨⟨(R u65 Z127 65),Z1222,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u128 (R u120 Z3308 120) 128)⟩,⟨(R u42 (R u12 Z474 12) 42),(R u85 Z1475 85),(R u79 Z2417 79),Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),(R u128 Z1647 128),Z2649,Z4002⟩,⟨Z1039,(R u101 Z1896 101),(R u57 Z2924 57),Z4102⟩⟩,⟨⟨Z179,(R u121 (R u91 Z1274 91) 121),(R Z2220 u123 123),Z3427⟩,⟨(R u91 Z558 91),(R Z1524 u14 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3757⟩,⟨Z906,(R u42 (R u36 Z1727 36) 42),(R u120 Z2684 120),Z4025⟩,⟨Z1076,(R u101 Z1937 101),Z3105,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4147,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u57 Z3118 57)⟩,⟨Z286,Z1294,(R (R (R Z2273 u76 76) u100 100) u106 106),Z3475⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1533,(R u128 Z2473 128),Z3810⟩,⟨Z923,Z1757,Z2700,Z4031⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1141 21),(R u36 Z2016 36),(R (R Z3183 u58 58) u190 190)⟩,⟨Z372,(R u91 Z1373 91),Z2332,Z3522⟩,⟨(R u78 Z723 78),(R (R Z1576 u15 15) u27 27),(R (R Z2562 u58 58) u178 178),Z3901⟩,⟨Z968,(R Z1813 u100 100),(R u120 Z2792 120),Z4066⟩⟩,⟨⟨(R u1 Z91 1),Z1199,(R u57 (R u42 Z2067 42) 57),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u65 Z437 65),Z1435,Z2387,Z3608⟩,⟨(R (R Z801 u14 14) u15 15),Z1608,(R (R Z2619 u59 59) u179 179),Z3987⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1879 37),Z2850,Z4089⟩⟩,⟨⟨Z141,(R u120 Z1227 120),Z2188,Z3318⟩,⟨(R (R Z509 u76 76) u106 106),(R u85 Z1493 85),(R u79 Z2426 79),Z3690⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1672 1) 37),(R u36 Z2657 36),Z4011⟩,⟨(R u21 Z1048 21),(R u37 Z1906 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4152,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u121 Z3143 121)⟩,⟨(R u78 Z291 78),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3493⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1539,Z2483,Z3817⟩,⟨Z927,(R u36 Z1770 36),(R u37 (R u21 Z2720 21) 37),Z4036⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1157 85),(R u36 Z2024 36),Z3225⟩,⟨Z400,(R (R u91 Z1389 91) u123 123),Z2343,Z3546⟩,⟨(R u79 Z770 79),(R u79 Z1582 79),(R Z2588 u122 122),Z3909⟩,⟨Z972,(R u36 Z1822 36),Z2796,Z4072⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1215 120),(R u57 Z2080 57),(R u128 Z3300 128)⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),Z2399,Z3612⟩,⟨(R u79 Z811 79),(R (R Z1627 u28 28) u160 160),Z2639,Z3991⟩,⟨Z1022,(R u37 (R Z1888 u5 5) 37),(R u128 (R u120 Z2887 120) 128),Z4093⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3323⟩,⟨(R (R Z538 u15 15) u27 27),Z1504,Z2437,Z3746⟩,⟨Z896,(R u101 (R u65 Z1698 65) 101),(R u36 Z2667 36),Z4015⟩,⟨(R u21 Z1057 21),(R u37 Z1911 37),(R u121 Z2942 121),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4158,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1111 85),(R u101 Z1986 101),Z3158⟩,⟨Z332,Z1328,(R u101 Z2304 101),Z3500⟩,⟨(R u78 Z698 78),(R u78 Z1545 78),(R u121 Z2516 121),Z3823⟩,⟨Z931,(R u36 Z1775 36),(R u101 (R u85 Z2746 85) 101),Z4042⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1169 85),Z2046,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z405,(R (R u91 Z1393 91) u123 123),(R u78 Z2365 78),Z3557⟩,⟨(R u79 Z774 79),(R u79 Z1587 79),(R Z2593 u122 122),Z3913⟩,⟨Z985,(R u36 Z1834 36),Z2823,Z4077⟩⟩,⟨⟨(R u65 Z117 65),Z1219,(R u42 Z2124 42),(R u128 (R u120 Z3305 120) 128)⟩,⟨(R u42 (R u12 Z463 12) 42),(R u21 Z1462 21),(R u79 Z2412 79),Z3649⟩,⟨(R u78 Z818 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2645 u123 123),Z3999⟩,⟨Z1032,(R u101 Z1892 101),(R u128 (R u120 Z2903 120) 128),Z4099⟩⟩,⟨⟨(R u36 Z160 36),(R u121 (R u91 Z1265 91) 121),Z2214,Z3328⟩,⟨(R u91 (R u79 Z555 79) 91),Z1515,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3754⟩,⟨Z901,(R u42 (R u36 Z1723 36) 42),(R u120 Z2678 120),Z4020⟩,⟨(R u85 Z1064 85),(R u101 Z1933 101),Z3052,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4165,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1130 21),(R u101 Z1998 101),Z3178⟩,⟨(R u79 Z346 79),(R Z1339 u122 122),(R u101 Z2320 101),Z3506⟩,⟨(R u78 Z718 78),Z1557,Z2548,Z3866⟩,⟨Z946,Z1808,(R Z2776 u56 56),Z4047⟩⟩,⟨⟨(R u65 Z70 65),Z1188,(R u120 Z2053 120),(R Z3263 u123 123)⟩,⟨(R u1 Z417 1),(R u91 Z1425 91),(R Z2376 u106 106),Z3598⟩,⟨(R u12 Z794 12),(R u91 (R u79 Z1596 79) 91),Z2613,Z3981⟩,⟨Z1001,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2837 120),Z4085⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1223 120),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u128 Z3309 128)⟩,⟨(R u42 (R u12 Z475 12) 42),(R u85 Z1481 85),(R u79 Z2418 79),Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),(R u128 Z1650 128),(R u36 Z2650 36),Z4004⟩,⟨Z1040,(R u101 Z1898 101),(R u57 Z2925 57),Z4124⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u121 (R u91 Z1277 91) 121),(R Z2221 u123 123),Z3428⟩,⟨(R u12 Z566 12),(R Z1525 u14 14),Z2462,Z3765⟩,⟨Z908,(R u36 Z1728 36),(R u120 Z2686 120),Z4026⟩,⟨(R u21 Z1077 21),(R u101 Z1938 101),(R u57 Z3106 57),Z4142⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
