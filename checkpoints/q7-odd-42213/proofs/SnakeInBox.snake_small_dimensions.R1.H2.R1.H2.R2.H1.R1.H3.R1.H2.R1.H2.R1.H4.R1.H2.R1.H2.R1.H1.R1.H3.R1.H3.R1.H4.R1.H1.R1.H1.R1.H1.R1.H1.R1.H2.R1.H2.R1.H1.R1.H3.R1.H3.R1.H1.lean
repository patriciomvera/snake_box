import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2733670 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452263) (lf 139103322218715) (lf 3178833)) (node (lf 110511187370117) (lf 4094124085) (lf 128108474179749) (lf 126458199326806)) (node (lf 13745371906056) (lf 127008023044231) (lf 811091) (lf 13745371906056)) (node (lf 1026915284316102788) (lf 123709085573321) (lf 141304358985967) (lf 1026915284316102788))) (node (node (lf 10000343173) (lf 434227) (lf 12913288357382577635406) (lf 3187075)) (node (lf 7674638247921714299016) (lf 516155) (lf 127008828350631) (lf 136354877866086)) (node (lf 119859250946194) (lf 1044949476249731208) (lf 16712130791) (lf 119859250946194)) (node (lf 26940786663433) (lf 1794259) (lf 141304224751841) (lf 26940786663433))) (node (node (lf 9597689991) (lf 103916265447589) (lf 9371954918371161194702) (lf 1245208)) (node (lf 3556941843) (lf 55530505183301) (lf 128108474212521) (lf 3556941843)) (node (lf 270361) (lf 14832771277) (lf 8523833435) (lf 270361)) (node (lf 163831125229612) (lf 52232641372183) (lf 3277083) (lf 163831125229612))) (node (node (lf 40134925950981) (lf 136901614280873) (lf 1153045214564942032) (lf 123157382692916)) (node (lf 1677910023) (lf 47834058006599) (lf 130307430383788) (lf 1677910023)) (node (lf 55528894308389) (lf 14027448519) (lf 141304224768189) (lf 55528894308389)) (node (lf 11611185293) (lf 14967087323) (lf 3350935) (lf 11611185293)))) (node (node (node (lf 1106053) (lf 3288719401) (lf 16980353229) (lf 3244383)) (node (lf 6198790635083801870468) (lf 499765) (lf 1044961022799544484) (lf 125359358771296)) (node (lf 88520954929289) (lf 1646665) (lf 2056439) (lf 88520954929289)) (node (lf 6912548903) (lf 114912724066449) (lf 141304358887615) (lf 6912548903))) (node (node (lf 13221601413) (lf 417811) (lf 123710025162959) (lf 125353990062096)) (node (lf 1204243) (lf 8523341871) (lf 8781695141208057757862) (lf 2064508)) (node (lf 6241624077) (lf 1794253) (lf 16577781975) (lf 6241624077)) (node (lf 26391030841352) (lf 14698569875) (lf 3162371) (lf 26391030841352))) (node (node (lf 11208351879) (lf 846777897163571348) (lf 53332622934096) (lf 98967321215016)) (node (lf 3556941829) (lf 1459221259950268420) (lf 1049465172316979368) (lf 3556941829)) (node (lf 2214797329) (lf 15906480325) (lf 16980598971) (lf 2214797329)) (node (lf 12483674284) (lf 51682885550102) (lf 3309861) (lf 12483674284))) (node (node (lf 40134926082057) (lf 136351858458792) (lf 1153045214430625952) (lf 138550545711156)) (node (lf 5838659591) (lf 56630687883271) (lf 69826438291503) (lf 5838659591)) (node (lf 55528894275589) (lf 14966972615) (lf 1153060609606910172) (lf 55528894275589)) (node (lf 8707709976289488437388) (lf 16846151899) (lf 3342661) (lf 8707709976289488437388)))) (node (node (node (lf 872488965) (lf 3288670225) (lf 69825498701915) (lf 3309933)) (node (lf 113809185431687) (lf 1024061) (lf 61029808136231) (lf 138553498501216)) (node (lf 720660063086346376) (lf 40136872591368) (lf 2056419) (lf 720660063086346376)) (node (lf 10847144907794660253702) (lf 941365585509941392) (lf 9445881521099734106302) (lf 10847144907794660253702))) (node (node (lf 7231862348606289805445) (lf 102266662445202) (lf 15101321423) (lf 138548129792016)) (node (lf 10403094675) (lf 4228358177) (lf 136904835916005) (lf 10403094675)) (node (lf 12819112087) (lf 5436448837) (lf 1153058410315186360) (lf 12819112087)) (node (lf 128105521160359) (lf 14832672917) (lf 3252619) (lf 128105521160359))) (node (node (lf 13356032135) (lf 4228276263) (lf 53332488618016) (lf 125355600674856)) (node (lf 99516071190661) (lf 15369576645) (lf 68726792429645) (lf 99516071190661)) (node (lf 10805780625) (lf 15906480269) (lf 1144052860663316666) (lf 10805780625)) (node (lf 7315267629) (lf 1108007568553951382) (lf 3162411) (lf 7315267629))) (node (node (lf 110510650499207) (lf 8254906427) (lf 15436906723) (lf 125357748158536)) (node (lf 10268893319) (lf 127007486189767) (lf 140203773452463) (lf 10268893319)) (node (lf 125905692598437) (lf 16040714383) (lf 1153060608667254972) (lf 125905692598437)) (node (lf 4228243495) (lf 68725987057755) (lf 3293511) (lf 4228243495)))) (node (node (node (lf 4630683653) (lf 97318457409704) (lf 69825364451415) (lf 3285391)) (node (lf 13892706439) (lf 139100905971885) (lf 60480052314150) (lf 136354743648356)) (node (lf 828750302635262088) (lf 1044949476249747652) (lf 1859763) (lf 828750302635262088)) (node (lf 95668787273862) (lf 1728595) (lf 9408965512754617893054) (lf 95668787273862))) (node (node (lf 4764803079) (lf 29140413874196) (lf 140202699579599) (lf 109961363914776)) (node (lf 12013756563) (lf 4161241120) (lf 136904835915945) (lf 12013756563)) (node (lf 999887088542466190) (lf 6241755205) (lf 2056315) (lf 999887088542466190)) (node (lf 8560118005452542083208) (lf 120960373522580) (lf 3350935) (lf 8560118005452542083208))) (node (node (lf 40134925950983) (lf 4161159190) (lf 141302345474257) (lf 138549740404776)) (node (lf 810731505810817156) (lf 13758931077) (lf 1639378441399271468) (lf 810731505810817156)) (node (lf 123156108083344) (lf 7449747535) (lf 68727664771132) (lf 123156108083344)) (node (lf 12685025453) (lf 1794139) (lf 3326251) (lf 12685025453))) (node (node (lf 84122371432581) (lf 16845889723) (lf 59380406698020) (lf 138551887888456)) (node (lf 14429642887) (lf 127007083520135) (lf 139654017433774) (lf 14429642887)) (node (lf 125906229502117) (lf 53331750395977) (lf 69827176546398) (lf 125906229502117)) (node (lf 11879702671) (lf 6510321741) (lf 3244363) (lf 11879702671))))) (node (node (node (node (lf 155653) (lf 16040583343) (lf 16980353243) (lf 3211601)) (node (lf 92919001391241) (lf 499771) (lf 130307497435301) (lf 1753174)) (node (lf 17593863946248) (lf 963883583378350214) (lf 811059) (lf 17593863946248)) (node (lf 1368103) (lf 114912858284177) (lf 141304358985951) (lf 1368103))) (node (node (lf 11074084997) (lf 3959857203) (lf 123710025195735) (lf 3219847)) (node (lf 7674638256168252850316) (lf 8523341883) (lf 131407143297191) (lf 138553901154406)) (node (lf 6241394709) (lf 745549) (lf 16712130775) (lf 6241394709)) (node (lf 26940786647049) (lf 1728659) (lf 141304291885280) (lf 26940786647049))) (node (node (lf 10134560903) (lf 103916265447573) (lf 1843297) (lf 136349643374616)) (node (lf 1677893637) (lf 42336097181701) (lf 136904835670185) (lf 1677893637)) (node (lf 6509830169) (lf 15906513101) (lf 8523833403) (lf 6509830169)) (node (lf 1433773) (lf 51682885648454) (lf 3293467) (lf 1433773))) (node (node (lf 22541666230281) (lf 136901614280857) (lf 1013431976714698912) (lf 126455917625396)) (node (lf 47830433718279) (lf 56630687899719) (lf 138554371571884) (lf 47830433718279)) (node (lf 55528088969221) (lf 14966989007) (lf 141304224653533) (lf 55528088969221)) (node (lf 15906218149) (lf 14832853203) (lf 3178821) (lf 15906218149)))) (node (node (node (lf 1204357) (lf 3288703017) (lf 1135030266232520908) (lf 3318163)) (node (lf 95117487743109) (lf 8389107765) (lf 1062975421309026468) (lf 126458870415456)) (node (lf 101715094462601) (lf 40136939708425) (lf 2023651) (lf 101715094462601)) (node (lf 56627600613383) (lf 123709085556881) (lf 141304358756543) (lf 56627600613383))) (node (node (lf 11074183301) (lf 12550840499) (lf 140202833862871) (lf 126453501706256)) (node (lf 1543675923) (lf 17114325179) (lf 9076843046387410583718) (lf 2080894)) (node (lf 270233571573268492) (lf 1794255) (lf 2039929) (lf 270233571573268492)) (node (lf 26391030824968) (lf 14832787653) (lf 3187075) (lf 26391030824968))) (node (node (lf 13355835527) (lf 828761849185206420) (lf 53332622934048) (lf 109962437656616)) (node (lf 99516071190675) (lf 13758963909) (lf 1117020816129196200) (lf 99516071190675)) (node (lf 53328528744465) (lf 13758931085) (lf 17114816731) (lf 53328528744465)) (node (lf 1417261) (lf 122609976631495) (lf 3211559) (lf 1417261))) (node (node (lf 79790579942186610048679940) (lf 136351858458776) (lf 1859683) (lf 139650057355316)) (node (lf 10256777027746147745798) (lf 12027736546106405347334) (lf 1648378493358686254) (lf 10256777027746147745798)) (node (lf 10773132750418941878276) (lf 16040714439) (lf 1153060609606910140) (lf 10773132750418941878276)) (node (lf 3288719399) (lf 14967070875) (lf 3162439) (lf 3288719399)))) (node (node (node (lf 1409359877) (lf 11215841098488869093392) (lf 53332690001999) (lf 3342701)) (node (lf 11745239183) (lf 68723570810925) (lf 60480052543558) (lf 139653010145376)) (node (lf 828750302635278484) (lf 43985364631560) (lf 2056403) (lf 828750302635278484)) (node (lf 127005338443943) (lf 1008921229322190992) (lf 9445881521099733975230) (lf 127005338443943))) (node (node (lf 1105927) (lf 1482805) (lf 17114603743) (lf 139647641436176)) (node (lf 12013707411) (lf 4228259873) (lf 128108608659657) (lf 12013707411)) (node (lf 14966595735) (lf 6241787981) (lf 140754200477880) (lf 14966595735)) (node (lf 128104447385737) (lf 14765670596) (lf 3260675) (lf 128104447385737))) (node (node (lf 1122313) (lf 3422871575) (lf 141302345490653) (lf 126455112319016)) (node (lf 10268876933) (lf 13490495621) (lf 68726792429613) (lf 10268876933)) (node (lf 15100813465) (lf 1695823) (lf 2072701) (lf 15100813465)) (node (lf 7315234853) (lf 1108003719927611542) (lf 3195179) (lf 7315234853))) (node (node (lf 92919001325703) (lf 12819341499) (lf 1876069) (lf 126457259802696)) (node (lf 14429659287) (lf 113812943986823) (lf 131407143362735) (lf 14429659287)) (node (lf 99517145063557) (lf 8781650092566125265038) (lf 2089087) (lf 99517145063557)) (node (lf 7449468967) (lf 6510321755) (lf 3342663) (lf 7449468967)))) (node (node (node (lf 4630814725) (lf 97318457376912) (lf 69825364418639) (lf 3309935)) (node (lf 927837190414786694) (lf 103916332548268) (lf 131407277777095) (lf 138553766936676)) (node (lf 1270064576834265106) (lf 936859236700815496) (lf 1728691) (lf 1270064576834265106)) (node (lf 1384489) (lf 6107619411) (lf 141304359002361) (lf 1384489))) (node (node (lf 2617434119) (lf 32988905898004) (lf 14967038159) (lf 123155503644696)) (node (lf 7748434236364146507923) (lf 4161142816) (lf 128108608430249) (lf 7748434236364146507923)) (node (lf 999903581619536014) (lf 7315497029) (lf 8523849851) (lf 999903581619536014)) (node (lf 8560118009301034123400) (lf 14765555860) (lf 3211529) (lf 8560118009301034123400))) (node (node (lf 13745036271621) (lf 3355754518) (lf 123709890896033) (lf 139649252048936)) (node (lf 1237015) (lf 15369543813) (lf 139104127590605) (lf 1237015)) (node (lf 1351717) (lf 6375989319) (lf 68726725247036) (lf 1351717)) (node (lf 11879686285) (lf 6376104027) (lf 3178801) (lf 11879686285))) (node (node (lf 92918464454789) (lf 12550824091) (lf 55531914428452) (lf 139651399532616)) (node (lf 963853893275631750) (lf 127008023109831) (lf 1007715) (lf 963853893275631750)) (node (lf 125905692565637) (lf 53331750395921) (lf 69827176546366) (lf 125905692565637)) (node (lf 16040468655) (lf 8389402717) (lf 3260747) (lf 16040468655))))) (node (node (node (node (lf 155655) (lf 16040452239) (lf 15101305037) (lf 3293521)) (node (lf 110511187435657) (lf 8389107771) (lf 1062977070778040516) (lf 138552827412566)) (node (lf 17593863929864) (lf 1035941177416278150) (lf 679987) (lf 17593863929864)) (node (lf 3154452519) (lf 123709085573265) (lf 141304358953199) (lf 3154452519))) (node (node (lf 13221568645) (lf 3557187603) (lf 140202833862875) (lf 83572547584016)) (node (lf 7674638256168252850312) (lf 516143) (lf 9076870068535266394310) (lf 139653412798566)) (node (lf 6241624097) (lf 181425459019852) (lf 17114783975) (lf 6241624097)) (node (lf 26391030841380) (lf 14698602707) (lf 141304291852512) (lf 26391030841380))) (node (node (lf 11208302727) (lf 101716973625493) (lf 53332690051153) (lf 138548666662936)) (node (lf 3556974613) (lf 55530236715013) (lf 1117020816129425608) (lf 3556974613)) (node (lf 270353) (lf 14027432077) (lf 17114833147) (lf 270353)) (node (lf 1532077) (lf 51682885648406) (lf 3178789) (lf 1532077))) (node (node (lf 40133852274697) (lf 136901614182553) (lf 1153045214564941984) (lf 1474612)) (node (lf 5838675991) (lf 47833655336967) (lf 1957999) (lf 5838675991)) (node (lf 29140078338053) (lf 16040730831) (lf 141304224522429) (lf 29140078338053)) (node (lf 15906349229) (lf 16846135515) (lf 3195205) (lf 15906349229)))) (node (node (node (lf 1204359) (lf 26941055115281) (lf 1826911) (lf 3178861)) (node (lf 112161729912964) (lf 499757) (lf 1062977070777794724) (lf 1835104)) (node (lf 101715631349909) (lf 44535120453641) (lf 2023635) (lf 101715631349909)) (node (lf 6912598055) (lf 123709085524113) (lf 140204578824415) (lf 6912598055))) (node (node (lf 13221666949) (lf 12148170899) (lf 15101321431) (lf 1179664)) (node (lf 5570207763) (lf 17114325167) (lf 9076870068535266164902) (lf 138555109113976)) (node (lf 414348759649124364) (lf 14631420108) (lf 141303956185273) (lf 414348759649124364)) (node (lf 101716168335525) (lf 14832787605) (lf 3195139) (lf 101716168335525))) (node (node (lf 11208417415) (lf 846776247694688404) (lf 436900847076114464) (lf 117659019165736)) (node (lf 10268876947) (lf 125907840344261) (lf 1117020815994978472) (lf 10268876947)) (node (lf 6509830169) (lf 15906611405) (lf 17114816699) (lf 6509830169)) (node (lf 3288703013) (lf 1108007568553951430) (lf 3309863) (lf 3288703013))) (node (node (lf 79791760605864921497911300) (lf 136351858360472) (lf 6913040483) (lf 117661166649416)) (node (lf 10268893331) (lf 12027736550504854511622) (lf 1648386740299874350) (lf 10268893331)) (node (lf 10773348923201055662084) (lf 13893165199) (lf 1153060609606779068) (lf 10773348923201055662084)) (node (lf 4228259887) (lf 9224371956933029675162) (lf 3211591) (lf 4228259887)))) (node (node (node (lf 4630585349) (lf 97318524493969) (lf 69825498701911) (lf 3162479)) (node (lf 13892722831) (lf 8389107765) (lf 60480052543526) (lf 126459138850916)) (node (lf 828746454143238280) (lf 43985364615176) (lf 2056371) (lf 828746454143238280)) (node (lf 127004935774343) (lf 1008921229322158224) (lf 9445881521099197104318) (lf 127004935774343))) (node (node (lf 1543577607) (lf 32988906012708) (lf 140202699612375) (lf 92369177608216)) (node (lf 14161191059) (lf 34088887386144) (lf 128108608659625) (lf 14161191059)) (node (lf 12819030159) (lf 7315529805) (lf 136905708339384) (lf 12819030159)) (node (lf 6789194545579406164104) (lf 14765670548) (lf 3293443) (lf 6789194545579406164104))) (node (node (lf 22541666164743) (lf 4228177943) (lf 141302345490641) (lf 1376296)) (node (lf 12147957909) (lf 125907571875973) (lf 68726792233005) (lf 12147957909)) (node (lf 15100813457) (lf 5436465223) (lf 68727664902236) (lf 15100813457)) (node (lf 7315365933) (lf 1108007568553853078) (lf 3244331) (lf 7315365933))) (node (node (lf 110511187370119) (lf 12685107355) (lf 59930162274341) (lf 1638472)) (node (lf 118207768879239) (lf 127008023060679) (lf 140203773255855) (lf 118207768879239)) (node (lf 125906229469349) (lf 1712209) (lf 69827243663455) (lf 125906229469349)) (node (lf 7449600047) (lf 8389369947) (lf 3162443) (lf 7449600047)))) (node (node (node (lf 2508919334607006007301) (lf 97318323159184) (lf 12913153249393756520526) (lf 3342703)) (node (lf 6493974569610265067656) (lf 138551150198956) (lf 128108608413863) (lf 139653278580836)) (node (lf 12550627475) (lf 1044945627757707400) (lf 1126035161941164210) (lf 12550627475)) (node (lf 26940786663461) (lf 5839151123) (lf 141304359002337) (lf 26940786663461))) (node (node (lf 4764917767) (lf 101716973740197) (lf 17114587351) (lf 125354526933016)) (node (lf 1220629) (lf 4026925088) (lf 136904835899593) (lf 1220629)) (node (lf 999903581216882830) (lf 7315628109) (lf 8389615707) (lf 999903581216882830)) (node (lf 8560118009301034107016) (lf 1761367) (lf 3227927) (lf 8560118009301034107016))) (node (node (lf 22541666164741) (lf 4161060886) (lf 141302345474209) (lf 109963242962996)) (node (lf 1677910035) (lf 1026932878649892996) (lf 139104127590573) (lf 1677910035)) (node (lf 29140078370853) (lf 7449731143) (lf 141304224768237) (lf 29140078370853)) (node (lf 15906250925) (lf 6241869907) (lf 3211569) (lf 15906250925))) (node (node (lf 110510650499205) (lf 16845856923) (lf 59380406452260) (lf 123159664394326)) (node (lf 1253401) (lf 118211393151111) (lf 1007699) (lf 1253401)) (node (lf 125906229436549) (lf 53331750363153) (lf 69827176415294) (lf 125906229436549)) (node (lf 12819226791) (lf 8389369933) (lf 3293515) (lf 12819226791))))) (node (node (node (node (lf 141838207991812) (lf 1450033) (lf 16980386013) (lf 3211615)) (node (lf 110512261243017) (lf 4094074925) (lf 1062977070778040484) (lf 139652339056726)) (node (lf 101715094462613) (lf 1035945575865442438) (lf 67076786634802) (lf 101715094462613)) (node (lf 2751782919) (lf 123709085556937) (lf 141304358887647) (lf 2751782919))) (node (node (lf 10000375941) (lf 483379) (lf 15101321435) (lf 109960827043856)) (node (lf 7674638256168252833928) (lf 1040447) (lf 9076870068535266394278) (lf 2031736)) (node (lf 6241624085) (lf 1695949) (lf 17114783959) (lf 6241624085)) (node (lf 22542538801160) (lf 14430134419) (lf 141304157634784) (lf 22542538801160))) (node (node (lf 13355786375) (lf 846777897163571364) (lf 53332689952801) (lf 139648178307096)) (node (lf 29138736029701) (lf 1459208065542299652) (lf 1117020816129425576) (lf 29138736029701)) (node (lf 794657) (lf 14832738501) (lf 16980599003) (lf 794657)) (node (lf 1532079) (lf 47834259308566) (lf 3227941) (lf 1532079))) (node (node (lf 40134926016521) (lf 101716906541208) (lf 1153045214564843680) (lf 136351522422836)) (node (lf 5838659603) (lf 56629748359175) (lf 69826438291535) (lf 5838659603)) (node (lf 55528894341157) (lf 14027448463) (lf 139104127525053) (lf 55528894341157)) (node (lf 15906218125) (lf 14832853147) (lf 3227973) (lf 15906218125)))) (node (node (node (lf 9798992004) (lf 3288702993) (lf 53332690034775) (lf 3195245)) (node (lf 9731956871) (lf 8389107757) (lf 1892455) (lf 136354475212896)) (node (lf 101715094446217) (lf 43985364631620) (lf 2023603) (lf 101715094446217)) (node (lf 6912532487) (lf 1008921229322191048) (lf 9445881521099734106334) (lf 6912532487))) (node (node (lf 13221798021) (lf 12550824083) (lf 140202833862863) (lf 136349106503696)) (node (lf 10134659219) (lf 139650796044462) (lf 9076870067985174806694) (lf 139654889193596)) (node (lf 10805797007) (lf 1679437) (lf 140754200477928) (lf 10805797007)) (node (lf 101716705222823) (lf 14161584277) (lf 3227907) (lf 101716705222823))) (node (node (lf 13355901063) (lf 846777897163456660) (lf 53332622835744) (lf 123156577386536)) (node (lf 12147925139) (lf 112713432342661) (lf 1941613) (lf 12147925139)) (node (lf 6509830161) (lf 14832738445) (lf 16846119099) (lf 6509830161)) (node (lf 4094042157) (lf 999917328870719638) (lf 3326247) (lf 4094042157))) (node (node (lf 84122371432583) (lf 4228358203) (lf 15504023779) (lf 123158724870216)) (node (lf 118207768879251) (lf 118211393167559) (lf 140203773452495) (lf 118207768879251)) (node (lf 99517413531813) (lf 16040845519) (lf 1139548160517701820) (lf 99517413531813)) (node (lf 7449485359) (lf 1810525) (lf 3227975) (lf 7449485359)))) (node (node (node (lf 2483200005) (lf 97318390276241) (lf 69825498701903) (lf 3211631)) (node (lf 113811198713999) (lf 139100906021045) (lf 56631426072614) (lf 1867876)) (node (lf 828750302635278472) (lf 128106595131529) (lf 1859795) (lf 828750302635278472)) (node (lf 127005338427527) (lf 1008921229187940496) (lf 9445881518900173848766) (lf 127005338427527))) (node (node (lf 2617319431) (lf 32988906012692) (lf 14967070935) (lf 98966247473176)) (node (lf 12013723795) (lf 4161241136) (lf 136904835915977) (lf 12013723795)) (node (lf 855771900466610318) (lf 5436448781) (lf 140754200363192) (lf 855771900466610318)) (node (lf 8560081976655523119240) (lf 14094467220) (lf 3326211) (lf 8560081976655523119240))) (node (node (lf 40133852209159) (lf 4161159206) (lf 141302345490593) (lf 136350717116456)) (node (lf 12147925125) (lf 15369609413) (lf 1639370194458083372) (lf 12147925125)) (node (lf 123705863905425) (lf 6376005711) (lf 68727664902204) (lf 123705863905425)) (node (lf 11879686309) (lf 9076798001593970114710) (lf 3309867) (lf 11879686309))) (node (node (lf 110512261111943) (lf 12819325083) (lf 59380406698052) (lf 136352864600136)) (node (lf 14429642899) (lf 118210990497927) (lf 131407076245678) (lf 14429642899)) (node (lf 125905424130181) (lf 53331750412361) (lf 69826438225983) (lf 125905424130181)) (node (lf 11879702695) (lf 68725987057741) (lf 3195211) (lf 11879702695)))) (node (node (node (lf 9463472261) (lf 1466419) (lf 12913288357932669026382) (lf 3252619)) (node (lf 7674566190327676371080) (lf 1564735) (lf 131407143526599) (lf 1884262)) (node (lf 14698373275) (lf 1044949476249747592) (lf 17114800375) (lf 14698373275)) (node (lf 22542605918217) (lf 1761491) (lf 141304358969569) (lf 22542605918217))) (node (node (lf 4765048839) (lf 101716973740181) (lf 17114587343) (lf 126454038577176)) (node (lf 1677893651) (lf 1613893) (lf 136904835899561) (lf 1677893651)) (node (lf 1318945) (lf 14027432133) (lf 8389615675) (lf 1318945)) (node (lf 483373) (lf 52232641470487) (lf 3277079) (lf 483373))) (node (node (lf 40133852209157) (lf 101716973658265) (lf 141302345375905) (lf 117659824472116)) (node (lf 47830433718291) (lf 1630279) (lf 130307497500845) (lf 47830433718291)) (node (lf 29139809902597) (lf 7449862223) (lf 141304224768221) (lf 29139809902597)) (node (lf 12684992677) (lf 8255152219) (lf 3244337) (lf 12684992677))) (node (node (lf 92919001325701) (lf 1548349) (lf 130307766132933) (lf 125358687682646)) (node (lf 17593863946260) (lf 127007486173319) (lf 1007667) (lf 17593863946260)) (node (lf 810742502202318980) (lf 12396576851988690042896) (lf 69826371108926) (lf 810742502202318980)) (node (lf 11745419407) (lf 15101305051) (lf 3342667) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15f2358c2e30785 0x13f42be46b38a76 0x1d4040800e8d6b 0x149c21c83cc8d6f) (w 0x125c281825a8d73 0x1af617183c88d77 0x1afe02a805d000d 0x129a04dc2050135)) (q (w 0x1382360c50f0a32 0xd24126817502de 0x282361c51b075e 0x246196808d0122) (w 0x1b1628685130b1d 0x962363c0650205 0x14141e246c989fe 0x15a428983b48d97))) (q (q (w 0x1b3e11082588d9b 0xf42368c5450ad1 0x1b5607986d38a4e 0xf3c1e885290609) (w 0x3b4078800e8daf 0xf3c28683d48db3 0xf5621482ef079f 0x1b6e06b82d3076d)) (q (w 0x124a36ec153022d 0x3541da46df88da 0x1b8e31185f68dc3 0x442372c5450ad9) (w 0x166c29746e782a6 0xe7c21e86d28dd3 0x1bb626084848dd7 0xf42377c2f507a5)))) (q (q (q (w 0x13f42bc46f1885a 0x1bd616583b28de7 0xf3a37bc5450ad5 0xa9c2be46f985ee) (w 0x1b962ce86e48df7 0xeea37ec50f0491 0x35432e46ff8596 0x1136206844c8e03)) (q (w 0x1992381c0d50cd5 0x182c2fe470581aa 0x1c1e0e083250bae 0x3a384c5230a65) (w 0xbdc007470b819e 0xfbc13f856c8e1b 0x1762096c12d0256 0xed22ecc1c10b72))) (q (q (w 0x140c23d470f873e 0x1b5621e86d48e23 0xc7a2dec61f0b79 0xf4a389c31d067e) (w 0x166c298471585ee 0x133c2b845318a3e 0x1c6621683ce8e2f 0x14ca2ebc5d70381)) (q (w 0x6540dd471b8a3e 0xd1c196471d8976 0x3a390c3e10e3f 0x96a391c0f501de) (w 0xcb41f2851d043e 0x60c1da83b7068e 0xa2411b472581b6 0x1974394c2210e4f))))) (q (q (q (q (w 0x2f4057800f01ae 0x1b5e1cf86d70e4a 0x1c961fd82950ab1 0x14ec395c43d0cf5) (w 0x58411d47258e4a 0x1cbe06b870a8e5b 0x19e41db87250cba 0xf841968409068e)) (q (w 0x7a40e44731873e 0x192c0c981af035a 0x15242b082890e5a 0xd2c33887250cf2) (w 0xfa419682d70692 0x33c059865d0a3a 0xecc05e802d001e 0x14bc36b8731076a))) (q (q (w 0x1484181839f0a6a 0x6b6250849d00a2 0x1ca20d7c221046d 0x8c126434b818a) (w 0x10241a0829d0642 0xcb400782cb0776 0x158628d83a10746 0x8b436bc3e50a39)) (q (w 0xb4c165800f065a 0x1cbc2b083b7076a 0x9840cc81c3038e 0xc841a083ba8ac3) (w 0xe8c19686b70596 0x16642d147258742 0xcb41f0840307ca 0x1c941db83b50596)))) (q (q (q (w 0x34c066800e8e4b 0x442392c7250e5b 0xf942054731810a 0x1cce1db83b505b2) (w 0xed239ac39f07a1 0x1cb4390c3b70e42 0xfa42c185508e6f 0x14ec2ac4583838e)) (q (w 0xe7c39b83d08e73 0x41c39987228e77 0x157c28e4733873e 0x41c07783b50462) (w 0xaea083c39f0e76 0xa9c12b473d854e 0x1d060b082348e7f 0x4dc1b483eb0881))) (q (q (w 0xbc439247438276 0x1c96251849d00a2 0x8d23a2c2d10911 0x13fc2ac4747852a) (w 0x15862b085348e93 0xf0a3a5c29f04ad 0x1b8c30b474d882a 0xafc187474f864a)) (q (w 0x1d4e1cc874c8ea3 0x1bea3aac2910579 0x1d6639f875789fe 0xa2415e475b882a) (w 0x1d7e0a7844e8ebb 0x163a3b0c22104ad 0x187c2d747638a8a 0x1d9e00385d50ecb)))))) (q (q (q (q (q (w 0x121424481e309c5 0x1dae2a8851c8ed3 0xee23b6c2990391 0x92c127851b0aca) (w 0x1db614b876c8edf 0xc9400387650bf1 0x1dc61fd84508ecb 0x8d23b9c2db0ed1)) (q (w 0x136c24247758442 0x4e413b82ae8eef 0x16e42db42af8276 0x16e611680ba8b6f) (w 0xae23bcc2a70ec1 0x1274297477b8516 0x15340e4477d8a42 0x1e0607283c88eff))) (q (q (w 0x1e023c1c22104b5 0x3140824785882a 0x1e26290852e8f0f 0x11423c5c0db0205) (w 0x16bc003478d86ea 0x9fc2ac478f8b62 0x1e4e03181028f23 0x18723cac0690621)) (q (w 0x64c0e447978bb2 0x1d9e3b381c08327 0x7023ccc37d08a1 0x140c12b45d58baa) (w 0x1e7627d84768f37 0x1a722fcc5f90649 0x1aa23cfc69b0b36 0x1e8e35587a18b36)))) (q (q (q (w 0x8c23d2c1df0491 0x16bc35f40b98172 0x137424345af8b62 0x1afe27f857c8b63) (w 0x16a400347a78e7e 0x50c22545a98b56 0x1ea607283c68b57 0x40a3d5c0db0791)) (q (w 0x15142c847ad81c2 0x1ec614f825c8f5f 0x7d427582a30f2d 0x4123cbc5790afa) (w 0x1de432f47b380be 0xcb23dac4150306 0xed41a387b78806 0x10243db47b9876e))) (q (q (w 0x3c01683b30f6f 0xe7c1e887b9015e 0x1ed4028852105f6 0x1e8c0c18759081a) (w 0x15823acc77d0aa6 0x154c3d1456185e2 0x14429085608f6b 0x1ee22b0c4a1093a)) (q (w 0x16aa3dcc303073e 0x1eee341841507de 0x1cbc3dd87530769 0xbec16f868300a2) (w 0x14439785610f72 0x19043be87590f6a 0x148413085348ea7 0x141412d4759893a))))) (q (q (q (q (w 0x10541e447b5878e 0x1eee07287b48f73 0x196a3dec2df0c9a 0x14742cc821f0e7e) (w 0xedc1a3832d07ca 0xbec1cf8721076a 0x1ef425084a30306 0x60c290819903fa)) (q (w 0x1d64028872f0c82 0x1efe16d84888f7b 0x71c0e187530539 0x1f0e28283c68f83) (w 0x1a406d814d0205 0xe7c39081ad07a2 0x1cbc320852105f6 0x6b62b087bd00a2))) (q (q (w 0x934390c02f001d 0xed41dd851b0746 0x102c3e080510e5e 0xcac19384430ea6) (w 0x1442b081ad0606 0x15860348102835b 0x1443ac81ad0331 0x1d4e0c18778835b)) (q (w 0x8da3acc29f0571 0xa2c11b47bd8e92 0x1d243e2c0c50f83 0x1f123a4c28b07f6) (w 0x1e8c32087c78442 0x158433a47c98ea6 0x1f3606280fe8f97 0x1e1a3e7c4150895)))) (q (q (q (w 0x1d7a3c3c069029a 0xb6c1dd475f86fa 0x1f4e03481048fa3 0x196a3eac40b0769) (w 0x19923ebc64d082a 0x127429781ad0f92 0xa442ad41ad8a42 0x197c17d81068f93)) (q (w 0x166c0e3866b0eb6 0x98c13286690332 0x14840c185350a5e 0x6b4250849d00a2) (w 0x197e1328534820f 0x29405180790119 0x1d4c3d1466982a2 0x1274290852f020e))) (q (q (w 0x1cee17d873a820f 0x14723b5c2310ed5 0xaf213dc27d04f6 0x544319827d8422) (w 0x36c1e347d98516 0xb7c34387430fb7 0xf2c2c1851c8fbb 0x3cc09b813b0172)) (q (w 0xcac18140b9838e 0x3b41cc87250ed6 0x14405c87430fba 0x71c11984430942) (w 0x1f6205cc1fd03fe 0x66432d80b9027e 0x6b4028852104ca 0x14d43a981070aa6))))))) (q (q (q (q (q (q (w 0x181a05cc49d0a42 0x108409bc3250dc6 0x128604381188797 0x36c3da458384ca) (w 0x1d0e27e83c28dc7 0xc9c09d810d0fa9 0x152c39286e30606 0x7fc0fe85990a26)) (q (w 0x14840c182650332 0x110c251805105be 0x41c05c8553035a 0x1a0c24e85210a6a) (w 0x110c290872483ff 0xda418180b90b16 0x7fe0d6805103fe 0x1cec39b87330b31))) (q (q (w 0xe7c132819903fa 0x127402885210a6a 0x41c2a984430946 0x2e40ff82fb035a) (w 0x41e13185348173 0x6b40ffc2630cc9 0x127429085350172 0x2e624e85210a5e)) (q (w 0xeda0d6c349090d 0x167c346449d873e 0x128e05c877d0d56 0x162e14881410579) (w 0x11e2371c13f0571 0x124a392c2390a06 0x292399c3c70a02 0x11bc25547378126)))) (q (q (q (w 0xf3239dc5210962 0xe7c1e947538852 0x1df623684948ed7 0x14d22f2c6230bc9) (w 0xdac27c47d5897a 0x1f7628084968fb3 0x12623efc4b70a69 0x8c12547e18312)) (q (w 0x92a3f1c0d10232 0xe1c23447e581aa 0x1fa6267856a8fcf 0x14d23f5c025076d) (w 0x9223f6c5210962 0x1f741e347ef81aa 0x1fc620385708fbb 0x1fce34182e30ce9))) (q (q (w 0xeda3fac0470955 0x146412347f781aa 0x1fe61cf87f68a33 0xf3a2dbc5b7000d) (w 0x71c14e47fb8846 0x1ffe17c831e8ffb 0x1b4a3d2c7a50495 0x84431646d38856)) (q (w 0x200e22e81189003 0xb8c402c46d092d 0x202604a8372900f 0xed2405c2d10301) (w 0x14ec2bd480d880e 0x7241558592901f 0x14242cb477f8efe 0xdc404d45958b2a))))) (q (q (q (q (w 0x165e291852e8137 0x1f7a38ec0770e39 0x16d400347df8a42 0x16b62d680068b6b) (w 0x702003c5b3000d 0x174c0e045b38ba2 0x17462fa83248383 0xc922e9c5f70649)) (q (w 0x17f419245f58bf6 0xc962ff83248bef 0x18522f5c6210bd5 0x18842d945fb8c42) (w 0x174631085d08b67 0x16b22fec6230c1d 0x188c0e045ad8c46 0x174e31185d28383))) (q (q (w 0x179a2e3c61f0b8d 0x187c2f745e78c3e 0x1e30c80068bdf 0x170a2fac6190be9) (w 0x182c2f845c38c16 0x17fe30586048be3 0x17da2dac60b0b69 0x17842e745f78c16)) (q (w 0x24600480908b9f 0x122a2f0c1610e49 0xfbc28b855b099e 0x11f2302c3bb076e) (w 0x1c4411a460b82c2 0xb4c007460f82c2 0xed41dd86158746 0x88c3b34619880e)))) (q (q (q (w 0x8dc0af861f844a 0x8c0c046218476 0xcb2311c24b0f4a 0x15b2388c425085e) (w 0x2046270872583ca 0xed41dd83490a26 0x922409c4070d9a 0x14542a687a5053a)) (q (w 0xe74172878e902b 0x92a40bc3c50792 0x20442b4481982e6 0x1b841d1800e9023) (w 0xecc1a488109037 0x101c3688545103b 0x20860f184e0903f 0x1e3a411c5450b25))) (q (q (w 0x30c082482581ba 0x20a60c4877c904f 0x20ae08182550351 0x20b6272840d0b1d) (w 0x95c0b182270ecd 0x3dc05d482f834e 0x8a412c4831874e 0x112a41ac0dd1067)) (q (w 0x10d419648378822 0x20ee28282589073 0x20da41ec5490ad9 0x58c163483787e6) (w 0xb7241fc47708f2 0x2fc07f4841805e 0x16bc2ea484381ba 0xaec15082a51056)))))) (q (q (q (q (q (w 0x16be42182bd051a 0xc6a415c189092d 0xd342b6484385e6 0x211e17786b8908b) (w 0xed2424c4090de9 0x2fc2da484b81ae 0x213e27f8256909b 0x20920c3c18704b5)) (q (w 0x3e437c482581c2 0x21460d081028df3 0xf3a38ac0f90e29 0x14fc2ac48538876) (w 0x215e148855890ab 0x3a42cc5270b31 0x7bc2bd485b81f2 0x2f4082485d83da))) (q (q (w 0x2186136824e90bf 0x154081803b034d 0x174430684d890c7 0x219e0e8833510cb) (w 0x2172434c05d034d 0x213e0f681eb109e 0x180242ec01908f9 0x95a2e8c37f0ba2)) (q (w 0x11dc23e8503033a 0x14a417a83cc8c03 0x21b60e884d890d7 0x6416385b70bd1) (w 0x11f40b1876490df 0x2ac070886510de 0x67439f48658822 0xcd423b847d0a06)))) (q (q (q (w 0x21c618485d10662 0xdec08288650205 0x10444388063041a 0x96a106c30906ae) (w 0x412432c1030342 0x58c02e847d0032 0x219406e80e10b5a 0x17f4436883f0a06)) (q (w 0x17961bf86030bca 0x3842d686070841 0x140c0b1886501ba 0xcc419a847708fa) (w 0xc241ab85e50646 0x112c228820d0422 0xcc4300420d829a 0xc8e2e88867054e))) (q (q (w 0xa9c30082c50ec9 0x40c43380ab01c2 0xc8c0348379020a 0x16a2191c41106ae) (w 0x20a41768795058a 0x17ac2fd820909da 0xd5c0e884d90c1a 0x40c07081050156)) (q (w 0xa0c2eb42ed80d2 0xb14210c2b90b6a 0x2ac0d3847d04aa 0x17ae15085d68bcb) (w 0x58c41785fb8b6a 0x82410585e5033a 0x40c05580e105da 0x19d40348379020a))))) (q (q (q (q (w 0x112c10682110646 0x125a106c14d08a2 0x7ac12e42ed8a06 0x73c2ad432383da) (w 0x21522fec4d30bcb 0x1e742aa4601850a 0x215a2aac4d10662 0x15541ab87070a7a)) (q (w 0x17f4104860108a2 0x14a439a4555829a 0x16ac2aa820c8bfb 0x125e01e8496841b) (w 0x15560f781eb0ef9 0x124a2d5c46d08f1 0x16da301c35b06be 0x58c08281030156))) (q (q (w 0xec24b47658346 0xb1e19882c6892f 0x21723cec46d08ed 0x1d94434482f82c6) (w 0x183630686130b52 0x1d9619c833d08f9 0x20fe2fc80bf0f1d 0x150e15185430af9)) (q (w 0x125a2bec0bf10dd 0xe7c1dc485588da 0x21b405f860c90bb 0x1a40d0857d08fa) (w 0x1d94431810301fe 0x15f613f82b88343 0x9fc15c82a10ba9 0x38405e878f049e)))) (q (q (q (w 0x58c081810501ba 0x82c104815b0346 0xa8414182b88347 0x8242da85d70c1b) (w 0x17441347658416 0x68406e8765104f 0x3f413681a310c6 0x6860a6820d0336)) (q (w 0x105c22783590af1 0x3fc05e870e8347 0x8341fd81a08af3 0x8361be83148343) (w 0x1b6c1da82f70e15 0x1082385c39f07a6 0x1a7408282a700ba 0x1c2c1da8527017a))) (q (q (w 0x38406e80db073e 0x17ac15c44218af2 0x41406181270b6a 0x384210867100d2) (w 0x824105857901ba 0x1543d6442187de 0x6840a184208af3 0x62400b81a68843)) (q (w 0x14a402e8695020a 0x36c06e87350b6a 0x1742da45eb8af2 0x219408182290e17) (w 0x18342bc85d70bd6 0x10341058209029a 0x684210814d0896 0x10860e885e48343)))))))) (q (q (q (q (q (q (q (w 0x1760b1805d0355 0x16ba2f2c2bf0765 0x35c00741a18342 0x6860a681a08b5f) (w 0x102a2f5c0bd10c1 0x135a306c3b7068e 0x13aa26bc5f70c22 0x68434146118c3a)) (q (w 0x82410585d68343 0x1d96268855a8c3b 0xae2431c2a50575 0xf5a432c2850542) (w 0x1d5c12c4869873e 0x21b628983b28eaf 0x21aa437c46d08f5 0xb7c1e7486b873e))) (q (q (w 0xd1c16e487181b6 0x33c439c3b5076e 0xcac205400b8016 0x21de15386b290eb) (w 0xf4243cc2bf0621 0x21ee291839f0f16 0x112a43ec3ef0895 0x1c7c1db487f87f6)) (q (w 0xfec42b471f876a 0x105c20885f690af 0x105e10488628823 0x1c7a431c377089d) (w 0x1c7e21b843b10be 0x1bda42fc53b10ad 0x1a433a48818b36 0x21ee0d0887b1107)))) (q (q (q (w 0x21ec441839f0e3d 0x36c16f83d68e3f 0x1c7e0a6871e90f7 0xae2441c2ef0659) (w 0x161c25648858522 0x1b6a443c2f510d6 0xb3c1904889873e 0x3dc00742cf8712)) (q (w 0x223614782bc9117 0x223e177843b0799 0xf4c1f582cb1105 0x3dc05d83b70e6a) (w 0x2ee1cf822d019e 0x1d5a1f5c071063d 0x2ec0074757854e 0x148c1cf87151112))) (q (q (w 0x129410081988177 0x1f416748918956 0xb3e06783b680fb 0x2ee38f80bb0341) (w 0x22020d0c20309ed 0x9fc3f44203908a 0x1cd644587348e3f 0x3a3f4c4370659)) (q (w 0x2ec3414845874e 0x1ba628f86e88177 0x832440c36509f1 0xd6c227420d80ca) (w 0x1e42445c377061e 0x11da3c8c24d0a72 0xb72449c2c109a2 0x180c22748958692))))) (q (q (q (q (w 0xa940c682568c07 0x22660c7825a912f 0x226e1ac83550925 0x185c27646038c06) (w 0x227621a83cc8c2f 0x15620b5c1d302d5 0x128c253489f89fa 0x128e28f8573094a)) (q (w 0x126c450c36b0609 0x228e24183b88937 0x28c052801f0119 0x2040698118803f) (w 0x229e2d08532914b 0x44a38dc59f0e35 0xd3c04648a9819a 0x27c05281db004e))) (q (q (w 0x29622e83ba804f 0x20420edc4070775 0x146c3fb434f88fe 0x163a3f1c7e3004a) (w 0x3cc378449b8936 0x1fd602287f48de3 0x3a455c0790231 0xda418248ad80ea)) (q (w 0xe9c457c3d307a2 0x3c408b48b18a46 0x22ce0378151022f 0x22d601784810301) (w 0x22de08980430231 0x602405c2d31015 0x129a0c0c24b0f4a 0x121205cc4a50172)))) (q (q (q (w 0xeea45cc4b108de 0x11bc05c48bb9016 0xf1245ec5210962 0x38c2db48bf81ca) (w 0xc9440b88c181be 0xe7c1d948178bf2 0x231628f88229187 0xeca463c7a51169)) (q (w 0x103c22548c985a2 0x108415e48cb87e2 0x11bc28e4421851e 0xecc01683b4919b) (w 0x9241168720919f 0x50c3e64721849e 0x234e0a680fe91a3 0x23562ca82050275))) (q (q (w 0x149427782f10949 0x236603c811091af 0x165246dc39f0da9 0x14a41e948dd885e) (w 0x23860f1817e91bf 0xeda377c5290ddd 0x10cc2ca48e385a2 0x239e17a831c91cb)) (q (w 0x23a61e8836907a5 0x1cc2475c52307a1 0x98c124473182a2 0x23be204870e91db) (w 0x1e22462c59b1189 0xd1c1db48f1896e 0xe7c306870e91e7 0x23ce47983b491eb)))))) (q (q (q (q (q (w 0x84a306c60d0769 0xbec35c48f78bba 0x23ee10882ba91f3 0x1e22378c39f0de1) (w 0x10141dd48fd8962 0x167c28f852e91ff 0x240e0aa84669203 0xf42482c39f0799)) (q (w 0x1382483c3cd009e 0xbf41e749098692 0xe7c483490b81f2 0xdbc27c490d8a46) (w 0x243e25584a5032e 0xf3c1b183a50659 0x148c18f871307a6 0xf5a389c045009a))) (q (q (w 0x1341e9491181f2 0x245626f817e9227 0x1182440c881063d 0x11fc29749178862) (w 0x1b3636681db0a1a 0x6862c781a10b25 0x40a3bcc1890ef1 0x105443b491981ca)) (q (w 0x56c05e86049237 0x2122302c235046e 0xbf41eb491d873e 0x247e289856c85fb) (w 0x241a490c1450575 0xae2491c5090a26 0x10b437c49258282 0x1f0611087c0924f)))) (q (q (q (w 0x354494c2d10775 0x24b60a282bc9257 0x238a497c1e709c5 0x11bc24449318746) (w 0x10942a583ec9267 0xd8c1b28594926b 0xecc2898568926f 0x11a249cc33f0686)) (q (w 0xa9c12c493b82a6 0x39449fc221127b 0x240e21989029283 0x14d24a1c3a5120d) (w 0xd0449c49458972 0x251e13187089273 0x148c44887130955 0x188a389c4b705ea))) (q (q (w 0x6243ad4949810e 0x252e05e81ae8eb7 0xb4418c494d8516 0x25460a382b8929f) (w 0xf3c03a83630635 0xc141e6495381ea 0x92c28d86e092ab 0x354387495784be)) (q (w 0x256e16888c292b3 0x12124aec3a507a1 0x238628b848911c2 0x14ca498c0cd1261) (w 0x101c1d9495f8b36 0x101c2ce86d092c3 0x25960a9811292c7 0x259e012802d0229))))) (q (q (q (q (w 0x25a60ba80cb0495 0x96a4a4c9490229 0xc04422496b8d96 0x211629483cf07a2) (w 0x96c15080ab0ecd 0x13e24b6c257112e 0x8ac123496f83f6 0xbc0bf497182ea)) (q (w 0x20261c1880892e7 0x16e61d180cf0b71 0xcb213bc2770241 0x7224bac381070e) (w 0x15b42b481e504e6 0x187e30f823692ef 0x227629383a51139 0x15624bcc2770271))) (q (q (w 0x101437a497b8526 0x3a40c3816c8deb 0x175c2ea85b50b8e 0x25fe0e9855a92fb) (w 0x816102837109ed 0x25fe149897f0469 0x3a412d803f078d 0x260e20a83c49303)) (q (w 0x21fa40cc0d71031 0x1bcc1e2487f828e 0x261620389588de7 0x16c24c3c51b0495) (w 0xe7c471498982f2 0xcee19d830e9317 0x1f924c6c2630a65 0x13b24c7c5350a1e)))) (q (q (q (w 0xdac18144ed8e9e 0x65417c84aa9323 0xe6416f87da9327 0x26561a184848fb7) (w 0x1cda38bc27f0e2d 0xd8c2344215842a 0x1cde144823486c7 0x68c1aa84fd0e99)) (q (w 0x265e0a682bc8347 0x24ba4ccc39f1019 0xe7c475492f86a2 0x257e28f895e91d7) (w 0x233205cc5210171 0x97c4b4499b8a42 0x263e131898e92d3 0x22c240ac5451029))) (q (q (w 0x151410148b1801a 0x207e2ce881e8407 0x21d2443c529110d 0x70c10e4875864e) (w 0xc9c1ca421b8436 0x142c256421d872e 0x8b44b443958952 0x2e1d1800a872f)) (q (w 0x2132101c59b0405 0xd4427044a98186 0x2ac24b8766895b 0x8e411a81ed04de) (w 0x8843b0825b034a 0x73c11a484d8312 0x624110884d034a 0x21340098238909b))))))) (q (q (q (q (q (q (w 0x11b40c481a70442 0x5a411c484d82c2 0x25a62ce87628473 0x15c24cec18904b5) (w 0x624403499f8692 0x1fdc46387e49343 0x354299850d0a1e 0x6244b548c784c6)) (q (w 0xe7406f83c69347 0x12524d3c2e3134b 0x1e6e0f781ed0f36 0x1206017848105b9) (w 0x11b44d4c2e30925 0x26b607281009357 0x26be2e98607083d 0x96a4d8c2e3078d))) (q (q (w 0x22aa4d9c0e70452 0x160428e48ab81a2 0x13c42cc45858b0a 0x26de076800e936b) (w 0x13624dcc37d0ce9 0x140423d847703a6 0xd8e1b1846489b3 0x3aa4ddc59b0ec5)) (q (w 0x26f612c82570076 0x26fe0218047079d 0xbaa364c6c90af5 0x106c38345f38be6) (w 0xe1419649c18832 0xccc22549c38716 0x17340c849c5889e 0x83c38349c78b6a)))) (q (q (q (w 0x16d42e449c98ba2 0x147c4dd49cb82da 0x273620a857e9377 0x273e28f85210d49) (w 0xae415e82a10c39 0x96c281849493a3 0xd1e1a3899e93a7 0x8d411b80171395)) (q (w 0x70c0e3829a933f 0x27560b382349397 0x275e209840f0bf1 0xeea275c1ef09d5) (w 0xee24ecc2d301a6 0x1a44d649db81ae 0x24461808910935b 0x25524eec5230fa9))) (q (q (w 0x277e291890d073e 0x278607281890f05 0x1282463c8c70a6d 0xb7c1ca44a181aa) (w 0x17ce2db85f293c7 0x279612d85050f51 0x25ce24389730909 0xf124f3c2db0915)) (q (w 0x2c400749e981ce 0x3943ab402d805a 0x20ec3d440b1882a 0xe7c46749eb81ca) (w 0xa1c4ea49ed880e 0x27be1e0825c93ab 0x27c614082870bb1 0xaea4f9c6b50d61))))) (q (q (q (q (w 0xbb439f49f5829a 0x3a43ee42ed8312 0x4fc15d47dd85d2 0x91e287824693ef) (w 0x1e9a4fcc18904b9 0x62415382ed13de 0x244e028891293df 0x16aa4fdc15b0469)) (q (w 0xa9c2bf49fd82c2 0xb8c3d549ff882a 0x280614587748f57 0x280e46782dd0765) (w 0x281635885011351 0xc12503c40b0765 0x37407f4a098096 0x11ec0b584769417))) (q (q (w 0x11ee42a85b482d7 0x201242ac2a70571 0x17720c5c18b05d2 0x84c02f80570b5a) (w 0x1df40ce85aa8bbb 0x1c2e38581048efb 0x39401c803713c9 0x6440e085ca900b)) (q (w 0xaa415185d693cb 0x283e0128118941b 0x8d2508c18304b9 0x51c2284a13839a) (w 0x285e074878e942b 0x12523eec18f0fb9 0x8d224ac1f103ea 0x88415b8761033a)))) (q (q (q (w 0x26f400385be833b 0x16fe0298878800f 0x40243cc14f11f5 0x283247dc05501c6) (w 0x3a42db49bd851a 0x286e2ce88229433 0x69a1efc3df0a0d 0x124412e4a1d807e)) (q (w 0x59c11d44918d92 0xa1c11d4167850e 0x9c42834a1f82ba 0x28862ce868c84e3) (w 0x69a50ec0391439 0x28741e3803b006a 0x288e07383c6943b 0x16617280590621))) (q (q (w 0x25a629284f112d1 0x69a419c0e71065 0x26cc2db801b002a 0x69e26e817e8037) (w 0xae2512c18905d5 0xf1a513c1270246 0xa942eb4a2985d6 0x1446288858e9457)) (q (w 0x4ea516c2ad0391 0x25e6078809912f2 0x24ca517c4ff0469 0x73415b4933896a) (w 0x175a518c235133e 0x1562519c281050e 0xab44114a2f945e 0x1654102813a946b)))))) (q (q (q (q (q (w 0x1dfc0e485250556 0x235615688d4946f 0x26d251cc2ad0b29 0x28da4dac525055a) (w 0xa1415c48d591aa 0x24ce0ba8932946f 0x15b251dc5c502d9 0xdd418a4a3d8eda)) (q (w 0x18a41cb800e947f 0x2906039808300fe 0x642521c59d0d51 0x74c11a4a4583e2) (w 0x15ec27582b6948f 0xcce199830e89d7 0x1e620b8c1710b61 0x39407f4799829e))) (q (q (w 0x292e218832c9493 0x25c428c85b10391 0x6e40de81f70eda 0x1db42878a348373) (w 0x1b720dec24f0496 0x3a0fbc07301e2 0xd24271451980e6 0x24ea51ac48712e3)) (q (w 0x293640885690686 0x25120dcc1750371 0x50407f49458a42 0x121c0f28970949f) (w 0x8ac0b781c892e3 0x1662528c249049e 0x5243634a5389ea 0x1a3438d86aa8293)))) (q (q (q (w 0x295616f83c28d8f 0xc741908361060d 0x2966272839494af 0x182620f878f0c11) (w 0x14d252dc50b0911 0x63c3b34a5d897e 0x296616f8a5894bf 0x1eba515c2a11455)) (q (w 0x298629284f1055a 0xaba531c4dd0ded 0x2996279836f06e2 0x15142c8836f1045) (w 0x26464c8889094cf 0x17820a5c14b0f25 0x1dfa38bc23b0e2e 0x208c156876d14c6))) (q (q (w 0x77e0ef817e8f27 0x69e24281a70911 0x129a531c04d0955 0x14940e4819309e2) (w 0xb36166877694d3 0x121a3bbc00902fd 0x29620ebc97303ae 0xaac5164a6b8306)) (q (w 0x1ebe27b87ae8557 0x86248bc381122d 0x7e6053809f03f2 0x40a516c2a90c41) (w 0xd0c4084a6d80aa 0x1ebe53387ae94df 0x15a2139c2730535 0x57411a4a6f94de))))) (q (q (q (q (w 0x29ce27786c494e3 0x229a53ac2ff0955 0x97c2504a778a46 0x25e600689788943) (w 0x1e6a532c4ef14c9 0xd3c29b479b831a 0x15a428683b30692 0x16842998509080e)) (q (w 0x14de1958978869f 0x25da4bcc5a111e1 0x12924b4c82312d2 0x1d6c3444a7986c2) (w 0x29f63ad869e94f7 0x13bc4044a7f8d1a 0xab45294809887e 0x13bc2514a53887e))) (q (q (w 0x452540c46f0962 0x1db45284a838c46 0x1e9c535857e94a3 0x100421384648f4f) (w 0x18b44008920950b 0x2a1e17c800e9243 0x72208fc11f07d9 0x267a41ec76d107a)) (q (w 0x19d20dfc1bf0502 0x1c5a544c641010e 0x37c07f471782c2 0x8ec0b4861e9517) (w 0x1684297416782ce 0x2a3632b864f0c3f 0x22ea547c5471021 0x69c0f185630056)))) (q (q (q (w 0xb443a2852f090a 0x2a461c28462834f 0x1efc015c02b0775 0x1c943684a9385b6) (w 0xd742f947258a8a 0x17ce0af85b486bb 0x2a5623784b30e89 0x2a5e26d82d70915)) (q (w 0x2a6623781770f7d 0x175a0b3ca3302cd 0xb7254dc283051a 0x10cc4b44a9d867e) (w 0x25a62a285250b3a 0x1b2427289e313d5 0x278e0728a1101ca 0x6ba54fc9410cc9))) (q (q (w 0x88412c80ff0562 0x101c4b442b181ca 0x394469866112d3 0x2a7e54f82b10cd6) (w 0x1e144b58a6b0de5 0x2a86290861e94d7 0xa1c11d81cd0579 0x10540728a6a9547)) (q (w 0x2a96478866e94d7 0x18de54f87290c6d 0x3a412d803f0791 0x2a9e4e18390953f) (w 0xcb2554c33f06c2 0xb5c25584a706d6 0x15242a383b90326 0x12d423785090a26))))))))) (q (q (q (q (q (q (q (q (w 0x152616b832c8773 0xd72555c14d0571 0xf24379806900aa 0x38c536435d8206) (w 0x5840ae897c8de7 0x168447e881282bb 0xed417c861492fb 0x185625b831f0642)) (q (w 0x145c1d187f5001d 0x18541da83bb004a 0x187230ac521096e 0xe842a44a6d8546) (w 0x576110815c955b 0x26ea062c0c50c6d 0x28aa21fc4ef087e 0x31433246378952))) (q (q (w 0x9d613a829a818b 0x26ee0148025013d 0x6c42524aaf85ba 0xe744f441b1895e) (w 0x60c52c874c93d3 0x105439f86b50afe 0x19020c1c221054e 0x28b415b40c5818a)) (q (w 0x200432a457f943e 0x4fc0ab875d0d6b 0x27e047809e8e9b 0x1b9a50fc0bd0e51) (w 0x1cc3734a2d80fe 0x20341d18a2d001e 0x28b61348a1f018a 0x3145168a1f12c9)))) (q (q (q (w 0x6c41344a2d8cca 0x94196811906ca 0xb7c231833f001e 0x54c1e283c7081a) (w 0x14340ed80db080e 0xe841d185170732 0x6c60628a1f101a 0x296619f83650659)) (q (w 0x28b406280f10361 0x3a40c341b18cca 0x6c60d8868c830f 0x2582516c5d90c21) (w 0x24e42898ab185ba 0x4342588469149a 0x101c2d0897901a6 0x14844be834f0c3e))) (q (q (w 0x3140d8868d149b 0x2ad611087409567 0xeca11cc0c90471 0x2ae62018ab78742) (w 0xf0a468c0e511a1 0x50c5244abb8a02 0x1654163844c957b 0x201c00d84e50bd2)) (q (w 0x58c23b87dd1052 0x6e23681890b56 0x1472226c0e50295 0x23405048298742) (w 0x15141568976811b 0x2afe132853292ef 0x15a446788950765 0x27f438f87409583))))) (q (q (q (q (w 0x1434560471f8442 0x151c1964ac18a12 0x231e13188c69587 0x1b4440883490775) (w 0x1ec44624ac58a8a 0x39452747b18312 0x146c40c82dc958f 0x1b8406a825f03b6)) (q (w 0x233c5584ac9880e 0x3545624ab1880e 0x6243dd4acb880e 0x24d43708274959b) (w 0x9d620386e50742 0x24d60c482e30f75 0x9ca561cac31021 0xd9449b86c50dc2))) (q (q (w 0x12ba49bc42f08c2 0x13ce279819705fe 0x50407f80bd1025 0xe042304acf81ca) (w 0x9d449b832c95a3 0x101c39286e515a7 0x2b5e05780d895ab 0x118256cc9350ced)) (q (w 0x298441e4adb870e 0x3940a087cc907b 0x14bc21f84c88f9b 0x246256ec51f157e) (w 0x5043278adf80d2 0x1984130895e95c3 0x2ac23e6cae10f9a 0x144c4b04ab18a26)))) (q (q (q (w 0x1fc42b6889512c3 0x101c571c24301ae 0x29bc49c8ab095cb 0x142430f4ae7880e) (w 0x101c366880c95d3 0x15b423f89608d9b 0x15b457484070fe2 0x272c3d7447f880e)) (q (w 0x101c372872504e6 0x26604c837284e7 0x16d23f8c2890e81 0x89400c861d143a) (w 0x183c11d85050446 0x1d7400cc1610e82 0x72111c1470512 0x760b182c500c2))) (q (q (w 0x24620a1c1430c7d 0x2a6c4e84225829a 0xb161fc84508477 0x82415d460f86f2) (w 0x105e20b823a92c3 0x26f415e49cb8bee 0x20dc2fb861d0576 0x15043588796937b)) (q (w 0x219c0d545418736 0x58c030847d062a 0x17dc16080590b6a 0x6ae54d82bc80b3) (w 0xed408883a31159 0xb064ec86d913b2 0x21e415e84951535 0x51c2fb85d10422)))))) (q (q (q (q (q (w 0xcc419a8476862b 0x112a18ac46d062a 0x2a2c3854797828e 0x18740d5470b8952) (w 0x62c071835c8357 0x6ac38580050002 0xaa44b040018a86 0x12a41e080fe8553)) (q (w 0x16521aec18b0dbe 0x3042db470b89ea 0xcc42808325143a 0x17843058479105e) (w 0x1786207841302c2 0x2141cc8a550635 0x64332460b9092 0xaf432a80198d2e))) (q (q (w 0x27a41bb8058905f 0x154c305867513a2 0xaf434b880106ea 0xd640b1883e80b3) (w 0x1df40c585ab020a 0x2984050869f00a6 0xd2402c86410126 0xfcc40884cf06a2)) (q (w 0x1aac3b685450da2 0xdd432a88010d2e 0x81c225844f138a 0x16613f882f057a) (w 0x133c272877d0d3d 0x1db4368859514c2 0x103432a86970d56 0xae414f882f00b2)))) (q (q (q (w 0x1660a3827f057a 0x1aac196870b0ed9 0xa7c20686550032 0x9fc15e82b90896) (w 0xfbc2018409028e 0x26f432a401980b2 0x150c22789c50346 0x640a38059882a)) (q (w 0x15b429c86fa8033 0x1a7a0b1c44b07de 0x6e2c9801b0a4a 0x54408d85eb0259) (w 0x1c1c05185c3066e 0x82414180951536 0xaec15c89211066 0x1784332801b053e))) (q (q (w 0xd4c206840f06ea 0x72c0ee81e303ce 0x1384196844b08a2 0x133c1a683ef0806) (w 0x1aac2a286f70ada 0x51c32a852b0d2e 0x6c20a81628037 0x15b200cc019028e)) (q (w 0x13cc196401b90da 0x2a7c2f982348147 0xae451589e90442 0x2742096c2bd0416) (w 0x27141f983770bee 0x24ac33a844b089e 0x9fc00c812d0cca 0x2352096c87d0caa))))) (q (q (q (q (w 0x274c40080db02a2 0x139434f8189057a 0x25dc2c985950a4a 0x58e2a286550e4a) (w 0xa8406080c902b9 0x82415c8729046a 0x28e219bc221057a 0xcdc332876d09ea)) (q (w 0x58c2018409065a 0x195413f812d081a 0x214415e412d8d56 0x190432a80e512d6) (w 0x58e13f8147025a 0x199406289e10d3d 0x6244e943378c82 0x165434f84e50693))) (q (q (w 0xcdc3b682ad14c2 0x19040b1840d01ca 0x19543558147025a 0x17dc2a0837e825b) (w 0x271450681a30bfe 0x82c10882b9089e 0x195413f8415057a 0x19a2096c12d028e)) (q (w 0x58e1038801012a 0xde428688e30ce9 0x1c1415287070f26 0xaec14682830cca) (w 0x51c0b182bd0eba 0x1bf20b1c37506a6 0xcdc55e8793017a 0x103c0b1864104da)))) (q (q (q (w 0x14ac228844b081a 0xcb41f784dd0caa 0x51c37b84db0806 0x16435585450ada) (w 0x660a38019025a 0x1a3202cc0bd1579 0x4409540198032 0x2862008c0c3020a)) (q (w 0x1b2c54f412b93d2 0x4ae4f485b70256 0x3fc0818055107d 0x4b641380559182) (w 0x4ac09381290039 0x760a3844b13a2 0xd541e183990dc1 0xc942fb801c824f))) (q (q (w 0x51c4e2844b07e6 0x21e4152823a803b 0x27142fb801d0ba2 0x51c22583f3089e) (w 0x19541118665024e 0x51c22583ef089e 0x11441fc89ca803b 0x36c5144127828e)) (q (w 0x140c2808731030e 0x18b423b8675062a 0xdec19a833106f2 0x1c1420b85f10bee) (w 0x19540938223028e 0x7600e840f0826 0x136202ac0550649 0x23042f48613058e))))))) (q (q (q (q (q (q (w 0xd541bb83c30792 0x2714320882700aa 0x154c225844f07e6 0x104c4e54055828e) (w 0x49e02a8147081e 0x56c3b6805910c1 0xcc434f847d136a 0xc543208665066a)) (q (w 0xfe4307822308a2 0x1034209840f024e 0x51c2d2854500aa 0x195422180190a56) (w 0x82c15e401d803a 0x7434b4055851a 0x49e2598320803b 0xc42094c12d0649))) (q (q (w 0x1ac417183990bca 0xe241c1832c825b 0x61e4e5865482c7 0x112c1f981a38c1e) (w 0x68a111c44f06ee 0x68e111840f0826 0x88e20783f30895 0xc6a0d1c1a30ce9)) (q (w 0xe641e182df115a 0xfbc1ba89d91192 0x24c4168844b089e 0x2a8c10486208477) (w 0x2f401982890eba 0x24ac1dd800f0cca 0xb1e49882d113b2 0xc6c39887db076d)))) (q (q (q (w 0x2140a88095004e 0xdd40c3837b0c5a 0xfbc2048451065a 0x2ae41118655058e) (w 0x68c11d841305a2 0x209c40b4187803a 0x19d432a864106ee 0x68e4e2844f0446)) (q (w 0xc942e888c10295 0x52c1aa87808297 0x88c32a8641104e 0x68c18489c5089e) (w 0x2304081414b830e 0x183c0348827064a 0x88c33a86550c82 0x14c18d41a38826))) (q (q (w 0xb4416f83c10206 0xdd45668641003a 0x190409483f908a2 0x68c11184130caa) (w 0x47a11dc1870296 0xcb40e485630742 0x26d446b8179090a 0x11bc54a84b3018a)) (q (w 0x4a4197823b0d3e 0x169432a86410a8a 0x103420981a305a2 0x110c00c852b0296) (w 0x661118187003a 0x6200ec8010579 0x48c0d74019828e 0x4ac192411f824a))))) (q (q (q (q (w 0xfcc2278377138a 0x32439441258896 0x54410a4125824a 0x7b40e685fa8253) (w 0x8d415e82b9002e 0x2942095c221035e 0x52e332870504be 0x20c0a88215024a)) (q (w 0xdd400c837d0c5a 0xa240954125889e 0x4ae4f48221153e 0x97c40d80f10229) (w 0x19d4332870513b2 0x640c3c0fd1512 0x494095844b07de 0x13041904125828e))) (q (q (w 0x285a095c2d1010e 0x28ac15c41a381ce 0x85630782890bee 0x96c15282a113c9) (w 0x275410a42238d9e 0x1a5c110840f0826 0x7cc30b423b824a 0xc564d588070ba6)) (q (w 0x52c4da869f0c1e 0x8ec20a840d0a8a 0x640928413081e 0x49420a86ab0d2e) (w 0xa2450982148477 0xb2210ac2210eba 0xcde189830f002a 0x49420784130429)))) (q (q (q (w 0x1dbc1718750842b 0x97c4da81bd0d3e 0x1994382814b02ea 0x103411d82150a8a) (w 0x4a20dec019024a 0x19940a5862d1482 0x1aaa094c37506fa 0x11cc10a8129037a)) (q (w 0x49420a80190476 0xcdc2f389d68253 0x4a60a38128837b 0x16ec2d6839d1445) (w 0xc3c189801500d6 0xb3200ac2e30fba 0x7342ec406b8a2e 0x8d419282a50542))) (q (q (w 0x1d7414483f90572 0x49420784130442 0xdec47b421588a2 0xa840e689c90382) (w 0xa2415c8235054a 0x66c10a82210eba 0x49420784130032 0x206210ac1470252)) (q (w 0x3c4529800f0a1e 0x102408a832d01da 0x1c140a5825f0806 0x21c2a28665030e) (w 0x85409480190cea 0x49609284150d56 0x275c227830d0791 0xfcc41f41298c1e)))))) (q (q (q (q (q (w 0x112c4e283c906aa 0xdec162414b889e 0x4a4036814b13ae 0x2fc3c785ad0b76) (w 0x494320406d8026 0x640cd806c824b 0x234c08188050206 0x660a3812501ca)) (q (w 0xc72036c4c10e89 0x21c49882d1150e 0x14640dc41259532 0x4a6320825f072e) (w 0xa5c11586c30a39 0x52e2a2852514d2 0xd84196806b1091 0x21c0958ab9063a))) (q (q (w 0x5d4062406b85a2 0x18f2092ca95024a 0x18e431a863f1342 0xb8c15389ea830f) (w 0xaf42548a6c8373 0x8560a081050572 0x18742548a8b0b69 0x50415c82bd0546)) (q (w 0xa8e2da8a9a8477 0x6aa162c0190d19 0x18413784950b6a 0xaec280839d092e) (w 0x1ac435e812d057a 0x4fc0ab840d1002 0x101c573846908c2 0x19d2030c6750c82)))) (q (q (q (w 0xb1432a8061126a 0x4b606a881280c3 0x6ae4b184db15a9 0x6ac137c9ef0d55) (w 0x19520d5c6550c82 0x18433a81ab126a 0x268434e4061858a 0x167413786548357)) (q (w 0x2a6a030c2c500c2 0x18434f43378952 0x2b2c286827280c3 0x1c12139c59d103e) (w 0x2f434b86410e2e 0x195416284071026 0xd442ce826e86a3 0xc62137c2c50caa))) (q (q (w 0xb2c0078321008e 0x2b0c06780d7070e 0x1a5c38b89170cca 0xd4640980bd080e) (w 0xaec54d857706b9 0x50411d82a90002 0x17634b818b00ba 0x118c20681410001)) (q (w 0x2004104838d02aa 0x101c34b86ab00ba 0x131c13783510b3a 0xb1403086550a56) (w 0x17648b832c8003 0xb4455c856909b6 0x420388c90a26 0x1afa0c5c061058a))))) (q (q (q (q (w 0xb1c11b857f0566 0xa243a68463081a 0x2764007803312ea 0xe8c32087050d56) (w 0x9be49480bd1192 0x9ba159c7030c8d 0x9be20382d11572 0xaa406f82a30475)) (q (w 0x1aac0a08a4f104e 0x10c404c40df91f6 0x167406f826e8477 0x449480bd0316) (w 0x18432a82c5080e 0xefc28340018d3e 0x11b44d589f30aea 0x37e41d89b080c3))) (q (q (w 0x201c06f825300c1 0x94e14f86e28317 0x17542da81a31131 0x1aaa137c2a11456) (w 0x18433a42a3854e 0x88415182590d56 0x18450f82c080c3 0x452030c40702a6)) (q (w 0x97c0ed80db0b7e 0x19ac15982e301be 0x62c33a42c18cf6 0x12820c5c2a30582) (w 0x1840c5866502a6 0x1a5c162800104e6 0x12444f540618c82 0x2b3a0c5c0e5054e)))) (q (q (q (w 0xb1400c86ab1442 0x1840c5806104e7 0x1ae260806a80c3 0x24dc13a854903b5) (w 0x137420386e50b3a 0x6bc05e864112c6 0x9d620386e504fe 0x3c2a4840d0a6d)) (q (w 0xe8c1d082db0d62 0x2f440681db0732 0x2b4a160c289035e 0x136c20386e50b3a) (w 0xb02163c96309ba 0x191c035867b02a6 0x403082c504ea 0x1ccc12a849884eb))) (q (q (w 0xc3c16185b48583 0x118c1ba8a331382 0x225c17189f3081a 0xa9c41987dd0442) (w 0x28c40df8675050e 0x8843ee883302a6 0x1ac203819b054e 0x184162827508e6)) (q (w 0x261a0dfc6410002 0x19ac406817504be 0x97c4b242758566 0x37c06d86650e0a) (w 0x5d44ab40df854e 0x9d406f865d0e02 0x101c0df806b058e 0x1ae0008061058a)))))))) (q (q (q (q (q (q (q (w 0x1b6464851700d9 0x1b2035c06b0c81 0xd7c304406d82ea 0x1af439980c70736) (w 0x39415887dd0f52 0x31e00c89a705c6 0xac405e89290ce9 0x18416280c7080e)) (q (w 0x17c18840c780d6 0x250406340df8586 0x37c2d640c780d6 0xd7c20f89af0c0e) (w 0x1ea439983c90736 0x269c17180e50fba 0x16b425487b281bf 0x37a0dfc5cb0b9a))) (q (q (w 0x1b433242758032 0xb1420382750cea 0x403080c70316 0x1cda000c69f00d6) (w 0x12a2030c1610442 0x278a035c4170af2 0x14ac0d8406d854e 0x264a00cc0010032)) (q (w 0x31e28b850d0976 0x4b40c5c59d0d55 0x118a0d8c2c50032 0x2aa41b4827f0dc6) (w 0xbc448832d049a 0x143406a800905b2 0x1b841d085170a36 0x9d6153852b099a)))) (q (q (q (w 0x118c20687a70785 0x9fc15382b9027e 0x225416e856f067e 0x76c00081b104ea) (w 0x1b841cc851301aa 0x13341628019080e 0x208412641b18a56 0x28c3b642758ade)) (q (w 0x28e16582750c32 0x146c28b83a10362 0x1b840ed850d0a26 0x64203800101aa) (w 0x38c08141b1858a 0x196a071c141042a 0x16d44e8421592d2 0x293c05f80c30af2))) (q (q (w 0x1aaa061c2150282 0x101c061827f0dca 0x12a43d985b48187 0x9d65638640842b) (w 0x1902143c0bd158d 0x62c40942b18362 0x62c05e82748317 0xac403682c50362)) (q (w 0x62e29584cd0002 0x146c28b83a10145 0x20340ed850d0a26 0x43208287080e) (w 0xb140c581b10032 0x3c0a988b68147 0x2b2400581db05b2 0xb1432080d504be))))) (q (q (q (q (w 0x6ea0c5c0a30032 0x62a0d8c1b70482 0x173c308424184e6 0x106c01f81f30322) (w 0x1d5c4f5825d0d92 0x123c0728241054e 0x62c051819b0002 0x203406386188317)) (q (w 0x1c7412281b68483 0xe541c0881f12de 0x65403b80c7063e 0x33c06b800f05f2) (w 0x28c0c584bb0482 0x28e16280010032 0x145428d88a30add 0x62e241824c818f))) (q (q (w 0x50408142418ade 0x31c124427381ca 0x13cc3b640c790c2 0xb6c2a48241001e) (w 0x144c28d83a30742 0x35437081db0a1a 0x30a143c40708de 0x18d40a080e510aa)) (q (w 0x6400080a3050e 0x38c06142b1858a 0xac4320806901ca 0x6400080a3050e) (w 0x9b4063827f058a 0x6414384070a56 0x30e00080a3058a 0x9d2063c17d13cd)))) (q (q (q (w 0x2f400080a3050e 0x19d416280190186 0x15240ca8a748187 0x14341d183a1001e) (w 0x2a64237880d03b6 0x28fa071c0d5096a 0x7ec0db419580a6 0x64c0e487f50d82)) (q (w 0x6c40ca801e836f 0xadc31282070126 0xa9c15c813f028a 0x1aaa00fc27f0c8e) (w 0x24cc15f801f00da 0x12d40b882970326 0x3a00fc76d08de 0x143c116822b036e))) (q (q (w 0xee400f82408127 0x52c0718a97080e 0x24cc04982c5090e 0x2a640b8801902ea) (w 0x28c23780c3096a 0x2b1c094401f8002 0x2a6400f80bd096a 0x28c0618019096a)) (q (w 0x1b431c401f8002 0x121c0a5867b01c6 0x12d40b882c502ea 0x11bc06180191266) (w 0x7e00f80010146 0x3c4ba82f90631 0x101c45d8ab9019e 0x137400c817d058a)))))) (q (q (q (q (q (w 0xb442598485024a 0x28c237801f152a 0x27f433340018002 0x6632b86990d42) (w 0x1a6432b89a10d41 0x193c3eb8796803f 0x1a944fe869c80db 0x28e4fe8a7a8127)) (q (w 0x24c05187f10d29 0x24e1de822100da 0x1984324875b0cd5 0xfbc04980a38cc6) (w 0x64374852f1582 0x7c33b40198002 0x1a72049c001003f 0x30e4d086890eb6))) (q (q (w 0x1b406187410d29 0x1b605183bd0442 0x19c4325871f0cb9 0xfbc13f806d0ce6) (w 0x14bc2848ac10ad6 0x6426780930dd2 0x1a7c53f81aa8033 0x1de433d406d8caa)) (q (w 0x1b4339864b0cba 0x400c801f0b36 0x16cc2ed40198992 0x2b9c49d401f8426) (w 0x1684353406d880e 0x1b6000806d0127 0x190c2d08ac10a5d 0x101c00084c900da)))) (q (q (q (w 0x2b04546406d8032 0x449a84070886 0x403684c90126 0x132430f406d8032) (w 0x1a84051c5a11582 0x64203800100da 0x1b4051867680db 0x6600c84070002)) (q (w 0x432b89a10d31 0x64463818680db 0x28c56686548147 0xed2051c2e300da) (w 0x41c28686fd0aca 0x1902061c0d504c6 0x1b432a80c3126a 0x1b600c80a30992))) (q (q (w 0x231c0a18adf0c7d 0x1a2c00086a10032 0x18fa051c06d0ca6 0x1a9426480c30162) (w 0x1a8434580a30b36 0x1b600c800100da 0x19ec3d8840d12d5 0x18e40c480e50162)) (q (w 0x433b8019118e 0x1b432586730cde 0x30c05886388147 0x28c2cd867b0992) (w 0x403686770cde 0x2b64321406d8032 0x432b86a1025a 0x204a051c01900da))))) (q (q (q (q (w 0x64051834f15ca 0x4036809300da 0x1b600086a68033 0x892049c06904e5) (w 0x38e32080a380d2 0x20f2092c43f0f6d 0x38c32d81250e4a 0x640368675018a)) (q (w 0x18ec3e6869281c7 0x6403680e3154a 0x49656e87b681c7 0x27c0a3801d0ca9) (w 0x34c086810f001e 0x2b14256827f019a 0x1b443928a6f0ada 0x6403685210a66))) (q (q (w 0x1b4092868d0a8a 0x199200ec0e30d56 0x38e32a869700c2 0x231c087c0b10c81) (w 0x76036801d01c6 0x193c55280930c75 0x496030866081c7 0x193c34480e3118e)) (q (w 0x7600c806d003a 0x146c3fb88f31081 0x38e06a824f11da 0xeec28d88b50fc9) (w 0x38c14c85650dc2 0x14d455980e381aa 0x1b400e80190a42 0x4a413181248253)))) (q (q (q (w 0x496036864f0d12 0x19bc0928ae10c75 0x43e08786aa824b 0x43a094c2a70cb5) (w 0x38c061410f8b36 0x1e44db40c384c6 0x22cc39681190226 0x14b40c1407982a2)) (q (w 0x10543af862d00f2 0x642a987a30cca 0x74092810f0186 0x31200ec67500da) (w 0xd3c4be8ae5149a 0x1b400e80190b42 0x70414082348033 0x6444e385cb02d2))) (q (q (w 0x20cc12c80e913aa 0x17e200ec2210ec2 0x1ce2061c78f07ea 0x167c3558237144e) (w 0xa24354868d0442 0x240432740c583fe 0x57411a40e38252 0x304064810f8442)) (q (w 0x19f2092c2a50542 0x30406488db021e 0x240411b82a1054a 0x38c0ff82210512) (w 0x43e132852d018a 0x4b621383ff08c5 0x1a1c079842d11d5 0xa9c1108237024a))))))) (q (q (q (q (q (q (w 0x5762188a908297 0x38c087814b0d25 0x14b413280c5054e 0x2aea062c1ff0512) (w 0xe42071c89b06ae 0x29ba087c3290656 0x10042a3810f1192 0x11940aa84610742)) (q (w 0x21ec189410f8802 0x7844b9414b8206 0xd841964169890e 0x40c00980fe82e3) (w 0x63c17487ba8027 0x60e105888c81ff 0x61e293842b1435 0x15c42b785450b49))) (q (q (w 0x11bc25884a48323 0xa4c53841938a42 0x6ae19182ba832b 0x40c11380370ecd) (w 0x6ac12c825d0026 0x12c424441b1906a 0x1ccc41683c8836f 0x89605d864c8383)) (q (w 0x906110828b0e81 0x1eba136c2a70af5 0xcca13ac51f0b36 0x4dc20e42818672) (w 0xa1e153880e826f 0x11d41dd83ef0ab5 0x51c42a4299857e 0x4de27381368563)))) (q (q (q (w 0x1262159c5df0425 0x1f9a161c18f05ce 0x2af405d42c5880a 0x129c48087d8858f) (w 0xb9e29084b10e76 0x204a0e0c0e50381 0xffc23242e981b2 0xcce29486f08647)) (q (w 0x13e219fc0f30e31 0xd4625584a50402 0x1da21acc4b71121 0x14841ac435d897a) (w 0xdee130894486b3 0xdf621881530a6d 0x241a1bfc429120d 0x13f41e343878846))) (q (q (w 0xe5e2a588288713 0xc641dcc9950ed1 0xf0606983b6877f 0xad21fcc06f001d) (w 0xad623684950aaa 0x10064798481076d 0x204a0a7c14f04f9 0x246405d427d8d9a)) (q (w 0xfdc228441d80d2 0xbc01543f786f2 0x238c16888e08057 0x10b621b895c883f) (w 0xaa21fc289029d 0x8e06980231006 0xf22107c20f1455 0xdbc1e643c98826))))) (q (q (q (q (w 0x22421b7c529094a 0xbec3a9447594c6 0x74415e44778a52 0x15c3d641d583aa) (w 0xb3e1d182ce88fb 0x24b2164c3310591 0x22c417443318522 0x99c2d085970972)) (q (w 0x6da135c9ed04d6 0xb4c1e041b788de 0xe8c06783b485d3 0x20409383068783) (w 0xa4442a40818012 0xedc22e8a0e824f 0x10043f24481919e 0x4640078317016e))) (q (q (w 0x1fdc22e8113116e 0x22d405240b7876a 0x3c3d287e5116e 0x29605b851b0746) (w 0x29401189870901 0x29607783d28047 0x253a05bc3fb1429 0xb5c47f4317897a)) (q (w 0x120627288e488bb 0x142c37a82d106b9 0x167c539435d8a1a 0x124629189048907) (w 0x6224ac511095d 0x2324408449791e2 0x14bc284850d1092 0x362255c4070943)))) (q (q (q (w 0x8440d444ad8012 0x9ac56b827c8353 0x9ae53b85a113da 0x1472266c2bf0939) (w 0x2bc05983d107d2 0x22744a183048167 0x17c02b878e860b 0x17e079895c80af)) (q (w 0x1ae2047c08f0271 0xfa61b283610d8a 0x277a02fc52300bd 0x240a26cc32b0846) (w 0x1bc04f438d871a 0x27e18088de80df 0x3a26dc0d30fd5 0x137648688eb015e))) (q (q (w 0xe7c270c0f9013d 0x47608e883089cf 0xfb2256c00d0959 0x2aaa016c3b3005a) (w 0x73c15d44f5854e 0xa9c0d884f5039f 0x152c0d04501829a 0x144616d885c8a0f)) (q (w 0xe7c46784dd0e1d 0x3e607c82fc8a33 0x6a2071c35501c5 0x18e03181a98312) (w 0x93217ec3a90dad 0x79412643a9819e 0x3a0f2c179090e 0x5f400745378f7e)))))) (q (q (q (q (q (w 0x10242b745378a6e 0x13bc1cb832c8a83 0x12162a48484872f 0x24540db454389be) (w 0x12c42378549090a 0x15ae202832c8aab 0x844198457187fe 0xcc6040817e8423)) (q (w 0x156c0f683350e0d 0x108430082bd0572 0xe401b87b483db 0xc9c19484408073) (w 0x13ac19e874e8843 0xf6c29d87390aae 0x1acc1af853b0ab2 0x291412d433d901e))) (q (q (w 0x7442ab444184b2 0xcea2bac28f056e 0xa4415b4335866a 0x10dc02f433b854e) (w 0x476117811c80bf 0x1b32117c40515b5 0x168423f45778b42 0xe1e1d2838688ff)) (q (w 0x29213ec5a104f9 0x10bc24140a5874e 0xfa621c83e8874b 0xb9a1b7c2fb06dd) (w 0xb841e442e788de 0x6ae15281aa85c3 0x15621e4c1c30ff9 0x234a241c53d07b6)))) (q (q (q (w 0x11e22bfc825107e 0x3d40074479839a 0xeec1a687688b3b 0x10ac48345a588de) (w 0x7d424c45ab8a4e 0xb2418841f583e2 0x109c19142c98626 0xc8e46d86448627)) (q (w 0x119a1f4c3e908cd 0xe32213c4650682 0xb6c24e438d8b3e 0x16ee0c486ba8b6f) (w 0x89c05682711069 0x5ac2e285b30b52 0x21bc3ce801703a6 0xffc46440ad88da))) (q (q (w 0x12c444841d38742 0x2242138c5170a1a 0x225c13745a98606 0x39420a89a284df) (w 0xd601a80388b87 0xe61d083ff0dc1 0xe9e07783a70da5 0x105c2da84a91415)) (q (w 0x84a2e2c141104e 0x12a42ed810500b6 0x213c54d85b30b6a 0xa3407080dd0e7a) (w 0x53427a85010506 0x16e28080e10b8a 0xfaa06ec141024d 0x1f0c12c421385f2))))) (q (q (q (q (w 0xfae16c83ba8507 0x20aa24dc52d0935 0xd0c19844f58a06 0x22e43b483bf03c6) (w 0xa7c14141e3836e 0xefe2a285a68663 0xfec14881ed08a1 0x7ac0f7849883db)) (q (w 0x16ca0fac1f50576 0x51c0f64501854a 0xbb4438825c8b67 0x141a2e2c2a70312) (w 0xdb450445078656 0xe1c1bf832c8b97 0xe1e2b0867886ff 0x152e292854b0b25))) (q (q (w 0x444089808304d1 0x173e21c88388b9b 0x27a1f5c40507d5 0x205433245d181ea) (w 0x42608487e28ba7 0x141a08bc075022d 0x11343154507886a 0x96c0f88a5e889b)) (q (w 0x1bfa0f8c2210d9e 0xf522ecc0d5080a 0x1c8424e45db81ee 0x178600086a88bbf) (w 0x3a2f2c7490d51 0x434040218042 0x11bc51a81b68bcf 0x17ae0bf85e98962)))) (q (q (q (w 0xb4412285a51171 0x16963f684b1152a 0x17c61808475013d 0x17ce27c81c312e5) (w 0x1dcc16d834d1171 0x17ee258846f1526 0x17fe4cd81c50aa1 0x266a212c4250a95)) (q (w 0x8a1f1c54f07c6 0x1e4316402381aa 0x5343ef87ca81ab 0x1d1c354454b8d1a) (w 0x2ec332416182c2 0x181e28b86ee8a9f 0xd6410080451101 0x7b2304c46f0e76))) (q (q (w 0xf8419641ed8906 0xea611683a88c17 0x27641dd80d704cd 0x10760a6841c8c23) (w 0x27e391809f001d 0x184e1cf80cd01a6 0x15c2fc84d50ab5 0x5341fd80bf0206)) (q (w 0x15e33a82e1051e 0x1902147c9b70225 0x12e625c85210cbe 0x7226aca59063d) (w 0xa24158401d83d6 0x16d2158c6ab03d7 0x275451580e9002e 0x96c4d98235046e)))))))))) (q (q (q (q (q (w 0x99a074c2210ec2 0x9f41a788fd15c6 0x8d62d08979080e 0xcb230bc4ef11b9) (w 0x185c2198153084e 0x1a3414f859f084a 0x2a0a151c6410546 0x109628d884501a2)) (q (w 0x1252213c28b0339 0x1aa224ac4ef06c2 0x1a341518a4d084e 0xa8e25c86550c82) (w 0x26322cec59d1089 0x199413181070046 0x190434685210546 0x33404f40238972))) (q (q (w 0x27e1cf870f119e 0x78a151c5df0cc9 0x11bc29084b7020e 0x8c20f1ca8105a2) (w 0x137c3bb41c5838a 0x6dc3b485a9020e 0x11bc2588a811172 0x3bc42244df8a42)) (q (w 0x161c2fd859d8b3a 0x186607988528bbf 0x2cc007462185f6 0x2a4c2f8836f0a92) (w 0x14841cf88c30e1e 0xdbe258846f0972 0x1ba2f8c2f11011 0x7740eb406f82a2)))) (q (q (q (w 0x21408380a703f2 0x11bc25888bd1322 0x1a5c01184b90a42 0x1be320815100de) (w 0x1484083892f02d1 0x1a5c25c84b108de 0x1be320855300de 0x17ac0b4c1c5072d)) (q (w 0x14844c7852f0b46 0x12c423784430972 0x7160068023117a 0x56c0bc8a010cc9) (w 0x5fe083817e82f3 0x12e429081c502f2 0x5fa0bcc4b10aa6 0x150c25884b90a42))) (q (q (w 0xca419384b108de 0x5fc0d681b682ff 0x12e4290899102f2 0x22f4258846f0c82) (w 0x1fd43ff41798046 0xa2c4fd8a9482ff 0x5e408386650442 0x5e625886410a42)) (q (w 0x264417882d50101 0x22f40bc80091122 0x12e4290846f0962 0x128a040c6410046) (w 0x53a0bcc5211322 0x20432886290522 0x1be01184b900de 0x1bc1ba80b70045))))) (w 0x206083866480df 0x4fc0a888010ea9 0x16f 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(3,25994192743172843956649988),(5,125357748822163),(8,270233571573309445),(9,17593863946245),(10,31133049948873631759269904),(12,1139536063473451095),(13,1153060607593316540),(14,252570296601175566608788422695),(15,2140043014223769698320),(16,81923415285894),(17,136904700592152),(19,66800826099900788803485832),(21,14765301893),(22,75566055071195379098886278),(26,5838544903),(28,123709756448921),(42,3020234784),(43,4056791435059927361284108514934805),(44,81920126541849),(45,8523620377),(46,9445746396616359248073),(47,136903896260761),(48,6778429481),(49,56627600498705),(53,22542136057877),(54,16980574295),(55,9187518997877412888600),(60,12349284497),(62,1044947826981871749),(64,1121531562715979828),(70,515044718053547153251739172996),(71,8191075029339883053191),(72,539804728798110070748749037703),(73,47833655091225),(76,8781650092566125265031),(77,131401304367238),(79,127008358719641),(81,436896997510029337),(82,1108003719121936531),(86,2089338273617715302502033038417926),(88,69825498636313),(89,74357276821027540949966995),(91,88520954716201),(92,9187550532977523703905),(93,8412530502476195242009),(97,37782363308677425270931460),(98,9482761497894420947040),(99,1062975421308903557),(106,12349284368),(110,8523849753),(111,4649043430118823370777),(113,56630687965263),(116,454911395147194406),(124,9076798001593970188423),(127,56630687506439),(131,1121531562716209305),(132,6789217054780443140229),(135,1153060607929073883),(139,905324690909896839),(142,118210050556051),(143,6241558561),(146,3210017228590892261397),(147,8523849760),(148,139649251532840),(149,1031438677367398553),(150,123709756670112),(155,314470321470442572765213671500),(161,1035911484024823841),(164,40133852315665),(165,4990022472863264430258459691393032),(167,53330340814865),(174,1013430876330262673),(176,1134962634991747113),(177,119860794826897),(179,14905424104259827433478),(180,5172623587672345500863624501371026),(181,88255311515560969450618884),(184,119860794851527),(188,5172631013196961028825171740655750),(191,74357498236005668173193351),(192,68915560935102388437680260),(193,68722496970784),(195,1148557008301646014),(197,71637304308265030409142420),(200,9335169523762027266236),(201,1121527164602982598),(202,562979093835259945),(206,34088887427113),(208,77380661420849021262217422),(209,218258896773124),(211,5132066198220934963634022787743912),(212,56627600433160),(213,3154378774),(215,4026966036),(216,279247368300470294),(219,1121523316177797284),(220,572013783363952665),(222,247617327813474940895273492550),(223,10883907783855297413126),(224,633902378359595112352035946521),(231,34088954470432),(233,125909182669001),(234,7315234848),(237,139103322013844),(239,851279296895164548),(241,5172638445975131487979794077122713),(242,70126147164347284642439316),(245,8523620405),(246,4612122919823280144416),(248,31131979916104222539661316),(250,56629546836000),(251,1013411082570768519),(255,136901614051380),(257,1148557009912176828),(258,16040902799),(262,436889300592959505),(263,222105577070609),(264,8388943889),(265,8560329696077853892743),(266,14942191480071398768646),(269,11879645328),(270,123159329702032),(273,30829563980249030476349446),(274,68916667739741308687400985),(279,1153045214564819145),(282,9335174024612942250136),(284,55528894382085),(285,8781663603365007376519),(288,68726255165481),(291,1112492474403037348),(297,12819111996),(309,626472923923402155503719448728),(310,8523825262),(311,31133049872299793978638340),(312,75264155698213046371811462),(313,5838675976),(314,9408979025202230313134),(315,119859586490514),(317,1108009767241474203),(318,139104932864148),(320,51132458672198),(321,47833453936662),(323,8523849838),(327,6789122479188067008644),(332,5460799251301416796197),(337,7932946729590055813172),(340,69822142816288),(341,17114325164),(343,9371945884229978734734),(344,17046446133),(345,14610042008051426590736),(346,463926290983280672),(352,495452589698629695),(353,60480052338695),(354,1153045213423935648),(355,8412530502473175212052),(356,11953940559863398596612),(358,9335097462319832735945),(359,13154820243),(368,436896997912944662),(371,9187519006130461589670),(372,115462211051653),(374,69825901150249),(382,9076816019291618295955),(386,631423777459952433327421112520),(393,140752589643936),(394,311992023466418580665611681865),(395,1121522215256924358),(401,1148556457873997848),(402,224306412503116),(408,105009199497238),(409,127008694263961),(410,59928551694406),(411,274744867714932742),(413,8523849776),(414,572025878998401084),(415,123709488152729),(419,1153060606586691772),(420,60480052076566),(421,434201),(423,139104932864184),(424,76775866388575340004491462),(428,75264155684696749931561094),(430,9298280545261885071561),(433,1153045214430617760),(439,9187519006130126381080),(445,136904701288617),(446,123708950913159),(447,9076811512392852275335),(451,76169705891820017757134870),(452,67625804152854),(454,1148554809278275729),(458,1071984270166769830),(459,77078097875004194689745074),(466,9408961000907780808911),(467,1148541614467260563),(468,103366241058963),(476,9298203974172413665476),(479,1157565308813115616),(480,14765432979),(484,16912982191),(485,4649007398023202455628),(487,122060220711062),(490,1013428127551529110),(495,441403896880578610),(497,75264155698218545339392178),(500,77380661308245835431665824),(501,123708816654469),(507,563003284903239712),(508,689131017068421252),(512,1049454175321366676),(520,1824027674583752780),(523,27112316960),(526,8412530502475322826777),(527,70126147051756743531069572),(528,1144037465621446861),(530,38386083317389443401821978166184583318),(531,68723637919785),(534,135254628819094),(543,53329871052817),(544,10847144909993683369990),(550,69518547749554900041015321),(558,125909182554260),(570,74357498236005667501834391),(571,1040455223410835663),(572,486444291670286381),(573,14942326625993236824068),(574,40134322102279),(575,1139547610292166844),(576,1153061707440439407),(577,68725852823612),(578,8707908163813708087502),(584,136904097587398),(586,633902378211953671197079232678),(587,77380587629360880324771927),(589,42374213584613603465623160883712041094),(590,14430011540),(592,9445872513349783879881),(593,9408961004756541432034),(596,222652782518278),(597,9445872513349783920841),(598,98966248267911),(604,136904701190168),(614,14429618245),(618,72241877993119527395172488),(619,4021840617514677665836),(620,9187514500331408646344),(621,115458989695109),(622,1121518367435563140),(623,42374254149428277149530472531912622233),(624,127008023134343),(627,15503908999),(629,110621398517228526578942012),(630,4649079455616703496238),(633,9076838540037728886919),(634,56629546868777),(640,213859239936044),(643,9445881518899636953303),(648,1031445275376517253),(652,136904097628375),(664,1148557009912398008),(667,8560320698772861632646),(672,1139548160517578940),(676,125908712800453),(677,75264155675680194290720790),(679,8412152194057900466201),(682,5050891988826462662457761843183748),(688,328785314934104086),(693,123709890969806),(696,15101305038),(698,68727664525357),(699,1139547610292166804),(700,22542136057863),(702,12684083232),(703,982953710964482848849165074436),(705,9187383865151929393300),(706,9482775003198496850098),(709,8389001241),(714,1153061708313116862),(715,140754200363223),(718,1040453574142926980),(722,9298280536465791852725),(724,4990047236500344315688311944708230),(725,1148541614467727495),(726,216055242866692),(727,99515802730630),(728,9335097462319832473764),(729,68725987033166),(730,222652312633348),(731,125908510998661),(732,99516138307731),(733,56629546786838),(734,3252503),(735,108311089848390),(737,4685936918815998025753),(738,999917323299905577),(739,3252517),(741,126457260597391),(742,74960042364633607356711057),(743,140202699579596),(744,1040449725516685447),(745,1148555906038005812),(746,217707194990636),(747,222105241501740),(748,1013422629590573209),(749,1013428127551529107),(750,1480737233094692327419541605974025),(751,5213210693730029033652307401302169),(752,8322490455),(754,138544975093785),(755,1139537163924217958),(756,9298280536465791615140),(757,623997043955529854551355359364),(759,3252551),(760,1148544912465666193),(761,5152323846001486377415899455324328),(762,220458121805900),(763,222657145061452),(764,217709342736460),(765,1135044010799046789),(766,127008492937366),(767,5152356036371479817558046453153965),(768,8389361723),(769,463924644199129120),(770,8449491560009442959410),(771,1040456322922389654),(772,5152348605708966458741217505624232),(773,122610379243724),(774,1135030266031128724),(775,53331481927712),(776,8117472723721860219013),(777,127008022667413),(778,9187519001181518635156),(779,9445881510652964102334),(780,118211393142937),(782,222105241526313),(783,1139547611433074913),(784,127008023109785),(785,68915560935102388437680265),(795,283750967458045958),(856,463922444504809545),(857,69827377741886),(858,11275468849),(859,110511187443849),(860,1148536116574019782),(861,56629546762262),(866,1153061708313116883),(867,136901546721376),(871,4161183766),(874,140202162667673),(876,10268893316),(877,115462211281029),(878,1013411081497002120),(879,60480052568134),(880,120960373399705),(883,1013394038865428616),(884,140204713124072),(885,17114521750),(886,8707894651363880632489),(889,391835709717291015),(890,123709152665801),(892,122060220735623),(898,10268876852),(899,3320765255823988736044),(900,140754200223928),(902,968384434159108228),(903,14765711508),(904,140202833862860),(905,9187519004480523280552),(906,1108003719927636103),(909,140204444491960),(915,3557179412),(917,1004420927826411592),(918,10268876934),(919,12147925126),(920,905307647808536721),(922,1108007568553328772),(924,69827377725500),(925,1121523316177813670),(926,8523218976),(927,8523235366),(929,67626274054214),(933,12818202662),(940,12818284576),(943,53332622778385),(944,4161183782),(945,9445881522749001547998),(946,563005484933161020),(948,9298203974172413624516),(949,135254360244374),(950,139100905971886),(952,68725986951200),(954,4026966052),(956,69825901010985),(957,68723637919776),(959,9445881518899099713708),(961,3557081110),(962,572010484829044761),(963,436889299586457625),(964,140754200363239),(965,83015275585544),(966,114905475416096),(967,218254266122244),(968,75866773703903567129059420),(970,328801260268757017),(972,53332488560657),(973,6912614447),(975,9482747975546707083364),(976,141304358969468),(980,47834259308569),(981,680100174890721353),(987,16980353230),(988,572010484829044758),(990,563000534983155732),(991,1044961022799282309),(992,8389042196),(994,68723033915417),(995,8389042201),(996,8389492828),(999,572010485164728352),(1000,125908846542981),(1001,328785314934104084),(1002,1121531562515046584),(1003,9371909852130196578344),(1006,6912925703),(1008,60480052314153),(1012,122609976590540),(1014,136904701681848),(1015,846777897163571353),(1016,55528894382121),(1017,117661166788679),(1018,9076843046387410083975),(1019,115461875736729),(1020,118210654806169),(1021,1013430327111630998),(1024,9664077865),(1029,905331838540906661),(1030,139103322128532),(1031,69827377872958),(1037,990891434092576900),(1038,77380587633867778487451858),(1041,9445881522749001416894),(1045,56631426072617),(1049,5838979091),(1050,4160954387),(1051,69825498669088),(1057,7674777890300112208007),(1059,1148536116574019785),(1061,120960373399685),(1062,56631627259945),(1063,8523227183),(1066,8523317280),(1067,8389607521),(1068,9408965508355497582782),(1069,118207634620548),(1070,120960709066900),(1071,8523849825),(1073,436900846203641888),(1074,8389091360),(1076,1108007568553853078),(1077,127008492937417),(1081,1026936177184374916),(1082,138553499295951),(1083,8523849822),(1086,121502545199136),(1087,8389402718),(1089,981902929958609095),(1090,8389115936),(1091,77682892794679637919211686),(1092,118210990350469),(1093,436892599463739424),(1095,1108003719927685321),(1096,74357498236005667501834374),(1097,563005485335814217),(1099,6912622639),(1103,68725651431484),(1104,1076486768202145926),(1106,905324690909896837),(1107,1139547611433017528),(1108,828750302635278483),(1109,6789217058628868120709),(1111,74357424376962982666748038),(1112,9187514494832574906515),(1113,101165338599559),(1115,828750302635262087),(1116,1121526065091354820),(1118,1121527164602982497),(1119,51682885648409),(1121,14765711556),(1122,1148557009912316094),(1124,125908847050953),(1125,563003285842878496),(1126,9224480049372071608498),(1127,14765670533),(1128,53332152852505),(1129,53327991848980),(1132,5903647236803349586053),(1133,17114521753),(1137,125908175888532),(1139,8560329699926145007752),(1140,1108003719927685270),(1143,139102650998932),(1144,140754200355017),(1145,14094540948),(1146,1135030266031169684),(1148,1148544913002610895),(1150,140754200355045),(1152,140204444549345),(1154,135254830145734),(1155,1108007568553951367),(1156,130307430326444),(1157,122060220784775),(1158,136904097587335),(1159,628947897455209185317934907527),(1160,9076838537839242788999),(1161,1108003719927357575),(1165,69827377766487),(1166,139102650998985),(1167,1153060607593439420),(1169,138003609215111),(1170,4161241113),(1171,123709488177287),(1172,125908846977172),(1173,1031445274437263513),(1176,125907571515539),(1178,463918595274252313),(1180,140754468610253),(1182,8523235350),(1183,8523259926),(1187,1153058408234393753),(1188,564561413225786108994502443156),(1189,9999712309),(1190,10000244789),(1192,6510067772),(1193,64987400661665223802036359),(1194,609136020754357694537387278470),(1196,120960708944025),(1197,125908847091913),(1198,1108007568822427798),(1199,140204713124024),(1203,887310291930628229),(1206,31131684727663347938410500),(1208,76170886956420411942215844),(1210,123709689569481),(1212,1139547610426384585),(1213,563017029805056045),(1215,563000534513369133),(1216,47834259144711),(1217,572010484829143062),(1218,1139534415212748953),(1219,950360688592978068),(1220,9335097462319832539309),(1221,125908511432852),(1222,1153058410314768537),(1223,1121523862712123545),(1227,53330340872217),(1228,139103322169492),(1229,9224493560170953719986),(1230,56628204609558),(1231,247606143699950350403966746630),(1234,47833453633555),(1236,495452590436966473),(1238,391853302507315220),(1239,4649011904371877331020),(1240,463918595878494230),(1241,5838782483),(1244,109957673000977),(1245,7674732831760427630725),(1247,122060220211335),(1249,123709689569425),(1251,30829305680793252013326340),(1254,572017632325853246),(1255,136905774579814),(1258,55528894382125),(1259,1783478785128718412),(1260,120959769190533),(1261,990907379897245829),(1262,1121522215726686392),(1263,9187514498681872695496),(1266,30829748429675369062522886),(1270,139103322169477),(1271,69825901289513),(1272,224854221955118),(1273,4685936917166730846270),(1274,53330475089945),(1275,10805035056),(1276,56629009915926),(1279,69826371133527),(1280,8389042212),(1281,1026941675414061256),(1282,495452590168531017),(1283,9298167939327006965956),(1286,222109872152620),(1288,11207688214),(1295,1220661),(1298,98530332314965985013850118),(1299,6241632277),(1301,27112497196),(1302,4095636594410358423596),(1303,563000534983155748),(1304,247606748421128088847904817158),(1307,68723637968928),(1309,14315123785353289572356),(1310,9445872513898734067886),(1313,141304358772860),(1315,490925348289396781),(1316,47830903496724),(1317,123710025187532),(1319,1677901844),(1323,70126184003803232857030790),(1324,131406270963909),(1325,1112516666678870180),(1326,1121531562514907305),(1330,1076487318427402390),(1331,9445881522749001294014),(1333,8560329651540653170713),(1340,74357719601440902302277839),(1342,1035897739793850409),(1344,1148554809681158351),(1346,1153060607929049248),(1347,1040442028197036164),(1351,9445872501804106473676),(1354,127008962584740),(1357,27112480814),(1358,1026935627428962436),(1360,1139547610493542625),(1363,8302016732800856195272),(1365,53330475188249),(1366,125908243038405),(1367,564563529583925776382690467982),(1368,9335183030162929844424),(1370,55529364168745),(1371,14765744324),(1372,16980336836),(1374,53332152623124),(1375,1153058410314670233),(1379,5838675988),(1382,463918595072925721),(1384,9445746397716005118153),(1387,810731505945059460),(1391,391853302507372569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733670,get4 s2733670 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733670 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b428d84db001d 0x46408988b70c46 0x2de2398665016e 0x2dc076c22102c1) (w 0x1bc32085530972 0x22cc455828e816f 0x2dc32a416182a2 0x3b438240b78972)) (q (w 0x154c25c80b70caa 0x1ba05bc06f0c82 0xa2c25c8655156a 0x190405b82630cca) (w 0x2de0a3802280df 0x168c36a843d0849 0x12e413189470fda 0x3cc2a980230886))) (q (q (w 0x236c03740ed80de 0x1bc42a86aa80df 0x2dc07686650516 0x181c389406f8c82) (w 0x23f437485de816f 0x8c34b84b1117a 0xb5c006816881db 0x17ec26f81790bd6)) (q (w 0x148408386e903c6 0x22f4258846f0972 0x1e7c24b41698046 0x3b40b4869b0cfe) (w 0x3b62b9806f0972 0x80c11583e30659 0x26243b68a3d0392 0x166c29884f104ce)))) (q (q (q (w 0x12c445e8a810a8a 0x3b431e864508de 0x3b603780230972 0x16c20b4c9f714c9) (w 0x2004050808d03c2 0x1140048169040e 0x12c439d84751122 0x1aa432a869708de)) (q (w 0x14841b8836b06ca 0x1aac153806f0972 0x19fa046c32701da 0x22f434d80190c42) (w 0x8c03784b9011a 0x102404f408d8c82 0x1a6c19680190cfe 0x234320806f0972))) (q (q (w 0x158c1a68a0682d3 0xdbc2a48485073e 0x12c423780230886 0x5e60b4808d11fa) (w 0x2419681070aa9 0x12e429081790b52 0x12c4237808d0c82 0x41c2f9408d82d2)) (q (w 0x5a6258846f0a42 0xdac19682cd0b45 0x11bc45e88fd0c12 0x12dc01184430972) (w 0x236076808d0d2e 0xca416881a70ed1 0x190425c8521020e 0x1a5c258846f011a))))) (q (q (q (q (w 0x71c118899a82f3 0xcac2a384f90742 0x69c4e68684834f 0x1aac153806f020e) (w 0x22f4272864101da 0x5e42d4800d0046 0xcac34b846f0962 0x5e629084b9011a)) (q (w 0x3b40b48563013d 0x8c45e808d0656 0x19040bc88fd0972 0x1a5c47e85a30d2e) (w 0x8e011844301da 0xcb2037c06f0d51 0x27c47784030c42 0x1a0a046c61300de))) (q (q (w 0x8c25c84730032 0x1be320808d00de 0x88425c87f10ca9 0x12dc32081070cca) (w 0x8e011852100de 0x1be25b86090325 0x115422b812d0659 0x1ad415d408d8dea)) (q (w 0x117c157409f854e 0x1140cb8049063e 0xa1a076c2f9009a 0x5a61ca812d89ca) (w 0x1aac04682f901da 0x23c44bc86a91202 0xffc196408d896e 0x23400783c101db)))) (q (q (q (w 0x23633286db0dea 0xe541b980970331 0x2241e08453025a 0xdec01180fd001e) (w 0x1aac4bc86a911e2 0x12dc1c0831f1202 0x1140b4408985e2 0xe04178831f0112)) (q (w 0x25e435486db011a 0x199425b89010d56 0x5fc2d786148113 0xe8c28b84b70a42) (w 0x1014178832c811b 0x25d40bf808d06b2 0x148404485170742 0x22625b866506f6))) (q (q (w 0x16242c3809b0275 0x1f42d181590946 0x3ec178832d0812 0x8c07e800f06b2) (w 0x145c25b88f106f6 0x1f61d1839f0742 0x1f417c87f50639 0x148425b85170756)) (q (w 0x23639783b680fb 0x1ee435583310b31 0xdec11280db0a42 0x127c2dc868d0046) (w 0xbf41f083e507ce 0xb44007822d065a 0xbd417c808d0596 0x1b6c29082df05e2)))))) (q (q (q (q (q (w 0x3dc05b408d80fa 0xdec01180bb0c9a 0x196204bc2cf05a2 0xa44354409b8522) (w 0x4b60a682b901f7 0x5a632a861d0579 0x8c072814d0025 0x8c0a686f282f3)) (q (w 0x8c0a681690b6a 0x5a615081790caa 0x28ac00986f30b69 0x26c1d4880b0396) (w 0x166c096816904fe 0x23c40a687cf0d56 0xdec16780a907de 0x1a3404b802301ca))) (q (q (w 0x2a63c6831e812f 0x4b62778395008a 0xc7c0ac80410271 0xf9c22883750426) (w 0x3f4479832d07c2 0x8c53586ab025a 0xe4a0b4c4b707de 0xc6418e834100e2)) (q (w 0x5a402180a880e3 0x3c09680710762 0xfbc0118a6b0d56 0x12dc046807d0db6) (w 0x2a63328089012e 0x2ec3268913110d 0x8c2cd800f0b4a 0x148425b88f106f6)))) (q (q (q (w 0x1354473412d8db6 0x244c02183e1072a 0x193400780b710d6 0x8c096806f0176) (w 0x12dc29086db06f6 0x1bc0a680a880df 0x25c046807d0046 0x22434686650112)) (q (w 0x1f6169861080df 0x129202cc0590045 0xeec28b83a114b2 0x16405d408d876a) (w 0x2af401140598046 0x19341cf8714812f 0x91454a8059012e 0x14d41bd808d017a))) (q (q (w 0x193202cc4b70a42 0x162409d408d812e 0x2ec4ff86ab0b0e 0x13941bd8023011a) (w 0x2f405b839502b2 0x18540218041008a 0x16418b8213063e 0x23c41bd802301fa)) (q (w 0xf04007868d096e 0x148425b853500fa 0xf0403e8a8706f6 0x12dc29a808900de) (w 0x106332837b0a42 0x11632787950cdd 0x126c35587850449 0xda41b580450172))))) (q (q (q (q (w 0x261c18182bf05b6 0x144c28b839f0776 0x3c42580d70056 0xdec011852105be) (w 0x7f40cc40598782 0x1be2778591095e 0x1f605d80e51305 0x1bc355868d0caa)) (q (w 0x224416c852d065a 0xe8413883bb130e 0xac28983990a2e 0x8c290884b01ae) (w 0xf04007805906f6 0x534524822480b3 0x1f5c45f406f8d1a 0xe7c346807d0c9a))) (q (q (w 0x12c41bd80230732 0x108409e407d8d56 0x12bc489804d0092 0x71c13d827909f2) (w 0xc9c19483470aa2 0x8fc12182dd0a3a 0x2403e88730766 0x148429984b100b2)) (q (w 0x244c2c684ae8093 0x147403785210922 0x8c43980bd047e 0x12c402c800906f6) (w 0x12602485210a66 0x15c31b814d1109 0xb1c07283871196 0x15e0a686550176)))) (q (q (q (w 0x6602b80190449 0x8c024839f0d1a 0x12c402c803306f6 0xdec00c80228093) (w 0x60202bc4b10033 0x19f203ec8730a36 0x226327866f135a 0x2f4019802300ae)) (q (w 0x24258852d00fa 0x124273837b00b2 0x1384037404980b2 0x12428b8873017a) (w 0x241bd80230962 0x24c33e404980b2 0xdec011864f0cde 0x139c02c80330032))) (q (q (w 0x15742d1405780b2 0x9142c2899b090e 0x14d43c483b5047e 0x62a037c46f0a42) (w 0x6da03ec51b075e 0x15ba046c3bb048a 0x7242d1829700fa 0xebc16b81e5072e)) (q (w 0x1bc289851b011a 0x11bc0c9873b032e 0x12429a878900ae 0x232024c0590a42) (w 0x89203ec7ed0a92 0x8c15f80450f52 0xe6418082df06f6 0x12417f83a100fa))))))) (q (q (q (q (q (q (w 0x64044404580b2 0x1f402283bb017a 0xcc1bd80230742 0x164024830105fe) (w 0x12c403784a68033 0x14400c805708de 0x6629080590092 0x70c1da82450bd1)) (q (w 0x1442a482e70742 0xf04237853705fe 0x12c455087ed011a 0x8fc2ff85e88067) (w 0x1163f683b5048a 0x79410c8091013d 0x4fc022851b075e 0xcac279836508c6))) (q (q (w 0xcc1a88193121e 0x1fd455089010d56 0x14dc3f6808d05ae 0xf04290846f0962) (w 0x1aaa019c01906f6 0x3f411a86a901ba 0x10400c837b0046 0xe9450140458cca)) (q (w 0x1260198019064e 0xd0c10d81e90efd 0x90c278838b068a 0xeec362832d048a) (w 0x118454e83b3156e 0x167c019837b0a42 0x6421980190092 0xe841f5832c80a3)))) (q (q (q (w 0x124028884b01ae 0x19940208019008a 0x35c0158986808b 0x2844257402b9096) (w 0x14ec153857b09ca 0x2492024c0e505fe 0x186c27540518252 0x21dc20c841b0bee)) (q (w 0xcbc02bc53b054e 0x123c3418049065a 0x145c1d0839f0522 0xa4402b86828093) (w 0x1aac02484e1091e 0x8c453871b0d52 0x15e16e832f0a42 0xeca028c09b00a1))) (q (q (w 0xac007804900ae 0x229c38d86a90d56 0xf0400c8033008a 0x10433280230a42) (w 0x1ce420380fa8033 0x1aa42cf86ab07de 0xa1c3554033880e 0x11635484e509de)) (q (w 0x1261c288010675 0x8c35580510476 0x15e17f80450d52 0x12541b3804d0271) (w 0x185c04c827708b6 0x148417f80570e22 0x14543c84057808a 0x14841d2858f0802))))) (q (q (q (q (w 0x35c02287890d52 0x11647e800b001e 0x4fc0aa88010e79 0x1aac028804908ce) (w 0x1aa41bd8023008a 0xdec1f780570862 0x2c203840507fe 0xffc196803311fa)) (q (w 0x3942a54033880a 0xcc011868d0176 0x19943f680410032 0x116332837b0caa) (w 0x8c33a841d0d19 0x1261bd80330caa 0x2332028c0330d19 0x22e424383ab047a))) (q (q (w 0x11bc290855f0ac6 0x2b7c34140578962 0x8c0a680230cea 0x3c11688cc80b3) (w 0x160402c890d073e 0x148402888bd0b0e 0x15c2fd80330b46 0xdec32a804911fa)) (q (w 0x19940208019008a 0x80c305856c8033 0x62019c5450b36 0x1aa200cc0230696) (w 0x155a011c2210f8a 0x1992020c293148e 0x14cc31c82610696 0x130c2cf851f157e)))) (q (q (q (w 0x98433240459202 0x1ce409182368093 0x1461488221024e 0x103402288770d55) (w 0x130c25540578d52 0x15e02b85a10cea 0x7dc0a9872d0b05 0x166320867504ca)) (q (w 0x1aaa037c5a1021d 0xa2c39c4045808a 0x11406e805880fb 0x8bc568832c808b) (w 0x1aa42d0840700de 0x11633a8057008a 0x107a02bc2a10a01 0x1adc0838a570012))) (q (q (w 0x12f400c83b70a1a 0x295a02cc93105a2 0xb41da406f85a6 0x3a044c5470806) (w 0xca4547408d919e 0x152446140918806 0x1d8a04bc7b70127 0x149c21c86b906d6)) (q (w 0x267c26885f88133 0x30406489810f1e 0x6bc2ad84fd0a7a 0x88414a897f0ab2) (w 0x15641aa8742813f 0xeda054c295013e 0x12a42eb40b78a26 0x2ee17786188173)))))) (q (q (q (q (q (w 0x254a07dc0f7079d 0x2f424e410785de 0x48e2cf898c821f 0x4a614583fb0f79) (w 0xc12096c15111b1 0xcb209dc32b086a 0x8b433241598876 0x5e61f8844a82d3)) (q (w 0x19920bfc0d307d5 0x92c332416f82de 0x62e12486648303 0x19920c9c24d0cc9) (w 0x8cc06c4197849e 0x32e065866481b3 0x1992067c0cf0cc9 0x90c33240d181a2))) (q (q (w 0x35e06b86648333 0x19920d3c2450cc9 0x5cc33241ad84be 0x6de119829a82e7) (w 0x19920e2c23f0cc9 0x5d433241cb8456 0x5f60be866482eb 0x9a20ebc23304cd)) (q (w 0x1b8433241e18466 0x7963fb866483c7 0x19920f4c7f90cc9 0x206c33241f78eda) (w 0x2e005866483f3 0x19920fec92b0cc9 0x26143324203928e 0x84e4a48664840f)))) (q (q (q (w 0x199210cc8890cc9 0x263c332421b92b2 0x8ae3978664844b 0x1992116c9db0cc9) (w 0x31c332422f848e 0x8c61198ad6818f 0x199211ac7ef0cc9 0x8cc0ef42378782)) (q (w 0x8ee167866483bf 0x199211ec23304d5 0x8cc256423f8a6e 0xe601c86648487) (w 0x1732122c9870cc9 0xea433242338466 0x4260848664848f 0x1992124c5d90cc9))) (q (q (w 0x584332424b931a 0xae015866482c3 0x2492091c1230cc9 0xa9c39e884f1536) (w 0xefc2ca424d8282 0x27a127c5250b32 0x2a4224409f87f6 0x27e1fd809f0826)) (q (w 0x2a62a681cb0a39 0x195434f80630c59 0xc240228019071a 0x238a022c6410d4e) (w 0x11c115823f0a2e 0x18e11d83190642 0x3a11fc52710d1 0x27b440680af120e))))) (q (q (q (q (w 0x1bac2158527073e 0x9861cf884684bf 0x145c06981df0915 0x1f420efc3b30776) (w 0x15450640d381a6 0x1560a385f712a2 0xcb2131c39f0de9 0x233c11883d5005a)) (q (w 0xb6131839f0a12 0xbdc1ea87fb0659 0x108c016895c84cf 0x8dc05783d5065a) (w 0x232006c263001a 0x360068927073e 0x33400780f504cd 0xed4006826313b2))) (q (q (w 0x176c196400d873e 0xb6006840507fe 0xec418d89bf0041 0xb4c493800e8043) (w 0x220c2148021076e 0xffc1cf832d12ea 0x36016800d080a 0x203c35983f5026d)) (q (w 0xff439c40218e72 0x95a010c2910042 0x74423c402d89ea 0x2be2878180811b) (w 0xb2066c42b07d1 0x1b64089402d8312 0x98e1d18872826f 0x138a133c0571475)))) (q (q (q (w 0x8a407542698ace 0xb439f825d007a 0x175451685bd0312 0x78408a402d854e) (w 0x122c0f38030807b 0x28bc354403182f6 0x4271848b02b6 0x1a9c1f782890d06)) (q (w 0x145c0188929064e 0x12f4179872d001e 0x1adc168831b0642 0x64a075c39f1262) (w 0x3ac0be80c704d2 0x1cb400789290062 0x145c28d832705e6 0xb4449886b70636))) (q (q (w 0x112c20981ec8063 0x26e326864f0136 0xa4420984830bed 0x1a0c346844b082e) (w 0x444354813f0136 0x1c1412483ef0812 0xcb4197812b03fa 0xc4183804f0742)) (q (w 0xc6c19084b3073e 0x26e49886b705a2 0x13c25e83ad0079 0xc84259839f060e) (w 0x26c35b82d10636 0xc609589310062 0x24a201ec4ff0aad 0xc604d8031143e)))))))) (q (q (q (q (q (q (q (w 0x25d404dc3410815 0x1a32063c3a10062 0x2f4075c6a90252 0xc44ba80c71252) (w 0xd0c0b840c78742 0xb4426086ed063a 0x24c435b83a10a2e 0xb340b8412b8062)) (q (w 0x15020b8c517063a 0xcb43db834303be 0x1a0a0bdc3a10a26 0x10fc317417d8002) (w 0xe7c0be86570d1e 0x5c425e817b0706 0x25d435b82d1018e 0x4ac49883a10062))) (q (q (w 0x1a0c000809a818f 0x7f438280590d4e 0xc44ba812b018e 0x21d2018c3a1073e) (w 0x1661a0839302fa 0xc6c17987b701d5 0x210c196405980b2 0xb440e9840512ea)) (q (w 0x24c400780751192 0x210a063c03105d2 0x12c01340eb8706 0x3c404740278636) (w 0x9c04d83e107ce 0x16407587b702a2 0x26a013c075017a 0xf3c18d87b707c2)))) (q (q (q (w 0x1d407a82f7020e 0x43409c4027804e 0x238c01381e480b3 0xba4498800f018e) (w 0x9e16880311192 0xf841f380591165 0x13c0258393065a 0x3c06388e306c2)) (q (w 0x23241a082e91262 0x12f4353404b8062 0x9c03a804b063a 0xc41748931001e) (w 0x2f4094404b85a2 0xbcc34787b70d5a 0x12c190831b097a 0x3c03a80c7004e))) (q (q (w 0xba416881e51262 0x9e01888c911c6 0x262c10c80cf001d 0x4608d80108063) (w 0xc42025c43702b1 0x44416f8053099a 0x16cc1ab887e809f 0xfec2ac853d08a2)) (q (w 0x1d604c809680b3 0x23e0a082150499 0x136204bc1cf0571 0xec36740eb8032) (w 0x13fc4bf403b8ec2 0x41e4278a9a81e3 0x23a08dc36514f1 0xa9c0a0847d106a))))) (q (q (q (q (w 0x140558222811f 0xe744d840058442 0x2ac2055c26f04aa 0x101c00d856d068e) (w 0x71c0db80328037 0x9d453388c50386 0xce2cd851f0032 0x62a094c1750ca9)) (q (w 0x5a40c0412b8a36 0x4ac1e940cb8196 0x4ae07a8115008e 0x195209cca5d0ca9) (w 0x3bc458407380e6 0x20742b440ef8032 0x7600e876082b3 0xe7c48e80891105))) (q (q (w 0x50431d408985ee 0x3433d4171828e 0x120c0bc41758d26 0x5ee21d890a82f3) (w 0x141a0bec01913bd 0x42c084418b8a4e 0x42e293813a8213 0x2ca09dc15502b9)) (q (w 0x6412740b3816a 0x576006823c816b 0x19520dbc1d109ad 0x85c32a41c384ca) (w 0x5be0b78654838f 0x19520e7c4bf0ca9 0x12d432a41d18986 0x79e260865483bf)))) (q (q (q (w 0x19520f6c4bb0ca9 0x21c32a40838106 0x1fe03f8654810f 0x195203dc07b0ca9) (w 0x5cc32a407780ee 0x5de0bb865482e7 0x19520d9c1b30ca9 0x12432a41ad835a)) (q (w 0x6d60da86548093 0x132a0ddc1bb0ca9 0x66c26441fd8336 0x88e0cd84c6842f) (w 0x7820ebc19b03ad 0x89c016419b8336 0x7860e18534805b 0x22c0e3807b014d))) (q (q (w 0xab427880b4814f 0x4440cd80868453 0x24037423d8226 0x1be00b816c8013) (w 0x70c0b6c1d10a69 0x1d61cf8074849b 0x1394281874b10b1 0x93e0c487e11056)) (q (w 0x7860e7851f03c1 0x77c23781770f7d 0xbdc021876a82ef 0x18c28583b88087) (w 0x99616884bd0faa 0x2792134c2db03d1 0x4a411241f383e6 0x3440b98196844b)))))) (q (q (q (q (q (w 0x5ce0e7822481a3 0x602112c39f115d 0x6b400581690252 0xa44153833c84d7) (w 0x225c00e8a3084e3 0x67401d82b71066 0xf1200ec2a50442 0x3a13ac3c706b6)) (q (w 0x1cc03f81b30196 0x2ae12880aa8367 0x25520d4c0670351 0x946293842b0b56) (w 0x8ac1da88f301d9 0x9de1898a4a81db 0x119c23283ff12e9 0x6ec09484c484f3))) (q (q (w 0x22841e641bb836a 0x164c2ca85131246 0xf741ef427b8a4e 0xa845138166850f) (w 0x275414387070bee 0x11ec0f841678442 0x1204160426784ce 0x139442c4287853e)) (q (w 0x7c606d81f0851f 0x93a14bc97508d1 0xf441e7851305be 0xa3a127c0db0a4e) (w 0x62412e8349053e 0x8840ca424f849e 0x159409582a2832b 0x2412095c21b0e0a)))) (q (q (q (w 0x149c48e85cf0112 0xa6e1a58640851f 0x7140dd42a391b6 0x7ec100851d10ba) (w 0x222c27b846b057e 0x183c1e583530c06 0x52c1f783db00a6 0x15cc295844f08a2)) (q (w 0x15141cf8527077a 0x15fc2fc40538d3e 0x52c00180108297 0x17d438385c1051a) (w 0x216a001c14d07e6 0x48405e813d0a22 0x147405488d302d2 0x126434b846b04aa))) (q (q (w 0x13941cf86df0926 0x46293829f0b32 0xb7c186878b047d 0x1edc1b586b88153) (w 0xf2c1ec80a90022 0xde41bb80030896 0x139410282c300a6 0xa7c15082a50b32)) (q (w 0xe7c29383bd0ae6 0xe34f814d0a8a 0x412008c0650bb9 0x6c40708011066e) (w 0x2aac4fa80970f36 0x53434f8003106a 0x14ac2d382a30c82 0x1a3421e867511b6))))) (q (q (q (q (w 0x14e46d86408007 0xb0c10a879b1535 0x139441a8aab13ea 0x5344118763053e) (w 0x5e40db855680cb 0x2f40c9827f132e 0x1a5c12a812911a6 0x14e427286df0932)) (q (w 0xa7c2c985950a2a 0x28dc00f40e1829a 0x3840fa89f5012e 0x1dc44dc83770152) (w 0xa8c03286a907ee 0x14c0a6869f087a 0x1a3433a80030a4e 0x2f43e0822a8007))) (q (q (w 0x149c48381a1016e 0x7e322843d073e 0x1c3400780770635 0x8641d9823b0136) (w 0x19619682cb073e 0xcb4165834b003d 0x14ac14785a70316 0x169c0c5806504c2)) (q (w 0x236c0018261051e 0xa4402c40038a56 0x18a40aa8aae803f 0x2b407b800f05b6) (w 0x524527818d031e 0xafc34f86750d76 0xd84151822b093a 0x36c19382df0b96)))) (q (q (q (w 0x1bac12885ab120a 0x14c1cf85270006 0x14c006800280a7 0x23e43db88ce8007) (w 0x7a029c39f0b3a 0x16631d801f828e 0xc029c0530c81 0x1aa446d805880cb)) (q (w 0x5bc0e4405980ca 0x196067811d048e 0x1de053812f0141 0x18b4346820d0ce9) (w 0xe3c0ee83ed00ee 0x9415f8909065a 0x5dc11682d90052 0x7dc0c88065001e))) (q (q (w 0x149c29582291222 0xa8c001886b073e 0x963db854500b2 0x94346801f0d51) (w 0x22c0e3809c804b 0xdcc007821d00f6 0x4c409a82ab01ee 0xbec1eb84ef01f2)) (q (w 0x9427780b50a4e 0x96001886b073e 0xe7c2d5847701d9 0xe00182a3004a) (w 0x1a7a012c5e30591 0x1aa42a28003049e 0x14e02986a88053 0xc0a6806b0fa5))))))) (q (q (q (q (q (q (w 0xa633a802900a6 0xa41e680890d51 0x1a3400f839f0a4e 0xa7c0c383228053) (w 0xa437580db0d9e 0x57c0cf802480a7 0xb7c1208a0100ae 0x1e0c0ca8527120a)) (q (w 0x1bac06d80530d9e 0x43c08040258006 0x943ca8069057e 0xb7c37580db0006) (w 0x3a012c527120a 0x18ac1d381571376 0xc4403385bb0c7e 0xd841b686eb01b6))) (q (q (w 0xb7c24e82bf0f2a 0xffc479832d08ee 0x16ac012822b076a 0xa41cf8527120a) (w 0x16ec33940258006 0x8ac1da857108ee 0x236c31c86790f8e 0x16ac0068003004a)) (q (w 0xb7c37580db073e 0xa412f8527120a 0x1c144794003887a 0x7bc5164025873e) (w 0xcb423880b28053 0xfbc50f870e80a7 0x1660ef848680af 0x23a44ad82cb00a5)))) (q (q (q (w 0x90c11880d9044a 0xe7c461870f119e 0x24a029c5230032 0x572032c4230852) (w 0xcb2033c61f039e 0x1164190406b885a 0x56404c87b680ef 0x304064800680f7)) (q (w 0x73c29740078442 0x15141cf807a8113 0x1a9c291859b0112 0x21d40be407b8562) (w 0x1832045c43d0a32 0xe7c14587bd017a 0x110c02b807b0d52 0x1a9c00c82b10216))) (q (q (w 0x1d62cd807480f7 0x19d403d87870c81 0x1ba403a821680f7 0x148c03340758216) (w 0x19e03d86a70d1a 0x1f6354807d0d55 0x14c43a843d02f9 0xa2c12940938d4e)) (q (w 0x10ac2cf80cd04f6 0x1aa400c809304a2 0x15c033807d073e 0x1de434940578d4e) (w 0x1372033c0190d16 0x1f64f6840700ca 0x19e1cf8067101a 0x196214856b00c9))))) (q (q (q (q (w 0x1a9c03d80670045 0x75c29a402380ae 0x148c011821700cf 0x1904353801900ae) (w 0x24c00c80748047 0x1d635380570046 0x1d42cf81d70e11 0x8e35380570046)) (q (w 0x46202bc2b10d19 0x3d447440758e5a 0x252c479407b801e 0x3cc02f88e9065a) (w 0x8c1cf85230512 0x168c2cb40238d4e 0x1edc029405f83a2 0x8c1cf8523111e))) (q (q (w 0x1a9c011805f0d4e 0x1a32029c023001a 0x240437486410bca 0x1a9c01181d100a6) (w 0x17e0eb89dc80a7 0x6434f884d0d2d 0x1a9c011805300be 0x17e291824c80a7)) (q (w 0x24e011802700a5 0x14c34b806100bd 0x8e04986a70046 0xaf2029c46f00b1) (w 0x17dc145877b041e 0x1c1c29f885680b3 0xa243b2805880bf 0x166209840f07f6)))) (q (q (q (w 0x1752030c8b300e9 0x1fc36c40758346 0x24e0a2812680ff 0x15c14487590065) (w 0xce34681470d4e 0x18204bc0230d05 0x18b2030c0830386 0x78403c869700b2)) (q (w 0x234432081470386 0xa84064807480b3 0x1d840d78195054a 0x21fc02c8189133a) (w 0x88434f86a9052a 0x64019809700ae 0x1a6a019c68d0d4e 0x254202bc645004e))) (q (q (w 0x9da02cc0c104de 0x2a9a03ac469080a 0x2a1423483631272 0x101c1a7827d021a) (w 0x270c03a846680f3 0x1e203ac1530626 0x1e635386a90b42 0x20e363809301a9)) (q (w 0x70c03a82110c59 0x20c06284430106 0x1e42a986a70886 0x1d6019834b0c82) (w 0x1a9c2d081d10955 0x434048829680f3 0x9f425081d7097a 0x1e42d08407069e)))))) (q (q (q (q (q (w 0x1d435380330d52 0x504030864080f3 0x24c093862d027e 0x1e401989010d56) (w 0x18603a86a703a2 0x12f4063835d00cd 0x1a5c0c480e880cf 0x8c033869f0d06)) (q (w 0x1d401986a70032 0x18403c82950aa6 0xce22281bc8047 0xc52030c263001d) (w 0x1a8a033c40f0826 0x178434140758bce 0x1a94001868080f3 0x19f400186928107))) (q (q (w 0x104443185f68127 0x3a04bc60f106e 0x51c04b409986fe 0x26a41af86b0812f) (w 0xa0427d84fd0186 0x39c4bf804102ca 0xb8c11087dd0eea 0x514159409b8526)) (q (w 0x20cc3bd82b70f1e 0x280400b896d0156 0x8843ee88970f82 0xe24020409d8516) (w 0x10617182210136 0x1be3ba806f035d 0x19cc03a898b0d29 0x1a0c00186aa8137)))) (q (q (q (w 0x3600686748143 0x5d2053c8e90f6d 0xb1413b40a98006 0x3c44bd40ab84f2) (w 0x5ec07d800e815b 0x1edc16988830876 0xe7c38783b70806 0xccc14d40b3923a)) (q (w 0x3f40038726816b 0xa9c01d82210536 0x2d605a8682800f 0x2d401180070105) (w 0x8c00380928107 0x253435440838106 0x1da05ac0230002 0x44203bc9d905a6))) (q (q (w 0x2ac03b86d9016a 0x21c041868d02a6 0x19d203bc1ed0536 0xfc01b80770622) (w 0x1400b8299138e 0x7407489d50eea 0x1aa414581af017a 0x20c00082210d2e)) (q (w 0xa2451840058046 0x884153803b1066 0x76002808308e6 0x118c119811b0721) (w 0x1c440a986d907de 0x133c16b80bd0ab6 0x56c02984890f82 0x1aa4292828b1402))))) (q (q (q (q (w 0x11bc0ef852b0d56 0x9c01181770002 0x20c34680050536 0x8ca002c69f003a) (w 0x27c354401d82a2 0x42478037800a 0x284011403b8046 0x1201dc03b007f)) (q (w 0xee01d848f03d6 0x14e07980bb00d5 0x1dd415e81cd00dd 0x275c19285c713e2) (w 0x225c223837900ce 0x19e20784130442 0xce4019846d02cd 0x19c00a830f0f32))) (q (q (w 0x1f7414d80fd0826 0xce1718221112e 0x54071837909d9 0x1ac4502875f0736) (w 0x1d433c88970066 0xec14d80fd013e 0x5601180010442 0x1433a80410139)) (q (w 0x51411986308067 0x14ac12c82b901b6 0x10601182210536 0xa240208a43050d) (w 0x19e450f82e302a6 0x8c00080330d5e 0x54346829b000a 0x18040f84005807e)))) (q (q (q (w 0x4fc08f823d015a 0x6bc060829b0a56 0x9ba00ac28b0046 0x5415e877b039a) (w 0x6bc3ba80170182 0xdc1458221143e 0x5600280230002 0xa24393823900b1)) (q (w 0x1b3a019c22113aa 0x36c11c80c104de 0x54c144823d035e 0x287c4ea80330d1a) (w 0x14ac01b801500ae 0xa6c002822101fa 0x8c05080230002 0x10200ac051000b))) (q (q (w 0x105434681530512 0x19e450f82a713e6 0xec14d801500ea 0xde0118001000a) (w 0x36c34681530479 0x14ac50f893f0066 0x414d80fd00ae 0xdc00a80750046)) (q (w 0x5601180050076 0x1600a80070009 0xa840e682670bad 0x51c4a880c1057a) (w 0x5c3528221112e 0xc1448775035e 0x5601180050076 0xcfc0798153009d))))))))) (q (q (q (q (q (q (q (w 0x2f400a80930152 0xef414d8289035e 0xef40038023000a 0xef40034005800a) (w 0x18cc079801c800f 0xa240d7814f017a 0xc295829b000e 0x672003c023000a)) (q (w 0x24c00ac2a70512 0x1c0118005077a 0x44c023872c800f 0xcfc295819b0dba) (w 0xa6c003815301e6 0x12003c023000a 0x40504015802a 0x5600a80230d52))) (q (q (w 0xb6c09b4017803e 0x90433f860502a6 0x14003894d0516 0x1f02003c2210536) (w 0x14213828b024a 0x14295819b000e 0x5c3468023002a 0x76c556880c800b)) (q (w 0xbb416f8618800f 0x86c3db87050136 0x15200ac0050d52 0xaa441b80971536) (w 0x51c00a845106f2 0x86c3db835307de 0x1ea00ac0050d52 0x4a40d6826b015e)))) (q (q (q (w 0x9a41cf80270e0a 0x2940074017800a 0x7629485d105f6 0x1a3400180150d55) (w 0x7400b820708e6 0x9a4354821b0f6e 0x4aa00ac005073e 0x1410181ff0a46)) (q (w 0x5635480150d4e 0x34c0fc837d000d 0x5e00a8078800f 0x76353800502e5) (w 0x1a9c011c01914f9 0x257c355401d803a 0x1a0c00e86a703fe 0x101c003401d800a))) (q (q (w 0x14382801d0d1a 0x1e3548015002e 0x23c05040158c82 0xc40bd87b6802f) (w 0x1aa433a800512b6 0x740478014803b 0x1e435480010142 0x140248138803b)) (q (w 0x12f4021831c8067 0x148c168803105ee 0x148c0194031800a 0x35c2db40378d4e) (w 0xde00e80368077 0x1a9a01fc07d1331 0xc433a401d803a 0x36c053870e8083))))) (q (q (q (q (w 0x1a40828561017a 0xe7c291814d0082 0x10401f868c8083 0xdc3548015003a) (w 0x8ac43a8070806f 0x2b341db83b305be 0x11fa01fc3b90a2e 0x142bb834f0332)) (q (w 0xb4452d816c8083 0x140e780490252 0x11e058866e8087 0x1a3434f82e30f09) (w 0x5400c8043008e 0x7402080370d06 0x58c22640438d52 0xb4425e80631572))) (q (q (w 0x1400c85c30ce6 0x1a7a023c0410d1a 0x10c0238019126a 0x7401b8683002a) (w 0x1ba435540438d52 0x1aaa023c675097a 0x24d402481cf0a62 0x540218047000a)) (q (w 0x7401b86830d52 0x3942b08088809f 0x273c345859b0286 0x10c023804f0d4a) (w 0x1a0c3548041002a 0x1c01b801d0032 0x45200ac91b000f 0x3c03981b5009a)))) (q (q (q (w 0x72c14e82db03b2 0x9140c080cb03ca 0x154c38281ad032e 0x760028129000e) (w 0x25d403140378c82 0xb440f3804183a6 0x171434f4043800a 0xa9c359840d0b3a)) (q (w 0x11e002800704d2 0x95a026c85f000d 0x203c0c484e9005a 0xa9c29d857506a6) (w 0xe422e832d04e2 0xdc00380470cfa 0xb6002804d0e0a 0x69410f815b0325))) (q (q (w 0xa451681850e7e 0xcf42ba827f050a 0xa9c29d880f13de 0xcb41a98029800a) (w 0x1a34382845d0072 0xb40028007002a 0x1a00ac641006e 0x9c33a402d803e)) (q (w 0x1da42df8110806f 0x20ac2dd846b01b6 0x123c17181fd02a6 0xf0c19a89ae808f) (w 0x15642ad82df0a7a 0x2541f78373113e 0x84431689c30276 0x10bc1a980070522)))))) (q (q (q (q (q (w 0x1c1422e832d09de 0x1aac002868d0072 0x9c2a980470d3e 0xdc003870508ba) (w 0x74050802d0d1a 0x19043538005002a 0x9e016868c803b 0x5c006c00d0d05)) (q (w 0xea00bc01d004e 0x10c33a402d800a 0x89c17281f2806f 0x24f4141857504ba) (w 0x14ec0dc82a704da 0xf4220403b81ca 0x11f400881bf03aa 0x162c05f81030356))) (q (q (w 0x39456382910282 0xdc01d844301be 0x9c00e8017000e 0x9d451240118d4e) (w 0x1e3c1ce89b3134a 0x1754013c0e50bde 0x4c379818300d2 0x39408181ab10ca)) (q (w 0x7400b8141000e 0x92a008c6a70022 0x5e00286470b46 0x9400785cf1219) (w 0x168a00ec00501de 0x92c07780250132 0x1c2a985730c82 0xc4291839f005a)))) (q (q (q (w 0x190201bc0050022 0x1c2a98017003a 0xdc0188523005a 0x243439a40178022) (w 0x5c00ec0eb00ca 0x1a0c01685230062 0x37400340178022 0x10f426e860c806f)) (q (w 0xe7c00c86ab0216 0xb401b801d0aa6 0x4400385230062 0x142c4b88a5a803b) (w 0x1240e78033045e 0x4400385530252 0x133c3e4402d800a 0x743414031891a))) (q (q (w 0x3944fc4017802e 0xb4425e8040803b 0x1a7a019c0050022 0xa9c0088019003a) (w 0x560168017002a 0xecc0d383ef0061 0x18c1dc851711c6 0x154c16884bd04ca)) (q (w 0x760028011000e 0xa440b0814f0c4d 0x1431c870503fe 0x140b0862c8063) (w 0x140d4870503fe 0x1c00e80310c82 0x1b1a00ec02d0022 0x1904002801103fe))))) (q (q (q (q (w 0x6434f8015003a 0xcc01f40158022 0x154c16884bd00c6 0x19d40028011000e) (w 0xb400b8015126a 0x1e00880190d3e 0x33a008c0050325 0x140cc4015800a)) (q (w 0x7600280d6802f 0x1c12016c00503c5 0x140404031800a 0xde00281e88067) (w 0x2a01dc0050ba5 0x142a7400b800a 0xfe0028212807b 0x86a020c0050431))) (q (q (w 0x1411a4043800a 0x1360028236808f 0x8aa027c00502d5 0x140844051800a) (w 0x15e002824880ab 0xe202cc005040d 0x141254039800a 0x196002812280c7)) (q (w 0xaa033c00503fd 0x14024402b800a 0x1ae00281ac8093 0x342037c0050365) (w 0x140124071800a 0x9628f8064800b 0x229436c88a9001d 0x1be40074065822e)))) (q (q (q (w 0x217c35440418082 0x51c2be801080eb 0xb74474802f0a1e 0x1407980b30f6e) (w 0xe7c0188043006e 0x1fa2008c007054e 0x54028804102f6 0xaea00ac0b3123a)) (q (w 0x51c04b8951020e 0x4400a8639054e 0x143c01f401180ea 0x3cc4b3887300a6) (w 0xe7c0188037000a 0x44341402f800e 0xbb4345401180b6 0xf3c03585fd05be))) (q (q (w 0x14079802f0096 0x54047866e800b 0xa44002863b0d22 0x140b882a70572) (w 0x1a5a002c0110cfa 0x246c0024011800e 0xbe03686a8802b 0x45200ac015000a)) (q (w 0x5b403986750f56 0x134015850d001e 0x6434f8049005a 0x1904018814710fa) (w 0x2c40028015082a 0x8c002400f800a 0x21ca002c015001e 0x14346400f8a36))))))) (q (q (q (q (q (w 0x15e40098026800b 0x1fc08c401581ca 0x106c35940238226 0x1902013c2a70052) (w 0x82014c68300b2 0x8615380050886 0x1aa401082910679 0x8600282a70052)) (q (w 0xa600283090019 0xa4010808f0ce9 0x54c01880228043 0x9e01380208047) (w 0x194089805500c1 0xc40a98119116e 0xc43734029800e 0x8e0358022805b))) (q (q (w 0x14018802f004e 0x37432040278042 0x840178027006f 0x8403380288043) (w 0x17400d4027800a 0x5c48f83b3068e 0xd3c13e84070122 0x1c00280210b42)) (q (w 0x1aa40138036800b 0x5e0508005800a 0x1ac0238071001d 0x178400b400f800e) (w 0x5c353401b8d4e 0x1a3401186408043 0x9e00d8023803e 0xad4432808d0171)))) (q (q (q (w 0xa440a0858b149e 0x9c07280ff08da 0x4601080110036 0x156a010c41310fd) (w 0xfec148805f09a6 0xa941fd82910eca 0x8601088cb110a 0x1aa200fc01f0d19)) (q (w 0x8e00b80010046 0xbac185804f0d2d 0x140c28287a904ea 0x271c2e485ed04b6) (w 0x2fc01a84a90b5a 0x293c08181ab0026 0x5c00880e50282 0x4635380070046))) (q (q (w 0x452009c0050d55 0x21d427b40178062 0xec1e4802b0b32 0xc436c81310266) (w 0x5b4007895f0232 0x1c6c28f80190062 0x5c00880130092 0x14d2007c0110092)) (q (w 0x4c28f800f00de 0x3e32080110092 0x1c2434187f30381 0x1a7c35487a10a8a) (w 0x23d200bc51f0032 0x5a011c0190216 0x44024851f02da 0x137200bc013001e))))) (q (q (q (q (w 0x154c011801d0e56 0x19b200ec0050886 0x19c40a6801d0042 0x4c28f816d001e) (w 0x1c00b80110092 0x7438d866e803b 0x4c28f804902da 0x154c045401d8022)) (q (w 0xb8418a40218886 0x8434180e51196 0x1a5c34f846d1126 0x140a683090032) (w 0x44009800f000e 0x1a32007c01d002e 0x124009800f0e36 0x18c320400f8022))) (q (q (w 0x4c00d851f0f42 0x5e0068011803e 0x17c436c82230011 0x84431680850e62) (w 0xcb400b80010d52 0x4401c803100ae 0x3c00980030a56 0x1a9a000c675000e)) (q (w 0x4c0088001004a 0x60c2ea40018c82 0x53443281ab002a 0x1c007803d01ca) (w 0x14ac34680a1005e 0xf2001c0050002 0x3a004c00f000e 0x12a45274017882e)))) (q (q (q (w 0x39434f80ff002e 0x243538019029a 0xe34680030002 0x82443280150ba9) (w 0xbc2c581410416 0x34022800f0a56 0xc009800101fa 0x28c01e40018cea)) (q (w 0xcc00c82168007 0x1a0c05085270d4e 0x3c00386410d56 0xc0084009800a) (w 0x1c007868d0002 0xb409683f88007 0x14f426889ae801b 0x227c2ac8353078a))) (q (q (w 0x5fc1f7832d0ab6 0x270c06d86d908c6 0xa44108862d001a 0x2c01781530866) (w 0x240188039004a 0x1a5c35584430c82 0x1c00780050612 0x1a413980a08013)) (q (w 0x26002800f0012 0x147c2cf82170a5d 0x1e00780070032 0x1aac00380090d4d) (w 0x1400180010612 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h44 h52 h56 h58 h59 h64 h78 h79 h96 h106 h108 h120 h122 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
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
  have u14 := (R (R (R Z3957 u56 56) u78 78) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733670 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1168 85),Z2358,Z3689⟩,⟨Z182,(R u32 Z1501 32),Z2583,Z4126⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1811,(R u57 Z2926 57),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R Z932 u81 81),Z2042,Z3239,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z63 65),(R u57 (R u27 Z1239 27) 57),(R Z2408 u15 15),Z3866⟩,⟨Z402,(R u32 (R u27 Z1554 27) 32),Z2636,Z4151⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1870 u108 108),(R u121 Z3027 121),(R (R Z669 u69 69) u78 78)⟩,⟨Z995,(R u121 (R u106 Z2096 106) 121),Z3302,Z995⟩⟩,⟨⟨(R u65 Z115 65),Z1325,Z2429,(R (R Z3936 u56 56) u120 120)⟩,⟨(R u14 Z465 14),Z1724,Z2689,(R u14 Z465 14)⟩,⟨(R u32 (R u14 Z789 14) 32),(R u101 Z1933 101),(R u57 Z3117 57),(R u32 (R u14 Z789 14) 32)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2188,Z3446,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z157,Z1435,(R Z2482 u108 108),Z4041⟩,⟨(R u27 Z520 27),Z1770,(R (R Z2802 u117 117) u120 120),(R u27 Z520 27)⟩,⟨Z898,(R u101 Z1985 101),Z3188,Z898⟩,⟨(R u85 Z1108 85),(R u101 Z2304 101),Z3613,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1187 32),(R u106 Z2372 106),Z3753⟩,⟨Z188,(R u32 (R u14 Z1512 14) 32),(R Z2591 u122 122),Z4133⟩,⟨Z596,Z1818,(R u121 Z2935 121),Z596⟩,⟨(R u27 Z945 27),Z2050,Z3246,(R u27 Z945 27)⟩⟩,⟨⟨(R u65 Z68 65),(R u57 (R u27 Z1251 27) 57),Z2413,Z3910⟩,⟨Z406,(R u32 Z1562 32),Z2643,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u14 Z691 14),(R u101 Z1891 101),(R u121 Z3039 121),(R u14 Z691 14)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u121 Z2109 121),Z3317,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1337 u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4017⟩,⟨(R u14 Z476 14),(R (R Z1737 u33 33) u42 42),(R Z2696 u120 120),(R u14 Z476 14)⟩,⟨(R u32 Z794 32),(R u101 Z1937 101),(R u121 Z3138 121),(R u32 Z794 32)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3495,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z161,(R (R Z1442 u91 91) u96 96),(R Z2487 u108 108),Z4048⟩,⟨(R u27 Z532 27),Z1785,Z2824,(R u27 Z532 27)⟩,⟨Z903,(R u101 Z1995 101),(R Z3205 u122 122),Z903⟩,⟨Z1128,(R u101 Z2316 101),Z3641,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1199 32),Z2385,Z3816⟩,⟨Z333,(R u32 (R u14 Z1516 14) 32),Z2613,Z4139⟩,⟨(R Z613 u108 108),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z2939 121),(R Z613 u108 108)⟩,⟨(R Z959 u17 17),(R Z2060 u120 120),Z3259,(R Z959 u17 17)⟩⟩,⟨⟨Z87,(R (R Z1282 u81 81) u91 91),(R u79 Z2417 79),Z3916⟩,⟨(R u65 Z437 65),(R u32 Z1609 32),Z2675,(R u65 Z437 65)⟩,⟨(R u79 Z756 79),(R u37 Z1906 37),(R Z3100 u122 122),(R u79 Z756 79)⟩,⟨Z1024,(R u106 Z2161 106),Z3322,Z1024⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1352 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4026⟩,⟨Z499,(R u106 Z1752 106),Z2770,Z499⟩,⟨(R u79 Z808 79),(R u101 Z1941 101),(R Z3155 u117 117),(R u79 Z808 79)⟩,⟨(R u21 Z1080 21),(R Z2219 u108 108),Z3517,(R u21 Z1080 21)⟩⟩,⟨⟨Z174,(R u21 Z1462 21),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4106⟩,⟨(R u79 Z543 79),Z1797,Z2850,(R u79 Z543 79)⟩,⟨Z922,(R u101 Z2000 101),(R Z3210 u122 122),Z922⟩,⟨(R u21 Z1140 21),Z2332,Z3649,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1230 u96 96) u120 120),Z2394,Z3823⟩,⟨(R u79 Z344 79),Z1544,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4145⟩,⟨(R Z617 u108 108),(R Z1865 u108 108),(R u121 Z2943 121),(R Z617 u108 108)⟩,⟨(R (R Z983 u81 81) u91 91),Z2064,Z3263,(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2425,Z3928⟩,⟨(R u65 Z449 65),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2682,(R u65 Z449 65)⟩,⟨(R u79 Z772 79),(R u37 Z1910 37),Z3105,(R u79 Z772 79)⟩,⟨Z1039,(R (R u106 Z2168 106) u122 122),Z3328,Z1039⟩⟩,⟨⟨Z151,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2475,Z4032⟩,⟨(R Z506 u78 78),(R u106 Z1756 106),(R (R Z2777 u53 53) u56 56),(R Z506 u78 78)⟩,⟨(R (R Z829 u78 78) u96 96),(R u37 Z1961 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z829 u78 78) u96 96)⟩,⟨(R u85 Z1104 85),Z2276,Z3525,(R u85 Z1104 85)⟩⟩,⟨⟨Z178,(R u85 Z1488 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4112⟩,⟨(R u79 Z556 79),Z1801,(R (R Z2856 u117 117) u120 120),(R u79 Z556 79)⟩,⟨Z927,Z2022,(R (R (R Z3232 u59 59) u64 64) u191 191),Z927⟩,⟨(R u85 Z1158 85),(R u14 Z2344 14),Z3665,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1170 85),(R u106 Z2361 106),Z3690⟩,⟨Z184,(R u32 (R u14 Z1503 14) 32),Z2586,(R (R Z4129 u56 56) u120 120)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1813 u97 97),(R u57 Z2927 57),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z936,Z2044,Z3240,Z936⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1242 57),Z2409,Z3868⟩,⟨Z403,(R u32 Z1557 32),Z2639,Z4152⟩,⟨(R u14 Z684 14),(R u37 Z1875 37),(R u121 Z3028 121),(R u14 Z684 14)⟩,⟨Z1001,(R u121 (R u106 Z2100 106) 121),(R (R Z3314 u96 96) u120 120),Z1001⟩⟩,⟨⟨(R u65 Z116 65),Z1326,Z2435,Z3937⟩,⟨(R u14 Z470 14),Z1725,Z2693,(R u14 Z470 14)⟩,⟨(R u14 Z790 14),(R u101 Z1934 101),(R u57 Z3118 57),(R u14 Z790 14)⟩,⟨(R u85 Z1060 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3447,(R u85 Z1060 85)⟩⟩,⟨⟨Z158,Z1436,(R Z2483 u108 108),Z4043⟩,⟨Z521,Z1773,(R (R Z2803 u117 117) u120 120),Z521⟩,⟨Z899,(R u101 Z1986 101),Z3198,Z899⟩,⟨(R u85 Z1109 85),(R u101 Z2307 101),Z3632,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1193 32),(R Z2379 u78 78),Z3756⟩,⟨Z285,(R u32 Z1513 32),(R Z2592 u122 122),Z4134⟩,⟨Z599,Z1822,(R u121 Z2936 121),Z599⟩,⟨Z946,Z2052,Z3247,Z946⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1268 121),Z2414,Z3911⟩,⟨(R u1 Z408 1),(R u79 Z1595 79),Z2644,(R (R Z4164 u56 56) u120 120)⟩,⟨(R (R u14 Z692 14) u142 142),(R u101 Z1895 101),Z3052,(R (R u14 Z692 14) u142 142)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u106 Z2148 106),Z3318,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1338 u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4022⟩,⟨Z488,(R u106 Z1749 106),(R Z2698 u120 120),Z488⟩,⟨Z795,(R u101 Z1938 101),(R u121 Z3143 121),Z795⟩,⟨Z1076,Z2207,Z3500,Z1076⟩⟩,⟨⟨Z162,(R (R Z1443 u91 91) u96 96),Z2488,Z4049⟩,⟨(R Z534 u15 15),(R Z1788 u33 33),(R (R Z2829 u53 53) u56 56),(R Z534 u15 15)⟩,⟨(R Z904 u17 17),(R u101 Z1996 101),(R Z3206 u122 122),(R Z904 u17 17)⟩,⟨(R u21 Z1130 21),(R u101 Z2317 101),Z3642,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1205 u56 56),Z2387,Z3817⟩,⟨(R u79 Z334 79),Z1518,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4140⟩,⟨(R Z614 u108 108),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z2940 121),(R Z614 u108 108)⟩,⟨Z969,(R Z2061 u120 120),Z3260,Z969⟩⟩,⟨⟨Z88,Z1288,(R u79 Z2418 79),Z3917⟩,⟨(R u65 Z440 65),(R u32 Z1614 32),Z2676,(R u65 Z440 65)⟩,⟨(R u79 Z757 79),(R u37 Z1907 37),(R (R Z3101 u108 108) u122 122),(R u79 Z757 79)⟩,⟨Z1031,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3323,Z1031⟩⟩,⟨⟨Z141,(R u27 Z1355 27),Z2464,Z4027⟩,⟨(R u106 Z500 106),(R u106 Z1753 106),Z2771,(R u106 Z500 106)⟩,⟨(R u79 Z810 79),Z1958,Z3158,(R u79 Z810 79)⟩,⟨(R u21 Z1083 21),(R Z2220 u108 108),Z3519,(R u21 Z1083 21)⟩⟩,⟨⟨Z175,(R u85 Z1475 85),Z2541,Z4107⟩,⟨(R u79 Z545 79),Z1798,Z2851,(R u79 Z545 79)⟩,⟨Z923,Z2009,Z3211,Z923⟩,⟨(R u21 Z1142 21),(R u14 Z2333 14),Z3651,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1233 u96 96) u120 120),Z2399,Z3824⟩,⟨(R Z349 u69 69),(R (R Z1547 u78 78) u96 96),Z2626,Z4146⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1866 u108 108),(R u121 Z2944 121),(R (R Z644 u5 5) u15 15)⟩,⟨Z989,(R u57 Z2076 57),Z3291,Z989⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3931⟩,⟨Z455,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2683,Z455⟩,⟨(R u79 Z775 79),(R u37 Z1911 37),(R u57 Z3106 57),(R u79 Z775 79)⟩,⟨Z1040,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3352,Z1040⟩⟩,⟨⟨Z152,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2476,Z4033⟩,⟨Z512,(R u106 Z1758 106),Z2796,Z512⟩,⟨Z883,(R u37 Z1969 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z883⟩,⟨(R u85 Z1105 85),(R u37 Z2278 37),Z3545,(R u85 Z1105 85)⟩⟩,⟨⟨Z179,(R u85 Z1490 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4113⟩,⟨(R Z562 u91 91),Z1808,(R u57 Z2923 57),(R Z562 u91 91)⟩,⟨Z928,Z2026,(R (R (R Z3233 u59 59) u64 64) u191 191),Z928⟩,⟨(R u85 Z1159 85),(R u14 Z2345 14),Z3666,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1171 85),(R u106 Z2366 106),Z3694⟩,⟨Z185,(R u32 Z1504 32),(R Z2588 u122 122),Z4131⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1814 u97 97),(R u57 Z2928 57),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u27 Z941 27),Z2046,Z3242,(R u27 Z941 27)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1245 57),Z2411,Z3895⟩,⟨Z404,(R u32 (R u27 Z1558 27) 32),Z2641,Z4153⟩,⟨(R u14 Z687 14),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3036 121),(R u14 Z687 14)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u121 Z2102 121),(R (R Z3315 u96 96) u120 120),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),Z1328,Z2437,Z3938⟩,⟨(R u14 Z471 14),Z1728,(R Z2694 u120 120),(R u14 Z471 14)⟩,⟨(R u32 (R u14 Z791 14) 32),(R u101 Z1935 101),(R u121 Z3132 121),(R u32 (R u14 Z791 14) 32)⟩,⟨(R u85 Z1062 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3488,(R u85 Z1062 85)⟩⟩,⟨⟨Z159,Z1440,(R Z2484 u108 108),(R (R Z4046 u56 56) u120 120)⟩,⟨(R u27 Z522 27),Z1774,Z2806,(R u27 Z522 27)⟩,⟨Z900,(R u101 Z1987 101),Z3200,Z900⟩,⟨(R u85 Z1111 85),(R u101 Z2310 101),Z3633,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1194,Z2382,Z3810⟩,⟨(R (R Z298 u69 69) u78 78),(R u32 (R u14 Z1514 14) 32),(R Z2593 u122 122),(R (R Z4137 u56 56) u120 120)⟩,⟨Z603,Z1825,(R u121 Z2937 121),Z603⟩,⟨(R u27 Z954 27),Z2055,Z3251,(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1271 121),(R u79 Z2415 79),(R (R Z3914 u56 56) u120 120)⟩,⟨(R u1 Z415 1),(R u79 Z1599 79),Z2645,Z4165⟩,⟨(R (R u14 Z693 14) u142 142),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3096,(R (R u14 Z693 14) u142 142)⟩,⟨Z1017,(R u106 Z2150 106),Z3319,Z1017⟩⟩,⟨⟨(R u65 Z128 65),(R Z1339 u122 122),(R (R Z2459 u64 64) u176 176),Z4024⟩,⟨(R u106 Z489 106),Z1750,(R Z2699 u120 120),(R u106 Z489 106)⟩,⟨(R u32 Z796 32),(R u101 Z1939 101),(R u121 Z3144 121),(R u32 Z796 32)⟩,⟨(R u21 Z1077 21),(R Z2217 u108 108),Z3505,(R u21 Z1077 21)⟩⟩,⟨⟨Z164,(R (R Z1445 u91 91) u96 96),(R u57 Z2490 57),Z4104⟩,⟨(R u79 Z539 79),(R Z1791 u33 33),(R (R Z2830 u53 53) u56 56),(R u79 Z539 79)⟩,⟨(R Z906 u17 17),(R u101 Z1997 101),(R Z3207 u122 122),(R Z906 u17 17)⟩,⟨(R u21 Z1131 21),Z2325,Z3644,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1214,Z2388,Z3818⟩,⟨(R u79 Z335 79),(R u14 Z1519 14),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4141⟩,⟨(R Z615 u108 108),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z2941 121),(R Z615 u108 108)⟩,⟨Z972,(R Z2062 u120 120),Z3261,Z972⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2420,Z3922⟩,⟨(R u65 Z441 65),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2677,(R u65 Z441 65)⟩,⟨(R u79 Z767 79),(R u37 Z1908 37),(R (R Z3102 u108 108) u122 122),(R u79 Z767 79)⟩,⟨Z1036,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3325,Z1036⟩⟩,⟨⟨Z149,(R u27 Z1358 27),Z2469,(R (R Z4030 u56 56) u120 120)⟩,⟨(R u106 Z501 106),Z1754,Z2773,(R u106 Z501 106)⟩,⟨(R u79 Z812 79),(R u37 Z1959 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 Z812 79)⟩,⟨(R u21 Z1085 21),(R Z2221 u108 108),Z3521,(R u21 Z1085 21)⟩⟩,⟨⟨Z176,(R u85 Z1481 85),Z2560,(R (R Z4110 u56 56) u120 120)⟩,⟨Z547,Z1799,Z2852,Z547⟩,⟨Z924,Z2011,Z3225,Z924⟩,⟨(R u21 Z1144 21),(R u14 Z2339 14),Z3661,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R Z1234 u96 96) u120 120),(R Z2404 u15 15),Z3825⟩,⟨Z400,(R (R Z1550 u78 78) u96 96),Z2630,Z4147⟩,⟨(R u79 Z656 79),(R Z1868 u108 108),(R (R u121 Z2945 121) u122 122),(R u79 Z656 79)⟩,⟨Z990,(R u57 Z2080 57),Z3293,Z990⟩⟩,⟨⟨(R u1 Z103 1),Z1316,(R u79 Z2427 79),Z3932⟩,⟨Z459,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2687,Z459⟩,⟨(R u79 Z776 79),(R u37 Z1913 37),(R u57 Z3111 57),(R u79 Z776 79)⟩,⟨Z1041,Z2170,Z3425,Z1041⟩⟩,⟨⟨Z155,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2477,Z4038⟩,⟨(R u27 Z515 27),(R Z1761 u97 97),Z2797,(R u27 Z515 27)⟩,⟨Z894,(R u37 Z1970 37),Z3186,Z894⟩,⟨(R u85 Z1106 85),(R u37 Z2281 37),Z3546,(R u85 Z1106 85)⟩⟩,⟨⟨Z180,(R u85 Z1493 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4124⟩,⟨Z565,Z1809,(R u57 Z2924 57),Z565⟩,⟨Z929,Z2029,(R (R (R Z3234 u59 59) u64 64) u191 191),Z929⟩,⟨(R u85 Z1166 85),(R u14 Z2349 14),Z3668,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1182,(R u106 Z2367 106),Z3752⟩,⟨Z187,(R u32 Z1511 32),(R Z2589 u122 122),Z4132⟩,⟨Z594,(R Z1817 u97 97),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z594⟩,⟨(R u27 Z944 27),Z2048,Z3245,(R u27 Z944 27)⟩⟩,⟨⟨(R u65 Z66 65),(R u57 (R u27 Z1248 27) 57),(R u79 Z2412 79),Z3906⟩,⟨Z405,(R u32 (R u27 Z1560 27) 32),Z2642,(R (R Z4162 u56 56) u120 120)⟩,⟨(R u14 Z690 14),(R u101 Z1889 101),(R u121 Z3037 121),(R u14 Z690 14)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u121 Z2106 121),(R (R Z3316 u96 96) u120 120),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1336 u122 122),Z2444,Z3939⟩,⟨Z473,(R (R Z1734 u33 33) u42 42),(R Z2695 u120 120),Z473⟩,⟨(R u32 (R u14 Z793 14) 32),(R u101 Z1936 101),(R u121 Z3137 121),(R u32 (R u14 Z793 14) 32)⟩,⟨(R u85 Z1066 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3491,(R u85 Z1066 85)⟩⟩,⟨⟨Z160,(R (R Z1441 u91 91) u96 96),(R Z2486 u108 108),Z4047⟩,⟨(R u27 Z528 27),Z1775,Z2823,(R u27 Z528 27)⟩,⟨Z901,(R u101 Z1988 101),Z3204,Z901⟩,⟨(R u85 Z1112 85),(R u101 Z2311 101),Z3635,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1196 32),Z2383,Z3811⟩,⟨(R u79 Z331 79),(R u32 Z1515 32),Z2594,Z4138⟩,⟨Z605,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2938 121),Z605⟩,⟨(R u27 Z956 27),(R Z2058 u120 120),Z3258,(R u27 Z956 27)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1280 121),Z2416,Z3915⟩,⟨(R u65 Z434 65),(R (R Z1601 u91 91) u96 96),Z2646,Z4167⟩,⟨(R u79 Z752 79),Z1905,(R (R Z3099 u108 108) u122 122),(R u79 Z752 79)⟩,⟨Z1020,(R u106 Z2152 106),Z3321,Z1020⟩⟩,⟨⟨(R u65 Z129 65),(R Z1340 u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4025⟩,⟨(R u106 Z495 106),Z1751,Z2753,(R u106 Z495 106)⟩,⟨(R u32 Z797 32),(R u101 Z1940 101),(R u121 Z3150 121),(R u32 Z797 32)⟩,⟨(R u21 Z1078 21),(R Z2218 u108 108),Z3506,(R u21 Z1078 21)⟩⟩,⟨⟨Z172,(R u21 Z1449 21),(R u121 Z2516 121),Z4105⟩,⟨Z542,Z1796,Z2849,Z542⟩,⟨Z920,(R u101 Z1998 101),(R Z3209 u122 122),Z920⟩,⟨(R u21 Z1133 21),Z2329,Z3645,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1220,Z2390,Z3820⟩,⟨Z336,Z1533,(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z4144 u56 56) u120 120)⟩,⟨(R Z616 u108 108),Z1860,(R u121 Z2942 121),(R Z616 u108 108)⟩,⟨Z981,(R Z2063 u120 120),Z3262,Z981⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2421 79),Z3923⟩,⟨(R u65 Z446 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2681,(R u65 Z446 65)⟩,⟨(R u79 Z771 79),(R u37 Z1909 37),(R (R Z3104 u108 108) u122 122),(R u79 Z771 79)⟩,⟨Z1038,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3327,Z1038⟩⟩,⟨⟨Z150,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2471,Z4031⟩,⟨(R u106 Z505 106),(R u106 Z1755 106),(R (R Z2776 u53 53) u56 56),(R u106 Z505 106)⟩,⟨Z821,(R u37 Z1960 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z821⟩,⟨(R u85 Z1103 85),Z2222,Z3524,(R u85 Z1103 85)⟩⟩,⟨⟨Z177,(R u85 Z1487 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4111⟩,⟨(R u79 Z551 79),Z1800,(R (R Z2855 u117 117) u120 120),(R u79 Z551 79)⟩,⟨Z925,Z2016,Z3231,Z925⟩,⟨(R u85 Z1156 85),Z2343,Z3663,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1235,(R Z2406 u15 15),Z3854⟩,⟨Z401,Z1553,Z2632,(R (R Z4150 u56 56) u120 120)⟩,⟨(R u79 Z660 79),(R Z1869 u108 108),(R u121 Z3026 121),(R u79 Z660 79)⟩,⟨Z992,(R u121 (R u106 Z2093 106) 121),Z3296,Z992⟩⟩,⟨⟨(R u1 Z104 1),Z1317,(R u79 Z2428 79),Z3933⟩,⟨(R u14 Z460 14),Z1712,Z2688,(R u14 Z460 14)⟩,⟨Z777,(R u101 Z1932 101),(R u57 Z3112 57),Z777⟩,⟨(R u21 Z1046 21),Z2183,Z3427,(R u21 Z1046 21)⟩⟩,⟨⟨Z156,Z1434,Z2481,Z4040⟩,⟨Z516,Z1765,Z2798,Z516⟩,⟨Z897,(R u37 Z1972 37),Z3187,Z897⟩,⟨(R u85 Z1107 85),(R u37 Z2284 37),Z3547,(R u85 Z1107 85)⟩⟩,⟨⟨Z181,Z1500,Z2579,Z4125⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1810,(R u57 Z2925 57),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z930 u81 81),(R Z2034 u56 56),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z930 u81 81)⟩,⟨(R u85 Z1167 85),(R u106 Z2356 106),Z3670,(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
