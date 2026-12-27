import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (lf 15906349229) (lf 181425459019852) (lf 1071984270166999238)) (node (node (lf 112711552868493) (lf 125356405981236) (lf 112711552868493) (lf 112711552868493)) (lf 103916265447573) (lf 1728595) (lf 16040714415)) (node (lf 1543675913) (lf 139100905971885) (lf 1117015867454570696) (lf 139105067049149)) (node (lf 56627600613383) (lf 125908377215173) (lf 17114587355) (lf 3326247))) (node (node (node (lf 2508919334607006007301) (lf 3244399) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 16040452263) (lf 14832738501) (lf 13282128667113555558440)) (node (node (lf 7674566190327676371080) (lf 123158724870216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819161239) (lf 51132995510293) (lf 130857454665904)) (node (lf 14966841505) (lf 12953575599) (lf 14698569883) (lf 140204511707358)) (node (lf 26940786663433) (lf 56629748359175) (lf 123710025179297) (lf 3309875))) (node (node (node (lf 2617434119) (lf 125353990062096) (lf 2617434119) (lf 2617434119)) (lf 106114751783057) (lf 4058707078566841466894) (lf 16712016073)) (node (node (lf 14161191059) (lf 136353804124246) (lf 14161191059) (lf 14161191059)) (lf 1531963) (lf 990909030104334484) (lf 2039929)) (node (lf 15101075617) (lf 35738356162593) (lf 139103053766869) (lf 3211529)) (node (lf 97318121808009) (lf 963883583378350214) (lf 57731139264581) (lf 3227973))) (node (node (node (lf 4899020807) (lf 98967321215016) (lf 4899020807) (lf 4899020807)) (lf 3959840787) (lf 53331750363153) (lf 139104127590605)) (node (node (lf 98966046916740) (lf 139654620758136) (lf 98966046916740) (lf 98966046916740)) (lf 35738222026805) (lf 972895731106496662) (lf 17114816731)) (node (lf 95119098552453) (lf 869299194036617376) (lf 69825364451415) (lf 3162395)) (node (lf 1417261) (lf 114912455614661) (lf 1062977070777794724) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 14631420108) (lf 1071983720075411622)) (node (node (lf 9731956871) (lf 139650057355316) (lf 9731956871) (lf 9731956871)) (lf 846777897163571348) (lf 6107619411) (lf 1144045712428351662)) (node (lf 1476558856) (lf 1135012671898681516) (lf 6241869907) (lf 139104999932092)) (node (lf 11745435815) (lf 125907840311429) (lf 17114587343) (lf 3260715))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 14832738445) (lf 128108608659625)) (node (node (lf 7674638256168252833928) (lf 138551887888456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465954029718) (lf 50583239688212) (lf 1007667)) (node (lf 999903581619568790) (lf 140200686117039) (lf 53332555817045) (lf 1148555359906676926)) (node (lf 468400752277372964) (lf 12027736546106405347334) (lf 1013431976714764496) (lf 3244349))) (node (node (node (lf 10134560903) (lf 1376296) (lf 10134560903) (lf 10134560903)) (lf 97318390276241) (lf 14027448463) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 126458870415456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228341811) (lf 52232641470487) (lf 136904768684216)) (node (lf 29140078370853) (lf 35738289143840) (lf 139103053717709) (lf 3260685)) (node (lf 8560081976655523119240) (lf 1646665) (lf 59930430971973) (lf 3211591))) (node (node (node (lf 4899020805) (lf 117659019165736) (lf 4899020805) (lf 4899020805)) (lf 12148170899) (lf 14027448521) (lf 1135037413527748780)) (node (lf 1237015) (lf 68723839311925) (lf 119311441764553) (lf 2072701)) (node (lf 125905424130181) (lf 55530505183301) (lf 12913288357382577635406) (lf 3326241)) (node (lf 4094009381) (lf 119310502125705) (lf 61029808365607) (lf 3162451)))) (node (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 7315529805) (lf 57731273498665)) (node (node (lf 13892968591) (lf 123158187999296) (lf 13892968591) (lf 13892968591)) (lf 12819308723) (lf 14698586323) (lf 16040730801)) (node (lf 155037179535378) (lf 1432179870104240174) (lf 6376087579) (lf 69827243663455)) (node (lf 127004935774343) (lf 1026932878649892996) (lf 53332690051105) (lf 3211569))) (node (node (node (lf 13221666949) (lf 1179664) (lf 13221666949) (lf 13221666949)) (lf 26941055115281) (lf 6376005711) (lf 136904835915977)) (node (node (lf 5570207763) (lf 125358553464916) (lf 5570207763) (lf 5570207763)) (lf 16711622837) (lf 121510330785941) (lf 67076786634802)) (node (lf 1318945) (lf 17114325179) (lf 68725987057749) (lf 3227907)) (node (lf 97318121824421) (lf 113812943986823) (lf 1013431976446263456) (lf 3162431))) (node (node (node (lf 13355835527) (lf 1736788) (lf 13355835527) (lf 13355835527)) (lf 11879686289) (lf 16040845519) (lf 1639370194458083372)) (node (node (lf 46732801122323) (lf 126459138850916) (lf 46732801122323) (lf 46732801122323)) (lf 12685107355) (lf 51682885648406) (lf 8389615707)) (node (lf 55528088969221) (lf 106115691323553) (lf 1135028616763703500) (lf 3277077)) (node (lf 385069) (lf 57729796874311) (lf 486445941139456036) (lf 3162443))) (node (node (node (lf 79791760605864921497911300) (lf 136350717116456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 33538661834789) (lf 14027448465) (lf 61029808201775)) (node (lf 1237139) (lf 11658900736126696767532) (lf 136903762043081) (lf 68726792364093)) (node (lf 125906229436549) (lf 55531042086981) (lf 123710025162959) (lf 3260709)) (node (lf 11879686309) (lf 7969930299079227113608) (lf 495453140528414758) (lf 3244381)))) (node (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (lf 12819243183) (lf 6241755149) (lf 66527500738633)) (node (node (lf 2951623176328392572936) (lf 138551351017536) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12819308695) (lf 14698569875) (lf 130857723298000)) (node (lf 119859250946194) (lf 1432213954964701230) (lf 16846135515) (lf 69827176546398)) (node (lf 1035923583082487942) (lf 56630151028807) (lf 53332622934048) (lf 3162419))) (node (node (node (lf 1543577607) (lf 109960827043856) (lf 1543577607) (lf 1543577607)) (lf 11215908654132681342992) (lf 5302181903) (lf 15638241481)) (node (node (lf 3025491222364862709779) (lf 139652204838996) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106115288703145) (lf 121510330671253) (lf 1859795)) (node (lf 53330676293649) (lf 17114325167) (lf 12839492374438441861196) (lf 3318163)) (node (lf 128104984289447) (lf 127008023109831) (lf 194620404039779) (lf 3326271))) (node (node (node (lf 7305658333200028598407) (lf 1884262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7084346957107568115856) (lf 53331750412361) (lf 15906676909)) (node (node (lf 46732801122309) (lf 136354877866086) (lf 46732801122309) (lf 46732801122309)) (lf 12550824091) (lf 122610110881991) (lf 13946306041455445753914)) (node (lf 10773132750418941878276) (lf 7121298999747529801888) (lf 69825498701915) (lf 3227927)) (node (lf 1433773) (lf 468418346611163204) (lf 1062977070778040516) (lf 3293515))) (node (node (node (lf 110512261177481) (lf 109963242962996) (lf 110512261177481) (lf 110512261177481)) (lf 32988906012692) (lf 15101206729) (lf 16040911055)) (node (lf 14429642887) (lf 139100906021045) (lf 136904298930377) (lf 563017030879117372)) (node (lf 1026919682631049348) (lf 11953940565911115702276) (lf 15101321423) (lf 3211559)) (node (lf 12684992677) (lf 8560262142083443753096) (lf 131407277777063) (lf 3162463))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (lf 8707709976289488437388) (lf 1695949) (lf 1071984270166999206)) (node (node (lf 94567664820356) (lf 126455917625396) (lf 94567664820356) (lf 94567664820356)) (lf 101716973625493) (lf 5839167571) (lf 140203773452495)) (node (lf 2214780937) (lf 864795044787683500) (lf 1117015867454554312) (lf 139104127525053)) (node (lf 1324083581899038726) (lf 117111478853765) (lf 140202699579599) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 16040583343) (lf 15906480325) (lf 15638257893)) (node (node (lf 7674638247921714299016) (lf 125357748158536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 104465954128038) (lf 50583239802948) (lf 129757943038128)) (node (lf 14966513807) (lf 1581247) (lf 16846119067) (lf 140204511707326)) (node (lf 26940786647049) (lf 56630687948871) (lf 123709890961617) (lf 3326259))) (node (node (node (lf 4764917767) (lf 126453501706256) (lf 4764917767) (lf 4764917767)) (lf 12953460911) (lf 14027448519) (lf 16712016041)) (node (node (lf 10403111059) (lf 138552827412566) (lf 10403111059) (lf 10403111059)) (lf 4228358203) (lf 990910679573102740) (lf 16712007896)) (node (lf 123708011454609) (lf 35738221944865) (lf 123709890928845) (lf 3293449)) (node (lf 101716168319113) (lf 1035941177416278150) (lf 59930162520133) (lf 3260741))) (node (node (node (lf 40134925950983) (lf 105564391079976) (lf 40134925950983) (lf 40134925950983)) (lf 1378133375302656018) (lf 12396576851988690042896) (lf 139104127590573)) (node (node (lf 116558232961156) (lf 139654889193596) (lf 116558232961156) (lf 116558232961156)) (lf 68723839311931) (lf 999917878962077846) (lf 17114816699)) (node (lf 125905692598437) (lf 869298094524989600) (lf 69825364418639) (lf 3195163)) (node (lf 3288703013) (lf 119310502125765) (lf 1892455) (lf 3260753)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 1679437) (lf 1908841)) (node (node (lf 11745239183) (lf 109964048269376) (lf 11745239183) (lf 11745239183)) (lf 828761849185206420) (lf 5839151123) (lf 16040960233)) (node (lf 2147663880) (lf 1564735) (lf 8255152219) (lf 1139548160517701820)) (node (lf 127005338443943) (lf 125908377182341) (lf 9371954918371161194702) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 35737416622121) (lf 8707854109071898083468) (lf 16712016103)) (node (node (lf 1204243) (lf 139651399532616) (lf 1204243) (lf 1204243)) (lf 104465551376534) (lf 121510599237843) (lf 811091)) (node (lf 999903581619568782) (lf 17114341567) (lf 68725987057755) (lf 3162371)) (node (lf 468396903785332744) (lf 12027736550504854511622) (lf 8302034753247350751392) (lf 3277117))) (node (node (node (lf 11208302727) (lf 1474612) (lf 11208302727) (lf 11208302727)) (lf 11879686313) (lf 14966972615) (lf 68726792429645)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (lf 3959840795) (lf 47834326425623) (lf 136904768684216)) (node (lf 55528357437477) (lf 35738289045536) (lf 1008927827197329612) (lf 3178773)) (node (lf 8560118005452542083208) (lf 44535120453701) (lf 57731139018789) (lf 3227975))) (node (node (node (lf 2751602697) (lf 123156577386536) (lf 2751602697) (lf 2751602697)) (lf 1532083) (lf 114912858284177) (lf 1957999)) (node (lf 5838659603) (lf 68723839311917) (lf 136903762043093) (lf 68727732019293)) (node (lf 99517413499013) (lf 55531042054213) (lf 123710025195735) (lf 3178789)) (node (lf 7315234853) (lf 119311039013061) (lf 56631493189671) (lf 3277139)))) (node (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 6241755205) (lf 66527500755017)) (node (node (lf 927837190414786694) (lf 125357211287616) (lf 927837190414786694) (lf 927837190414786694)) (lf 12416606375) (lf 14295916691) (lf 15906709713)) (node (lf 155037179789339) (lf 11732696719620923932718) (lf 4501428942933745877018) (lf 69827243663423)) (node (lf 11745419399) (lf 1026937276964839556) (lf 53332689952801) (lf 3260721))) (node (node (node (lf 13221798021) (lf 92368640737296) (lf 13221798021) (lf 13221798021)) (lf 35737416605713) (lf 7449747535) (lf 136904835915945)) (node (node (lf 1812127763) (lf 126458065109076) (lf 1812127763) (lf 1812127763)) (lf 12953526441) (lf 121510599237829) (lf 2056419)) (node (lf 4362346513) (lf 1564847) (lf 68725987057741) (lf 3252619)) (node (lf 101716168335525) (lf 127008023060679) (lf 1013430876934635680) (lf 3211583))) (node (node (node (lf 11208417415) (lf 1753174) (lf 11208417415) (lf 11208417415)) (lf 12953460905) (lf 16040714383) (lf 1639378441399271468)) (node (node (lf 3556941829) (lf 136354743648356) (lf 3556941829) (lf 3556941829)) (lf 16845873339) (lf 47834259308566) (lf 8389615675)) (node (lf 29140078338053) (lf 106115557171377) (lf 1135030266232471756) (lf 3293461)) (node (lf 483373) (lf 44535120453641) (lf 468429893160960036) (lf 3195211))) (node (node (node (lf 110510650499207) (lf 138549740404776) (lf 110510650499207) (lf 110510650499207)) (lf 29140480991253) (lf 123709085556937) (lf 1648378493358686254)) (node (lf 14429642899) (lf 11658900734477227950124) (lf 123709622493385) (lf 68727664902236)) (node (lf 810742502202318980) (lf 55531042021381) (lf 140202833862871) (lf 3309861)) (node (lf 12685025453) (lf 8560226109437932765320) (lf 468430992672604198) (lf 3277149)))) (node (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 14027432133) (lf 66527500738601)) (node (node (lf 2951695233922430500872) (lf 139650862661696) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12416508055) (lf 981902380739747986) (lf 130857723297968)) (node (lf 10805797015) (lf 12953575611) (lf 14832853147) (lf 69827176546366)) (node (lf 1384489) (lf 43435608825863) (lf 53332622835744) (lf 3195187))) (node (node (node (lf 2617319431) (lf 116557896908816) (lf 2617319431) (lf 2617319431)) (lf 106114751783081) (lf 7449862223) (lf 15638241449)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 136902151184565) (lf 990910679573217476) (lf 1859763)) (node (lf 1297089473536073744) (lf 1581121) (lf 12839492372788973043788) (lf 3326211)) (node (lf 101716168335497) (lf 118211393151111) (lf 15504023779) (lf 3350935))) (node (node (node (lf 1122313) (lf 2031736) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 53331750412305) (lf 16980484301)) (node (node (lf 10182981059645083369476) (lf 138553901154406) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 16845856923) (lf 119311441649815) (lf 17114833147)) (node (lf 10773348923201055662084) (lf 869299194305118384) (lf 53332690001999) (lf 3277079)) (node (lf 1532077) (lf 468414498119122952) (lf 1062977070778040484) (lf 3342667))) (node (node (node (lf 900812293645844612) (lf 116560312827956) (lf 900812293645844612) (lf 900812293645844612)) (lf 29140413874196) (lf 123709085524113) (lf 16040911023)) (node (lf 1761431) (lf 106115557138605) (lf 1008925627905638600) (lf 68726725247036)) (node (lf 1368103) (lf 117111747322053) (lf 17114603743) (lf 3227943)) (node (lf 11611185293) (lf 647245) (lf 128108608413863) (lf 3211615))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 155655) (lf 155655)) (lf 1433647) (lf 1794253) (lf 1044962122311188646)) (node (node (lf 112161729937549) (lf 136351522422836) (lf 112161729937549) (lf 112161729937549)) (lf 103915996881045) (lf 6107603027) (lf 140203773452463)) (node (lf 2214764553) (lf 1135012671898730676) (lf 1794139) (lf 139105000063196)) (node (lf 1324114368224616454) (lf 125907571875973) (lf 14967038159) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (lf 16040452239) (lf 13758931085) (lf 136904835916005)) (node (node (lf 7674638256168252850316) (lf 126457259802696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 104465954128022) (lf 50583239802900) (lf 1007715)) (node (lf 855771900466610318) (lf 17114341567) (lf 9224371956933029675162) (lf 140204511576254)) (node (lf 57727649128485) (lf 56630687883271) (lf 123709890961569) (lf 3178813))) (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (lf 11879702673) (lf 14966989007) (lf 15638012073)) (node (node (lf 14161207443) (lf 139652339056726) (lf 14161207443) (lf 14161207443)) (lf 4094124083) (lf 1761367) (lf 16712007864)) (node (lf 123158188531856) (lf 292768064666468384) (lf 139103322218709) (lf 3326217)) (node (lf 6789194545579406164104) (lf 1035945575462789254) (lf 59930162520101) (lf 3293509))) (node (node (node (lf 1140924421) (lf 109962437656616) (lf 1140924421) (lf 1140924421)) (lf 1482931) (lf 12396644407632502292496) (lf 130307497500845)) (node (lf 116560313360530) (lf 68723570860085) (lf 999917328870719638) (lf 16846119099)) (node (lf 99517145063557) (lf 1613893) (lf 12913153249393756520526) (lf 3326235)) (node (lf 4094042157) (lf 110514274869385) (lf 61029942616135) (lf 3293521)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 5436448837) (lf 66527500755045)) (node (node (lf 13892722831) (lf 116561118134336) (lf 13892722831) (lf 13892722831)) (lf 846776247694688404) (lf 12470404365078758055954) (lf 16040960209)) (node (lf 2147647496) (lf 69823350956091) (lf 6376087635) (lf 139104060407996)) (node (lf 11342766215) (lf 1026937276964864197) (lf 1843297) (lf 3326251))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 26941189333009) (lf 1695823) (lf 15638257865)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (lf 12953526453) (lf 119311307530437) (lf 811059)) (node (lf 999903581619536014) (lf 1564859) (lf 68725718605909) (lf 3187075)) (node (lf 468400752277372936) (lf 118211393167559) (lf 1013431976714764448) (lf 3309885))) (node (node (node (lf 13355786375) (lf 1572928) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 16040714439) (lf 68726792429613)) (node (node (lf 3556941843) (lf 138553498501216) (lf 3556941843) (lf 3556941843)) (lf 4501284810151336230938) (lf 52232641372183) (lf 2056315)) (node (lf 29139809902597) (lf 35738154827808) (lf 1135030266232520916) (lf 3195157)) (node (lf 8560118009301034123400) (lf 57729259987013) (lf 59930162274341) (lf 3293511))) (node (node (node (lf 4899086345) (lf 125355600674856) (lf 4899086345) (lf 4899086345)) (lf 1466515) (lf 15101206735) (lf 69826438291535)) (node (lf 5838659591) (lf 68723570810925) (lf 123709622509769) (lf 68727732019261)) (node (lf 125906229502117) (lf 46734143692805) (lf 140202833862875) (lf 3195173)) (node (lf 7315365933) (lf 119311039013001) (lf 61029808136231) (lf 3178845)))) (node (node (node (node (lf 2483101701) (lf 3195245) (lf 2483101701) (lf 2483101701)) (lf 4058562945784431820814) (lf 7315497029) (lf 66527500754985)) (node (node (lf 44533509398541) (lf 126456722931776) (lf 44533509398541) (lf 44533509398541)) (lf 12416606359) (lf 14698602707) (lf 15906709681)) (node (lf 12550627475) (lf 1432213955031851066) (lf 14967087323) (lf 69827243532351)) (node (lf 15503581351) (lf 1630279) (lf 53332555735073) (lf 3309873))) (node (node (node (lf 7231862348606289805445) (lf 98965710602256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416572945) (lf 6375989319) (lf 128108608430249)) (node (node (lf 3422740499) (lf 136353669906516) (lf 3422740499) (lf 3422740499)) (lf 16711688377) (lf 121510599237781) (lf 2056403)) (node (lf 6509830161) (lf 17114325167) (lf 68725718556749) (lf 3260675)) (node (lf 92919941079177) (lf 118210990497927) (lf 1859683) (lf 3277119))) (node (node (node (lf 13355901063) (lf 1835104) (lf 13355901063) (lf 13355901063)) (lf 11879653521) (lf 8781650092566125265038) (lf 16980484325)) (node (node (lf 5704425477) (lf 138553766936676) (lf 5704425477) (lf 5704425477)) (lf 12819325083) (lf 51682885550102) (lf 8523833435)) (node (lf 55528894341157) (lf 106115557171361) (lf 1826911) (lf 3326229)) (node (lf 483375) (lf 44535120437257) (lf 486445941139210276) (lf 3244363))) (node (node (node (lf 110512261111943) (lf 139649252048936) (lf 110512261111943) (lf 110512261111943)) (lf 33538661720085) (lf 14027432137) (lf 1648386740299874350)) (node (lf 14429642899) (lf 106115557187765) (lf 136904298930389) (lf 68727664902204)) (node (lf 1026919682631073957) (lf 11953868503918762827780) (lf 15101321431) (lf 3326245)) (node (lf 11879686285) (lf 8560262138234951729288) (lf 495453140528185382) (lf 3293533)))) (node (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 14832771277) (lf 57731139051561)) (node (node (lf 97317584773261) (lf 116561655005256) (lf 97317584773261) (lf 97317584773261)) (lf 12819259559) (lf 1744981) (lf 1071986469257216176)) (node (lf 10805764239) (lf 12953575611) (lf 14967070931) (lf 69827176415294)) (node (lf 26940786663461) (lf 56630687899719) (lf 53332488618016) (lf 3227955))) (node (node (node (lf 4764803079) (lf 117657408552976) (lf 4764803079) (lf 4764803079)) (lf 97318524493969) (lf 6375989263) (lf 136904835899593)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (lf 136902151184553) (lf 990910679573217428) (lf 1728691)) (node (lf 12953329809) (lf 35738356260913) (lf 123709890978005) (lf 3350935)) (node (lf 128105521160359) (lf 127007486173319) (lf 15436906723) (lf 3178821))) (node (node (node (lf 1140924423) (lf 2064508) (lf 1140924423) (lf 1140924423)) (lf 3959857203) (lf 53331750395977) (lf 16980484269)) (node (node (lf 117110136283283) (lf 139653412798566) (lf 117110136283283) (lf 117110136283283)) (lf 9224227824150620029082) (lf 999917878962176198) (lf 16980599003)) (node (lf 10773348927599370608644) (lf 869299194305118368) (lf 69825498701911) (lf 3293463)) (node (lf 1532079) (lf 468418346611163144) (lf 1044961022799544484) (lf 3178833))) (node (node (node (lf 1207006484530044932) (lf 117659824472116) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 32988905898004) (lf 14027399313) (lf 17114718415)) (node (lf 14429642887) (lf 139101174472885) (lf 1117015867454570708) (lf 139105067180253)) (node (lf 25841275035655) (lf 125907840344261) (lf 140202699612375) (lf 3260711)) (node (lf 15906218149) (lf 745549) (lf 127008828350631) (lf 3244383))))) (node (node (node (node (node (lf 141838207991812) (lf 3195235) (lf 141838207991812) (lf 141838207991812)) (lf 3288719399) (lf 1794255) (lf 1071984270166769830)) (node (node (lf 112161729912964) (lf 138550545711156) (lf 112161729912964) (lf 112161729912964)) (lf 846777897163571364) (lf 5704933395) (lf 131407143362735)) (node (lf 2147663892) (lf 1135012671898730668) (lf 6376104027) (lf 139105000063164)) (node (lf 1324114368627269638) (lf 125908377247941) (lf 17114587351) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (lf 8781505959783715618958) (lf 15906611405) (lf 128108608659657)) (node (node (lf 7674638256168252850312) (lf 136352864600136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101167016493206) (lf 46734747664404) (lf 1007699)) (node (lf 999887088542466190) (lf 12953575599) (lf 1810525) (lf 140203706269886)) (node (lf 216195324652584968) (lf 12027664488512367419398) (lf 123709622460577) (lf 3195197))) (node (node (node (lf 9597689991) (lf 139647641436176) (lf 9597689991) (lf 9597689991)) (lf 106114751766697) (lf 16040730831) (lf 9150634525732254580904)) (node (node (lf 14161240211) (lf 125359358771296) (lf 14161240211) (lf 14161240211)) (lf 8254890043) (lf 52232641470535) (lf 16711876792)) (node (lf 1351717) (lf 35738289143856) (lf 139103322218701) (lf 3178765)) (node (lf 8560118009301034123428) (lf 1035945575865442438) (lf 55531981545509) (lf 3342661))) (node (node (node (lf 2751537157) (lf 116559507521576) (lf 2751537157) (lf 2751537157)) (lf 12550840499) (lf 123709085573321) (lf 139104127393965)) (node (lf 116560313360516) (lf 35738221977645) (lf 123709622509781) (lf 1144052860663316666)) (node (lf 125906229469349) (lf 46734412161093) (lf 12913288357932669026382) (lf 3211553)) (node (lf 7315267629) (lf 119311039013063) (lf 61029808365639) (lf 3342673)))) (node (node (node (node (lf 9798992004) (lf 3178857) (lf 9798992004) (lf 9798992004)) (lf 3154436111) (lf 6241787981) (lf 57731273498697)) (node (node (lf 11745222791) (lf 117660629778496) (lf 11745222791) (lf 11745222791)) (lf 846777897163456660) (lf 14430150867) (lf 16040960177)) (node (lf 155035032051730) (lf 69823350956079) (lf 8255168603) (lf 2089087)) (node (lf 15503532199) (lf 954875284611965060) (lf 53332690051153) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3342715) (lf 11074183301) (lf 11074183301)) (lf 35737416605737) (lf 5436465223) (lf 15638257833)) (node (node (lf 3422724115) (lf 123159530176596) (lf 3422724115) (lf 3422724115)) (lf 12416622761) (lf 119311307530389) (lf 679987)) (node (lf 999903581216882830) (lf 17114325179) (lf 53332555767885) (lf 3195139)) (node (lf 468400752277356552) (lf 127007486189767) (lf 1013431976714698912) (lf 3326269))) (node (node (node (lf 11208351879) (lf 1638472) (lf 11208351879) (lf 11208351879)) (lf 12953460909) (lf 13893165199) (lf 1639378441399468108)) (node (node (lf 5704425491) (lf 139653010145376) (lf 5704425491) (lf 5704425491)) (lf 12819341499) (lf 51682885648454) (lf 8523849851)) (node (lf 55528894308389) (lf 106115691421857) (lf 1135030266232520908) (lf 3227925)) (node (lf 8560118009301034107016) (lf 40136939708425) (lf 486445941139456068) (lf 3342663))) (node (node (node (lf 4899282953) (lf 126455112319016) (lf 4899282953) (lf 4899282953)) (lf 1482805) (lf 123709085573265) (lf 69826438291503)) (node (lf 1252047976952643590) (lf 11658630518499585720364) (lf 136904298930391) (lf 68727731888189)) (node (lf 125905692565637) (lf 55530236715013) (lf 15101321435) (lf 3227941)) (node (lf 3984766962290204639244) (lf 8560262142083443769540) (lf 495453140528414790) (lf 3195229)))) (node (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 7315628109) (lf 57731273269289)) (node (node (lf 44533509529617) (lf 136352327729216) (lf 44533509529617) (lf 44533509529617)) (lf 12819308711) (lf 14430134419) (lf 15906513073)) (node (lf 14698373275) (lf 1432213955031851054) (lf 14832853203) (lf 69826438225983)) (node (lf 15503515783) (lf 47834058006599) (lf 53332622934096) (lf 3326257))) (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (lf 11215841098488869093392) (lf 7449731143) (lf 16712016101)) (node (node (lf 5570224147) (lf 138552693194836) (lf 5570224147) (lf 5570224147)) (lf 16711622825) (lf 119311307415701) (lf 2056371)) (node (lf 6510092321) (lf 2089151) (lf 12839366271999406669900) (lf 3293443)) (node (lf 101716705222823) (lf 127007083520135) (lf 6913040483) (lf 3309887))) (node (node (node (lf 13356032135) (lf 1867876) (lf 13356032135) (lf 13356032135)) (lf 12953460881) (lf 1712209) (lf 15906676941)) (node (node (lf 5704687637) (lf 139653278580836) (lf 5704687637) (lf 5704687637)) (lf 16845889723) (lf 119311441748167) (lf 8523833403)) (node (lf 55528894275589) (lf 106115557105825) (lf 53332690034775) (lf 3162391)) (node (lf 163831125229612) (lf 57729796874249) (lf 130307497681061) (lf 3260747))) (node (node (node (lf 110512261111941) (lf 105565196386356) (lf 110512261111941) (lf 110512261111941)) (lf 32988906012708) (lf 15101206733) (lf 17114718439)) (node (lf 1237127) (lf 139101174472891) (lf 136903762026697) (lf 68727664771132)) (node (lf 1026915284316102788) (lf 11953940561512800755716) (lf 140202833862863) (lf 3162407)) (node (lf 15906250925) (lf 8560262142083443769480) (lf 131407277777095) (lf 3342685)))) (node (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (lf 11745419407) (lf 15906513101) (lf 66527500509225)) (node (node (lf 97317584773257) (lf 117661166649416) (lf 97317584773257) (lf 97317584773257)) (lf 12013854871) (lf 51132995624981) (lf 130857723101360)) (node (lf 14966595735) (lf 140200686117051) (lf 16846151899) (lf 69826371108926)) (node (lf 22542605918217) (lf 47833655336967) (lf 123710025212065) (lf 3277107))) (node (node (node (lf 1543626759) (lf 123154966773776) (lf 1543626759) (lf 1543626759)) (lf 11879702697) (lf 7449731087) (lf 128108474212521)) (node (node (lf 12013707411) (lf 126458199326806) (lf 12013707411) (lf 12013707411)) (lf 1116998273120764072) (lf 972894631594852500) (lf 137454121795762)) (node (lf 15100813457) (lf 35738356260897) (lf 139103322218715) (lf 3178761)) (node (lf 101716705222821) (lf 127008023044231) (lf 1876069) (lf 3195205))) (node (node (node (lf 2751537159) (lf 2080894) (lf 2751537159) (lf 2751537159)) (lf 3557187603) (lf 53331750395921) (lf 15906480301)) (node (node (lf 117110136283269) (lf 138555109113976) (lf 117110136283269) (lf 117110136283269)) (lf 1548349) (lf 999917878962176150) (lf 16980598971)) (node (lf 99517413531813) (lf 869299194305052832) (lf 69825498701903) (lf 3326231)) (node (lf 12483674284) (lf 468418346611146760) (lf 1062975421309026468) (lf 3211601))) (node (node (node (lf 95117487743109) (lf 123157382692916) (lf 95117487743109) (lf 95117487743109)) (lf 103916265447589) (lf 15101206673) (lf 17114718383)) (node (lf 2214780949) (lf 139101174472877) (lf 1117012018962530504) (lf 139105067180221)) (node (lf 56628003282983) (lf 112713432342661) (lf 14967070935) (lf 3309863)) (node (lf 12684992653) (lf 745551) (lf 131407143297191) (lf 3293535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x133a472c39d099d 0x41a473c3a30ab6 0x99415248e981ae 0x23b6367871c91d7) (w 0x128a477c48309a1 0x77a478c6f30d4e 0x1c7218fc31f0652 0x35c13c48f38d4e)) (q (w 0x23de2c184dc91eb 0x24a47cc39d09a9 0x1aec30148fb844a 0x1954018839091fb) (w 0x1b7438284bb097a 0x1b408548ff8922 0x15e42b784089203 0x241635784d09207))) (q (q (w 0x1c14483c6b50979 0x242e36d87049213 0x138a486c4830949 0x12fa487c571075a) (w 0x462488c0df0706 0x1df2489c26d04d6 0x242c444477d9046 0x19544404915910e)) (q (w 0x50444c4917910e 0xc9c0ef4919919a 0x16dc2f7431d863a 0x21e427b887a864f) (w 0x13dc446491b910a 0x1c2248ec8971116 0x50444b491f8db6 0x195448549219196)))) (q (q (q (w 0x226444d88931247 0x249e41687d2924b 0x77a494c2fd123d 0xcac392492b8672) (w 0x24be19b82a8925b 0xa92498c6ab0ba5 0x18fc4494933866e 0x176249ac8631116)) (q (w 0x226a49bc3810caa 0xecc27049399266 0x24f62ba84de9277 0x133c49fc6a70e31) (w 0x250e1bd84ba9283 0x24ca4a2c6db0e0d 0xed4271494784ca 0x252e30688c69293))) (q (q (w 0x1fec3b1c82d0ec5 0x253e32086ca929b 0x77a4a8c15f03bd 0xdec2614953848e) (w 0x255e129836292ab 0x1d724acc6550e19 0x1adc38347398e72 0x1e2c40087d88ebb)) (q (w 0x77a4adc1d70802 0xbdc17f895d8cfe 0x374134828892bf 0x258e06e800e92c3) (w 0x10e621c843f1281 0x3a21fc25306b5 0x19fc34d4941876a 0x259e18582a492cb))))) (q (q (q (q (w 0x1e324b4c2fd0e11 0xaa23c6c1d70e7a 0x174a4b5c323031a 0x1b7c0ef496d8d5a) (w 0x1d66414875892df 0x77a3afc73d0ebd 0x196c386497183e2 0xed61da84e092e7)) (q (w 0x77a4bac1890551 0x1924386432f865e 0x25e624184a692ef 0x1a624bdc6d50e39) (w 0x1b74292497d8caa 0x26062a385a892ff 0x129a4c1c6550d35 0x1e2c0eb49858d5e))) (q (q (w 0x261e22686888f17 0x262632e824b0d45 0x7324c5c8f309a1 0x9f24c6c64504a6) (w 0x37c4b1498f829e 0x264e28c86be9323 0x265611481310699 0x265e22b805b07f1)) (q (w 0xba44ccc6cf0ded 0x26761c085dc9337 0x9f24cfc6e50d7d 0x11d41fc49a18196) (w 0x1aa437b49a386f6 0x269e15886c8934b 0x133a4d4c6af04f1 0x2ec00749ab8aba)))) (q (q (q (w 0x1004493881e935b 0x166a4d8c673135f 0x1b6c39049b38272 0x26de10b86a0936b) (w 0x1e1c4dcc8290e61 0xc040ef49bb800e 0x26e43ea49bd85f2 0x1bd24dcc401000e)) (q (w 0xb5c37349bf8c92 0x270613686bf054a 0x1ca24e1c2db0dcd 0x20a43ea49c58d6e) (w 0x272635285d0938f 0x128a4e5c2650515 0x120c4d549cd86d6 0x274633085d8939f))) (q (q (w 0x1cea4e9c14f0ba5 0x9a4064473b8e7a 0x1d1c41587d08e7b 0x12a24eac07d0802) (w 0x192437949d78196 0x276e35585ce93b3 0x7e40ef49dd8946 0x23ac1458289065a)) (q (w 0x9ac35f49df84ca 0x128c1b285d893c3 0x27960a781a893c7 0x1afa4f3c26b03bd) (w 0x162c28e89e98dba 0x27ae22b86a08b17 0x1bda4f6c2290699 0x18742e949ef85d2)))))) (q (q (q (q (q (w 0xf9c35049f1829e 0x27d609b859893e7 0x27de449836b1115 0x12924fcc6570bb1) (w 0xb7c1af49fb81ae 0x110c32f840893fb 0x1a624ffc6a10d36 0x136427d83e70cbe)) (q (w 0x1b8c20486c303be 0x1c9c391844b0dc2 0x280624e858d052e 0x280e35081f70d31) (w 0x17ec0ca8a010d89 0x13643904a018bfe 0x1c9c26c86c2940b 0x281e27586c289b3))) (q (q (w 0x282634c8a030cd1 0x1a62505c9ff03bd 0x1b0c50581f707ce 0x160437183c103be) (w 0x283639387230896 0x65450682970d89 0x17fc2fd8057098a 0x284614b84d8941f)) (q (w 0x85c509c6e303bd 0x112c3508a030e42 0x22b427b83c10886 0x283c36286c31422) (w 0x17fc2fd80571402 0x283e174834c9403 0xac4447887d026e 0x110c3508229056a)))) (q (q (q (w 0x15c45684f70782 0x28462fd86c30bfe 0x1afa50ac9ed0d41 0x4bc26784811386) (w 0xf241e084070896 0x28524e1c6e9072a 0x28562ff85fb0886 0x28541e089ed13e5)) (q (w 0x15c360891b05d2 0x270a48dc5ff0bf6 0x246c1e483c1089e 0xa4c158884d026e) (w 0x15c2ae82970536 0x1b0c50882b50bfa 0x214248dc85f0bf6 0x246e2fd891b140e))) (q (q (w 0x246a4e1c57f09bd 0x3a4085491b9402 0x27ce30e81aa93db 0x246e48d85fb0d89) (w 0x1bca508c4570b39 0x27642ed4a158d9e 0x285e35384a493b3 0x1cc63998731000d)) (q (w 0x51c0a789d911ad 0x286635784a48e67 0x1ccc13d4a1b81ae 0x21d450b80d71436) (w 0x63c29885fd0bf6 0x1cce48d80d71402 0x213250dc36b0951 0x28762fd86c5056a))))) (q (q (q (q (w 0x287e10e821706b5 0x2872510c36b109d 0x14c436786f705d2 0x9ea399c91b0e66) (w 0x85c1af4a199432 0xc8c1524a1d843a 0x289615a86c49447 0x432064c5230191)) (q (w 0x18741ed4523826e 0x28a61588880944f 0x289a515c2b110c1 0xdac5158a2780de) (w 0x76c3734a299452 0xe3c35f8173080a 0x176401982930562 0x1b3c37986490bb6))) (q (q (w 0xac444446e78dd2 0x14c424e86e71457 0x163436184fb09ae 0x28a41e4849d0bfa) (w 0x280448d818f0e66 0xf6a373c3950bf6 0x1bc30e8a2986d6 0x17ec37386c4945b)) (q (w 0xecc4e7887c8dcf 0x1b14158839510f2 0x17ec48d87330dce 0x280439986c51456) (w 0x1ac08546e78bf6 0x21f620d838e8e67 0x102448dc495133d 0x196432b81df1403)))) (q (q (q (w 0x28be01981729457 0x28c643c836b1101 0x41a519c78d104d 0x10543794a3581d2) (w 0x28e6037884e946f 0x65451dc9e70549 0x28f414e8a2a947b 0x270214ec659032a)) (q (w 0xcc007838f080a 0xa7614e85d90bb6 0x6b24e0c265050d 0xb5c35f4a2b80de) (w 0x6540ef8a3d04d6 0x29060c581de947f 0x75a521c30b0e35 0xac44e549bb9376))) (q (q (w 0x291e3548278948b 0x27be4f782e901ae 0x1bca3c3c78703ad 0x1bca524c4a50d4e) (w 0x1a942e74a4b8d52 0x293e03783da949b 0x1002528c1310219 0xbd40ef47d58faa)) (q (w 0x294e35386f685eb 0x28143614a558946 0x1b7c4f04a058db6 0x1a84501821703be) (w 0x217c502885c94af 0x176a502c5ff0bf6 0x261413d4a598caa 0x2976017828894b7))))))) (q (q (q (q (q (q (w 0x9ea52fc1f90511 0x35c4254a6181ae 0x299612d828c94c7 0x20ca533c2b11381) (w 0x23aa534c06f00da 0x198c2ed4a6b8562 0x29be1b284a694db 0x10744ff81f30e19)) (q (w 0x10240ef866714ae 0x199e35f86dd0dbe 0x17fc2fd86c50526 0x27fe0ca83b90bfa) (w 0x17ec4ff84d70d85 0x29c609b884c93ff 0x128a539c6a90e39 0x1cac0034a758a5e))) (q (q (w 0x35c086472b8e5a 0x1bc15888870e5b 0xa7451688d494ef 0x29dc36484db09ae) (w 0xe5409b818f10e6 0x12742fe85fb00ae 0x22a4502870f0772 0x17ec512429d8766)) (q (w 0x1b9c4ff829d1132 0x27fe06b890c853b 0x1ca2502c0e909a9 0x16043944a77866e) (w 0x15542cc4a798dc2 0x1b9e373885c94f7 0x41a53ec26b05b9 0x1b6c3914a7f8196)))) (q (q (q (w 0xd404e81289503 0x148424c800f01ca 0x195452b840902ea 0x280c34c82590cb6) (w 0xa4c540858b0d42 0x63c0ca82b1052e 0x17f42ff805701d2 0xf8c1f483e70d8a)) (q (w 0x1b9c36184fb075e 0x163424e829d0bf6 0x298c083409d8676 0x134a0bac6c50562) (w 0x2740ba458b8906 0x223a04ec1370bf6 0xa5c5404175856a 0x2a0e3628a251136))) (q (q (w 0x2a0c36289cf02e9 0x2741ca85fb0bfe 0xf0204ec29d0dce 0xc0a14ec8ad09ee) (w 0x1c2438282d10402 0x2a1635f84ab1507 0x84c339830d1465 0x4ba519c7190e3a)) (q (w 0x2a1652b86b5150a 0x112c14b82930536 0x13ec1e0844f0886 0x2a1e02b84c50b1a) (w 0x22e452b84811355 0xe5454384f707ce 0xac4361809d0bfa 0x17ec36282971502))))) (q (q (q (q (w 0x112c5424a578bfe 0x22b2542c44f0886 0x199a543c3b309ee 0x163427d83b909ae) (w 0xa4c2fe85ff0bf6 0x13ac542829c89af 0xa6c14b829309ae 0x65452b8a870562)) (q (w 0x2742fe85ff00ae 0x2762fd86c50d86 0x27214ec14f13e5 0x2762fd86c5056a) (w 0x177226bc05b0215 0x1bc08546678716 0x295e2ae859893e7 0x26fa542c0d30219))) (q (q (w 0x155426f49bf85d2 0x2a264d28278950f 0x26aa3b0c82b0ec1 0x11842cd4a8b8d5e) (w 0x26ce23089b2951b 0x2124547c06f0219 0x2a4e4c788569523 0x1a7254ac0bd025d)) (q (w 0x1bc14e4a978452 0x21a42ae88749533 0x124c13686be9537 0x2a7e24489aa953b) (w 0x218a550c3310e51 0x2743734aa3831e 0x2f605e8126813b 0x137a373c5310ded)))) (q (q (q (w 0xb6435f4aa5891e 0x249c3fd42d985b6 0x249e2b482db8802 0x24a550c6e31541) (w 0xbec17a4093843e 0x2a9e0fc830685eb 0xc1618281db0611 0xc2629381310b5d)) (q (w 0x65414b84d91419 0x1b142ff85fb00ae 0xac436244d98bf6 0x2aa606b827c941b) (w 0x51c13e4aab829e 0xba453785dd155b 0x226c34c865511c6 0x28b446b88b901ae))) (q (q (w 0x22e445584830886 0x13d427c88c50782 0x1b1415a86c309de 0x63c43a8a0d1112) (w 0x15c1ca84d9119e 0x2742ff85fd0bf6 0x17ee2ba85aa89b3 0x12fa2fec3650985)) (q (w 0x1ab42e84a2d891e 0x1a6a557c27b14df 0x1b22558c6a1083e 0x1aac2f74ab389d6) (w 0x18dc3624ab589a6 0x2ae627786c6956f 0x1c1c35b81f1050d 0x90c1b04abb83ee)))))) (q (q (q (q (q (w 0x2afe04580a6957b 0x2b06127868b0405 0x1b12561c4f50d8d 0x16ec3024ac58c56) (w 0x299a564c625158f 0x137252ec26514ba 0x1382565c4950ad6 0x129a566c0f5092e)) (q (w 0x1a8a567c36b1262 0x1c922fcc69f0bf2 0x20e2568c3250ae6 0x1c92569c06f00d6) (w 0x93c1b14ad58af6 0x1efe41687be95af 0x3a449c4ad98fbe 0x99c0bb82869273))) (q (q (w 0x15c1534adb83b6 0x19bc4ad4add80aa 0x1aac2f94adf8cda 0x2b8e27c894e95c3) (w 0xf12572c5bb0c05 0x462573c4ef09f2 0x90c17a4ae98a36 0x2b5e17d8ad695d7)) (q (w 0x2bb62a384730b65 0xd8c577c24f0639 0x28c42534af186ba 0x16c2579c3c90906) (w 0x15c42d84af588da 0x190444e4af788da 0x19ac1ca860895f3 0x5ec07482a695f7)))) (q (q (q (w 0xa241678aa695fb 0x85c1b04aa78516 0xd8c126831c95ff 0x22c1134b0186ba) (w 0x2c160ca82a29607 0xa8a583c3950be5 0x139c5524b09864a 0x2c2e1b285d2954b)) (q (w 0x2292586c66b0c01 0x1c1a587c61f0c2a 0xe742694b118caa 0x25c610c89709627) (w 0xd8c144828f04ce 0x2c5e3598722962b 0xc7c55e4b198c12 0x2c7635d82869637))) (q (q (w 0xa2a58fc6770e41 0x1cec0034b218d76 0x16ec31186048e77 0xc8457f82a29647) (w 0x2c960cb82a695ff 0xd8c1b0832105e9 0xcbe19a832e964f 0xa2a594c1dd060d)) (q (w 0x8841514b2b82e2 0x1b6c19a8723165b 0x23ac10e82a6965f 0x1b7c0ef821d84ca) (w 0x2cce2db85f09663 0x137a52fca5f0515 0xb4c35f4b358ae6 0x2ce619788ea966f))))) (q (q (q (q (w 0x17ca054c47f0151 0x2cf61ce8b3b8b6e 0x23aa4efc21d13bd 0x23422a4b3f864a) (w 0x99459789bc9683 0x2d0e5098722965f 0xfda5a2c38102ed 0xd825a3c4790c5a)) (q (w 0x162a5a4c141063a 0x240714b4b873a 0x14c1514b4d801a 0x2d462a284bc969f) (w 0xbdc0ef83211579 0xdf42ec4abd85fe 0xbdc0ef4b538cae 0xe545864b5585fe))) (q (q (w 0x2d5e2dd8600961b 0x1c6a5acc3230551 0x19fc5094b5b8d9e 0x1f025aec7270e4a) (w 0x271e1bb8401138e 0x2bc2495c92b16b9 0x177a593cb2715d6 0x2d863828b5f8d66)) (q (w 0x284c0ef83310e49 0xbf458a835c8663 0x23ee22988fa962b 0x243a049c04f0125) (w 0xab459f490f89da 0x25ae07b896a967f 0x2cf252ec2b114b9 0xc0455d4b3d8c1e)))) (q (q (q (w 0x10e62b184389577 0x1a39bc737000d 0x1cd4003472f8e5e 0x1cd63c181d6800f) (w 0x75a3c1c78503ad 0x1e7413141d78f12 0x1e263cf82628f0b 0x98a3cdc79b04c5)) (q (w 0x1e64131479d8f42 0x98e3d182628f33 0x10023cfc7d10801 0x1f5c20047a18fa6) (w 0x1f463ec84008f47 0x1232200c7db0801 0x1fa424647d38fd6 0x1f5e40485b8891b))) (q (q (w 0x16e23ecc80d0b71 0x202c2dc47db900e 0x16e640285b88fd3 0x1ec236cc82f0db1) (w 0x20ac3ab47b19056 0x1dde41587768eaf 0x20723f5c82b0ff1 0x20ac39a47f99056)) (q (w 0x1e6641587988e6b 0x12323cfc82b0f3d 0x20ac2dc448d9056 0x1d36416874c8b73) (w 0x1e9a3b6c82d0ed9 0x20b43f747a7905a 0x201641688148fdf 0x1e0a397c82d0e5d)))))))) (q (q (q (q (q (q (q (w 0x20b43cd4783905a 0x1e8641687a08f37 0x1d3a3edc82d0fb5 0x20a43b7474f9052) (w 0x1dee414877a8edf 0x1f2a3e0c8290f81 0x20a43c247cb9052 0x1f5e41487d68f0b)) (q (w 0x1f0a3b8c8230ee1 0x208c3a447c39046 0x1e4e41187928e93 0x1a3f1c8230fc5) (w 0x208c0eb40079046 0x1e8e41187a283af 0x1d4a3a1c8010e85 0x20043e247539002))) (q (q (w 0x1f3640087cc8f8b 0x1fd23f2c8010fc9 0x20043ff47f59002 0x1cde40087368fff) (w 0x1ee23e8c8010fa1 0x1eec3ba47b98f76 0x1d963dd87648eeb 0x1d123c0c7bb0f01)) (q (w 0x1eec3aa47458f76 0x1ebe3dd87ae8eab 0x1e5a3b4c7bb0ed1 0x1eec13147978f76) (w 0x1eee159896a84c7 0x23fa400ca3d0551 0x1ab413d4807880a 0x202e0a78aae9013)))) (q (q (q (w 0x1752406c67d0811 0x25b413b4815829e 0x15dc204481d829e 0x124c1c1800e9047) (w 0x20a62a284bd0986 0x228a415c2e910b9 0x26ea416c61f0c36 0x534417c25f04ba)) (q (w 0xfe247fc27d04f2 0x25ae23c86390702 0xc0a51ec18f0c09 0x1c1435186df0496) (w 0x2abe31d86550e1a 0x1c22411c56d1045 0xc1c1444b638402 0x2d9635b86e314be))) (q (q (w 0x2d9e0b382690515 0x256a5b4c32f0549 0x174c0f38b6b882a 0xe744414b6d8ba2) (w 0x19dc34d4b6f90f2 0x2dce1cf873096e3 0x2dd626884d50916 0x9945bbc1650515)) (q (w 0x22ac30c88d696f3 0x2df623685a896f7 0x2dfe43c86191101 0x2e0646a86191151) (w 0x16ec33b818f0c05 0xc841b04b838c76 0x2c045aa8241170b 0x2e261b284c0970f))))) (q (q (q (q (w 0x18245c5c66b0e35 0xa1a5c6c6b30d9a 0x2b6c1338b8f805e 0x2aec10c81df15b7) (w 0x2c5658a836306ba 0x1bca5c8c7bd06e9 0x26e25c9c5d10d4a 0x174a5cac487090a)) (q (w 0x32c355828f028e 0x9e25cbc4a90946 0x7dc4b74b99930a 0x26ea0fbc70d0e12) (w 0x1c924b7c17f0302 0xbf458a4b9b8db6 0xbc0fe8176962b 0x1c2435b82870512))) (q (q (w 0x5ec0d44b9d8e1a 0x2b6c1444b9f828e 0x9040ef4adb84ce 0x15644bd424d849a) (w 0x2e8638986b092f7 0x166a059c0b30221 0x4f44204ba38e2e 0x2e9e003875a974b)) (q (w 0x2eae0208ba981de 0x42c0d680d5019e 0x3ec5114bad821a 0x2ec613282ad175f) (w 0x129a5d9c5c30d61 0x4c451a4bb58196 0x2ee629484a2976f 0x2eee29485590b31)))) (q (q (q (w 0x25da5dec5871735 0x75418b4bbf8a4e 0x171c3584315862a 0x2f0615689c0862f) (w 0x10225e1c5270b31 0x51c1464bc58afa 0x1c225e3c2650196 0x75c3d54bc98dbe)) (q (w 0x2e6a5e6c2f31797 0x2f462c38bcf8656 0x21a5e9c0070ea1 0x5441ba4bd5884a) (w 0x2f325ebc5cf0ba2 0xeb447b4bd983da 0x250e2a4894291ef 0x16145edc57f0811))) (q (q (w 0x1bc1b583de97bb 0x4c41af8a7097bf 0x2f8e29384a497c3 0x29c442f832b17c1) (w 0x2f96195835e97c3 0x2f9e3dc86d70621 0xa925f4c2ad06b1 0x2ec45384beb855a)) (q (w 0x2fa61918be897db 0x19c06a83730041 0xecc42c402182a2 0x3f40074bef909e) (w 0x252607c894897e3 0xbba5f9c5310b39 0x2fde39a8bf58f4a 0xc9c46d4bf9858e)))))) (q (q (q (q (q (w 0x1bca5fdc3950766 0x12f25fcc6fb17f2 0x1b444934bfd89d2 0x1c6a5ffc9990dee) (w 0x1f44493878b0586 0xed607c83b49803 0x6bc2ea806706e9 0x301636986f69807)) (q (w 0x1c6a5f8c0f317e1 0x1c7a603c2090416 0x2e2a604c2090416 0x1a7c5f0830b0d9a) (w 0xbf423e835f0e0e 0x4c409a8a711062 0x1caa5c5c6490452 0x173408581ab0082))) (q (q (w 0x128c03580d5019e 0x1f942428463094a 0x194c40988190f3e 0x16742cc84110862) (w 0x302c5c5885c9817 0x1a7a5c5c3c903ce 0x432606c71b0cd6 0x1e843ef4c0f8196)) (q (w 0x304e132828c9823 0x17c08580410355 0x305e6088462982b 0x305c60cc2351099) (w 0x307619b8b9a9837 0x306c5dd8c1f90be 0x16642aa84311762 0xdc41e48bed0b3a)))) (q (q (q (w 0x2e2e42e8b8b13ba 0x8e432988050f21 0x302460dc1e70822 0xdac5ef89dd0b26) (w 0x8a417e884f17c2 0x2f865388135026e 0x4dc5f08bb11131 0x1e7c409865297c3)) (q (w 0x308e0f384111843 0x308c60584851399 0x16742cc843103ce 0x302c51089dc9817) (w 0x6aa5c5cb8b17c2 0x79c6104be180ce 0x309633987189817 0x78c5b686a50b6e))) (q (q (w 0x1e4440f823903a6 0x1cd43c74c278f42 0xecc26e4c298472 0x30b60f386529857) (w 0x741ba873b0f8d 0x9941568288985f 0x123c27484de9863 0x6541998b029867)) (q (w 0x22cc0ef8b038cf6 0xc0417c8c331076 0x42c06580e91826 0x16dc0a381a3021a) (w 0x103420885cf0baa 0x30d61e48229182e 0x42c44680e91865 0x156461a806b046a))))) (q (q (q (q (w 0x22e261ac4310aaa 0x155407d8c33183a 0x30e600e810c986f 0x2e2c5d88c35186d) (w 0x30d65f685990b3a 0x2996358814714c9 0x229436e83b90811 0x13942da85b70d7e)) (q (w 0x102c20682650b9e 0x305c611848f01f6 0x1d7c2004c37913a 0x8e23afcc1501de) (w 0x1e7c0ef878f040a 0x30f60ca89bc9877 0x8ac1a4830d12b5 0xb7c18082f91876))) (q (q (w 0x1d7c0a381e31826 0x43408580cb015a 0x155461b806f08ba 0x222a61bc5590862) (w 0x30fe11a8c3b88c2 0x99435f86770b79 0x310624786db136a 0x289a621c89d1156)) (q (w 0x3bc60a80430b9a 0x79c32988130eae 0x1bc085810d015a 0x2234620889a988b) (w 0x3bc1b78ba69883 0x4340568c150baa 0x1e1a5d3c06f0216 0x2372623c2c90f0a)))) (q (q (q (w 0x8844de4c3d987a 0x10c18b8a269893 0xb7c1a48c471752 0x2e9c0a381511826) (w 0x8bc493850d0a1e 0x2b46228c410456 0x1174086810b0196 0x15541378c4300de)) (q (w 0x2ec461f8c370862 0x16742cc8b8b186a 0x19cc38d4c3597da 0x207c18686d7186f) (w 0x1e844ad819d0be6 0x289c22e8ba70b8e 0x139461983951152 0x8ac611848f01f6))) (q (q (w 0x15645d88899045e 0x308e45b84310aaa 0xc941ad82fb16b9 0x31061148c3f855a) (w 0x13a4619891117e1 0x311c3584c43891e 0x171c60982df0692 0x14342878ba7028e)) (q (w 0x13941ca8a27124e 0x311406580ad01d2 0x1bc22e810d0216 0x10c41378c431152) (w 0x2264117822b091e 0x308c2aa88e31882 0x16742cc8c35116e 0x10025c5cb8b17da))))))) (q (q (q (q (q (q (w 0x79432582390f2e 0x15642af86f3180e 0x1ac2611c6cf1332 0xb8c4ad4c35858a) (w 0x26640f28c071846 0x192c2ac859d0862 0x19ca611c6cf0de6 0x10c60085c50be6)) (q (w 0x33c0778c150082 0x308c035810d0216 0x1d6c4cc81e5180e 0x15643e888250f46) (w 0x10c436786f30c96 0x406d4c018b3a 0x1d2c3ad8c4181de 0x42c056879f0f46))) (q (q (w 0x9bc611806b021a 0x192c2ac859d0862 0x1d6e60086cf0de6 0x19cc600c5b70d61) (w 0x12144e684629847 0x1f9437985690c96 0x1e3c3ca86d30fd6 0x310e21882391852)) (q (w 0x1934622c1e50df5 0xdac3f184629897 0x121417784a30f56 0x1674218892717fe) (w 0x192c1b889dc989b 0x310c0ea8c4c989f 0x310e627859d1896 0x1e2c1b587e508c5)))) (q (q (q (w 0x2ffc24282e30946 0x3012626c431124e 0x31342ce4c5185c6 0x313c6258c430456) (w 0x173460a8ba89887 0x249c5fc84850946 0x4340858021019e 0x1ac11a8095045a)) (q (w 0x10c46258c4f1886 0x2b462040218b3a 0x118c037810d0216 0x1f94379864b012b) (w 0x1e54369874d0eae 0x8e461487910f1e 0x2fe62ce84311896 0x118c3ef879b0d61))) (q (q (w 0x17145d48043144e 0x6ac05681510b9a 0x310e137810d0216 0x118c3ef87a705dd) (w 0x14343798c4300de 0x9bc4938bff0da2 0x4f45f247a78862 0x1e9e3d3859c97cb)) (q (w 0x192c2068a4d0de5 0x75410387a69887 0x310c625826f17f2 0x1e523d3cbed0b3a) (w 0x1f9404a4bf98f8a 0x10c43c587530e72 0x256628859d1886 0x2523a9cad908c5))))) (q (q (q (q (w 0x312c13787a70456 0x1714358409597da 0x2b665e980da8f4f 0x2f4e4288c33109d) (w 0x118408580e90aaa 0x1d6c010809500d6 0x2e2c1378bed0b3a 0x2562c3889a8043)) (q (w 0x860108bed0b31 0x3ba3adc0430be5 0x81c5994b8b80be 0x3540864c4b8416) (w 0x16dc2e84c4d80ce 0x12a41b88b9498a7 0xbd41474c55894a 0x10ec2f74c57855a))) (q (q (w 0x30e262dc43518b3 0x2b439d4c3980ce 0x68c0a8810d0216 0x317e17e885c98bb) (w 0x1d6a630c2fd1861 0x161c392475b8082 0x226c631c6db066e 0x10341ba4c659132)) (q (w 0x31a62c388e298cf 0x237431683b30c09 0x19dc3504c6b9156 0x31be2db85ce98db) (w 0x31c60c3806f0355 0x206c3958c5d17c1 0x26f41464be19026 0x315e1328c571132)))) (q (q (q (w 0x317615682fd1381 0x315e08680cb18ad 0x31ce1ff83fd08c5 0x1d343d0852f01b5) (w 0x81405682390f22 0x54462b810b021a 0x9bc0a381e30346 0x74c20b8c2098eb)) (q (w 0x175263bcb6d0ba2 0x14ea63cc413082e 0x1cc43f98c7b819e 0x1c6a63ec7d50f46) (w 0x19cc0e98c7f8622 0x1e5c4128c070472 0x10043e886a50f6a 0x302c62985d10f46))) (q (q (w 0x141c2c88c7518f2 0x10644ea4c758abe 0x5445d4803f0132 0x31e43af4419815a) (w 0x42c08680ad0832 0x157c63a806b0462 0x8c62c8858f0a0e 0x127c28480b10919)) (q (w 0x127e07d82aa8833 0x1c6462384331845 0x2b43fc84190e3a 0x42c086878f0dae) (w 0x78c0d182391852 0x319a3afcc0904de 0x14a43df878118e2 0x19cc613881f104e)))))) (q (q (q (q (q (w 0x1a9461c87190866 0x305462985d10baa 0x103c6048c1b0ebe 0x123c5fe475f8b36) (w 0x8741568c1893ab 0x1ac08580e918ae 0x1c743528c7697fb 0x5ec155830b12f6)) (q (w 0x3a45fe81470356 0x1d7c035845b0216 0x8c46048bed0b36 0x173a118c02104ca) (w 0xc723afcbd70942 0x1adc3844bd78cba 0x302a60cc28d17fb 0x1d4406d4c1b882e))) (q (q (w 0xc344ad81d70a5e 0x2b460982df0692 0x544085810d0196 0x4dc13781470346) (w 0x157c283822f0456 0xc3440f8c369847 0x314c352895b0f42 0x308c613cc790ba2)) (q (w 0x84283855f1836 0x308e118822f0456 0x30b461bc78d1035 0x31c629480da98af) (w 0x10cc3af86a50e31 0x1f1c638895b08b2 0x315c0eb878d0ea2 0x304c16f8349061a)))) (q (q (q (w 0x42c08680cb015a 0x9bc0a381a302a2 0x166c207822f0456 0xc344bd475f826e) (w 0x28ca63acc571836 0x31d42e88c530d4a 0x1a9462b85d098eb 0x10cc38f8719061a)) (q (w 0x166c3af840f18ea 0x8ac09b80211846 0x1c72118c231045e 0x249a3afc30d0dae) (w 0x317c1474c238a0e 0x2ec46324c75855a 0x320620b85ce98ef 0x31a4641c6770e4d))) (q (q (w 0x14ea642c8e311b6 0x12841ba87c10fe2 0x31de1188c768fe3 0x18b4643c3b30c01) (w 0x16dc3ad4c898cee 0x238c19b8c849917 0x1d3463887a0990b 0x13023a6c4630fbe)) (q (w 0x31245404c71891e 0xd2418582ab187a 0x32141328c1905be 0x149c0748ba91916) (w 0x2b40658151028e 0x4dc0d1810b021a 0x323663b82310042 0x1752611cc791845))))) (q (q (q (q (w 0x1efc4028375185a 0x1d3423180cf0fbe 0x41c63c8c230b36 0x1d36085806700de) (w 0x20645f087f518f5 0xffc3f885d5185a 0x1bc03381a10e9a 0x31e460a810b020e)) (q (w 0x319c29487a08e9b 0x1efc4028c2d0baa 0x1efe63c84630fbe 0x30b43f8cc53030d) (w 0x1cec397881b0ef2 0x2f860d5810d015a 0x1efe61187bf0b35 0x18b41d9847d07e5))) (q (q (w 0x308e45588dd108e 0x1acc36d8c3d18d5 0xd2261ec70d0e0a 0x1c241858c6b85be) (w 0xd9461186db1736 0x321461e86490baa 0x149c2aa84351676 0x2a0462482aa98f7)) (q (w 0x1c2416f83490616 0x17541b28c230db6 0x9946428c3d0c92 0x31ec2cd842f1676) (w 0x16c03781a10f7e 0x31e460a852717c2 0x8d4115874d01d2 0x61a0d0c26f026e)))) (q (q (q (w 0x30b42db88130eee 0x30e40d585d50ba6 0x305463c81a100ce 0x4dc1188021191a) (w 0x4220d0cc770456 0x1ac42468419016e 0xb2416186f50b8a 0x8e4476878f1852)) (q (w 0x14ac29881350b22 0x8c60f186cf180e 0x2642c7845b1849 0x1d243c9807d0472) (w 0x322c3a587510ff2 0x2b456c80db007e 0x544118810b021a 0x14cc29881e30346))) (q (q (w 0xf72118c6cf180e 0x1ce4077474d80de 0x174c2db81870efe 0x2b456c8c390f7f) (w 0x301c0d5810b021a 0x1c623fccc150d9e 0x2f862af859b0866 0x309632681e50de9)) (q (w 0x1e3c11c806b0ff1 0x8c45f68be10f3e 0x14ac299853104de 0x8c63678c25180e) (w 0x2b406d879f0e95 0x68c0a8810b021a 0x1fe618683488f1f 0x1e3c613895b0de2))))))))) (q (q (q (q (q (q (q (q (w 0x9bc118813717c2 0x301c29585330a62 0x1e7a118c6cf184a 0x1e9a04cc09908b6) (w 0x293437a478f8dd6 0x29361328bea8f4f 0x2fae1ba878f0f4d 0x2fac613c45907b9)) (q (w 0x7543cf879905de 0x1ea403e80990472 0x12343e187490f26 0x1d443a78043007e) (w 0x2b406d8ad90e96 0x9bc5f6810b021a 0x78c298852b0a66 0x1e3a01fc1510346))) (q (q (w 0xb8c1a487a70592 0x14c429983750e6a 0xf7422c879e8133 0x10c24687c30132) (w 0x36c56c874b0ea2 0x8ac085810d015a 0x68c0a8803f026e 0x14ac299826f03c6)) (q (w 0x2b456c403f8a62 0x1236019800e8133 0xdd41a486f10ba9 0x1cd43d987bd0632) (w 0x17e415547498f06 0x166c13288dd08ae 0xc2c5e985550b0e 0x30042fcc2e30692)))) (q (q (q (w 0xb8c36986f50c92 0x2ea405b80b50e92 0x4dc60a85310a66 0x1efc0d5474b81d2) (w 0x1d4600180671872 0x1d4404c8a8f0e95 0x4dc60a853104de 0x1bd432485f88e97)) (q (w 0x1d2417186d301f6 0x30022fcc5310a66 0x2bc3a485f90da6 0x1bc0338ad90162) (w 0x9bc3a5810b020e 0x4dc60a85310a66 0x8c4114822b045e 0x8601081a1007e))) (q (q (w 0x309201fcbb11099 0xfa058c64d1392 0x6aa010c8570042 0x2dc25241a18036) (w 0x79c6224231819e 0x1d265f083188bf3 0x1d2e4ad87830f66 0x1d461a6834b0586)) (q (w 0x2f4a3c9c6770e51 0x1bc3d3c85f0b0e 0x1d44187820d035a 0x1e9a3a8c34b01d2) (w 0x1bc3a5830f01f6 0xd2c16187510216 0x14ac377834d05d6 0x1fc23a5c34d0a66))))) (q (q (q (q (w 0x52c0f681a9182a 0x1ecc3da87830efa 0xd341618bcc8ea3 0x1e043e347a78696) (w 0x2e9c6298c03030e 0x7b40d48c79182a 0x1e9e1a687a70296 0x1efe0a88067035d)) (q (w 0x1fc62838c730b35 0xfec20785690b35 0x1f8c3fa87f10a76 0x1e943d587ad0fd6) (w 0x13a449d47f185e6 0x1ac3f84ba7891e 0xc3c10681ad00de 0xd2c161826f03a2))) (q (q (w 0x9bc3a587a7069a 0x1de43a487a08e97 0x17443528c15030e 0x52c0f681a918a6) (w 0x14c41618751179a 0x1d2613785290a5e 0x2fec23e862d07e5 0x247c454884511b6)) (q (w 0x121c25383651846 0x17c035872b019e 0x2ccc3d2805b00de 0xc3c10682f3175a) (w 0x9bc3a481d10426 0xd2c16182df0a4e 0x1d2c29887bf069a 0x10404c47498042)))) (q (q (q (w 0x1d2e0d6810b021a 0xfa3a8c17b0359 0x19dc303403f8e92 0x4345e381ae8e93) (w 0xfe5f6803e8f4f 0x3a3f8c30b0e39 0x244425e80dd1292 0x213c42884e9091e)) (q (w 0x2eb601f85990aaa 0x2eb403787bf0e95 0x138a5d6c02104de 0x51c2ea4bc78aaa) (w 0x33c39887e097d7 0x17c0358c5508c6 0x1e9c16f8bfe8fc3 0x103420889dc97f7))) (q (q (w 0xb7c1a6884c93bb 0x277462687e10f4e 0x2ffe2ce85990862 0x16640748395178d) (w 0xdac281810b07b6 0x16345ff83c900de 0x2f1e24e803f0042 0x17343794bff975a)) (q (w 0x2e543ea84a30a1e 0x6b411880410e62 0x31343f0810b035e 0x32c63a42318862) (w 0x1f840d7810d028e 0x16644ee84310462 0x24b2118cc4d0b3a 0x8c23f0c8e318d2)))))) (q (q (q (q (q (w 0x2ffc5d6803f0042 0x128c0208b948463 0x277422c810b035a 0xdac08680d507be) (w 0x845d6823100de 0x20843394231807e 0x8c65f68230975b 0x16642aa80fb17a5)) (q (w 0x10c45fd4bd3807e 0x2fee2ce8c430b32 0x845fd806f17a5 0x10343a94bd3807e) (w 0x8345ec475398ce 0x2f6616181a90baa 0x31cc2b4830f1799 0x1e943d587eb0fc6))) (q (q (w 0x10c45ec814b05e6 0x1dec0c345698586 0x1ac3a985688fd7 0xd341a582df0f4e) (w 0x166421887bf04de 0x2fc427145698b3a 0x13a42048911075a 0x226424785490a82)) (q (w 0x15542b4888d1116 0xfc11880210b32 0x1bc3a5403f97a6 0x843df826f007e) (w 0xfe36b871a8043 0x153a010cbb10041 0x26d2118c4bf0842 0x19744a245698cfa)))) (q (q (q (w 0x2f1c010474b8602 0x290a010cbed1762 0x5ec15547538cd6 0x8442b47a781d2) (w 0x103420888f08043 0x1f4440c86509487 0x2f4e4138672978f 0x215a5ecc2eb1375)) (q (w 0x1a8a010c0210c36 0x1bda5ebc35f17ae 0x10c5d44bfb8da2 0x19fc4de4bff87b6) (w 0x300e48f89b51803 0x1e2a3fcc2e30ff1 0xd2a60ac22b045e 0x6543014c23861e))) (q (q (w 0x30e64de8c258cf6 0x2e6a010c02110a5 0x2d7261ec74b065e 0x30fe1928c3f049e) (w 0x3116156832106b5 0xab4624c32306b5 0x86010885a98ef 0x167263dc7b50631)) (q (w 0x1bc1ef4c8588ba 0x323e3598728991b 0x1c92648cbf109bd 0x123c2724c93865e) (w 0x1e7c3f6853a992b 0x32663af895a992f 0x2d7264dc4850945 0xc7c5a14c9d863e))))) (q (q (q (q (w 0xf6a5a1c24f0486 0x16dc2e94c9f86de 0x328e20886f29943 0x329612b813d06bd) (w 0x95c23e813d17ad 0x18b433b8ab097af 0x30aa653c6771686 0x1c62615c4e9091e)) (q (w 0x8840ef4ca98cd6 0x1acc36f86050c02 0x32ae38687090cba 0x1c32656c6790811) (w 0x10841c84caf9786 0x2c06e84bd097e 0x32ce203854e9963 0x166265ac6df0e0d))) (q (q (w 0x303c4ef4cb78862 0x29740bb4cb981f6 0x181a65dc2b11382 0x19743834cbd8cf6) (w 0x33061b283da997f 0x32e25efc61d17bd 0x28e60108a390562 0x32e62af85590fa1)) (q (w 0x330e2af85590fa9 0x1672662c4590b35 0x12145dc4cc78a4e 0x32162978c849773) (w 0x12f2664c5871171 0x1662665c48f09d6 0x3ec4994ccd8a62 0x33462268728999f)))) (q (q (q (w 0x77a22fc45f0b39 0x1392669c24f0486 0x181266ac0e9072a 0x295266bc4e50d72) (w 0x28e25cbcb9705be 0xeb42044a3997da 0x3366247891097db 0x13721bfc37f07f1)) (q (w 0xfba66dc3ad0b0a 0xfba1fbc3f70052 0xac401043938726 0x337e06e84be99bb) (w 0x253a5c7cb8f0511 0x8451c84f119ba 0x253e24b800e8043 0x333a51cc6cf0e31))) (q (q (w 0x19f45044cdd84ca 0x196c2a4890a9413 0x19fc19c872299c3 0x86010885299c7) (w 0x33961588b2f1975 0x277a673c3331609 0x8744de4ce993da 0x33a66078ce899d7)) (q (w 0x339438381fd14cd 0x339615886db165e 0x166a676c4b90519 0x33be22c83d9086a) (w 0xd32678c0610215 0x17242514cf385d6 0x33de625834a99eb 0x173a67cc39918b1))))))) (q (q (q (q (q (q (w 0x77a67dc3690c96 0x2a8467ec24b047e 0x3406211839099ff 0x340e1ec80610755) (w 0xf7a682c39907b1 0x316c2cd4d039a06 0x341e02283a698b7 0xddc684c7c51031)) (q (w 0x7b400e8d0b8ca2 0x172464d4d0d894a 0x192c1b888f09a1f 0x32de65b859c91e3) (w 0x17ba688c05b0391 0x316c689c433085e 0x345633a8b3298b7 0x29268bc81f0ce9))) (q (q (w 0xd32011c0a70046 0x62415142338466 0x346e2be84dc9a33 0x34761b980d50951) (w 0x1a94394866b0be1 0x180a68fc6f70d9a 0x1366387860109b2 0xf0a690c2e90de9)) (q (w 0x17de2fb8d23889a 0x15362a984050a99 0xaa22a9c1351519 0x349e0bd8d2581d2) (w 0x15e4694c4670b61 0x34b622583c69a57 0x133a697c5550e39 0x15142614d318aaa)))) (q (q (q (w 0x34d632a87049a67 0x2af45784d378dba 0x2d0e33b8b42957b 0x173a69cc6570d45) (w 0x19743864d3b8c92 0x137c22583c29a7b 0xd726a0c4e11a7f 0x21ba6a1cad7063e)) (q (w 0x2d126a2c8650c26 0x1ef41bb4b458706 0x198c3854d478e56 0x2b8657088e49a93) (w 0xc2c07482a902f6 0x184c4768d4b91f2 0x5b42ed4d4d873a 0x2743014d4f8cb2))) (q (q (w 0x16ec2ed409d8c02 0x354e24188e49aa3 0x355631285bb0bb1 0x3a596c2231659) (w 0x35660788d5781ee 0x2cf26adc48f09c1 0x2d142614d5d82f6 0x357e0cb8ac8968b)) (q (w 0x2d3e1328b4f14d5 0x2726b0c0530331 0x30826b1c6250b76 0x3b439d4d6583d6) (w 0x10045ba8d6781d6 0x10e42204d698faa 0x110632086c48873 0x1b226b5c48f0975))))) (q (q (q (q (w 0x284a364c63d09e2 0xcbc3938725165a 0x4f412683589adb 0x35c6121835a9adf) (w 0x35ce27983810975 0x6625a2c4f31689 0x15143864d75842e 0x35e623c86a29aef)) (q (w 0x16625c3c143170d 0xd326bdc52b0aae 0x16c26bec2eb0bf2 0x12926bfc4ed08f2) (w 0x129a6c0c5070a1a 0xae44ab4d8381ae 0x361e2dd86be9b0b 0x12f26c4c6cf0d61))) (q (q (w 0x17da6c5c4bb0062 0x19fc39345f78c82 0x11e427685a89b1b 0x364623f85ae9b1f) (w 0x1a0c6c9c3af0c01 0x19f42bb87269b2b 0x366630f83da9b2f 0xa3a6cdc1fd02e5)) (q (w 0x12fa6cec1670572 0x11e41fb4d9f8702 0x16243934da18766 0xfdc1c94da38cfa) (w 0x11e4276865b0727 0xbfc3834da59af2 0x17826d3c6630db6 0x21401a4da98702)))) (q (q (q (w 0x216036810c806b 0x36ae26f844b09c1 0x1b0a6d6c4eb09bd 0xaec1444daf8c82) (w 0x36ce27a8b509b63 0x36d625e8421097d 0xd2a118c2310979 0x19ac2f74db7846a)) (q (w 0x36ee31586c29b73 0x1b0a6dec6250d85 0x4fc2d84dbf8c6e 0x137402a84de9b83) (w 0x3e41dd84e29b87 0x123c2758dc29b8b 0x372607c84e49b8f 0x16ca6e5c4ef0d85))) (q (q (w 0x19dc26c4dcd88ee 0x373e13f85da89b3 0x250a6e8c2550d41 0x13926e9c48f09d2) (w 0x1ad46e143bb8776 0x375e2ba89489bab 0x1a626ecc2530d45 0x1ac0864ddb8436)) (q (w 0x377e1c084c29bbb 0x1a7a65ac6551969 0x124c6cf4de18432 0x37962dd85dc9bc7) (w 0x14924bfc56b12fd 0x1c126f3c56d0dc2 0x107c25d8de98d6a 0xecc303441f8836)))))) (q (q (q (q (q (w 0x37062bd8dc09bd7 0x9da6f6c4951b85 0x14c44f74def85d2 0x37ce23486a09be3) (w 0x265e08689970b39 0x11a431c838107dd 0x51c2f04df5875a 0x37e6340869a9bef)) (q (w 0x35aa6fdc19b0c8d 0x12544e14d6b8702 0x37f624a84de9387 0x17626ffc6b90bb1) (w 0x366e35c85dd1b36 0x16ba700c6590bc1 0x96c1554e0388ae 0x19d2703c6b11c0b))) (q (q (w 0x151425d4e098422 0x38362a2890a9c17 0xa9a707c18f054d 0x149c3854e118d76) (w 0x385620d869c9c27 0x5ca2b4c5770ad1 0x19642ed41fb83f6 0x386619b82aa9c2f)) (q (w 0x272a70dc2af0511 0x2d6270ec2af02ce 0x271470c4e1f81d2 0x17cc2f7817b0cd6) (w 0x38861748348938b 0x2826201846d1411 0x138c26f83bf129d 0x254e11d8952929f)))) (q (q (q (w 0x388e0c5823f0399 0x389620b85070801 0x28ba713c4f50d85 0x176c714c5d903f2) (w 0x19544ac87050d66 0x17cc10881829c57 0x16ec51e4e2d8bde 0x11ae2358b409c5f)) (q (w 0xf745a0c1030b35 0x34406c873a9c63 0x29562988a549c67 0x25fa05ec0bb0179) (w 0x77a4bfc53f092a 0xccc19689bd1a92 0x38d616a81189a93 0x77a71bc32f1501))) (q (q (w 0x1c243828201059e 0x6c39d8e249c73 0x9dc37b82790dea 0x20be41782789c77) (w 0x1bda68dc4951a35 0x18a47174e3d85da 0x9dc0f586fa9c5f 0x10bc1d44e3f85da)) (q (w 0x390e2ae88ee9c83 0x27ca722c2b1156d 0xc2c1a44e47826e 0x392e19182a29c93) (w 0x33625bbc0df16ed 0x4d42cd4cd989d2 0x393e19982a89c9b 0x1742572c19515c9))))) (q (q (q (q (w 0xecc5914e518c92 0x395607d84e49ca7 0x134272bce130945 0x1f94412493f927e) (w 0x1c645f0867308c6 0x4dc2cd8599081e 0x16ec6444e598aba 0x397632d89449cb7)) (q (w 0x367a72fc16d14d9 0x2a02730c48f09d2 0x10541ec4e638cee 0x399e3d187d29ccb) (w 0x1392734c423071d 0x137a735c7290d6a 0x157438c4e6d8d6a 0x14c44864e6f8d9e))) (q (q (w 0x39ce32886f49ce3 0x2e5e1b58619172d 0x29ea65ec18b1979 0x2c6c17a4a7b8262) (w 0xf0258dcd4315ae 0x13526a1c603089a 0xe042604e7581fe 0x350e6a18a3c9cef)) (q (w 0x36ba6f9c67d1be5 0x9ac1514e7989ee 0x39f627c86c29cf7 0x25da73fc5310949) (w 0xb7c4d0497785be 0x3a062598d549343 0x17f2741c6b50981 0x8f455f45fd8196)))) (q (q (q (w 0x3a1622285b2847b 0x14ea743c6d50d61 0x15744fa453b881e 0x11e427985b293eb) (w 0x10bc35389aa9d13 0x115c2cd4e8b97c2 0x3a3e09b834c9d1b 0x2a2226cc62b09b1)) (q (w 0xcc1c74e918a62 0x196c23b86a29d27 0x123c2738b509d2b 0x2d3e1588b4e9d2f) (w 0x375a6d6c48f1b59 0x13a46b54dd789da 0x25ae279896a9ad7 0x2cea5bcc2af16f1))) (q (q (w 0x18345994b3b8c1a 0x3a6e3068c8a9d33 0x107a5f2c25717c9 0x18bc711441f883a) (w 0x37d62748df49c47 0x201a65ec62f1979 0x13cc41448078a82 0x2d9636d8b649053)) (q (w 0x23c274ec60d18a5 0xab459348f18a6a 0x2c60f180b0964f 0x39a659c4031965) (w 0x32c2072c0e50016 0x14d462740e78926 0x277620789dc989f 0x310a658c6371c55)))))))) (q (q (q (q (q (q (q (w 0x14d45214c43881e 0x185430d88d09487 0x3a7e0af8c5c9c57 0x3a86294852f0801) (w 0x35124e9c5b713a5 0x18344e94d45961e 0x3a9641086749d47 0x2732753c15704f5)) (q (w 0x17c0d54ea98906 0xadc3624eab8302 0x3abe12886a29d5b 0x2f8c3824eb18cba) (w 0x3ad632186c49d67 0x206275bc5bd0d7d 0x108c3864eb98fca 0x3af615886c69d77))) (q (q (w 0x16ca4f5c66b13d5 0x10847494ebf88f6 0x134a761c5db1d83 0xe74762c48b01d6) (w 0x3ab63218eac9d8f 0x16b42d7847909fd 0x3b2e1ce85ee9d93 0x1b6c35f4ecd8b6e)) (q (w 0x1974180870c9d9f 0x14fc2a384089da3 0x80471c8b5c9da7 0x10242b689b50cfe) (w 0x3b4c48f87050cb6 0x16a276ac6db0ad2 0x30ba76bc47909e6 0x3b66086810b015a)))) (q (q (q (w 0x21d276dc0eb09a1 0xe8c4dc4edd8c36 0x23bc26780eb1dbf 0x1e843fd85669dc3) (w 0xf8e1f184bc9dc7 0x128a772c9910982 0x1cec6a384010a5a 0x14d451b84a29dcf)) (q (w 0x1bdc00e8bd89dd3 0x5725ecc4a50946 0x7ac3294eeb83c6 0x16b2776c5d30b9e) (w 0x15cc2724e859d0a 0xc8c15982a89ddf 0x3bce2738e0a9de3 0x1f4a77ac0d71015))) (q (q (w 0x99470d47d38a1a 0x8ce09982329c37 0x2d9e06e8b6701cd 0x2c2ba80f3129d) (w 0x253e1d98aca81e7 0x3bde36a85610e31 0xea277cc13f024d 0x158c4ad4efb8f9e)) (q (w 0x18641ec4efd8ac2 0x23d612e88f49dff 0x1662780c6b90981 0x1fca781c59b081e) (w 0x3c1e29d8f058f46 0x1d6c39b877f0305 0xe842f94f09815a 0x19cc39888209e17))))) (q (q (q (q (w 0x23944d58437073e 0x63c31486029e1b 0x53c4344f0f8b76 0x1a2434e4f11917a) (w 0x174420a86529e27 0x3c560a785b713a6 0x3c5e0fe81f10d39 0x1cfe038872b0e7d)) (q (w 0x3c660ad87370ee5 0x3c6e3c3877b0305 0x3c7632d84750d31 0x3c7e24b80f509bd) (w 0x3aea790c6550d45 0x53c13d4ebb8842 0x3c964af8a809e47 0x3c9e0e68027038d))) (q (q (w 0x2142794c6b70e09 0x29043034f2b81ae 0x31c29081189e5b 0x1e7c3f685369e5f) (w 0x158c1cb84ce9e63 0x7640ee83029e67 0x31ee0eb8c7a9e6b 0x270279bc15504ed)) (q (w 0x155c3ea4f39855e 0x82c3394f3b8ab6 0x2da40c489e69e7b 0xcbc3944f3f8552) (w 0x3d0e1b389b89e83 0x27c27a2c2af16ed 0x28624f8c27b0d5a 0x1341e04f47829e)))) (q (q (q (w 0x3d2e31186029e93 0x3d363ea87cb0751 0x16726e4c3bf1b91 0x35c0844f4f826a) (w 0x3d4e0668c2e9ea3 0x35861518d610549 0x3bea7aac1410259 0x1e345e94efb8e76)) (q (w 0xaac1ca8a049eaf 0x17627acc609140b 0x28aa7adc5db145e 0x4dc1a54f5d8c3e) (w 0x13bc27c83c09ebf 0x3bce2478ef29ec3 0x3d8e2a2848f1b15 0x13027b2c52713e9))) (q (q (w 0x149c2514b0b9616 0xabc13282a29ecf 0x3dae24484ce9ed3 0x3db60f481ed0ba1) (w 0x2c4a7b7c21312b5 0xb9c3c64f7181d2 0x23cc4724f7385c2 0x97412f896e9eeb)) (q (w 0x22407b80589eef 0x99415f405980e6 0x274a039c2ab0552 0x5340d74f7986d6) (w 0x3df607482aa9ef7 0xd32570c39d15c1 0x1dbc3c34f7f83d2 0x1b4429686f29f03)))))) (q (q (q (q (q (w 0x2b5619b8ad49f07 0x34927c2c06f035d 0x15c1e14d258616 0x6e40d885e09f0f) (w 0x3e260a382768373 0x1dfa7c5c6cf0de9 0x3e3e7168f8d8e6e 0x9da7c8c52b15bd)) (q (w 0x1aac7654f93829e 0x15742cb4f9591ca 0x3e6624184a29f2f 0x12927cdc0d71731) (w 0x35c7a94f9d8902 0x3e7e02883c29ea7 0x35c7d0c36b094d 0x3e9619183609f47))) (q (q (w 0x2e5a7d3c02f02e5 0x15746a64b978a62 0x3ea60698ea69a9b 0x9da7d5c0cd1371) (w 0x19b438c4fad84ba 0xdd27d8c55f1f5f 0x3ece530827b01a6 0x3ed606b836b1731)) (q (w 0x326a7dbc0b11375 0x3eee1b58fb98a5a 0xe742448561099d 0x3efe12f8ba89f7b) (w 0x3f060a5822f035d 0x38b2608cc1108c9 0x3f0e2db8e9b099a 0x3f1607580cf0211)))) (q (q (q (w 0x3f1e0a883730ba5 0x3f260c083a51675 0x16727e5c5630801 0x3f3622e83df0826) (w 0x1a4030872f0f21 0xc3401f4fcf846e 0x3f4e108878c9fa3 0x6b22fdc4ed0bf5)) (q (w 0x141c3794fd5841a 0x3fc4864fd78da2 0xb9437a4fd991de 0xb7c3864fdb8da6) (w 0x3f7e15788ea9fbb 0x25e27f0c0550781 0x4dc7104fe386ca 0x3f9615983609c43))) (q (q (w 0x3f9e187830d0f15 0x3ba27f2c3231fc9 0x10dc2004fe98906 0x3fb61b5881c9fd7) (w 0x117a7f7c6a50be1 0x155c200445f8a66 0x83410985f09fe3 0x3c2e0c08f0a9fe7)) (q (w 0x27c27fac029071d 0xfc24f8c14f06d6 0xdac49843f188ae 0x4e46db4931939a) (w 0x3fde02881269b6f 0x4227fcc0d90e61 0x6b27fdc05f01da 0xea47fec03d008a))))) (q (q (q (q (w 0x400600f81ae9fff 0x400e477843509a5 0x83416181e90f15 0xd340d681af0e6e) (w 0x3fc08080ed0696 0x4147bf815ca00b 0x134a7bfc1ad0352 0x401e6b3873b074a)) (q (w 0x10041bb85071935 0xe42c550098f8e 0x402e0c083a5035a 0x1e7416482c5068d) (w 0x128c71285cea01b 0x10d428787d506e2 0x120c80288ef09a6 0x403435880cf01aa))) (q (q (w 0x120c80387370e62 0x16dc80580cf01aa 0x1ac43768e9c9c4b 0x1eb480682f302b2) (w 0x1cdc1618f6d0ee6 0x3fc74d834b069a 0xb2c28946ed8b6e 0xdc464084a28597)) (q (w 0x402e70c885e9903 0x403e4678c3d1199 0x2ccc59d84370ce9 0x209c6168e9d033a) (w 0x1d7a808cc4b1036 0x1e2c809c4010ac2 0x3a740ce8b330cda 0x1cdc40d9011185a)))) (q (q (q (w 0x3f24115822f200e 0x320406780d5185b 0x2cca808c4830b6e 0x1f54770819d0876) (w 0x3144250852d0ba6 0x8ac11784830f16 0x35439887370b6e 0x3204808819d819e)) (q (w 0x404624185b71f92 0x1f541a480ff2005 0xb8c358852d0592 0x1cc43c586d318a2) (w 0x33c06a84830e6e 0x405628586b0a007 0x1cdc3fb900d0a72 0x3c1429c5017a00e))) (q (q (w 0x134c6c084351e0b 0x9bc80b80eb11de 0x129c1b984a50826 0x405e7e485b70906) (w 0x100477083a318b1 0x3a7262cc483200e 0x5fc0cf895b0c9a 0x6a40a58ade833f)) (q (w 0x1ac4130819f1666 0x10d477185b70d9e 0x3ac7e288ef09a6 0x16dc241852d18b2) (w 0x129420990171f92 0x67e24184a706e6 0x133c80bc4371471 0x4cc03850198ac6))))))) (q (q (q (q (q (q (w 0x10d46058e9ca037 0x23bc26981a31b02 0x104c61680eb1f8a 0x120c2538373094a) (w 0x1bac13086b09817 0x68c21a8e9d16da 0x3ac7e288ef09a6 0x3f24605852d18b2)) (q (w 0xdcc25284130b6e 0x9861158483094e 0x21620cfc19f10b1 0x14e20cfc19f04c2) (w 0x133c6b38d810fee 0x1294253841309a6 0x11e427e4c0b8906 0x302a80ec3f507e6))) (q (q (w 0x1274360901d072a 0x120c2538365098a 0xffc29c501f8c5a 0x1fdc6058fff2043) (w 0x16c0848d670f9e 0x12942538413203e 0xd1a80fc5e30906 0x61c358820d0dde)) (q (w 0x1cbc39b8779201a 0x6b40d780ed0b8e 0xdcc2418fc50212 0x1e2c10681a8a047) (w 0x1bbc17586b10b8e 0xd2c1a6900d0586 0x134c07581030e6e 0x16c02f901d072a)))) (q (q (q (w 0x1b04316901f2046 0xd9425284c5093a 0x120c253837306d6 0xea280fc26f0bc6) (w 0x1fdc811c53907fe 0x4240768d670f9e 0x13141ca901d00b6 0x12743608c0b204b)) (q (w 0xdac252841306ca 0x178c24184a706e6 0x173437a50278c5a 0x1e2c0c386d30356) (w 0xd0c39787370ef2 0x3f14084810d01da 0x40a6115822f06e6 0xd242e182c90d61))) (q (q (w 0x1e2c36982e30dea 0x134c07581030e6e 0x16c02f901d072a 0x1b0431690272052) (w 0xdcc1b284c5093a 0x8bc2f18483094e 0x67e0cf901f0456 0x129a2e1c13f0b65)) (q (w 0x67e0cf84831442 0xc6435285b71cb1 0xb0c17981d11eda 0x288609b8f5f069a) (w 0x166c72cce41099d 0x104c51082611e76 0x1ac252853106d6 0x359c3e78731021a))))) (q (q (q (q (w 0x1cdc3d6872f0f66 0x4dc08380ed01d6 0x98624184a706e6 0x67a510c4350f3d) (w 0x67e424826f04c2 0x67a130c57b1b21 0x67c808826f1c4a 0x1cec7fe84d2a023)) (q (w 0xbcc1a24ffd9ace 0x6b40c381d5041a 0xbce07f81011f82 0x23bc26984351ffd) (w 0x3ff43e790050906 0x407e06780d50906 0x14b428382f311dd 0x1cbc20087a90ef2))) (q (q (w 0x289c1cf83970e62 0x2f7c1b589cd13ba 0x9bc2418ffd203e 0x1c9a179c0cf01aa) (w 0x407e33b857b066e 0xcdc731502791c6 0x409c815c85f2053 0x40a4464502790b2)) (q (w 0x1d7c81388cd119e 0x3cf401f502d8f0e 0x40c67f38563205f 0x1e1a807d027201d) (w 0x40b42aa900f2062 0x1cec3988737104e 0x8ac11780cf01aa 0x20848178786a04f)))) (q (q (q (w 0x3204352871aa05b 0x40be41384011e7a 0x207c3568c810f41 0xfc36b8673059a) (w 0x40bc3b2878d0222 0xd0c80785610ecb 0x42c2aa84350682 0x3b402f88ef09a6)) (q (w 0x8bc0678483204e 0x1bd2807c2f30456 0x6ac35285c505c6 0x1de40c390030f0e) (w 0x40407687310e5e 0x8ac11780cf01aa 0x409e2968bfaa007 0xd0c81387651dc5))) (q (q (w 0x3bec02f810b0682 0x400c47784d3086a 0x354241900f189e 0xbcc115822f019e) (w 0x1cec3f384648ecb 0x2774513839f072e 0x3543b28bdf06d6 0xbce1798235019e)) (q (w 0xe7c4ee850718f9 0x3542418bdf139a 0x40441794765886a 0x67461642f3833e) (w 0x16dc7e48e251902 0x67606780d50906 0x166421785290fa9 0x120c2cd84cf1e06)))))) (q (q (q (q (q (w 0x3a844ee859c985b 0x1cc4616855b1e76 0x30b609b80ed1ace 0x156c02f806f1df5) (w 0x30b447784d30216 0xbcc0ce81370906 0x67c06780d504de 0x10047dd83a8833b)) (q (w 0x1bd20cfc73b0f9e 0x67442442f38c9a 0x1d944ee819e833b 0x35421a8efb17be) (w 0x8a43a84765819e 0x317c5f483230552 0x2e723a8c899055a 0x16fc4268c5f055a))) (q (q (w 0x434098875113bb 0x389638e889a8ea3 0x211462f825717d1 0x1ac4ee89191132) (w 0x149c294852d0ea2 0x23bc074819d094a 0xbf442647518906 0x142c53285d293bb)) (q (w 0x1e72532c0cb0942 0x2132165c6a90596 0x1b545f4c85f167e 0x277453282cb0d62) (w 0x120c47780e904de 0x1b4416586b094cb 0x1d44532885d0a5a 0x3f1c640873718b2)))) (q (q (q (w 0x67413784830b6e 0xb2e47780ed01d6 0x29323a8c91f1135 0x27743a88a658646) (w 0x40c6048fd48ea3 0x1c7c2cd86d70622 0x3a429c87510e32 0x226a081c6e90a4e)) (q (w 0x1e723a8c8911daa 0x6740814c098592 0x359c3fb84a50826 0x10bc1ff872f0f66) (w 0xdac1b98efb086e 0x23bc07580ed094e 0x40e24184cf0596 0x2fa2532ca651131))) (q (q (w 0x40c5328c5f9472 0xdac1b98efb086e 0x120c267819d094e 0x23bc07680eb01d2) (w 0x81c0c341038596 0x304a7eac1ab035e 0x51c065819d13ba 0x35439787791faa)) (q (w 0xb2c081810101d6 0x317a609c8ef01da 0x2994627819f086e 0xb2c08180d51826) (w 0x133c07480eb01da 0x40e0ce848311de 0x318462e802f01c5 0x10043b4813a833f))))) (q (q (q (q (w 0x41c03584350b22 0x31640758fc509a6 0x40c0ce84a51b02 0x16dc6408fc71f92) (w 0x30c43a842cb8906 0x409c44c49dd93ba 0xab4584885e9827 0x317c0bd8d1498bf)) (q (w 0xb140ea89dd1826 0x207c358825b0f3a 0xffc2ab850f0ac2 0x33c62c872f0e6e) (w 0x3f1c64082cb0196 0x9bc24185b71f92 0x1fb20eac103033a 0x360429c8c0b1442))) (q (q (w 0x120c25284a70826 0x27766b38ea08597 0x12942c8855b020e 0x17c0844a218906) (w 0xea2605cd670e76 0x302c3e484d3000a 0x304e20087a11ace 0x316626980e917d1)) (q (w 0x304c24184350ac6 0x3604209836b06e6 0x304e24184a5094e 0x17c26980450355) (w 0x4047ea4c5f81da 0x1d9439784d30ef2 0x33c06a848318be 0xb143cc8bf48ecb)))) (q (q (q (w 0x17342e386f90d62 0x143e283850f0946 0x3024161878f0de9 0x301c3c58673007e) (w 0x213237cc14b0d9e 0x1be429c4bf5833a 0x1f447fe87ed103e 0x158c200879f0f42)) (q (w 0x33c06a84830ac2 0x173450a46f98eca 0x1d9424186f90946 0x10d462c46f9989e) (w 0x143c62786f91dc6 0x52c065814718ea 0x9bc60980cf0eca 0x1b4c17746f98906))) (q (q (w 0x17343d786fb0de6 0x14c42ad84a30802 0x31d4627850f0df2 0x1d940a3814b17ea) (w 0x75460980cb019e 0x67413784830206 0x67617e8b9c8207 0x14e2081c1031091)) (q (w 0x3bdc78241d58fda 0x2f9c38f450f8dd2 0x226c2878ea10e32 0x5ec0bf85ed1c32) (w 0x351c00b801f0356 0x3ac074839d0746 0x129c20984cf01da 0x143e4778483094a)))))))))) (q (q (q (q (q (w 0x1ac40ae81d30f39 0x1de43b9850b1faa 0x1f6403783971ad2 0x359c6a3872f0e6e) (w 0x104c26780ed01d6 0x189c0bd86048df3 0x5c00f888b0356 0x22542dd86f906da)) (q (w 0x224c24184cf072a 0x1d94132850e8ecb 0x23bc24184a5094e 0x1b3438c450f84de) (w 0x28e444c4be78e16 0x17b470c889b0a1e 0x5c00f81ab02f6 0x9943b2839d1a8e))) (q (q (w 0x3b407580e904de 0x129c20984cf11de 0x402a287c483094a 0xd0438f876584ca) (w 0x6ac0d7817b0bda 0x351c00b801f189a 0x8bc3c34bf5873a 0x3f540d782070ef6)) (q (w 0x1be400b801f0356 0x408a609c0ed0ebe 0x1de43bf87ef0f9a 0x7c6268fd5026e) (w 0x2fd437c836d002e 0x120c267826f0dd2 0x104c07680eb01d2 0x31663698e7297eb)))) (q (q (q (w 0x1e7c4ad8c759026 0x99470c4d158a5a 0x3454801c8e31f8b 0x17b411783410e3e) (w 0x6bc1a1817b02fe 0x5c00f8c4d0356 0x104c1ce83a31a8e 0x404636986f4a01f)) (q (w 0xea43c183ff0a72 0x1fbc40287cd0ca2 0x81c3bc877f045e 0x3f540d781370686) (w 0x5c00f8c4d0356 0x2fd480786f906da 0x129425384130a1e 0x3a424184cf04de))) (q (q (w 0x143e47780ed01d6 0x5740d681d1030d 0x40125facfd51dd6 0x3b439b875f182a) (w 0xc641a2500f81d6 0x5740e981d103d2 0x5ec3b241d19dd6 0x213480781d10356)) (q (w 0x1cbc39b87b30ee6 0x143c06a80ff0202 0x3ac074810304de 0x351a18cc8ef01da) (w 0x3b407586f9073a 0x2d621a2c413099e 0x1e047ea450f855a 0x6ac0bd850e8df3))))) (w 0xd1400b801f0a1f 0x3a413784a5094e 0x5acc48311de 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,1026920227353051177),(17,7674638256168252850309),(26,505138779740014902056903049349),(31,69826370846779),(44,905332387893878919),(57,9150449856153273024662),(66,40134322061329),(73,113260906021007),(74,1004420927289540672),(76,3099287204209620992004),(78,9187550532977523703905),(84,8301827554674377588872),(88,563007134804353069),(89,155037179535383),(94,999887088206897294),(100,75868175800576053846638739),(114,14228553877),(115,8412688192242479177875),(121,1040455223477985427),(129,54710091988563472859979861),(186,1121513967375269952),(206,76472970796820940098805928),(207,1139527266910773394),(208,3837107435808439205893),(220,8707894634869595381927),(232,6450529249029026816333893475762180),(234,14315231900335205990476),(235,220455974060076),(251,1139531664621707438),(253,810740302977540228),(270,101167217893526),(280,76170591758970140204089492),(281,35738154803217),(286,7674633757517434462344),(294,106115355779217),(304,1148541614802862225),(305,1842004136921817106),(334,3726571094801937383432),(357,37480242610805455710224388),(364,124258908332187),(365,192970331111500),(377,563017030409093165),(378,106115557138606),(386,138551351550132),(388,1013431975908450337),(394,174830805057599),(395,4501460462632102674469),(396,3894670828974691033363692911239209),(398,12953575596),(399,140200686117036),(403,495453140528439366),(407,17114325164),(408,140202632134828),(418,141574081895834498136901388285279197126660),(447,70125667467949770584162437),(457,574473094970082798742581878982),(474,972895731106521223),(477,8191322758109539254407),(497,66498779337646440900501652),(504,7969898772232433369169),(507,8560262142083443769477),(512,224306412503116),(524,1751951388109856789),(527,1139529467276435661),(540,38387453479846891496267846),(543,869299194305118377),(544,16711753912),(559,563003284902903825),(565,8781650092015966797969),(582,108312969494662),(591,118210252128422),(619,9194176534),(620,140204444541154),(647,58337349193357661999235080),(657,53330676187144),(669,12839492372788973043793),(678,138553499295956),(681,53332622778385),(692,140204712927439),(709,47834460635158),(732,213861857525859),(737,1013430876934635665),(763,1121527714492768390),(764,68725651152941),(765,8302025743298780012704),(766,990910679572062229),(819,8560320698775009263749),(868,1121522215726686392),(876,15053110685878018850874),(883,563017030140862524),(886,11053765911278395249510693336923613654268611018756),(892,123616502437752869096587270),(917,213856219611140),(918,46732801212424),(919,216055242866692),(920,218254266122244),(921,22542136033297),(922,213858904293420),(923,222652312633348),(924,3318039),(925,224851335888900),(926,7748447747163028619411),(927,21762140573662811898560516),(929,3318025),(930,3350793),(932,1148545463832068262),(933,140204712566957),(934,468418346611163177),(935,3252501),(936,1139516267297505344),(937,131404458352762),(938,3350805),(939,3186967),(940,3252503),(941,468430992672219143),(942,139104060145843),(943,69825297129531),(944,3186971),(945,3219739),(946,99516943614078),(948,3350817),(950,3219749),(951,3252517),(952,3285285),(954,3350821),(955,3186983),(957,3252519),(958,3285287),(960,3350823),(961,216057927548972),(962,1787960941393371154),(963,217707194990636),(964,1801471740275482642),(965,222105241501740),(966,224854020571180),(967,37782953708079925550268453),(969,1148555359436914878),(971,3350833),(972,1751932144374407186),(973,1769946542883889170),(974,1819486138784964626),(975,213861052039244),(976,216060075294796),(977,220458121805900),(979,104465550336023),(983,3350845),(984,3187007),(988,3350847),(989,12953395335),(991,468429889805295621),(992,3252549),(993,3285317),(994,3318085),(997,3252551),(998,3318087),(1000,222657145061452),(1001,14757823148216879308818),(1002,217709342736460),(1003,218259904036963),(1004,224307217989731),(1005,216060880781411),(1008,9298285031266909667452),(1009,3285329),(1010,3318097),(1012,222108194734179),(1013,1787985130246430726),(1015,3219805),(1016,105011884277854),(1018,3318109),(1020,572025876515348512),(1023,3318111),(1024,1040435979876663446),(1026,3219821),(1027,1139531116745236680),(1028,54429382639636),(1029,3984965149811403989012),(1030,140203773345996),(1034,3984965149812410720297),(1038,3837377668281373466665),(1041,140202833862860),(1044,9335065928324669931654),(1045,138542827675701),(1046,1026930674324283433),(1047,18135842856281024290144260),(1086,954878033391034500),(1138,463922444504809545),(1139,463924093772251215),(1140,46732801212438),(1141,104465954152598),(1142,69827377741886),(1143,51682885672982),(1144,68726255427661),(1145,69825297276990),(1146,46733271195701),(1147,9408812373322977894601),(1148,463922444504735766),(1149,131401304367238),(1150,1071984270166614182),(1151,18135842856281025699545094),(1152,40134322077713),(1153,15101321420),(1154,51682885394454),(1155,1130524467246309524),(1156,9335115471769868869780),(1157,140204713017564),(1158,50583374045204),(1159,1013428127551529110),(1160,7969952822025367494789),(1161,14631198875),(1162,8707854093673433104436),(1163,1067452076055625780),(1164,1134995625105686592),(1165,1017933926738911410),(1166,8006751685094735937600),(1167,140204712886460),(1168,1116981226327769152),(1169,140204712960220),(1170,8117432152838212714560),(1171,4649007398023202455628),(1172,1148557007965921461),(1173,140202632233132),(1174,140204511576257),(1175,140200081932438),(1176,3837377681477190885412),(1177,140200082030742),(1178,8597047484457519939624),(1179,9335097462319832801481),(1180,7084378484500895105047),(1181,8523368657784919367830),(1182,1013428677844287638),(1183,572017632124526614),(1184,968384434159108228),(1185,9335025395928628043977),(1186,140204713017532),(1187,140200082055318),(1188,999917878962102407),(1189,8412724170455587283040),(1190,2875675),(1191,8523409192380991725769),(1192,837769048171552933),(1193,106115355779241),(1194,8117540287063462060180),(1195,869298094524932256),(1196,139103590645948),(1197,3320765255823988736044),(1198,140203773083820),(1199,1148557009240989885),(1200,959370087072440467),(1201,959366236432547972),(1202,1148547662922252463),(1203,101167016362047),(1204,1139548159443738805),(1205,1031448024021803144),(1206,468429891147554852),(1207,31131979875570177766735876),(1208,105015844151461),(1209,139102986543292),(1210,855785096015585430),(1211,139102985756733),(1212,47834460618772),(1213,69825498669118),(1214,1139541563179573456),(1215,1139534415481462938),(1216,9335065933273479381197),(1217,1139541563179573424),(1218,46733808001044),(1219,1144045712428294318),(1220,1139538263033618601),(1221,572008835561537558),(1222,7416460413525734768776),(1223,454896551270359060),(1224,117110136283270),(1225,1017935026519163058),(1226,97317584117820),(1227,574469467639149514019320365076),(1228,69827377725500),(1229,572025878327337013),(1230,8560320698775009566884),(1231,1017933926403367090),(1232,103913848479780),(1233,8560262144832491298952),(1234,68725651243059),(1235,136904768684213),(1236,45633759518740),(1237,572010484829143110),(1238,83023128215684),(1239,201766424133708),(1240,4095636601008770613294),(1241,436900845800923153),(1242,140204713033950),(1243,1071984268623077543),(1244,3320765255821304053764),(1245,2140029502323630850052),(1246,139100905971886),(1247,1067421839351357493),(1248,103366442524836),(1249,120411020517526),(1250,631416522428970897253002395718),(1251,30226466255621554296102916),(1252,554002134774620196),(1253,101167217803412),(1254,454914145604223049),(1255,572010484829167686),(1256,9335097462319832735940),(1257,3837386693623106936873),(1258,990910129817329812),(1259,81919790981188),(1260,70126147164337935236415580),(1261,486445941139333188),(1262,29319882611912369523318788),(1263,101167217688724),(1264,137454121795771),(1265,71335183677961888196108370),(1266,3837377660034230853670),(1267,12013912236),(1268,1139534965237235890),(1269,127555160891473),(1270,10133700616),(1271,563000536660975669),(1272,3726625148993387438100),(1273,40134926139414),(1274,572010485164728385),(1275,8412616123095850721344),(1276,1044961022799618244),(1277,50583239802933),(1278,869299193499615293),(1279,50583374045237),(1280,8338896708499991388338),(1281,130857454665901),(1282,7342659923133277651031),(1283,136904768676053),(1284,9408974512256620175567),(1285,71939646538214769784389806),(1286,16712007861),(1287,562985691106377760),(1288,114905475416096),(1289,140204578291884),(1290,69827377856604),(1291,67626139820052),(1292,414377898519330836),(1293,454914145604149268),(1294,869298093920936096),(1295,869298094524981415),(1296,3579096240098713436164),(1297,106115221569686),(1298,16712007873),(1299,454903699237011497),(1300,3837377677628094857224),(1301,468414496642506790),(1302,972895731307806868),(1303,887308094182588581),(1304,8412616116498780954676),(1305,38387896237737305700835372),(1306,10133700628),(1307,563017029805252677),(1308,69827377872990),(1309,855785095948501142),(1310,1044962122311188649),(1311,69823804956923239918264470),(1312,1040433780048076967),(1313,68725181653069),(1314,136901345706132),(1315,67623992074260),(1316,563009333223923732),(1317,68726725247027),(1318,106115624247446),(1319,468414498119122985),(1320,10804690952),(1321,68725651431484),(1322,563003285440069692),(1323,572010485164728352),(1324,1139538264443338916),(1325,382843355278901268),(1326,136901815607429),(1327,828761849185280148),(1328,46732801359908),(1329,12080291861),(1330,1135006621967024192),(1331,136901815607460),(1332,92368641007625),(1333,136901949825174),(1334,9335097462319832473764),(1335,486445941139071012),(1336,12885696545),(1337,69825297104947),(1338,436895898602676292),(1339,140204511707358),(1340,140203706245310),(1341,122606351818844),(1342,1126004373065261210),(1343,9999482902),(1344,140204713033918),(1345,9335178522163041173659),(1346,29139205685253),(1347,972895731106103391),(1348,563000534983155732),(1349,572010484829044787),(1350,436900845800652817),(1351,40134926139412),(1352,92363875942420),(1353,1026853703946412052),(1354,8191210135129613820046),(1355,1071986469257216049),(1356,454903698095939622),(1357,9371909852130196578344),(1358,137454121820307),(1359,572010485097619526),(1360,140203706269883),(1361,1040437078246555688),(1362,1013431976379195542),(1363,76169411045734638519992468),(1364,46733271146532),(1365,454910295635566633),(1366,90713736257556),(1367,76473007690317334391980201),(1368,130857454641328),(1369,1121523864994226360),(1370,4058752127208035762198),(1371,16711983288),(1372,136904298913976),(1373,1139511872942645421),(1374,139101174431904),(1375,7674638264415596716168),(1376,72241914774010535626440844),(1377,136904298897592),(1378,16711999672),(1379,1044962122512515238),(1380,1121523316177813670),(1381,1013430327178879174),(1382,118761685827731),(1383,3837377677628094578708),(1384,1148555359034204353),(1385,109960826789897),(1386,17114808545),(1387,869295895300382880),(1388,3099287203109908037636),(1389,8412562077158187901096),(1390,109413756452999),(1391,38387490413869084560539692),(1392,3837386689776091471910),(1393,136904298799288),(1394,1071984270167023791),(1395,9187514500331274297478),(1396,121508518387858),(1397,106115557138609),(1398,9335065929974206242976),(1399,12953575601),(1400,106115490054304),(1401,68915412937760300121620500),(1402,1013431976446255264),(1403,1013428677844263072),(1404,1121524414547656776),(1405,1040455769877504071),(1406,101167015452695),(1407,869295895099072672),(1408,869298094524858513),(1409,127005405601937),(1410,1040435979876712623),(1411,896273507364388902),(1412,1148524020201046182),(1413,544758000333760900843413717028),(1414,1044962122310475847),(1415,1035937873579024425),(1416,139105000005820),(1417,463918595878494230),(1418,76472970675218802156044448),(1419,140203706310846),(1420,9408911461310067622054),(1421,1148524020201070752),(1422,1022420481855627428),(1423,140204511650014),(1424,1022418282630906004),(1425,127008962560166),(1426,1040432680938946695),(1427,12953493664),(1428,1135012671898640556),(1429,8449437547608159715461),(1430,131403989008559),(1431,1148557005885472949),(1432,9335183005970720981142),(1433,495453140528439334),(1434,9408852906269715611798),(1435,1017928977191755954),(1436,1148519072197345430),(1437,544992186539229222),(1438,463926292795432998),(1439,140200686035094),(1440,436900846270341129),(1441,140203236270257),(1442,557139516457718221803860828308),(1443,8523409190730717511816),(1444,1013416031379914924),(1445,463918596079820822),(1446,14228299911),(1447,136901949825159),(1448,9335065929974743187604),(1449,1044961022799618249),(1450,139101174472878),(1451,1071984270167023814),(1452,3914953219234754781662632867078164),(1453,69827377872958),(1454,140202632265900),(1455,1130533264211607716),(1456,9335115476717939490980),(1457,1139548160584810669),(1458,9408969986663807099028),(1459,65289853472986468395065491),(1460,1148519071996018838),(1461,32946549349750620708782124),(1462,2109620692289712716710386317246500),(1463,8486403092793753395252),(1464,1148547662922703024),(1465,14647106647829904506884),(1466,14647138180724011745284),(1467,7859141737249454235781),(1468,99517144924293),(1469,9371972920119112179817),(1470,1013431976714764495),(1471,8412616116501197168692),(1472,9298185943824139755625),(1473,140203236565161),(1474,869295894964854944),(1475,1139534413736378513),(1476,990909030103941189),(1477,10256777037091996581897),(1478,9261305965378909757502),(1479,846777897163571333),(1480,14315051745353585434628),(1481,4612172464368527310884),(1482,3136320334185749331972),(1483,455616642962588512647180361801),(1484,382843355748802580),(1485,140204712902846),(1486,76472970796818191319736488),(1487,752191854459879465),(1488,4685972948162437439538),(1489,4685972947612547407904),(1490,1026926828717899792),(1491,1040449725718405270),(1492,387322213545590788),(1493,387331009974255620),(1494,1783486482179801134),(1495,118210453504178),(1496,14429986997),(1497,4501496501875354673202),(1498,81919321194564),(1499,10805764116),(1500,53332421550148),(1501,572010485097603104),(1502,140204712845502),(1503,139100838273117),(1504,106115490029732),(1505,121502545199136),(1506,1148540514956067020),(1507,4021840617514677665836),(1508,139102986404027),(1509,174276485693484),(1510,4575067281746565644332),(1511,140204712902849),(1512,140204712845505),(1513,1837529677708247086),(1514,108313439215748),(1515,9335097446924455215249),(1516,20771662115917615945649282286008549382),(1517,122609976590540),(1518,14967038156),(1519,454910296977907753),(1520,572024229395554336),(1521,121501739794452),(1522,140200686092433),(1523,76473265944723366846775390),(1524,99515869675584),(1525,743153319124181060),(1526,981902929958609095),(1527,118210855485512),(1528,14429642884),(1529,563003285440167968),(1530,48855051566222284086320996748709904388),(1531,2361457992901419450412),(1532,2662705),(1533,68725651497020),(1534,139102986404019),(1535,257517522770011703888121495556),(1536,1148557009240957109),(1537,1148557008100360373),(1538,68725651243067),(1539,69827176046639),(1540,1819488887564034066),(1541,15089828488003325149188),(1542,8707800048278948495422),(1543,9999482888),(1544,3542180230654153293840),(1545,11601829023916188466112098646230065616289890902039),(1546,1819489987478298665),(1547,3320778767723590647824),(1548,9335043396581295685780),(1549,4575283473772683313201),(1550,17114833118),(1551,16980361342),(1552,4575283472122610548780),(1553,571992890025566240),(1554,127558852821167),(1555,3837359659931050491912),(1556,2361444477154332344336),(1557,1040453574143418569),(1558,2109620691987370612871330703491076),(1559,25390246441303524251942918),(1560,106115490029716),(1561,999917329072070806),(1562,549493036112388155),(1563,200664764760108),(1564,9335097463419344232629),(1565,7379562373944026071057),(1566,140204712902837),(1567,140202632290485),(1568,688378080897443153892555792402),(1569,563007134804615245),(1570,869298094323663023),(1571,2324523968508660645906),(1572,106115490054320),(1573,468430992873758767),(1574,46731995906053),(1575,563007134804648013),(1576,68725651284027),(1577,486445941273698340),(1578,30528771529027799841030148),(1579,37480722140567033904218156),(1580,110016861721351430492086316),(1581,3837386691975785865248),(1582,139101174407332),(1583,3837314625581896466439),(1584,139101174407316),(1585,17114833111),(1586,968379481457655872),(1587,11953868506667541897220),(1588,1135029716073300092),(1589,103908211408928),(1590,1148545463832150192),(1591,486445941273698372),(1592,990910129817288852),(1593,1513259508011958288),(1594,117270416639039205540323372),(1595,106115490029744),(1596,468429892825489444),(1597,567488191557648428),(1598,307037240588845604124800106500),(1599,96114288681857373589422126),(1600,3837377684775725842509),(1601,140203236507838),(1602,436895898267099168),(1603,8781695141208057897161),(1604,1148544913740849353),(1605,468430992873545735),(1606,468418346611146793),(1607,1148548762098712766),(1608,999917878962176132),(1609,140204511576236),(1610,999917329072046230),(1611,4575211414528975290444),(1612,314465183056012789434441646124),(1613,50583642480708),(1614,140202632290476),(1615,3837377671030823256069),(1616,468430992873914404),(1617,563017029805285453),(1618,106115624304785),(1619,1148544912331448513),(1620,131400163344478),(1621,9335097463418941653180),(1622,131407143452876),(1623,9335115454169695895584),(1624,9335174023513095176360),(1625,138553499295951),(1626,139103590383803),(1627,53332488609824),(1628,1824027674583752780),(1629,9187505472788638302376),(1630,127006881996969),(1631,139104999669933),(1632,887266306096152584),(1633,1783495277937418316),(1634,436900846203641888),(1635,121502545084448),(1636,1004420928631717972),(1637,1121517267924459668),(1638,563003286044188704),(1639,140202162454706),(1640,9408965499558397796542),(1641,12953534641),(1642,999917328869679127),(1643,70126220933327874010955926),(1644,968391031363379333),(1645,972895731106570441),(1646,140202162454709),(1647,7969952822025031950483),(1648,140204712829133),(1649,17114808495),(1650,9408979025202096021672),(1651,127005942497455),(1652,101167216721928),(1653,1139514621923074198),(1654,66801010733996155004666020),(1655,3837359659931050475552),(1656,40134322077703),(1657,562985690770808864),(1658,4021863141561068068946),(1659,31435871794158843363450912),(1660,3837386691975651647561),(1661,4612154448320548937801),(1662,12483698857),(1663,1148548761762799785),(1664,1067478469435760772),(1665,807168341448901064183173947460),(1666,3837386682078973206596),(1667,12027664488512367419431),(1668,2990405),(1669,32946918275626545650696196),(1670,2211030262614319319231187575676989),(1671,4021863141561068118101),(1672,8560081976655523119113),(1673,468430992672694351),(1674,2535548816574977482903601574953004),(1675,1765480330611507246),(1676,855785096216961193),(1677,1148538315999994054),(1678,55531511914501),(1679,5172564151737207253092909745405990),(1680,563017030878896181),(1681,1076486768202145926),(1682,101166210342935),(1683,104465952989207),(1684,8302034751047723458720),(1685,1013428677307343008),(1686,1035950524204638342),(1687,122604070322238),(1688,122601385640006),(1689,9335065929974743072916),(1690,139105000005852),(1691,139103590645979),(1692,1044961021591658672),(1693,1067410293070250052),(1694,139102986404013),(1695,569517707998579934010404946054),(1696,69521204589670402100478086),(1697,574474002033391393987513073798),(1698,1035937876733272169),(1699,30225949719762040749342724),(1700,9335178527112722636981),(1701,455593370328782586904215863359),(1702,455600322464023716252833472585),(1703,1044961022799421613),(1704,1062977070912282788),(1705,463922444504834121),(1706,1121526065091354820),(1707,10134634628),(1708,1237124),(1709,972895731307823254),(1710,752157769398411337),(1711,1121523316177813639),(1712,8486358059002610696360),(1713,1121527164602982497),(1714,4575283472122610548773),(1715,224855966539780),(1716,28413077566733106960474116),(1717,1031445275377049801),(1718,1148539963119648940),(1719,7121298999747664085137),(1720,869299194305118383),(1721,8449622216635707965641),(1722,1035925232349929606),(1723,1139540463198052540),(1724,1062977070509400240),(1725,563003285842878496),(1726,563000535318634528),(1727,1013431976379097248),(1728,52232909922324),(1729,46734747664437),(1730,869298094323605664),(1731,1126026915805282482),(1732,572025878730129458),(1733,990910679573217413),(1734,140202632265903),(1735,1013431976714756297),(1736,1013431976714305681),(1737,8781695141208057831625),(1738,9408884439714182586569),(1739,140202833731774),(1740,4464440867097980248072),(1741,70126147096801536703266948),(1742,8449478083853298245780),(1743,8449581680390569533588),(1744,70126220946839223790018693),(1745,17114456254),(1746,5132024102819174754963721633185968),(1747,1148557008569901229),(1748,8707908163812835532964),(1749,972895731106570390),(1750,1121518367436087446),(1751,16711876809),(1752,9187347846801680384148),(1753,9335174021313602404500),(1754,972894631594926228),(1755,436884902143926289),(1756,1076417492459208774),(1757,16711999704),(1758,136904701681880),(1759,16711983320),(1760,1148541614534819985),(1761,999917878962176135),(1762,999917878962151559),(1763,1121518367436087431),(1764,1040453574143393927),(1765,136904768757975),(1766,1013430876934611104),(1767,71335183677961894706487477),(1768,1071984268623028369),(1769,1139528917520589001),(1770,1130525566757953671),(1771,123709488177287),(1772,1062977069368484009),(1773,1062977069368352943),(1774,22542136016913),(1775,8449599696438547783828),(1776,1071986467646464175),(1777,8449581680389965119635),(1778,1044962122512498852),(1779,9408852908469007302810),(1780,139104060408019),(1781,8781695141207319584934),(1782,999919528296767623),(1783,562985691106394148),(1784,563003285440045109),(1785,1148545462221480112),(1786,1031442526463713481),(1787,1062977070777794597),(1788,1062977069301235887),(1789,9150634525732254580777),(1790,999919528296767638),(1791,1062977070777917636),(1792,1044961020786090148),(1793,1013431976714305617),(1794,104464745938995),(1795,7010510428019333283922),(1796,1648386740299874343),(1797,9335065929974743187652),(1798,1148557009039925461),(1799,1040432680939102358),(1800,124806919143574),(1801,1139548160517439581),(1802,8781713156154913759408),(1803,1044961022799356068),(1804,140199679279254),(1805,103366241099924),(1806,125906229469332),(1807,106115221471255),(1808,563003284097843253),(1809,1040432680737775752),(1810,9371810747649425408062),(1811,136904768757973),(1812,584377824689863841435209760933),(1813,1035953266741813289),(1814,88859885128367218314510342),(1815,127008962560169),(1816,31435650401713008532832279),(1817,1842018980395655174),(1818,119859586490514),(1819,140204713033900),(1820,1139548159443722414),(1821,2535603286540910613948541442342918),(1822,563017029805056045),(1823,563000534513369133),(1824,12027736547755672788998),(1825,572010484829167638),(1826,16711983285),(1827,436889300391763990),(1828,105007723020320),(1829,106115221569702),(1830,53332622835729),(1831,101166815166614),(1832,1067410293070250020),(1833,1040457422434017446),(1834,122060220809414),(1835,76473782525615021933346884),(1836,807167736690847856388574085126),(1837,1148544913942175945),(1838,140204712763580),(1839,9335097462319832539309),(1840,1031442526463664276),(1841,140204712976574),(1842,4021858626415561875526),(1843,27204004159657838140555282),(1844,1067469673342738564),(1845,77077802650529023699435670),(1846,1130525566757953686),(1847,572025879535558743),(1848,563003285574426644),(1849,110016861820443817507520556),(1850,423386198426525717),(1851,8449599694789079015572),(1852,16711852233),(1853,104466155503782),(1854,136904768757961),(1855,563003285440184340),(1856,75264340174670879870623957),(1857,1130524467044843668),(1858,1013430876934627488),(1859,572011034853392434),(1860,1013430876733251744),(1861,4685909891720273322016),(1862,114905475432480),(1863,53330676514864),(1864,4612122914324513988628),(1865,954875284611965093),(1866,1139538264174731440),(1867,1139534415213011092),(1868,544996034964398118),(1869,544992186538844167),(1870,544994935452770340),(1871,1139516820744937641),(1872,1837521980522930254),(1873,4464575992129231691817),(1874,1783494729120989230),(1875,454892702778163205),(1876,454914145738465353),(1877,468430988847120391),(1878,2039977),(1879,1062977069368320145),(1880,1139538263033618577),(1881,9335178530951952744468),(1882,16711614633),(1883,1126026365982359730),(1884,2990417),(1885,139101979844796),(1886,16711876789),(1887,8302025743848065728657),(1888,995412079304810661),(1889,584377824689863859029543551173),(1890,5839044627),(1891,56630687899667),(1892,74961702850860256048349344),(1893,4058752127208774099017),(1894,4058752127208975425609),(1895,1148557008368713906),(1896,139102986346669),(1897,139103322218702),(1898,17114833121),(1899,1013431976714739913),(1900,25390246441303524990058502),(1901,51682885648403),(1902,9371702663459204046949),(1903,255042852133805447216663412740),(1904,2089320949107548762807283214237700),(1905,4649011904371877331020),(1906,66498779337646440900370566),(1907,20771215885574268217015515326938398724),(1908,563017029335531597),(1909,10773348927599706152964),(1910,110016824845891428028088388),(1911,9408852905719624155286),(1912,106114214838422),(1913,1139534415213011140),(1914,3984965149813551570985),(1915,69826371084375),(1916,8302034716959037333646),(1917,30830486416546749686530052),(1918,38386900045993434027507756),(1919,4464566973385440542788),(1920,1022438075987951764),(1921,53332622811168),(1922,4575224926977527496780),(1923,37480131907821365780660300),(1924,2109625644048246373605766527623172),(1925,3837386691974174941191),(1926,21103746020740325405992516473046843396),(1927,130857387729065),(1928,8412679160296561352741),(1929,628944875140655635248625090734),(1930,901257829137551587253078556713),(1931,1071984268623061157),(1932,30224768984008543076139012),(1933,2140029502325107515398),(1934,1139541563179376841),(1935,122060287959187),(1936,1139538264443191472),(1937,454892702778335252),(1938,1148557006153957565),(1939,8560118009301034123397),(1940,139104060407987),(1941,14227513365),(1942,71939646596761015184359593),(1943,14161494171),(1944,3542193746401240399948),(1945,572004986935435337),(1946,105565801316527),(1947,454896551270432813),(1948,103366241099940),(1949,1783478785128718412),(1950,1648378493358686257),(1951,9408695262687685582998),(1952,1148555359906676908),(1953,222854899623056136557652131844),(1954,959366238378991749),(1955,3726656680787848798228),(1956,963883583378350217),(1957,1071983720276967590),(1958,30830929165428868883472390),(1959,53332488618001),(1960,46732801130504),(1961,2804229396313730621446),(1962,8302034738402198470798),(1963,4095636594410358423596),(1964,589329282504707858800415850583),(1965,71335183677961894102401192),(1966,544975690307805222),(1967,53330676531248),(1968,9187491977934352736390),(1969,9335065929974877429893),(1970,995365343147515969),(1971,121501739794500),(1972,104465752727718),(1973,51683154124870),(1974,468429893160902701),(1975,33551012259561783922475052),(1976,680100174420918345),(1977,1842007985816510510),(1978,4685936917166730846270),(1979,31131795439656287464644612),(1980,31435871794169839217975337),(1981,3837161484502867968005),(1982,104465551376407),(1983,48518931464355863955035419908725972996),(1984,161082346160172),(1985,68726725238869),(1986,468414496642506788),(1987,1035941177416278183),(1988,90713736257586),(1989,69827377856572),(1990,162179173105668),(1991,257522661627091286292695138308),(1992,2576175538225075449395465706487852),(1993,454896551270432809),(1994,4058752127208505663561),(1995,572010485164728400),(1996,50583374045252),(1997,46733808074805),(1998,116004651442196),(1999,1035941177416278159),(2000,454910297112125460),(2001,454910297112125493),(2002,106115221553312),(2003,810742502202318997),(2004,55528894382085),(2005,27203708975707365268570116),(2006,32989308690468),(2007,572024229798330447),(2008,572024229798355023),(2009,97925795618181276882059300),(2010,454910296508039221),(2011,2535558722512147150374194114510852),(2012,68725584339012),(2013,563005484866117705),(2014,572013783632502857),(2015,3173078699497383575556),(2016,3837377666631099293704),(2017,5963328036398969960842355181682711),(2018,140199880605846),(2019,3837377684775725506565),(2020,4464575992130506661895),(2021,15053115173532513001548),(2022,3837359658831538552840),(2023,180754056774254434498985984009),(2024,69826370871355),(2025,1842033274382549031),(2026,88859885123832280323784710),(2027,68726725271643),(2028,423388948346871841),(2029,68726724976693),(2030,139104060407869),(2031,104465752727702),(2032,963883583378350231),(2033,108307734503444),(2034,106114684625056),(2035,1819524072808636460),(2036,563017029469773901),(2037,1837529676902924359),(2038,31435797935129352399659049),(2039,554003234286264358),(2040,15052980065543490486348),(2041,468430992672546863),(2042,954875284611965065),(2043,8191250673024153862279),(2044,14647097629632178044934),(2045,47831507435527),(2046,1012666387416853835611963015172),(2047,807168341448865030987638505513),(2048,3837233542096905895941),(2049,9297974255951700541564),(2050,2109586019993425021087377302634500),(2051,15089900570890291265540),(2052,1010189298707624892906248667140),(2053,97867676172414),(2054,14905261974123822055442),(2055,2576123539604900290107608309866500),(2056,68726724984891),(2057,123315119465542951681663035),(2058,441403896880578610),(2059,572025878461669447),(2060,572025877991931983),(2061,653654103805690740181764718596),(2062,614088385079247602024996962440),(2063,17114652897),(2064,12839492374438441771084),(2066,1520409198916588647792612920250738176353406503723299143684),(2067,68725584339004),(2068,17114833127),(2069,16980435070),(2070,980486898272281048092235907116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c20a8a1517d1 0x318442e8ee70a6a 0x1dcc5fa839d0746 0x40439787370ef2) (w 0xcec5ac80cb01aa 0x3a407580ed0632 0x9bc24188ef099e 0x10c420043198206)) (q (w 0x3ac6b38d470e9a 0x158c3cf4b59899a 0x1ba429c87ed0eca 0x17a435850238b22) (w 0x752817c2c5007e 0xb320eac79f1a2a 0x204c3b087350166 0x1ab435286f50ca2))) (q (q (w 0x10ec2b185ef2006 0xd0c117834103aa 0x13340749023109a 0x6ac103817b0b22) (w 0x313400b801f035e 0x36047fd841316b2 0x120c2528103094e 0x3f1444d40b38632)) (q (w 0x1e842b1876483ab 0x3a40598fd50ef2 0x5c00f81ab02f6 0x3fec252841316b2) (w 0x129c08183191b02 0x5c00f850f0906 0x360408180e916b2 0x129c2098ffb0632)))) (q (q (q (w 0x271a059c483094a 0x42421a806f00ce 0x360420980b309a6 0x40c24184a5094e) (w 0xb8c62c40b38632 0x7548028c15045e 0x10ec2b185f502f6 0x3a479d90090a72)) (q (w 0x1fb440c87310e76 0x1cdc3b98bf50e56 0x354067872f0ef2 0xf6c283826f01da) (w 0x143e26681010942 0xc3436b902f0691 0x40147758c150356 0x14bc3b0c567109a))) (q (q (w 0xc64283850f07f6 0x2fd424187fb01fe 0x1cbc3bc87370ee6 0x2cc06a8101019e) (w 0x143e137810301da 0x7440d7823508c9 0xffc2b0874d109a 0x13345ac8f3b1a8e)) (q (w 0x1dcc3ef87b30e62 0x9bc076872f0e6e 0x1fec07f876083a3 0x1de439b877317ea) (w 0x9bc07681010e5e 0x1d9660e889a8ec3 0xff4206859d0ec1 0x143c25181d107f6))))) (q (q (q (q (w 0x35418c81030906 0x2cc08080ff019e 0x10042b18be883a3 0x2fa2287c33b0a0e) (w 0x143c2518b590ac2 0xcec07680e90906 0x1d86630885c8a1f 0x14d450a84150945)) (q (w 0xfec24185670ec2 0x10342ce4be987fa 0xfec5f48ea10946 0x1cec3fd81d10a1e) (w 0xc6408184830e5e 0x3b406780d50196 0x317a0e8c0b301fe 0x1dd47fe873b1dd6))) (q (q (w 0x1b5c2f6871a8a1f 0x3bac60a83410356 0x1c541a347fb8ee6 0x17ac0ae86b103d2) (w 0x1fec0d681af201a 0x10d439b8efb0ee6 0xd043b7902c8ff7 0x3ffc0f1822b1dd6)) (q (w 0x42c3fd83a518be 0x143c3e784d3086a 0xd242f38c348ff7 0x30547f386d7007e) (w 0x17ac3584be9845e 0xd2c7bf900d0e2a 0x1cdc77d877317d2 0x1fee3fd805f020a)))) (q (q (q (w 0x32344018567109a 0x33c2878401081e 0x10d4137810301aa 0x141c24181d109a6) (w 0x3a8405984a10632 0x143c18c84d3086a 0x2cc06a80cf03a2 0x2fa6241826f0206)) (q (w 0x30d669a86db10bd 0x1cdc3bc877317e9 0x1bc1ce839f0e5e 0x159c1fe900917eb) (w 0x10041b387fa98b3 0x143c26984350ac2 0x316424180d5019e 0x143c40184d3086a))) (q (q (w 0x213424180d5019e 0x40c05981d10632 0x120c5f484a304de 0x7a40f281ae8ff7) (w 0x3ffa177c6d305de 0x1dc41d28c5f1dd6 0x1f3c3d287ab0e56 0x10341bb47718a1e)) (q (w 0x4dc085859d00de 0x143c3e387fb109a 0x2cc06a80cf03a2 0x2fa4251826f0206) (w 0x14d43b047a58906 0x120c137850f0802 0x120c26984350a0e 0x1eae06a80cf0196)))))) (q (q (q (q (q (w 0x10542b38a150ec1 0x134c21a837707fa 0x9bc28788030f8e 0x1eac5fa84830946) (w 0x35406784d30196 0x6b23d5c48304de 0xbba3fdc1ab1dd6 0x167437986fb020a)) (q (w 0x1dc420684150ec2 0x1f1c26980cb06ee 0xbbe19d826f0a1e 0x128c17783670801) (w 0x1e943d585571d42 0x74426984350a1e 0xc6405980d5019e 0x2124081826f0906))) (q (q (w 0x5c1e78d468167 0x5c1e789c68207 0x7462698109086a 0x1644177c0170219) (w 0x120c25384a51442 0x23bc6c081d08633 0x120c25284a70826 0x9747b682f08a1f)) (q (w 0x1d8643b814f04fa 0x1e7477b85ed13c9 0x3c523b8c75f182a 0x1e960a7827d05ce) (w 0x1e943d5c9331111 0x1ac412d87610ee2 0xffc2858efb0b6e 0x1d8639b87ad0a72)))) (q (q (q (w 0x53c3b8c6f104f9 0x3b5444447a59dea 0x1d823d6c88710fe 0x3b4252841301d2) (w 0x133c605881b0fee 0x129c1b588ef01d6 0x1e9442547618906 0x120c25287610f4b)) (q (w 0x217c7f3871c8ec3 0x215429c8ed50a16 0x1002510c84d10ba 0x3f540a48a210a5a) (w 0x40c6a3839d072e 0x1fdc3bc8761068a 0x3ac605872f0e6e 0x104c26788ef01da))) (q (q (w 0x1d8624184a5094e 0x794510cbcb05e1 0x21dc530827d04ba 0x304c2f6871e9797) (w 0xd041a1827d0f5a 0x12944778bcb099e 0x2f2e1038483094e 0x24bc354830b1c49)) (q (w 0x2fa643b8a610552 0x222443f82611069 0xd041a188ed04fa 0x5ec5e58be90266) (w 0x31340d581af0262 0x1d841b98017003e 0x120c25284a70a4e 0x2b523b0c8ef01d2))))) (q (q (q (q (w 0x403c3d588890d6e 0x35c06a887710fe 0x23bc07482bf0ec2 0x194a3b0c6c10166) (w 0x3bd40a7827d03da 0x23bc6b3881b1096 0x120c25284a70826 0x6b4107809a9797)) (q (w 0x1ac412e878b045a 0x14e403e813b0a16 0xf2c3f48fd50292 0x40c6a3810d073a) (w 0x1cdc19d8bcb068a 0x1de43b38d670fee 0x3ac39587470e5e 0x104c47780ed099e))) (q (q (w 0x1f624184a5094e 0x1e946a383971ad1 0x129c209807d0a5a 0x23bc07680eb094a) (w 0x1f65318483099e 0x96c107c3230555 0x6ac0bd884b14c2 0x35403384a7003e)) (q (w 0x23bc074876100fa 0x74203ec0b30906 0x12921a2cffb16b2 0x1f416584830f4a) (w 0x36041a243cb8166 0x120c25284a70826 0x1e721a2c07d0796 0x3fa420043cb8e6e)))) (q (q (q (w 0x1d1e2b085630d9e 0xd160598a630689 0x24e23b0c0b31095 0x79410782bf1dfa) (w 0x9f412d825d0686 0x5ec103876114c2 0x7c07481ab035e 0x129425381090826)) (q (w 0xd1406a8067189a 0x1b04059848300fa 0x10bc5a08fd480fb 0x1cbc75087791dc2) (w 0x3ac1b9814f1ace 0x129c26788ef01da 0x35c252852f0a52 0xe5c20043458906))) (q (q (w 0x3b40758d671a8e 0x7941038a208ec3 0x9f40d581af04ba 0x4dc3b0801f14c2) (w 0x14c41a28103021a 0x129425385290a5e 0x3ac076884b01ae 0xd1624188ef099e)) (q (w 0x2cc1a28a630631 0x35c18c407d80fa 0xb9c0aa827c8167 0x1c7c2858fea868b) (w 0x359c39b8fe70e3a 0x104c06b8373068a 0x21223b0c0ed01d6 0x2874155476780fa))))))) (q (q (q (q (q (q (w 0x406a3d2c35f03ee 0x134c0848107007a 0xb2a3a2c7451ace 0xea412f85b71b12) (w 0x134c084803d0e76 0x10043ea8d670f96 0x360425284130ac6 0x35c253836b06e6)) (q (w 0x1ee41884a1d8906 0xbce17582f29683 0xfba5acced51155 0x1ac25e5c62d08f2) (w 0x142c77b83a90bce 0x18e43514be987fe 0x5740d44bf58caa 0x304e17190109817))) (q (q (w 0x31661b683971371 0x1ac23f5c7eb0f0d 0x5c8004c8d858e 0x36260cb86049a2b) (w 0x389636687f10549 0x2faa77ac31d0549 0x2fae3868c190c92 0x6ba0d0c0130341)) (q (w 0x1d2278ac0130036 0x1de47ea4f7f8c5a 0x524173827c9f8b 0x3ff636a84009fd7) (w 0x3c127ffc1e7035d 0x1c7438f86d5086e 0x1e965fe87a4a003 0x1c6460484370fa1)))) (q (q (q (w 0x1c725fec6a914e6 0x166a801c6d70586 0x19dc5ab5005885e 0x11dc20450098c46) (w 0x16bc80dc46d201f 0x1f0c1cb8376a047 0x14e43f687f30f3e 0x1f443f447c38826)) (q (w 0x40b61cb839d0fe7 0x271c3de83a30b71 0x1bbc358902d06ee 0x1f52817c4130f86) (w 0x1782818c5350a5a 0x3eb2819c6550c72 0xfec8104fad85ca 0x129c2098d4687f7))) (q (q (w 0xb1c36c5021894a 0x13c0cc46d98a16 0x40de5568b60a06b 0x40e632a895905be) (w 0x40ee1b3839f18b1 0x2d744da82cf12b9 0x1b6c588903303f2 0x40fe60e88cea07b)) (q (w 0x1cea0fdc02b03f5 0x19dc391504184be 0x3f2e2b08fcaa087 0x1942822c17f0be9) (w 0x412637d9047882a 0x3d2e2dd86771e95 0x1dca825c2750df5 0x413e1bb904d8f8a))))) (q (q (q (q (w 0x1762828c6b30bb1 0x198c0b950538c46 0x414e2dd9052a0ab 0x2d6a82bc0f70551) (w 0x2eca82cc211041a 0x2cb47a046eb8dd6 0x2ece35486f4965b 0x10226c8c13f1b21)) (q (w 0x1f282dc47308ce 0x401c200407d8336 0x129425180cf06e2 0x20c282ec4831a3a) (w 0x320a82fc84d027a 0xcdc15150618646 0x41961298fe4a0c7 0x1292833c141164d))) (q (q (w 0x27ec444506994c6 0x41b60a08854a0d7 0xc7a837c659063d 0x41c61ae8363048e) (w 0x41ce31d81631c2d 0x380631d81631c01 0x3cfa83ac03907b9 0xcbc5ae5077866e)) (q (w 0xc8c0a0835ca0f3 0x41f617b8952a0f7 0xbdc18f895306c1 0x2e12838d07105fe) (w 0x255c17b8b5512a6 0x41fe19c8d8c970b 0x77c135811b05b9 0x3e242f04f3f9e7e)))) (q (q (q (w 0x3e2637b86490d52 0x56a840c75b1c59 0xba437d50838b9a 0x1cec01e84d2a10b) (w 0x4dc0678d670216 0x1aa413b50878906 0x422e1578766a113 0x1e2a6f2c6291bc9)) (q (w 0x221a846c2e105ce 0x3c4007508f81ae 0x424e06b887ea123 0x1bda84ac81b0ca1) (w 0x42662e69097a112 0x38261938e091675 0x178284dc1331061 0x217a84ec63b0caa))) (q (q (w 0x12940658a5f1ada 0x155424182652116 0x2cb636d8b2c9adb 0x41a284fc0d71101) (w 0x421a6b6c4831ada 0x24a4426506981aa 0x297c59689bc9253 0xc62596c2651c36)) (q (w 0x1d9c42e8b2d0196 0x422c6b685310aaa 0x95432281cc8633 0x37960b38de4965b) (w 0x3a477184350b15 0x35b429a85071266 0x3462843d08b04ca 0xc648434d19865e)))))) (q (q (q (q (q (w 0x2174597891e8633 0x35b429383192116 0x421e02e810a8633 0x215218cc3191095) (w 0xc62850cd6d0a62 0x155481f40b38166 0x2ce85080b3119a 0x104c4018e33094d)) (q (w 0x159e2838ee30ace 0xacc49986b71259 0x120c26980e9109a 0x3b8c21a87670aaa) (w 0x16346b685070a6a 0x1dac0ad48038166 0x1bd439585cd03d6 0x9e413e86a9003e))) (q (q (w 0x35c07680eb1f36 0xba42c5903f80fa 0x141c77184351006 0x14d4059858d0632) (w 0x79417848039ada 0x1da409d825d0136 0x43413d827d0f5e 0x5c00f80190fee)) (q (w 0x129c218843d07f6 0x35c16580010ace 0x163418c8d6d0906 0x61410a409b8166) (w 0xcfc17387770e6a 0x1fb412e85ef0686 0x9f421a843d0876 0x14e4086827b1012)))) (q (q (q (w 0x5c00f80011e0a 0x129c04d82cb0826 0x1f4241880301ae 0x163418c8d6d0a0e) (w 0x5043a8409b8166 0x2ce764858d1232 0x6164398bcf10c5 0x77a10ac1671e71)) (q (w 0x38b2165c333065a 0x26c42f43198b6e 0x50483e8fe48137 0x2cfc49c443da0f6) (w 0x1dde7ec85988acf 0x14c4293892910b9 0x21da3d7c7771096 0x129a3f6d08b0566))) (q (q (w 0x120c8348d6705de 0x166c2178ea09007 0x133c09b88099006 0x120c3bb87af11de) (w 0x91c79f47778136 0x1ebe192835b0476 0x3b843e78e410b35 0x4c408680171ace)) (q (w 0x120c26780ed18b2 0x41c442e492981d6 0x225400f8ee098b3 0x24bc12d818f14c2) (w 0x129c4948c591272 0x35c47780e901da 0x14c429487670906 0x26c3bb89ff0a5e))))) (q (q (q (q (w 0x166c02d83f09253 0x3b8444a43f1821a 0x120c49a863506e6 0x4d441b49359116) (w 0xfd402d8079021a 0xe54159888b126a 0x129c26783652076 0x23bc06b80ed01d6)) (q (w 0x27fc294852f1252 0x1d9c04d807d0906 0x127436084c509fa 0x27ea494c7770b1a) (w 0x23bc26781371012 0x26c24187771252 0x20263bc83188eef 0x1cec2e386d90d61))) (q (q (w 0x16042c484088db3 0x33f433f869e9253 0x1c1c20e82f9137a 0x316636d865b0e0a) (w 0x9ec13c8ea70db1 0x7e438646d9894e 0x3ce6501832e9adb 0x159e07482650acd)) (q (w 0x21724a3c0e9128d 0x251c4774f3f9daa 0x1a947f449478136 0xe8c74c85f11dce) (w 0x220c33580110792 0x63c394800f16de 0x24bc19b817b031a 0x133c35b826d0af6)))) (q (q (q (w 0x3b407587ad0f56 0x251c43f88ef01d2 0x1d9c3bb809b0906 0x1eac845884a8f57) (w 0x11e432286a08f57 0x300e2bd8c02928f 0xd6439890311231 0xe8c16f801f123e)) (q (w 0x96c464827904f6 0x41dc499818f048e 0x21ac44882b31de2 0x129c4fd852700fa) (w 0x40fa48cc3370906 0x7c8104ee785d2 0x9ec36c839d1de3 0x24cc0c7825b1192))) (q (q (w 0x24ce24184a7125e 0xaac463825b0db1 0x20fa36cc1bd0c7e 0x16c03c810d0266) (w 0x129c1b286d907ea 0x232471788c68db3 0x22841ce836b1fb3 0x246477389330db2)) (q (w 0x129c2678395066e 0x23bc07480ed01d6 0x127427e909313f6 0x26c3608483098a) (w 0x1f443587ab04de 0xb9c79b46d98eee 0x9ec37783169233 0x288c49c493384f2)))))))) (q (q (q (q (q (q (q (w 0x7c817493981d2 0x24ce13c827b1266 0x24e4511c2b31099 0x1ddc296893304b6) (w 0x26c47784a7094a 0x1eac3b380d70906 0x13142bd80b28eef 0x127425285270eee)) (q (w 0x1b6406b86c10906 0x26c24184cf0f56 0x23bc7738f3e8167 0x26c3d586d90166) (w 0x19dc125869a8137 0x15ec58f40b38c5e 0x7c1738f188db3 0x26e04d885e8eef))) (q (q (w 0x383c35d862f1479 0x16644018ea08f57 0x9947074803826e 0x383c35d8a3c9267) (w 0x10bc20049398c6a 0x166c5dd8f031ace 0x3b9e2ae80ff01aa 0x26c4d5855d11de)) (q (w 0x25a45324f198906 0x3a404d82651c4a 0x39c42ae884d11de 0x120c78c84a50a4e) (w 0x212c3b387ed0136 0x299631a8a3c8fdb 0x134c78ccd670e8d 0x1fb48368b269e6f)))) (q (q (q (w 0x1aec15147ed909a 0x1fb63f6884a9fcb 0xaa2817cc611199 0x26f40c483331ab2) (w 0x415a81fcb791c36 0x179c3f45069831a 0x404416486eb0d62 0xb2636787192006)) (q (w 0xf6a375d02d0d61 0x40461b684a70026 0x1d127a1c36d1e85 0x1f424184a106e6) (w 0x33c06a873a8e8b 0x1d163a281d0a05b 0x120c3a38561121a 0x41c604d86cf1fd2))) (q (q (w 0x29964278a6510b1 0x216283bc36b0a1d 0x3c078907b9266 0x120c8169007006e) (w 0x29925bccb79019e 0x100464085b50b6e 0x120c42b80d516f2 0xe5404d85630ac2)) (q (w 0x1002532ce1d2116 0x129c48684130e8a 0x120c04d85630ac2 0x2de60f1834c8e8b) (w 0xf7c0ac810503d2 0x10043b5840f18f2 0x215c816872b0946 0x33c06a839f2076))))) (q (q (q (q (w 0x158403e848314ca 0x1d9c04d8e1d0ac6 0x41dc3a241598fda 0x120c2698159094e) (w 0x104c78241598fda 0x26c06a8f188e8b 0x387442b4a6582b2 0x29942538f1906e6)) (q (w 0x1d9c0ac809b0906 0xd24162879a94cb 0x1de438b87110d62 0x21647e183270b6e) (w 0x1f424180ff10ae 0x129a388c0eb099a 0x2994388890d0e8a 0x3a48458e1d1266))) (q (q (w 0x1d9c3f6848302b2 0x26c2b185610aba 0x41c41e7810882b3 0xf3e24184a709a6) (w 0x2292388c37310ad 0x177c31f85b51c5a 0xb7c37a86490bc2 0x383c3888167042a)) (q (w 0x359c7a182652116 0x3a426680eb01da 0xd9403e86cf079e 0x104c3e8877f0802) (w 0x129c2b18561121a 0x3c1404d84830196 0x158448684130aba 0x120c06584a70ac6)))) (q (q (q (w 0x1d9c3f681590136 0x236c4de821482b3 0x84c33943cf91a2 0x1b3c29686ea8e23) (w 0x3546b346eb8906 0x1b3c7f4852d0802 0x23bc24184a70946 0x422c83d479b8136)) (q (w 0x133c477839d01d2 0x29960ac87670906 0x133c51c84370f35 0x173a3cdc09b0906) (w 0x1bb42db8be91836 0xf2c42b87cf0746 0x24cc06a902d10b2 0x3a43af807d1c3a))) (q (q (w 0x32c25184cf0086 0x23bc24184a7015a 0x306e2db8c808ddb 0x29943b3908b0dd9) (w 0x1fb40ac879b0136 0x2b42508bd88ddb 0x1ac405a8bfc8f37 0x24342968f4d0bce)) (q (w 0x3fa418784370f36 0x1d7c36788ed1472 0x23bc24184cf0086 0x41723cdc09b0fda) (w 0x215c1d185b71d0e 0x3a42418e1d20f6 0x133c250908b0196 0xf2c04d88ef0906)))))) (q (q (q (q (q (w 0x1d7c3b380ad003a 0x23bc24184cf0086 0x564376809b0fda 0xf3c6a4897497b3) (w 0xf3e49988d111b6 0x311c409864f03dd 0x3bdc2f386b10f32 0xc3c19f83410daa)) (q (w 0xe8c08690011e0a 0xdcc00f8019079e 0x149c3af8483002e 0x661328e250826) (w 0x1f3c3fb8be90a71 0x10c3af873b0796 0x1d9a0f7c483099e 0x3a424184cf0032))) (q (q (w 0x2f64486841303de 0x5644778a650f36 0x422c376809b0fda 0x660ac88ef01d6) (w 0x7be2418c2d2041 0x3ac0f780170a45 0x29943768bd90032 0x23bc24184cf0086)) (q (w 0xb2a00cc7ed02b2 0x6442541599c02 0x200c09b90048033 0x360a0f7c483099e) (w 0x181a1e7c0190906 0x7ac13b45238d1a 0x193e7f38b5a8a73 0x1bb638d8f3d068d)))) (q (q (q (w 0x21623ccc46d0b5d 0x1fa4358825b1c1e 0x1fb660383468f37 0xdac81d825f0dd5) (w 0x3fa42b0836d1e6e 0x62375c4830d9e 0x74404d855d143a 0x1b3c7f4848301d2)) (q (w 0x74604d84a10ac2 0x9f40f5801f2105 0x1e6a401c2e90dea 0x13347d986ad1c5a) (w 0xddc2878001003e 0x120c2ae81d1143a 0x1e7c3de87810fa2 0x12842b085631fd2))) (q (q (w 0xf3c37586cf0e8e 0x27ec03e809b0032 0xaaa0e8c4830032 0x38b444a818f02b2) (w 0x7c7d9825b0d5a 0x133478c80ed2022 0x2874287889301d2 0x6403e84831006)) (q (w 0x1e043ba83650aba 0x3fa43cf87bd0e8e 0x26c2b085630d9e 0x35c0e882b3079e) (w 0x15743a241598032 0xf3c04d85630ac2 0x120c00c89fb02b2 0x1cc481841598ece))))) (q (q (q (q (w 0x129c25180d101b2 0xb24401831083a3 0x1e843e8876f0f66 0x3fa4250852d2062) (w 0x10dc0e882130d9e 0x120c26780431472 0x34406c89ba83a3 0x26642528e3d2006)) (q (w 0x28e4021821303a2 0x1b3c47688ef099e 0x6404d807d0906 0x195482841d182b2) (w 0x3bda164cd350c76 0x1f0c1878d6717a6 0xdac1b684132002 0x133c04d8f33073a))) (q (q (w 0x1bae0ac88ef0906 0x43400f833f04f9 0x1d8407581032042 0x10c20984a10906) (w 0x16343a3c4132002 0x163400c809b0dd6 0x5644778483099e 0x21748368abc8dd7)) (q (w 0x1bac2c6884d0566 0x71a375c3cf03a2 0x23223b0cf2702f2 0x2af43d581310b36) (w 0x3f642948d688f37 0x133c7998395073a 0x104c1b6836b0906 0x133c0f787468f87)))) (q (q (q (w 0x10fa0f7c8ef0906 0xacc191897516aa 0x1d1e07488cd1122 0x225446d842f0f35) (w 0x20da3cdc3951e9a 0xfc480e813500f2 0x1b04262849d126a 0x133c021839506ca)) (q (w 0xc421f8c8ef0906 0x1ab412e8a731fe6 0x1ee4770801f14c2 0x24e43cd83a31d42) (w 0x14a4427804301d2 0x120c26783950e8e 0x1f0c0e881ef11de 0xf3c20986eb0136))) (q (q (w 0xfc4159801902b2 0x104c250807d109e 0x127436084c509fa 0x1f0c0f787470a52) (w 0x1bac00c88ef079e 0x27fc04d815903a2 0x56a00cc7670032 0x26e13c807d83d2)) (q (w 0xd7a0acc40f07b1 0x6442d41d199a6 0xf3e076873683df 0x120c4778ee7099d) (w 0x103e0f68bf687e3 0x14c452b44fd8426 0x1d1e46581370dd7 0x1d9e14489bd154d))))))) (q (q (q (q (q (q (w 0x7323cdc5271219 0x273c43f47b99e92 0x18ce31986c48f87 0x2cb2401c16314d9) (w 0x19ec301493580f2 0x273e23f85b29273 0x1e624ffc5790811 0x27344534a1d8af2)) (q (w 0x2996340869e939b 0x1c0e4de8703047e 0x176a596c5810811 0xe3a5e9c6550c76) (w 0x190c3654bd98842 0x2fa62aa88e48d97 0x3cea5fbce690bb5 0x120c7d04bfd8e62))) (q (q (w 0x176c0188e68985b 0xfa465e4c818bba 0x99c4a84d499c46 0x20c2133c289051e) (w 0x7e41b14951826a 0x5e26c1c1411692 0x1547fb4e698012 0xe8c2b184ce9d0f)) (q (w 0x1c0e23687029dc3 0x3b9e32b837d0bc1 0x2c766ce8b1d1901 0x174a6cec6630639) (w 0x33f43dc4f0584e6 0x1eac13588fd089a 0x1fb23d5c18f1c1e 0xd945da47b9861e)))) (q (q (q (w 0x2ed633586068fdb 0x2e6278cc39f1371 0x2b740074f37803e 0x3f0e01d85f29f67) (w 0x3f6629a852d12b5 0x19422e3c5c7094d 0x11dc1c74c37986e 0x396672c85969fef)) (q (w 0x41a800c3330555 0x11d435150058266 0x18ce15b8632a023 0x1a22616c0d71859) (w 0xe9476f501d88da 0x2ed61ca8bb49dbf 0x9ec810801f094d 0x417629789c6a077))) (q (q (w 0x40ec25384a50006 0x9ec173815aa077 0x482e507184f2 0x41de7c0815aa0bb) (w 0x41ee25387450949 0x298283ec7371fcd 0x1dde06b82790eee 0x129c252837313b9)) (q (w 0x111c20449dd8906 0x422e22b83d8a107 0x77a850c3c10c11 0x429638690a38cba) (w 0x2c7c33b8f1d1251 0x1acc5e94f1d8db6 0x1946b350a79a6a 0x2a12854c107021a))))) (q (q (q (q (w 0x24e40ef50ab80ca 0xaac35d826b215b 0x1b7480d50af8596 0x9f2557cd35155e) (w 0x10f2778cb991de2 0x7a4510443d8566 0xd6a859c2c32163 0x94c85ac65d063a)) (q (w 0x1b6c3d750b78566 0xf723d7c2b3170a 0x13ec36150b988c2 0x1c343248814a177) (w 0x112c22185aea17b 0x430616f881ca17f 0x430e315863711a1 0x43162db814f0ba1))) (q (q (w 0x369e3928da7063d 0x2e6a862c6492189 0x431e36d872308a2 0x1f0a864cbe30e11) (w 0x3aa444047c3873a 0x2c542d28b9ca197 0x4d46ee50cd85fa 0x1cce09a8732a19f)) (q (w 0x38c0cc80bb054d 0x39f2868cb4d03b2 0x15847a150d38c62 0xbdc12650d58ac6) (w 0xc8c09e8b0106c2 0x435e15a84409603 0x435c27d81411579 0xad436384c5093a)))) (q (q (q (w 0xa8c50f8d60a1b3 0x436e11082a8943f 0x213286ec0d70f35 0x25dc40550d9a1b2) (w 0x18f473e497784fa 0x437e3cd8cb08c7b 0xc7a870c6790c0d 0x65485750e38cba)) (q (w 0x439e2e584a6a1cb 0x1c1a03cc0790479 0x1454204423da16a 0xe3c17f8ebaa16b) (w 0x17642ed8033145e 0x28be2dd86550c46 0x1772874c2170c0d 0x1a6a82ac5d920aa))) (q (q (w 0x2d0c33b8e6321c6 0xe140b885dca1c7 0x43b675d838ea1d7 0x2d541af50ef82e2) (w 0x396471987cea1e3 0x1c2272cc483094a 0x3d3421b87190d9a 0x3964293852f0a52)) (q (w 0x15744d588ef0086 0x186c42450f38906 0x1a8a87bc85721eb 0x334c1be840908d2) (w 0x20b287cc5d90dba 0x260a87dc865145e 0x186c5aa88570cf6 0x231a4c1c60b1092)))))) (q (q (q (q (q (w 0x73287ec86b0c36 0x1acc87c50ff92a6 0x43e632a8b11196a 0x2a0276ecedd11ad) (w 0x334c4b24a818d0a 0x195458882f716aa 0x259636d860b1c56 0x4406440861b10c1)) (q (w 0x21d487c861b11ad 0x440e30590e31156 0x259646e896510dd 0x176c2ec82fd21dd) (w 0x21b42dd8655145e 0x1762877c60b1a8a 0x2f4c32a816921da 0x43e443650ed8b76))) (q (q (w 0x1acc4f1510590ca 0x19544ac8b110a4e 0x12945df880a93c7 0x441e86c885a977f) (w 0x31da884c5271d91 0x2aee62e81771576 0x3a7c885c31d0545 0x443615c8265031e)) (q (w 0x4b4092856f1225 0xbfc18f8a80824b 0x4424252431f96aa 0x43e631c90f89503) (w 0x94c1ad8e9f0639 0x11e45fa4e9f8572 0x408612f902097eb 0x442645090f9118d)))) (q (q (q (w 0x443e30d90f910ad 0x18540cd90fb1149 0x6424e826f221e 0x21e487c9100a1f7) (w 0x440c4b2510f8336 0x443c0658c60a223 0x3892889c01921f6 0x3a44b486b7055a)) (q (w 0x120c25288ef0a4e 0x444400c90fb221e 0x6430a819b2226 0x12740a08a8091df) (w 0x444c2aa8483098a 0x186c477855d2212 0x18540cd91110032 0x334c4c148ef8032))) (q (q (w 0x185447782f710b2 0x4412477c0190336 0x182c879860d216e 0x1294293870d0032) (w 0x260e1f8884b0906 0x2874540c65b0811 0xb7408b879b0e1a 0xd7c66986df04d6)) (q (w 0x23bc43581410646 0xacc62450f381ae 0x42dc6bc4c4984a6 0x43ce62490f2a16f) (w 0x21e443f8253216d 0x182c4c190f310c2 0x32aa4c1c8ef0032 0x26ac25283950a4e))))) (q (q (q (q (w 0x4414306886f07e2 0x42de00c860b0906 0x16642938ed10639 0xae41ad8d850262) (w 0x21aa6c2d0b704a6 0x23bc4c18d8520ce 0x351a4c1c9831d3e 0x2592177c97905de)) (q (w 0x182c88291030c1a 0x23bc4c180191892 0x5045f185ae92cb 0x120c432886b08f2) (w 0x23bc624855d0aaa 0x21224c1c96514c6 0x260e47789831d3e 0x23bc374818510e9))) (q (q (w 0x441c4c189650aaa 0xacc1ad4185a1b2 0x31240c2496584a6 0xacc0c48760830b) (w 0xd945f182c88ec3 0x298c4c1c48312f2 0x254c00c860b0ec2 0xbdc17f8b551092)) (q (w 0x441c0c288ef05fa 0x19ec5aa4185a1b2 0x245c12990ed0d36 0x182c3748b7f1106) (w 0x1eac4c188d091df 0x2e14098810701d2 0x6430584c50566 0x186430f90ef0c26)))) (q (q (q (w 0x35c24e83c90032 0x186430990ef11de 0x127488380190c3e 0x334a477c1850792) (w 0xc741ad8917996a 0x317415682fd02da 0x9945c78abb12a7 0xbf40cd8983855a)) (q (w 0x59c58e4abb91de 0x443446c4b1d8572 0x182c58e88d30c1e 0x127455d887103de) (w 0x23bc17e81850792 0x443446841efa1b2 0xf2424e90ef163a 0x182c30c861f05fa))) (q (q (w 0x23bc0f780190c26 0xc947924185830a 0x1a6c36e8cac83df 0x7e40f88ebb1622) (w 0x16ec2ed8f5b0bb2 0x185444988950caa 0x23be305819b0c36 0x42ba55dc3af21c1)) (q (w 0x6144264b1d81d2 0x2ce32e80b2830b 0x1a624e8c37d13a1 0x77c204867b08d2) (w 0x19545888cb50dba 0x1a6c1f090e89893 0x31244de867b0d32 0x16ec72f85d906fa))))))))) (q (q (q (q (q (q (q (q (w 0x187c30a888b112a 0x38da1f0c6550c16 0x31264a286770cba 0x77a6c2cf1d11c1) (w 0x1acc36f809d0cf6 0x2f0c3844f1d8cba 0x61409b8f1d1787 0x6142ae8137195e)) (q (w 0x1b741d78408995f 0x196c5f187091956 0x32ac5f1870c9957 0x120c8698caf2126) (w 0x32be29f8cac9957 0x38da655ccab10b5 0x1c2486e88890cee 0x27ea78ec65d1e3a))) (q (q (w 0x251438688890a4e 0x233a4fdc4831e3a 0x361486989fb1892 0x309485249fb9956) (w 0x312638486b30dbe 0x21e424180d717c6 0x18b445349fb93f6 0x27ee4fd8be38c56)) (q (w 0x32ae16f8aab1095 0x361632e81f30d35 0x27ee4fd8cab10ad 0x1a6a655c6791b25) (w 0xb7c5554d93842e 0x3c963088bbe9e3b 0x120c46b88dd01ae 0x2e6c14886bea14b)))) (q (q (q (w 0x39742a585150a2e 0x1b1485286db0e12 0xa462c685bd093a 0x229445590c51289) (w 0x429630586411146 0x42de45584f9119d 0x35c85b86db2191 0x429414884830d86)) (q (w 0x14545cd429193f6 0x13e432e832f0a96 0x1b0c4a28e5d0e12 0x21e444486410db6) (w 0x612148c49d0522 0x8844db4f659eca 0x26de0ef82cb0556 0x3a3608380e91d1a))) (q (q (w 0x26da629c61118a5 0x390c20480e908d2 0x196c35b86dd0dbe 0x3d9438687090cba) (w 0x131424e858d09f6 0x3c944644f658d86 0x429606b8483118e 0x13e44518f251149)) (q (w 0x1b0c7b280d7214a 0x35c5df4f258906 0x182c32088a3177f 0xa444fd84831e4a) (w 0x4dc2ae8bc29e4b 0x15747464bc3830a 0x1c3432e83f1026e 0x1adc36f8a570a4e))))) (q (q (q (q (w 0x21fc2ae81371786 0x19040c286c309f2 0xa461488f2510f2 0x2f0e07680eb1de1) (w 0x3c7484f8137020e 0x3a360c282df0906 0x35c4c78ed5118d 0x2aac4514f25a16e)) (q (w 0x3a3479286c30c82 0x364a555c29105be 0x2f0c7214d938442 0xb7c2418f1d213e) (w 0x390e16f898e9787 0x3c7445184f9118d 0x190478e88a29d1b 0x2aac5e18e8d0d86))) (q (q (w 0x1c92148c84b0522 0x38dc197867d216a 0x2514384865d0cb6 0x1a2c71b4aab8db6) (w 0x18442418bbe8d17 0x2f0e12f827a977f 0x27ec46c8e43177d 0x35c148888511a6)) (q (w 0x1a8a148c291110a 0x176c1f589fb83e2 0x16ec6aa83eb9eb6 0x35543618ec30c6e) (w 0x17625dfc6370b76 0xa421f5c63707d6 0x5ca721c0d721be 0x38640fc81990012)))) (q (q (q (w 0x41c2a580e91dce 0x12746718c1d0a2a 0x295c4444ce39622 0x21fc09b852719c6) (w 0x1acc35d8a63030a 0x390c43c863d07d6 0x18dc6588bbf0d86 0xa461488655093a)) (q (w 0x295e7ad89fb0bb5 0x338e7ad81f10bb5 0xa46424829110b5 0x2372345c65d0d15) (w 0x215a721c8d71ef2 0x1a2c38285271d52 0x18ac3058e430db6 0x13141e4858d2176))) (q (q (w 0xc3456f4e43893a 0x430a746c71d0e32 0x15742418fa111ca 0x163485d8e4301ae) (w 0x390e24e84c50792 0x2224293868b1229 0x390c44187c32196 0x131424e90bb0c56)) (q (w 0x163414883c90dd2 0x245630e8fec8f87 0x77a721cd3b0d35 0x1acc36f8ea9984a) (w 0x23447b889b69d87 0x3c7636f86b71d86 0x89c315819315cd 0x115478e86950b52)))))) (q (q (q (q (q (w 0x11b42bc86810122 0x196c20481df0596 0x1c3436e86df0cba 0x231c84f879b0e12) (w 0x24523cdc483185a 0xa443cd885705be 0x298c579479b8f86 0x3a4a3cdc2910f36)) (q (w 0x1acc2ec85db1d76 0x1f0e31b86551622 0x19542418a631d65 0x32c424e87c30e02) (w 0xa443cd83c90e03 0x245661688608f37 0x1e6c48a870110d9 0xa4642d82910792))) (q (q (w 0x2e62380c6231aa1 0x15e42d4479b86ca 0x2002573c467122b 0x116c2cd4af38596) (w 0x1ac099810c9aa3 0x129482e84a69d67 0x1acc7ad4f1da076 0x17c0854f258e0a)) (q (w 0x16b457689029ecb 0x2a3a7b8cd2b1da6 0x149c71c4f79826e 0x40ee16783029fdb) (w 0x29b282ec1952001 0x177a331c6631ada 0x1a145724a6d83f2 0x35b60a482768d0b)))) (q (q (q (w 0x31e06385210935 0x148613589e105ba 0x4282852c0630359 0x23e048808f044a) (w 0x253a112c02d17a9 0x9947a2494f89da 0x3d162738f6297ab 0x3b9a499c2af1265)) (q (w 0x18b455d4ee78c72 0x274e30889d29577 0x32aa130c13f04c1 0x161c61e4cab8c5a) (w 0x315e0f38c569ec7 0x2e124abc2b312ad 0x1c3c2b34b858566 0x23e10f808e8acf))) (q (q (w 0x38926d2cbf51b49 0x18bc3d54e258d6e 0xf861f088ee8f57 0x40a766c60f1d99) (w 0xabc81f4103807a 0x11061588440a07f 0x297414490d11975 0x213a52ec2650562)) (q (w 0x16a265dc2910882 0x430a850c56f0a7e 0x33aa85aca0d1f42 0x297485a8b1301d2) (w 0x12741588ac5156e 0xb2c1514a5d8906 0xa4452e8cba99d7 0x1b7c8514a5d9d5a))))) (q (q (q (q (w 0x21265dc7090e1a 0x297442d50b58266 0x42de35b82aa94bb 0x38bc3d5844d1fc1) (w 0x414438547ab9e1e 0x229a7f0c52706ca 0x19ec4de5051951e 0xe3c23b8ebb0d32)) (q (w 0x16ec38085d902e2 0x38da85dc6550c46 0x1d2c5558c019802 0x1624341846aa18b) (w 0x432e0a6827aa193 0xfca220c4410521 0x13ec75e44d789ae 0x127426284410522))) (q (q (w 0x434602d83f28883 0x216a86cc2f915b5 0x2b8c42744418882 0x216458982b121bb) (w 0x297c07481df19ce 0xac413289df21b2 0x110452e80cb0906 0x391414844418522)) (q (w 0x1e2148c85b0882 0x3ab4148407988fa 0x6240e6429190b6 0x386c17c89bd19fa) (w 0x29764de82668883 0x21ba722c82d10c9 0x437e715886d0c1a 0x120c4bc8fe10949)))) (q (q (q (w 0x3f8614880190c16 0x438643586151191 0x2162874d0f70031 0x43be42490ed8c2a) (w 0xe5410c8f7d0b15 0x65433d86070d42 0x21b27bec0190c16 0x39164168e450c32)) (q (w 0x2372874d0e90521 0x291a879c8750c2a 0x1c7c06b8a47867e 0x10bc21b859b0e32) (w 0x43de241855d1356 0x396429785291e99 0x43dc24184d10086 0x3966241855d1356))) (q (q (w 0x28ca850d0a10811 0x15744d58be7086e 0x1c2c36681850906 0x32ac4e8840897cf) (w 0x32ac20449d18b76 0x395a881c6dd21f7 0x35c78e4e578caa 0x179477b87190d52)) (q (w 0x120c2ae89ab21ee 0x15bc2d64f1d8032 0x2dc442f50f78a7e 0xa4400c860b19c6) (w 0x2dc687485bb0caa 0x397c4de8ec31cad 0x309432a85d906ca 0x364c49c51058b76))))))) (q (q (q (q (q (q (w 0x442630f88a0a20f 0x182c241910516e1 0x443687482910032 0x2b4021840d1a8d) (w 0x155426884cf0b2e 0x128c00e8365207a 0xf244918527094a 0x44346a290e121e6)) (q (w 0x16fc14880190906 0x274488450e1a1d2 0x395c5f386dd10d6 0x1c042f181e103f2) (w 0x17641b284a30a4e 0x182c87486550b76 0xa4487084830032 0x7e48828f5a83f3))) (q (q (w 0x182c87486550b76 0x7e624182910032 0x21224e8c6bb0549 0x7e48774be78c2a) (w 0x20320fcc2910032 0x248c34c853f0a8e 0x182c6a290f308f2 0x32bc382480d8caa)) (q (w 0xdf423c91030d32 0x16ec5b885d92176 0x64305849d101a 0x7e487486550522) (w 0x16ec7148700901b 0x4c4168812a96e3 0xd340ef84510616 0x86c3448453068e)))) (q (q (q (w 0x2fd434c822903e6 0x182c5b88d4508f2 0x32be16f870f0caa 0x351423c8ddb17e9) (w 0x278c6579105137a 0x43a432a81f9101a 0x640c2860b0906 0x2cc19741f98522)) (q (w 0xe542c540b39cc6 0x42bc51e80e9101b 0x278e00c860b031e 0x32be46b860d11b9) (w 0x102413e865b1fb9 0x129429388570b96 0x431c00c80d712f2 0x120c60e8581066e))) (q (q (w 0x18344414ddb8522 0x376c6574e299102 0xa4400c902b1c52 0x252e4a588c89bb7) (w 0x162c2678d671f95 0xd942098373204a 0x127406b8979094a 0x186430586c10906)) (q (w 0x39644508e578032 0x3f2e00c86190bc6 0x19ac155830b0e3d 0x3a430286070d76) (w 0x15744d584d1072a 0x182c241887f1fbb 0x231a812c18f0032 0x63c8128fcb1fba))))) (q (q (q (q (w 0x1ba400c860b0906 0xa440c28ddb03f2 0x9f416f8c489f97 0x25e425285cb0a4e) (w 0xa4400c860b0906 0xb44292502581ae 0x196c0ef89030812 0x1ae462487051efa)) (q (w 0x3b4c4f18ec30d76 0x2dfc23c8abb1312 0x64305818f204a 0x278e7e5829103f2) (w 0x427c85780e90a1d 0x6430584791312 0x63c14889e31f96 0x4fc4e74abb83f2))) (q (q (w 0x42d425288410a4e 0x228c24e80d709fe 0x1b0424184c51576 0x6144f188811f96) (w 0x396446449cf8522 0x273c71486190c1a 0xa440c28ddb0032 0x231c3098f1c93c7)) (q (w 0x38a44f1801911a2 0x6146ed8019139e 0x395c45249e38522 0x376c37486190c1a) (w 0xa4400c89cf1c52 0x29ca55dc9e30b1a 0x4c419f8ec90aaa 0x3ac17787771de2)))) (q (q (q (w 0x143c209852701da 0x184c84f8979094a 0x12742628abb11a2 0x7e40cd86c10906) (w 0x376c00c89cf1c52 0xbbe4f18291030a 0xd341148a110d45 0x9f40a3909c8a1f)) (q (w 0x3f8425382df06ca 0x1dde32a81f90906 0x1dda2f2c5e5099d 0xbbe42582ef01ae) (w 0x10223bbc0b310bd 0x316471b84510a3a 0x32bc767874b187a 0x6413287770b7a))) (q (q (w 0x1dde17781f90522 0x6430584831fb9 0x273e0fc818f0522 0x228449a9005107d) (w 0x644e788c70c32 0xabc14881850eee 0x7e449980e9031e 0x203465e418585de)) (q (w 0x3a40c280cb14ba 0xbbc0fc82af1266 0x40c21789dc830b 0x14bc08689ab0b36) (w 0x25e4083859901d6 0x20362ae8483026e 0x20fe42c860d10ad 0x6161488019030a)))))) (q (q (q (q (q (w 0xc407180bb0439 0xabc10a8e1d137a 0x12740c28167213a 0x1292071c2ef03f2) (w 0xe5465e8b8d1fda 0x24cc07484830b16 0x63c13282a30616 0x6160fc82ef055e)) (q (w 0xe540658cbd14b9 0x24cc074858b030a 0x1ddc0fc82ef055e 0x26f45e481de830b) (w 0x640c2883e8eef 0x183445241858522 0x184c46842918c32 0x3cb2148c2911146))) (q (q (w 0x77433d8e231e92 0x2c443818408926b 0x2f4c29f85470d66 0x38c0c28167214e) (w 0x1c22071c1f905de 0x158c77d41858d66 0xbbe27b86c283f3 0x2aaa381c85b10a2)) (q (w 0x398c33b832f1b0a 0x38c3168702939f 0x213c09b8a908e07 0x2154713885a93bb) (w 0x27764ee80e310a2 0x15144bbc14f12ed 0x21c44698f791196 0x18ac5f188b5110a)))) (q (q (q (w 0x1c0c07189dd0c16 0x277607581068e07 0xd1413e8157105d 0x390428484ce93c7) (w 0x1342508c7cd0fa2 0x28442848a9181da 0x434c4574a118fa2 0x43dc2044aab916a)) (q (w 0x2aee2d98e85083e 0x61a5c6c5450262 0x19541f541878076 0x13ea5e4c5bb1b76) (w 0x36ec32a8cb11d02 0x13142c68bc917a7 0x18941778aaa97c7 0x2f4c7138bbe9557))) (q (q (w 0x2efe31286551962 0x38c2628be31556 0x189c49b4aab8e06 0x414407188b50b76) (w 0xbc6994937826e 0xe044ce84f320aa 0x25625e9c5bb0c4e 0x2f8e311865516e2)) (q (w 0x22d449b88cb0a8a 0x24de3818aab01c6 0x2aae2a085490811 0x219c31282ef177d) (w 0x38c262893710e2 0x289444647038e06 0x65c1db8058926f 0x38c177893680b3))))) (q (q (q (q (w 0x222a177c7030c62 0x29c2318ca25151e 0xbbc3158631144a 0xad444842ef8e06) (w 0x18ac49b86c51c4e 0xbbe38180e305de 0x18c62aa8bcf1535 0x218c362c2b51589)) (q (w 0x15542ae8764926f 0x1c0c17789368ecb 0x1c0e18f891e85df 0x2d5449bc67b0d41) (w 0x130a512cbd704ae 0x2f5e1c58667005e 0x24da177c2ef10b5 0x18b46248b5506ae))) (q (q (w 0x31662a284791d12 0x9061af824103ed 0x2bca699d0291171 0x376e656862d1406) (w 0x32b46ed89b51155 0x115c69985410a92 0x27d42cc859d0aaa 0x9f2699c0e30a4e)) (q (w 0x31226edc34d0346 0x15747124e238c5a 0x389471188aa9c4b 0x376c16f87090db6) (w 0x41c03780e91a66 0x3ac45794d33821a 0x41c41a80e908fa 0x21e4699862d219e)))) (q (q (q (w 0x3072699ca8f1a66 0x27d42cc88750aaa 0x1b6c5b1890a9c53 0x1c24100870496c7) (w 0x149c5b188751c4a 0x41c0748af31c52 0x1b0419d82bf1a66 0x1d942cc4d3385de)) (q (w 0x28963168a248ecb 0x115c5e788ab108e 0x16642ce85550aba 0x1d963b28a8f219e) (w 0x2bcc2dd86270cc5 0x41c07489771126 0x21dc15f88ef1116 0x28925e7c6c1151e))) (q (q (w 0x398c455884708fa 0x1aa46544e298646 0xb7c1a982790d42 0x2d52720c62d1c46) (w 0xbfc3844abf957e 0xc8c72088011c4a 0x2afc12048018aba 0x20e41918257027a)) (q (w 0x20045128834957f 0x15742cd8457157e 0x41c02d80e91c52 0x2f3c54790cf021a) (w 0xbbc69987650a4e 0xbfc8728b548ecb 0x35a2400c62d1c46 0x1a422c83d3153e)))))))) (q (q (q (q (q (q (w 0x28944008864944b 0x3a4293870310ea 0x41c2cc8f030b36 0x1d944318631021a) (w 0x2d52318cd33098a 0x20c412b835f1606 0x4c453887038646 0x3052318c631026a)) (q (w 0x10dc7b7476585c2 0x135449f848911e6 0x15743af8f0309a2 0xc740ca8e049003) (w 0xb7c17f8b5504f2 0x2afe1158c22953f 0x376c76a908d1172 0x2c0e457888d0e6e))) (q (q (w 0x1514279847b0b85 0x170e46788ab108e 0x28fa423c54510a9 0x1ad435b82a70cba) (w 0x614384870d1a67 0x211c5e78ddb05be 0xafc07180671606 0x43407680eb01d2)) (q (w 0x19746bb48478d82 0xd2479489669607 0x151458182df0402 0x219c431886b15e6) (w 0xafc07480e3108e 0x211e17786310d82 0x1ac41a813f1ee1 0x2a3c43c84f3021a)))) (q (q (q (w 0x211c43d886110fe 0x211e083863101c6 0x35dc0c28d330e11 0x8ac4174af38a8a) (w 0x534152830b068e 0xb7c13c827d04b6 0x2bce7f5885515e6 0x15144bb8be31125)) (q (w 0x2144579889111de 0x3fec31886c1057e 0x212c17780e901c6 0x2bce071885091df) (w 0x428a581c4f31d7d 0x1c2435b86df19ce 0x134a5e7c5451aee 0x1abc12f890503f2))) (q (q (w 0x170c5e782df04f2 0x2bcc42a85e31daa 0x1bc7fd82bf0c62 0x23bc084806700d6) (w 0x3bea0fcc2ef0d82 0x97c48284d3086a 0x12044a142ef8d5e 0x16ac2aa890309a2)) (q (w 0x20d42a284f308f6 0x7e443d887f10f2 0x23bc084806f00d6 0x211c09880e30c62) (w 0x23409641f99092 0x189c4ce45c38af2 0x111405346278b76 0x42da423c08d025a))))) (q (q (q (q (w 0xd7c38481f7032a 0x18c6318885483ef 0x3a41918a9f03ed 0x151412048ef8a8a) (w 0x2b4c5e988408483 0x9046ce88a29207 0xb7c6bb89031606 0xbbc13d8279029e)) (q (w 0x424037806b00ce 0x3fec2a285e311de 0x23c2798f708483 0x2d5482e86bb024a) (w 0x1314074832303ee 0x2c0c41a408f8a8a 0x424037806b10f2 0x21242a28241011e))) (q (q (w 0x7e457986310282 0x49672482aa811f 0x10220fbc21903bd 0x7e635a86dd1286) (w 0x866744811f1dad 0x71a120c18f1a85 0xd4418e870703fa 0xacc70782a90d6e)) (q (w 0x217a177cb85031e 0xd46293885513ea 0x1662318c0b31892 0x31242ae852714e2) (w 0x2cc31888911136 0x4341148d108c63 0x4dc42a48ef869a 0x9f40a388ef1207)))) (q (q (q (w 0x28d48574b03831e 0x15742cd84571312 0x2c0c43f8889026e 0x3f72581c0b3031e) (w 0x21dc448889b1352 0x2cc31882df1606 0x315c2e840b3831e 0x23be55688ee8c63)) (q (w 0x19ac30388fd1409 0x1a9c47987190616 0x23a502c55d1fba 0x151462440b38166) (w 0x15144284aad90a2 0x23bc16f8aac9607 0x2ab2477c18f01c6 0x1acc71c4aad81c6))) (q (q (w 0x1c6c74488b8979f 0x28f4335844d1e92 0x8a40e48bcf0c06 0xaac82e830b068e) (w 0x1a443034bd3831e 0x15541ca81c90b5e 0x42448284d300b6 0x3a45e946918d5e)) (q (w 0x96c35481470d22 0x2ab416f827904fa 0x38c0c78b03098a 0x212c76a88ef0262) (w 0xaac3a98d8491df 0x4c43484753a15e 0x51c3a980e9020e 0x9e413e825b0d52)))))) (q (q (q (q (q (w 0x1d440c78c4905be 0x38c44685450b1a 0x2cc04788ef10ee 0xef61de84088167) (w 0x278a348d08d13c5 0x25b23a8c30f067e 0x1d4e0ab8ea706de 0x2ca477c41b0721)) (q (w 0xbba059c08f0c5e 0x4c408380e9153e 0xc7c3d742ef970a 0x21fc5028888863f) (w 0xc7c21e818f05de 0x23e04780b30c5e 0x250a059c0170ba5 0x44a177c65b1bd2))) (q (q (w 0x9ac15541138ec6 0x63c3178a04863f 0x250e12e82788f5f 0x19ac1858fe50c11) (w 0x135449f88f3072a 0x2ed449f496d89a2 0xb9c5bc827c953f 0x7247a48606955b)) (q (w 0x16bc3cc86970d1a 0x33f474a4b798c5e 0x1b7430186790812 0x2f4e31786b30dbe) (w 0x42bc41880e91201 0xf02480c131027e 0x148c3cc8b791cd2 0x804480862f0b5e)))) (q (q (q (w 0x63c5e987090e0a 0x15142aa84c50c5e 0x213a291c3c90b7e 0x15142aa85231dae) (w 0x151455788568a47 0x2abe2798dde9203 0x148e42a85231201 0x1adc3668ca91eb1)) (q (w 0x1fc636687f10d66 0x42bc0748a9f09a9 0x63c3f887050cba 0x148c42a85450c5e) (w 0x8d46c888308a47 0x187c0a7806f035e 0x216c4268857109e 0x8d40d749019092))) (q (q (w 0x3ca434988fc953f 0x2f8c76b890096f3 0x10225e9c5450aaa 0x1fc43824ca9870e) (w 0xa74204817b0cb6 0x240403785790ade 0x1fc642b8849109e 0x86409081970551)) (q (w 0x1fc476b8e891052 0xafc5e9854517c6 0x148c42a808f0196 0x1ebc090c0e310a2) (w 0x195440a88568a47 0x242430f83650c92 0x1fc6280884f0986 0x8bc60a83cf1001))))) (q (q (q (q (w 0x1fc471182df069a 0x213453883510ebe 0x163438784c51092 0x4dc1a443cf8aba) (w 0x148c1e7885a9003 0x23c06680d30196 0x48607188510242 0xf7c1ee83691e31)) (q (w 0x2dd421b8bac879f 0x3c32291c4d5127e 0x122477b897b061e 0x20a62ae84591ad2) (w 0xf3a480d06d1709 0x15842b1906d1c06 0x1cbc7e243cf8aaa 0xf3c29180ed175b))) (q (q (w 0x53c14e81af040e 0x213c416885700de 0x21545818c5917c6 0x34c2f180e31092) (w 0x23c0908901019a 0x2406098810a879f 0x388c502819516a9 0x163426287f10c5a)) (q (w 0x4c409a87028fe3 0x21243f885270b32 0x32c1e787af0aba 0x38c4288121011e) (w 0x4141ef412190b6 0x1c0e3de8378879f 0x3d923d7c40d07b5 0x3b467847f181da)))) (q (q (w 0x486090884a9607 0x24fc268821311e5 0x3ab409045238a46 0x2f4e27a8854927f) (w 0x166a5f1c1211b76 0x3342ae8fcd1052 0x1bc30e882981a6 0x2124538884f10ae)) (q (w 0x18747ea4c59909a 0x2efc62c4cf1829e 0x13145f18dbb09ee 0x1b1449f808f0242) (w 0x23e07188510242 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(12,66527433515093),(16,1026920227353051177),(17,7674638256168252850309),(26,505138779740014902056903049349),(31,69826370846779),(44,127007083077767),(57,9150449856153273024662),(60,905319743711608977),(62,10773348932546904498180),(66,40134322061329),(71,9335092931775525740597),(73,113260906021007),(74,1004420927289540672),(76,3099287204209620992004),(77,722987208043732520057752944644),(78,9187550532977523703905),(84,8301827554674377588872),(88,563007134804353069),(89,3837377684772436910085),(94,999887088206897294),(99,117661972979867),(100,75868175800576053846638739),(113,16979255381),(114,14228553877),(115,8412688192242479177875),(121,1040455223477985427),(129,3689691127350883926025),(137,216060075130907),(146,6567788570246478528544),(172,3837341644433029382212),(186,1121513967375269952),(194,139103456428220),(195,1324114368627269641),(206,76472970796820940098805928),(207,1139527266910773394),(208,468396903785209861),(220,8707894634869595381927),(232,869299194305134752),(234,7084364967106554347584),(235,220455974060076),(247,140204712665277),(251,105015844151468),(252,9335183023565054787785),(253,98967322140813),(263,106114818818198),(266,125906699329705),(268,1013430876733251735),(270,101167217893526),(274,13221855373),(280,76170591758970140204089492),(281,35738154803217),(286,9335178507319365796016),(288,70126220951341722898866310),(294,106115355779217),(304,140202833838225),(305,1842004136921817106),(307,6936804533563708219540),(328,1035953272043544681),(334,3726571094801937383432),(356,1139536614571671721),(357,1564844),(364,124258908332187),(365,192970331111500),(375,9335043411976606294217),(377,563017030409134125),(378,106115557138606),(386,138551351550132),(388,1013431975908450337),(394,174830805057599),(395,4501460462632102674469),(396,88859885128368867581952006),(398,12953575596),(399,104466155356310),(403,495453140528439366),(407,17114325164),(408,140202632134828),(418,454899300049461268),(424,1144037465486188609),(447,70125667467949770584162437),(457,574473094970082798742581878982),(474,972895731106521223),(477,8191322758109539254407),(478,1040451374381850759),(485,2140056527769685770244),(487,3837283095438514462741),(496,76473007564168710230376489),(497,66498779337646440900501652),(501,616565474637103358606333870248),(504,4685909895568966721557),(507,8560262142083443769477),(509,1567320846489067599),(512,224306412503116),(519,4021678471983831351342),(524,1751951388109856789),(527,1139529467276435661),(540,38387453479846891496267846),(542,139103321989289),(543,869299194305118377),(544,76473118208637345113211016),(559,563003284902903825),(565,8781650092015966797969),(582,108312969494662),(591,118210252128422),(619,70125372288515545212649494),(620,140204444541154),(638,33551713172779043142451252),(647,71335183083413068291997728),(656,75566202618122521378521275),(657,38387158331941711673212932),(668,490925348289396781),(669,12839492372788973043793),(678,138553499295956),(681,53332622778385),(691,1148519072196460567),(692,140204712927439),(709,47834460635158),(732,213861857525859),(737,8301967182756507205777),(739,3726688205987186515988),(754,4095650118955552137298),(763,1121527714492768390),(764,68725651152941),(765,8302025743298780012704),(766,990910679572062229),(787,1040457422299799716),(792,2515276312909971341079932716826660),(793,16711999657),(798,136904567431369),(807,14905541237436853002284),(817,9335097462319832858797),(819,8560320698775009263749),(834,1148545463832322223),(837,140204713025769),(840,122105234316143551899140102),(866,16711999681),(868,1121522215726686392),(869,136903694680233),(876,140204511650017),(883,563017030140862524),(885,4686035998007800537120),(886,906210496653136089734894305340),(892,123616502437752869096587270),(896,129757876101284),(897,14315123807345938309124),(904,1648378493358686271),(917,213856219611140),(918,46732801212424),(919,216055242866692),(920,218254266122244),(921,53329065590801),(922,213858904293420),(923,222652312633348),(924,3318039),(925,224851335888900),(926,7748447747163028619411),(927,21762140573662811898560516),(929,3318025),(930,4575224926977527496773),(931,614085964017483046235933417537),(932,1148545463832068262),(933,140204712566957),(934,468418346611163177),(935,3252501),(936,314467297753792344709077827590),(937,3837377671029682503685),(938,3350805),(939,3186967),(940,3252503),(941,468430992672219143),(942,139104060145843),(943,69825297129531),(944,574473094121388438569734209705),(945,3219739),(946,14905261979071758606377),(947,58035486826500206619902100),(948,3350817),(950,3219749),(951,3252517),(952,4612176961917619044372),(954,3350821),(955,1139531664151920812),(957,3252519),(958,3285287),(960,3350823),(961,216057927548972),(962,1787960941393371154),(963,217707194990636),(964,1801471740275482642),(965,222105241501740),(966,224854020571180),(967,37782953708079925550268453),(969,1148555359436914878),(971,3350833),(972,1013431976714690720),(973,887255859863134228),(974,1819486138784964626),(975,213861052039244),(976,216060075294796),(977,220458121805900),(978,76472675527316921807798422),(979,104465550336023),(981,8523427204029648142505),(982,810717210481524788),(983,3837287601237500936200),(984,3187007),(988,572024227247915055),(989,12953395335),(991,468429889805295621),(992,3252549),(993,9335174023512558469308),(994,3318085),(997,3252551),(998,3318087),(1000,222657145061452),(1001,14757823148216879308818),(1002,217709342736460),(1003,218259904036963),(1004,224307217989731),(1005,216060880781411),(1008,9298285031266909667452),(1009,3285329),(1010,3318097),(1012,222108194734179),(1013,3763397025106856566790),(1014,108311895253074),(1015,3219805),(1016,47831507533831),(1017,3763586205431351590988),(1018,3318109),(1020,572025876515348512),(1021,722988418703555085364703068164),(1023,3318111),(1024,53330676531260),(1025,9335097462319832473769),(1026,3219821),(1027,1139531116745236680),(1028,118478567708927282362253318),(1029,3984965149811403989012),(1030,4685909891720541642772),(1034,3984965149812410720297),(1038,3837377668281373466665),(1041,140202833862860),(1044,21103604043870983707529816987643584520),(1045,138542827675701),(1046,1026930674324283433),(1047,18135842856281024290144260),(1055,126459139006569),(1059,62568921720526574835605640),(1086,954878033391034500),(1138,463922444504809545),(1139,463924093772251215),(1140,46732801212438),(1141,104465954152598),(1142,69827377741886),(1143,1026935627428962436),(1144,68726255427661),(1145,69825297276990),(1146,46733271195701),(1147,9408812373322977894601),(1148,463922444504735766),(1149,131401304367238),(1150,1071984270166614182),(1151,18135842856281025699545094),(1152,10804707336),(1153,15032918049),(1154,51682885394454),(1155,1130524467246309524),(1156,9335115471769868869780),(1157,140204713017564),(1158,50583374045204),(1159,1013428127551529110),(1160,7969952822025367494789),(1161,14631198875),(1162,1013430876934635727),(1163,1139536612759666865),(1164,454899300049502253),(1165,1017933926738911410),(1166,8006751685094735937600),(1167,140204712886460),(1168,1116981226327769152),(1169,140204712960220),(1170,8117432152838212714560),(1171,4649007398023202455628),(1172,17114587340),(1173,140202632233132),(1174,140204511576257),(1175,140200081932438),(1176,3837377681477190885412),(1177,127005741097110),(1178,4706091021030469692804887165108393),(1179,1044962121103048879),(1180,1044962122311000230),(1181,8523368657784919367830),(1182,1013428677844287638),(1184,968384434159108228),(1185,32989308690452),(1186,140204713017532),(1187,1071980419862626473),(1188,999917878962102407),(1189,8486529217774857560160),(1190,2875675),(1191,1040455223679312073),(1192,9664471073),(1193,139103590424757),(1194,8117540287063462060180),(1195,106115489931424),(1196,139103590645948),(1197,3320765255823988736044),(1198,140203773083820),(1199,1148557009240989885),(1200,959370087072440467),(1201,959366236432547972),(1202,106115624304809),(1203,101167016362047),(1204,1139548159443738805),(1205,1031448024021803144),(1206,69822255232231323395088406),(1207,31131979875570177766735876),(1208,105015844151461),(1209,139102986543292),(1210,855785096015585430),(1211,76472675126447617643716628),(1212,47834460618772),(1213,69825498669118),(1214,1139541563179573456),(1215,1139534415481462938),(1216,9335065933273479381197),(1217,1139516821214765224),(1218,46733808001044),(1219,1144045712428294318),(1220,1139538263033618601),(1221,572008835561537558),(1222,7416460413525734768776),(1223,454896551270359060),(1224,117110136283270),(1225,1017935026519163058),(1226,97317584117820),(1227,574469467639149514019320365076),(1228,69827377725500),(1229,572025878327337013),(1230,8560320698775009566884),(1231,1017933926403367090),(1232,103913848479780),(1233,8560262144832491298952),(1234,68725651243059),(1235,136904768684213),(1236,45633759518740),(1237,572010484829143110),(1238,83023128215684),(1239,201766424133708),(1240,4095636601008770613294),(1241,436900845800923153),(1242,140204713033950),(1243,8560226101190253183126),(1244,3320765255821304053764),(1245,2140029502323630850052),(1246,139100905971886),(1247,1067421839351357493),(1248,103366442524836),(1249,120411020517526),(1250,631416522428970897253002395718),(1251,30226466255621554296102916),(1252,554002134774620196),(1253,101167217803412),(1254,74960780054223979448803410),(1255,140204712984807),(1256,124807321944214),(1257,463926291520200745),(1258,990910129817329812),(1259,81919790981188),(1260,70126147164337935236415580),(1261,486445941139333188),(1262,47830903455763),(1263,101167217688724),(1264,137454121795771),(1265,30527775292244086690578438),(1266,3837377660034230853670),(1267,12013912236),(1268,1139534965237235890),(1269,127555160891473),(1270,10133700616),(1271,563000536660975669),(1272,3726625148993387438100),(1273,40134926139414),(1274,572010485164728385),(1275,8412616123095850721344),(1276,1044961022799618244),(1277,1062977069368320165),(1278,869299193499615293),(1279,123710025187532),(1280,8338896708499991388338),(1281,130857454665901),(1282,8560329672983143260247),(1283,136904768676053),(1284,9408974512256620175567),(1285,71939646538214769784389806),(1286,16712007861),(1287,562985691106377760),(1288,8214628457660128986473914811646024),(1289,140204578291884),(1290,69827377856604),(1291,67626139820052),(1292,414377898519330836),(1293,454914145604149268),(1294,123709823770784),(1295,69520355926840925075423400),(1296,4575080794195117850668),(1297,12416524352),(1298,314466089897991988142162911241),(1299,454903699237011497),(1300,3837377677628094857224),(1301,468414496642506790),(1302,972895731307806868),(1303,626467483794048822777889587368),(1304,8412616116498780954676),(1305,38387896237737305700835372),(1306,10133700628),(1307,563017029805252677),(1308,69827377872990),(1309,855785095948501142),(1310,1044962122311188649),(1311,69823804956923239918264470),(1312,1040433780048076967),(1313,68725181653069),(1314,136901345706132),(1315,4538191810746502094868),(1316,563009333223923732),(1317,68726725247027),(1318,106115624247446),(1319,468414498119122985),(1320,10804690952),(1321,68725651431484),(1322,563003285440069692),(1323,71335183677961895981514920),(1324,1139538264443338916),(1325,382843355278901268),(1326,9334881263145949929620),(1327,828761849185280148),(1328,46732801359908),(1329,12080291861),(1330,1062963875161702575),(1331,136901815607460),(1332,92368641007625),(1333,136901949825174),(1334,8707894651363545030829),(1335,486445941139071012),(1336,12885696545),(1337,69825297104947),(1338,436895898602676292),(1339,140204511707358),(1340,140203706245310),(1341,122606351818844),(1342,1126004373065261210),(1343,9999482902),(1344,139104127500494),(1345,9335178522163041173659),(1346,29139205685253),(1347,972895731106103391),(1348,563000534983155732),(1349,572010484829044787),(1350,436900845800652817),(1351,40134926139412),(1352,51682885648391),(1353,1026853703946412052),(1354,8191210135129613820046),(1355,1071986469257216049),(1356,454903698095939622),(1357,9371909852130196578344),(1358,137454121820307),(1359,3837215523849770246152),(1360,140203706269883),(1361,1040437078246555688),(1362,1013431976379195542),(1363,76169411045734638519992468),(1364,46733271146532),(1365,139103053717710),(1366,292763115857379348),(1367,8449622216635707891860),(1368,130857454641328),(1369,1121523864994226360),(1370,4058752127208035762198),(1371,16711983288),(1372,136904298913976),(1373,9335065932173967794336),(1374,139101174431904),(1375,571992889958408224),(1376,72241914774010535626440844),(1377,136904298897592),(1378,16711999672),(1379,1044962122512515238),(1380,1121523316177813670),(1381,1013430327178879174),(1382,118761685827731),(1383,3837377677628094578708),(1384,1148555359034204353),(1385,109960826789897),(1386,17114808545),(1387,869295895300382880),(1388,3099287203109908037636),(1389,8412562077158187901096),(1390,109413756452999),(1391,38387490413869084560539692),(1392,3837386689776091471910),(1393,136904298799288),(1394,1071984270167023791),(1395,1013430876934627529),(1396,121508518387858),(1397,106115557138609),(1398,9335065929974206242976),(1399,12953575601),(1400,106115490054304),(1401,16980279383),(1402,1013431976446255264),(1403,1013428677844263072),(1404,1121524414547656776),(1405,1040455769877504071),(1406,101167015452695),(1407,869295895099072672),(1408,139101174431889),(1409,47833655017479),(1410,1040435979876712623),(1411,896273507364388902),(1412,1148524020201046182),(1413,544758000333760900843413717028),(1414,1044962122310475847),(1415,1035937873579024425),(1416,139105000005820),(1417,463918595878494230),(1418,76472970675218802156044448),(1419,140203706310846),(1420,9408911461310067622054),(1421,1148524020201070752),(1422,1044962118687047703),(1423,140204511650014),(1424,1022418282630906004),(1425,127008962560166),(1426,1040432680938946695),(1427,12953493664),(1428,1135012671898640556),(1429,8449437547608159715461),(1430,140202699505868),(1431,1148557005885472949),(1432,9335183005970720981142),(1433,495453140528439334),(1434,9408852906269715611798),(1435,1017928977191755954),(1436,1148519072197345430),(1437,544992186539229222),(1438,463926292795432998),(1439,140200686035094),(1440,1842007436194955310),(1441,140203236270257),(1442,557139516457718221803860828308),(1443,8523409190730717511816),(1444,1013416031379914924),(1445,463918596079820822),(1446,14228299911),(1447,136901949825159),(1448,9335065929974743187604),(1449,1044961022799618249),(1450,139101174472878),(1451,1071984270167023814),(1452,1139534414205665352),(1453,69827377872958),(1454,140202632265900),(1455,1130533264211607716),(1456,9335115476717939490980),(1457,140204712886445),(1458,9408969986663807099028),(1459,65289853472986468395065491),(1460,1148519071996018838),(1461,32946549349750620708782124),(1462,2109620692289712716710386317246500),(1463,8486403092793753395252),(1464,71335183686970743228629160),(1465,14647106647829904506884),(1466,14647138180724011745284),(1467,7859141737249454235781),(1468,76473339781256855275593894),(1469,9371972920119112179817),(1470,1013431976714764495),(1471,8412616116501197168692),(1472,9298185943824139755625),(1473,140203236565161),(1474,139101174309024),(1475,1139534413736378513),(1476,990909030103941189),(1477,10256777037091996581897),(1478,1139534415280119841),(1479,846777897163571333),(1480,14315051745353585434628),(1481,4612172464368527310884),(1482,3136320334185749331972),(1483,455616642962588512647180361801),(1484,382843355748802580),(1485,140204712902846),(1486,76472970796818191319736488),(1487,752191854459879465),(1488,4685972948162437439538),(1489,4685972947612547407904),(1490,1026926828717899792),(1491,1040449725718405270),(1492,387322213545590788),(1493,387331009974255620),(1494,257522357292554423749882986500),(1495,118210453504178),(1496,14429986997),(1497,68726724984883),(1498,1044962118283944007),(1499,10805764116),(1500,53332421550148),(1501,572010485097603104),(1502,140204712845502),(1504,106115490029732),(1505,29139474219027),(1506,1148540514956067020),(1507,4021840617514677665836),(1508,76473745609631424151191720),(1509,8523409190730717511876),(1510,4575067281746565644332),(1511,1139535515060002990),(1512,140204712845505),(1513,136903762026592),(1514,117110136447109),(1515,70126147164368727669645445),(1516,995412079304810628),(1517,122609976590540),(1518,14967038156),(1519,454910296977907753),(1520,572024229395554336),(1522,140200686092433),(1523,92367097765991),(1524,1004359347591594057),(1525,626464157735272228321751769156),(1526,981902929958609095),(1527,118210855485512),(1528,14429642884),(1529,563003285440167968),(1530,1139536614907257008),(1531,574473397570472579475550011524),(1532,2662705),(1533,68725651497020),(1534,29319956398883712532529156),(1535,257517522770011703888121495556),(1536,1148557005885448364),(1537,1148557008301686965),(1538,68725651243067),(1539,69827176046639),(1540,1819488887564034066),(1541,5922721126019523290836145675747332),(1542,8707800048278948495422),(1543,9999482888),(1544,3542180230654153293840),(1545,68726725025851),(1546,1819489987478298665),(1547,3320778767723590647824),(1548,9335043396581295685780),(1549,3837386693624248025165),(1550,17114833118),(1551,16980361342),(1552,4575283472122610548780),(1553,571992890025566240),(1554,127558852821167),(1555,3837359659931050491912),(1556,2361444477154332344336),(1557,1040453574143418569),(1558,454911396825079861),(1559,25390246441303524251942918),(1560,106115490029716),(1561,999917329072070806),(1562,139103590645886),(1563,4021840609816753848364),(1564,9335097463419344232629),(1565,7379562373944026071057),(1566,140204712902837),(1567,140202632290485),(1568,688378080897443153892555792402),(1569,563007134804615245),(1570,869298094323663023),(1571,2324523968508660645906),(1572,1139538264577507516),(1573,468430992873758767),(1574,46731995906053),(1575,563007134804648013),(1576,68725651284027),(1577,486445391383175204),(1578,30528771529027799841030148),(1579,4575283464424686755886),(1581,3837386691975785865248),(1582,139101174407332),(1583,3837314625581896466439),(1584,139101174407316),(1585,17114833111),(1586,968379481457655872),(1587,11953868506667541897220),(1588,1135029716073300092),(1589,103908211408928),(1590,1148545463832150192),(1591,486445941273698372),(1592,990910129817288852),(1593,1513259508011958288),(1594,117270416639039205540323372),(1595,106115490029744),(1596,468429892825489444),(1597,567488191557648428),(1598,307037240588845604124800106500),(1599,96114288681857373589422126),(1600,70126147164364328548991125),(1601,140203236507838),(1602,436895898267099168),(1603,8781695141208057897161),(1604,1148544913740849353),(1605,468430992873545735),(1606,441397847553171506),(1607,1148548762098712766),(1608,999917878962176132),(1609,140204511576236),(1610,999917329072046230),(1611,4575211414528975290444),(1612,314465183056012789434441646124),(1613,50583642480708),(1614,140202632290476),(1615,3837377671030823256069),(1616,468430992873914404),(1617,563017029805285453),(1618,106115624304785),(1619,1148544912331448513),(1620,1031444175731146949),(1621,127008761307337),(1622,131407143452876),(1623,9371981942711529709673),(1624,9335174023513095176360),(1625,138553499295951),(1626,139103590383803),(1627,53332488609824),(1628,1824027674583752780),(1629,139102986404014),(1630,127006881996969),(1631,139104999669933),(1632,887266306096152584),(1633,1783495277937418316),(1634,436900846203641888),(1635,121502545084448),(1636,1004420928631717972),(1637,1121517267924459668),(1638,563003286044188704),(1639,140202162454706),(1640,9408965499558397796542),(1641,12953534641),(1642,999917328869679127),(1643,70126220933327874010955926),(1644,968391031363379333),(1645,972895731106570441),(1646,140202162454709),(1647,7969952822025031950483),(1648,140204712829133),(1649,71335183677961894102442152),(1650,9408979025202096021672),(1651,127005942497455),(1652,101167216721928),(1653,101167016542374),(1654,66801010733996155004666020),(1655,3837359659931050475552),(1656,727939574434774869486577188870),(1657,562985690770808864),(1658,4021863141561068068946),(1659,31435871794158843363450912),(1660,3837386691975651647561),(1661,4612154448320548937801),(1662,12483698857),(1663,1148548761762799785),(1664,1067478469435760772),(1665,807168341448901064183173947460),(1666,3837386682078973206596),(1667,12027664488512367419431),(1668,2990405),(1669,32946918275626545650696196),(1670,2211030262614319319231187575676989),(1671,4021863141561068118101),(1673,468430992672694351),(1674,468412297619251205),(1675,1765480330611507246),(1676,9408668237791587827881),(1677,1148538315999994054),(1678,55531511914501),(1679,5172564151737207253092909745405990),(1680,563017030878896181),(1681,1076486768202145926),(1682,101166210342935),(1683,104465952989207),(1684,8302034751047723458720),(1685,1013428677307343008),(1686,1035950524204638342),(1687,122604070322238),(1688,122601385640006),(1690,139105000005852),(1691,139103590645979),(1692,1044961021591658672),(1693,1067410293070250052),(1694,139102986404013),(1695,569517707998579934010404946054),(1696,69521204589670402100478086),(1698,1035937876733272169),(1699,30225949719762040749342724),(1700,8523373153686220300457),(1701,455593370328782586904215863359),(1702,455600322464023716252833472585),(1703,1044961022799421613),(1704,436900846203306001),(1705,463922444504834121),(1706,1121526065091354820),(1707,10134634628),(1708,1237124),(1709,972895731307823254),(1710,752157769398411337),(1711,1121523316177813639),(1712,8486358059002610696360),(1713,1121527164602982497),(1714,4575283472122610548773),(1715,224855966539780),(1716,28413077566733106960474116),(1717,1031445275377049801),(1718,270245118056177705),(1719,7121298999747664085137),(1720,869299194305118383),(1721,8449622216635707965641),(1722,1035925232349929606),(1723,1139540463198052540),(1724,1062977070509400240),(1725,563003285842878496),(1726,563000535318634528),(1727,1013431976379097248),(1728,52232909922324),(1729,1013416031379914917),(1731,1126026915805282482),(1732,1044962122311188615),(1733,990910679573217413),(1734,140202632265903),(1735,1013431976714756297),(1736,123709958094993),(1737,129757942767783),(1738,9408884439714182586569),(1739,140202833731774),(1740,4464440867097980248072),(1741,70126147096801536703266948),(1743,8449581680390569533588),(1744,70126220946839223790018693),(1745,17114456254),(1746,626467785877943291241995747504),(1747,9408979025751919280321),(1748,8707908163812835532964),(1749,972895731106570390),(1750,1121518367436087446),(1751,16711876809),(1752,9187347846801680384148),(1753,9335174021313602404500),(1754,972894631594926228),(1755,436884902143926289),(1756,1076417492459208774),(1757,16711999704),(1758,136904701681880),(1759,16711983320),(1760,1148541614534819985),(1761,999917878962176135),(1762,999917878962151559),(1763,1121518367436087431),(1764,1040453574143393927),(1765,136904768757975),(1766,1013430876934611104),(1767,71335183677961894706487477),(1768,1071984268623028369),(1769,1139528917520589001),(1770,1130525566757953671),(1771,123709488177287),(1772,1062977069368484009),(1774,22542136016913),(1776,1071986467646464175),(1777,8449581680389965119635),(1778,1040457421158785193),(1779,9408852908469007302810),(1780,139104060408019),(1781,8781695141207319584934),(1782,999919528296767623),(1783,562985691106394148),(1784,563003285440045109),(1785,1148545462221480112),(1786,1031442526463713481),(1787,1062977070777794597),(1788,1062977069301235887),(1789,9150634525732254580777),(1790,999919528296767638),(1791,1062977070777917636),(1792,125907236135081),(1793,1013431976714305617),(1795,7010510428019333283922),(1796,906210194384796718875747663942),(1797,9335065929974743187652),(1798,1148557009039925461),(1800,124806919143574),(1801,1139548160517439581),(1802,8781713156154913759408),(1803,1044961022799356068),(1804,140199679279254),(1805,103366241099924),(1806,125906229469332),(1807,106115221471255),(1808,563003284097843253),(1811,136904768757973),(1813,1035953266741813289),(1814,88859885128367218314510342),(1815,127008962560169),(1816,31435650401713008532832279),(1817,1842018980395655174),(1818,119859586490514),(1819,140204713033900),(1820,1139548159443722414),(1821,2535603286540910613948541442342918),(1822,563017029805056045),(1823,563000534513369133),(1825,71939646349011352927617092),(1826,1026930677478531177),(1827,436889300391763990),(1829,106115221569702),(1830,53332622835729),(1831,101166815166614),(1832,1067410293070250020),(1833,1040457422434017446),(1834,122060220809414),(1837,1148544913942175945),(1838,140204712763580),(1839,9335097462319832539309),(1840,1031442526463664276),(1841,140204712976574),(1842,4021858626415561875526),(1843,27204004159657838140555282),(1845,77077802650529023699435670),(1846,1130525566757953686),(1847,572025879535558743),(1848,563003285574426644),(1849,110016861820443817507520556),(1850,423386198426525717),(1851,8449599694789079015572),(1852,16711852233),(1853,104466155503782),(1854,136904768757961),(1855,563003285440184340),(1857,1130524467044843668),(1858,1013430876934627488),(1859,999908529421893767),(1860,1013430876733251744),(1861,4685909891720273322016),(1862,314473646016437503046470606892),(1863,53330676514864),(1864,4612122914324513988628),(1865,954875284611965093),(1866,1139538264174731440),(1867,1139534415213011092),(1868,544996034964398118),(1869,544992186538844167),(1870,544994935452770340),(1871,1139516821214765225),(1872,1837521980522930254),(1873,4464575992129231691817),(1874,1783494729120989230),(1875,454892702778163205),(1876,1044962122311090348),(1877,468430988847120391),(1878,2039977),(1879,1062977069368320145),(1881,35736879530001),(1882,16711614633),(1883,1126026365982359730),(1884,2990417),(1885,139101979844796),(1886,16711876789),(1888,995412079304810661),(1889,1139548710005170348),(1890,5839044627),(1891,56630687899667),(1893,4058752127208774099017),(1894,495452590638293065),(1895,1148557008368713906),(1896,139102986346669),(1897,139103322218702),(1898,17114833121),(1899,1013431976714739913),(1900,25390246441303524990058502),(1901,51682885648403),(1902,9371972902526926135401),(1903,31133160660864922755940356),(1904,572013783364026447),(1905,4649011904371877331020),(1906,66498779337646440900370566),(1907,125907840344228),(1908,563017029335531597),(1909,10773348927599706152964),(1910,110016824845891428028088388),(1911,9408852905719624155286),(1913,1139534415213011140),(1914,869295895099048086),(1915,69826371084375),(1916,8302034716959037333646),(1918,38386900045993434027507756),(1919,4464566973385440542788),(1920,1022438075987951764),(1921,53332622811168),(1922,31435797993673398306627605),(1923,37480131907821365780660300),(1924,2109625644048246373605766527623172),(1925,3837386691974174941191),(1927,130857387729065),(1928,8412679160296561352741),(1929,628944875140655635248625090734),(1930,468400752277233669),(1931,1071984268623061157),(1933,2140029502325107515398),(1935,122060287959187),(1936,1139538264443191472),(1937,454892702778335252),(1938,626468995062080377694524375208),(1939,8560118009301034123397),(1940,139104060407987),(1941,14227513365),(1943,14161494171),(1944,3542193746401240399948),(1945,572004986935435337),(1946,105565801316527),(1947,3136216737647807332357),(1948,1148548762434142399),(1949,1783478785128718412),(1950,1648378493358686257),(1951,17114603644),(1952,1148555359906676908),(1953,27203967239142594794635270),(1954,1139534415213011077),(1955,3726656680787848798228),(1956,963883583378350217),(1957,140203236565158),(1958,30830929165428868883472390),(1959,53332488618001),(1960,46732801130504),(1961,2804229396313730621446),(1962,8302034738402198470798),(1963,4095636594410358423596),(1965,71335183677961894102401192),(1966,544975690307805222),(1967,53330676531248),(1968,9187491977934352736390),(1969,140204712845493),(1971,121501739794500),(1972,104465752727718),(1973,51683154124870),(1974,468429893160902701),(1977,1842007985816510510),(1978,4685936917166730846270),(1979,31131795439656287464644612),(1980,436889300391763988),(1981,3837161484502867968005),(1983,1148544912062988454),(1984,161082346160172),(1985,68726725238869),(1986,468414496642506788),(1987,1035941177416278183),(1988,574473396463276071850569334837),(1989,69827377856572),(1990,162179173105668),(1991,257522661627091286292695138308),(1992,2576175538225075449395465706487852),(1993,454896551270432809),(1994,4058752127208505663561),(1995,572010485164728400),(1996,50583374045252),(1997,46733808074805),(1998,116004651442196),(1999,1035941177416278159),(2000,454910297112125460),(2001,454910297112125493),(2002,106115221553312),(2003,810742502202318997),(2004,55528894382085),(2005,27203708975707365268570116),(2006,68723436593188),(2007,572024229798330447),(2008,572024229798355023),(2009,896317492863058052),(2010,454910296508039221),(2011,2535558722512147150374194114510852),(2012,68725584339012),(2013,563005484866117705),(2014,572013783632502857),(2015,3173078699497383575556),(2016,3837377666631099293704),(2017,3837386691973973352455),(2019,3837377684775725506565),(2020,4464575992130506661895),(2022,3837359658831538552840),(2023,180754056774254434498985984009),(2024,69826370871355),(2025,1842033274382549031),(2027,68726725271643),(2028,37782363340203724858834988),(2029,68726724976693),(2031,104465752727702),(2033,108307734503444),(2035,1819524072808636460),(2036,563017029469773901),(2037,292763115857453076),(2039,554003234286264358),(2040,15052980065543490486348),(2041,468430992672546863),(2042,954875284611965065),(2043,8301989711202689261700),(2044,14647097629632178044934),(2045,47831507435527),(2046,1837538475210555468),(2047,4021858607171692167176),(2048,97868280283286),(2049,69825297096763),(2051,15089900570890291265540),(2052,140203236565190),(2053,97867676172414),(2054,14905261974123822055442),(2055,123709689569486),(2056,1062977069167222960),(2057,123315119465542951681663035),(2058,441403896880578610),(2059,572025878461669447),(2060,572025877991931983),(2061,15101280465),(2062,9372022476214332170414),(2063,17114652897),(2064,2028451434957481429006789376000004),(2065,1013431976714780832),(2067,68725584339004),(2069,16980435070),(2070,224855832305670),(2071,8265010639265697071200),(2072,1783494178157273166),(2073,1139536613296603300),(2074,1035923583082487951),(2075,626468994951359367653427159060),(2076,9335083946571133788180),(2077,864796144500637868),(2078,9408979014206577254596),(2079,139100369002644),(2080,1842001388075270148),(2081,140204511649982),(2082,4058752127206894723113),(2083,1639370194458026028),(2084,110016861721360227189096492),(2085,4612172457768235868181),(2086,2662693),(2087,10810242428942808555524),(2089,129757876101316),(2091,104465954029703),(2092,69827377356839),(2093,123709689569481),(2094,127005539819670),(2095,10805051408),(2096,140203236507841),(2097,140200082030758),(2098,12953395360),(2099,15101075637),(2100,104465954054279),(2101,9371756706652786171986),(2102,12953329760),(2103,1148548212476879039),(2104,722987208486467894123423760388),(2105,125909249401001),(2106,3837283095438648598535),(2107,30225285519868054475153412),(2108,17114579116),(2109,37480242588286357860892692),(2110,38385793133245025526792196),(2111,17114579119),(2112,88859885128367218314510359),(2113,131406270963916),(2114,563009333223759925),(2115,17593662578695),(2116,67623992074276),(2117,941309501624598596),(2118,1819489987679658030),(2119,1135006070466060309),(2120,10134536324),(2121,1008905279020638229),(2122,1837528578062385196),(2123,563000534983155748),(2124,37782953708079374922121269),(2125,9664208929),(2128,9335065929974407610572),(2130,3837251556495415623687),(2132,1842020078497988625),(2133,29139205758981),(2134,8560329705972452130982),(2135,1044962118687047830),(2136,4575080794195117850661),(2137,4575080795294830805029),(2138,40136536653841),(2139,138001461330070),(2140,3837359656632313847816),(2141,76473081517835373067698357),(2142,626464157734925425309504675881),(2143,1013430876330582176),(2144,6973337689753358082089),(2145,136904834859108),(2146,17114833077),(2147,140204712779966),(2148,9408879922918737887377),(2149,238718270792957957),(2150,626466576952132673365574328488),(2151,53329065574417),(2152,8560226109437932765193),(2153,136904701649097),(2154,314465485176818752197870370822),(2155,16711753921),(2156,9335079424828760301736),(2157,1076464776895651990),(2158,136904298659912),(2159,1035953269896061033),(2161,1148557008771539137),(2163,3874271165776117669908),(2165,8560320698774204096645),(2166,126451958226985),(2168,9334921800490532847776),(2169,9371981909726180876393),(2170,92367097765989),(2171,1139534415481471136),(2172,1139536613296578748),(2173,1040455773367926985),(2174,8412724196295184293984),(2175,70124818818631641123307656),(2176,8412526037911579992116),(2179,1062977070912258223),(2181,869295895099048102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd341a4830d1829 0x40ac047884a8243 0x24fe24484d0811f 0x2bec2674bbf8ac2) (w 0x3e4a57dc8f30e3e 0x19240a78a6f94de 0x2f8e69a8705118e 0x25dc40e80cb1711)) (q (w 0x20742fe827c98b3 0xe4470545fd829e 0x18e46ff8d9e8723 0x30ba688c6550702) (w 0x1c9a699c27d04be 0x2aac2c0891f12be 0xcac6d18ce10812 0x350e2a0840892bf))) (q (q (w 0x1b6c67089290e49 0x36760a78e9c9b0b 0x2dc632a862316e1 0x2c2a6edc6ab099d) (w 0x6ba585c4810d56 0xd6a6efc14f0c3a 0x177a6ffc2530572 0xbf474f4ced99da)) (q (w 0x260e17e89831c0b 0x383e32e81f30d3d 0x368c5964e23888a 0x361619b8d849c4b) (w 0x12ea714c6610811 0x35741514e419a02 0x1bc85c88309abb 0x213c15a8b01073a)))) (q (q (q (w 0x215c42486111cf2 0x39261038c289603 0x1b1658086c510b1 0xd4c35190830d35) (w 0x12cc2ec86b31622 0x2adc2a085490d86 0x1b1465886550c6e 0x2c0625985d88d8b)) (q (w 0x34d416486dd1951 0x12cc69b8ca88593 0x19546b18d550cf2 0x1b485c4d379b76) (w 0x9fc25985e09ac7 0x195431b8b110d86 0x339455b86db1246 0x339615d86c68967))) (q (q (w 0x12d46d886b70479 0x339486c8b9d19a6 0xaec55b82fd0576 0x3674464423d909a) (w 0x21fc465886b118e 0x316435a8be2973b 0x20561b2881497c7 0x339635a86490982)) (q (w 0x2f8c16f87090e1a 0x1c125f1c9770196 0x3e4c35a86ad1ca2 0x31660a7854518b2) (w 0xb7c6bb8ce50e11 0x15144bb80cb18b2 0x20b4672c85718b3 0xd5455d4d9d89e6))))) (q (q (q (q (w 0x27ac3a643558a8a 0x191c4418b6f1d9a 0x2214880888110c2 0x32c81c49eb90f2) (w 0x114434f4abb8982 0x394623687991b63 0x177e2ef8fa70981 0x287272bc1411ca1)) (q (w 0x299272bce5706ae 0x299617b8b5519a6 0x19f471b8e231369 0x396616883029c47) (w 0x12442a288751bce 0x316476a88d69cd3 0x15b458f4e699cd2 0x39a476e90df1d03))) (q (q (w 0x21d2734c65d0dfe 0x3a7e46b8edd18b2 0x196c73484090ad2 0x15144858e9e9cd3) (w 0x3a7c4444e699cd2 0x3ac61b28a4e9d3f 0x300275fc39d1576 0x19f471b4c018e96)) (q (w 0x300448f85410812 0x5da600cce10e96 0x99462e82ad171e 0x4c453f4e3785fa) (w 0x15142798e8916a2 0xbf45c48bea94ff 0x300a5c4c9690d6a 0x15e40974beb8a8a)))) (q (q (q (w 0x2fac42f4ec98122 0x16d469d87049de3 0x65433d86090d66 0x289c1ce8395112a) (w 0x130427983651116 0x115269dc54516a2 0x134c2aa83950122 0xb2c7644efb89a2)) (q (w 0x11b43408efb01d2 0x3cbc382865b0812 0x151435a84810922 0x2d5465d4ec983ba) (w 0x135457e8b3c9977 0xcac6d14efb873a 0x33f46fc81de9e1b 0x195435986df1006))) (q (q (w 0x2a0448448038c76 0xb444954a81900e 0x247c248856d1bce 0x3384204854516c6) (w 0x15bc72c85249257 0x124438287090cba 0x23726f3c5450dba 0x1a7c317866b1d9a)) (q (w 0x1c1436f8cfd1d2a 0x379c204865b08ee 0x151449588d71156 0xb2c834800e9257) (w 0x15dc81d87269bcf 0x151448f867d16c6 0x14345ba4b6390be 0x20843d08d67200e)))))) (q (q (q (q (q (w 0xda433a881f104e 0x173c763832706de 0x22ac46e85b7073a 0x182c3178c0311ae) (w 0x1a0434f86a10c92 0x10b43bb8205047e 0x15145b18ed108da 0x2d8c2798ae696c7)) (q (w 0x362c1c84ae78a8a 0x21441b43918a8a 0x1244541852496c7 0xb22541c5450dba) (w 0x30c08c48039006 0x26e2061c12d0256 0x119c2d449b98912 0x300e05d80e096eb))) (q (q (w 0x37e627984730b51 0x2d5272cc2ad0339 0x1acc6e74f198312 0x34d455b89591962) (w 0x1b1a658c6370caa 0x316443b4dcf856a 0x196c35a83909e3b 0x15141aa8d770e12)) (q (w 0x340435a8e0a86ab 0xa0406f8d770e12 0x1a2e3458e0c9e5b 0x196c34989150811) (w 0x1a7a706c8070a8a 0x107c0f98f598d12 0x3cd41c883030806 0x35dc38286b50dbe)))) (q (q (q (w 0xcec2a2868b1c1a 0xc0e27a8dbb0d86 0x12042368be90b51 0x13d42a28db31502) (w 0x245623689148d17 0x3cb2540c5451502 0x303c3454be98a8a 0x430c345cb8d00de)) (q (w 0x21b445184f50d86 0x38a46f48e0a971b 0x1352607c5451952 0x96c7c94db38aaa) (w 0xda47b68c209bd3 0x53c4e98f931d3a 0x1dda705c5b70c32 0x42ec5174e0d9da2))) (q (q (w 0x38a62368a64945f 0x23941088cf91d49 0x30bc3988ecd167a 0x9f435780af003a) (w 0x19244a282df1f26 0x3f247518e9d082a 0x16dc38780e3029e 0x102471189449d4b)) (q (w 0x12243368e0a9e5b 0x3d964728ecd0d5e 0x1de4718845d0f41 0x3b3484084890cda) (w 0x2a6c1ce88f911ca 0x1834262886510ea 0x3d944274e318b6e 0x38c4374885f0aba))))) (q (q (q (q (w 0x9bc04788589c63 0x41047054e319c62 0x10541b785610802 0x2e747518fc91eca) (w 0x233c047842d1192 0x43f44508be31556 0x1b043748e3110d6 0x2e7642b826f1b0a)) (q (w 0x1abc5f1c9191e35 0x37a616f8de89c17 0x38c644d89831111 0x1c3435a80df1c81) (w 0x2e2617e89691712 0x3906430898310c5 0x27ac2a982571069 0x2c522a9c877011e))) (q (q (w 0x16640988b15855a 0x14044268b890a4e 0x186c36084c50aa6 0x2e74718855d1c82) (w 0x260c44545539b0a 0x154e5ce855310f2 0x2c9c0658131151d 0x228443f8891205e)) (q (w 0x2e74374855310d6 0x24240088d008aa7 0x3ac0658ad90986 0x1bc547810b01da) (w 0x13142cc85270a02 0x4dc2ae86c101c6 0x2e742a9884910be 0x215c42a884f1b0a)))) (q (q (q (w 0x30bc29390bc8023 0x154e0718f030b32 0x29ba43fc95f1129 0x1c2448582df0c92) (w 0x3ce2484c6db029e 0x21fc3168e630cee 0x2424293859708ae 0x4302484c61b1d4a)) (q (w 0x317c0568553185e 0x25dc0658b0b09a2 0x38c78185990a4e 0x217a2a9c14f0c36) (w 0x155460f49099212 0x21da484c9091217 0x21244848e3112be 0x9bc6008e309213))) (q (q (w 0x3a0a484c0111212 0x260e4bb87050196 0x4d45328ca51061 0x165c22b8aab0646) (w 0xd9432489830a4e 0x23c42c8ea318a6 0x154c0a7826f0c36 0x154c53883c90aba)) (q (w 0x212a4c1c55d0792 0x15742cc85271cb2 0x4c458a884a94df 0x2134424898314de) (w 0x215442b80111212 0x260e7128c1c9213 0x2aac42f8589183d 0x154e09b855294df))))))) (q (q (q (q (q (q (w 0x1c247118b2d1839 0x29bc585cce10db6 0x9cc74e4b8990be 0x2e761a689e318ae) (w 0xf242ae85531091 0x30060338fc08aa7 0x16dc3588c470796 0x99482e885901d6)) (q (w 0x10c074884b1c1a 0x25ec4d584d1061e 0x3a2c78384890daa 0x166c2cc8f030a4e) (w 0x15743af80e30dd2 0x4dc2a988490c36 0x215c48480111712 0xe74845401190aa))) (q (q (w 0x182c43283cb94ca 0x21bc1b283811952 0xbf45b885df1e4a 0x1acc35a86dd05fe) (w 0x154e32a8d3512b2 0xe0465483cb1155 0x177c46e90f306ca 0x1b7417f82fd16e2)) (q (w 0x34d44ac86b30d6a 0x16fc37489251246 0x388c20443cb8caa 0x150432a8f2c9213) (w 0xf2e1e5885f0a92 0x11142cd81310185 0x30e53284570892 0x222c57087a711f1)))) (q (q (q (w 0xe0465480c3112a 0x3ca41378abb16e2 0x1b7436f86b50caa 0x1b3438e830b12b2) (w 0x30e1e5855d1a6a 0x1a7c43c8b6f2115 0x177c669863906ca 0xbf417f8b711e4a)) (q (w 0x1ad435989590caa 0x20da222cd350dbe 0x1a6412286391876 0x29c42cd84570d3e) (w 0x30c22288771c1a 0x34d436687190cd6 0x30e1e5855d0caa 0x1a7a222ca651555))) (q (q (w 0x1b3438c866b122e 0x157432a84451622 0x16642cb845714e2 0x15740618527088b) (w 0xbf47ad40c38796 0x34d44ac86b305fe 0x157422244498caa 0x182c1f084490a4e)) (q (w 0x4442483cb0186 0xf2e1ce8a4e8187 0xd3422b82290d3d 0x1c6433581370b36) (w 0x2d8414284c087c3 0x1b3432a83e0888b 0x15744ac82df1a6a 0x27d453783e1986a))))) (q (q (q (q (w 0x4406183e10a4e 0x388c555401190aa 0x77a061c923128a 0x35641554245848a) (w 0x23409543e18616 0x15060cb82a28893 0xa920ebc1d70f69 0x31ca2a4c25b01d2)) (q (w 0x1cdc47287a7a156 0xb9c8468a330fca 0x25ec18786d5026e 0x249624484d101d6) (w 0x2072008c58d0021 0x29960a78f931a66 0x2a12537c0671acd 0x3a2c2cd4b8980ce))) (q (q (w 0x30d62ae885e983f 0x1c6261dc55d183d 0x10c7a647118e22 0x135262bc4cf09a2) (w 0x23941ce86ab2102 0xe5426684d698e7 0x3c1c1e88f6a89af 0x30ec2cc859b1e06)) (q (w 0x34ce098836087a3 0x14ea711c45d0801 0x31cc24487790fde 0x3a447c47ef91ca) (w 0x1dec7d887d49c4b 0x239463986a70912 0x111c66382c89c63 0x94c6ec869b08ae)))) (q (q (q (w 0x345a164c6550c76 0x3b3459e87a10422 0x149c16f850e888f 0x5c1bc450f9622) (w 0x1cea663c3dd07b2 0x1d8268bc0d3019a 0x94c3228cbb1312 0xe041f942c98592)) (q (w 0x34644de47618c7e 0x346613282af0602 0x390635584c70bdd 0x42c24580d30e7d) (w 0x13541d284d1020e 0x16642938b0a9d07 0x66c718885e9617 0x34c63e4e8b8022))) (q (q (w 0x166426881070912 0x1f8c3d34c7d9e06 0xc443d987b50e5e 0x3b407586b104ba) (w 0x134426782130bce 0x1224285897b1dee 0x3a2c42f8c1f1e0e 0x38c2cd85991e06)) (q (w 0x21e23d3cb0b0dd2 0x115c2938e310592 0x66c2cd85991e06 0x1e9c44488770022) (w 0x28944f647a79616 0x32ec452832112ea 0x4444a82b30592 0x149c2cd84571e06)))))) (q (q (q (q (q (w 0x23c43f88dd0b32 0xc2c4c142c98f4e 0x338448f82df1002 0x116c01e8c7c8f4f) (w 0x166c741810b09aa 0x122462d8f0688b7 0x149c3d347e38d56 0x2b623d3c2c90b32)) (q (w 0x1354009803d0916 0x21fe085810709a2 0x228c31d86550d39 0xd343588229173a) (w 0x2494187866b0bce 0x22ac3af897b1dee 0x142c26580ed08ae 0x3c0c0cd845b1e0e))) (q (q (w 0x1ba407183a30b36 0x55c059450b8b32 0x319c77640b3950a 0x2cc39d87c71036) (w 0x2a1439b49258b6e 0x70c0da8e109307 0xe043b085e10bb2 0x142c32288570caa)) (q (w 0x3b449280e908ae 0x1fbc22d80eb072a 0x166c78180110336 0x133c37480e30b32) (w 0x3c0c07186e90fc6 0x1e9c42585990b36 0x20a4086445b8592 0x142e781859b144a)))) (q (q (q (w 0x25ec77b830f0ce5 0x142c50888251e0e 0x220c3d388dd1876 0x166c2cc8f0308b6) (w 0x23c07186e90592 0xb242ae890a8593 0x12c42de8ece8593 0x346414482150e12)) (q (w 0x116e36d82af04ca 0x441648e051099 0xc2c4ba89bc8963 0x142e15782df1002) (w 0x27040af8b310e11 0x149c07482af0a16 0x38c258859910fe 0x12c6164826f0022))) (q (q (w 0x2f5481f87bb12c5 0x2da222dc45b1136 0x2704065815f146a 0xabc1328d191c36) (w 0x3740af8de68f4f 0x35642858e1b1382 0x157422d82af17aa 0x178c16480110962)) (q (w 0x142e6ac893288b7 0x12c42ae87a711ba 0x116c164801117aa 0xacc0988abc8593) (w 0xb2409b8011109a 0x1a843358ef68593 0x16647818457192e 0x116e2ae8c1f0b36))))) (q (q (q (q (w 0x1b6c32a850f1245 0x225430688928963 0x224c30c888a8a1f 0x1f8e30c88568f4f) (w 0x1fbe44a86131115 0x2af4657813108b5 0x143c159825312be 0x182c00880e30dd2)) (q (w 0x107c841445b8592 0x94c6ec869b100e 0x1b0428087ef0caa 0x3c6487c441f8c16) (w 0x1fbe159831d0546 0x20a624485e51ded 0x21fe2cc8f03192d 0x176435d87ef1099))) (q (q (w 0x195420f83811c02 0x442c684c508b6 0x24da20fc2c90c16 0x142a22dce0d047e) (w 0x4420f808f17aa 0x142e41f82c8883f 0x1fbe4ba90692121 0x242e46e86131155)) (q (w 0x24221e8c55d07a1 0x19544a28ce1100e 0x3c1c41488a49213 0x16642cd8f0307a2) (w 0x242c09b855d1876 0x131437485011212 0xb242c686c101c6 0x30a1e8c50b083e)))) (q (q (q (w 0x6cc15540c38caa 0x1c2a484c6bb13a2 0x242e3598f011342 0x30c425858d06a2) (w 0xe0481985d9028e 0x107c164860b07a2 0x71a061c50b0caa 0xbe44de8cfd0312)) (q (w 0x30c1578167042a 0xb2430580110a16 0x24ca1a8c08f0187 0x14045b383d19aae) (w 0x12fa20fcbd5055e 0x29746a48cbd07ca 0xf4424980dd0882 0xd4420f8bd5055e))) (q (q (w 0x182c2c686c1098a 0x4600880c30592 0x224a061c1471215 0x316445142c99e3a) (w 0x154c431435190ca 0x395c65485de87a3 0x8d47bd43e585fe 0x1f7c3e0846506f2)) (q (w 0xf7420687a10faa 0x158c2b0841f87b6 0x142e00888548883 0x33942a9ccd313d5) (w 0x36742a9490b85ee 0x196c35a86df0722 0xb244858d770e12 0x351442485450d82)))))))) (q (q (q (q (q (q (q (w 0x19541f242c98a16 0x1b7435a86b312b2 0x21da1c8c5451a6a 0x1ad41c8888b1d7e) (w 0x151442482c91a6a 0x21321f2cd450a16 0xf942a28ed11c6e 0xe7475845538a16)) (q (w 0xbf435a888b088a 0x19544ac8d3507a2 0x142c2a283e50aa6 0xe4416443d19a8a) (w 0xb2628583d1112a 0x90c16482fd1889 0x15141e888951976 0x344c20f42c98a16))) (q (q (w 0x110447286ab0912 0x39a41ce806f0e9a 0x440718c5906a2 0xc344b743918676) (w 0x8a41b783470f5a 0x3b1c59d8fc1144e 0x2dbc44089eb00de 0x1b04374839110f2)) (q (w 0x351416488490022 0x23421c8c2df0a16 0x38921e8c88318b2 0x1bc23689b70882) (w 0x31641a88409073a 0x33aa1a8c01101c6 0xd444f581df042e 0x1adc36f86dd1d3e)))) (q (q (q (w 0x247c384865b0cba 0x21241e883911aee 0xcec15f85450c8e 0x351428582c90d82) (w 0x1b409f883286a3 0xd9465483db143a 0x2194430839d1576 0x34d436e86b510de)) (q (w 0x8d441c43918a8a 0x2874098813f069a 0xb7c1b28ca90796 0x151469a86dd12b2) (w 0xf9653685de87a3 0xe441f283d110b1 0x256469a86b30d6a 0x142c2a283510caa))) (q (q (w 0x404a1a8c2c91a8a 0xdbc689896f0e76 0x16dc7e48b3d1f82 0xf2c3a68857081a) (w 0x213c1ce806f1d8e 0xb244248ef110b2 0xb266a2850b06a2 0x42dc34082170d3d)) (q (w 0x3b446ac8e0d0596 0x11141c58ca908da 0x256469a86b50dba 0x15141a882c90caa) (w 0x50443142c98a16 0x13cc2a282ee86a3 0xbbc48a90a085df 0xb241c8c4f308f2))))) (q (q (q (q (w 0x5ca164c50b0a8a 0x1341f743d18056 0x3dc155404d87f2 0xfe60a08e8887cb) (w 0x2134285843d0591 0xe462a28390883f 0x1106766871711f1 0x1ac43bc825f0e5d)) (q (w 0x11167f987150306 0x11022a9c17b160d 0x191e2db839d2102 0x1c641d286a917c5) (w 0xc3c1868b33064e 0x133c74d8e0a8d03 0x2772419c5ed09aa 0x34c1a24881819a))) (q (q (w 0x39041d284451e36 0x16dc38b8b33064e 0x26ea222c30f061a 0x19bc48c8e9b01d6) (w 0x1c7c3af8a731316 0x428238bca731f52 0x24ac27982ef08f2 0x3bc43d68ae704de)) (q (w 0x142c19d80110dd2 0x41f2177c2c9083e 0x1344482848b1232 0x3a7420a8b9c8f5b) (w 0x1a440aa80ff0ba6 0x1cdc3588fe7211a 0xe943d680eb0996 0x1a0438988330be6)))) (q (q (q (w 0x1a06187830d0b6e 0x405980d30ea1 0x2ce2db84450d02 0x1b485a8f090215) (w 0x132408344458266 0x1b3413882750d62 0xb7c170870916da 0x16dc1a583491896)) (q (w 0x11dc541840884e3 0x9c409887990b5e 0x1c5c2aa85630ac2 0x2cc13785450676) (w 0x3a6c7c640b38dd2 0x9c676384410c8e 0xabc5ea87ef0eed 0x13260348c9e8883))) (q (q (w 0x1102138c39d04e2 0x9c41c888791da2 0x9c62a2819b0616 0x1114323c01d07b5) (w 0x364441a806d216a 0x3dd459e866f0aaa 0x16dc43c8b6f1d9a 0x3b441658440888b)) (q (w 0x2cc1388545088a 0x107c28582ef0336 0x8a44a344418592 0x4c438f834b0cd6) (w 0x110476b8e890aaa 0x15140cd80b304e2 0x107c17782c90a16 0xe4414840b390ae)))))) (q (q (q (q (q (w 0x4600880b31296 0x2ce07683a509a9 0x3e3a138c48b1db5 0x34d2177c39d1d8e) (w 0x4428585451006 0xb2642c80118592 0xf021c8c31b14f9 0x107e300860300ae)) (q (w 0x34ea220c08f0591 0x38dc43188931d92 0x142c2a28ed11c1a 0x26542d744458882) (w 0xf04236844b0d42 0x3c0416f8d010012 0x309462486070e0a 0x19ec2a284c51d86))) (q (q (w 0x48c1134681832a 0x48e0ca905d0666 0x476155811d044d 0x89e09883490616) (w 0xb7c11381230b5d 0x1c1438486930d2a 0x213a091c1950cf6 0xe541b28849149e)) (q (w 0x1acc35a86090982 0x19ec0ca86810246 0x9941648ed11c1a 0x11042858545088a) (w 0x9941408ce68247 0x18241de800e844f 0x1c340c286dd0cb6 0x19ec0ca82270e12)))) (q (q (q (w 0x48c06e80df1c1a 0x142c22085450592 0x3b2458e8a7e8247 0x18b47688e0d032a) (w 0x151422081230592 0x30e460c41238a16 0x13cc5a88b450d72 0x89e2a28ed10c5a)) (q (w 0x3832140c19707c9 0x9fc0e443bd83ba 0x11b430389351e92 0x383422d8cfd0cf6) (w 0x3b441de8a410c5e 0x19ec0c2860287cb 0xef45208e0d07ca 0x131431781859da2))) (q (q (w 0x110428585450592 0x63c7b443bd8246 0x151410c893287cb 0x110409183bd0433) (w 0x23a091c50b0592 0xb242628e45030a 0x48c305850b0a8a 0x181c1db8990830b)) (q (w 0x19ec11386a1042e 0x182c2a284791c1a 0x61409184410432 0x441a091c2c90a16) (w 0x26f42dd86230caa 0x256422081230592 0x48e091850b0a8a 0x1b14426418590b6))))) (q (q (q (q (w 0x38c210cc855030a 0x183c09b859b08ba 0x21bc4368a9b10ea 0x26e44d54227898a) (w 0x166c22c845d10be 0x34c0668137073a 0xb2659e81811ef2 0x1cc43ea845d07b9)) (q (w 0x604164855b0aae 0x3de459e80cd01a6 0x215c0378617073a 0x1cdc3bf8cf08593) (w 0x334069852301da 0x23747bc855d00de 0x215411382c911a2 0x212c42782191b0a))) (q (q (w 0xc0c1aa88628433 0x48c43884f51586 0x48c62c88d2844f 0x31645c642c98c2e) (w 0x86411382c90c2e 0xd541818894844f 0x89c46c84f51586 0x222a113c2190246)) (q (w 0x13d456183550606 0x8640918227114e 0x218427a868a844f 0x89c442888310f2) (w 0x3bea10cc1230432 0x12cc43a422784ca 0x157415882268593 0x89e435886d0592)))) (q (q (q (w 0xb2670689ed0439 0x3af416484b513bd 0x4dc08580e90562 0x89c42a806f0432) (w 0x216410c8185047a 0x2fa45404227909e 0x8640c284f51586 0x9bc0474219844e)) (q (w 0x30945058600844f 0x1c8c35986e10dc6 0x8f619286771686 0x2caa164c2af038d) (w 0x35c7bc430381be 0x110605b8ba8877b 0x2d5a222c6150bdd 0x3ec552445b8cf2))) (q (q (w 0x139424785028967 0x35c547450b89c6 0x1a064d484a48c13 0x1a46293868b85be) (w 0x100c23a86891e2d 0x14f42d5469583b2 0x10c46ed45ab8ade 0x2bac5a446c59a26)) (q (w 0x201a389cad715e2 0x37f238bc8b508f2 0x38c460897f0236 0x14fc2d685a90e2e) (w 0xdac3078c6e8e2f 0x1c1434986c28c1f 0x16a438b86dd0a7e 0x48c42846938a7e))))))) (q (q (q (q (q (q (w 0x214a3a8c0e30e2f 0x1a4c3a8811b1bfa 0x214a08dc53f0b5a 0x1a4c3a8811b12fe) (w 0x2234091888e8237 0x42c66a83dc8d27 0x1dfe15989748eef 0x9e401c80691f7d)) (q (w 0x214a3ccc107021a 0x139c42847ad8e2e 0x4323f7c11b0f5a 0x3d5415f48038072) (w 0xaac1528189043e 0x15c15548078666 0x21be17f8d3c9067 0x936045824d21e1))) (q (q (w 0x24c47d8b790555 0x139402883c3049a 0x45c19180fb025a 0x13b44bf8495080e) (w 0x15ac29f85af0236 0x15b4496424d8282 0x1fbe2b787ee9107 0x862126c24d10a5)) (q (w 0xad445a84f31a6a 0x23c0718141157a 0x93436e853f12d2 0x22160a090f70336) (w 0x219a438cb8510e1 0xad436384f5170a 0x38c0a0888510e2 0x93407187ef049a)))) (q (q (q (w 0x1b1e5c28b14849b 0x1fbe2a28e890431 0x1c5c45a82b51579 0x2e14363808f0fde) (w 0x2c4432a8e288e2f 0x1c5c69a87171da6 0x5b418e835c8e2f 0xd7662e82ad05fa)) (q (w 0x177c1a98e511951 0xbfc5aa86ff15fe 0x1adc3598b85049a 0x256435a854506ba) (w 0xd4e38b88510a8a 0x8642798e8503f1 0x1b1c04788510a8a 0x5045c2871706a6))) (q (q (w 0x67e78f819e83f3 0x43342a2859f115a 0xab44a986c7033a 0x186c0d5419d83f2) (w 0x22c443d806b029e 0x86641d8867116a 0x3bcc6bb8ba71a01 0xbfc0bd81990432)) (q (w 0x3d477a82a703b2 0x34005819d1572 0x2e1c0fc885304da 0xd4e1d684dc8433) (w 0x1adc1a78cbf0639 0x2af41aec2a70552 0x186c07d81ab02f6 0x2ae4035814f116a))))) (q (q (q (q (w 0x20ec43388b110f6 0x2e1c0ce81f9115a 0x3d140708b508b3f 0x167c429848f09ce) (w 0x6760ce81f90432 0xed45f68acd001d 0x139c7a283551ba6 0x866429824d091e)) (q (w 0x1bc14e8207035d 0x8644284355829e 0xf420cec1f9033a 0x10ac3868b6105fe) (w 0x866239837d0cc2 0x2ae21dac57116e9 0x15c464843d1856a 0x123c2738f45181e))) (q (q (w 0x674428824d10a6 0x2d520cec43d03f2 0x7e6159834f12ea 0x1c6a239c36b18dd) (w 0x113434f459f9fde 0x67407188528bbf 0x15c427683528cc3 0x19841e8885a86a7)) (q (w 0xd5e1ab870c8d8f 0x252478f83f7001d 0x15c42768467075a 0x119e53184a887ef) (w 0x127415690cd033d 0x67e330843d033a 0x298c2338f471461 0x15c40cf884910ae)))) (q (q (q (w 0x149c330843d033a 0x67e12685470812 0x2f7c2ba81411c05 0x3964531897710f2) (w 0x1b1c0ce8e45033e 0x119e42b843d0cc2 0x1c34253864913b5 0xdac37fcf9b05be)) (q (w 0x3914430886510da 0x1b1c0ce8a6308ce 0x67e21e819f1cb2 0x4345348ad310c9) (w 0x40da233c1430262 0x1c3416f8f9b06ca 0x201c5aa47178caa 0x3ec09487a51226))) (q (q (w 0x9342ba81410646 0x67c4a9866107a2 0x67c4a9884a87a3 0x4245d581ac8f4b) (w 0x95c56947ef8452 0x9e416f835f0fde 0x53425286af090e 0x149c42483231432)) (q (w 0x67c4a983d114c6 0x1e940ce80e3087a 0x1e965178d4487a3 0x298c3d2846707a1) (w 0x10f424e819f12a6 0x8620cfc19d0d8e 0x149c7ce42198a8e 0x102427683b506a6)))))) (q (q (q (q (q (w 0x254c531821906a7 0x67c330843d049a 0x31845314219833a 0x25dc41a43b58196) (w 0x39641a88ddd1082 0x8641da83530a8e 0x93419d81310286 0x674330819f087a)) (q (w 0x13b42b88d288287 0x50c5768409033b 0x19840cf84ed049a 0x196c1ab8e948287) (w 0xfdc204854715da 0x67c276824d0c16 0x13720a1c1430cc2 0x15ac08d419f8d72))) (q (q (w 0x15d40a08d7e8237 0x6745db890e8433 0x93626d83c4833b 0xd4634183b90c01) (w 0xd4e51c8bb5099d 0xd5e0858013020d 0x4dc1dac22f19e5 0xbac1718efc878b)) (q (w 0x10f622f840087a3 0x119e6be8c510f0d 0x3ec15581b70549 0x15cc5cd41b78596) (w 0x43401c8c5489b7 0x1802330cd1d020e 0x3d2a341c5bb0c4a 0x35b2363d00900ae)))) (q (q (q (w 0x34bc26f47a585da 0x10023f7c6b50d9a 0x5c5ca48078a56 0x43425484a50072) (w 0xf42f94871820e 0x21ee74d810b0076 0x13bc36185f709b9 0x221600c888e8bef)) (q (w 0x9ea453c26b19a5 0x155451c48fb81a6 0x244e0a090649217 0x51c35489bf0bc1) (w 0x2456174827d04f2 0x2466201841b1e25 0x24960718123115d 0x99e15c82f504cd))) (q (q (w 0x52c62981e70351 0x24ae32a87008297 0x24d62448507099d 0x3cc20acc41302b1) (w 0xb6c2b24937882e 0x25262b989b485b7 0x173426185270df5 0x344c682495386ca)) (q (w 0x258e36d8b1092bf 0x39aa4b4c43512b5 0x114e096844f08a6 0x12924bac0d11ff1) (w 0x2656068898b890e 0x13924d0c2df1511 0x1ad433e89a98786 0xf0a4dbc7250e4e))))) (q (q (q (q (w 0xb7c52949bf8886 0x27c24edc0cb094a 0x341c2f749dd81ae 0x1bbc13c49eb8be2) (w 0x14f42d646ef8d52 0x284607d8e189417 0x1cdc24485611521 0x34c06b80cd0a6e)) (q (w 0x42fc1e04a1d8fea 0x28be01d8108944b 0x17ea107c0fb041d 0x35439b45fb88f6) (w 0x26442604a31819e 0x3f5c2674a358a4e 0x15ac6e14a418912 0x7641948306949f))) (q (q (w 0x14c5844307859e 0x294e13282ad167e 0x33da397c0cd0e5d 0x3e4a52ec5b71fe6) (w 0x53c5e149a5934a 0x1841774a69819a 0x14cc2ce42ef80d2 0xee422d4a6d88ba)) (q (w 0x29fe31b8e2694e7 0xf2a540c3811b35 0xad455b43cb8c2e 0x2a4631b89f89507) (w 0x3bd2540ca811b3d 0x1040854a9b93ce 0x1bc3bb4aa580c2 0x2aee29e8408956f)))) (q (q (q (w 0x123c49e4ad78a86 0x2b9e2a18dcc927b 0x2bae0f681e70699 0x16624c6c2b31319) (w 0x124c66f4aed9fe2 0x2bfe30f8f8495e3 0x16742cc843108c5 0x2c2e56d8cd2960f)) (q (w 0x37f258ac40d06f1 0x172c46b4b458ad6 0x182c1b2827d122a 0x35c470801912f2) (w 0x15fc65445cb85d2 0x2d461d98bca9693 0x1ac40a8848b1371 0x13c46d741518ba6))) (q (q (w 0x7940f1827c9373 0xbc05f800e96af 0xa642fb872696c3 0x13bc35a8dd5166a) (w 0xa6656a8ab90ae6 0x17de2988a430b39 0x404255cc037136d 0x2fb42704b358cbe)) (q (w 0x123c6e98c330afe 0x40b485a4b6781f6 0xaf615e8eb496d3 0x17ca5b6c00901c1) (w 0x2fc25b7c5b70c2e 0x16b249ec93d1e8a 0x2b9c55d45ad8aea 0x16b627385ad15ee))))))))) (q (q (q (q (q (q (q (q (w 0x27255dc2571f49 0x31c16c4b17962e 0x229e453835a818f 0x1a0c30180571449) (w 0x1a0e31e86250b76 0x2c3651c8b0d099d 0xc7a5bac4751a71 0x2d5448b431b8636)) (q (w 0x147c35f431f8486 0x2fe05d80bf09be 0x32a428fc65720a5 0x37b41e149178812) (w 0x1843984b799a36 0x1b1c1e04b8780d2 0x4dc5f946c7a012 0x33f413581b6971b))) (q (q (w 0x2e7c2ed41b78496 0x2e7e00e89c6973b 0x2eae25184a5081a 0x2e7e2518b9f0949) (w 0x2ed623e86451ba1 0x2ede33e85831369 0x29ca1b3c36714e9 0x1c4438e4a738c46)) (q (w 0x1c6421b83d88e23 0x165a21bc55f08b2 0x28e253ac55f08b2 0x266416186f309fa) (w 0x128a27ec6cf11da 0xa9a5e5c0d5172a 0x1d825f1c26d01ea 0x39ca3b0c0750762)))) (q (q (q (w 0x2fa636781d32006 0x26b66e389ad1b59 0x1752607c63b0d39 0x3fcc38d45d583d2) (w 0x166409b84fc9833 0x256c175831089fb 0x1c7451c82132006 0x307e3e887b70d9e)) (q (w 0xd2a5b6c00d16d9 0x88c4da4c3983ca 0x312636d87251c72 0x13ac6c589ad1995) (w 0x25747a049ad891e 0x312c43d89ba92bb 0x10941c749bb8b6e 0x34c397402d805a))) (q (q (w 0x1cbe67f86a0884b 0x7da362c42f0d89 0x2c520fbc2cf03e6 0x7ac2e690471a12) (w 0x5c1ba4c4b803e 0x133c355908098ab 0x112c6684c5989aa 0xedc6c44c618782)) (q (w 0x264e24c8992876f 0x1cf24cfc499133d 0x1cf613282890536 0x65457282230555) (w 0x10245a983c08447 0x16ec302844d16a7 0x319e24c8497001a 0x99416782970511))))) (q (q (q (q (w 0x108c87d838e859f 0x23ac13f85dd0bb6 0x1ad400585bb0a42 0x126406284970926) (w 0xb3c6338602818b 0x3162dd80c1018a 0xaac22680f516a5 0x1b9400686050c06)) (q (w 0x99406286bf05ae 0x108c87d427f8b76 0xa0c64085dd0bb6 0x1cf406e80bb11d6) (w 0xb4c37282d704fe 0x16ec06286bf05b2 0x353c0ef40c584ca 0x9fe06285bb032a))) (q (q (w 0xa9c0ef82831c2d 0x31413280bb0446 0xa32167c5bb04fe 0xb660b685db0402) (w 0x31413f82cf215a 0x2caa062c2650b76 0x9fe0b890eb1902 0xa340ef849b166d)) (q (w 0xf046408659080e 0x240b890eb0bb6 0x18140298b24859f 0x16ec13f8fb3001e) (w 0x176224cc0c504ca 0x1954761870917b2 0x181402a8223137a 0x397c13283b7032e)))) (q (q (q (w 0x1c26062800f0b76 0x1cf643a861f1155 0xab42a0827f001d 0x31413285bb0646) (w 0xedc875800e8a83 0x6430f88a1164b 0x16ec73788af10d6 0x225a595c2af018a)) (q (w 0x150459588b50e8e 0xbac2fb895a8e8f 0xc3c37b85590abe 0x2d6c2988ccd061a) (w 0x22b444788bb026e 0x1d1e2a086cf0e8e 0x6430f8b251155 0x231443a88b911c2))) (q (q (w 0x3142dd82af0e8e 0xf0430244998932 0x26f40ca8ae50d0e 0x5c48758c81051a) (w 0x9942dd87090012 0x15741f8880c8e13 0x230c44c88cd07e3 0x126438488e3116e)) (q (w 0xb3c00744998a82 0x180c3008ae5032e 0xb3e06282650b76 0xedc00745418cee) (w 0xb642ee80311902 0x31413285bb02da 0x176434685a88063 0x147428b8405071e)))))) (q (q (q (q (q (w 0x126416b86bf0936 0x15415882ab09fe 0xedc0cb860515ba 0x19ac06282650b76) (w 0x77c062800f059e 0x16a216cc0310a82 0x1afc204851d0a2e 0x13fc16986790d1a)) (q (w 0xac41c4828d0932 0x9fc2ee85db1902 0x150416c817121d6 0x19ac13285bb03be) (w 0xf0213fc031059e 0x181402a800f21d6 0x9fc0ca86870446 0xb3c06282650b76))) (q (q (w 0x32a44fc84088447 0xaac16b86bf0922 0x9942ff83c100aa 0x16ec6128d4f03be) (w 0x3a13fc6790446 0xb660cb82cf82e2 0xb641dbc667001d 0x9fc30282d9832e)) (q (w 0x9fe11185bb018a 0xede0078171076d 0x3142dd82d90c05 0x2c9413f42238446) (w 0x88e06285bb0446 0x9fe2dd80c5076d 0x362216cc06f1b31 0xe2465643b7877e)))) (q (q (q (w 0xb3c2ee4499801e 0xc40ef891b0932 0x9943028601032a 0x88c1db827f018a) (w 0x246c75442cf8b76 0x5c42ee83890812 0x3141328031001e 0xee42dd83b704fe)) (q (w 0x27a2018c223059e 0x29442d740c5892a 0xc2111c45707aa 0xc0414640318c46) (w 0x5b45e0427f82da 0x2302167c31d05ea 0x10aa24cc8b501c6 0x2db425f41fb83f6))) (q (q (w 0x141c4d8451d8922 0x1c7438d820b0876 0x1b3c6908417068e 0x256a2a0c2e91332) (w 0xd2437d82090822 0x18066be8c51069a 0x24aa207c2c3081d 0x1a1e32a90531d82)) (q (w 0x1bd43768417135d 0x1bdc28386cf1332 0x2d6c476843b0d9e 0x1c265e584a88df7) (w 0x1b343528db90e51 0x19441b783d88e8f 0x3992406c7d10866 0x5660ac8a150822))))) (q (q (q (q (w 0x203421990750e61 0x133c244848b12b6 0x3bf440d8a3909aa 0x20363c5878d0f0e) (w 0x26be47682131471 0x932008c5e30021 0x15d4259424d80aa 0x1dfe190877e8967)) (q (w 0x37e22e1c13f0b85 0x1b8444149e98a86 0x116e311845a9107 0x17ea4fcc495149d) (w 0x18e45ba45fb827e 0x2b762768b50949f 0x28a2167c321059d 0x16242294a298c32))) (q (q (w 0x108e211891888a7 0x2f0a0a5c6110295 0x1bc1774919819a 0x21ee306887a85df) (w 0x26ea37fc0d70dfd 0x184c46d49bb8c1a 0x11e46364ae59152 0x424081858a964b)) (q (w 0x25e424184a50826 0x2cde7f189149657 0x2d4600c860b01ae 0x2cde00c860b166d) (w 0xd942508f892109 0x2c742c54b5385d2 0x643058e2f072a 0x71a58ec163031e)))) (q (q (q (w 0x172c44d82530566 0x2e0c0c7888911c6 0x6430586c101c6 0x381a58ecb1d0062) (w 0x2d6c2c5830b01d2 0x42ba5bac4830d9e 0x162c1b280e91c02 0x63c00c860b12f2)) (q (w 0x423c5e1ce2f072a 0x3c3c1ca866b16ea 0xc458e8e2f031e 0x66c31088110fb6) (w 0x16fc1e4801901c6 0x423c83d47db8bc6 0x3fa43f948118b1a 0x158c77b86cf16ea))) (q (q (w 0x204458ec483099e 0x38c2678ef70ac6 0xc42f185bf0906 0x180c3358ac7072a) (w 0x204600c860b0b76 0x7ee32b81fb1dcd 0x16ba563c0e310b9 0x2d6a5e5c58d20da)) (q (w 0x162c79e80e912ce 0x1ac47a681a704b6 0x400f80170c42 0x271c40787d7103e) (w 0x643cf87d50f42 0x69e3678fe90906 0x1e248068f3d1fa1 0x1ac405780d710ee))))))) (q (q (q (q (q (q (w 0x69c3eb881f12f2 0x1e8c3ea87a10fa2 0x2e7c2938bcb057e 0x2c342aa85610ac6) (w 0x5ec56386cf1fd2 0x120c36080311022 0x11e41e480190c16 0x1f6c2dd85e30b7e)) (q (w 0x2e7c2938bca834f 0x188624185550ac2 0x25e2407c37d0a3d 0xc0578811938e) (w 0x302416286ec90ef 0x1ac443b8789058b 0x1e843e887d7103e 0x326a376c7d50f46))) (q (q (w 0x14b48138f831a1a 0x1a623c4c48307fa 0x7ec293906b0cee 0x32ac204837d0cae) (w 0x6430584830062 0x69c3ed85bb08f2 0x1f6e3708e808f47 0x217a4b3c5cb1135)) (q (w 0x69e0d387a30fb6 0xd2c0988f670b5d 0x225430a88628f47 0x17841b287a3161b) (w 0x35e4114824b03e2 0x98a3d1c32f0cb2 0x1ac45a88877058a 0x18843eb881f112a)))) (q (q (q (w 0x10043ea87a10fa2 0x1b3c7f4901918ae 0x11e41e4848311ba 0x98e28281a70b7e) (w 0x1e7c56f83d118e9 0xb163e8864f0cde 0x59c70e87ed0bc1 0x95403c8f128c9f)) (q (w 0x4c4424864f106a 0x8cc7c5864915d6 0x182c5a882c505d6 0x3fa400c86150b7e) (w 0xb1624190190d9e 0x193c16f86491f15 0xb14426464f842a 0x101c0d384790c42))) (q (q (w 0x1b3c7f4901904c6 0x120c1e485bf0a0a 0x17962f28a38858b 0x98c2418019058a) (w 0x98e071885d10be 0x15b4392830b0f45 0x120c13188830dc2 0x69c23c80190c16)) (q (w 0xdf4700907884c7 0xb16397867d0812 0x6c4397c32f1cf5 0x293c7008cfd037e) (w 0x15dc204837d1dce 0x20a20d8c479058a 0x387484742c58ac2 0x3b8483d45778196))))) (q (q (q (q (w 0x6c447182c50aee 0x98c30584830b1a 0x69c46d861510e6 0x10220d8c0e30032) (w 0x35e433e81f11dce 0x41e423c86591406 0x98c42f857b0c16 0x2d4442542638032)) (q (w 0x6c4131860b0c9e 0xb1642680190906 0x16fc3c48b510dd9 0x120c80c86cf1fd2) (w 0x641628b0d17ce 0x6c41e48263034e 0x18842f28c56834f 0x1e247f49019034e))) (q (q (w 0x120c00c82630d9e 0x6c42df84790792 0x69c41f8018834f 0x4241b290d08363) (w 0xe5400c860b12f2 0x359c20042638b16 0x3e0c6878788858b 0x3f9a2f2c0190a5a)) (q (w 0x1b3c2a08d210c9a 0x1bb667a8a148c9f 0x186c4394789973e 0x31b442f47a391aa) (w 0x11e400c860b04a6 0x8044ab47ed8362 0x2f2c485885c8403 0x38c1008669084e)))) (q (q (q (w 0x6430586a3034e 0x251c335906d08f2 0x1bb2100c58d04a6 0x15543108bcb0a4e) (w 0x1b3c80c8fe918ae 0x6410087a30bca 0x11e41e4848301c6 0x8060d885e3034e)) (q (w 0x3e2c69082e30f39 0x2aa480646218d9e 0x1bc432881e703d6 0x204c35888770c42) (w 0x40c43cf87d10fae 0x1b3c7f487891126 0x6424185e52032 0x2bc05a82628c43))) (q (q (w 0x43d43104263a01a 0xf2400c80e30f46 0x8040d885e3034e 0x162c1ca8a3c8cd3) (w 0x17044bc80d5058a 0x23c480c86b10b6a 0x1b3c00c860b0906 0x98c79e8b5a858b)) (q (w 0x1f4440f864f1fce 0x40641e485e50f42 0x1b3c17988f10906 0xf242f285e3058a) (w 0x40b41b9897884c7 0x2132162c0ed1ace 0x8040d8847904c6 0x98e071885d0cd2)))))) (q (q (q (q (q (w 0x804131862111a9 0x178c0d383c901c6 0x85c30142018362 0x1b64131c6b31426) (w 0x64305867718da 0x226a2e0c1b108f2 0xf9444485cb0fda 0x170476e88e30596)) (q (w 0x69c07180190d82 0x1fb21f2c2010362 0x57c16445c18402 0x170444d85cb1112) (w 0x3b74471824b031e 0x6430580e30d82 0xf9410081b1034e 0x69c33b8a02834f))) (q (q (w 0x182c23c81b107ca 0x406c50141a78032 0x6c630586770fb6 0x7240e782970e49) (w 0x102401486e10ada 0x1a8c2368477071e 0x92c32c8e0102c6 0x182c0d88d450522)) (q (w 0x8062bd90788363 0x127400c81a70362 0x213c30988588363 0xf963f986b08593) (w 0x16ec6f2816717ed 0xe543358b748adb 0x2f0a2e0ce2f1e1e 0xacc4b345778aee)))) (q (q (q (w 0x38c26288e30f56 0x19ac58e85768b97 0x38c7178f0f072a 0x1b042e585bf0bc6) (w 0x15de0d381b10322 0x15843e887e90b81 0x1b3c7f483531e66 0x15dc444888710f2)) (q (w 0x38c24e81910ada 0x6c400c860b0906 0x16fc00485e3034e 0x218c30f888a8adb) (w 0x22a430f88728aef 0x172e01888788b83 0x172c30f803110c1 0x15dc19182808c43))) (q (q (w 0x14b41f2825b166e 0x3fa42df85e3094a 0x38c2e090190d9e 0x193e00c86210906) (w 0x209c38885610801 0x18843278e330cd3 0x120c3678fe92032 0x15b42e080370bc6)) (q (w 0x1cf400c80e3034e 0x6c40d380190ada 0xc2c2a08b7e8adb 0x3dc14088931266) (w 0x96c72285e31226 0x3fa42f1861907ca 0xd4c2b090190d9e 0x38c5c0860b0906))))) (q (q (q (q (w 0x6c45bd8e450322 0x193e2b681a70032 0x3d3420082c50b15 0x40642b0864f1146) (w 0x6443678fe906a6 0x15b47228b8116f6 0x182c24180e3006e 0x178c0d881a70032)) (q (w 0xb160d3884e8323 0x162c1f280b51e85 0x25e425283cd0a5a 0x6430c8fe90906) (w 0xb14334902d06a7 0x1b3c7f484832032 0x645bd80e31702 0xf360d381b10bc6))) (q (q (w 0xf341cf80ed0b15 0x35c2e543cd858a 0x3b42c58b2b073e 0xf342df81a7000a) (w 0x4064367835287cb 0x90431043538906 0x182c262835301ae 0x64400c85bb0bc6)) (q (w 0xb140d383e5079a 0xd4c120887486a7 0x182c26282c50c3e 0x6440d881a70032) (w 0x19a20d8c3cd0b76 0x9042e042c59ffa 0xf342dd81a7098a 0x6c40c880190c16)))) (q (q (q (w 0x640d382c901c6 0x253c1be84088323 0x2ca20d3cadd14e6 0x141c37b41b183b2) (w 0x11b420442418da2 0xf3607188b086a7 0x3d44d443e5917a 0xab4885456d801a)) (q (w 0x2c006807a8b17 0x22340c8888e8b83 0x2d7c5884621912e 0x18dc6e5464f8caa) (w 0x38c09188b28cd3 0x1bb62b88b7c8db3 0x28e239ec435202d 0x77a219c4330862))) (q (q (w 0x1e2635d826b20e6 0x46428801110b9 0x1e76439812310cd 0x1e8e10682130be9) (w 0x1eae1ee8b1507b5 0xe4a2b7c56f1415 0x354a1c9c3ef0842 0x14f46b94421a1aa)) (q (w 0x4d442247d78922 0x1fb60b481ce8fd3 0x1c923f9c677162d 0x6b2414c6e10b02) (w 0x352c7ba483580be 0xa9a430c39d0aba 0x1834637487784ca 0x3e8420b8b9490f3)))))))) (q (q (q (q (q (q (q (w 0x3042443c36b0952 0x432444c52d0a6a 0x26ba485c10714de 0x3f4c41349138aba) (w 0x2e1c3d783dc928f 0x19d440f88210f42 0x253e3cf8b908f5f 0x3b6448587c718a9)) (q (w 0xf7a4abc7f1185e 0x309a1b4c3691886 0x9441224967872e 0x9462ba85a8848b) (w 0xdfa4bccfd90de5 0x9c4ce437f80ee 0x3e624d4c6b91b36 0x2c0c39d4a0b8a62))) (q (q (w 0x29be2ad8cc4947b 0x3e0a56ec6591d5d 0x2c3640d84010ca2 0x1c4258bcaeb1f15) (w 0x1bda58ec7d1104a 0x103e3678a15081e 0x3e2a3a6c61f0e99 0x1192594c999126e)) (q (w 0x42c0d68593012e 0x1c441d58043008a 0x1e7c41287cb0fba 0x289c21787d10faa) (w 0xdac0378bdf1f76 0xeae30d88f10d9e 0x1ad42408d310e51 0x13942ff8728904b)))) (q (q (q (w 0xb601682028bff 0x30ca101c659181d 0x1672394c0fb0b0e 0x82c2fa46018c02) (w 0x1e8c1a585f5840e 0x14cc6518596944f 0x1dfc3c482a49657 0x1fb603b87ec8f13)) (q (w 0x1a72363cf0d0d8d 0x67c6434b378cae 0x2d465ca84a6833f 0x2c2a5bac44f1f3d) (w 0x2c2e12982fd063e 0x212a5bdc2f51095 0x104c51b4b7d85fa 0x174420a8956946f))) (q (q (w 0x68456c45d38ba6 0x2dfe36a87108343 0x67e1d984ed033d 0x77a1e6c1230799) (w 0x4dc6354b9185a6 0x212c01888929787 0x2d965b2884a9797 0x3a425ecc36513a5)) (q (w 0x39c442e4be781ae 0x302606b8bf781c6 0x11f41af906f0d45 0x411c254425784ae) (w 0x1a3e3478ce286bf 0x213a607d01d0d35 0x2bcc4294c27a1ae 0x30161728c0495e7))))) (q (q (q (q (w 0x130a62bc4151a15 0x205629386f1102a 0xfba4aac54312a9 0x32dc33043b18762) (w 0x2d9e2748b668cc3 0x319e2008f3b1aa1 0x41e2635c2ad1095 0x229c50f4c6f8ae6)) (q (w 0x287e5318850914f 0x2cd263ac06b1075 0x6444284b35849e 0x320610c8c7d90a6) (w 0xfe2643d0671095 0x2862640cc810a86 0x64445c4c9181ae 0xd946fb4c9b918a))) (q (q (w 0x35e2651c649193f 0x2c9c4254cad8c72 0x32de2798d2a964f 0x32f602580490551) (w 0x31f42048141196d 0x32dc29e83f8996f 0x2d1420443f998fa 0x32de2b58d8e968b)) (q (w 0x25521fcc21907f1 0x644459495589e6 0x30fc4254cc5917e 0x213c64083f899a3) (w 0x28dc2428bc687f3 0x53c2528c818952 0x292437b8a1903da 0x2ec44254cd58d9e)))) (q (q (q (w 0x338e3d9831099bf 0x3e2c672c1eb04f9 0x47c59f4ce785da 0x47e1568b1b187e) (w 0x10442318eb90ca1 0x15745d88852967f 0x20c261fc84b09fa 0x30c46b780cb219e)) (q (w 0x2b6e19182ad15b6 0x1e5409a82390f7d 0x5443e88957129e 0x311c2db80b31f62) (w 0x1bd4582864d10b2 0x244c56d82df05ea 0x215c30d88ed04e2 0xab419d88531092))) (q (q (w 0x14c429986cf04ca 0x2ec41918c3f0a56 0x3c43bf41519096 0x2ddc4c8800f04ce) (w 0x99415687bb10a2 0x20645f4831084cf 0x244c7d887d10f6e 0xc4429885911da)) (q (w 0x1b3c19d81510b7e 0x99c5d8852b0a66 0x5464258c3f0a62 0x544133c55d10a5) (w 0x54642e884b1762 0x39da17ac53110a1 0x54442a43118a4e 0x2d0c6ba415187f2)))))) (q (q (q (q (q (w 0x217a3bfc35b1bfe 0x47e4258151023e 0x47c17e8b0b18ed 0x286208fc84b055a) (w 0x32420a8c26f2126 0x334c34f42ad829e 0x1afc22886df0dfa 0x36ac1d6829509ba)) (q (w 0x13a465d8aab08d2 0x149c4bb4295891e 0xa54457909302a2 0x9bc43588c7029e) (w 0xa5636c88be82a3 0x3d4a17ec9251175 0x3aac62990cf082a 0x22f4788883d13a6))) (q (q (w 0x24642e943ad90d2 0x20ec2db814f026a 0x48c07183cd0f3a 0x1ba414a82fd075a) (w 0x3bc08443ada1be 0xdd462a800301a6 0x204c40c87570f8a 0x10545328f6d0ca6)) (q (w 0x53c4e98eab18a6 0xdd643388b10b6e 0x53c4bb85271921 0x174e06b90cf1082) (w 0x437c37483751092 0x3db43d482f086eb 0x121c13c87311a8e 0x129400f86af0d56)))) (q (q (q (w 0x10ac2938a190952 0x102c23a865b1d76 0x152c65d42f18dd2 0x2401b808305e2) (w 0xe4418d81170332 0x437c19d81db0582 0xde5b380fb21f2 0xdc041ccbf03bd)) (q (w 0x3d6201bc965194a 0x152c37e840308ea 0x1b7c36e8cbb19a6 0x9bc531803685e3) (w 0x259487c8ca5075a 0xdc1ba88b2806f 0x229c0a88b6705e2 0xfe465283ad098a))) (q (q (w 0x259486f85bd023e 0xde42790f90646 0x1c1c32d851b0a95 0xe4465d885316ce) (w 0x20e041826f011e 0x3b0c6558b350811 0x18b404186b30dba 0x213c08f83f9006e)) (q (w 0x65435d811c806f 0x20e3168c250cf6 0x21ac46382ad115d 0x5462e98c74823b) (w 0x544433866110d9 0x2d9c50f811d021a 0xfe4293813d075a 0x437c098811f04de))))) (q (q (q (q (w 0x90c0ee81d10106 0x43e41918965006e 0x3a7442c411d909e 0x47c4248857029e) (w 0x90c0ee81d10106 0x43e41918965006e 0x4743868649109e 0x10547558c2e806f)) (q (w 0x97c06b85d110b2 0x3e4c40e827d0d5a 0x437c42b8849029e 0xecc429408385be) (w 0x19ec0ca808f0c0e 0x2d5413780830c5a 0x4761e688bc8107 0x47c01b8083109d))) (q (q (w 0x127c3a888528107 0x19547ad8d930d76 0x9bc42780830c72 0x2d5417f8323023e) (w 0x1d48484083806e 0x7e40c490ff1e4e 0x20c1598645170a 0xdc5aa82f70486)) (q (w 0x14cc7c84037909e 0x4f63c18ce28107 0x33c6a3415191da 0x7463438cb0832b) (w 0x3eaa0fcc0331fed 0x2f240e8424381a6 0xb8447a41d19a6e 0x2afc846812085e3)))) (q (q (q (w 0x33417bc7370243 0x230c5818f7901a6 0x4dc1de88b709d6 0x12b40648a9c85ff) (w 0x3c41c78409096e 0x1a8c019848d0836 0x1a3c33c85db07d6 0x16ec04e80311d5a)) (q (w 0x267c20440c98c4a 0x102448d84fa8637 0xc6c007838b070a 0x32432c865703be) (w 0x27433c8c250b1a 0x492064c6250b76 0x3240cb8d5f00aa 0xc4425813705d2))) (q (q (w 0x217c3678d208193 0x3246aa8649024b 0xc442585bb09b2 0xedc73788528193) (w 0x17642ed848d10be 0x9b413581df0cb2 0x309426c866b0192 0x217431285bb013a)) (q (w 0x3ab40e840c99b7a 0x1f0a064c0310192 0x65e0188ead16e2 0x77c32b826b1401) (w 0x21f452b41d19eb6 0x74432c816f0bb2 0xc46de84fb13b2 0x22643678625184a))))))) (w 0x16ec26c889b032e 0x1d19506 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(8,558512881160347732),(12,66527433515093),(16,1026920227353051177),(17,7674638256168252850309),(22,584371778990724007074964283556),(24,15504023733),(26,505138779740014902056903049349),(27,1144053406526021704),(31,69826370846779),(38,8560262142083443753095),(44,127007083077767),(57,9150449856153273024662),(60,905319743711608977),(62,10773348932546904498180),(65,314474553005990655443782287404),(66,40134322061329),(71,139103724535895),(73,113260906021007),(74,1004420927289540672),(76,3099287204209620992004),(77,722987208043732520057752944644),(78,9187550532977523703905),(84,8301827554674377588872),(88,563007134804353069),(89,56631157776391),(94,999887088206897294),(95,68312389455026564260602003),(97,626468994877572400713565511733),(98,1139534965237276850),(99,1017931177758515355),(100,1121523316176986177),(113,16979255381),(114,14228553877),(115,8412688192242479177875),(121,1040455223477985427),(129,3689691127350883926025),(137,216060075130907),(141,1139534415481471191),(142,1139536064412590180),(143,106110992842804),(144,14905541204447678767136),(145,139102516093015),(146,1143983032077131829),(158,288265014660677676),(161,16980385985),(165,463926289976598566),(168,38388006882156456922431532),(172,4686036001855420047430),(186,1121513967375269952),(194,139104865656919),(195,1324114368627269641),(200,123703179010133),(202,247613700334972262161370365956),(203,9335174024613211046088),(206,1013428127551528980),(207,71939646596775861007605961),(208,257516917532217056534332588038),(211,1040457423105220809),(216,138551351550127),(219,14429855913),(220,8707894634869595381927),(232,41376907172468195740948850442381262912),(234,7084364967106554347584),(235,175375997321260),(247,140204712665277),(251,12819341489),(252,8301989711202689261733),(253,567043036587551853609265561768),(256,17114603692),(257,8781681617761436278953),(263,118210453455014),(266,125906699329705),(268,123709488177345),(270,101167217893526),(273,68010268698528071260086292),(274,13221855373),(275,139103723774005),(280,76170591758970140204089492),(281,35738154803217),(286,140203303690433),(288,68725852823612),(289,3320765255823652986886),(290,12483698833),(294,1035947224730230935),(296,1013430876934693072),(299,631419546182595704090252279953),(304,140202833838225),(305,77078282337941882249027756),(307,117656267792479),(312,6308945939),(319,9335083925129450070164),(320,127006345150599),(328,1035953272043544681),(330,1139537163924217958),(332,140204444491991),(334,3726571094801937383432),(342,454914145603985449),(350,16711688361),(354,15053115177380602298444),(356,126457259958377),(357,1564844),(359,125907034955957),(364,544975691784421417),(365,3542202753600629358668),(375,3837386691975114727433),(376,46733606740021),(377,563017030409134125),(378,116556621946973),(379,314456416978594864539795243012),(382,1139533865389334624),(383,41875732724520524282262708627278569513),(385,8449568153646822473861),(386,138551351550132),(387,1148556456263917743),(388,1013431975908450337),(392,8449568167941815566429),(394,174830805057599),(395,4501460462632102674469),(396,88859885128368867581952006),(398,12953575596),(399,139103590424753),(403,495453140528439366),(407,17114325164),(408,140202632134828),(418,454899300049461268),(424,9408884439714182652111),(425,123709689569484),(426,3837377671029682724905),(427,2147663877),(430,9334921797191326769302),(431,110016271425549869557055508),(435,436895898602676297),(436,4612154448319139618824),(447,70125667467949770584432773),(457,574473095154568256077478568134),(469,2576175541247353122954442047037481),(472,70125667467950870096281735),(474,562985690569449504),(475,1044962122311327879),(477,8191322758109539254407),(478,3579051196404516429865),(482,563003284097703977),(485,463918595274473513),(487,3837283095438514462741),(488,314474552415622775944287592494),(496,97867676024895),(497,66498779337646440900501652),(498,1139536064413335652),(504,572010484829167681),(507,1044958823038181577),(508,123708011126856),(509,1567320846489067599),(512,224306412503116),(519,38388006873149258003284014),(524,1751951388109856789),(527,71939646596776410226475208),(528,314467903028457981456219783174),(529,76775349870719781284741294),(530,216057591799814),(537,69827377635407),(539,38387896246746154290192452),(540,38387453479846891496267846),(542,123315045723609250320875537),(543,869299194305118377),(544,387355199229968388),(546,4464607518428148318249),(547,311992023466418580665611681865),(548,8191286718314249928849),(553,9408807865323961450646),(557,127008962633926),(559,563003284902903825),(563,14610384306913283522592),(565,8781650092015966797969),(569,3984965150914137202761),(582,108312969494662),(588,1139547059529613432),(591,118210252128422),(600,77078356097894921062064160),(601,15101255893),(612,468429891483254789),(619,574467049787510283661124100128),(620,140204444541154),(621,1148557008301646014),(638,4686035998008270356532),(645,74961665957369358910537878),(647,8486529200182671515712),(654,8080646798915438805127),(655,127008962617540),(656,75566202618122521378521275),(657,38387158331941711673212932),(668,490925348289396781),(669,12839492372788973043793),(672,4686036000755103023157),(676,104465953087511),(678,138553499295956),(681,896308142047813730),(691,1148519072196460567),(692,140204712927439),(694,69521425950599287018160275),(695,1013430327178862752),(699,7379562412979373547584),(709,869294245831606438),(719,4685968447862754230310),(725,8302021240249244057760),(726,123709488275616),(732,213861857525859),(736,109962438271113),(737,1013423728363749521),(739,3726688205987186515988),(741,1040457421426327604),(746,3984965149812410785837),(751,1062963875161890992),(754,4612231004015917965384),(762,468430990793383983),(763,563003285440143392),(764,68725651152941),(765,1013430876867469457),(766,544758907138607916221928480809),(767,5172633488774476053746941877870742),(768,309514329667076999896604573728),(772,382846104058011680),(775,486445391383535689),(784,9150598488138068787264),(787,1040457422299799716),(792,2515276312909971341079932716826660),(793,16711999657),(798,136904567431369),(803,3837251568588701106181),(807,1139536612960993444),(817,9335097462319832858797),(819,8560320698775009263749),(820,136904567431383),(832,414377898989232148),(833,616566079173813657413963399328),(834,1148545463832322223),(835,9335092958719869878472),(837,851230912812589076),(840,995399427202392084),(841,9335016377178527531072),(842,76775349870719781553152165),(866,468430991934496847),(867,9408879935014238224577),(868,1121522215726686392),(869,136903694680233),(883,563017030140862524),(885,4686035998007800537120),(886,1013430876934693071),(887,563017579627978772),(892,123616502437752869096587270),(893,4686036000755103023164),(895,76472675126447619791421493),(896,129757876101284),(897,14315123807345938309124),(900,3394583758416938303494),(904,13503588686185123004494),(905,1013416031379955872),(907,9335083946563684704276),(916,140202162692297),(917,213856219611140),(918,46732801212424),(919,1148520721666113702),(920,218254266122244),(921,53329065590801),(922,213858904293420),(923,222652312633348),(924,3318039),(925,224851335888900),(926,69827377619015),(927,21762140573662811898560516),(929,3318025),(930,4575224926977527496773),(931,77077212210552893074104390),(932,1148545463832068262),(933,140204712566957),(934,544979540276461609),(935,3252501),(937,3837377671029682503685),(938,3350805),(940,3252503),(941,468430992672219143),(942,139104060145843),(943,69825297129531),(944,69218862422775455957721223),(945,3219739),(946,14905261979071758606377),(947,58035486826500206619902100),(948,3350817),(950,3219749),(951,3252517),(952,4612176961917619044372),(954,3350821),(955,549710364953614057677974142984),(957,3252519),(958,3285287),(959,631407757716949871963026022534),(960,3350823),(961,216057927548972),(962,1787960941393371154),(963,217707194990636),(964,8449478084953011200150),(965,222105241501740),(966,224854020571180),(967,37782953708079925550268453),(969,1148555359436914878),(971,3350833),(972,3173168776439746789396),(973,887255859863134228),(975,213861052039244),(976,216060075294796),(977,468430990793498671),(978,562979093835259945),(979,8412616123098266935360),(981,802216581217963555740656402436),(982,139102583201876),(983,2555858464184223903072915336577042),(984,3187007),(988,572024227247915055),(989,12953395335),(991,468429889805295621),(992,3252549),(993,9335174023512558469308),(994,3318085),(997,3252551),(998,3318087),(1000,222657145061452),(1001,14757823148216879308818),(1002,217709342736460),(1003,1031448024424554697),(1004,224307217989731),(1005,140203236532443),(1008,9298285031266909667452),(1009,125352446599241),(1010,3318097),(1012,1134986279256858657),(1013,3763397025106856566790),(1014,70126147051758943091368069),(1015,9261238420729274294334),(1016,47831507533831),(1017,9408961001457939103841),(1018,3318109),(1020,572025876515348512),(1021,722988418703555085364703068164),(1023,3318111),(1024,53330676531260),(1025,17593729712135),(1026,3219821),(1027,15053106167432971141196),(1028,118478567708927282362253318),(1029,3984965149811403989012),(1030,172884213794311043373052668386732539232300),(1031,127008962617545),(1032,2028463815869511285277479353352196),(1034,35893476405906340771916291949279485993),(1038,3837377668281373466665),(1041,140202833862860),(1042,9408911450314413629510),(1044,17114554558),(1045,138542827675701),(1046,1026930674324283433),(1047,18135842856281024290144260),(1049,896320791397974151),(1050,468400752277372935),(1055,126459139006569),(1059,62568921720526574835605640),(1072,55615273643698656868229193),(1079,139102986444973),(1080,3394583758416938008596),(1083,101167217819798),(1084,544994935452770372),(1085,4464575992131244785671),(1087,37480279499791652702765088),(1088,47832312840211),(1089,140202833830081),(1090,7896071221203576725568),(1091,269901457077455982749745725444),(1092,37782474056700813969571856),(1138,463922444504809545),(1139,463924093772251215),(1140,46732801212438),(1141,104465954152598),(1142,69827377741886),(1143,1026935627428962436),(1144,68726255427661),(1145,69825297276990),(1146,46733271195701),(1147,9408812373322977894601),(1148,463922444504735766),(1149,29140413874181),(1150,1071984270166614182),(1151,18135842856281025699545094),(1152,10804707336),(1153,15032918049),(1154,51682885394454),(1155,1130524467246309524),(1156,1022421580360491158),(1157,1842020079102066708),(1158,50583374045204),(1159,1013428127551529110),(1160,7969952822025367494789),(1161,572025878663061551),(1162,70126147029208501911461908),(1163,1040457422635442382),(1164,3557064723),(1166,8006751685094735937600),(1167,140204712886460),(1168,1116981226327769152),(1169,140204712960220),(1170,1139533859148005463),(1171,4649007398023202455628),(1172,17114587340),(1173,139103724937380),(1174,140204511576257),(1175,140200081932438),(1176,3837377681477190885412),(1177,127005741097110),(1178,51133398310982),(1179,4021822604766240997454),(1180,1044962122311000230),(1181,8523368657784919367830),(1182,1139534415280136405),(1183,51683154124822),(1184,968384434159108228),(1185,32989308690452),(1186,140204713017532),(1187,1652882090032988199),(1188,1148557009174143191),(1189,8486529217774857560160),(1190,2875675),(1192,9664471073),(1193,534854477731978009061391564837),(1194,1013427027905683604),(1196,139103590645948),(1197,3320765255823988736044),(1198,1148555358832640172),(1199,3837386691974577856580),(1200,959370087072440467),(1201,140204712960188),(1203,3837359664329499680776),(1204,28715308972093318854197292),(1205,1031448024021803144),(1206,69822255232231323395088406),(1207,31131979875570177766735876),(1208,105015844151461),(1209,139102986543292),(1210,1787975784867209222),(1212,309521886043722883689045409836),(1213,69825498669118),(1214,1139541563179573456),(1215,1139534415481462938),(1216,9335065933273479381197),(1217,14942101408078381514758),(1218,46733808001044),(1219,1144045712428294318),(1220,1139538263033618601),(1221,50583239294995),(1222,905329639316308104),(1223,454896551270359060),(1224,117110136283270),(1225,1017935026518900883),(1226,50583239565331),(1227,574469467639149514019320365076),(1228,69827377725500),(1229,572025878327337013),(1230,8560320698775009566884),(1232,851249055224209428),(1233,8560262144832491298952),(1234,4612140932571314167849),(1235,136904768684213),(1236,4706086068968265568331064403099785),(1237,572010484829143110),(1238,1121518367771648213),(1239,69827377741871),(1240,4095636601008770613294),(1241,436900845800923153),(1242,140204713033950),(1243,631418941461494533986939224198),(1244,16711868617),(1245,2454426608217461897916756739112964),(1246,139100905971886),(1247,1035942826683719814),(1248,103366442524836),(1249,120411020517526),(1250,631416522428970897253002395718),(1251,30226466255621554296102916),(1252,554002134774620196),(1253,101167217803412),(1254,74960780054223979448803410),(1255,140204712984807),(1256,124807321944214),(1257,463926291520200745),(1258,990910129817329812),(1259,81919790981188),(1261,851262251578654805),(1262,454910296507981865),(1263,101167217688724),(1264,137454121795771),(1265,30527775292244086690578438),(1266,3837377660034230853670),(1267,12013912236),(1268,1013431976244912329),(1269,807170154911494033511581073480),(1270,10133700616),(1271,563000536660975669),(1272,3726625148993387438100),(1273,40134926139414),(1274,572010485164728385),(1275,8412616123095850721344),(1276,1013430327178879111),(1277,1062977069368320165),(1278,869299193499615293),(1279,123710025187532),(1281,130857454665901),(1282,8560329672983143260247),(1283,136904768676053),(1284,9408974512256620175567),(1285,563003285574426692),(1286,16712007861),(1287,562985691106377760),(1288,140202162405542),(1289,140204578291884),(1290,69827377856604),(1291,67626139820052),(1292,414377898519330836),(1293,454914145604149268),(1294,1002769818758124531896023425045),(1296,4575080794195117850668),(1297,12416524352),(1298,68010194884595608055971974),(1299,3837386676580475330592),(1300,4464566976134219612168),(1301,468414496642506790),(1302,972895731307806868),(1303,21441953300487),(1304,222656809050118),(1305,38387896237737305700835372),(1306,7859258839086304116829),(1307,68727664648261),(1308,69827377872990),(1309,855785095948501142),(1310,15089828505596316499972),(1311,69823804956923239918264470),(1312,563009333156831302),(1313,68725181653069),(1314,136901345706132),(1315,4538191810746502094868),(1316,563009333223923732),(1317,68726725247027),(1318,106115624247446),(1319,125907840344240),(1320,10804690952),(1321,140200686035079),(1322,563003285440069692),(1323,71335183677961895981514920),(1324,1139538264443338916),(1325,382843355278901268),(1326,3837386693622905561120),(1327,828761849185280148),(1328,46732801359908),(1329,12080291861),(1330,2109620688057955812204622354128902),(1331,136901815607460),(1332,55528894308371),(1333,136901949825174),(1334,563003284903239712),(1335,436896997912944672),(1336,12885696545),(1337,127008962699471),(1338,572010485164662857),(1339,140204511707358),(1340,140203706245310),(1341,122606351818844),(1342,1126004373065261210),(1343,136904567431381),(1344,4706086069875033720009534223843460),(1345,16711983297),(1346,29139205685253),(1347,972895731106103391),(1348,563000534983155732),(1349,572010484829044787),(1350,436900845800652817),(1351,40134926139412),(1352,1121522216464916676),(1353,1026853703946412052),(1354,8191210135129613820046),(1355,1071986469257216049),(1356,454903698095939622),(1357,869295894830612630),(1358,137454121820307),(1359,3837215523849770246152),(1360,140203706269883),(1361,1040437078246555688),(1362,40134791921671),(1363,76169411045734638519992468),(1364,46733271146532),(1365,139103053717710),(1366,292763115857379348),(1367,8449622216635707891860),(1368,130857454641328),(1369,1121523864994226360),(1370,4058752127208035762198),(1371,549710364953614057677974216736),(1372,631418941461494533986939224071),(1373,106115221422225),(1374,139101174431904),(1375,571992889958408224),(1376,72241914774010535626440844),(1377,136904298897592),(1378,16711999672),(1379,8322211925),(1380,1121523316177813670),(1381,1013430327178879174),(1382,118761685827731),(1383,3837377677628094578708),(1384,1148555359034204353),(1385,109960826789897),(1386,17114808545),(1387,123709890928846),(1388,3099287203109908037636),(1390,1044961021591396497),(1391,38387490413869084560539692),(1392,3837386689776091471910),(1393,136904298799288),(1394,9298194951023394496617),(1395,1013428677710028960),(1396,121508518387858),(1397,59927746158624),(1398,123314012683421475182051360),(1399,12953575601),(1400,972894630655205523),(1401,16980295892),(1402,1013431976446255264),(1403,1013428677844263072),(1404,1121524414547656776),(1405,69823804758733514997424190),(1406,101167015452695),(1407,544975690307805220),(1408,71335183677961896854233301),(1409,47833655017479),(1410,1040435979876712623),(1411,101553347930352102320373776),(1412,1148524020201046182),(1413,1139516820946329777),(1414,123315045737117300424278060),(1415,1035937873579024425),(1416,139105000005820),(1417,463918595878494230),(1418,11953940565911451246596),(1419,4686035980413802225696),(1420,9408911461310067622054),(1421,1148524020201070752),(1422,38387896237737306506248268),(1423,140204511650014),(1424,1022418282630906004),(1425,127008962560166),(1426,9408884439714115428528),(1427,12953321524),(1428,38388006891177951573426236),(1429,563017030140936269),(1430,140202699505868),(1431,1148557005885472949),(1432,9335183005970720981142),(1433,495453140528439334),(1435,8781695140107338227888),(1436,1148519072197345430),(1437,544992186539229222),(1438,463926292795432998),(1439,32946918298147842523758608),(1440,1842007436194955310),(1441,140203236270257),(1442,8302007728900136337558),(1443,8523409190730717511816),(1444,8449613206687674122437),(1445,463918596079820822),(1446,14228299911),(1447,136901949825159),(1448,25692551701197325070286852),(1449,574473393843658247406673633301),(1450,139101174472878),(1451,29140346839060),(1452,1139534414205665352),(1453,69827377872958),(1454,140202632265900),(1455,1130533264211607716),(1456,98417364869254),(1457,7084198282787278815252),(1458,9408969986663806828596),(1459,139102651064521),(1460,15089819498399276343302),(1461,32946549349750620708782124),(1462,12080816263),(1463,3800484182883404423206),(1465,14647106647829904506884),(1466,126457260597391),(1468,631418941461512557183219908808),(1469,106115557081140),(1470,139101174472756),(1471,13503588675189469831246),(1472,9298185943824139755625),(1473,140203236565161),(1475,218257957208073),(1476,29139809861637),(1477,10256777037091996581897),(1478,563003285440168001),(1479,846777897163571333),(1480,138001394286764),(1481,4612172464368527310884),(1482,3136320334185749331972),(1483,455616642962588512647180361801),(1484,382843355748802580),(1485,140204712902846),(1486,584377824689863829335480598569),(1487,247615816471723975772100722760),(1488,4685972948162437439538),(1489,4685972947612547407904),(1490,1026926828717899792),(1491,1040449725718405270),(1492,387322213545590788),(1493,247615816471723975772302065736),(1494,257522357292554423749882986500),(1495,118210453504178),(1497,68726724984883),(1498,130855373971601),(1499,140204712845519),(1500,53332421550148),(1501,572010485097603104),(1502,140204712845502),(1503,69825095983126),(1504,106115490029732),(1505,103910358917182),(1506,1148540514956067020),(1507,4021840617514677665836),(1508,76473745609631424151191720),(1509,1040437073750261812),(1510,4575067281746565644332),(1511,1139535515060002990),(1512,140204712845505),(1513,136903762026592),(1514,117110136447109),(1515,70126147164368727669645445),(1516,887265758219247657),(1517,122609976590540),(1518,14967038156),(1519,454910296977907753),(1520,572024229395554336),(1521,118209849376915),(1522,140200686092433),(1523,563003285440004149),(1525,1148557008301629621),(1526,981902929958609095),(1527,118210855485512),(1528,14429642884),(1529,563003285440167968),(1530,1139536614907257008),(1531,53332153114644),(1532,2662705),(1533,68725651497020),(1534,29319956398883712532529156),(1535,257517522770011703888121495556),(1536,3837377666631099293701),(1537,98966181159044),(1538,68725651234869),(1539,69827176046639),(1540,53332153114677),(1541,5922721126019523290836145675747332),(1542,8707800048278948495422),(1543,628944875140655644594675253422),(1544,3542180230654153293840),(1545,68726725025851),(1546,1819489987478298665),(1547,3320778767723590647824),(1548,38387896273771601955930159),(1549,3837386693624248025165),(1550,17114833118),(1551,38388006882170751916015677),(1552,4575283472122610548780),(1553,571992890025566240),(1554,127558852821167),(1555,16711688264),(1556,2361444477154332344336),(1557,1040453574143418569),(1558,454911396825079861),(1561,999917329072070806),(1562,139644487065687),(1563,4021840609816753848364),(1564,292768064733552672),(1565,572010484829118496),(1566,140204712902837),(1568,688378080897443153892555792402),(1569,563007134804615245),(1570,869298094323663023),(1571,2324523968508660645906),(1572,140204712902876),(1573,490938544308133925),(1574,46731995906053),(1575,563007134804648013),(1576,68725651284027),(1577,486445391383175204),(1579,4021840607618468773892),(1580,88859885128365020432351272),(1581,3837386691975785865248),(1582,139101174407332),(1583,3837314625581896466439),(1584,77078245336349749439611014),(1585,17114833111),(1586,968379481457655872),(1587,1010278759292085874705953980433),(1588,1135029716073300092),(1589,12953526324),(1590,1148545463832150192),(1591,140202833797292),(1592,990910129817288852),(1593,88859885128365020432375848),(1595,106115490029744),(1596,468429892825489444),(1597,567488191557648428),(1598,123709421158521),(1599,96114288681857373589422126),(1600,20771662158012111122200733704765407252),(1601,140203236507838),(1602,436895898267099168),(1603,15101075508),(1604,1148544913740849353),(1605,468430992873545735),(1606,441397847553171506),(1607,1148548762098712766),(1608,50583239565348),(1609,140204511576236),(1610,999917329072046230),(1611,4575211414528975290444),(1612,314465183056012789434441646124),(1613,9371959417022582866041),(1614,140202632290476),(1615,1062977070776754213),(1616,468430992873914404),(1617,1044961014946766885),(1618,106115624304785),(1619,1148544912331448513),(1620,1031444175731146949),(1621,127008761307337),(1622,1062975421241958576),(1623,9371981942711529709673),(1624,1139547610292125864),(1625,138553499295951),(1626,139103590383803),(1627,1013430877136019657),(1628,1824027674583752780),(1630,104465953792135),(1632,887266306096152584),(1633,1783495277937418316),(1634,8486515701484524347494),(1635,802216581217963559589350285382),(1636,1004420928631717972),(1637,1121517267924459668),(1638,563003286044188704),(1639,140202162454706),(1640,140202632290356),(1641,12953534641),(1642,314474552304933305401481699348),(1643,70126220933327874010955926),(1644,968391031363379333),(1645,972895731106570441),(1646,140202162454709),(1647,14429986868),(1648,140204712829133),(1650,490925348289355796),(1651,572025875709927444),(1652,101167216721928),(1654,4787215711312250152694669966196900),(1655,3837359659931050475552),(1660,3837386691975651647561),(1661,4612154448320548937801),(1664,1067478469435760772),(1665,807168341448901064183173947460),(1672,9335083944373252595860),(1673,468430992672694351),(1674,468412297619251205),(1675,224853684822022),(1679,5172564151737207253092909745405990),(1680,563017030878896181),(1681,1076486768202145926),(1682,101166210342935),(1683,104465952989207),(1686,1035950524204638342),(1689,869299194036617249),(1690,139105000005852),(1691,9335174024613211054177),(1695,569517707998579934010404946054),(1696,69521204589670402100478086),(1697,1139532216055480524),(1702,455600322464023716252833472585),(1703,1044961022799421613),(1706,1121526065091354820),(1707,10134634628),(1708,1237124),(1709,972895731307823254),(1710,57430765635211376213024841),(1712,8486358059002610696360),(1713,468427692459999249),(1714,4575283472122610548773),(1715,224855966539780),(1716,28413077566733106960474116),(1717,1031445275377049801),(1720,869299194305118383),(1725,563003285842878496),(1726,563000535318634528),(1727,1013431976379097248),(1728,52232909922324),(1729,1013416031379914917),(1730,17114833109),(1731,1126026915805282482),(1733,990910679573217413),(1734,140202632265903),(1735,1013431976714756297),(1736,123709958094993),(1738,9408884439714182586569),(1739,140202833731774),(1741,70126147096801536703266948),(1743,8449581680390569533588),(1744,70126220946839223790018693),(1745,17114456254),(1746,626467785877943291241995747504),(1747,9408979025751919280321),(1748,8707908163812835532964),(1749,972895731106570390),(1750,1121518367436087446),(1751,16711876809),(1752,1062972121566273712),(1753,122601385541654),(1754,972894631594926228),(1755,436884902143926289),(1756,1076417492459208774),(1757,16711999704),(1758,136904701681880),(1759,16711983320),(1760,1148541614534819985),(1761,999917878962176135),(1762,999917878962151559),(1764,1040453574143393927),(1765,136904768757975),(1767,16711876801),(1769,1139528917520589001),(1770,1130525566757953671),(1771,123709488177287),(1775,3726571094802407170056),(1776,1071986467646464175),(1777,8449581680389965119635),(1780,851278742642139177),(1781,8781695141207319584934),(1783,562985691106394148),(1784,563003285440045109),(1785,1148545462221480112),(1786,1031442526463713481),(1789,9150634525732254580777),(1790,999919528296767638),(1792,125907236135081),(1796,906210194384796718875747663942),(1799,1139541561568633005),(1801,1139548160517439581),(1802,8781713156154913759408),(1804,140199679279254),(1806,125906229469332),(1807,106115221471255),(1808,563003284097843253),(1809,15052980062794308763721),(1811,136904768757973),(1813,1035953266741813289),(1814,88859885128367218314510342),(1815,127008962560169),(1818,119859586490514),(1821,2535603286540910613948541442342918),(1822,563017029805056045),(1823,563000534513369133),(1825,71939646349011352927617092),(1827,436889300391763990),(1828,2361444477154198085648),(1829,106115221569702),(1830,53332622835729),(1831,101166815166614),(1833,1040457422434017446),(1834,122060220809414),(1837,1148544913942175945),(1838,140204712763580),(1840,1031442526463664276),(1841,140204712976574),(1843,27204004159657838140555282),(1846,1130525566757953686),(1847,572025879535558743),(1848,563003285574426644),(1850,423386198426525717),(1851,8449599694789079015572),(1852,16711852233),(1854,136904768757961),(1855,563003285440184340),(1859,999908529421893767),(1862,314473646016437503046470606892),(1863,53330676514864),(1865,954875284611965093),(1866,1139538264174731440),(1867,1139534415213011092),(1868,544996034964398118),(1869,544992186538844167),(1870,544994935452770340),(1872,1837521980522930254),(1875,454892702778163205),(1877,468430988847120391),(1878,2039977),(1881,35736879530001),(1883,1126026365982359730),(1886,16711876789),(1889,1139548710005170348),(1890,5839044627),(1891,56630687899667),(1893,4058752127208774099017),(1894,495452590638293065),(1896,139102986346669),(1897,139103322218702),(1898,17114833121),(1899,1013431976714739913),(1903,31133160660864922755940356),(1905,4649011904371877331020),(1906,66498779337646440900370566),(1907,125907840344228),(1908,563017029335531597),(1909,10773348927599706152964),(1911,9408852905719624155286),(1913,1139534415213011140),(1915,69826371084375),(1916,8302034716959037333646),(1918,38386900045993434027507756),(1919,4464566973385440542788),(1920,1022438075987951764),(1921,53332622811168),(1922,31435797993673398306627605),(1925,3837386691974174941191),(1926,17114456257),(1928,8412679160296561352741),(1930,468400752277233669),(1931,1071984268623061157),(1933,2140029502325107515398),(1935,122060287959187),(1936,1139538264443191472),(1937,454892702778335252),(1940,139104060407987),(1941,14227513365),(1943,14161494171),(1944,3542193746401240399948),(1945,572004986935435337),(1946,105565801316527),(1947,3136216737647807332357),(1951,17114603644),(1952,1148555359906676908),(1953,27203967239142594794635270),(1954,1139534415213011077),(1957,140203236565158),(1958,30830929165428868883472390),(1959,53332488618001),(1960,46732801130504),(1963,4095636594410358423596),(1966,544975690307805222),(1967,53330676531248),(1968,9187491977934352736390),(1969,140204712845493),(1974,468429893160902701),(1977,1842007985816510510),(1978,4685936917166730846270),(1979,31131795439656287464644612),(1980,436889300391763988),(1983,1148544912062988454),(1984,161082346160172),(1985,68726725238869),(1986,468414496642506788),(1987,1035941177416278183),(1989,69827377856572),(1993,454896551270432809),(1994,4058752127208505663561),(1995,572010485164728400),(1997,46733808074805),(2001,454910297112125493),(2006,68723436593188),(2007,572024229798330447),(2008,572024229798355023),(2010,454910296508039221),(2011,2535558722512147150374194114510852),(2012,68725584339012),(2013,563005484866117705),(2014,572013783632502857),(2016,3837377666631099293704),(2017,3837386691973973352455),(2019,3837377684775725506565),(2020,4464575992130506661895),(2022,3837359658831538552840),(2023,180754056774254434498985984009),(2024,69826370871355),(2027,68726725271643),(2028,37782363340203724858834988),(2029,68726724976693),(2031,104465752727702),(2035,1819524072808636460),(2036,563017029469773901),(2037,292763115857453076),(2039,554003234286264358),(2041,468430992672546863),(2042,954875284611965065),(2045,47831507435527),(2047,4021858607171692167176),(2048,97868280283286),(2049,69825297096763),(2051,15089900570890291265540),(2052,140203236565190),(2053,97867676172414),(2055,123709689569486),(2058,441403896880578610),(2060,572025877991931983),(2061,15101280465),(2063,17114652897),(2064,2028451434957481429006789376000004),(2065,1013431976714780832),(2067,68725584339004),(2073,1139536613296603300),(2074,1035923583082487951),(2078,9408979014206577254596),(2081,140204511649982),(2082,4058752127206894723113),(2083,1639370194458026028),(2084,110016861721360227189096492),(2085,4612172457768235868181),(2086,2662693),(2087,10810242428942808555524),(2089,129757876101316),(2091,104465954029703),(2092,69827377356839),(2093,123709689569481),(2095,10805051408),(2096,140203236507841),(2097,140200082030758),(2102,12953329760),(2104,722987208486467894123423760388),(2107,30225285519868054475153412),(2108,17114579116),(2109,37480242588286357860892692),(2111,17114579119),(2114,563009333223759925),(2115,17593662578695),(2116,67623992074276),(2118,1819489987679658030),(2120,10134536324),(2121,1008905279020638229),(2122,1837528578062385196),(2123,563000534983155748),(2124,37782953708079374922121269),(2125,9664208929),(2130,3837251556495415623687),(2132,1842020078497988625),(2135,1044962118687047830),(2136,4575080794195117850661),(2137,4575080795294830805029),(2138,40136536653841),(2139,138001461330070),(2146,17114833077),(2147,140204712779966),(2148,9408879922918737887377),(2149,238718270792957957),(2151,53329065574417),(2153,136904701649097),(2154,314465485176818752197870370822),(2157,1076464776895651990),(2158,136904298659912),(2161,1148557008771539137),(2163,3874271165776117669908),(2165,8560320698774204096645),(2166,126451958226985),(2173,1040455773367926985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74218dce6f111d 0x189404e86790b1a 0x65c44c85310b76 0xc6a0e8ca83111a) (w 0x189404e866b09d6 0x136444d8d371132 0x3ab40e88dbd0b76 0x13820e8ca830192)) (q (w 0x394c1d984950536 0x102418d84f10d92 0x7445e4880f1132 0x2a0c33c889b1d5a) (w 0x274335803109b2 0x27606486250b76 0x46a064c2e91551 0xe2420441d189de))) (q (q (w 0xdd63548d208637 0x65a1c2c0e31175 0x36ec6588bc91602 0xc431285bb0caa) (w 0xe463728520832f 0x192442681251095 0x136454180311aaa 0x4960cb885d0b76)) (q (w 0x7e62ed81f914ad 0x168c2d3868d0d05 0xa5c1c843ad89de 0xc1422886050812) (w 0x16ec2d78683144a 0xe4600480310c4a 0x113c301829b025d 0xb5c18d845b0cf2)))) (q (q (q (w 0x16ec06386250dca 0x101c7b08ac88537 0x361c16e849b052e 0xe442d083050536) (w 0x2c1358ac5032e 0xeb432b838f0012 0x7e432c81df018e 0x189427c8c250062)) (q (w 0x361a005c5bb09de 0x2c2a886e50a2e 0x196432b81df04d6 0x309401884f903f2) (w 0x2e0cb85bb0c4a 0x22bc17490931731 0x4941b2800b1122 0x2a0c018884b17a6))) (q (q (w 0x2746dd819710ba 0x33451e400b9d5a 0x32c40a409d81a6 0x31e0a78b931016) (w 0x9e2092c2eb0f19 0x13d46e7419786ea 0x22344ee888a83f3 0x149c4d242979126)) (q (w 0xc84582429b8bfa 0x100404e890a85af 0x166c781852b08b2 0x277442b409d8b32) (w 0x212a18dc84f05bb 0xc8c82b40218042 0xdd64ee88ae8643 0x21221c7c31b10a1))))) (q (q (q (q (w 0x30b44344391856e 0x218a1d6c86d10ca 0xc6c1d64297852e 0x2b1415b88511096) (w 0x2c3158e27141a 0x372c42a90d310aa 0xa6a15bc62b10aa 0xc3c4f143ad85d2)) (q (w 0x38821e6c2e90692 0x34c06687371fce 0xbcc09b8b03079a 0x35c738888e879b) (w 0x277442443eb9be2 0x116c1de886c88b7 0x36ec2758297056e 0x212c56282b50c66))) (q (q (w 0x2144005862b141a 0x116e4278dbb09d6 0x1256454808f113d 0x18ac506808f10a5) (w 0x21cc17f884a811f 0x125404788990c66 0x116c6dd862b141a 0xbfe15b8ac5056a)) (q (w 0x238c24ac3370fe5 0xadc22d808f05fe 0x2bcc42e408f8c56 0x23c73c84f105ff) (w 0x2a945d6408f9b76 0xa76037861d053a 0x1bc08680cd01a6 0x22b473c889f08b7)))) (q (q (q (w 0x3c440ba8df1026e 0x2c2f18869117a 0x23c5628633056e 0x5d63158a0d1096) (w 0x227422dc14f08b5 0x37c409b88b110ce 0x5d427584f1052e 0x18cc15b800b0bc6)) (q (w 0x23c56282b51b76 0x5d63158a0d1096 0xa5e15b862b0929 0xe5e51983971019) (w 0x3d5a24dc4c507d5 0x39bc1798fad17c2 0x1b3c09b8abf029e 0x39e445144ad9096))) (q (q (w 0x1b0448e84ad1162 0x5d424d800b0bc6 0x36ec56282b5011e 0x18ac15b8a0d1096) (w 0x2b44c18120895b 0x4dc581810b1ef2 0x12b4426806f1096 0x283456282b502ea)) (q (w 0x2192256c62b056e 0x219c4318e79079a 0x1b3c319800b10da 0xad404781750936) (w 0xadc506884b158a 0x226a0bac4ad0c56 0xf3615b862b092a 0x22ac0378a850539)))))) (q (q (q (q (q (w 0x22e40a78a691cf2 0x2c2f1887511ae 0x28344258df10c66 0xf3409b808f0c56) (w 0xadc56282b502ea 0xee4303400b852e 0x37c4010408f8cf2 0xa5e5f8893a82eb)) (q (w 0x24fa14ecc09119d 0x13ac25d42b78aae 0xb7c52a43b9891e 0xe161c288ae879b) (w 0x432224ac14f1261 0x2724690449b875e 0x166c2838c96895b 0x22c19c812a89b3))) (q (q (w 0x2840fa80868257 0x10ec16d4087814e 0x2234071888e8673 0x124436e8d8689c3) (w 0x145e613888a8a0f 0x1bd2290c79f0e05 0x22f229cc2ed0a72 0x1e4344454b8aea)) (q (w 0x4c409a8837176a 0x15467b1884a80f3 0x12ea15dc2bb1095 0x3a1c1e345a19952) (w 0x169e2ad85968b47 0x2e7a2d7ca351095 0x120c7f486f30b92 0x174e5c7884a8b93)))) (q (q (q (w 0x42225fc6b5097d 0x37aa2fec06901a6 0x173425446078c5a 0x1aac2e38a608c4b) (w 0x1ea2e3c0d70d5a 0x2c72011c0a70046 0x3f9a2c7c4590b1e 0x18b4592462b962e)) (q (w 0x198623b89808c67 0x1a0e33f8de10e45 0x2a22347c58720f1 0x29ac42546c985d2) (w 0x1b760418e6e8db3 0x1b96203857d16f1 0x1662134c2691095 0x3b1c5c346fd8a56))) (q (q (w 0x1c1e19b88288e07 0x4222089c1130e81 0x2bac1a68d2103c6 0x5ac425475185ce) (w 0x57e0af884a82d7 0x212a143c2871095 0x23ac425428b8516 0xa26144884a8eaf)) (q (w 0x212a158c2b11095 0xa3442542fb85f6 0xa3e147884a851b 0x212a070c26f01c1) (w 0x37c42540dd81ba 0xa0e141884a81bf 0x212a15cc2b91095 0xabc425416582ca))))) (q (q (q (q (w 0x996132884a855f 0x212a17cc2f91095 0x5b4425416782ce 0x5c60b8884a82db) (w 0x5ca15fc26f057d 0x9bc0bc417384de 0xc16137830482f3 0x212a142c2851095)) (q (w 0x270442543018602 0x1e76533884a8f2b 0x212a3d4c9df1095 0x283442547b7948a) (w 0x202e52f884a8fe7 0x212a406caa71095 0x2cbc4254815937a 0x219659c884a906f))) (q (q (w 0x212a10ec21d1095 0x293442548679642 0x21ce62e884a90db 0x212a43ecc3d1095) (w 0x3114425474b8e96 0x23ae5e0884a914f 0x212a48dcc771095 0x244442540e781ce)) (q (w 0x24764c8884a9223 0x212a49dcb4f1095 0x3374425493f9636 0x255e1378d9a929f) (w 0x212a4b2ccd91095 0x272c42549779c3a 0x260e768884a9303 0x3924c8cee51095)))) (q (q (q (w 0x2f5442540e584de 0x26f61378f34933f 0x212a4e0cb971095 0x2cc442549c99fbe) (w 0x7560ea884a9397 0x298a4ecc26f2125 0x159c42549df84de 0x24ce499884a8acf)) (q (w 0x212a3b3c7671095 0x43144254215842a 0x2836875884a9403 0x212a50fcbeb1095) (w 0x33a44254a2599da 0x1c4e389884a946b 0x300a51ecebd1095 0x2bc44254a4584de))) (q (q (w 0x25864b0884a949b 0x212a529ca531095 0xb3c42540318062 0x7ee13781fa859f) (w 0x212a52bcd4f1095 0x9bc28e427f84fe 0x297e1378b6c8a3b 0x212a181c3031095)) (q (w 0x21dc425458b8b16 0x26a613789a890ef 0x212a4d3c9a71095 0x1dfc4254a639616) (w 0x9be1378a808eff 0xdce1b989851d4d 0x212e00b801514b5 0x299e45a800b1165))))))) (q (q (q (q (q (q (w 0x1b3c38d833911d9 0x10cc39e83dc8673 0x36479b827c94d3 0x2a066c082da94d7) (w 0x432a552c14904f9 0x38c45f4aa781a6 0x123c2d04aa994ce 0x219c2ee45a189ce)) (q (w 0x496171812490cf 0x23de24784e911ed 0x24da562c57b1dad 0x24de4cc8f8b0482) (w 0x2b26370857d0e41 0x3fc3988f030fa9 0x50c3494adb81a6 0x230a578c4c5124a))) (q (q (w 0x2c0645b88cd0966 0x50c44684b30d25 0x2172582cb0110aa 0x2c165828af195e2) (w 0x50c4358f5d006d 0x91c1ad486b8e1e 0x2d5407d82b31536 0x2b1c43581431176)) (q (w 0xd2435cb0510ba 0x3b4c007838d108e 0x13c0d981bb0a8e 0x2c4415582a52046) (w 0xb4408b811501ca 0x27240ef86df04d6 0x15d407d8129025a 0x262201ac4e1036e)))) (q (q (q (w 0xa9455181bd181e 0x39632e819b0556 0x3ca4272844f1da5 0xd432e80e50d7a) (w 0x15d4096870f036e 0x217444884e101f6 0x277c5b14035893a 0x272401a8131027e)) (q (w 0x217427080fb1122 0x28aa01ac88b093a 0x222c01a88630aee 0x6640de837e806b) (w 0xecc35e82ab054a 0x137c007905b0812 0x243c78f8dfd09c6 0x3ec01a84ed1bae))) (q (q (w 0x21ac27088910aea 0x834582849d10ba 0xc2c102830f0412 0x3960188020806b) (w 0x225c30c89171125 0x31f442d41158016 0x6ce0a48ffe8253 0xdf432b86390bb1)) (q (w 0x6ee7558736836f 0x34c06681210c2e 0x19420dec06f021a 0x1bdc6908205882e) (w 0x1e3440d82d185d2 0x6f40a48abf0ff2 0x256a0dec6cf026e 0xb6c746437f97c2))))) (q (q (q (q (w 0x15de02f81ae871b 0x211e31f81670bc1 0x1b241748b5314a9 0x258c45e48638a62) (w 0x245e16582a890d7 0x3eb47ed814f0409 0x2e547d1420583a6 0x20f422b8e4c9313)) (q (w 0x2c163228bb50d42 0x168a389c1410e25 0x20c22d1c59d0262 0x11f442a8b0b9e9e) (w 0xe041f7845708f2 0x361a1f7c5270c72 0x124428c8d9f16c2 0xf1c313880f0a9e))) (q (q (w 0xfbc26281231966 0x1a540b94b178b1a 0x270c5d7854f0566 0x178435d802f148a) (w 0x1c3c50a86490bb2 0x2454426858d0a4e 0x217431c8e610196 0x1a561c08df51556)) (q (w 0x4c409a82571061 0xb7c34a885f132e 0x217448a8a89109a 0x149c31c83811556) (w 0xecc73080cb1bea 0x95e1f78b1710a6 0x215234ac54505f9 0x16ec87d499784ae)))) (q (q (q (w 0x11e452885b09387 0x3c6f180cb00b6 0x1f5c2a189c31a5a 0xfbe1f7899712d6) (w 0x1dc01289a91b3d 0x265c4b583ef0702 0x12cc42a43ef8c72 0x95e12b83ef132f)) (q (w 0xfbe201880f078d 0x95e73c825710b5 0x1d40db896b0a9d 0x367c688826f0d72) (w 0x95c0048a5f0a3a 0x38212bc6390702 0x130c35c849317ae 0x18e41c082570976))) (q (q (w 0x3c234876084af 0xe04249840912ae 0x11a41d8426f8c72 0x293400743b18812) (w 0x13228ec38104ae 0x24421d8c3b108ea 0x14723b0ca0d0d72 0x95c3b083810762)) (q (w 0x168c42a43b18c72 0x149c3eb840708ae 0x370c2dd804d0a36 0x293431c8761001e) (w 0xe0412b84bb0a2a 0x49a28ec3b10922 0x124023810d0262 0x32c28e83f500b6)))))) (q (q (q (q (q (w 0x12ec28d85151b3e 0x1d841d8800f0922 0xe0431c8257149a 0x4c41b18a70808f) (w 0xa1434b88550b3a 0x11c4ce85d90506 0x12ec293804d08ae 0x1f5c248800f1b3e)) (q (w 0x95c52687610762 0x2542023c6390702 0x1ac418404d88fa 0x39dc0658849021a) (w 0x2c2c02685270922 0x11d4204845708fa 0xf9c717404d88d2 0x1e212bc04d008e))) (q (q (w 0x99c2cd813106c6 0x1a5c387846908ae 0x3e2c16f86cf1a42 0x406460f42678c92) (w 0xacc4474285960a 0x9ec35782850aba 0x14ac73b80cb04ce 0x3e2c69085270a66)) (q (w 0x11c2748257142a 0x1b3c0268167028e 0x99e34686970c92 0x32c4218ce70105) (w 0x149c2cd8f01026a 0x214c7cb855d1cde 0x18e413385d91f5a 0xe0423e845709d2)))) (q (q (q (w 0x59c0a3804704ae 0x32c1884267809a 0xba448a8285a12e 0xe0431c8a230623) (w 0xd8e0268167028e 0x9f2188c3810621 0xcac21f4285850a 0xc4414282df109a)) (q (w 0x1340b381470c72 0x99e1b1826710be 0x1c842aa89510b35 0xd8e2938b0a850b) (w 0x1e21d8cc3510a5 0xec448a859b0566 0xabc1b18e770196 0x1a5c34681cf050a))) (q (q (w 0x99c4ce85e10d66 0x11a423e84570c72 0x95c1c0804d07da 0x20f203cc04709d2) (w 0x95e3f48123026a 0x40cc42380c30bb1 0x217431c83810caa 0x13422b859d0a4e)) (q (w 0x13a423e807904ae 0x1244204404d808e 0x1e4026885480f3 0x11c279847508d2) (w 0x11c2798854809b 0xfcc2258f408187 0x12415542578cfa 0x77a133c3f30096))))) (q (q (q (q (w 0x162422a8aa10122 0x6dc20440918cfa 0x20ca142c6b30dc2 0x5b42f0405580aa) (w 0x24a464943638cb2 0x11446a143e790ea 0x338481e89230d32 0xfb631c83810caa)) (q (w 0x29f2137c49104dd 0x146c64e895d060a 0xc1619786e10a2a 0xacc3f68d590f11) (w 0xe047008639063a 0x48c42943f584a6 0x114602384e9087f 0x70411f898707e5))) (q (q (w 0xa8a0e0c6a30d32 0x2ff20dcc1b9037e 0x16642188c1700ba 0x24642ce810b06ae) (w 0x102c4298a71056e 0x1a74074867d0812 0xcbc18281b91212 0x178435d81470382)) (q (w 0x18e41e485d920a6 0x3804293804d09d2 0xfd406184510702 0x14642a7405d808e) (w 0x9dc415884c8373 0x6e42eb86bf04b6 0x17432b84ab028e 0x11c279845107ea)))) (q (q (q (w 0x230c4fa88988373 0x95c1f48090837f 0x70635983050812 0x70453883b10b31) (w 0x6e44ce852709d2 0xfd4228805d0cae 0x11c31c83811c02 0x3d0202ec0c3009a)) (q (w 0xc14204867d0b12 0x149c50a885f0d66 0x1784324865910ba 0xe047739033133a) (w 0x13cc65941b98c72 0xa7c51f41c1808e 0x16ec5028d870526 0x10241e3851910a6))) (q (q (w 0x12ac061885f0382 0xe0401383f307de 0x11c274804d0c72 0x1740dc81730012) (w 0x102422590788383 0xfcc1f781c1060a 0xe040b98009004e 0x11c02684e90c72)) (q (w 0x1a2202ec05d0372 0x19644fd41c19966 0x6e4026863900ba 0x17602384e9087e) (w 0x1a8c34c821b0381 0x6fc2938a150c92 0x2a5a0dcc85f0a4e 0x5ec2f881a90cd6)))))))) (q (q (q (q (q (q (q (w 0x18546ac82cb00e6 0x51c0b888690b6a 0x40cc09182950bb2 0x47c4bb81b90caa) (w 0x13dc27483c90062 0x12d4061804d09e6 0x18e402e8363008e 0x135c3a340738702)) (q (w 0x21242cc86150aaa 0x149c3798a7110b2 0x10442ab8bc682e3 0x16742cc8d7d0862) (w 0x5c44268527026e 0xcbc2df885310ba 0xc41c0863906c6 0x47c25a897709d2))) (q (q (w 0xfb4061805d0792 0x176023804d00e6 0x2a52039c7bb1099 0x3c696844f01e2) (w 0xcdc5c18073078e 0x113c82f80bc80e7 0x1024867800f1a5a 0x1aec41483e700aa)) (q (w 0x5cc313899d0d66 0x18e41c0891500e6 0x11c06580c309d2 0x2172039c3370e1e) (w 0x1ce039804d07da 0x1604292811712b9 0x24420440bd8dc2 0x12bc05e804d00e6)))) (q (q (q (w 0x355a039c05d008e 0x3b9c0fd89090176 0x1341c08073036e 0x323a039c33700ba) (w 0xfcc2048d2d0cfa 0x943138ee7133a 0x2f40398009005e 0x13427486390702)) (q (w 0xcdc02384af00ba 0x19644fd85e080e7 0x1cc02686390702 0x24602a826680e7) (w 0xe5405eca8b04f5 0x6d448b411790a6 0x2ec08b83f30386 0x11c27480cb009a))) (q (q (w 0x30c039885f028e 0xe042ec865902e6 0x3c31c899d005e 0x2ee31c899d005e) (w 0x230c188898d111d 0x1d41f98395017a 0x19640b980bb031a 0x51c017885f0caa)) (q (w 0x18e41c0899d0bb2 0x12bc06580c3009a 0x2ee02384e900e6 0x2f602384e910a5) (w 0x3a478b890902e5 0x1c74482866b0616 0x1aa405e855d0e32 0x32c026863904f6))))) (q (q (q (q (w 0x217c01781470176 0x1b7205ec0c300e6 0x217c42c8a1519ce 0xb2c04841179fb6) (w 0x45c4294091801e 0x40cc2f0864910ba 0x1cc05d85bb017a 0x13a431c83810196)) (q (w 0x1e32039c0c3008e 0xbb42008083208a 0x3e2c30a852b0a66 0x22fc4348fdb142a) (w 0x3d0442f89ab1186 0xfcc1ca8d2d089a 0x10b46558009004e 0x5a432486550cb2))) (q (q (w 0x1ad4240807904de 0x39dc4ce85d9036e 0x18e41c080731e02 0x30c026804709d2) (w 0x124c048402780ba 0x1347808e77141a 0xe0431c836300ba 0x24202ec02704ca)) (q (w 0x99402e80dd01be 0xe04026802706c6 0xcbc39140278c72 0x9c27b885a809b) (w 0xba40cb4027808e 0x242c3f88d16808f 0x1ce29587a080bb 0xe5a048c62b0691)))) (q (q (q (w 0x2d0416240bb8d9e 0x45e01e873a817b 0x14ac0f387f906fd 0x4dc3dc834d0a66) (w 0x1b3c17489991a42 0x65e2ac86fc82e3 0x3c6a0dac3231949 0xb844a141b9808a)) (q (w 0x256c7ec8bfa837f 0x35c3b88c908383 0xd940a38a5a8387 0x79e06b85d90bb6) (w 0x13bc56589f90785 0x95e61c834883f7 0x99e60382071fdd 0x7ee005840703f5))) (q (q (w 0x1e2c137c66f16b5 0x1dd484a42939fce 0x425c1b3908502b6 0xba42df86e70d4e) (w 0x38fa14fc6c901b2 0x1b9c14f82c58d52 0x1034438429f85d2 0x275c14643058952)) (q (w 0x421484c8a548623 0x27aa1b3c53105d2 0x3641b9437f8cea 0x7b60f685d486e7) (w 0x1f24352858f1a05 0x30843d084730b9e 0x25d440b43818a5e 0xf642e7839b0ca6)))))) (q (q (q (q (q (w 0xe0421b84590d4a 0x10bc51443818a5e 0x1bc4254439787be 0xec630f90a48737) (w 0x3be21e3c54712e5 0x8c2e080490232 0xdac37f4023814e 0xec0228a28814f)) (q (w 0xbde5c482f687cf 0x1f5460887c1198d 0x19b42b1843887d3 0xbcc7f343ed8866) (w 0x3f40c9900087df 0xfd60128a2c8327 0x25e20cfc62d033d 0x85442444079826))) (q (q (w 0x31442508942842b 0x4c08b442d85c6 0x2922009c3df07b2 0xbd442e41178a62) (w 0x22e407188c487b3 0x10be033810c87bf 0x212221cceab05ed 0xc038444b9d5a)) (q (w 0x301c611444f81de 0x1f442008091024a 0x1b3c09c845f032e 0x4e60e788488123) (w 0x21220e7c2531091 0x1f8c427416782ce 0x3214493859884a7 0x11565058ac688a3)))) (q (q (q (w 0x62144c6b70511 0x190c42444698c2a 0x124654188c688e7 0x2c7a0e5c1cb1091) (w 0x124e2c183510d66 0x31ac1ad82d716f5 0x12ae2c3906085af 0x188c3638d950509)) (q (w 0xcac39186b30956 0x5ec54c44af8cee 0xa0416b83c11632 0x212445087230d6e) (w 0x19dc1958b431e1a 0x8f431684af118e 0xb5e11e862f0956 0xfa1e0c14f0959))) (q (q (w 0x1ab47b6403f8586 0x12ae8588a2104f6 0xd34186822f0f19 0x12b655f8f730692) (w 0x22ea257c43b1ead 0x102225dc13715aa 0x2b0a213c515084e 0x6c46b044d78562)) (q (w 0x40d227bc2650ba6 0xcdc09689c90116 0x99484d900b0af6 0x4dc42a870f0262) (w 0x14562bd83308117 0x14f420481190891 0x5ac3db81290a86 0x2ba4095416b83b6))))) (q (q (q (q (w 0x2434428412b83ba 0x14540b580cb123a 0xcdc2bd85270256 0x3c4130800f10a6) (w 0x215484d80fb01ee 0x22e09881370116 0x1e52095c903203e 0x102404080a512e2)) (q (w 0x3471a81270af2 0x22419682cb01ee 0x21c02582a68103 0x241328081080a) (w 0x292004c08901ee 0x11fc00481f303fe 0x240c098909b0112 0x2607b87570596))) (q (q (w 0x3c463e899f001d 0x3a025c75701f6 0x12c3ab80f109ee 0x1bea040c33b0dd2) (w 0xb7c0a381a90682 0x3c48e85d30516 0x3c40bd861b18fa 0x1d5c151885701f6)) (q (w 0x212404085e30062 0x2448182650096 0x31f2025c12b10be 0x1d5a040c8530246) (w 0x12c42e808101f6 0x2b3c427404b9206 0x212442b84ed0c36 0x51c0af816d1e3e)))) (q (q (q (w 0x174c3ca80cb001e 0x21e13288150ece 0x215c1d5819f109d 0x21240cc85e30062) (w 0x3eec4274089898a 0x1a74478864505b6 0x101c101864910ae 0x92442c847f0cde)) (q (w 0x19ac21d80891266 0x21743678b5b11da 0x12cc43b8851010e 0xc2c19d84c50aea) (w 0x21e16581e10666 0x31f4040891d1019 0x22407d80868113 0x99484d885f0096))) (q (q (w 0x240c09b812b0676 0x94054404b8012 0xb2c3b381f700fe 0x9942e984f70362) (w 0x8740cc40258676 0x9203fc265054e 0x2b0c57940258016 0x1fc0129090810f)) (q (w 0x960438ead0016 0x3ec27786cb00fd 0x216c005909b004a 0x4c448180090096) (w 0x3e140f58c368013 0xce44278341061a 0x1ee429385350bf6 0x426c7c58999204e))))))) (q (q (q (q (q (q (w 0x1592012c4c50d9e 0x19b42038c3707fa 0x1c6c47687ff0cde 0xb8c175833f0526) (w 0x185426286cf004a 0x1ac40678784804b 0x19bc2428d810f0e 0xcfc38d88ed0672)) (q (w 0x213a025c6cf05c6 0x3a341c685fb19f2 0x12c4cc90270a4e 0x942db88f105e6) (w 0x1314367909b0c2a 0x13b43168392804b 0xeac4278bef0bf6 0x9442c803110ae))) (q (q (w 0x1314259885108fe 0x240c09b82af1092 0x216c095885f2136 0x11aa012c0090562) (w 0x10242bc83af0cf2 0x13cc48e85ab12aa 0x3e2a025c47f00b2 0x26bc3af80bb067e)) (q (w 0x844515405991da 0xcfc1a183d10e36 0xda402c8563126e 0x4c4025884f00de) (w 0x64463e909b026e 0xabc424861b1206 0x2164018885705e6 0xac442d802510a6)))) (q (q (q (w 0x4ac42f86cf0012 0x192c51b88788097 0x19b41e8893680b3 0x1b3c38d88ed0cde) (w 0x1efc138873080ff 0xd041868efd0f0e 0xbcc02c807f061e 0x21e30a86cf1f92)) (q (w 0xfa419f89351331 0xe740ac83ed00fe 0x21c42b80c3109e 0x31f40c8804b0c2a) (w 0xabc424802510a6 0x217c0998903026e 0x24158885b0256 0x12e2ba8d90804b))) (q (q (w 0x7d471a85c10141 0x2344878023024e 0x151c6c840238aea 0x12c040407f8aea) (w 0x10242378022810f 0xcb403f80870a7e 0x8e04080fb0596 0x8c2e18ed31b21)) (q (w 0x217404080fb0aea 0xabc098909b004a 0x24158885b1206 0x251486384268013) (w 0x8e197891f10fa 0x1002012cb5f0e15 0x1c247dc888916d2 0x21e12086fc80ff))))) (q (q (q (q (w 0x2265f081971931 0x183a046c6370fe5 0x2aac26040a1910e 0x191442440a58196) (w 0x2ee15e88488153 0x3712061c91d10a1 0xa5455440f18b0a 0x46563801081ef)) (q (w 0x35c2093c6eb158d 0x18741aa412b8652 0x65e36d8da682d7 0x15b20eec2650b15) (w 0x12cc6d241f3892e 0x2fe06080be83eb 0x99a060c5e5158d 0x183470441ff8416))) (q (q (w 0x92636787b88407 0xfb2133c619072d 0x18641b442938746 0xca606a884a857b) (w 0xa6a196c5b710f5 0x2e4414440c7818e 0x2122144c6b71016 0x92c4244247848e)) (q (w 0x5860b088488497 0x21220afc15f1091 0x18ec424423b8476 0xd5631488488667) (w 0x21221b4c63f1091 0x18d4424438d8c5e 0xace15988488727 0x212215cc2b91091)))) (q (q (q (w 0x8fc424425584aa 0x1d603a8848847f 0x21220b2c1651091 0x62442442af855e) (w 0x62e0c588488313 0x21220c7c18f1091 0x5a4424416382c6 0x1de03b884882d3)) (q (w 0x21220c6c18d1091 0x71442441c7838e 0x7360e68848838b 0x6620e4c1c91091) (w 0x66c0bb41998336 0x5ce0cd817282ef 0x1ea12cc19b04b1 0x66c15f407b8336))) (q (q (w 0xafe2e48ac68337 0x3e2a167c2cf10d9 0x18121cbc2ed0366 0x19bc60c43ab831e) (w 0x295413a8a1a875f 0xf461b585311262 0x70c2e6839b1f35 0x1047db439b81ae)) (q (w 0x2a640b58ddf1f5a 0xaa21f4c06f029e 0xfb6191818f0566 0x9f435686f10ba1) (w 0x2c4724440584f6 0x317a058c1af0356 0x101e13b8a650d5e 0x37ba224cce70279)))))) (q (q (q (q (q (w 0x814233446b9eee 0x33439b8731182a 0x1fc45c4881b11fe 0x319a237c2e900ba) (w 0x1e4423382370a66 0x33421287310e76 0xba404389e301a6 0x21e7108209026e)) (q (w 0x26da242cafd16dd 0x1802260c32b1906 0x13de2ce84310482 0xcb452e873108cd) (w 0x1224803882688cf 0x3b1c1ce84470406 0x28d40988b26888f 0x11fc6e0451598d6))) (q (q (w 0x13fc45c88af1076 0x42400a827a88ff 0xe340e444ff81a6 0x146e12a8519831e) (w 0x147612581630391 0xdda292c6af2041 0x14fe25384138826 0x72c15181610639)) (q (w 0xec7a845478566 0xe64050454f9d36 0x28c44c587368143 0x223c4dc888a8adb) (w 0xae41ad4579984e 0x160633683268573 0x77a2c1c24b0271 0x42122c4c24b047e)))) (q (q (q (w 0xacc584458b8a62 0x13bc376458f831e 0x16ae2ba88ac8b47 0x1eaa2e0c3f91115) (w 0x48c07b45c38f8e 0x2bea2e4c4c5044e 0xaa4153830b0d76 0x17460c7896d01d2)) (q (w 0x56a2eac1231139 0x9747d682790036 0x175e3b6878305ca 0x17960c680fd0551) (w 0x97c7bb80411759 0x53c79187530212 0x4222fdca9900de 0x224201ec03d0086))) (q (q (w 0x186c1d6460185ae 0x35c73088ae875b 0x34fc6ad46058196 0x16ec0b486668c3b) (w 0x297c1e1416986aa 0x2912201c4031b6a 0x9ac2a346279b16 0x91c11d817903be)) (q (w 0xe4c0c781cd0396 0x8ee247861c82f3 0x2282014c02907e9 0x10346084247804e) (w 0xfd60b389808727 0x7360c7838d0399 0x250a2a3c61b13c9 0x10d4268461d85ca))))) (q (q (q (q (w 0xc3c13744d189a6 0x28e47f9896884df 0x16dc56f871b064e 0x157405944d38d9e) (w 0x252c30982468c53 0x110c2ef42479192 0x177e6d884e48887 0x18ae0e7832b0571)) (q (w 0x994529877f0545 0x662317c32518d6 0x93c3978a9b00a6 0xd6c09581cf19a6) (w 0x6240ee412b864a 0x1a0a0eec2fb16f6 0x39743828815083a 0x213220ec6db0cb6))) (q (q (w 0x4aa0f7c96303de 0x5840e4412b8566 0x7261e1850a82c3 0x183c650895f1ac9) (w 0x144097450b8b6e 0x3e43718c950232 0x1f84634832b1052 0x1ca445b4051801a)) (q (w 0x31a4260460f9152 0x130630783c901f6 0x24e2221c4430bbd 0x3a4a0c5c38d0316) (w 0x16242ec8a591d2a 0x256469a82d30d66 0x390a169c3330caa 0x19ec0c5823f0b6a)))) (q (q (q (w 0x96434f418b871a 0x223211fc6891c1e 0x35c38b42598286 0xce01981728bbf) (w 0x67e2b88679033d 0x183e19981670bc1 0x1c241f383a11675 0x224c2db8c4f12be)) (q (w 0xf9e445861313ee 0x13241ee86c5088d 0x184c1ce82ef19f6 0x251c10142ef8b6e) (w 0x98a101cb3b064e 0x19dc63682639406 0x132647488b6864f 0x19940b7838916bd))) (q (q (w 0x31b4558835282df 0x19dc3ed838d039e 0x11dc32f869e86a7 0x3f402a8eee8713) (w 0x1a8c6fd816f001e 0x1ad435b8c6f0cbe 0x11dc2b98ad103e6 0x220c1928d970812)) (q (w 0x12245538d6882df 0xc720f9c8e50d5e 0x77415c88eb02be 0x15bc4ff4635839e) (w 0x58c32c87008c77 0x1b8421484088c7f 0x10a639387251582 0x16c6573863b0b61))))))))) (q (q (q (q (q (q (q (q (w 0x1e52321c1630bb5 0x1540e4464582be 0x29dc27186bd089a 0x7262c3833709be) (w 0xabc0c680fd10ed 0xabc180864481fb 0x137e3569070889b 0xd9c44f829f1179)) (q (w 0x223214fc0190a62 0xa7c4564645910a 0x375469184dc853f 0x194e39287270d6a) (w 0x205a011c8370045 0x12c2332c15b0ede 0xd941e644b18666 0xccc0b38867051e))) (q (q (w 0x199e6318af2879b 0x8e3a582af0045 0x3ec2c38e6d0391 0xa7c42e41c98d82) (w 0x6436085030392 0xabc4a741c98cce 0x3542338c56853f 0x119e7dc8f83019e)) (q (w 0xb7c10a8fbb1179 0x14c421884f708a2 0x217409b8ccd171a 0x199c0e4829f113e) (w 0x726164870f0032 0x2142228c5092029 0x140c37241c98392 0x2ee4285840b0812)))) (q (q (q (w 0x2edc0f789f71126 0x184c32286c10dd2 0x724445888d112a 0x45c65184a883df) (w 0x13de29880d71922 0xabc10a89db0799 0xccc27b83cd8a62 0x7bc44c853107ce)) (q (w 0x21540e4888d112a 0x75e0eb83128393 0x1cac030875b1ea1 0x1ab412f815b0ed6) (w 0x35c7da827904fa 0x7be63781e114d6 0x7be0f78ed511b5 0x722189c5691da5))) (q (q (w 0xc4c16941ef83de 0xf9e0e4829115ca 0xf9c0f78b591151 0x64442981c90e1e) (w 0x3b4c38641ef8392 0x25fa1f3cbb70cba 0x19fc20481df05aa 0x25245db83c707ce)) (q (w 0x7bc16f882b09b6 0x7240c888530392 0xb4633282d083df 0x3ed44f7827d0dde) (w 0xb561748a6b01ae 0x7240f78c6f03c2 0x11c1cd8c5687cf 0x78406b8f9b14d6))))) (q (q (q (q (w 0xba40e483e718de 0x339402343e783de 0xf9c44f80d705aa 0x7240c881ef05d2) (w 0x365c414840883df 0x31f40f7829e85ab 0x63485b41ef8392 0xcdc07d8ad5136e)) (q (w 0x14260e483e78ae6 0x295a285c2111e35 0xcc485a86b31e56 0x11fc2bd8ad520fe) (w 0x22dc17788b10666 0x22cc28488ad1daa 0x1c3c36081ef113a 0x72642681c90b1a))) (q (q (w 0x140c19585870ca5 0x7be1f381c90d82 0x2fdc46486131141 0x7bc429801901ae) (w 0x18d40f78c7d10a2 0x413c83841c98392 0x37c460e885c83df 0x1c3c63243318b0e)) (q (w 0x13dc1cd889287cf 0x35c1f385311492 0x72442a80a90662 0x14bc00f81ee8663) (w 0x56a0f7c4a5094e 0x7ac2e68377209a 0x29ac13e8b990a6a 0x35c17489ef008e)))) (q (q (q (w 0xc4c1e4885d08ff 0x72419885731b1e 0x30dc0234313909a 0xb447d643318c3a) (w 0xcc40698c7b0da6 0x175c3c8823708be 0x1d4474783490412 0x2142284c2e9026e)) (q (w 0x209c1bf43138626 0x316c8468f730f9a 0x278a1bfc5b714ba 0x12c445e837f14ba) (w 0x23a4086885d0072 0x22fc09b80d71be2 0xf2438780191176 0x10544e3437f8392))) (q (q (w 0x30422a858b11ce 0x2172258cac70906 0xb7c1748ac710d6 0xf2425888528ad3) (w 0x2332258c56914d6 0x12c22ebc2fd08fe 0x218c46844b18c1a 0x12c407b88db06ce)) (q (w 0xf24054837f0bae 0x3cfa1b3c3130392 0xd9c0e483c908fe 0x143c27b885c86cf) (w 0x191427088910c16 0xc4c36083670c42 0xe9c716431390a2 0xa7a1b3c5b7065a)))))) (q (q (q (q (q (w 0x119c493429f8626 0x10c45218d7d060a 0x57c2c1437f999a 0x16c074886508cf) (w 0x11fe157810d020e 0x217200bc0171941 0xdfc5c640238046 0x22ec09b80230a62)) (q (w 0x1c3c14f8645117e 0x6418981c90792 0xd9435d83108047 0x4a2188c5e10bb6) (w 0x8e3608023053e 0x434114805b0271 0xfd416f80cb069a 0xdfe1578167042a))) (q (q (w 0x182c189883f0012 0xf3428744b18046 0x12c427088911132 0x4a414f80230626) (w 0x712011c6c1053e 0xdfa094c2a103ee 0x1c8a0e2c0090152 0x62459982890cd6)) (q (w 0x99419b82a302f6 0x183423f80cb055e 0x71405480091162 0xc4c011888d1166) (w 0x152408340238392 0xb7c09880d704f2 0xc94159812b06c2 0x4ae4288023039e)))) (q (q (q (w 0x19fc6c68ab11659 0x2df46f98b7b060e 0x2a40e7862b038b 0x8e0e480230256) (w 0x222c44983d11131 0x72687381ee8257 0x3d2a0f7c6871245 0x2842144c023031e)) (q (w 0xe3433b818f11fa 0x107a150c023053f 0x1a6c2388427179e 0x26cc41e82550d42) (w 0x22f41b586190316 0x398c4da81ef0aaa 0x2b1c42e88bb113e 0x37c4011838d0cee))) (q (q (w 0xa2430c88c68317 0x62c45088bb0032 0xe344e7418b8542 0x175a0f7c02310ba) (w 0x62c1e481ef1be2 0x3024447418b8542 0x62e150818b1122 0x1acc1938351201d)) (q (w 0x7be3ed8573163e 0x134411824b0711 0x63c30186b30e42 0x62c026c38d0cee) (w 0x124c204418b8046 0x45a12ac6771592 0x155458f428981ae 0x14c437985970d9a))))) (q (q (q (q (w 0x438c22b864910ba 0xe3416b8c6d0d36 0x62c01181cf0cee 0x62e011818b06a6) (w 0x2edc20e8ac90811 0x1d403b800e860f 0xabc0c7906280eb 0x8c0c5831384ca)) (q (w 0xe3455882548317 0x36ca12ac1cf0cee 0xc2c0438c8f01da 0x283c17483490ea2) (w 0x22c41ca8137116e 0x3d2c3a48603044e 0x22bc11e818f111a 0x22b4011838d0cee))) (q (q (w 0x8c026818b0542 0x3d02011c0230626 0x21e0ec833521b6 0x62e1a587650691) (w 0x12a2150c1810761 0x2ea2193c27b193e 0x87c0cc43358eb6 0xd4e4ba882e86a3)) (q (w 0xd8617286d30dcd 0x1adc49786bd0bfd 0x315a1bfcccf01f6 0x10c03f43b1829e) (w 0x2f7c0858a2904ce 0xd42021c06f06d6 0x14bc1bb404f809e 0x265412f84a71e46)))) (q (q (q (w 0x1fe00180d1090e 0x53406c8d1514b5 0x3661bb84a681a3 0x23544e886390bb9) (w 0x15a41b28bbd1152 0x24642a384a7028e 0xe45d4820d090e 0x66c63d8a8f01d2)) (q (w 0x2ab462688e9021a 0xbc406b81371d1e 0xc2c38786c110aa 0x99e011833b158e) (w 0x3a3c16f896310b9 0xd460118ac70042 0xd4445d85511199 0x214a133cac704ce))) (q (q (w 0x21721a8cac707ce 0x99c4298c6517a2 0x231a133c70f158e 0x99a1bbc8a11cb6) (w 0x302a1e6c8551be2 0x31ec586820d0eea 0x16fc17585f70862 0x4dc6268bf3199a)) (q (w 0x14c462881751d1e 0xf46011870f0032 0x6521f3d0ed0045 0x1fc422a8bf70bee) (w 0x186c1f380e5189a 0x99c00483d10c3e 0x231a0cac3cd0046 0x185430d88c90062))))))) (q (q (q (q (q (q (w 0x6560ca8854879b 0x1a940a48ff303ad 0x39fa1e8c6f7212e 0x3fcc0d486ab04ea) (w 0xf4417681d712de 0x14c44ca80d106c2 0x224c72d888a87a3 0x29ec59343e7847a)) (q (w 0xf9c44a441f99a2 0x185430f861b023e 0x8340c344278c16 0x61e0a789e5035e) (w 0xa2406b82ed06bd 0x14c41e8818717ce 0x1ed43be87b3100a 0x8c3878195062a))) (q (q (w 0xf9c42c418784ce 0x182c30a861f0c36 0x654011818707a3 0x7a4033815c830f) (w 0x5ec0d481ad1a3e 0x840ea88950b7e 0x107c07d809501ca 0xf9e26280230e1e)) (q (w 0x1ecc3b68187084e 0xc2c011870f062a 0x61e1338531032a 0x302408f8bcb1129) (w 0x6430a861f0c36 0x654011818710a6 0x2ef446d418790aa 0x2edc20e8bc4832b)))) (q (q (q (w 0x105461b42679736 0x14c48248a54882b 0x14c41af8116883b 0x345478a84a886bf) (w 0x14c43128116884f 0x1bd429a8c36822f 0x3cfc0c344318dee 0xd3418486f688e3)) (q (w 0x363c1308ad28613 0x206c32886f30a4e 0x6b400a815d0eea 0xb8c63d820d0352) (w 0x8c387830905d2 0x11dc20586cd08e2 0x15cc39286e10812 0x11fe0c3830b1b2e))) (q (q (w 0x31ec1068e9910b1 0x11fc23b830905c6 0x1b8433586770812 0x15cc39287270d9a) (w 0xc2c0c38d970e1e 0x644429430988e2 0x98a184c309030e 0x19dc82186330c5a)) (q (w 0xf240b7426388f2 0x22640b7c3f9049e 0xc52238c0230d82 0x1bd432888130f62) (w 0x6dc44543158816 0x6b403783f91126 0xc5416181d7041a 0x102436686b30e1e))))) (q (q (q (q (w 0x11c46cb87250dc2 0x15cc5ae87270cee 0x644429830b09b6 0x6de01181870612) (w 0x37ec351824f1099 0x197c23b85271b1e 0x3a643178894849f 0xb0c0eb820d0a8e)) (q (w 0x16fc12786f705be 0x8c38786c1036e 0x1b8420486cd0cd6 0x19dc2388d970e4a) (w 0x136c2b98b5d0e4e 0xc240c888530616 0xa1458741b7830e 0x15cc0f787251c56))) (q (q (w 0x75e3058d970046 0x75c6628263113d 0x75e01186150c3e 0x802127c57316b9) (w 0x6440eb81b703c2 0x21520c3c30b030e 0xba400441b79ebe 0x6de0c381b68403)) (q (w 0x17ca131cbbd10b9 0x1a9c3558a370206 0x347c13a84a50952 0x25bc2a381a9035a) (w 0x14c44ca80d106c2 0x5ec41a856c81a3 0x3ec1f381d50ee6 0x8c38780d1084e)))) (q (q (q (w 0x19245ce42858a62 0x4ac37986231e96 0x39429886e90046 0x1e4c64786cd1912) (w 0x224414288950cee 0x6dc13180190046 0x8c06888588257 0x2154298841f1906)) (q (w 0x3462c382630256 0xd1a095c32306a1 0x342100c34b0402 0x34600c8853066e) (w 0x214c095c12b04c5 0xbb484b42638032 0x8c0a482630a62 0x6a40f48d1e850b))) (q (q (w 0x25444a81d502f6 0x1c3c20f80e501f6 0x98c14285310046 0x6dc00c885310aa) (w 0x217204ac33701a2 0x25419b85731736 0x1b6c25d834a81a3 0x640c380d110ba)) (q (w 0x2132068c1870402 0x93c01186c102de 0x5be2b987270cee 0x25400c80d110a6) (w 0xf440114095866e 0x2254604811e81a3 0x8c30f86151192 0xafa0c3c0d110a6)))))) (q (q (q (q (q (w 0x15542ad87930d9a 0x11548048395099e 0x8f444888930a62 0xcdc2418ac70c16) (w 0x8c30d861f0182 0x3060c380d110a6 0x75a068c095036e 0x34404a8191066e)) (q (w 0x162c20a8a54812b 0x31ea068c2e906c2 0x8bc115870f05e2 0x7563048022836f) (w 0x35c2648b8b0219 0x75439c87c500fe 0x6dc63181370316 0x8c04a801910aa))) (q (q (w 0x68c1cc83da8317 0x10b47d68417178e 0x409c1178c1318a2 0x1a9478541b785d2) (w 0x6dc3c3843106a6 0xba4535822f0456 0x27bc29a8330836f 0x8ac2df80d113b2)) (q (w 0x8c04a818b045e 0x344133885c81a3 0x116458640d1866e 0xd0c2fb859d160e) (w 0x1e343f28813083a 0x14c4628878b0e6a 0x8ac117885503af 0x25401182350b7e)))) (q (q (q (w 0x35c1af40d181a2 0x2542fc87351026 0x6aa100c531180a 0x3ba425182750206) (w 0x3fbc2fa86ab1cfe 0x81c29889950be2 0x8045f388590416 0x2132081c023012a)) (q (w 0x14c42df8103083e 0x34642a80d10256 0x1ab412e83710c61 0x8060a78f93103a) (w 0x1fc39b8eab0329 0x53c1b9813703aa 0x8047b987c7211a 0xcdc04a80230456))) (q (q (w 0x8c42a802110ae 0x5d203fc0d10032 0x128413e41758032 0x1fc0ba8854832b) (w 0x40a03fc0d10046 0x842988023055a 0x4ac42a80190046 0x6442980d100fe)) (q (w 0x3c840eb88da80ff 0x8ac117884308fa 0x2c3c0c388c9046a 0x182c30a861b1c56) (w 0x254114802300fe 0xc1c33f881480ff 0x8ac0eb40d192c6 0x40e29885f9046a))))) (q (q (q (q (w 0x188c095c9cf10b9 0x62c010417580fe 0xbfc0ba80190046 0x10220bac26310aa) (w 0x2cda0c3c6e10a3e 0x15f42cb840908ae 0x196470a418b8aaa 0x1b8450981870812)) (q (w 0x29cc0c586850f26 0x1fc33b85310c46 0x214c19b80950452 0x215a0c3c01902ea) (w 0x8c0ba8531055a 0x8c0c38021030e 0x65440e41758032 0x61e174814f134a))) (q (q (w 0x4aa0bac17510a9 0x4ae0ba807f0c16 0x2540ba861b0205 0x5d4060812b0046) (w 0xf340648ac68183 0xb5c1bb88911176 0x187c30d81a50182 0x254011807f02ea)) (q (w 0x2162060cf3f00ff 0x8c04a884f036e 0x196465640c98182 0x31bc06488570207) (w 0x32603f80950452 0x2ea419b80fb1571 0x2a3c03780cf0216 0x15cc0458191189a)))) (q (q (q (w 0x3246378659195a 0x8c03f80950452 0x31bc32c8cad109e 0x215c04a822900fe) (w 0x23c42c680428193 0x10e011807f0182 0x11e42768dc11061 0x61c0458043109e)) (q (w 0x25401182350182 0x1fa021c0c900fe 0x31ba021c043203e 0x7bc45288d10206) (w 0x182c30a861f0c36 0x25411480230086 0x8e03f8c7d00fe 0x644429833702dd))) (q (q (w 0x2132011c07f0046 0x8c428404387f2 0xed4115846e8047 0x101a03fc1371d1e) (w 0x3e41dd408b829e 0xf4c4f68c94812b 0x1b47e740c1872a 0x2edc6a18c4880db)) (q (w 0x14c27240c999c2 0x30432340539f0e 0x42c08687770132 0x3e6011848f093a) (w 0x1672081cb8707b5 0x3408c412b89b2 0x9341e1800d825e 0x264c118411996ea)))))))) (q (q (q (q (q (q (q (w 0x250448e899104d2 0x25946e184dd0b7a 0x123c274816f804e 0x9c41f41758192) (w 0x3f6a0c3c2c90046 0x190a0c5c1d3178e 0x235419990790cb2 0x236c4e285b50b6e)) (q (w 0x39541ca83370192 0x656011848f01f6 0xb442e289c510b1 0x18743698fdb0036) (w 0x8243a88c7b1f5a 0x1c3c174834d0692 0x213a00dc131066e 0xe5400d905f1ac6))) (q (q (w 0x123c72a8b75025a 0x65407d83370046 0xa7c011872910aa 0x21520c3c1870037) (w 0x1e9c647830b1c42 0x63c7a5860310ba 0x61c33b82551856 0x8c064801b0c16)) (q (w 0xa2c0b28bf08037 0xabc132891d0f52 0x12cc011801b01fa 0x144260401b8046) (w 0x15c043819880a3 0x3954667892f0d6e 0x1b040cd848f01f6 0xdfa02bc0230036)))) (q (q (q (w 0x6c0cd8057066e 0x46472a40578d82 0x24b43708c9d03b6 0x1c9c33e8c830ca6) (w 0x8c2478057064a 0x215c1d6884c80af 0x268c4d08428810f 0x2fb4065802f0a4e)) (q (w 0x1b8425f8d8b0052 0x21c64e8325125a 0x3c7c007838310ba 0x23dc0138dc309ba) (w 0x6c247805709d2 0x3aaa014c0230192 0x1cac3ba82a11dd6 0x741bc87bd0f8e))) (q (q (w 0x42c06080ad05b2 0x236c5478ab708ba 0x1bc07280090b7e 0x187c06488990042) (w 0x8c247849d098a 0x21f4454402f8036 0x142017c029005e 0x840cb8023093a)) (q (w 0xbc00d870f098a 0x30ac0ba402f8052 0xbe0148023005e 0x1eac06d87550f8d) (w 0x3e405680c10002 0x1465478ab713e6 0x123c2748c2b02dd 0x1274004805080af))))) (q (q (q (q (w 0x1bc30f8023091e 0x6c26280210b7e 0x358c82f845280a3 0xcdc1ca80550786) (w 0x99424780fb09ca 0x14426280e50c3e 0x1ba402b80230036 0x213c0148023005e)) (q (w 0x8c01786e900ae 0x8a00dc8550052 0x31c200dc01b0966 0x161c00d40299952) (w 0xbe174884c8037 0x1dbc5c3807d1231 0xca42af8cc31312 0xf545a8405180c2))) (q (q (w 0x179202bc59b08b2 0x1443cc407d8646 0x35c0868c85098a 0x184642885f00ae) (w 0x6c795810d00d2 0xdc445405190a2 0x146028884e80af 0x1c7a043c18916a9)) (q (w 0x3502060c719148e 0x3ec15486bd031e 0xacc1918baf00fa 0x16343608a710a06) (w 0xfc510405180a2 0xe643528444807f 0x6aa03ecfb10cda 0x2072031c0630302)))) (q (q (q (w 0xdac4f8838103da 0x215a064c5290a62 0x217c1ec80c90bbe 0x1314028801b0a4e) (w 0x217432788568193 0x33541b2814705be 0x277c2548a190d02 0x217c064849514ea)) (q (w 0x326427801b00a2 0x36e3d28f93186d 0x39613c90b304f5 0x10da07cc61d0891) (w 0x5345e387c506f2 0x8147d68f931032 0x74c12e8fdb05ca 0x46629585330d9e))) (q (q (w 0x31220b7c75b01dd 0x112c42d41758b0e 0x65623986c2830f 0x2fe20485bd017d) (w 0x8ec6d58dd31ad6 0x123c5228a5f01c2 0x6961c88ab2832f 0x19640b1802d0bc1)) (q (w 0xb2c51d402d8496 0x228c308829a836f 0x32c6548f79114a 0x13ac66585850afe) (w 0x2c17489ad0772 0x1ad402990b683ab 0x3ec6d18725136e 0x3324029c00b066e)))))) (q (q (q (q (q (w 0x149c0ea85311172 0x434066843883af 0x1bc0eb81bd029e 0x754533889d0c2e) (w 0x149c0c3853110b6 0x336c5ed41bd826e 0x123c4d683b906f6 0x1ba40de83d909e2)) (q (w 0x2d220dec52710b6 0x19540f341d58b0a 0x21620ebc5bb0c46 0x17620f6c85b0016) (w 0x34d43598a590066 0x22dc5ec83b88067 0x332c6c5819683df 0x65e005848f09d6))) (q (q (w 0x1acc36f866303bd 0x1f0c31b8d35137a 0x8064dc81971162 0x9c52f8a450475) (w 0x123c2758ccb1b16 0x2c10088b711aa 0x65c42842018676 0x149c10081ef0a4e)) (q (w 0x7b442d81bd030e 0x18dc32a8032832f 0x14e2c380528067 0x65c4dc83bd109d) (w 0x7ea0cbc18710b6 0xdb416841bd996e 0x35ac1bd80be83df 0x2914070823b1b56)))) (q (q (q (w 0x13ac6658d8b14be 0x2fe005848f0772 0x102423b85ab0b51 0x13bc26285a3037a) (w 0xe22070c0bf115e 0x1b7c0ef8689048a 0xf1c38289bd047e 0x168c204865b08ee)) (q (w 0x5d60e881750016 0x215419d852710ba 0xba43348a9283a3 0x74642a89df03a2) (w 0x21540e884ef0329 0x3860cb852701c2 0x6f4204847704a1 0x1bb420441978b46))) (q (q (w 0x216a08dc6610236 0x189c25e40e181c2 0x149c05f8850837b 0x3842bc819505ba) (w 0x2fe3618637098a 0xe3a042c1350109 0x21bc27884eb0066 0x38442680bb0a4e)) (q (w 0xf6442a4033817e 0xce05f84eb0066 0xaa205dcf2b0219 0x2a9205fc1b70312) (w 0xe8412140e185da 0xcc42d41958732 0x74600f83788067 0x123c6e48169001d))))) (q (q (q (q (w 0xde40e888fa83f7 0x15ac2b885a083a3 0x216c27781968403 0xd6a019c5270066) (w 0x3ec19182a9010e 0x1dc0b040878566 0xb94176878680ef 0x65e61481ac82c3)) (q (w 0x1bcc3578aa718ad 0x285c06b84a50952 0x13c155420781ae 0x13e5ba8e550d7a) (w 0x82e276890f1689 0x139c2a282010235 0x806273893c8237 0x25f410d83f70d11))) (q (q (w 0x11e45fa8639034e 0x3ec027812c834f 0x5fc0ff81ac8437 0x17842118ff48463) (w 0x92c32c81630272 0x2774459423b83b2 0x13ac6e7423d91a2 0x2774428423f90b6)) (q (w 0x916613824390ae 0x216c0c38637047e 0x281c5418244847f 0x8fe42d8187047e) (w 0x2132122c375118d 0x266c42e423f847e 0x69631b81a4849b 0x8ec16580fb017d)))) (q (q (q (w 0x69431b800b0722 0x6964f7885c817f 0x36b46ad840317b9 0x2c24784eb01f6) (w 0x4dc39688b28477 0x4dc05d424f80de 0x213c11d80bf00de 0x22bc34587c28177)) (q (w 0x22bc4ec81a50cd2 0x2ee334823b0176 0x10e205fc23b10b5 0x35c06688b1029e) (w 0x93c30b81371ef2 0xcc22580bb0016 0x69642d823f017e 0x69445182ad1139))) (q (q (w 0xcc42d844b0176 0x235a0d2c23f017e 0x8ee45588b913ba 0x112c05d80bf034a) (w 0x696019885b047e 0x8d457b813f1075 0x27740ba8ddf1da6 0x1bc12284ef10ae)) (q (w 0x91622580bb0676 0x5d4769813f15ed 0x20e20bac4ef0676 0x18440ba8ad3153e) (w 0x229445088a3029e 0x112c05d800b048a 0x69405f823b049a 0xcc42d844b0176))))))) (q (w 0x37c446d4033847e 0x14c01940bb9166 0xce42d89b910b6 0x4f2029c13b00b9) (w 0x2fe2b088ed135e 0x9b4159807502f1 0xd5430141758b1e 0xbcc5bb031e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,220453289377796),(4,4362502177),(5,2040039),(6,67103426624814250409967751),(8,68177841938519),(9,123616502338691271628070930),(11,3837386693620959092741),(12,66527433515093),(13,17114521721),(16,1026874047126208553),(17,17114497145),(18,76473265985273360310304932),(19,15369674953),(20,69219120722232883017269396),(22,70126147101307335890804776),(23,105561505374261),(24,15504023604),(25,14429388853),(26,4686031507602916499503),(27,1144053406526021704),(30,4764893191),(31,38387970060725903742582828),(33,123703178887232),(35,563009331411722260),(37,123709823836305),(38,140203236532264),(39,569519521387264314457046769705),(40,64987585124560023427915816),(41,1012721998336620028675806797840),(42,109414159106183),(43,9372085510109460496448),(44,4612235524109293625421),(46,1842020079907446816),(49,3837386678228132069383),(54,22064704196075980773801993),(57,14499703845221684592716),(58,110510717607976),(59,70125113921494776686878760),(60,117112150016204),(61,900795251014271017),(62,38387859348754407243718697),(63,37782510923156367098683433),(64,139103322161273),(65,314474553005990655443782287404),(66,53331213058065),(67,1139528916178173992),(68,21104030036372685446239567487525290016),(69,2109620688964945342841769637093417),(70,16711983156),(71,1044962121573064870),(72,4686035998007196393489),(73,113260906021007),(74,999917328870793351),(76,3099287204209620992004),(77,722987208043732520057752944644),(78,309514329740850462642976137248),(80,255046176606008900353307754500),(82,9335011883480209981461),(83,76472675126447619791462453),(84,15638011944),(88,2535558722512368551832727704436744),(89,56631157776391),(93,76170813092814747005886517),(94,2576118585728790972419823855157294),(95,38388006868658302826790956),(96,38387453479834795056046100),(97,81922609545268),(98,1139534965237276850),(99,534854476883351222128501760041),(100,532378297340395715772730220597),(104,1148557008570081332),(108,802215371738732613350342164484),(109,2535571094356827459098052686889001),(110,117107988783156),(111,117107988668468),(112,562979093499682836),(113,16979255381),(114,37479061875050856176795668),(115,8412688192242478899252),(120,118761685901447),(121,1040455223477985427),(123,1139537163924963430),(124,38388006747047918009958420),(126,118206560108584),(129,14647183209023503106066),(137,145691330953243),(138,571994192466255506777087483968),(139,4612140935321770827796),(140,21104029991806843995108422639675678761),(141,1139536614907371733),(142,1139536064412590180),(143,106110992842804),(144,14905541204447678767136),(145,139102516093015),(146,1842040971433844782),(147,572010484829167648),(148,57733181584610906826932264),(149,37480279454750158468251680),(156,8560118009300698333224),(158,288265014660677676),(161,16980385985),(165,463926289976598566),(168,38388006882156456922431532),(172,4686036001855420047430),(175,95118829191208),(176,1783494176009527342),(177,125905692565544),(178,90718635196456),(179,125905154768936),(180,1040457422299242536),(181,454903698095988777),(182,125905692565556),(183,84024181849908702689288210),(184,572025878662881333),(185,774709854475821097),(186,77077544423125892611874856),(187,1026915284114505769),(188,130857387728936),(194,139104865656919),(195,983080),(196,11745419304),(197,37782621617138756137476149),(198,11208286248),(199,15503515688),(200,123703179010133),(201,118209446797447),(202,31133160611323677587709973),(203,2109529072635923935813531676573704),(204,1035923583015108649),(205,1116998273119723561),(206,1013428127551528980),(207,1040455223410811081),(208,257516917532217056534332588038),(211,9372085526059359592649),(216,138551351550127),(217,4021858611570007154696),(218,12953550993),(219,101166748106902),(220,2619698892536864374823),(221,122407576622641839549333508),(222,8117540287063797194805),(223,35738087759892),(224,309510702373046261654355296300),(225,563009882509713444),(226,77077581195012451778035764),(227,8560118009300832780328),(228,142934712720450906999474150693726476083220),(229,8560118003803140194344),(230,1040432680804614184),(231,12953460776),(232,97926681115943859833446450),(234,1031446924644491461),(235,1139537714686369845),(238,106115556081704),(243,8707908163813706997813),(246,983142),(247,170161456215856383936036795227281507549221),(249,255044061059634071797563301929),(250,76473118393303623680966832),(251,12819341489),(252,136904298897601),(253,69823915691447922885541928),(255,572014334193311791),(256,139103322169557),(257,2555883222985489329609869976092716),(258,13429792686745225437225),(259,309515236361419189571008430121),(261,1013428127350202518),(263,118210453455014),(266,125906698272808),(268,123709488177345),(269,69521425950593788385951785),(270,101166815035444),(273,68010268698528071260086292),(274,13221855373),(275,139103723774005),(280,4685941425711475925000),(281,35738154803217),(286,69521647297957990096085033),(288,68725852823612),(289,1026937268172398633),(291,8486511197329034125408),(292,572025876515356719),(293,11879686184),(297,125357748330601),(299,35738289020960),(300,1139534415010627648),(304,140202833838225),(306,1466420),(308,12013690932),(311,572025879065534511),(312,6308945939),(319,9335083923479846879284),(320,127006345150599),(321,101715899752500),(323,846777896962129972),(324,563009333559468085),(325,828760198978109492),(326,846774597487591476),(327,846777896022474804),(328,1035953272043544681),(329,572025879065714767),(330,1139537163924217958),(331,8523368657784919367812),(332,140204444491991),(333,534854476883333206077973372969),(334,9371954865036054929461),(336,4464575976734726627335),(343,12415565864),(344,16711622708),(345,12953526312),(347,53332421566486),(348,7121298999746991915048),(349,136902151184436),(350,4612231009512804917256),(354,563017579560869933),(357,1564844),(359,125907034619956),(361,76473007712841930940940328),(362,140202833707198),(364,544975691784421417),(365,3542202753600629358668),(375,38085775548871432930517065),(376,46733606740021),(377,563017030409134125),(378,116556621946973),(379,38385793088207380925267974),(380,139100906020916),(381,106115557072948),(382,1139533865389334624),(383,14363033724),(384,139100905906228),(385,8449568153646620778548),(386,3394583760066339667988),(392,584377824689692690899568074804),(393,140203235115048),(395,4501460462632102674469),(396,88859885128368867581952006),(397,1026930671907938345),(398,12953575596),(399,139103590424753),(400,106115221471367),(403,584377824689260301902013677588),(404,46732801024005),(406,544992186538917895),(407,17114325164),(408,309515235771033296773925142548),(409,15638241320),(410,31435871780659586735947780),(412,38388006891177951707627582),(418,454899300049461268),(427,2147663877),(430,9334921797191326769302),(432,563003285439995957),(433,1044961020786090036),(435,443777058048177936718159668127331791470624),(436,128108474212392),(450,1139533865390080096),(454,15638257704),(457,3542180230654153236496),(459,38388006927186405009727496),(461,563009883583717429),(469,1044962122311188520),(470,534854476883409767271974215721),(471,4686022491058282971183),(472,269892691774855360397330128900),(474,562985690569449504),(475,1044962122311327879),(480,37782916828106973918961705),(482,563003284097703977),(485,463918595274473513),(486,8264686338307594289193),(487,3837283095438514462741),(492,138552692973661),(495,1144053407936053374),(496,97867676024895),(497,66498779337646440900501652),(498,1139536064413335652),(500,2535558722512700570708055467114500),(501,7896071223402130219061),(502,127006546247720),(503,122106193817089299280568383),(504,572010484829167681),(506,1031425479670136872),(508,123708011126856),(509,1567320846489067599),(512,224306412503116),(514,37782769240639186508480532),(519,38388006873149258003284014),(521,11953940570858649591812),(524,1751951388109856789),(528,314467903028457981456219783174),(530,216057591799814),(535,22542136016901),(536,309521885748574968614087933996),(537,69827377635407),(540,2576123542324171673458086076743698),(542,123315045723609250320875537),(543,139102583955577),(544,387355199229968388),(545,71334556403085101264928918),(547,2555883222683184024679523463798788),(549,2039848),(550,139099831173160),(551,5639163528150468691660254579073030),(552,53882311630898),(557,3763590694734844469280),(559,563003284902903825),(563,8560118007649551155240),(564,544992185599828009),(565,2535556235751551713120499142000644),(578,455615735456476975044556562455),(582,108312969494662),(584,1121519465470394464),(588,1139547059529613432),(589,1148544912465666193),(591,118210252128422),(597,2515276312908716894928926325194772),(598,15090008645184774283296),(599,4095636603756207259692),(601,15101255893),(616,47834259382294),(617,2576175536109455283082613892792364),(619,136904298897460),(623,722987209740900535980469157892),(638,4686035998008270356532),(639,29140413759493),(643,9335092958719735668914),(644,38085775454292539804655656),(645,4095438417333848432646),(650,12952436744),(651,136902620020800),(652,1040428281952796712),(653,1040421683607961640),(654,8560320669634796781608),(656,30226466282644251840389124),(657,38387158331941711673212932),(658,247613700187312731283102154756),(668,563017027187785773),(669,12839492372788973043793),(671,802215372033894032627111985156),(672,4686036000755103023157),(675,4464566958540355608614),(677,1026944425064693846),(678,138553499295956),(679,36573806527532011868184583),(681,896308142047813730),(691,1148519064344625175),(694,1824008432324231172),(695,1013430327178862752),(699,468400752277356551),(704,4685941425715100115014),(708,12483698728),(719,4685968447862754230310),(723,436899747228942415),(726,123709488275616),(727,7859258839083149664308),(728,1013428677710053536),(732,213861857525859),(736,1013419875441901632),(737,1010190507817907441923709272068),(739,55531981676597),(740,1139477233024032821),(741,1040457421426327604),(744,8523224494210546327592),(745,846777896961876020),(746,9334953287748799856712),(751,1139536614570762293),(765,31435797881075160681095188),(766,40135731363845),(768,1148544913605656640),(770,69219268282666969377185813),(771,1071983719337238694),(775,1062975419294580776),(782,68723436593172),(788,572013784035155975),(797,8302039254647753506976),(798,136904567431369),(799,127008962355240),(802,7896161332229927927872),(816,1139534415682797773),(832,414377898989232148),(835,9335092958719869878472),(839,17114521772),(840,995399427202392084),(841,9335016377178527531072),(842,9335047914476721348704),(866,468430991934496847),(867,9408879935014238224577),(868,563000535318700052),(876,136901949571124),(892,123616502437752869096587270),(893,4686036000755103023164),(896,129757876101284),(897,1787985682753986569),(899,2089179),(904,13503588686185123004494),(905,123708011642932),(917,213856219611140),(920,218254266122244),(921,53329065590801),(922,213858904293420),(923,222652312633348),(924,3318039),(925,224851335888900),(926,69827377619015),(927,21762140573662811898560516),(929,3318025),(930,4575224926977527496773),(932,1148545463832068262),(934,544979540276461609),(935,3252501),(936,562985691106353184),(939,104465953898548),(940,3252503),(941,468430992672219143),(942,139104060145843),(943,69825297129531),(945,3219739),(948,3350817),(951,3252517),(954,3350821),(955,549710364953614057677974142984),(957,3252519),(960,3350823),(961,216057927548972),(962,1787960941393371154),(963,217707194990636),(965,222105241501740),(966,224854020571180),(967,37782953708079925550268453),(969,1148555359436914878),(970,103366442385460),(971,3350833),(973,887255859863134228),(974,136901815468084),(975,213861052039244),(977,468430990793498671),(979,8412616123098266935360),(980,101165137297460),(981,802216581217963555740656402436),(982,139102583201876),(983,2555858464184223903072915336577042),(992,3252549),(994,3318085),(997,3252551),(998,3318087),(1000,222657145061452),(1001,14757823148216879308818),(1002,217709342736460),(1004,224307217989731),(1010,3318097),(1013,3763397025106856566790),(1015,9261238420729274294334),(1016,47831507533831),(1017,16712007732),(1018,3318109),(1020,572025876515348512),(1021,722988418703555085364703068164),(1023,3318111),(1024,53330676531260),(1025,17593729712135),(1027,15053106167432971141196),(1028,118478567708927282362253318),(1032,2028463815869511285277479353352196),(1034,139100905914420),(1041,140202833862860),(1042,9408911450314413629510),(1044,17114554558),(1046,1026930674324283433),(1047,18135842856281024290144260),(1072,55615273643698656868229193),(1081,139101174267956),(1083,101166211055668),(1087,37480279499791652702765088),(1088,47832312840211),(1107,869298093988110388),(1138,463922444504809545),(1139,463924093772251215),(1140,46732801212438),(1142,69827377741886),(1143,1026935627428962436),(1144,68726255427661),(1145,69825297276990),(1146,46733271195701),(1148,463922444504735766),(1150,1071984270166614182),(1151,18135842856281025699545094),(1152,10804707336),(1155,1130524467246309524),(1157,1842020079102066708),(1161,572025878663061551),(1164,3557064723),(1165,106115489988660),(1166,117107988676660),(1168,1116981226327769152),(1170,1139533859148005463),(1172,17114587340),(1173,139103724937380),(1178,51133398310982),(1181,136901949448244),(1183,1148524020200898612),(1190,2875675),(1193,534854477731978009061391564837),(1194,1013427027905683604),(1196,139103590645948),(1197,3320765255823988736044),(1200,959370087072161844),(1203,3837359664329499680776),(1207,31131979875570177766735876),(1213,69825498669118),(1217,139102986281012),(1218,46733808001044),(1223,454896551270359060),(1226,50583239565331),(1227,14430150752),(1228,69827377725500),(1234,4612140932571314167849),(1235,136904768684084),(1237,572010484829143110),(1239,69827377741871),(1240,4095636601008770613294),(1245,2454426608217461897916756739112964),(1247,1035942826683719814),(1248,455599717853449881056681992244),(1253,9335183005970116821044),(1254,74960780054223979448803410),(1255,140204712984807),(1257,463926291520200745),(1258,990910129817329812),(1264,137454121795771),(1265,30527775292244086690578438),(1267,12013912236),(1268,1013431976244912329),(1269,807170154911494033511581073480),(1272,3726625148993387438100),(1273,40134926139414),(1274,572010485164728385),(1275,8412616123095850721344),(1278,869299193499615293),(1280,17114832948),(1282,8560329672983143260247),(1284,9408974512256620175567),(1290,69827377856604),(1294,1002769818758124531896023425045),(1295,1148557008301629492),(1296,4575080794195117850668),(1298,4787215711312250152694669764755508),(1299,3837386676580475330592),(1301,468414496642506790),(1303,21441953300487),(1304,222656809050118),(1305,38387896237737305700835372),(1306,101158559678472),(1307,68727664648261),(1308,69827377872990),(1310,16711876660),(1312,563009333156831302),(1317,68726725247027),(1319,125907840344240),(1321,140200685658164),(1324,1139538264443338916),(1326,3837386693622905561120),(1328,46732801359908),(1329,1139516820946296884),(1332,4686036001855554265096),(1333,46733271146501),(1334,563003284903239712),(1335,436896997912944672),(1336,12885696545),(1340,140203706245310),(1343,136904567431381),(1344,29017724939481407440912404),(1345,16711983297),(1346,29139205685253),(1347,972895731106103391),(1348,563000534983155732),(1349,572010484829044787),(1350,436900845800652817),(1351,40134926139412),(1352,1121522216464916676),(1356,454903698095939622),(1358,137454121820307),(1361,1040437078246555688),(1363,29140413915141),(1365,139103053717710),(1366,292763115857379348),(1367,8449622216635707891860),(1370,4058752127208035762198),(1373,106115221422225),(1374,139101174431904),(1375,571992889958408224),(1377,136904298897592),(1378,1148541614803296457),(1379,8322211925),(1382,118761685827731),(1385,109960826789897),(1386,17114808545),(1387,123709890928846),(1388,3099287203109908037636),(1389,1967626491485306554722645574828038),(1390,1044961021591396497),(1391,38387490413869084560539692),(1392,3837386689776091471910),(1393,136904298799288),(1395,1013428677710028960),(1397,59927746158624),(1398,123314012683421475182051360),(1399,12953575601),(1400,4575337518617277923392),(1401,16980295892),(1402,1013431976446255264),(1404,1121524414547656776),(1407,544975690307805220),(1408,1134975282261442644),(1409,47833655017479),(1411,101553347930352102320373776),(1415,1035937873579024425),(1416,139105000005820),(1417,463918595878494230),(1418,11953940565911451246596),(1425,127008962560166),(1427,12953321524),(1428,38388006891177951573426236),(1429,563017030140936269),(1437,544992186539229222),(1438,463926292795432998),(1439,32946918298147842523758608),(1443,8523409190730717511816),(1445,463918596079820822),(1446,14228299911),(1451,29140346839060),(1453,69827377872958),(1458,9408969986663806828596),(1459,139102651064521),(1461,32946549349750620708782124),(1465,14647106647829904506884),(1470,139101174472756),(1471,13503588675189469831246),(1472,9298185943824139755625),(1475,218257957208073),(1476,29139809861637),(1481,4612172464368527310884),(1484,382843355748802580),(1488,4685972948162437439538),(1489,4685972947612547407904),(1490,1026926828717899792),(1491,1040449725718405270),(1492,387322213545590788),(1493,247615816471723975772302065736),(1497,68726724984883),(1501,572010485097603104),(1503,69825095983126),(1505,103910358917182),(1507,4021840617514677665836),(1510,4575067281746565644332),(1519,454910296977907753),(1520,572024229395554336),(1521,118209849376915),(1522,140200686092433),(1527,118210855485512),(1528,14429642884),(1532,2662705),(1534,29319956398883712532529156),(1535,257517522770011703888121495556),(1536,3837377666631099293701),(1538,68725651234869),(1539,69827176046639),(1540,53332153114677),(1542,8707800048278948495422),(1545,68726725025851),(1546,1819489987478298665),(1547,3320778767723590647824),(1549,3837386693624248025165),(1554,127558852821167),(1555,16711688264),(1556,2361444477154332344336),(1557,1040453574143418569),(1561,999917329072070806),(1563,4021840609816753848364),(1565,572010484829118496),(1568,688378080897443153892555792402),(1569,563007134804615245),(1571,2324523968508660645906),(1573,490938544308133925),(1574,46731995906053),(1576,68725651284027),(1577,486445391383175204),(1580,88859885128365020432351272),(1581,3837386691975785865248),(1584,77078245336349749439611014),(1589,12953526324),(1592,990910129817288852),(1593,88859885128365020432375848),(1596,468429892825489444),(1597,567488191557648428),(1598,123709421158521),(1599,96114288681857373589422126),(1600,20771662158012111122200733704765407252),(1602,436895898267099168),(1603,15101075508),(1605,468430992873545735),(1606,441397847553171506),(1613,9371959417022582866041),(1619,1148544912331448513),(1620,1031444175731146949),(1623,9371981942711529709673),(1626,139103590383803),(1628,1824027674583752780),(1630,104465953792135),(1632,887266306096152584),(1633,1783495277937418316),(1641,12953534641),(1643,70126220933327874010955926),(1647,14429986868),(1648,140204712829133),(1650,490925348289355796),(1651,572025875709927444),(1655,3837359659931050475552),(1660,3837386691975651647561),(1664,1067478469435760772),(1665,807168341448901064183173947460),(1673,468430992672694351),(1674,468412297619251205),(1675,224853684822022),(1680,563017030878896181),(1682,101166210342935),(1683,104465952989207),(1689,869299194036617249),(1690,139105000005852),(1702,455600322464023716252833472585),(1708,1237124),(1709,972895731307823254),(1710,57430765635211376213024841),(1715,224855966539780),(1716,28413077566733106960474116),(1725,563003285842878496),(1727,1013431976379097248),(1729,1013416031379914917),(1730,17114833109),(1735,1013431976714756297),(1739,140202833731774),(1744,70126220946839223790018693),(1745,17114456254),(1748,8707908163812835532964),(1749,972895731106570390),(1751,16711876809),(1755,436884902143926289),(1756,1076417492459208774),(1759,16711983320),(1761,999917878962176135),(1775,3726571094802407170056),(1780,851278742642139177),(1783,562985691106394148),(1784,563003285440045109),(1789,9150634525732254580777),(1801,1139548160517439581),(1804,140199679279254),(1807,106115221471255),(1808,563003284097843253),(1809,15052980062794308763721),(1811,136904768757973),(1814,88859885128367218314510342),(1821,2535603286540910613948541442342918),(1822,563017029805056045),(1823,563000534513369133),(1827,436889300391763990),(1829,106115221569702),(1831,101166815166614),(1834,122060220809414),(1843,27204004159657838140555282),(1847,572025879535558743),(1850,423386198426525717),(1852,16711852233),(1854,136904768757961),(1855,563003285440184340),(1863,53330676514864),(1867,1139534415213011092),(1868,544996034964398118),(1869,544992186538844167),(1870,544994935452770340),(1872,1837521980522930254),(1877,468430988847120391),(1881,35736879530001),(1883,1126026365982359730),(1889,1139548710005170348),(1890,5839044627),(1891,56630687899667),(1893,4058752127208774099017),(1894,495452590638293065),(1897,139103322218702),(1899,1013431976714739913),(1903,31133160660864922755940356),(1905,4649011904371877331020),(1907,125907840344228),(1913,1139534415213011140),(1915,69826371084375),(1918,38386900045993434027507756),(1919,4464566973385440542788),(1920,1022438075987951764),(1921,53332622811168),(1922,31435797993673398306627605),(1926,17114456257),(1930,468400752277233669),(1933,2140029502325107515398),(1935,122060287959187),(1937,454892702778335252),(1941,14227513365),(1943,14161494171),(1944,3542193746401240399948),(1945,572004986935435337),(1953,27203967239142594794635270),(1954,1139534415213011077),(1958,30830929165428868883472390),(1963,4095636594410358423596),(1967,53330676531248),(1978,4685936917166730846270),(1979,31131795439656287464644612),(1983,1148544912062988454),(1984,161082346160172),(1986,468414496642506788),(1989,69827377856572),(1993,454896551270432809),(1994,4058752127208505663561),(1997,46733808074805),(2006,68723436593188),(2007,572024229798330447),(2008,572024229798355023),(2010,454910296508039221),(2013,563005484866117705),(2014,572013783632502857),(2016,3837377666631099293704),(2017,3837386691973973352455),(2019,3837377684775725506565),(2020,4464575992130506661895),(2022,3837359658831538552840),(2024,69826370871355),(2027,68726725271643),(2029,68726724976693),(2035,1819524072808636460),(2037,292763115857453076),(2039,554003234286264358),(2041,468430992672546863),(2045,47831507435527),(2049,69825297096763),(2051,15089900570890291265540),(2053,97867676172414),(2060,572025877991931983),(2061,15101280465),(2063,17114652897),(2073,1139536613296603300),(2083,1639370194458026028),(2085,4612172457768235868181),(2089,129757876101316),(2092,69827377356839),(2095,10805051408),(2102,12953329760),(2104,722987208486467894123423760388),(2107,30225285519868054475153412),(2108,17114579116),(2109,37480242588286357860892692),(2115,17593662578695),(2118,1819489987679658030),(2125,9664208929),(2132,1842020078497988625),(2135,1044962118687047830),(2136,4575080794195117850661),(2138,40136536653841),(2139,138001461330070),(2151,53329065574417),(2154,314465485176818752197870370822),(2158,136904298659912),(2166,126451958226985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753257 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69623c84f30b61 0x318211dc135210d 0x180c47e80550d66 0x8fe0c783370e92) (w 0x11742008d17151d 0x1574581859b1f7a 0x7ba122c13714de 0x2e647da827d03d6)) (q (w 0xcc20f5c2e9008e 0x63c85741ef829e 0xd241198fe6849b 0x1ae41f18f008467) (w 0x19dc0c78f7f0c06 0x634190424f8152 0x14ac6024251801e 0x35ec02e8e2284ab))) (q (q (w 0x7e444a405d8b36 0xa7445c42638016 0x2ee05d88c884cf 0x14cc2c882711dbd) (w 0xa768258b92850b 0x7aa14fc03310a5 0x3dd20f5c0d70d9e 0x9e417282ed027a)) (q (w 0x18ec57a84088557 0xab627a8ae70ade 0x3fec07590d511c9 0x120c06b8b4b0796) (w 0xb0e48c8438857f 0xb262048ca91521 0x2e9459e817b06b9 0x4c40858a8d01d2)))) (q (q (q (w 0x1bc15a8a83157a 0x213442d829f030e 0xb460f6829f0aba 0x2cf40bd8e1f0215) (w 0x2aec41842d780de 0x215c16b8131026a 0x61c42d82b51506 0x19bc15542d7853e)) (q (w 0x39bc336805d01fe 0xe7426a8a8b0aba 0xb4416b88990aba 0x1760f6829f030e) (w 0x216c02e81f910a9 0x389c42a42ab909a 0x91442b885b0c6e 0xa7c0c381ed0556))) (q (q (w 0xb440a782c285a3 0xaac0f681870c2e 0x4c4156885485a3 0xaac122885b05a2) (w 0xaae14f818703da 0x213a156c24911fd 0xaac168c85b1cf2 0x8f454188948557)) (q (w 0x8f60c3885b0016 0x17412280f70175 0xa7c42d800b0066 0x1762c682ab030e) (w 0xcc44683eb158d 0x174613829f0556 0x220417b405d90b6 0x17405dc1370fe2))))) (q (q (q (q (w 0xe1202ec29f030e 0x214207bc0e304b2 0xa7c0c3823d057e 0xbc4c7423d8556) (w 0x224406b863d1126 0x8f4613888b111a 0x3dc42e885b030e 0xaac019829f00ba)) (q (w 0x3de155885080bb 0xf2c7fd80eb0841 0x3dc06b81ed1696 0x3eba11ec187053e) (w 0x53413e42458ac6 0x14d440842ab85d2 0x35c1748a890a5a 0x9144c782ab158e))) (q (q (w 0x2b1c06b82e90d9e 0x1740f68187047a 0x215a02ec29f01ee 0x349c08440f79506) (w 0xad403780f7167a 0xa7c0c3832310b6 0x3dc426423d909a 0x42c6698d3281ef)) (q (w 0xaa415180e904d6 0x19d2122c2b50646 0x109440f8ecd12ce 0x3dc59e817f0302) (w 0x216c037805d047a 0xa7c0c381ed0c2e 0x2c13188c8847b 0x7e60fc849084c7)))) (q (q (q (w 0x7e44488a7f1125 0x5ec122885a83f3 0xa7c0c3806f167a 0x42dc56b81bc848b) (w 0x2b5419b8da30d6a 0x216c27a805d1136 0x2cf40bd82451122 0x214411e826303f2)) (q (w 0x22320dec85b053e 0x6f4613888b1cf2 0x27c407b41bd90b6 0x6f406b818710b6) (w 0xa7c60481bc81ef 0x224427c8dae837b 0x3dc613888b037a 0x359c2e140f790b6))) (q (q (w 0x1bc7238b89037b 0x7b430b839d026e 0x7e614f818701ee 0x42347e08f771f25) (w 0x5fc0c080d30e6e 0x53c59e8a8f1232 0x3dc09b806f03f2 0xa7c0f681870c2e)) (q (w 0x235c53f88ce83f3 0x36e4391423d9172 0x368c16486b30b6a 0x185c42b83370e0e) (w 0x7b41ce805d047a 0x216c0fc829f030e 0x84610885f283f3 0x11aa0fcc1f910a1)))))) (q (q (q (q (q (w 0x274c6ef836f045e 0x368c2048ce110ba 0x2cf40a783370e0e 0x7b40fc885110be) (w 0x61c02e80f700de 0x17442f41f9853e 0x13ec3598ad480bb 0x368c2048dbf1522)) (q (w 0xcc18d8707066e 0x12741e4818710b6 0x7b41e5836500ba 0xce0c3829f03f2) (w 0x213a0f6c85105a2 0xac21540338066 0xdf42a681f102e6 0x231c32b8a4f1dce))) (q (q (w 0x190423a8e7d131e 0x1c1c6d184090066 0x38c24e8187066e 0x2b1c6f882e901ae) (w 0x1740f680f7053e 0x1143d5402b90b6 0x1160ac8cb88067 0xf7202ec0fb07d9)) (q (w 0x6aa071c3a100c2 0x9d43e287370066 0x187c60286f70f16 0x4c3e740338056) (w 0xa5446d40139a06 0x5ce21f885c81ef 0x1fc404e80cd17f9 0x2765c48a8f14da)))) (q (q (q (w 0x10041cf814d0df1 0x14cc29583dd1ad2 0x187c4b385910b2a 0x61e04e806f0056) (w 0x7b600180ef0bf9 0x356a0f8c143111d 0x42416c80e9072a 0x3a5c77980cb06ca)) (q (w 0x20ba0fcc06f09ce 0x8f6086806100d2 0x9f2122c259116d 0x17c212cc8f520ee) (w 0x230a0dcc5ef0372 0x7b40ad41f183e2 0x7c474b824483db 0x326c09188e284c7))) (q (q (w 0x2dcc1ed426b898a 0x9e214ac5210faa 0x4040de429f9766 0x171c1cd85ce8203) (w 0x23b42578b5a837b 0x5f471d42ab827a 0x2bfc0d6827504e6 0x187c4d78c070ac6)) (q (w 0x1b3c066806f0056 0x105c50e881882fb 0xaac139cfdb040a 0x334069806f0066) (w 0x148a019c17d0d9e 0xfa415e8fad1dfa 0x5f41cb8033029e 0x34c037802b0c3e))))) (q (q (q (q (w 0x1e8c5ad4033819a 0x5646738adf12b6 0xe7430982931f7a 0x134a0bec02b0c3a) (w 0xa543578c051c7e 0x34c38190071e62 0x5640be87d50802 0xe7430982931f7a)) (q (w 0x22b20acc02b1d8e 0x9d601588af00a2 0xa5646e801b117d 0x2132043c1cf010d) (w 0x92c12642b580ba 0x2ea448c81470a32 0x16c030806901d2 0xafe1c6810d020e))) (q (q (w 0x2dfa164cbff0215 0x2e1c41087d51986 0x33bc009845d0592 0x34c06680a506ca) (w 0xad442a8137057e 0xe340c7808f091e 0x2152009c85d10b2 0xac1e4801300a2)) (q (w 0x29c42b401390a6 0x3b4c1e482d310a2 0x21741c6818f011e 0x214c00988590966) (w 0x29600d885e8027 0x273c46240a78056 0xa541c680a71186 0x414a009c0130056)))) (q (q (q (w 0x24ac13683b7091a 0x1e9c28385bb0caa 0x45630583c9022a 0x51c0b4851b1081) (w 0x2ea40558919001e 0x166c2aa84e5077e 0x18403483d701d2 0x4dc086810700b6)) (q (w 0xac85a848f0c32 0x30944f380c48157 0x23c2dd863f0052 0x2ac0658253031e) (w 0x23c08a8aab10aa 0xf240c7805d10ba 0x4c42c802b0c16 0x77c03c89e08053))) (q (q (w 0x5e46128ec30cf2 0x195431f9053070e 0xa446188bd0b76 0x216401586190c16) (w 0x75c46340298026 0x75c45e4079919a 0x9d403c80511186 0xac30c83c90052)) (q (w 0x1622014c01310b2 0x23bc38286a30dbe 0x15147a2811b1a02 0x182c1e488531de6) (w 0x15d407981fa80a3 0x1444618b8109ce 0xb4a028c02b0792 0x18641e488570d0e))))))) (q (q (q (q (q (q (w 0xa4028885d0056 0x230a009c01310b2 0x2172014c8e30036 0xac00980518b92) (w 0x1e633b823e8027 0xb640bd83951645 0x414c0a383650356 0x1bc30f86551256)) (q (w 0x83c6f481b4811f 0x116c09a8a711062 0x23c42b8a9902f6 0x216400988550056) (w 0x23c12140ab90a6 0x2ac429802b03f2 0x4e42e801310b2 0x4a055c1730055))) (q (q (w 0x1e3a009c02b00a2 0x19347c540c59cce 0x330c38840f385da 0xad442941159042) (w 0x6d60b8817990b2 0x17341ca84571dfd 0x37bc1d58c370d46 0x96c35d81e10496)) (q (w 0x105c07d849f049a 0x34844cc830b0c92 0xba42a0830f061a 0xe340c7805d1122) (w 0x1b3c0da88c91176 0xaaa0dac02b0026 0xe5c0a7816b1f5a 0x5ae015861f00de)))) (q (q (q (w 0x1b3c60390590359 0x30141b0811883af 0x75c1cb81710556 0x466015861f00de) (w 0x3f6c0a386490e01 0x5ac15588c71f5a 0x187c03781d7072e 0x7e608c88c90056)) (q (w 0xa9420b825b01b5 0x34840cd89990616 0xcec1748541061a 0x1b3c36080fb03f2) (w 0xac30f806f03ae 0x6d408c88bb0026 0x41b42d6419b8026 0x17602e8858836b))) (q (q (w 0x196402d8cc10bc1 0x6f20fdc51d02c6 0xf240fd889313ee 0xb7c3cd85e0837b) (w 0x1e9c01681630cb2 0x93466b8395037a 0x2a8c01583c901f6 0x15d444680d7071a)) (q (w 0x214c02e88950966 0x2142016c19b0026 0x58e0f5805d8966 0x18644f1803d07b5) (w 0x30dc12f85cd170e 0x339c13c827d0f0e 0x1b3c69084170492 0x6f601582e91332))))) (q (q (q (q (w 0x18fc0b48d590499 0x90451941fb871a 0x1e343fb853707fe 0xc340fd88bd05e6) (w 0x58c45688bf0a82 0x2664124841703d6 0x1b3c01682e91a42 0xb60cd858d0026)) (q (w 0x204c2dc84190d61 0x97430e8c05040a 0xe5c367816b0556 0xac30f806f03ae) (w 0x116a0b1c02d0026 0xc3461b8ddf0682 0x34842a08999082e 0xe5c0eb816305d2))) (q (q (w 0x1b3c016861f00de 0xaaa016c02b0026 0x17420b1cce70c3a 0xacc42a88590aba) (w 0x2a8c1c68a0482d7 0xb40b588951122 0x63c6c181c682d7 0x73c1598859071a)) (q (w 0x58a0b5c16b109a 0x1bc0eb80190066 0x7e42c6802b0c3e 0xce016801302d6) (w 0x35620b5c61d0379 0xbcc85788c702d2 0x3f9c1c6818f03c2 0x5c450e88c9115e)))) (q (q (q (w 0xba44cc84170a82 0x5ac0b4c6cf1a42 0x3ccc594419b83d6 0x14e407f86af177e) (w 0x6f450e8fe70ea2 0x266420b8541061a 0x6f63678d2105d2 0x66e0f5819b0b1a)) (q (w 0x187c08c80190379 0xac01680330336 0x6c447402d8026 0x29442940339136) (w 0x217a0cdc02b0233 0x214c015801b005a 0x22ec00d88ce837b 0x21641c6807883af))) (q (q (w 0x217c0de84c50792 0x53c0584079805a 0x2134363885683c3 0x4d460281e10792) (w 0x1bc30f809d030e 0xac42c885f0c02 0x1e401681bd098a 0x407c42f41878026)) (q (w 0xb40c3885903c3 0x27609b809c830f 0x216404e81e110a9 0xb40de8079030e) (w 0x21c42e40138026 0x7b2016c84d10a6 0x285422e864b01c6 0x2d6c47680831972)))))) (q (q (q (q (q (w 0x1e1c09e87390ede 0x339c30e86130f16 0x5bc08440798056 0x1e2c3c38739170e) (w 0x246413d86ad075e 0xd62041c02b0c26 0xc2c13c82df0566 0x19bc1d78b5b0d5a)) (q (w 0x184c82f808300f2 0x187404281cf0d9e 0xac016801319ce 0x23b41d0804480f3) (w 0x184c3c5813d0e6e 0x29b451b83ce808b 0x15640ca408388ba 0x19bc5ad8a390f46))) (q (q (w 0xac30986cf0106 0x14ac062818a810f 0x9747d68fdb180a 0x1f542908102813b) (w 0x3cc71e852b032a 0x33406980d71f62 0xac30986cf0106 0x3ec4043809d008a)) (q (w 0x20c06680d301ae 0x11601586130d9e 0x2154009802d00f2 0x192480d8c0c80f3) (w 0x19b42b285051fae 0x1e2c5ad88ed0ffe 0x20e2c686cf027a 0x1ab413c906d13f9)))) (q (q (q (w 0x19bc5ad830b1fe6 0x339c30e858d0106 0x20e0e7802b0c26 0x20c06b81b510a1) (w 0x4c03c858d10a6 0xb60cd884d005a 0x16dc74c8ba11ebd 0x1dbc3c89071046e)) (q (w 0xac3c387831e36 0x7fc1878f5e80f3 0x97c05b80788107 0x42d411e8ba905c2) (w 0x1a40308aad020e 0x184c0418137021a 0x137c3ad40798056 0x42407780011d36))) (q (q (w 0x1dbc0158613170e 0x31602e8854810f 0x97c83883190142 0x1dec0438003000a) (w 0x1e2c3c387390ede 0xac01680130c26 0x33e483d80c4800b 0x1c6c35286a70daa)) (q (w 0x184c33780350e3e 0xac016801300f2 0xb40df8079000a 0x426a002c8530026) (w 0x214425285270096 0x1abc01688550966 0xb9c556885304f2 0x4c0168079000a))))) (q (q (q (q (w 0x26ec3e28378800b 0xc347f38fcd0592 0x35c747880100da 0x20c09b80cd01a6) (w 0x1eaa025c02b0c26 0x1cdc5c383a1065a 0x423403cc7870f8a 0x34c06b804b05c2)) (q (w 0x184c0418137019a 0xf4c5d1404b8056 0x1de40c18e2d0be2 0xac3098061084a) (w 0x21c19a810a810f 0x3a3c0f182770d5a 0x34c02582e704ae 0x184c0418137019a))) (q (q (w 0xe843d5404b8056 0x2863e28737010f 0xc347f3806d1376 0x184c1a4834d006a) (w 0x184c03c878a80db 0x7fc01a834a80f3 0xb84015861300f2 0x35c062885281c7)) (q (w 0xb4002804b0207 0x12cc79540058026 0x5ac0b881028097 0xac08c802d000a) (w 0x1abc10680e4800b 0x15744d58ae11eea 0xac1ce817d0c26 0x39649288cc805b)))) (q (q (q (w 0x2bc2081c12310b9 0x184c00c817d005a 0x19b456d402d8056 0x15743148f9511f2) (w 0xac7de8ec70c26 0x564578802a82d7 0x184c00c802d02d6 0x5f4008402d8056)) (q (w 0x38c036416f8056 0x404589406d8056 0x78c13b8e9d0d5e 0x1b41738aeb069a) (w 0x5ac0ac80d31d8e 0xac1ce86130032 0xf742b1839280db 0x3fc08288f907b6))) (q (q (w 0x5bc0b5806d0266 0xe743098fbd005a 0x1843d5402d8056 0x1dac3b9872b0f8a) (w 0x2c4c020850a80c3 0x1ab43578ecb0be6 0xe74309815b04f6 0x142c2f940418056)) (q (w 0x9ec17686ad1d96 0x1a41ed801f04fa 0x18741ce86130002 0x339414f401f8056) (w 0x184020806985da 0xe7430e82ef003e 0xac76386130032 0x7e016802b0022)))))))) (q (q (q (q (q (q (q (w 0x122421d82110f5d 0x23e45898ab50d56 0xac763839d0c26 0x40421288088083) (w 0x7c069804101da 0x184c00c839d005a 0x1600980050056 0x7fc00fcb571441)) (q (w 0x2a9c7c2827d04ba 0x2a3c09b8613029a 0x179c646402d8056 0x524030c03f1442) (w 0x97c48c80b704f2 0x8c4084802d1752 0x2a3c09b861300de 0x2d6a016c3a10056))) (q (q (w 0x30a409e81ad0bda 0x8c4016861d01c2 0x4dc042861300de 0x9e2016c02b151e) (w 0x1d6c61486ad2006 0x1b601586130542 0x1b447f90031441 0x5245ab8f8480db)) (q (w 0x1b430e815081c3 0x4dc016874d0b26 0x3840848a8f010a 0xac309806f0462) (w 0x1b636a8564805b 0x974553844100c1 0xe8447f81091442 0x184c037823101c2)))) (q (q (q (w 0x1b438d40618056 0x1ffc51585ed0182 0x184846833f0686 0x2a3c1d0839911fe) (w 0x184c037823101c2 0x1d6a030c02d0056 0x1b647f82790d5a 0x17a409d80970359)) (q (w 0x14343e386b10ed2 0x2a9c54082db162a 0x19b412e82c72006 0x17ec547803f1442) (w 0x384118806d005a 0x1034309806f0212 0xac03082d90e9a 0x11941fd8994807f))) (q (q (w 0xa8468a87310f56 0x1e1c3e287e50fea 0x42d40df908d0686 0x1d3416c840d007e) (w 0xb42fd8a8f00c2 0x424070823100da 0xfe015861300de 0x15941fe8c371fad)) (q (w 0x1c7438d87ff0cda 0xb94367878b027a 0xb4036803f05d2 0x1bc08482310bf6) (w 0x464015861301c2 0x15d410d402d8056 0x140168012807f 0x7445fc8238805b))))) (q (q (q (q (w 0xb2423082a1065a 0x3f3412e812b1752 0x1bc11889f300f2 0x186015807d0c26) (w 0x1ac2036c96f032d 0x17b42f587190fa6 0x1c3c88239035a 0x97406b83a1084a)) (q (w 0x334118806d0dae 0xac309806f01a6 0x1e5c11c82a0800f 0x1eac3de87c70e56) (w 0x1d342c990031f26 0x4d4036825d000e 0x34c06b804500c2 0x184c0378231019a))) (q (q (w 0x2a6405040078056 0xac309896f0f16 0x33406980d700de 0x2c041318854808b) (w 0x1e00380d70196 0x206439587c5010d 0x30147c982051026 0x11412e800705ca)) (q (w 0x8c406680d301ae 0x1e015861300de 0x1aa43d585ed18fd 0x109413b87c70f66) (w 0x6ac62981e51a2e 0x5240d98f851d56 0x34c06b800703a6 0xac309806f0462)))) (q (q (q (w 0x15944a68110800f 0x2004166866d0a22 0x1d7c18686d71fa2 0x3e12030c2e104ba) (w 0x1840228149045e 0xac3098231000e 0xac08c80cd00de 0x1e0028013005a)) (q (w 0x642ae81590021 0x1b141e5840d03e6 0xac1ce86130e9a 0x150c19b82d4805b) (w 0x39413582450446 0x1da41168052808b 0x206c7c2861d186e 0x11452090471896))) (q (q (w 0x384206802b0032 0x1143648010808b 0x164c2fd8ee3126a 0x7cc2aa8a8f01c2) (w 0x1d3436283cb081a 0xac016839d0c26 0x34c2238100808b 0x10340168041008a)) (q (w 0xf2c00c874d0d8a 0x184c0028007073a 0x3a002c02b0026 0x41642a34007876e) (w 0x4e367802b180e 0x3c12016c803020d 0x7c445d40418d5a 0x14e12288ae808b)))))) (q (q (q (q (q (w 0x11400d8143119d 0xb422740298052 0x22f2030c107021a 0x2752036c8d70036) (w 0x41c2cc80cb0a4e 0x2e9c61580e90aaa 0x2162ba8d7e80f3 0x19ac2aa83e10e3d)) (q (w 0x335c35d824b00ee 0xeac07d824d0c0e 0x213c1d9838d031e 0x66c002885910a6) (w 0x246405b81c880ef 0xe41948ba904be 0x25e01b888c810f 0x286015801b006d))) (q (q (w 0x35c47480870219 0x1da043c851026e 0x127a028c02b00a2 0x32444e40778596) (w 0x28600280a08183 0x2132064c005109d 0x4dc03c40a18142 0x14ea03cc4b310aa)) (q (w 0x166c781859901b2 0x3d7c35886d50e2a 0x2dc79181a30fb2 0xe417b825f1232) (w 0x12b45c48107021a 0x4dc09087f50f8a 0x28403c80051e56 0x38642c80c900a2)))) (q (q (q (w 0x3b4c0fa809f0b65 0x11ec0cf862d168e 0xecc42a883109da 0x1e40708f2b1d66) (w 0x14442c80c90142 0xdc4494051814e 0x146028885c80f3 0x14407b822710a5)) (q (w 0x384a028c85d0056 0x35c13c832705be 0x22f204fc1e70d66 0x28442940c9804e) (w 0x48c01180968143 0xac00280a1158e 0x286060802a812f 0x3062db8c5b06cd))) (q (q (w 0x3bc032825f20e2 0x1f343b7877b00c2 0x1e2c3c387430e72 0x2ab4083810d005a) (w 0x18609b802b037e 0x3860028b67109d 0x182071d08d0465 0x38426280831e56)) (q (w 0x21c0028051012e 0x1404b84c501c2 0x21e015801b10be 0x1d0408580e300e1) (w 0xcb42128ba90e6e 0x34c0668027117a 0x227c09b808300c2 0x322030c02b0246))))) (q (q (q (q (w 0x48c44f80610c1a 0x25c0028af30056 0xf7a030c08700a2 0x18405580838046) (w 0xb0a030c02b010e 0x27a043c02b0c2a 0x18e432a802d0a4a 0x144288f2b10ae)) (q (w 0x21c0a780e10142 0x4dc5c48615000a 0xac030809700a2 0x27c06b89848143) (w 0x18e432a88ad06ca 0x53c08e80272066 0x2ec043889f028e 0x14050802b026e))) (q (q (w 0x186030809700a2 0xac05381730105 0x50c450406180c2 0x26c53040879116) (w 0x224204bc0d70a4a 0x2160438037010a 0x1acc58886911a69 0x183403c865503ce)) (q (w 0x26e01580d70c16 0x1f142b680b70a7d 0x25c3b587730e56 0xd438f409781ae) (w 0x2b7c2c084352162 0x55422887450dae 0x9e42538c1b0d62 0x97c05b8919132a)))) (q (q (q (w 0x2ea42db802b01ae 0x4340168329012e 0xaa016c0d7020e 0x2cea042c70f010a) (w 0xac06b803d0a9e 0xb409880848143 0x14c262870f0136 0x48c122402d932e)) (q (w 0x11617e80450322 0x2242016c02b005a 0xac38784b3006e 0x6bc12e801e810b) (w 0x5345538a6b0462 0xac06b861500ce 0x3e6c3e28412803f 0x35c510878b0d02))) (q (q (w 0x3aac2928a608137 0x29e01580d70c2a 0x19bc0bf80350b3d 0x195404f40358c2a) (w 0x26c12e80790c72 0x1c3c04380a70292 0x214029801f006a 0x7e016802b008a)) (q (w 0x3c8c13e825d0955 0x14c06b801f029e 0x185401a8045010a 0xca00fc02b005a) (w 0x114262801f0052 0x19b41d3401f8056 0x1ab4014c1b91c5a 0xc00080ef09fe))))))) (q (q (q (q (q (q (w 0x1de43c587cd0e72 0x17ca000c1bf0f06 0xe01e875b145e 0x41c4356825f0e6e) (w 0x1e2c39a876b0002 0x1cfc0844001837e 0x97c0a980031752 0x4cc13c827d0d5a)) (q (w 0x60008aad05ce 0x1de43c587cd0051 0x131400040038f06 0x18144634029803e) (w 0x3a5c428402d9142 0xa601480cb005a 0xf4084803b1675 0x6fc1a280031916))) (q (q (w 0x16dc015801f098a 0x12c4cb88ae805b 0x1440308029005a 0x1f2c3fe4029800a) (w 0x17bc21a89eb0aca 0x1c6c38f86a50daa 0xa016c66f061e 0x42db80a1068a)) (q (w 0xa406b800185e2 0x18400f84c5005a 0xaa001c051000a 0xb400040298f5a) (w 0xbf4014819101ae 0x18400f802b0006 0x22ba000c00500a2 0x8044284003848e)))) (q (q (q (w 0x403085e30006 0x25a001c0510056 0x41c08683290072 0x3b4c2d9402981ae) (w 0x213c2768479033a 0x35c014813110aa 0x183400280610006 0x6028802b0002)) (q (w 0x4001c08105f9 0x228a000c0610056 0x152a014c89d0236 0x6747698d8f0bbe) (w 0x35c42a84c5109e 0x246439b402d818a 0x53c2db8fc70142 0xbc47f5878b005a))) (q (q (w 0x185401a80c501ae 0x227a00fc02b003e 0x7c001402d8baa 0x14403080010056) (w 0x12cc45c4001800a 0x208a001c01b119e 0x231423c85a919c2 0xb4091869509e6)) (q (w 0xac001808305fa 0x7e011885e8007 0x1840008003093a 0x642e802b000a) (w 0x157439e8e751875 0x26c412a80bc8007 0x23b459580f90006 0x5e42ae89131cde))))) (q (q (q (q (w 0x40b880010d9e 0x227c00d88aa805b 0xd601381748067 0x213201cc02d0335) (w 0x2164427885f006a 0x22e201ac005005a 0x302401a803b8046 0xd6015802d0072)) (q (w 0xe3434e841b1251 0x130c48387930cee 0x192445285011156 0x2164127885e807b) (w 0x32c6028527007a 0x13141858fdb0c3a 0x82463d86c10b1a 0x8a409b87511c42))) (q (q (w 0x1401a82e91d1e 0xb401c8c090076 0x36a2016c0010056 0x154c6ad403586d2) (w 0xacc30685b70552 0x215c07d84e90646 0x9c0158853109a 0xe6002802d109e)) (q (w 0xa240e181171901 0x339c42882f51cfe 0x43678fb11e56 0xac08c802d0072) (w 0x16dc62d809c8073 0x192401a806d0c1a 0x3f6c0668533028e 0xec30e8c051f5a)))) (q (q (q (w 0x183406040358056 0x1e0c3e687790a12 0x5c401980350f16 0x388474787510412) (w 0xe417481371be2 0xac0168001000a 0x58429589988067 0x34c68b87310802)) (q (w 0x9c44768b2b01f2 0x3ec4489855d02e2 0x201a01ac6cf0c52 0x9c408740398a66) (w 0x155c24486d10a26 0x164414284d4807b 0x1b142cd4045856e 0x1ab4716404b8ab6))) (q (q (w 0x542cd827b099a 0x42a46b387dd08c6 0x14ac01c879f0f02 0x41c076810d0a66) (w 0x292c13d40518096 0x560328015167e 0x546b3843d0e7d 0x16742ab84cd0406)) (q (w 0xd402580510b32 0x3ac076810d0c3a 0x215a00ac02b020e 0x14e4278051804e) (w 0xec00a80618c1a 0x560158c09006a 0x1cec02981570809 0x19c43c140658072)))))) (q (q (q (q (q (w 0x316435587790bde 0x9c403283a311ce 0xd401d85910166 0x1a400a861d1812) (w 0x55c00b40658056 0x97c08980b8802f 0x42400b873f00e2 0xe942ab84cd098e)) (q (w 0xf43b187de802f 0x165c6218c1708c6 0x187401a8203002e 0x169a00bc02b00d2) (w 0x16dc00b803d9a26 0xd401d806500a6 0x1a400a81351812 0xd401d80610056))) (q (q (w 0x8ea00ac02b1812 0x5e0698d171ace 0x117c00b803915d9 0x1aac7e1810a802f) (w 0x3b7c68b90071ace 0x34c299852b0072 0x14a030c04b019a 0x16742ab8c171886)) (q (w 0x12c00b80610b32 0xac60480350076 0x14c01d4017802a 0x5c3068c09006a) (w 0x192c76f40178056 0x34c0298203053a 0x1860158c05019a 0x182032c2c51c79)))) (q (q (q (w 0x14c30685b7007a 0x3fc15b804500ca 0xec00a80d3002e 0x40158c09006a) (w 0x560168033000a 0x54002804310a9 0xfe444640178056 0xce2e088a0805b)) (q (w 0x2efc26780ed0751 0xf61ff85610912 0x215c2a08a1d07dd 0x105c29386cf155e) (w 0x32c17489991f16 0xac0c88851008b 0xf429b4053909e 0x1a43c687cf0fee))) (q (q (w 0x9240c88053037e 0xba44cc8f8b082e 0x35c0b440538056 0x1abc80c8a3280c3) (w 0x18403482791dfa 0x9243678541061a 0xba44cc8f8b082e 0x13442c405380a6)) (q (w 0x5c029885510be 0x1360028001002a 0x16dc306804108a1 0x130c1b288571652) (w 0xac17484f3155e 0x3f9a020c0cb0a4e 0x2efc47680ff0ea2 0xa4c5948a1d0ac2))))) (q (q (q (q (w 0xba44cc8f8b082e 0x20ba029c02b0322 0x55c4ad85610166 0x6fc034827d186e) (w 0x3e2c20b829304de 0x2152030c2e91332 0x3b5a029c06100a6 0x28242bd84090a7a)) (q (w 0x2554054802710be 0xec37480cb109e 0x217a030c02b0322 0x1b24293884f158a) (w 0xac0c8803b00c2 0x14026805310aa 0x1360008017002a 0x14e42884b310a5))) (q (q (w 0x5442a804d01ae 0x1734124825880c3 0x1a40238b9904fa 0x13402982e914d6) (w 0x2154000801700c2 0xac0268119002a 0xac1d680c8802b 0x69200bc4f30966)) (q (w 0x5400b888f0282 0x227a00bc4b30002 0x5e00280170966 0x1a413e824903dd) (w 0xba406b86c90a6a 0x22b2026c851008f 0x136026888d0432 0x3e2c53583b11731)))) (q (q (q (w 0x14e06b806904fa 0x1401583f9005d 0x5c02680530002 0xbe0028001002a) (w 0xbc44e80470065 0xac002858d002e 0x215200bc001002a 0x17c398402f82e2)) (q (w 0x2464058816100ce 0x53c30d80130536 0x13a442a90cf10ae 0x1874017802710a6) (w 0x6ec15540338056 0x4c0798fad0f16 0xac45e814f0c36 0x23b47d6813c808f))) (q (q (w 0x215c2aa814f0026 0x215a026c0fb1866 0x9c023804d01e6 0xcc06680d3005e) (w 0x314c4bd8b6a805f 0xaac09e8fb113a6 0x53c00980f31f5a 0x1a410340338d9e)) (q (w 0xcc42880d70a62 0x54017885502e2 0x213c00b8001000a 0x192c2694017800a) (w 0x31c7d682ab017e 0x186c1d6801301e6 0xab2017c02b029e 0xfe4449403385d2))))))))) (q (q (q (q (q (q (q (q (w 0x1a41984047804e 0x1141498040809b 0x34841248417009a 0xbc02382e91332) (w 0xac0c8858d0d9e 0x1a4019402f89e6 0x406459440339ff6 0x36c07f86af177e)) (q (w 0x287413980418242 0x348412484170066 0x1b3c01682e91332 0xbc01581910b1a) (w 0x105c50e8040805b 0x2664690824904e6 0x213a017c6cf05d2 0x400a8017005a))) (q (q (w 0xd40b1402d800a 0xce01988551226 0xaac3c38fc90e61 0x53c00980f31f5a) (w 0xbc4578027118e 0x33406980d70056 0x26c43e5803c8027 0xd40018b2b022a)) (q (w 0x1b3c4898e6f0aba 0x4e01980130007 0x2ec476800301f1 0x4c45089130aba) (w 0x40028017005a 0x365c2044003802a 0x15ec383833713d2 0x5e001819a8027)))) (q (q (q (w 0x13cc1d680430055 0x14401581910076 0xb601581910076 0xf044d284170115) (w 0x14016884e805f 0xc00b80150002 0xac30d802e805b 0x1fc463402f85d2)) (q (w 0x14017802705d2 0xb400b80150002 0x31e4045402f893a 0xac30d814f134a) (w 0x6bc4dd88588067 0x1ac09a8ca7150a 0x2f9441488310812 0x213442a8f0d0656))) (q (q (w 0xbb4015861b029e 0x3eb442f803305be 0x54000814f1232 0x127401680170006) (w 0x9c42b8005005e 0xac01182668003 0x14000884e802b 0xc00b802d002a)) (q (w 0xe07d820a8003 0x402002c61310c1 0x2a3c1ce810b003a 0x2fc200ac06f0796) (w 0x5e1678c6b0606 0x438584b90519 0xabc5f8821c803b 0xe2c00e88150002))))) (q (q (q (q (w 0x296430786b30d76 0x40b386550666 0x3494083401d90ba 0x32c00481890692) (w 0xfd434982df102a 0x7443982af042a 0x442e849d02ce 0x8940518144803b)) (q (w 0x26fc03d8199042e 0x395410d804f00aa 0x3ec247838b03aa 0x413280770596) (w 0x66410b84428057 0x16742c2809508ae 0xac63885271556 0x994247827f00ee))) (q (q (w 0xae00080fb0caa 0x123c25b81d51b85 0x406e80df001e 0x2aac25a80f0805b) (w 0x406e80df001e 0x5b414189ca805f 0xb401780250e16 0x37c0078193102a)) (q (w 0x2407d802b01ba 0x6c32a8057006e 0x16fc01482651142 0x7401385cb093a) (w 0xaa012c00110ba 0xf245388a8f0196 0x77a014c08f0b1a 0x1acc512816d114e)))) (q (q (q (w 0x32d4588875d0e1a 0x432a831f16fa 0x2174012801d0052 0x7408d8854803b) (w 0x7642d817310ba 0x32d2012c4b706c5 0x232014c00105f2 0x7600e802b8002)) (q (w 0xa2a016c0010e25 0xbe000826901ba 0x682019c411178d 0x184c63940358002) (w 0xe429587811362 0x2cac2cc8a6f1226 0xde367855d1cde 0x71c0e581f71979))) (q (q (w 0xccc000818d055e 0xabc181802f001e 0x40b3821504ca 0x1d3c3ac8c40807b) (w 0x1fe40858787015a 0x2454783b5157e 0x213a020c00100de 0x10408c4043804e)) (q (w 0x214c00b884c808b 0x10c022800104ca 0x5e01e801d093a 0x4004801510b1) (w 0x428a884c802b 0x10c00a801d80de 0x1274018803d002e 0x321a00ac0010b7e)))))) (q (q (q (q (q (w 0x9c58740178002 0x4018803d002a 0xf147f3401590b6 0x1f4420081250692) (w 0x3ec46bd8a6d0cde 0x9e36781371cde 0x1b643d480250595 0xc0c31b89a71ab2)) (q (w 0x400a82b104ca 0x47098310802b 0x195452c86b31786 0xf653489b0804b) (w 0x16642ce85590065 0x157c182403397c2 0x11656388528087 0xa2a023c001050d))) (q (q (w 0x43ab404d8002 0x14600082ba809f 0xbea029c00118d5 0x414640558002) (w 0x186000828e80af 0x37a032c00101b9 0x413240698002 0x1b6000815c80d7)) (q (w 0x2df2038c00102d9 0x418040798002 0x1fe000879480f7 0x1b62040c0010f39) (w 0x43d440838002 0x21e00087f2810b 0x2052045c001164d 0x410e408d8002)))) (q (q (q (w 0x2560008cde811f 0x1e1204bc00116c9 0x448d409b8002 0x27e00080e6813b) (w 0x2f32050c001188d 0x456c40a38002 0x2660008098814f 0x24ea010c0010041)) (q (w 0x449f40ab8002 0x2ce00085d28163 0x270205bc0011305 0x44e540b98002) (w 0x2f600087fa8177 0x280205fc0010acd 0x450f40c18002 0x31e0008a34818b))) (q (q (w 0x16ba064c0011479 0x44b040cd8002 0x35e0008a5281a7 0xc206dc00109f9) (w 0x443b40318002 0x37e000840e81bb 0x2472070c001023d 0x406140e38002)) (q (w 0x3960008a628187 0x59a073c0010561 0x40b240ed8002 0x26000800881df) (w 0xaba078c00109ad 0x40af40f38002 0x3fe000821481f3 0xae2080c00107e9))))) (q (q (q (q (w 0x40e241058002 0x43e000844c8213 0x3f2088c00108cd 0x40ee40fd8002) (w 0x34600080d08227 0xc4a08bc0010799 0xbac25740018002 0x1bec4768b5b05c6)) (q (w 0x1cec0c080bc8237 0x35606a80cf0eea 0x4762408a8711e5 0x4e201dc03b1169) (w 0x8a4086805b0666 0x3fc16f80ed069a 0x2407981010196 0x3fc089884c81db))) (q (q (w 0x5442840ed81da 0xce0198a1481ff 0x1dc38d817b1fdd 0x11f43508add0cd6) (w 0x3d7c6db8229108a 0x18e4076861500d6 0x3fbc7d88ea08203 0x1a8402f866b0ada)) (q (w 0x21143b7847d017a 0x8d460a878d0f0e 0x3b42df8229045e 0x1b208fc63901fe) (w 0xd340d481e91f02 0xc3424f817b023e 0x1ac2df81010616 0x2407f8c4d157e)))) (q (q (q (w 0x1002080c0ed0c2a 0x2a3c03e8c8501aa 0x404454807d80de 0x242df88cd1776) (w 0x356076861501fe 0x1a74096847d0289 0x77c3358555043e 0xcec1608fd10ebe)) (q (w 0xb2c035807701f6 0x9411480710146 0x2afc7af834904ae 0x1954076800901fe) (w 0x121c06c40258c72 0x28c42b687370a5e 0x17c05e40718f8a 0x30543c380710ede))) (q (q (w 0x3fc07685bf045e 0x7a40388fe68147 0xd340d681a900be 0xc3424f817b0146) (w 0x2afc03585bf0616 0x185400480ff189a 0xf24012807181da 0x3d0c0a38062804b)) (q (w 0x32c0678bab00ae 0x166425284a30abe 0xb7c38585270b3a 0x16fc1a4811d0fde) (w 0x245dd861500d6 0x1f2031c0ff01da 0x1f607686150b7e 0x1f4038865500c5))))))) (q (q (q (q (q (q (w 0x545dd80250a06 0x35407d80ff0012 0x216c018885910aa 0x7e00a801e804b) (w 0x3444704063804a 0x94031807191be 0x1ad42d28daa804b 0x2564588803f1da6)) (q (w 0xd341a582df0616 0x1ad4236844280c7 0x19544ac8b111da6 0x2b4c3bb883880fb) (w 0x4bc09f84571e5e 0x88410f803f0d3e 0x1ec04680770596 0x1ac114823500fa))) (q (q (w 0x195407680090062 0x18c2ba80fb0052 0x21740d38b0f01f6 0x1c3c01880ed0012) (w 0x7c012c85b004a 0xca00fc02500e2 0x362012c6cf0a62 0x15b454784870a6a)) (q (w 0x3b42df8a310e6e 0x15dc19e811a8053 0x1f043c580291d56 0x31343c3876f00da) (w 0xed436785bf0862 0x2407f8abf0ff2 0x3b401890ed01da 0x7e42d801f014a)))) (q (q (q (w 0x23c0cc80151699 0xc407d808501ba 0x7e00f80e701da 0xc446e846911c1) (w 0xa600a803b01da 0x45a00fc01f10a5 0x16fc00c83b5004a 0x3fc56380ed0012)) (q (w 0xfc44654025803e 0x9600f80ff004a 0x3fc012819110b5 0x8c42d4025803e) (w 0x5401280290067 0x66200fc02b003e 0x185432240258362 0x213201fc895112e))) (q (q (w 0x2544294063803e 0x5401f406380c6 0x131400f80ed0062 0x14457401f80c6) (w 0x7c02980e1005a 0x5445980230052 0x382002c0630062 0x3b400280190c3e)) (q (w 0x1642d801f00c6 0x1200aca71024d 0x2cc00740058056 0x38c042401f81a6) (w 0x3ec01080f301fa 0xb7c06180608053 0x6dc185834901f2 0x3cc07e808f054a))))) (q (q (q (q (w 0x2403580fb0042 0x3bc026402b800a 0x23400f403180d2 0xb2c1548189031a) (w 0xfe079806b021e 0x212015c02b10a5 0xc4007806501ea 0x13603580f301fa)) (q (w 0x223a015c02b10a9 0xac44688910052 0x23c419c4029800a 0x10c2ce402b9f76) (w 0x1841ec80cb0b32 0xd2407c810f05be 0x3ec152830b0596 0x1ac24e802101e6))) (q (q (w 0xa600280090052 0x121c05a8317094d 0x17c5188731020e 0x2152021c1ad0352) (w 0xa6429884d0052 0x3c03480ef00c1 0xa604a802880bf 0x214a02fc0d300bd)) (q (w 0x1442b40298052 0xa9c0c680e280c3 0x6247274063810a 0x40c17f406581e6) (w 0xfc24c406d898a 0xc46ac8029098a 0x131424c80f300d6 0xa403688df0052)))) (q (q (q (w 0x2442958c16807f 0x2f844fa859b006e 0xa42ae81371656 0x216c01f884d0d9e) (w 0x49c42840378896 0x223201fc029026e 0x28200ac03f002a 0x114426785ed0296)) (q (w 0x1574244897b1dee 0x2b1c43f403f8b6e 0x3004398406d826e 0x3bdc01f81151eae) (w 0x3c0c036803f8daa 0x9c43af8c3b13ea 0x235430d8abf0fe2 0x1409b855d11be))) (q (q (w 0x2262036c029030a 0x1b4038c8970246 0x21fa036c0370052 0x2afc61d8f03007e) (w 0x4dc3f8827113ea 0x22d4446861b0ebe 0x2b1c036885d07ca 0xa401b855d098a)) (q (w 0xed4044403f800a 0x15743678b2b1226 0xdc42681370052 0x1bc063403f807e) (w 0x4dc45480e700db 0x3a44f9884e80f7 0x1f60738137010a 0x5dc1a482df0101)))))) (q (q (q (q (q (w 0x12d405580b70616 0x1f4064806901c6 0x39e403d8005026e 0x1a6426803f006e) (w 0x39e4427802710b1 0xfc00580370052 0x21a013c84d00d2 0x9c00a40378c82)) (q (w 0x39404e40158052 0x54029885d00f2 0xfe1e480e0804f 0xc4128406990b6) (w 0x27c00a82b300d6 0x5426280690a02 0xf2034c0050052 0x213c0298d4d00de))) (q (q (w 0x37c295803f105a 0x39bc48988ed1656 0x1a4367833b0aba 0x140148015004e) (w 0x63c725403d90b6 0x14029806b11a2 0x2e42e888b280d3 0x14c6a6855d00d2)) (q (w 0x207c15e807280d3 0x22c4109867301b6 0x23b400c8a3914d2 0x3534034882d00de) (w 0x157401f805301c2 0xf4013885b000a 0x1a7a01ec0150052 0xc7422b808103fa)))) (q (q (q (w 0x166c3358aef069e 0x1442ae8e6f1aba 0x2164045813100d6 0x9c0058c2700c2) (w 0x21540148015007a 0x134403783a8802b 0x3ac2458ec50216 0xd421740278fe2)) (q (w 0x356403580628053 0xc2c015403d8062 0x13b433080028057 0xe00a885d0aea) (w 0x2f8c05d818f1d6d 0x2cc007849701ea 0x1ac07980fd021e 0x624046403f800a))) (q (q (w 0x1ac087803f00ee 0x33c164403f90ba 0x213c0378a8f06d6 0xfc02e8009189a) (w 0xe03080150006 0x184001861b007d 0x1d408881b68007 0x15d407d8f1f00ca)) (q (w 0x5427680a901e6 0x1360268850807f 0x3ec027802b109d 0x163401f804d01e6) (w 0xae0018061002a 0x15b201fc05d0029 0x23c419684d30a5a 0x2b3435c8006809b))))) (q (q (q (q (w 0x18b46d083b3052e 0x1345f7400789da 0x1e2c2ba80fb09c6 0x243fc8abf189a) (w 0x541e484ed007e 0x227201fc6cf05e6 0x10600a84b30082 0x7042198bdf109d)) (q (w 0x127c0bd8043067a 0x1e1c026811b0616 0x1fe455f8c4d0f16 0x104478806b0012) (w 0x184179802b007e 0x2162001c0030d9e 0xc3068015000e 0x3ec06e400780c2))) (q (q (w 0x1c14880f3031e 0x1403080030c36 0x41b40454003909a 0x214c00a858d0006) (w 0x16c11481cc8007 0x3a4004810b0696 0x63c151830b054e 0x322003c06b01e6)) (q (w 0x5442d802b89de 0x3da001c8530006 0xc26280070022 0x9c404d86b08023) (w 0x256c77e87870912 0x164137803f8526 0x1fe436782f30b6e 0x1c42c80610006)))) (q (q (q (w 0x2132008c0110012 0x3cc0088015005a 0x40c001401190b6 0xc262801518fa) (w 0x16dc02c803e805b 0xfe00186cf00c2 0x1f3c01380290e61 0x1fc43c687870fd6)) (q (w 0x2455f87f9007e 0x1b3c17980150322 0xb400180610c36 0x5c42640118022) (w 0x4642d8011002a 0x39c86e40278896 0xa014c011002a 0xe030836b0796))) (q (q (w 0x9c004806d0051 0x2252014c01101ce 0xa428b8003002e 0x39c5718ac310a2) (w 0x54008800b004e 0xa8c012801e8007 0x39c035800b0156 0x56089805e8023)) (q (w 0x7e00780971539 0x9603580f30079 0x217a00fc0e3003d 0x6408c40278006) (w 0xec0118caf0033 0x1400185e3004a 0x3e4094807e804b 0xa9c1518049065e)))))))) (q (q (q (q (q (w 0x1ac018801f031a 0x9442d401f81e6 0x237400f8022804b 0x1c00280030b7a) (w 0x4a2003c33b004a 0xbc023800f0092 0x2362007c0f300d6 0x9400388e10002)) (q (w 0x412000c44b0006 0x73c05481090656 0x1a3c02a8104800f 0x2c2012c1cf0656) (w 0x3e400740299242 0x63c15182a7065e 0x3e079806b0062 0x16f400f80d70029))) (q (q (w 0x9c01d80f3001e 0x225a007c003000a 0x12740118001004a 0x225a00ac00f004e) (w 0x3c24e8023000e 0x234c4e680270002 0x8c46585310906 0x140078027093a)) (q (w 0x8c00a88c1008a 0x1e013800f093a 0xacc003858d0051 0x12740118001112e) (w 0x62258027001e 0x1ccc11a8f150131 0x1e2a003c001219e 0x314439b84cd144e)))) (q (q (q (w 0x43401c80670b32 0x185402580351216 0x3ac09b83b50fe2 0x3e00280010042) (w 0xe400acc430b39 0x1ac4369878d12b6 0x186c1da85b714ba 0x14cc00a401f8002)) (q (w 0x430d801f1e9a 0x40818020802b 0xe54412401f800a 0xdec58383f3019a) (w 0x16c53c84090816 0x18b4140849b0fce 0x2164485810d0cee 0x402c0bd800f006a))) (q (q (w 0xcdc03580e901d6 0x1c418847d004e 0x4dc3f888570c36 0x1400180010042) (w 0x3b142688014800f 0xd5c053848b015e 0x215c0038107056e 0x8409b87f1003e)) (q (w 0x3844268001000a 0x39e442d400790aa 0x9a003c84f000e 0x1e42780070026) (w 0x1c01d8af9010d 0x1fc401a40078006 0x1bc08580ad0042 0x41e4882d151e))))) (q (q (q (q (w 0x132c3c7400f800a 0x254c6098c5105b2 0x3c46381d7119a 0xb7c1a48c7b0142) (w 0x8bc115814700ae 0x38640bd8a2b0356 0x42c07480ad1b0a 0x20b42808a8f0196)) (q (w 0x9c1e486c10036 0x24035800700de 0x3e00280030002 0x30419d801110b5) (w 0x9c0078001066e 0x3c00e8000801f 0x1314010400f800e 0x3e00788508023))) (q (q (w 0x3864049800d0331 0x7640ed83370e0e 0x3a456b907904c2 0x37ec0858a090af6) (w 0x314035806f0792 0x407c002800101e2 0x240078027000e 0xbbc44a400990a2)) (q (w 0x14001889300e2 0x22c05f8900801b 0x407c006401380a6 0x1bc00d88530026) (w 0x225a006c00101e2 0x2144078800d002e 0x3c0038009004e 0x62004c49d000f)))) (q (q (w 0x1c00188d70c36 0xc47080050002 0x2004c0090066 0x233a006c0050022) (w 0x24001800d0056 0x13140108854801b 0x3414c80050002 0xdc00440058012)) (q (w 0x160028852801b 0x39c5a5839d0909 0x1c00088ab00d6 0xcdc04140018006) (w 0x184006800101d2 0xc009000a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,843799),(2,86),(3,84),(4,248),(5,2040039),(6,201),(1445,463918596079820822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753257 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0x340008b4b109d 0x2c42c8007000a 0x12 0x0) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h44 h58 h59 h64 h76 h78 h79 h91 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1111 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2641 u123 123)⟩,⟨⟨Z289,Z4042,Z289,Z289⟩,Z1326,Z2064,(R u120 Z2842 120)⟩,⟨(R u12 Z567 12),Z1544,(R Z2274 u76 76),Z3194⟩,⟨Z946,Z1752,(R u79 Z2424 79),Z3506⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3821,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1168 85),(R u101 Z1936 101),(R Z2670 u56 56)⟩,⟨⟨Z401,Z4105,Z401,Z401⟩,(R u91 Z1384 91),Z2135,(R (R u120 Z2910 120) u128 128)⟩,⟨(R u79 Z760 79),(R u91 Z1584 91),(R u101 Z2320 101),(R (R Z3258 u123 123) u128 128)⟩,⟨Z995,Z1775,Z2468,Z3560⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3910,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1216,(R Z1983 u167 167),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1447,(R Z2168 u122 122),Z3052⟩,⟨(R u79 Z813 79),Z1614,Z2361,Z3352⟩,⟨Z1027,(R Z1813 u97 97),Z2544,Z3635⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4017,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u57 Z1254 57),Z2029,Z2796⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4166,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1501,(R Z2220 u123 123),(R u121 Z3143 121)⟩,⟨Z921,(R Z1657 u128 128),Z2394,Z3441⟩,⟨Z1076,Z1845,(R Z2593 u122 122),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2646 u123 123)⟩,⟨⟨(R u79 Z331 79),Z4049,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1337 u122 122),(R u57 Z2076 57),(R Z2858 u117 117)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z1552 u78 78),(R u37 Z2281 37),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u91 Z967 91),Z1757,(R u79 Z2428 79),Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,(R u101 Z1940 101),Z2677⟩,⟨⟨Z405,Z4112,Z405,Z405⟩,(R (R u91 Z1392 91) u123 123),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨(R u79 Z773 79),Z1588,Z2330,(R Z3263 u123 123)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1788 u33 33),(R Z2482 u128 128),Z3601⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3943 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1220,(R u101 Z1988 101),Z2753⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,(R u21 Z1458 21),Z2183,(R (R Z3102 u122 122) u123 123)⟩,⟨Z894,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2372,Z3376⟩,⟨Z1038,Z1818,Z2553,Z3644⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4024,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u121 Z1271 121),(R u120 Z2043 120),(R Z2804 u117 117)⟩,⟨Z512,Z1513,Z2251,Z3158⟩,⟨Z925,Z1724,(R Z2408 u15 15),Z3475⟩,⟨(R u21 Z1081 21),Z1853,Z2607,Z3697⟩⟩⟩,⟨⟨⟨⟨Z35,Z3794,Z35,Z35⟩,(R u21 Z1142 21),(R u37 Z1908 37),Z2651⟩,⟨⟨(R u79 Z346 79),Z4070,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u91 Z1368 91),(R u121 Z2096 121),(R u120 Z2895 120)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1574 u15 15) u27 27),(R u37 Z2291 37),Z3225⟩,⟨Z972,(R Z1761 u97 97),Z2439,Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3896 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1194,(R u37 Z1960 37),Z2681⟩,⟨⟨(R u1 Z415 1),Z4116,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u91 Z1424 91),Z2150,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z777,(R u79 Z1595 79),Z2341,Z3321⟩,⟨Z1016,Z1798,(R Z2486 u128 128),Z3606⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3950 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1224 120),(R u101 Z1998 101),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z469,Z4141,Z469,Z469⟩,(R u85 Z1481 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨Z899,Z1640,(R Z2380 u78 78),Z3417⟩,⟨(R u21 Z1044 21),Z1824,(R (R Z2563 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨Z164,Z4031,Z164,Z164⟩,Z1293,(R u120 Z2047 120),Z2825⟩,⟨(R u91 (R u79 Z550 79) 91),(R Z1524 u14 14),Z2257,Z3178⟩,⟨Z929,Z1729,Z2413,Z3493⟩,⟨(R u85 Z1103 85),Z1866,(R (R Z2616 u59 59) u179 179),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1157 85),(R u37 Z1914 37),Z2661⟩,⟨⟨(R Z375 u136 136),Z4077,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u91 Z1373 91),(R u121 Z2109 121),(R (R u120 Z2906 120) u128 128)⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1579 u15 15) u27 27),(R u101 Z2310 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z985 u81 81),Z1771,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3553⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3906,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1206 u56 56),(R u37 Z1971 37),(R u120 Z2685 120)⟩,⟨⟨(R Z429 u137 137),Z4123,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1431,Z2161,(R u121 Z2942 121)⟩,⟨Z797,(R u79 Z1599 79),(R Z2353 u14 14),Z3326⟩,⟨Z1022,Z1808,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3612⟩⟩,⟨⟨⟨Z139,(R (R Z3954 u14 14) u78 78),Z139,Z139⟩,Z1229,Z2016,(R u120 Z2792 120)⟩,⟨⟨Z479,Z4151,Z479,Z479⟩,(R u85 Z1490 85),Z2201,(R Z3129 u53 53)⟩,⟨(R Z904 u17 17),Z1653,Z2385,Z3425⟩,⟨(R u85 Z1060 85),(R (R Z1839 u44 44) u164 164),(R Z2588 u122 122),Z3668⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2054 120),(R u120 Z2838 120)⟩,⟨(R u79 Z556 79),Z1533,Z2266,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z934 u81 81),(R Z1737 u33 33),(R u79 Z2417 79),Z3500⟩,⟨(R u85 Z1107 85),Z1870,Z2627,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1128,(R u101 Z1889 101),(R Z2642 u123 123)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4043,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1328,(R u57 Z2067 57),Z2849⟩,⟨(R u12 Z570 12),(R Z1547 u78 78),(R Z2275 u76 76),Z3204⟩,⟨(R (R Z957 u17 17) u27 27),Z1753,Z2425,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1170 85),(R u101 Z1937 101),(R u120 Z2674 120)⟩,⟨⟨Z402,Z4106,Z402,Z402⟩,(R (R u91 Z1389 91) u123 123),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R u120 Z2911 120) u128 128)⟩,⟨(R u79 Z768 79),(R u91 (R u79 Z1585 79) 91),(R u101 Z2322 101),(R (R Z3259 u123 123) u128 128)⟩,⟨Z1001,Z1782,Z2472,Z3561⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3911,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1217 120),(R u101 Z1985 101),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1449 21),(R Z2169 u122 122),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z823,Z1620,Z2366,Z3357⟩,⟨Z1029,(R Z1814 u97 97),Z2547,Z3637⟩⟩,⟨⟨⟨Z151,Z4019,Z151,Z151⟩,(R (R Z1256 u17 17) u27 27),(R Z2034 u56 56),Z2797⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4167,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1504,(R Z2221 u123 123),(R u121 Z3144 121)⟩,⟨Z922,(R Z1658 u128 128),Z2399,Z3443⟩,⟨(R u21 Z1077 21),Z1846,Z2594,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1133 21),Z1905,Z2647⟩,⟨⟨(R u79 Z334 79),Z4067,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1338 u122 122),(R u57 Z2080 57),(R u120 Z2886 120)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1553,(R u37 Z2284 37),(R Z3209 u122 122)⟩,⟨Z969,Z1758,Z2429,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1187,Z1957,(R u120 Z2678 120)⟩,⟨⟨Z406,Z4113,Z406,Z406⟩,(R (R u91 Z1393 91) u123 123),Z2144,(R u57 Z2926 57)⟩,⟨(R u79 Z774 79),(R u79 Z1589 79),Z2332,Z3317⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1791 u33 33),Z2483,Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3944 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1221 120),(R u101 Z1995 101),Z2770⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,(R u21 Z1464 21),Z2185,(R (R Z3103 u123 123) u128 128)⟩,⟨Z896,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2377 u78 78),Z3412⟩,⟨Z1039,Z1819,Z2557,Z3645⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4025,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u121 (R u91 Z1274 91) 121),Z2044,Z2806⟩,⟨(R u12 Z516 12),Z1515,Z2252,Z3166⟩,⟨Z926,Z1726,Z2409,Z3488⟩,⟨(R u21 Z1083 21),Z1855,Z2610,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1144 21),(R u37 Z1910 37),Z2655⟩,⟨⟨(R Z349 u69 69),Z4071,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1369 91),(R u121 Z2100 121),(R u120 Z2897 120)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1575 u27 27),(R Z2299 u173 173),Z3226⟩,⟨(R u91 Z979 91),(R Z1763 u97 97),Z2444,Z3548⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3900,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1196,(R u37 Z1961 37),Z2682⟩,⟨⟨(R u1 Z417 1),Z4117,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1425 91),Z2154,(R u121 Z2939 121)⟩,⟨(R u12 Z794 12),(R u91 (R u79 Z1596 79) 91),Z2343,Z3322⟩,⟨Z1017,Z1799,(R Z2487 u128 128),Z3608⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3951 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1226 120),(R u101 Z2000 101),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u12 Z473 12),Z4145,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u85 Z1482 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨Z900,Z1643,(R Z2381 u78 78),Z3418⟩,⟨(R u21 Z1046 21),Z1825,(R (R Z2565 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨Z174,Z4032,Z174,Z174⟩,Z1296,Z2048,(R (R Z2829 u53 53) u56 56)⟩,⟨(R u79 Z551 79),(R Z1525 u14 14),Z2260,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z930 u81 81),Z1732,Z2414,Z3495⟩,⟨(R u85 Z1104 85),Z1867,(R (R Z2618 u59 59) u179 179),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1159 85),(R u101 Z1932 101),Z2662⟩,⟨⟨(R Z376 u136 136),Z4078,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u91 Z1375 91),(R Z2112 u97 97),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u79 Z751 79),(R u91 Z1580 91),(R u101 Z2311 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z989,Z1772,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3555⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3907,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1213,(R u37 Z1972 37),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1433,(R Z2164 u122 122),(R u121 Z2943 121)⟩,⟨(R (R Z801 u14 14) u15 15),Z1606,(R Z2354 u14 14),Z3327⟩,⟨Z1023,Z1809,(R u121 Z2516 121),Z3613⟩⟩,⟨⟨⟨Z141,(R (R Z3958 u14 14) u78 78),Z141,Z141⟩,Z1235,Z2020,(R u120 Z2793 120)⟩,⟨⟨(R Z484 u14 14),Z4152,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u85 Z1493 85),Z2205,(R u121 Z3132 121)⟩,⟨(R Z906 u17 17),(R Z1654 u128 128),Z2387,Z3427⟩,⟨(R u85 Z1062 85),(R (R Z1842 u44 44) u164 164),(R Z2589 u122 122),Z3670⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4039,(R Z191 u76 76),(R Z191 u76 76)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2055,(R u120 Z2839 120)⟩,⟨(R u91 (R u79 Z557 79) 91),Z1537,(R Z2271 u76 76),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z936,Z1749,(R u79 Z2418 79),Z3501⟩,⟨(R u85 Z1108 85),(R u37 Z1873 37),Z2630,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1129,(R u101 Z1891 101),(R Z2644 u123 123)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4047,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1331,(R u57 Z2070 57),Z2850⟩,⟨(R u12 Z576 12),(R Z1549 u78 78),Z2276,(R (R Z3205 u122 122) u128 128)⟩,⟨(R (R Z960 u17 17) u27 27),Z1754,(R u79 Z2426 79),Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1171 85),(R u101 Z1938 101),Z2675⟩,⟨⟨Z403,Z4107,Z403,Z403⟩,(R (R u91 Z1390 91) u123 123),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨(R u79 Z771 79),(R u91 Z1586 91),Z2325,(R (R Z3260 u123 123) u128 128)⟩,⟨Z1002,Z1785,Z2474,Z3598⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3916,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1218 120),(R u101 Z1986 101),(R u120 Z2692 120)⟩,⟨⟨(R u65 Z447 65),Z4132,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1452 21),Z2170,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨(R (R Z829 u76 76) u78 78),(R (R Z1627 u28 28) u160 160),Z2367,Z3359⟩,⟨Z1036,(R Z1815 u97 97),Z2548,Z3639⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4022,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2035 u56 56),Z2798⟩,⟨(R (R Z508 u76 76) u78 78),Z1507,(R Z2222 u123 123),(R u121 Z3150 121)⟩,⟨Z923,Z1712,(R Z2404 u15 15),Z3449⟩,⟨(R u21 Z1078 21),Z1848,Z2600,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),(R u37 Z1906 37),Z2649⟩,⟨⟨(R u79 Z335 79),Z4068,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1339 u122 122),(R Z2086 u33 33),(R u120 Z2888 120)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1557,(R u37 Z2287 37),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u91 Z970 91),(R Z1759 u97 97),Z2435,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1188,Z1958,(R u120 Z2679 120)⟩,⟨⟨(R u1 Z408 1),Z4114,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u91 Z1421 91),Z2145,(R u57 Z2927 57)⟩,⟨(R u79 Z775 79),(R u91 (R u79 Z1591 79) 91),Z2335,Z3318⟩,⟨(R (R Z1014 u28 28) u148 148),Z1796,(R Z2484 u128 128),Z3603⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3946 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,(R u101 Z1996 101),Z2771⟩,⟨⟨(R u12 Z462 12),Z4139,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1470 u157 157),Z2188,Z3105⟩,⟨Z897,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2378 u78 78),Z3413⟩,⟨Z1040,Z1821,Z2560,Z3649⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4026,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u121 (R u91 Z1277 91) 121),(R u120 Z2045 120),Z2823⟩,⟨(R u12 Z521 12),Z1518,Z2254,Z3167⟩,⟨Z927,Z1727,Z2411,Z3489⟩,⟨(R u21 Z1085 21),Z1862,Z2613,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3811,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1154 u151 151),(R u37 Z1911 37),Z2656⟩,⟨⟨Z369,Z4072,Z369,Z369⟩,(R u91 Z1370 91),(R u121 Z2102 121),(R u120 Z2898 120)⟩,⟨(R u79 Z656 79),(R (R Z1576 u15 15) u27 27),(R u101 Z2304 101),Z3227⟩,⟨(R u91 Z980 91),Z1765,Z2450,Z3550⟩⟩,⟨⟨⟨Z87,Z3901,Z87,Z87⟩,Z1199,(R u37 Z1969 37),Z2683⟩,⟨⟨(R u1 Z420 1),Z4121,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u91 Z1427 91),Z2156,(R u121 Z2940 121)⟩,⟨(R u12 Z795 12),(R u91 Z1597 91),Z2346,Z3323⟩,⟨Z1018,Z1800,Z2488,Z3610⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3952 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1227 120),Z2009,(R u120 Z2790 120)⟩,⟨⟨(R u12 Z474 12),Z4146,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u85 Z1487 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z901,Z1644,Z2382,Z3420⟩,⟨(R u21 Z1050 21),Z1831,(R (R Z2567 u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨Z177,Z4033,Z177,Z177⟩,Z1305,(R u120 Z2049 120),(R (R Z2830 u53 53) u56 56)⟩,⟨(R u91 Z554 91),Z1527,Z2261,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z931 u81 81),(R Z1734 u33 33),(R u79 Z2415 79),Z3496⟩,⟨(R u85 Z1105 85),Z1868,(R (R Z2619 u59 59) u179 179),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1166 85),(R u101 Z1933 101),Z2663⟩,⟨⟨Z393,Z4103,Z393,Z393⟩,(R u91 Z1378 91),Z2117,(R u120 Z2908 120)⟩,⟨(R u79 Z755 79),(R u79 Z1582 79),(R u101 Z2313 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z990,Z1773,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3557⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3908,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1214,(R u37 Z1973 37),Z2687⟩,⟨⟨(R u65 Z437 65),Z4125,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1438,(R Z2166 u122 122),(R u121 Z2944 121)⟩,⟨(R u79 Z811 79),Z1608,Z2356,Z3328⟩,⟨Z1024,Z1810,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3632⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z3959 u14 14) u78 78),(R u12 Z146 12),(R u12 Z146 12)⟩,(R u57 Z1242 57),Z2022,(R u120 Z2794 120)⟩,⟨⟨Z495,Z4153,Z495,Z495⟩,Z1496,(R Z2217 u123 123),(R u121 Z3137 121)⟩,⟨(R Z908 u17 17),(R Z1655 u128 128),Z2388,Z3428⟩,⟨(R u85 Z1066 85),(R (R Z1843 u44 44) u164 164),(R Z2591 u122 122),Z3689⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4040,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2056 120),(R u120 Z2840 120)⟩,⟨(R u91 Z558 91),Z1539,(R Z2272 u76 76),Z3192⟩,⟨Z942,Z1750,Z2420,Z3503⟩,⟨(R u85 Z1109 85),(R u37 Z1875 37),Z2636,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3767,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1130 21),(R u101 Z1895 101),(R Z2645 u123 123)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4048,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R Z1336 u122 122),(R u57 Z2074 57),Z2851⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1550 u78 78),(R u37 Z2278 37),(R (R Z3206 u122 122) u128 128)⟩,⟨(R (R Z962 u17 17) u27 27),Z1755,(R u79 Z2427 79),Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1180,(R u101 Z1939 101),Z2676⟩,⟨⟨Z404,Z4111,Z404,Z404⟩,(R (R u91 Z1391 91) u123 123),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨(R u79 Z772 79),(R u79 Z1587 79),Z2329,(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1787 u33 33),Z2479,Z3599⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3917,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1219,(R u101 Z1987 101),Z2697⟩,⟨⟨(R u65 Z450 65),Z4133,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1456 21),Z2181,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨Z883,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2369,Z3372⟩,⟨Z1037,(R Z1817 u97 97),Z2551,Z3641⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4023,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u121 Z1268 121),Z2042,Z2799⟩,⟨(R (R Z511 u76 76) u78 78),Z1511,Z2250,(R Z3155 u117 117)⟩,⟨Z924,Z1723,(R Z2406 u15 15),Z3470⟩,⟨(R u21 Z1080 21),Z1849,Z2606,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3793,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1141 21),(R u37 Z1907 37),Z2650⟩,⟨⟨(R u79 Z343 79),Z4069,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1340 u122 122),(R u121 Z2093 121),(R u120 Z2889 120)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1562,(R u37 Z2290 37),Z3211⟩,⟨(R u91 Z971 91),(R Z1760 u97 97),Z2437,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3872,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1193,(R u37 Z1959 37),(R u120 Z2680 120)⟩,⟨⟨(R u1 Z414 1),Z4115,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u91 Z1422 91),Z2147,(R u57 Z2928 57)⟩,⟨(R u79 Z776 79),(R u91 Z1592 91),Z2340,Z3319⟩,⟨(R (R Z1015 u28 28) u148 148),Z1797,(R Z2485 u128 128),Z3604⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3949 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1223 120),(R u101 Z1997 101),(R (R Z2774 u53 53) u56 56)⟩,⟨⟨(R u12 Z463 12),Z4140,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u85 Z1475 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨Z898,Z1635,(R Z2379 u78 78),Z3415⟩,⟨Z1041,Z1822,(R (R Z2562 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4027,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1288,Z2046,Z2824⟩,⟨(R (R Z538 u15 15) u27 27),(R Z1521 u14 14),Z2255,Z3168⟩,⟨Z928,Z1728,(R u79 Z2412 79),Z3491⟩,⟨(R Z1102 u150 150),Z1865,(R (R Z2615 u59 59) u179 179),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),(R u37 Z1913 37),Z2657⟩,⟨⟨Z373,Z4076,Z373,Z373⟩,(R u91 Z1372 91),(R u121 Z2106 121),(R u120 Z2901 120)⟩,⟨(R u79 Z660 79),(R (R Z1578 u15 15) u27 27),(R u101 Z2307 101),Z3231⟩,⟨(R u91 Z982 91),Z1770,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3551⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,(R Z1205 u56 56),(R u37 Z1970 37),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1429 91),Z2158,(R u121 Z2941 121)⟩,⟨(R u12 Z796 12),(R u91 (R u79 Z1598 79) 91),(R Z2351 u14 14),Z3325⟩,⟨Z1020,Z1801,(R u57 Z2490 57),Z3611⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3953 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1228 120),Z2011,(R u120 Z2791 120)⟩,⟨⟨(R u12 Z475 12),Z4147,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u85 Z1488 85),Z2198,(R u57 Z3118 57)⟩,⟨Z903,Z1646,Z2383,Z3422⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1837,Z2574,Z3666⟩⟩,⟨⟨⟨Z183,Z4035,Z183,Z183⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2051 120),(R u120 Z2837 120)⟩,⟨(R u91 (R u79 Z555 79) 91),Z1530,Z2263,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z932 u81 81),(R Z1735 u33 33),Z2416,Z3498⟩,⟨(R u85 Z1106 85),Z1869,Z2626,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1167 85),(R u101 Z1934 101),Z2667⟩,⟨⟨Z396,Z4104,Z396,Z396⟩,(R u91 Z1381 91),Z2124,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u79 Z757 79),Z1583,(R u101 Z2316 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z992,Z1774,Z2465,Z3559⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3909,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u120 Z1215 120),(R u37 Z1974 37),Z2689⟩,⟨⟨(R u65 Z440 65),Z4126,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1446 u76 76),(R Z2167 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u79 Z812 79),Z1609,Z2358,Z3351⟩,⟨Z1026,Z1811,Z2541,Z3633⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z3960 u14 14) u78 78),(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1245 57),Z2026,(R u120 Z2795 120)⟩,⟨⟨Z505,Z4165,Z505,Z505⟩,Z1500,(R Z2219 u123 123),(R u121 Z3138 121)⟩,⟨Z920,(R Z1656 u128 128),Z2390,Z3430⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z1844 u44 44) u164 164),(R Z2592 u122 122),Z3690⟩⟩,⟨⟨⟨Z285,Z4041,Z285,Z285⟩,Z1325,(R u120 Z2057 120),(R u120 Z2841 120)⟩,⟨(R u12 Z566 12),Z1541,(R Z2273 u76 76),Z3193⟩,⟨Z943,Z1751,(R u79 Z2421 79),Z3505⟩,⟨(R u85 Z1110 85),(R u37 Z1879 37),Z2639,Z3755⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
