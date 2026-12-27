import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s2695513 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 9076653868811560468630) (lf 6376054863) (lf 3391797)) (node (lf 113811198828687) (lf 125908377182341) (lf 132506789404841) (lf 3506535)) (node (lf 12684796045) (lf 14966972615) (lf 9445818464107210014928) (lf 1294443)) (node (lf 3288703013) (lf 122610110881991) (lf 139105067180221) (lf 16107044971))) (node (node (lf 11074117765) (lf 12550824091) (lf 1585320401457348688) (lf 3408201)) (node (lf 12013723795) (lf 5436399685) (lf 62129722662989) (lf 3391859)) (node (lf 811043) (lf 7584096337) (lf 2056439) (lf 16644374568)) (node (lf 4228243495) (lf 136903762026649) (lf 17249050865) (lf 4228243495))) (node (node (lf 11208351879) (lf 1564735) (lf 15504023779) (lf 3490133)) (node (lf 1237015) (lf 1794243) (lf 139104127590573) (lf 3408255)) (node (lf 6641602578041397330052) (lf 5839167571) (lf 16980549845) (lf 16107618416)) (node (lf 11215841098488869093392) (lf 16846119067) (lf 3416479) (lf 11215841098488869093392))) (node (node (lf 92918464454789) (lf 581699) (lf 1612349146651181126) (lf 3473761)) (node (lf 1261021641035644936) (lf 15906480269) (lf 131407143362735) (lf 13087473688)) (node (lf 1384489) (lf 1531274456545656852) (lf 1024123) (lf 125358687682646)) (node (lf 12550856883) (lf 16980353243) (lf 3227943) (lf 12550856883)))) (node (node (node (lf 1597573) (lf 1499289) (lf 123710025162959) (lf 3522869)) (node (lf 97316511015053) (lf 5839118407) (lf 1080992019110461608) (lf 3162479)) (node (lf 120958896783500) (lf 14966972559) (lf 9445818463007429755056) (lf 1491107)) (node (lf 7315365933) (lf 8191327264458147414166) (lf 9445872513899808129212) (lf 138554572243056))) (node (node (lf 13221798021) (lf 68723570860085) (lf 1585320401323032608) (lf 3539273)) (node (lf 1220629) (lf 180324605132808) (lf 62129722466349) (lf 3449251)) (node (lf 1859747) (lf 132506252353743) (lf 2056419) (lf 15772057652)) (node (lf 16040468655) (lf 1117015867454570648) (lf 17249018081) (lf 16040468655))) (node (node (lf 13356032135) (lf 12819292335) (lf 1603336999258325028) (lf 3424599)) (node (lf 100615985488019) (lf 6241787981) (lf 9298226494919463764140) (lf 3539327)) (node (lf 25841275035655) (lf 5839151123) (lf 16443416757) (lf 15301640259)) (node (lf 16174686383) (lf 68725987057755) (lf 3383707) (lf 16174686383))) (node (node (lf 9731940485) (lf 1630403) (lf 128108608413863) (lf 3228003)) (node (lf 155035032051730) (lf 6376005711) (lf 1974385) (lf 126454038577176)) (node (lf 1333091880732491784) (lf 8117540287063797563540) (lf 1007675) (lf 125359358771296)) (node (lf 1482805) (lf 139103322218701) (lf 3424553) (lf 1482805)))) (node (node (node (lf 1597587) (lf 2039977) (lf 122609976598687) (lf 3277119)) (node (lf 936845489248256140) (lf 6912794631) (lf 909419) (lf 3342703)) (node (lf 999886538786652302) (lf 6510223439) (lf 811091) (lf 1925283)) (node (lf 11611185293) (lf 9076798001593970114710) (lf 210014909087806) (lf 11611185293))) (node (node (lf 4764803079) (lf 1548475) (lf 1013431976714764496) (lf 3260747)) (node (lf 117108257235091) (lf 745549) (lf 110016824881924623630434348) (lf 3391869)) (node (lf 29139809902597) (lf 123709085556881) (lf 1859763) (lf 1597622)) (node (lf 12819226767) (lf 6241869907) (lf 3187075) (lf 12819226767))) (node (node (lf 1677795335) (lf 105015642808479) (lf 130307497435301) (lf 3359067)) (node (lf 118208171532423) (lf 7315628109) (lf 62129856897071) (lf 125353990062096)) (node (lf 127005338443943) (lf 14698602707) (lf 16577781975) (lf 2031683)) (node (lf 16174686381) (lf 68725718556749) (lf 3424537) (lf 16174686381))) (node (node (lf 13758734477) (lf 6778626117) (lf 9076870068535266394278) (lf 3424613)) (node (lf 14698111123) (lf 5302181903) (lf 1657386792662171728) (lf 138548666662936)) (node (lf 10994736881380318609442) (lf 9003002018649834291348) (lf 1135045110511911098) (lf 16644833376)) (node (lf 1387141674136125476) (lf 14832804045) (lf 3162411) (lf 1387141674136125476)))) (node (node (node (lf 10000343173) (lf 4228358203) (lf 53332690051153) (lf 3547567)) (node (lf 10134659219) (lf 118211393151111) (lf 1958123) (lf 3457393)) (node (lf 8191210140077751713934) (lf 6510223437) (lf 2056437) (lf 12215189544)) (node (lf 8707709976289488437388) (lf 123709622509721) (lf 141304224751857) (lf 8707709976289488437388))) (node (node (lf 9597689991) (lf 16980091053) (lf 1153045214430691536) (lf 3375445)) (node (lf 117108257235077) (lf 1679555) (lf 132507057823917) (lf 3506557)) (node (lf 125905692598437) (lf 1080978823360118928) (lf 16712114405) (lf 15302312036)) (node (lf 1450033) (lf 16846135515) (lf 3260675) (lf 1450033))) (node (node (lf 1677860873) (lf 2105533) (lf 9003056068993060733092) (lf 3318163)) (node (lf 18143619768341) (lf 14832738501) (lf 7449927727) (lf 138548129792016)) (node (lf 127005338427527) (lf 1744981) (lf 17249018101) (lf 15772319828)) (node (lf 132503030800529) (lf 139103322218715) (lf 3211553) (lf 132503030800529))) (node (node (lf 96217938927759) (lf 6778560517) (lf 9076870067985174806694) (lf 3359079)) (node (lf 981886983952621714) (lf 14027448519) (lf 1657386792527724592) (lf 14228373588)) (node (lf 1532079) (lf 1540282755446358038) (lf 1711436586065690684) (lf 16644866148)) (node (lf 12148170917) (lf 6510338139) (lf 3309867) (lf 12148170917))))) (node (node (node (node (lf 1106053) (lf 1499317) (lf 12913153249393756520526) (lf 3424565)) (node (lf 927837190414786694) (lf 954875284410613892) (lf 136905372803301) (lf 3178861)) (node (lf 103364428988556) (lf 16040714439) (lf 9445818464107210014896) (lf 16107421808)) (node (lf 4094042157) (lf 119311441649815) (lf 9445872513900345131228) (lf 2031723))) (node (node (lf 13221601413) (lf 16845856923) (lf 12986944728738600452128) (lf 3424585)) (node (lf 12013756563) (lf 4765294601) (lf 62129722662957) (lf 3473779)) (node (lf 1351843) (lf 6510223377) (lf 2023651) (lf 12215287860)) (node (lf 7449600047) (lf 136904298930329) (lf 17249050849) (lf 7449600047))) (node (node (lf 13355835527) (lf 174826577149998) (lf 1876069) (lf 3539285)) (node (lf 47830433718291) (lf 1053962173398220994) (lf 130307497500845) (lf 3441023)) (node (lf 8412526040113757855906) (lf 6107603027) (lf 16980549813) (lf 2031798)) (node (lf 11216124826914795126800) (lf 9224371956933029675162) (lf 3449251) (lf 11216124826914795126800))) (node (node (lf 756688309476966532) (lf 680003) (lf 1612349146651181094) (lf 3490145)) (node (lf 1261025489527685128) (lf 8707854109071898083468) (lf 1080995317913796782) (lf 116558433779736)) (node (lf 26940786663461) (lf 119311307530389) (lf 8389615707) (lf 15772336214)) (node (lf 12282388627) (lf 123709890928845) (lf 3309863) (lf 12282388627)))) (node (node (node (lf 1335431) (lf 2039991) (lf 123710025162911) (lf 3178813)) (node (lf 792713258540826760) (lf 6912860231) (lf 1117020816129425576) (lf 3211631)) (node (lf 120958896734348) (lf 16040714383) (lf 1007715) (lf 1597603)) (node (lf 11879686309) (lf 9076798002144061571222) (lf 9335178535360133824700) (lf 16913465468))) (node (node (lf 7231862348606289805445) (lf 68723570810925) (lf 141302345490649) (lf 3162443)) (node (lf 29138736029715) (lf 180325276237832) (lf 68726792429645) (lf 3187075)) (node (lf 1351717) (lf 123709085573265) (lf 2056403) (lf 131953475846196)) (node (lf 12819226791) (lf 1117015867454554264) (lf 17248952545) (lf 12819226791))) (node (node (lf 7305658333200028598407) (lf 12819292319) (lf 1603340847750348836) (lf 3473751)) (node (lf 118208171532435) (lf 7315529805) (lf 1957999) (lf 83572547584016)) (node (lf 56628003282983) (lf 14430150867) (lf 16712130791) (lf 15302418532)) (node (lf 132503030849681) (lf 68725718605909) (lf 3277079) (lf 132503030849681))) (node (node (lf 11611021453) (lf 1728707) (lf 127008828350631) (lf 3309923)) (node (lf 10671579283) (lf 7449747535) (lf 62129856946257) (lf 15771828248)) (node (lf 11342766245) (lf 9003002018649834406036) (lf 16980599003) (lf 126458870415456)) (node (lf 33538661834789) (lf 15101305037) (lf 3457321) (lf 33538661834789)))) (node (node (node (lf 873787397950718084) (lf 2039961) (lf 1008928926708973774) (lf 3309887)) (node (lf 936845489248256136) (lf 56630687948871) (lf 876643) (lf 3375473)) (node (lf 999903581552459926) (lf 7583965263) (lf 811059) (lf 2031651)) (node (lf 15906218149) (lf 123709622509781) (lf 210014908956734) (lf 15906218149))) (node (node (lf 2617434119) (lf 16980091067) (lf 1153045214564942040) (lf 3293515)) (node (lf 14295408787) (lf 745551) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 55528894308389) (lf 132505178579089) (lf 1728691) (lf 14228570196)) (node (lf 16040583343) (lf 6376087635) (lf 3195139) (lf 16040583343))) (node (node (lf 22541666164741) (lf 1564849) (lf 9003074085041039229124) (lf 3178845)) (node (lf 118209782210711) (lf 14027432133) (lf 7584211023) (lf 126453501706256)) (node (lf 127004935774343) (lf 14430134419) (lf 16577781943) (lf 2031811)) (node (lf 132503030833297) (lf 12839366271999406669900) (lf 3473689) (lf 132503030833297))) (node (node (lf 918828891648401540) (lf 5167947781) (lf 8781695141208057757862) (lf 3457381)) (node (lf 14698373275) (lf 7449862223) (lf 1657386792662171696) (lf 12080889908)) (node (lf 1433773) (lf 1761367) (lf 2072701) (lf 138553498501216)) (node (lf 1387141674136125460) (lf 16980353237) (lf 3195179) (lf 1387141674136125460)))) (node (node (node (lf 11074084997) (lf 4228341787) (lf 53332690051105) (lf 3178821)) (node (lf 10403094675) (lf 127008023044231) (lf 2056427) (lf 3482023)) (node (lf 53328528744465) (lf 7583965261) (lf 2007267) (lf 116559507521576)) (node (lf 3288719399) (lf 136903762043033) (lf 141304224751841) (lf 3288719399))) (node (node (lf 10134560903) (lf 2072765) (lf 1859683) (lf 3391829)) (node (lf 14295408773) (lf 1794253) (lf 139104396091597) (lf 3539325)) (node (lf 125905424130181) (lf 1080987069898670224) (lf 16712114389) (lf 15436529766)) (node (lf 62125695688745) (lf 16846151899) (lf 3293443) (lf 62125695688745))) (node (node (lf 2751602697) (lf 2105521) (lf 9003074083391570215076) (lf 3375457)) (node (lf 13745439023113) (lf 15906480325) (lf 110620845065368920025317422) (lf 10604445720)) (node (lf 127005875298439) (lf 1531274456545771588) (lf 16712016089) (lf 131955623329876)) (node (lf 16174686353) (lf 15101305051) (lf 3244321) (lf 16174686353))) (node (node (lf 113810124972175) (lf 97926681115943859833552900) (lf 132506789404901) (lf 3408231)) (node (lf 10403094669) (lf 14966989007) (lf 141303419363565) (lf 15033679968)) (node (lf 1925295) (lf 1540278906820018198) (lf 1711436586065559612) (lf 138553766936676)) (node (lf 12148056213) (lf 6510338135) (lf 3326251) (lf 12148056213))))) (node (node (node (node (lf 1204357) (lf 16711606453) (lf 123710025195735) (lf 3473717)) (node (lf 927837191354310790) (lf 1026932878448541828) (lf 132506789388457) (lf 3309933)) (node (lf 120956615032972) (lf 13893165199) (lf 9445818464107209818288) (lf 2031774)) (node (lf 7315267629) (lf 118211661586583) (lf 9445872513900345131196) (lf 2031851))) (node (node (lf 11074183301) (lf 9224227824150620029082) (lf 1585320401457348640) (lf 3457353)) (node (lf 14161240211) (lf 180325276237892) (lf 68727060930637) (lf 3506547)) (node (lf 1368227) (lf 7583965201) (lf 2023635) (lf 117659824472116)) (node (lf 11879702695) (lf 1008925627905638552) (lf 141303956250849) (lf 11879702695))) (node (node (lf 11208417415) (lf 12819325111) (lf 1603340847750594628) (lf 3359063)) (node (lf 47830433718279) (lf 1679437) (lf 8855504637150434525356) (lf 3473791)) (node (lf 8412490009117514285188) (lf 5704933395) (lf 16443547861) (lf 16912924796)) (node (lf 11879702697) (lf 1810525) (lf 3514795) (lf 11879702697))) (node (node (lf 756688309946753158) (lf 811075) (lf 1612345298024710182) (lf 3514795)) (node (lf 1261025489527668744) (lf 1695823) (lf 1080995317913600174) (lf 123155503644696)) (node (lf 1333088032240467976) (lf 119311307415701) (lf 8389615675) (lf 131955757547606)) (node (lf 12550824083) (lf 139103322218709) (lf 3375401) (lf 12550824083)))) (node (node (node (lf 1597575) (lf 2039989) (lf 123710025097375) (lf 3326269)) (node (lf 936828446616682632) (lf 6912925767) (lf 1117024664621465768) (lf 3244399)) (node (lf 122606218076311) (lf 8781650092566125265038) (lf 1007699) (lf 15033720928)) (node (lf 15906250925) (lf 9076770979996205891734) (lf 9445872510601273245884) (lf 15906250925))) (node (node (lf 1105927) (lf 1423171021246464044) (lf 123709890961617) (lf 3195211)) (node (lf 29138736029701) (lf 180325276221448) (lf 68726792429613) (lf 3219847)) (node (lf 29140078370853) (lf 132505178595473) (lf 2056371) (lf 16644472884)) (node (lf 11745419407) (lf 1794139) (lf 1157563659344281824) (lf 11745419407))) (node (node (lf 1122313) (lf 12819226783) (lf 130307766132933) (lf 3490135)) (node (lf 118209782145171) (lf 6241755205) (lf 7584211047) (lf 12214992912)) (node (lf 56627600613383) (lf 14698586323) (lf 16712130775) (lf 15435874371)) (node (lf 97318390276241) (lf 68725987057749) (lf 3375385) (lf 97318390276241))) (node (node (lf 13758505101) (lf 1613893) (lf 131407143297191) (lf 3375461)) (node (lf 12550660251) (lf 6375989319) (lf 62129856946225) (lf 131951596797976)) (node (lf 11879653543) (lf 9002984002601856041108) (lf 16980598971) (lf 15772418144)) (node (lf 33538661834773) (lf 16980386013) (lf 3506473) (lf 33538661834773)))) (node (node (node (lf 1089541) (lf 1116992775226982552) (lf 1008928926708908190) (lf 3326271)) (node (lf 936845489248239752) (lf 56630687883271) (lf 1007723) (lf 3408241)) (node (lf 999903581552459918) (lf 5436465169) (lf 679987) (lf 2031779)) (node (lf 15906349229) (lf 136903762043093) (lf 210014103650366) (lf 15906349229))) (node (node (lf 4764917767) (lf 16980091061) (lf 1153045214564942032) (lf 3342667)) (node (lf 117110136283283) (lf 12175328519692063703106) (lf 139104396091621) (lf 3441021)) (node (lf 55528088969221) (lf 132506252353681) (lf 9224480056518695862450) (lf 14362787926)) (node (lf 16040452239) (lf 104576584825608357357961242) (lf 3227907) (lf 16040452239))) (node (node (lf 1677795333) (lf 2105535) (lf 9003074085041039229092) (lf 3293533)) (node (lf 118209782145159) (lf 14832771277) (lf 7584210991) (lf 9664552976)) (node (lf 100617059360903) (lf 14698569875) (lf 16577650871) (lf 16912449603)) (node (lf 11879653521) (lf 12839492372788973043788) (lf 3522841) (lf 11879653521))) (node (node (lf 87420906365063) (lf 6778691653) (lf 9076843046387410583718) (lf 3506533)) (node (lf 102815008776339) (lf 7449731087) (lf 13577312605488510795824) (lf 1491102)) (node (lf 1417379) (lf 52232641372183) (lf 68726792364093) (lf 126459138850916)) (node (lf 1387137825643986964) (lf 16980353229) (lf 3244331) (lf 1387137825643986964)))) (node (node (node (lf 13221568645) (lf 12685107355) (lf 53332689952801) (lf 3227973)) (node (lf 12013707411) (lf 963883583311200390) (lf 1941613) (lf 3539313)) (node (lf 158336117121040) (lf 5436448785) (lf 2007251) (lf 117659019165736)) (node (lf 4228259887) (lf 136904298930389) (lf 17249050873) (lf 4228259887))) (node (node (lf 11208302727) (lf 16980091061) (lf 6913040483) (lf 3424597)) (node (lf 14295670933) (lf 1695939) (lf 139104396091565) (lf 3359103)) (node (lf 125905692565637) (lf 1080987069898653840) (lf 16712114357) (lf 1491051)) (node (lf 62125695672361) (lf 14967070875) (lf 3326211) (lf 62125695672361))) (node (node (lf 2751668233) (lf 140750240579760) (lf 9003074085041038983332) (lf 3408225)) (node (lf 18143619768329) (lf 13758931085) (lf 132507192058063) (lf 10939990040)) (node (lf 6715398561535624495238) (lf 1531274456545771540) (lf 9445854497302812360920) (lf 16644735060)) (node (lf 3959857203) (lf 139103053766869) (lf 3277089) (lf 3959857203))) (node (node (lf 96217938911367) (lf 125908377247941) (lf 136904835916005) (lf 3424615)) (node (lf 12684845205) (lf 16040730831) (lf 132507192107185) (lf 15302115428)) (node (lf 1532067) (lf 1540282755446259734) (lf 14020088513050138345532) (lf 131956831289446)) (node (lf 9002857884217955877012) (lf 6510338127) (lf 3178801) (lf 9002857884217955877012))))) (node (node (node (node (lf 1335429) (lf 1499305) (lf 123710025195679) (lf 3506485)) (node (lf 1187857) (lf 1630279) (lf 136905372803241) (lf 3342701)) (node (lf 120958896783508) (lf 16040845519) (lf 9445818464106941382832) (lf 1490979)) (node (lf 4094009381) (lf 9076798002144061571270) (lf 9445872513900345000124) (lf 16644964464))) (node (node (lf 13221666949) (lf 1548349) (lf 1585320401457250336) (lf 3490121)) (node (lf 7748434236364146507923) (lf 1477224662940811272) (lf 68727060930605) (lf 3252619)) (node (lf 1466531) (lf 62128917192721) (lf 2023603) (lf 125356405981236)) (node (lf 11879702671) (lf 1117012018962530456) (lf 17249018097) (lf 11879702671))) (node (node (lf 13355901063) (lf 12819325087) (lf 1603340847750594596) (lf 3408215)) (node (lf 1252047976952643590) (lf 5436448837) (lf 9298240007368015970476) (lf 3506559)) (node (lf 1368103) (lf 6107619411) (lf 16443547829) (lf 15033983072)) (node (lf 11879702673) (lf 53332555817045) (lf 3547567) (lf 11879702673))) (node (node (lf 756688309946753156) (lf 1614019) (lf 1612349146650951718) (lf 3539297)) (node (lf 14563877013) (lf 5436465223) (lf 1076488969238724782) (lf 125354526933016)) (node (lf 1333091880732508168) (lf 9003002018649834406084) (lf 1007707) (lf 16644751446)) (node (lf 6863008549520194945170) (lf 15101305045) (lf 3408169) (lf 6863008549520194945170)))) (node (node (node (lf 1335443) (lf 16711590057) (lf 122610245099679) (lf 3211583)) (node (lf 7674638247921714299016) (lf 5839052807) (lf 893035) (lf 3285391)) (node (lf 855771350710796430) (lf 1712209) (lf 1007667) (lf 15302156388)) (node (lf 12684992677) (lf 9076798002144061472918) (lf 210014909087838) (lf 12684992677))) (node (node (lf 1543577607) (lf 1423205656064114732) (lf 9445746397716005191888) (lf 3244363)) (node (lf 46732801155093) (lf 647245) (lf 110016382146554406048989228) (lf 3375485)) (node (lf 55528357437477) (lf 132506252353741) (lf 1859795) (lf 1491011)) (node (lf 16040452263) (lf 6376104027) (lf 3162371) (lf 16040452263))) (node (node (lf 22541666164743) (lf 105015911309471) (lf 130307766132901) (lf 3539287)) (node (lf 100615985488007) (lf 7315497029) (lf 62129856897103) (lf 116557896908816)) (node (lf 10847144907794593103878) (lf 14295916691) (lf 16712130743) (lf 16107044931)) (node (lf 11879686289) (lf 68725987057741) (lf 3408153) (lf 11879686289))) (node (node (lf 13758472325) (lf 5704884293) (lf 9076870068535266394310) (lf 3391845)) (node (lf 14698143899) (lf 7449731143) (lf 62129722499121) (lf 16644243480)) (node (lf 8560081976655523119240) (lf 9003002017000365523092) (lf 16846119099) (lf 131956428636256)) (node (lf 33538661720085) (lf 139103053717709) (lf 3522857) (lf 33538661720085)))) (node (node (node (lf 4630814725) (lf 1531963) (lf 1843297) (lf 3350935)) (node (lf 1204243) (lf 127008023109831) (lf 1941739) (lf 3441009)) (node (lf 999903581552427150) (lf 62128917192783) (lf 1666398938913718322) (lf 98967321215016)) (node (lf 15906218125) (lf 136904298930391) (lf 1720442135247568958) (lf 15906218125))) (node (node (lf 4765048839) (lf 1548461) (lf 1153045214564909264) (lf 3359055)) (node (lf 14295441557) (lf 1695949) (lf 132507057823949) (lf 3473789)) (node (lf 55528894275589) (lf 1080987069898670284) (lf 16980582645) (lf 15033876576)) (node (lf 8781505959783715618958) (lf 14967087323) (lf 3252619) (lf 8781505959783715618958))) (node (node (lf 22541666230281) (lf 1548465) (lf 8707908163813707907236) (lf 3211615)) (node (lf 1253401) (lf 15906513101) (lf 7449927759) (lf 16644177936)) (node (lf 127005875364007) (lf 8043744303020015894674) (lf 16712130777) (lf 126458065109076)) (node (lf 16174686377) (lf 123709890978005) (lf 3195163) (lf 16174686377))) (node (node (lf 96216999387271) (lf 5704818693) (lf 9076870068535266164902) (lf 3539301)) (node (lf 120409073901723) (lf 100949364644900102929432590) (lf 1657386792661942320) (lf 1294403)) (node (lf 1532077) (lf 1540282755446358086) (lf 1711436586065690716) (lf 15772450916)) (node (lf 1387141674136010772) (lf 1826911) (lf 3260715) (lf 1387141674136010772)))) (node (node (node (lf 10000375941) (lf 12819325083) (lf 53332555735073) (lf 3375433)) (node (lf 10403111059) (lf 1035941177349128326) (lf 68727060930661) (lf 3359091)) (node (lf 319523) (lf 62128917192781) (lf 2007219) (lf 123156577386536)) (node (lf 7449485359) (lf 123709622493337) (lf 141304224686305) (lf 7449485359))) (node (node (lf 13355786375) (lf 16980091053) (lf 106993846205060452603936802) (lf 3473749)) (node (lf 7822230218758660702340) (lf 1794255) (lf 139104127590605) (lf 3383707)) (node (lf 125906229436549) (lf 1728595) (lf 16980549861) (lf 1925302)) (node (lf 62125695639569) (lf 14698569883) (lf 3350935) (lf 62125695639569))) (node (node (lf 92918464454791) (lf 565315) (lf 1892455) (lf 3440993)) (node (lf 1261025489527685140) (lf 15906611405) (lf 132507192058031) (lf 12215058456)) (node (lf 8486285992611741450374) (lf 1531270608053633044) (lf 2056315) (lf 138552693194836)) (node (lf 3557187603) (lf 14832853205) (lf 3211559) (lf 3557187603))) (node (node (lf 113810124955783) (lf 117111747289221) (lf 136905372803303) (lf 3457383)) (node (lf 12684845197) (lf 14027448463) (lf 132507057856721) (lf 15436333158)) (node (lf 1053944579064430754) (lf 119311441748167) (lf 141304224768237) (lf 16644882534)) (node (lf 12282388647) (lf 6376087639) (lf 3375413) (lf 12282388647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x162a3c6c28d06ed 0x1aa432f478f87e6 0x1e4e21287918ba2 0xde23cac5610b25) (w 0x14341ad47978682 0x14342c947998aee 0x1e76359866e8f37 0x19141be479f8d2a)) (q (w 0x1e8607185cd0b92 0x16223d1c2dd00e5 0x7ca2c4c58d0a32 0x1afc322458d815e) (w 0x1ac23d3c61f0f4b 0x1eae32e87a98d66 0x12ac1e784250aee 0x115c28d845c8f5b))) (q (q (w 0x11760da808288af 0x1ebe293853108e1 0xa123d8c4cd0b21 0xd9c1b584b5004e) (w 0xd342a0856b0b06 0x42c10e80f88f67 0x1e942e6421d820a 0x9c05980128f6b)) (q (w 0xda23dbc36706d6 0xdaa1b4c3710a3a 0xdc62a085830a56 0x1af23dcc34106b9) (w 0x14941c747bb8d7e 0x1ea434a43898712 0x1ef62788577071f 0x1dca2cbc50b0b2d)))) (q (q (q (w 0x5fa3b9c59d0b52 0x11823dfc247049a 0x1afc31c47c1887a 0x165c23047c38c8a) (w 0x1f16356862c8b2f 0x1af43e3c6bf0cb5 0x145a3e5c4270f93 0x157234fc5c90d3e)) (q (w 0x14ec2ae47cd8a6e 0x1f4635486028f9f 0x1f4e33f869b0c95 0x19743eac6b30c75) (w 0xddc3e386448faf 0x198e33286628f8f 0x18f23ecc5610b1d 0x181c0fa47db8d52))) (q (q (w 0x163a3eec6410b8a 0x1f861bb87df8a1a 0x16423f1c6ab0c15 0x1ab42eb47e58ac2) (w 0x1f9e35f86928baf 0x1d723f4c4b50b11 0x18ca3f5c5370a82 0x5c415a85f90cb2)) (q (w 0x150c29b872c8fdb 0xbc417a87e08fdf 0x150c11a858685e3 0x5c42df85fa846b) (w 0x17ee289844885eb 0x5fa3f0c28706ed 0x13342ca47f18ada 0xfcc2a0836a8fe7))))) (q (q (q (q (w 0xf7c1f882c28feb 0x1fe635986008fef 0x1d4e38a87530025 0x1fee1fa84bb0b11) (w 0x18fa3eec7dd06bd 0x11241af86730d36 0x1ffe24e85888ffb 0xf0a33cc6bf0cf1)) (q (w 0x14541af48018ad6 0x17e62fc81709007 0x13dc3f3c7e70d79 0x160a403c595100b) (w 0x3c41e148098a3e 0x1e6c1bc40f186aa 0x5740bc81e686ab 0x202e0928211041a))) (q (q (w 0x1eda3e8c7d10d69 0x1f442bd47b78fee 0x1acc2f347d183ee 0xef420947f78c02) (w 0xef608b810f0602 0x1914209c3fb06ed 0x14540f9480d8b92 0xad43e2868a901f)) (q (w 0x1aa4324481189b6 0xddc40ac6c31027 0x20663548622902f 0x109c155881b8cbe) (w 0x207e10586de903b 0x16d2410c05b0d95 0x42fa88238d4e 0x11640c984c6904b)))) (q (q (q (w 0x1aa42f4482788a6 0x18ba414c6970bd3 0x208e15a80011046 0x1eae21487ab0af5) (w 0x18e2415c50b088d 0x1acc310480d901a 0xf841e1482d8c76 0x20c607783c2905f)) (q (w 0x1152417c0ef105d 0x8fc0bf4833897e 0x4cc22442338466 0x16f62df85bc906b) (w 0x202c29a83c10ae1 0x45408b809f070a 0x198c210409f8092 0x199432643858d8e))) (q (q (w 0x20de2b085768b7f 0x157241cc56b0a69 0x4cc225483b874a 0x1f1e3e38424907b) (w 0x20fe39c849f0e81 0x1572420c3210851 0x572421c53b072a 0x5720b6c1a502da)) (q (w 0x211610581250422 0x8343b081330e49 0x17b40b2812b08aa 0xc8415586270b8a) (w 0x1c743b284c700ba 0x5cc0d281510a0e 0xa7415b82f9108a 0x51c14382690ec6)))))) (q (q (q (q (q (w 0x15cc235846d0092 0xef437a471d88d2 0x1724322837d0182 0xc8402e82ab0c3e) (w 0xfec38c8417050e 0xbe428387408e4b 0x6ac0d28725053a 0x9a4105815d035a)) (q (w 0x11b438e8049024a 0x1994313471d88d2 0x1c723b1c5ed0ec3 0x171c2ea471d8422) (w 0x1be23b2c0e50bab 0x5e40d681ab013e 0x1d64108820b02ba 0x157438e88430702))) (q (q (w 0x11a402481250a96 0x1cca38ec57308d6 0x1c7429d87598416 0x174155471d903e) (w 0x211e1938426908b 0x1caa424c27506c1 0x212e24e849f0a06 0x1ad2426c27506b5)) (q (w 0x15dc1b0884f8fb6 0x115422c849d04da 0x15ec286835c90a3 0x170c2e286b50c82) (w 0x1ce2301c6030c0e 0x16d400046419092 0x14e442845b58b6e 0x170c31e835c8b6f)))) (q (q (q (w 0x15ec0f986b50a2a 0x14e422948498c06 0xd04406835c90a7 0x6ac0d2825c901b) (w 0x1e4e3c980e490ab 0x89c105885502b9 0xf3402481251092 0x1c7440f80af0422)) (q (w 0xf0405348578ac2 0x4fc29a80130ae2 0x5ec0bc81f903f6 0xf0408c86f283f3) (w 0x1440585350ae2 0x6b40d581f90282 0x5740b9817902f6 0x46629c8573024a))) (q (q (w 0x140c28382d70991 0x1326106872683f3 0x212a405c20d0e2d 0x14440dc8445041a) (w 0x19bc2f6835b02ce 0x189c2e085c50c76 0x202c02e82a90c42 0xf340a384c904ea)) (q (w 0xaec0bb85708993 0xa0c29a87290282 0x46401481ff040a 0x15dc24e845508a6) (w 0x1ac42b981250ac2 0x141a102c3cd06b2 0xa9c26385c5861e 0x115422c826d05b6))))) (q (q (q (q (w 0x4640b9817b034a 0x494143826902ba 0x44a08cc5730092 0x82c08c41a581da) (w 0x8142e0862100ba 0xe941bf83810706 0x132420b83590aba 0x207c1088857050e)) (q (w 0x11a4236846b0e3a 0x202c134854b0092 0x132429c821110ae 0x8442368469050e) (w 0x46642b881f0e3a 0xaa2102c05701c5 0x9d4393437f80ba 0x132617a86908703))) (q (q (w 0x15da337c2750e71 0x171c2f742cf859e 0x127c2d3872a8bdf 0xc84155471d8e4e) (w 0x3b4084472780ba 0x171e2e386089017 0x20fc2e186b50aed 0x18f632085a70c7a)) (q (w 0xa92320c82502e1 0x1ac419085c10c42 0xe042d385770e56 0x18f21c0c3cd0e3a) (w 0x15841c080af079a 0x82c40f82870232 0xfdc32f84208703 0x27e311809f0b86)))) (q (q (q (w 0x214c41382df0215 0x50401480250042 0x82c0ae817302f6 0x15642b981250b4e) (w 0x21242db822702d6 0x1bca0b5c561015e 0x5e40d682ab013e 0x1c5c0ae832100ba)) (q (w 0x954108820b0e56 0xe040b587290b4e 0x4942a582870ab2 0x207c23584690092) (w 0x27e1e681190ae6 0x10a20b5c49d0aed 0x180c0f942559036 0xc8415243818a1e))) (q (q (w 0x16de2fa81708ab3 0x17d62bb884f06b9 0xad2301c50f0a2a 0x83404f462f8c5e) (w 0x18f634d8698813f 0x8d40fec52d03f9 0x180435985ce8d33 0x1c5e3ce86208de7)) (q (w 0x180431d880303e9 0x7d231dc6210b82 0x1a6c312471d815e 0x79a394c5d30c4b) (w 0x20b41af40a38146 0x57411d8854904b 0x124092859d0416 0x1e44214484b8422))))))) (q (q (q (q (q (q (w 0x130422a485781ca 0x216e2ce855c90b3 0x242ec7d50b9d 0x1d122d7c5b10b5e) (w 0x27c42585b18416 0x17ae34d85ea813f 0x174072484b8ba6 0x21863da837a90bf)) (q (w 0x2032431c3410825 0x1c72432c3cd015e 0x180c35d88678b8e 0x1f8c34446038aee) (w 0xbac27584db045a 0x62410c848f0346 0x15ec2bb87950b1e 0x196c35786c30842))) (q (q (w 0x191432485c90b86 0xa1c2b083fb0826 0x21941a083cd08be 0x82c39a422d850e) (w 0x207c04f822d0b87 0x183c121422d8b62 0x1f8e2ce822c8d13 0x8922e8c6a90ba1)) (q (w 0xfec3e3486983c2 0x5b6092816c8f8f 0x8b429b87e31075 0x105c2a58359013e) (w 0x9a414e409f88d2 0x39437981f4845b 0x141c17c829c8de7 0x1cd23f1c74104d2)))) (q (q (q (w 0x15741ca87e30e4a 0x6b40d587330a6e 0x844105816d02ba 0x11a402481250a96) (w 0x6ae04f881f08da 0x1e6c06082410779 0x1af4209837d0dea 0x109c32d85c90c8a)) (q (w 0xa1c39a87410642 0x16740d54725882e 0x1f8e14084588357 0x392435c05d01c5) (w 0x4cc0b2486d815a 0x27e04f875890df 0x8440ae817b0f6d 0x14ec024812504d2))) (q (q (w 0x27c14b834b072a 0x1ede024822c82f7 0x1562438c0eb020d 0xa1c15b882704da) (w 0xa7430f84e90e7e 0x11ac234804904d2 0x27e04f853b0356 0x9041de83050539)) (q (w 0xdf43ca86f50182 0xa1c13486450d7a 0xa7639a83fb082e 0x1b340dc804d0125) (w 0xc8408d84f90556 0x1edc18282f90e4a 0x187c349809f107e 0x124274829d0b92))))) (q (q (q (q (w 0xa1c40f81ab0e8a 0x27e0bd873507f6 0x27c0bdc5a70e81 0xa760358090813f) (w 0x7cc235c50f0af5 0x15662e086010d62 0x27a2e0c72901c5 0x74c048409f8416)) (q (w 0x1726140836883a7 0x14d2300c05d10dd 0x1f1a358c34f03c6 0x29a35ec3c9068e) (w 0x16c2392c0b301d6 0x27e0d5809f0232 0x27a08cc7650ccd 0x1664283409f8426))) (q (q (w 0x1ca607781068357 0x13223b2c49f0aed 0x68c28b84db0242 0x13ac11481ed05d6) (w 0x163c3ca848f0312 0x1a942bb857b0842 0x1994357865b0d86 0x192432686bf0d52)) (q (w 0xd04431880d0c8a 0xe2a0c4c3cd0ac2 0x88429a41ed8696 0xfec0c442238446) (w 0x129c11585788313 0xad43e286568993 0x19160d6808289d7 0x1926118823702fd)))) (q (q (q (w 0x19362c787e709e5 0xda232bc4d50376 0x20a40b346a584da 0x1f161a5836c8f6f) (w 0x7d43e3c513088d 0x1aa43048671101b 0x182635d86b50c32 0x59a30cc2970749)) (q (w 0x1444230483f80ba 0xc94155486386f6 0x21d6266858e90e7 0x11d2402c8050b1d) (w 0x21de2a5847d0882 0xab243cc6210559 0x10141c3487b905a 0x3343a9487d86a2))) (q (q (w 0x2206285857690ff 0x1f0c1ae4883888a 0x199434047c38f2e 0xc0c27246278c4e) (w 0x199638b82a88607 0x1fb2442c1910215 0xaa2443c4d709b2 0x1aa434b47a78f4e)) (q (w 0x222e26684609113 0x1182446c4cd09e5 0x1aa4338488f8a16 0x20162b088048ce3) (w 0x10da33fc69b0cfd 0x10ca448c3290812 0x11e2449c40507b6 0x1a6c3394895850e)))))) (q (q (q (q (q (w 0x188e44486228ce7 0x16c19282ad09f2 0x22261f685868d37 0x7b244bc0ed0449) (w 0x3b408341ed8726 0x226e25a85849133 0x22763ad84cd0ead 0x201244fc3f7022d)) (q (w 0xe3c27c48a1899a 0x11e4246438f8aee 0x229600e84589147 0xab2453c26d0559) (w 0xb5c21c48a9864a 0x16f62de80009157 0x116a1c7c561071d 0x16c15648ad831a))) (q (q (w 0x22c61468466915f 0xaaa459c079022d 0x133427b88b58c46 0x209415448b7864a) (w 0x1b2c0df86ec9173 0x1b3c0df875a8d97 0xf4020808a9177 0x19f6354867c917b)) (q (w 0x11ba354c3f70865 0xd043e148bf8882 0x2306294845a8f87 0x6440a248c38b06) (w 0xc2c22e41458042 0x1e8e01187a288bb 0x512322c0410c89 0x49c0f341458246)))) (q (q (q (w 0x126e24d857083cf 0x138a273c49909cd 0x9a414f44e38932 0xd5e1358356853f) (w 0xa12141c2670505 0x4940ae428584ce 0x57e092815e82bb 0x1312272c49909c9)) (q (w 0x125c26344c5892e 0x5060918140892f 0x210a091c1230285 0x88405141438a9a) (w 0x88624c83028147 0x12c2181c48f0965 0x123c2574499891e 0x47e08f814e895f))) (q (q (w 0x136a0a7c25f04f5 0x124c21f427b8922 0x124e29f8832887f 0x1f8a258c53f10b1) (w 0x14fc46144b38a8a 0x136e16087b2898f 0x1a6a178c40105e1 0x12444434571837e)) (q (w 0x16ee2dd80008d37 0x22d9c5b30001 0x17c40b840018b72 0x17c62f981708b73) (w 0xad20b8c5f702e1 0x18b415a45f38c56 0x18ae31882b48bef 0xad2316c6330569))))) (q (q (q (q (w 0x18dc17b42b58c6a 0xed632883b485ef 0x10fa318c669087d 0x1a8428b443f8cd6) (w 0x145e35185168c67 0xed217bc6bf05ed 0x1acc31943b58d7e 0x16e635585b88c67)) (q (w 0x16ca2f9c6ab0be5 0x1ab42f845b38d5a 0x17de35685f68be3 0x18722f0c6a70bc1) (w 0x1a9c318461d8d4e 0x634780008c63 0x18aa0b8c68f02e1 0x196432a462b8d1e))) (q (q (w 0x16ee32c85ba8c6b 0x1852316c6590c59 0x185c30646158c2e 0xaf615e80128c1b) (w 0x4a135c26b0025 0x9a4009426784ce 0xae615c801284d3 0x4a160c2c10025)) (q (w 0x1cc400946178e96 0x194637080128c6f 0xb0a009c7470025 0x1c2c16140118022) (w 0x2600482c28cab 0x1952006c00d0585 0x49c05142c38e22 0x10fe090843e8147)))) (q (q (q (w 0x185a090c1210c61 0x1c2431b46178e1e 0x18de36e86508c63 0x136a009c70d0025) (w 0x4cc40644db8576 0x4cc2fd81f08ca3 0x77c0ee86408cab 0x7dc0f981310cb3)) (q (w 0x1fe43ce86548cd3 0x3400887528cab 0x7c2335c7850012 0x1ad42e386710f8e) (w 0x4cc24f85790d76 0x13140ca85868d1f 0xda416d852b0d43 0xf941b8854106d6))) (q (q (w 0xd2414785b486e3 0x160a351c37906fa 0x20a427c46a18d42 0x15c19381690d4f) (w 0x19cc22346ab837e 0x7c428586ad8c0a 0x1ace24f81330d1e 0x1aca35fc26d06dd)) (q (w 0x89c347c68f0a1e 0x1ea444084468d67 0xd0c41146dd8f3a 0xc8415646e1868a) (w 0x39442e83608e17 0x95612a82ac8e1b 0x1fe43ea880303e5 0x161c0c687f08e1f)))))))) (q (q (q (q (q (q (q (w 0xe0442447118b12 0x52c0a686408703 0x73c0e3817e8c83 0xc5c18f82b48e63) (w 0xc7e295838c862f 0x15ac2078351105d 0x1d2e2ea869c8e8f 0x1ece1a980cb014d)) (q (w 0x1c543c287310dad 0x1cfc38487308f8f 0x42e547e38d9a 0x80c3a14001818e) (w 0x18b43428302818f 0x172e26584f68607 0x45a3f8c07b0121 0x194c1ea480380ea))) (q (q (w 0x1740b443d58be6 0x1044207866a901b 0x20be21e888a9047 0x22a419c74b09e9) (w 0x127c222484380d6 0x97c13287490eaa 0xb7401182848e93 0x15da424c36f0eab)) (q (w 0x15942bd4859892a 0x20de24f883690bb 0x220606580d10ea5 0x164243fc0d510fd) (w 0x392443c19d033e 0x16e42fe488b8152 0x61424c41c38386 0x216624788588933)))) (q (q (q (w 0xb1e25582c71105 0x161a255c43d0889 0xbd434348838a5a 0x163a24cc48f0932) (w 0x1a6224ac4950922 0xd2c1b745438a86 0x12b40c185788d0f 0x230e18882aa8d33)) (q (w 0x12b6256882b0d31 0x185a415c3190569 0x185e0048011001a 0x5a2462c26d0d0d) (w 0x232607288c79096 0xe22462c0a91189 0x34c10048cb8182 0xa1c1fb8388919b))) (q (q (w 0x76c36648cf8182 0x1a3413d48d18e82 0x234e1fe85928d1b 0x1b6246ac5690b21) (w 0x51c10046d987e6 0x1a1425748d78182 0x1a4413d46858c5a 0x137c0ab847091b3)) (q (w 0x237640d82ac91b7 0x235c0b248df884e 0x155443f838a91af 0x5360a6846490ff) (w 0x9b42ea888b0d0d 0x222e21388df0cce 0x162a470c2cd07a9 0x208c1c448e38ada))))) (q (q (q (q (w 0x142c2be48e59102 0x6140c08183088e 0x9720c1c7a90f3a 0xb14335457d8392) (w 0x23a60ed825c91cf 0x163a475c185088d 0x137433548ed8996 0x23c6034809091df)) (q (w 0xdac1b682d90509 0x1ec196808c91e7 0x23de004828491eb 0x23e61fe83f90c5d) (w 0x23ee1a5839506d5 0x5fa425c84b01c5 0x109a47ec1d10392 0x1d1247fc0e50f22))) (q (q (w 0x8340634901879a 0x237646e84209207 0x5722b1c5630aed 0x241623a846f035e) (w 0x9aa05ac0b506d9 0x1f242c7490786a6 0x1b40854909884a 0x72c03c80909217)) (q (w 0x243603a808a8397 0xe1a487c2fd09c9 0xb6c1424911850e 0xbac17384609227) (w 0x98412f82a485d7 0x46c1918426922b 0x13342b087bc922f 0x4440d880829233)))) (q (q (q (w 0x158432641b18226 0x14ec1b6464d899a 0x24762cf85829237 0x22da48fc4b50b05) (w 0xa3440e48b7851a 0x6bc236815e9243 0x1e4087446d8092 0x133c14584609247)) (q (w 0x11bc04f8470924b 0x249e2208454813f 0x24a623e844110a5 0xdf2495c34b0719) (w 0x110404f492d851a 0xd72497c54b08fa 0x3142de4931815e 0x18bc15a86a30186))) (q (q (w 0xa2417882f69267 0xbc63dd87a509a6 0xdf417bc7d308c1 0x1f9e3f384f08fa7) (w 0xd9a49ac4cd10ea 0x9d43fe493784da 0x16445b4939887a 0x24f602c88a89277)) (q (w 0x218e3d2867910c5 0x162249fc61f0555 0x2064361494187ca 0x251621e84469287) (w 0xd72086c10d0209 0x10ca1d9c3af0766 0x9c1b549478b52 0x252e29d894986ce)))))) (q (q (q (q (q (w 0x167c4a6c3350869 0x10dc17f8116929f 0x254e2a8838c92a3 0xdba4aac23b0b11) (w 0x15043c7445188a2 0x255e19584368f1f 0xe324acc5c70ced 0xe2a4adc38b0602)) (q (w 0x15724aec54d072a 0x1d8448a495f8a96 0x157248ac4610d02 0x257a4b0c54b08fe) (w 0x11c1c5495f88fa 0xd2c1ca8963870e 0x3441c849658a9a 0xe5c2d2855c92cf))) (q (q (w 0x12d422a49698a9a 0x25b6022838c92d7 0x1e7e222879f09e1 0x38a4b7c4c30281) (w 0x984209497180b2 0x46c423497384c6 0x25de14c839092eb 0x258a48fc53f123d)) (q (w 0x16224bcc5210a56 0x168c219497b9156 0x25fe1a7836a92fb 0x20024c0c197092d) (w 0x14fc44d4801880a 0xd9c29585829307 0x26162a082d305ae 0x24521e1c3db0785)))) (q (q (q (w 0x1d34266826504c2 0x245603680948e9b 0x169c0a149878666 0x262e0b0848a9313) (w 0x10d24c6c3510715 0x167c3f4498f861e 0x264e2aa82009323 0x26561f2854106cd)) (q (w 0x47a20ac2bb0829 0xa6c48349978bc2 0x241e2a883890716 0x8b24ccc1a909c9) (w 0x266e23884730aa2 0x5023e7c39d0f9d 0x214c0c7899d8052 0x1fa42c1852908aa))) (q (q (w 0x16224cfc599096a 0x238a4d0c23b0b42 0x18da471c17f0466 0x1bac004800d0022) (w 0xf641a888008c6f 0x196632c81f28dd7 0xe42400c22b0af5 0x20e04182970612)) (q (w 0x146c294823b0b09 0x268e24e84468b0b 0x3923efc7df06f1 0xb6c14149a580ae) (w 0x15841fd858e934f 0x26ae1e687b89353 0x266a4d6c3231039 0x1c4a4cdc47305f2))))) (q (q (q (q (w 0x1ffa383c7070416 0x65c2624713844e 0xfec21047ff85c2 0x26c61f98586935f) (w 0x10e24d9c52b06dd 0xf341c049b585f6 0x142417e84e6936f 0xa414142fd8a06)) (q (w 0x115422983f51373 0x260c294853f0b12 0x25ee1f4897a9377 0x1d523fdc23b0ff5) (w 0xdac08583690a8a 0x10fe132843e8eab 0x2602090c2650241 0x14ec47d426585c2))) (q (q (w 0x25761a5895c91f7 0x27a3fdc5a10ff5 0xb544c2409f8a96 0x136e1ee84da9303) (w 0x267a181c48f0605 0x154404149858a72 0x6060c084ac8107 0x19a178c40105e1)) (q (w 0xcea032c0650006 0x11da033c33d056e 0x261219dc4730a46 0xb24163433d8906) (w 0xbc618982f0858f 0x11ce16c82dd0211 0x114223bc43d1069 0x161c2c485430a56)))) (q (q (q (w 0x114605e823d07e6 0x14ac1b780291225 0x8f411a85430b12 0x8f62a083f3017a) (w 0x42a256c05d1041 0x150e2c485238ffe 0xd6a410c13703e9 0x12d44dd498590f6)) (q (w 0x132c2e2499f8b32 0xb6616c89b88b8b 0xa341a480c306f5 0x7d44ac84489377) (w 0x26fe1d38432937b 0x10f4230c28d08c1 0x185e3bb86169383 0x19723bbc0c306f1))) (q (q (w 0x270e24f88410dba 0x11124e2c28d06f5 0x128628882710942 0x10d24dac9b50865) (w 0x19424e3c32f07d6 0x272e2e389c98f3a 0x241a4e6c7cb10e9 0x3c002840b0196)) (q (w 0x159c1ff858e939f 0xffc20087ec93a3 0x7742c649d38e0e 0xcc419580088b1b) (w 0x146c297836e93ab 0x15342cc87cc93af 0x1a6e383869a8f9b 0x1902334c7070cd1))))))) (q (q (q (q (q (q (w 0x1c1c2d746418e0e 0x16ce38385b28b5f 0x16f2370c7070dc1 0x1c1c2da45bd8e0e) (w 0x16ee38385ba8b6b 0xbd22fcc7070bf1 0x1c1c2db42f58e0e 0x16e638385b88b6f)) (q (w 0x5c22f8c7070be1 0x1c1c35141718e0e 0x638380008d47 0x70a3f6c7070fd9) (w 0x1c1c24c41c38e0e 0x24ce38389328933 0x17e232cc7070cb1 0xa4423247078b76))) (q (q (w 0x276619084f688cb 0x44004800d0025 0x16f415a476d8eda 0x277609981f493b7) (w 0x42a404c52d1011 0x11124efc197032a 0x194c1e946658cca 0x63412e45f38be6)) (q (w 0x9bc4ed4195832a 0x14a429882248ca7 0x22560a3889493c3 0x5a24f1c82902d1) (w 0xa6c4b349e58266 0x279e116847892cf 0x3823d8c5610f61 0x175407049e9815e)))) (q (q (q (w 0x27b625387ec93d7 0x1cfe3c2820b0e7d 0x114a3c2c05d114d 0x18ca453c455133a) (w 0x10c08b46338692 0x15041a58948933b 0x1e6c3c649ef87ca 0x41a4f8c7a50f76)) (q (w 0x190200fc109003e 0x23e24f9c1dd03be 0x1244b648f98b6a 0x27d617a869092db) (w 0x219a4fbc4d10fd9 0x109448486670a1e 0x178e2dd85e2884b 0x118a4fcc12b03ed))) (q (q (w 0x1e7433e894502c6 0x20be146882e928b 0x19f43c6851108c1 0xfec4d486c31026) (w 0x27f60df880493f7 0x21324ffc321135d 0x21d2427c577109e 0x19f42304817902e)) (q (w 0x21d440b86c30a22 0x7c2500c28d099a 0x4644204a038266 0x281611383808233) (w 0xd7a503c043053d 0x940a04a0984ea 0x283612c810a9417 0x7c2507c0ab13b5))))) (q (q (q (q (w 0x135c2c74a1183ba 0x9d43874a1387fa 0x604383470f815e 0xd1c1ff83768e0f) (w 0x16e43414a15851a 0x78c06487248d07 0xb3421441e3869e 0x20fa392c319055a)) (q (w 0x134c27b4a178342 0x1741564a1985d2 0x163610c858c9437 0x287606180c50b79) (w 0x15962b282290af1 0x13542db4a1f8fda 0x288e2b088749443 0x289627b818509e1))) (q (q (w 0x25524dfc3c5137d 0x1722513c5a307da 0x8c08545c98176 0x28ae28584629453) (w 0x8ba516c4cd10ea 0x118a305c5b90c16 0xa0a517c1a10346 0x3140704a31803a)) (q (w 0x66c08f4a33809e 0x5a208fc16502d2 0xdc0b24a3580ae 0x28e62af858e946f) (w 0xa8e1bd82a301c1 0x16f251dc0ed021d 0x97251ec2b5051e 0x21541004a3f8476)))) (q (q (q (w 0x161c12e85210e22 0x290639f853f0b46 0x16da30ac6150485 0x159c15a4997932e) (w 0x16542c982ef0acf 0x290429f88828b2b 0x290603a804a9107 0x290e2b482190b25)) (q (w 0x29160de81bb0b6d 0x291e1e883cb0c5d 0x15da508c2291421 0x27e4263450f8a1e) (w 0x12d44c8859f044e 0x28de0188a3693f3 0xdec019802f02c9 0x11ec229402f946e))) (q (q (w 0x29262608140946f 0x5fa51bc441146d 0x1cfc3df417f8e7e 0x7e639f81f88f7f) (w 0x209a119c73f0465 0x1cfc32448278e7e 0x2639f80088c93 0x1cc2388c73f0e21)) (q (w 0x1cfc00647318e7e 0x4639f8010801b 0x23f247bc73f11ed 0x1cfc47148fd8e7e) (w 0x1cfe39f89d491c7 0x18c24eac2c90549 0x1b7a525c0090022 0x293e3918a4d815e)))))) (q (q (q (q (q (w 0x1cae37680af0e55 0x41c03580ed02fd 0x5fa528c2330216 0x1622529c251049e) (w 0x345254a55831e 0x295e122817e9497 0x295a52cc4d109ed 0x9dc3294a578492)) (q (w 0x296e06180c50ca7 0x10d252ec4d50b21 0x5fa52fc59f0652 0x13ca0d2ca53034a) (w 0x1e9c1bb4a6189aa 0x100432947a7851a 0x23f412e4a6387fe 0x33c064875294cb))) (q (q (w 0x299e11084708193 0x29a61fd83cd0f85 0x1b5a535c59b1111 0x137c238405980b2) (w 0x29be1ed866a94db 0xcae19583310cd5 0x24fa538c40d0cd5 0x223a49fc2f10512)) (q (w 0x13040bf488f899a 0x1a84455858294e7 0x21363eb884c9157 0x23b253ac7d713fd) (w 0x221c5304a7787f6 0x27ae4f5864e94c3 0x116422a8027134d 0x269e25289ec804f)))) (q (q (q (w 0x27b61ed83eb0021 0x19aa53cc1b91275 0xa0c4134a7b81de 0x29fe31282aa94fb) (w 0xad2537c3eb14dd 0x6e44024a81943a 0xf441e587ec9507 0x2a1e1038742950b)) (q (w 0x2a1a257c683095d 0x142c17b46838422 0xbde500828d0f1a 0x2a1e08d83270851) (w 0x802544c32f0505 0x1f5c2104a8b84a2 0xcbc21c47d786ba 0x2a3e0778104951b))) (q (q (w 0x13c2548c8250e15 0xfec3b846238c46 0x29ec0894a938b46 0xc6c02a8a8094f7) (w 0x18fc31282a50552 0x30c1a0865306be 0x2a061ec866a854b 0x61e10c81870c15)) (q (w 0xa9606283750549 0x27e217bc4cd05ed 0xd74136866f078a 0x2a563fc87d506be) (w 0x29aa476c8ed013d 0x9d43ee4a978476 0xbe421a4a998266 0x4cc49c4a9b8602))))) (q (q (q (q (w 0x213642684209273 0x2a7639d847d0e71 0xd7254fc26d1309 0x1d0253ac34114ea) (w 0x153c11d87391136 0x1d0244dc5370a42 0x1cda550c7390906 0x14dc290854f152e)) (q (w 0x2a8e109881e952f 0x161a102c11b0409 0x16fc1e286c71472 0x10823e1c7970f86) (w 0x19740b4865109de 0x1f542f785c70ce6 0xd7406e86430c7e 0x37609980af084a))) (q (q (w 0x163c36489cb0d81 0x161c2c4855f093a 0xd043e180dd078a 0x2a4206ec0af07f6) (w 0x1c64337874100ba 0x11fc3918341015e 0x1574106820b08fa 0x14dc1b98359074a)) (q (w 0x167455180d70422 0x46c4d24425882e 0x46c42387910f87 0x15a430a8316908f) (w 0x1fcc4e884210296 0x1eec32e8a2d10ea 0xd7431c87d50cf2 0xc5e26683fb0682)))) (q (q (q (w 0x13043f187bf04b9 0xf142c385890ada 0x37439c8847062e 0x8ec384872f099a) (w 0x3761fd80af0dea 0x14dc1b983591075 0xc5e20b859d01ae 0x37418b89391541)) (q (w 0x8441a0873b0e32 0x2a8c2ce8425015e 0x1c8a18bc20b0a6e 0x15a61058425841a) (w 0x144c3fe4317862e 0x4cc3f9ca990fc7 0x2bc1a087390cde 0x11541f489b88cdf))) (q (q (w 0x110425a833d1252 0xdcc1ac83a50cde 0x11fc0f480d70a6e 0x14dc23f855d0e32) (w 0x27ac3cb433d8b3a 0xa1c0a388769077 0x1e942f5837702ca 0x291249cc5ff0c0a)) (q (w 0x178608f81690bc2 0x29144d2c4cb09e9 0x16242da846f093a 0xf1413b82870542) (w 0x1a743dc835f06ee 0x17942f787d50f4a 0x77411385e10bce 0xd0449c871d03ee))))))))) (q (q (q (q (q (q (q (q (w 0x30c062844108be 0x24e6057805d1076 0x24143f0c7a50fc1 0xa0c1af80030c72) (w 0x4ac22c849304da 0x19bc22087411272 0x1cbc057834106b2 0x124e2ce8537067a)) (q (w 0x21dc23781af121d 0xdec1e28287086a 0x17343ea87a50f72 0x2bc1a080e10b9e) (w 0x1d0402e82a50882 0x10041ff866f074a 0xd642ae849307ee 0x167406b853706e6))) (q (q (w 0xa9619e872f015e 0x1c64152847d0cdd 0x4cc13a87f2854b 0xa9610582a4867b) (w 0x5a438e81dd1489 0x11621bdc5ef0b8e 0x133409584610876 0x19fc2da874106f6)) (q (w 0x9dc06280c3152a 0x193c323864b04da 0xd041bb87a71076 0x174146872f015e) (w 0x124e4f589c4874b 0x119c2cb858d0c81 0x19fc36384cd025a 0x16fc55085c706f6)))) (q (q (q (w 0xddc1d2864f0c96 0x9dc2da87390a6e 0x30c062828d1172 0x2bc397805d0926) (w 0x30c45c8a630682 0xa3402e8493018a 0xd0439b833d0e76 0x1c6439782a5015e)) (q (w 0xdee46380e0854b 0xa921d2c25f0ca5 0x215453642a58416 0x82c15284248927) (w 0xa965518211062e 0x226a06ec0dd0e81 0x1c6406e84e9067a 0x14dc1a080af0e76))) (q (q (w 0x152c2ce8aa30422 0x109206ec2a50a9e 0x37606e82a50a9e 0x37606e8a970549) (w 0xa9611d853714d5 0x18fc2e386730ca1 0x82c39143178c86 0x7dc3898650884b)) (q (w 0x374105873c8a9f 0x163644b817e81bb 0x23f22cbc18f0281 0x5fa328c25d112e) (w 0x6d41de465380fa 0x19be11d8888877b 0x1d0a172c2e50cd5 0x374377867f8412))))) (q (q (q (q (w 0x114c52484588e27 0x11423a47238a7e 0x1e9e119825c808b 0x1c823f9c53f12d5) (w 0x3b438248558d06 0x23f42b681e1044a 0x21a2112c71504a6 0x1c143e380ed0ada)) (q (w 0x26fa444c3fb108e 0x55c2c6489787ee 0x11d22c6c5530402 0x7fc3d7817f077a) (w 0x229c2bf858d03c2 0x1de20ffc4410aa6 0x89410a43bd8266 0x1e1a112c0d702c2))) (q (q (w 0x92c12e82251112 0x85439680af0e0a 0x1de2112c0d702c2 0x1efc532457f8a7e) (w 0x222620689508b1b 0x1c544bd8a811105 0x8ec11287711112 0xd641d3883b0182)) (q (w 0x1d0c125877906e6 0x1743828341067a 0x1c4c06b872d015e 0x304151422581ba) (w 0x18e444485d50f4a 0x1ee433589850c86 0xf141ec83e9061e 0xfec3b88433086e)))) (q (q (q (w 0xd641d3834107ee 0x89438280d706e6 0x17438287430496 0x1c4c06e872d015e) (w 0x296a112c0dd10aa 0x17441d8a91127e 0x29d41e383210682 0x1e1c3b880af10aa)) (q (w 0x1e0c3a8872d1526 0x168c2d0871301ba 0x37606e80c7044a 0x5fa112c3e10b0d) (w 0x27c26f84dd0586 0x12f4294856b0ada 0x12f40bf42a38976 0x3bc038866a867b))) (q (q (w 0x3a21e3c1070216 0x62c28440e98bae 0x11521f4c8a708aa 0x267a2ebc8a70316) (w 0x294c08b47138906 0x226e23d89269077 0x22e6294855f11d9 0x231e2f38647005d)) (q (w 0x160a476c56d14e5 0x1ba2493c4bf07ea 0x24e626584cd125e 0x25462c18529114d) (w 0x1622027c04f01c5 0x23b6119858711da 0x1c8a4b5c1571515 0x56c11647238506)))))) (q (q (q (q (q (w 0x2616272847108de 0x12c62608a550961 0x1c2a4cfc73f11e1 0xfb447647638ec6) (w 0x26fe26789f69373 0x25aa4e5c06d05c5 0xefc1ab496b8aa6 0x6d44f340a5814a)) (q (w 0x27ba1abc08100fa 0x14e44af43bf8726 0x11462a3845092bf 0x249a2a3c55311b5) (w 0x98c37048db8a7e 0x6160c2849884c7 0x23b2151c47f0545 0x14fc4dc44998a7e))) (q (q (w 0x23b624789a68dc3 0xd5a493c491137d 0xc4c49f4357835a 0x9861308594927f) (w 0x98211ec4510479 0x15b419e4261892a 0xcf611985870b12 0x22aa228c3ff0749)) (q (w 0x8022cac56b07b2 0x29c24d3c5210a5a 0x22cc0d249b9880e 0x4c40fa48b394a6) (w 0x3f607e810e937f 0x26e23b1c76302d1 0x26e421a49e7865e 0x27be2cc896093d7)))) (q (q (q (w 0x27de1ec84070865 0x110444d818f114d 0x14a428d8586945b 0x1bce09986f28a37) (w 0x4cc3fc879d0a9d 0x28e606283788a9f 0x1f3a4e4c7f91391 0x1c6c38f8a498b36)) (q (w 0x27dc30b471b8e42 0x10e44da86fd1302 0x15ac350471f87ca 0x294e29589368d43) (w 0x11ec25a8a2d1321 0x2cc1a787f494ab 0xcf428d849294b7 0x1d04384823b07e6))) (q (q (w 0x1d642a5859d0416 0x178a249c0dd0fd6 0x1c2c08f80c304f2 0x179c3108a3301c2) (w 0x153c2f1c05d0b9e 0x1cbc39c813307e6 0x124c2ce8a638416 0x109406e875908be)) (q (w 0x7740cd81848927 0x199c0fa886f0e4a 0x1fe44e485eb0c4a 0x23242e785d30baa) (w 0x616099805d01ca 0x20d2464c20b0e81 0x20d6289878f14a6 0x23242ce8a630eb1))))) (q (q (q (q (w 0x124c23f842501ba 0x82c39b449388be 0x152c3ac87cf14a7 0x292a531c5730ee6) (w 0x10e44da89810d42 0x1ccc39b839d07ca 0x3742b987730416 0x1fac2498a6308fe)) (q (w 0x82c38c449381ba 0x243c2eb87f08d43 0x5cc260806b130a 0x12fc52547f18882) (w 0x161c2c484e10ad6 0x1c2411d83f30932 0x298c497859d0416 0x1a84249847d0eb2))) (q (q (w 0x2552249c0dd0fd6 0x124c40f495587e6 0x6162b981848927 0x140c26d827d11dd) (w 0x12d41d484530bae 0x28fa281c44108f6 0x1c1436b824b03b6 0x140c3bc81850236)) (q (w 0x1d743f583730f0e 0x1c84377872d01ba 0xc8447f4185882e 0x1bbc390850380ba) (w 0x1f1a0c2c18507f6 0x8ec2c3825d0ada 0x46c382824b07e6 0x3743ae87eb030a)))) (q (q (q (w 0x127441a41858dde 0x1fe43ce89c903ea 0x1de409983a90bc6 0x1d443f5845f06e6) (w 0xfcc3c384170dde 0x178e11d80dd0eba 0xa04259802506d1 0x56c3f88470906b)) (q (w 0x20d4064875303fe 0x11041f985530e2a 0x11341b341ff94b6 0x269c100858b0a66) (w 0x1724064875302b6 0x178c1d48a5b03fe 0x1c1412583f30476 0x2a4c3c388470dae))) (q (q (w 0xdcc20b81850b42 0x1cb406e875d0fd6 0x1d0c2a987210dde 0x153c3bc41858926) (w 0x9740e3871083ff 0x137c1ab81b68bc7 0x80412e85310466 0x51c0dc87050496)) (q (w 0x38443781690182 0x1742a785cf0bce 0xdcc52a87790266 0x1c8439687150fd6) (w 0x3743ae83e50aa6 0x13bc41e41b98b46 0x181413c8673055a 0x7742ef81f50b66))))))) (q (q (q (q (q (q (w 0x5a42f0811f0186 0x179c3108a3301c2 0x1de40ff81330b9e 0x7fe02e87510f06) (w 0x27ac23c82f90cd5 0x12fc0ab81a90ad6 0x289c24c825d0b0e 0x1fac382824b0476)) (q (w 0x168c1f285530e2a 0x110406e875d0ee2 0xf943a1845f03fe 0x3743ae87710b46) (w 0x6143b881b90f0e 0x1cb437787430e42 0x15f419e41858926 0x7740fa41b98476))) (q (q (w 0x55c0bf41ff8bc2 0x171c2f781fe8927 0x1a405d810a83ff 0x15f603d811689df) (w 0xbec0494673881a 0x161a388c07b022e 0x2ec1b742a38546 0x29fc2e947f184fe)) (q (w 0x616341818491df 0x17ea341c1df03e5 0x4de09b882104f2 0x1a8c1a384a10c5d) (w 0x1e941fd82f106f2 0x17ee0ee81f28943 0x21da410c0b310e1 0x260431b487194ce)))) (q (q (q (w 0x1b6c4fb89b50872 0x12c44a8463787ca 0x138627084788963 0x13fe40484ff0f5d) (w 0xb0c006801104cd 0xdba36dc28104fa 0x2447b801104d6 0x28f23d7c2c3001a)) (q (w 0x202615682ab04e2 0x1f7c35182ef0d19 0xa3c3d0468d86fa 0x4cc08f487780a2) (w 0x1fd61d487f4823f 0x18bc1b7831b0f09 0xde4351833f068e 0x10044c788088d47))) (q (q (w 0x178a3c2c3f707fe 0x42c4ef87a314ae 0x161c295836f0476 0x1d7411d83f312aa) (w 0x3743f587430e2a 0x1fd23d1c1850152 0x1d741b98379067e 0x237a3fac7a501ba)) (q (w 0x36419083a90d4a 0x614054837301b6 0x1dc406e875d07e6 0xea435248df8f0e) (w 0x1fd430f805d0e16 0xfcc103872111be 0x1d7454987710f0e 0x1e8c2d185a10e86))))) (q (q (q (q (w 0x61405480dd06e6 0x13e062804e8d4b 0x1e6a3d1c0c510ed 0x1a343ef83790346) (w 0x21de10886a48feb 0x166c1ce895f06e1 0x177c08f814e91bf 0xb342d785b30c36)) (q (w 0x1c9c38589ff051e 0x196c30f85e500ba 0x186e46f8a528b5f 0xfcc35187170941) (w 0x14dc10587190e72 0xdf4177849512e6 0xfec3ef84cb125e 0x1a3430d87bb0f4a))) (q (q (w 0xde43ef879b0346 0x25cc3dd83fb08be 0x22e2177c61b0f4a 0xfcc08f8587153a) (w 0x17bc10587190476 0x117c19084270cce 0x23241fd859d0a6e 0x36c06c85b30bbe)) (q (w 0x1eec4b982ef018a 0x186c05580ad0f4a 0x16bc38c40db8152 0x117c06e820b0e5e) (w 0x2a430d80db1192 0x268206dc0ab015a 0x47e11d83f30546 0x167406d847f14c6)))) (q (q (q (w 0x614352853701ba 0x1a9406e875910ee 0x1e943dd87f481b7 0x166429b811e8547) (w 0xe744f788de823f 0x109435242ef8a6e 0xd1c1bc40db81b6 0x12a4510437987fe)) (q (w 0x291418d84f909ee 0x36c37744258c5e 0x150c23e88b88943 0x15041f9823b0b0e) (w 0x1b941fd87bb0b3a 0x37405486e305de 0x127449c84f08953 0xf1411d89550a86))) (q (q (w 0x12a432d869313fe 0xbbc37283210b3a 0x1bb405480dd0dc6 0x47c25080db030a) (w 0x1b8c25082ef0dca 0x36c0c280a901ba 0x9ac1338994823f 0x3400480110586)) (q (w 0x10e44da84db065e 0x6162cf839f07ca 0x153c32a80a90d7d 0xbd446c42ef8a82) (w 0x15b425e858c8943 0xfcc254c5870b12 0x1636142899489b7 0x16be0b487f703ed)))))) (q (q (q (q (q (w 0x28b22efc53f1135 0x136a30dc4b508f6 0x14441bb44db8a82 0x136e11d84da86ef) (w 0x812346c7050e2a 0x1a8e19381bf1066 0x14d41b7809d03cd 0x252c48983668d4b)) (q (w 0x26c22c1c5410b06 0x1bd235fc5410476 0x23bc07247178416 0x1f7e0cd81c28f37) (w 0x8ec254820b0e11 0x12a638b854107e6 0x148429285570b05 0x155e2e082aa8a4b))) (q (q (w 0xdbc2c1c26d1079 0x24722e0c52b093a 0x280c29585131346 0x1e741f2854105de) (w 0x17042c342ef8266 0x2a417782271282 0x1e741f285410a9e 0x27042e2884485df)) (q (w 0x17164ac81f68b83 0xca452f83070a09 0x116c505836e8feb 0xbbe3fc82ee8fef) (w 0x4d609a82790891 0xf942a089490b19 0x34133836684f3 0x2e405889810586)))) (q (q (q (w 0xdc421c85950a56 0xf942a0839f1156 0x2c41cf89b48163 0x84c31b40b187ca) (w 0x14ac13c40b9873a 0x8ec4a085870976 0x10e2133c3e50a82 0x22ac29582791302)) (q (w 0x99e1f2854104ce 0x1c7a13cc52b1329 0x14845244371873a 0x161c22682788893) (w 0x9e61f285411282 0x236c00682c304d5 0x265452d85c90a56 0x1122161c3e50db6))) (q (q (w 0xf942a0858704f2 0x6542624279873a 0x280428682f6832b 0x1e3c295884885ef) (w 0x150405b85230216 0x1e3a05bc23b07e6 0x42c291814503fa 0x14c50e40bd817a)) (q (w 0x7f6029886c828b 0x8ec1f985410179 0x163c0d1827a817b 0x115c220848c84f7) (w 0x9b424e812b08b6 0x16c45784f902d2 0x24dc1544449837e 0xaa63c6828d067e))))) (q (q (q (q (w 0x12ee05680ab0b79 0x114a26dc5a109b5 0x163619b82d705a6 0xbda1bfc28d06fd) (w 0x168c058458f87ee 0x165606782008163 0x18de062829506f9 0x218a38fc3490eed)) (q (w 0x28d23bbc0c5052a 0x9144344833837e 0x16560ad85949093 0x1dfc3c38a9305ed) (w 0x1e1a434c59d0b42 0x21b61fd868d05ee 0x1d0443bc3fb05ed 0x21a443684a90416))) (q (q (w 0x12a452987708953 0x21b6105873a8953 0x1cb2254c4a90efe 0x16e42fe489b8ad2) (w 0x61405c86ee8b73 0x14942ae40b98b3e 0x1bbc2cd8185873a 0x150405c84890162)) (q (w 0x99a058c4a907ca 0x167c39080b9873a 0x19ec0e485c08bfb 0x122c177833d0c42) (w 0xf942a087150ef2 0xaa2245c59f051a 0xbbc31086470d52 0xf942a0839d06e2)))) (q (q (q (w 0x17f4245805d0b3e 0x1c6a154c0b10952 0xf9420b87210a4a 0x4d4055878485df) (w 0x1a043ce854f0ec2 0xf9441782f70cf6 0x10f43c1875100ba 0xbbc0c287790f0e)) (q (w 0x21a41f2854101ba 0x12a405882a90912 0x2e62cd80b88163 0x2c625480b10efe) (w 0x12a405880b90e59 0x47a058c869047a 0x1a3411e80b7816e 0x2f405b40b98162))) (q (q (w 0x2de05c85a10162 0x2dc1068213023d 0x14543fe40b78162 0x2e60998275137a) (w 0x22fa05ec0c101c1 0x16ac21a418589ba 0x1cf41058782847b 0xbbe407835c8553)) (q (w 0xba617582e906ed 0xe2c1c68411053d 0x11bc024815c85d7 0xf64219415d88e2) (w 0xdde042808a86e3 0x49e09381290a69 0x4a625e82390b11 0x122e03c87310f4d)))))))) (q (q (q (q (q (q (q (w 0x191422e84ff1325 0x10c14f848b0672 0x92c06981170722 0x155415d82bf01ee) (w 0x295c12e40f786a2 0xdda245c8fd097a 0x2fc00c82490006 0x654262806b0e62)) (q (w 0x14fc24583390a46 0x8ec51380f30b0e 0xaec15f80f701e2 0xe64375856b046a) (w 0x168c21a83710726 0x1ca078c40507b2 0x8ec2a1810b129e 0x1c09380bf0a7e))) (q (q (w 0xaec0788175001e 0x15542b583d9046a 0xdc41c9839906a2 0x1faa078c5a3080a) (w 0x8ec2c3876701ba 0x15ac1ec80f1054a 0x82c3ae40f18b46 0x80c08f80b101ef)) (q (w 0x19ba093c2070163 0x49e2d181270a7e 0x95c36d87f50919 0x16043fb84b10416) (w 0x146410380f10472 0xf942d182030a52 0x29e436b41758a56 0x1e1c52b85e304ba)))) (q (q (q (w 0x264426086ef0efe 0xf940ba858904f2 0x168c101811f0a32 0x81c058812701ee) (w 0x49e10587148163 0xe4c13340b18162 0x5d610587670b46 0x174437819b02d1)) (q (w 0x5d43ae41958266 0xb0a0bac0b10416 0xe4c1df887f0812 0x3c410587670696) (w 0x2c40ba80f70b46 0x3de13a84aa8163 0x5d622a8191114d 0x1d9a11ac6ad13b9))) (q (q (w 0x8e605880dd0416 0x3e6084809b01f1 0x1b8419e8523032e 0x8cc2d183ed144e) (w 0x295c122824b01e2 0x14dc38241978492 0x228a0cbc24b032e 0x13d422c82870996)) (q (w 0x22a4192826d108a 0x1e1c0df8167028e 0x162428d87e9093a 0x7cc38e82270256) (w 0x153c3bc87f900ae 0x18942f585a3015e 0xc944d242338c7a 0x1104335829708f2))))) (q (q (q (q (w 0x131c3bf849d097e 0x4b4098814713e6 0x6fc41981670256 0xd7c13689f90f0e) (w 0x17ac31e82330a2a 0x1f543fc80570ea2 0x168c057854f0ef2 0x8ec441423387da)) (q (w 0x8cc2e980e10182 0x3c42d1854f0ef2 0xfb4057819700ae 0x155410582030e5a) (w 0x2c415482070472 0xbfc32289a68467 0x8ec21a81170b0e 0x38406087050816))) (q (q (w 0x2bc1f682330b9e 0x2c42d182030e5a 0x82c36b819700ae 0x235c07042338472) (w 0x4cc2a785cf0bce 0x1fbc3bc80af07da 0x65c119851f0a7e 0x15c2aa80b10b46)) (q (w 0x2c611c820b0dae 0x10d40cbc40b0e09 0x2c4078832b0b46 0xfb411c820b0e2a) (w 0x1bbc10582070e42 0x49424940b18416 0x2c2078c44108f2 0x3414f40b18412)))) (q (q (q (w 0x8ec4bd412585f2 0x8ce20489568413 0xc7a11cc40506e1 0x11f423742458a42) (w 0x1b0a124c54b0882 0x133432686c1128a 0xa9624f843d1446 0xb0e39a80dd0e65)) (q (w 0x116218fc3250891 0x132c3e9433988fa 0x2e42888a0886e3 0xe6623e887086ef) (w 0x27521dfc4b50bbd 0x13ac20143d9859a 0x11261fb89108807 0x18c217cc2f9053d))) (q (q (w 0x2c003800f024e 0x2e2dc81c0800f 0x1e62007c0af06ed 0x158a093c26f094a) (w 0x82c31841c18792 0xe662a5839886ef 0x10141ebc3d70865 0xd1c1ff8a388917)) (q (w 0x2bc05583d30b76 0x8b21e9c635015a 0x92c10044939536 0x22ca254c55501a6) (w 0xa8422244ab81a6 0x49e1e881268963 0x139225ec9250fd9 0x6be23a846f035e)))))) (q (q (q (q (q (w 0x27a223ac3951235 0xddc33544c580ba 0x1c16082b9057a 0xaf61c983668573) (w 0x1d94287850b0469 0xb0624f81330c12 0x277c22d818f1109 0x62e0c588ac86ef)) (q (w 0x1fb2230c4cd08c1 0x10144b144c794c2 0x13d605585b289d7 0x1fe43d4846b1405) (w 0xc641e7842888d7 0x61614b818489ff 0x143e04a82ff0115 0x11d2291c40f1319))) (q (q (w 0x9423a45258696 0x1b6a23ac34b0052 0x241c1c683b70602 0xe1a180c5510696) (w 0x153e2a8846f060e 0x146028803301c5 0x21ba022c0451209 0x222b1c05d1096)) (q (w 0x2d22c0c3f107be 0xf8c54640b58a92 0x2d61a780b48a93 0x99a1a7c99b0a0d) (w 0x169421742678b46 0x110419c442f8652 0x103c36d43398a72 0x168e1ef836a8b3f)))) (q (q (q (w 0x21aa2bfc5370afd 0x213a213c4270f22 0x1ad433884450a22 0x134c54244458eca) (w 0x16e619981ca8b67 0xd9c4a4891312a9 0x16741ca834b07e6 0x177e18784368b83)) (q (w 0x7b62aa80d303d9 0x139a2fec305140d 0x1f02273c5010392 0x1ad433c86710962) (w 0xab2258c43d0d5e 0x189c233405580aa 0x192412e46098e4e 0x169c241855c8c4f))) (q (q (w 0x139e27385088c6b 0x7e2326c32109e1 0x19be324823709be 0x124a33dc1bd09f1) (w 0x110412484710092 0x5b2124c54b08fa 0x12623784710092 0x14d20b6c3c10935)) (q (w 0x26404e838b0776 0xc040508534813b 0x2741b5836d0772 0x11042a885450696) (w 0x2862a88184813b 0x61636d84b7146d 0xc0606985550721 0xe921b6c0d30225))))) (q (q (q (q (w 0xe1a1dcc2910516 0xeee2a683950696 0x2821e0c2b70829 0x9ec2c940a188f6) (w 0xff4188842084f7 0x11be14d8952882b 0xe2c14383f71039 0x2641344493871a)) (q (w 0x9a61dd896512ba 0x90a07ac0f50f65 0x164c3ec81a31486 0x126e31686130ac2) (w 0x20c22c9c5ab0a91 0xf7c547461387be 0x1a3608d89708c5b 0x202a354c0750121))) (q (q (w 0x71e0e387310c92 0x1ab62a282810d0d 0xe544a5826911f5 0xb7414142698696) (w 0x2b427a46e18046 0xb9e17382e889eb 0x91e39882471475 0x3b41008645021d)) (q (w 0x68c4fa42e983c2 0x27443ca827b1486 0x20e2375c56107fe 0xfbc2c5471b86a2) (w 0x16562a985948e5b 0x1e162a286db08a5 0x1e661a683df06cd 0x1b6c3c2896f0671)))) (q (q (q (w 0xefa3c2c47d0882 0xb6625a8a3705b2 0xefe3ca81a30fb1 0x2523d3c0ed0229) (w 0x14dc4f747b3838e 0x7b620581ec8fa7 0x9e207ac1e501e9 0xd4427541e58b36)) (q (w 0x13ae29c863484f3 0x184a31ac5551199 0x15043964613869a 0x186e29f861a8e5b) (w 0x3c219ec5a10679 0xa5c2a740f18aa6 0xdb6125836c8a9f 0xe62248c4910941))) (q (q (w 0x14ec2e043998882 0x6e62d081b88943 0xc7a24ac4950935 0x69c042431f82c2) (w 0x2122042c095011a 0x126e2b7864901e6 0x9ea2b7c0090571 0x159c34882b507fe)) (q (w 0x12d446089828acf 0x4222e0c53f0b42 0x2cc4bf469180d6 0x1fbe24189688fd7) (w 0x45c18681b309c5 0x11620d9c0d10532 0x3544c9429993ae 0x6840d1846689c7))))))) (q (q (q (q (q (q (w 0xf5e20383d68343 0x11f422088350f09 0x27143da84c488cf 0x20941bf47b58682) (w 0x10041d247f58682 0x144c43347f787fe 0x4cc00780b90c86 0x1f8c3ee400f815e)) (q (w 0xf0e07783c28fbb 0x241415b800314f9 0x23aa3f1c441035e 0x82c3c547fd825e) (w 0x4c42de480b8e8a 0xcec02181b6901f 0xe92412c47b02b2 0xd841ae8343068a))) (q (q (w 0x1e4e02e8792905f 0x37e06f814501c9 0x118a0a2c3fb077d 0x2022231c4d10296) (w 0x16f42b382b1058e 0xb1e14488c28563 0xe2a268c27f06d1 0x1fba404c0c1067e)) (q (w 0x28c29a47ef8a72 0xa2440e40a3814a 0x1ac0e940a58622 0x14d628f858a83a7) (w 0xf3c21082cb0aed 0x2076253867a8597 0x204616583c91021 0xb3a30dc61b0fd1)))) (q (q (q (w 0xe4c24542cf859a 0x104420786168917 0x1ca61ef87288c2f 0x3fe07f89230c91) (w 0xbcc3f68a5d0d09 0x1922418c7950b22 0x1efc3d34835849a 0x21d20e7c731039e)) (q (w 0x2cc15c47a7911e 0x2bc4db48398176 0x147c28c86509093 0x93425c82fc8ca3) (w 0x19ba129c2530f7e 0x13f42eb425784ae 0x13f611d871285fb 0xda21e1c4070785))) (q (q (w 0x101e1e285750b06 0xc260898309021d 0x18ca101c2031135 0x33415c458383be) (w 0x151434340cd81aa 0x55403b81b68c67 0x23f4324889880ef 0x17c4344466f8392)) (q (w 0x9410881408be3 0x24a419c819303f6 0x11cc141468986ca 0x5042cb819310a6) (w 0x9405f809b0422 0x39c344802703f6 0x9e23e84410a72 0xa72073c5a709c9))))) (q (q (q (q (w 0x5cc48784e50616 0xf34233873283f7 0x15dc15b82bb05be 0x7ec453849d092e) (w 0x1ea433189750d9a 0xfec4d486c10d8e 0x169c12d87410ac2 0x1d14108895f0a72)) (q (w 0x11f4220809f0996 0x119e10986de8617 0x16a439a87370616 0x11ba185c20d12be) (w 0x1e12022c29b008a 0x27452586db016a 0x1142a787090c62 0x110423e82110696))) (q (q (w 0x11d425940458a96 0x11623e8441008a 0x169427d809f0e6d 0x57204ec47d0882) (w 0x27424b817309ca 0x14e419c845505b6 0xc482829712be 0x8442a5844108fa)) (q (w 0x2741cc40b58616 0x4fc29c813d114e 0x2414236895f016a 0x152c220847d0006) (w 0x278c27942db8422 0x23c36681bf00b6 0x132c16d81a9036a 0x1274010801b0256)))) (q (q (q (w 0x125c16b87190e82 0x4f4453895f013a 0x110423e82110a72 0x1cda02dc0b5027e) (w 0x110402d809f0b52 0x1bd202dc95f08fa 0x1cdc0ac8631139e 0x152c04f815d08e2)) (q (w 0x844185847d0882 0x5cc0a0408f80b6 0xf342b0822110a2 0x84c39b87e3149e) (w 0x152c27485a9041a 0x257c23e84410a72 0x11439982110e8a 0x5ec047805b0616))) (q (q (w 0x1164af859d12be 0xe5439a820d023d 0x1c6a02dc0450742 0x884525817903ce) (w 0x1400189050c32 0x1616184410e46 0x12fc2728173114d 0x162208005056e)) (q (w 0x83400282d90c35 0x14e42a5859d0422 0x11f4220809f082e 0x11402d82c30736) (w 0xe741cb82c2800b 0x1602280050e6e 0x292a024c0490a0d 0x12416f84dd07b6)))))) (q (q (q (q (q (w 0x126220842d07d2 0x292c11880f3020d 0x1c2425c84b702fe 0x14240148a8880b7) (w 0xbf402d885308aa 0x12401384dd09be 0xe742d28441041a 0x152c29c847d008a)) (q (w 0x169410680490492 0xe5c23e85390a96 0x7fa024c0450e6e 0xd7c32187d5118e) (w 0x214c22a826d0256 0x5b202dc3410a72 0x41408580a30462 0x226c527805b04ca))) (q (q (w 0x1cf4220845f041a 0x1b7c02e87330e6a 0x12438c87410746 0x11f439b839d072e) (w 0x114013854b0a72 0x254366408f800a 0x9b40c6801d1152 0x209c24b82830c4a)) (q (w 0x1ee413282df0c7e 0x14e444d8a4f00b6 0x1b7c02e87330e7a 0x10b410683c50e82) (w 0xe8c220845f011e 0xe5c02487190e6a 0x140228737073a 0x11c08b404988fa)))) (q (q (q (w 0x1261088048808f 0xd8202dc0ad141d 0x63c085408f905a 0x1154453817506ca) (w 0xf3424e873310a6 0x14e42bd8579078a 0x28e2ba864c813b 0x169c3a0809d13fe)) (q (w 0x18f42b08211008a 0x1ea436386630d8a 0x27c26589a90d82 0x143a2847d0882) (w 0xfa40fd40b58092 0x127436685d7114e 0x24242bb830f0236 0x198c1fd8561135e))) (q (q (w 0x26a436087a90d8e 0x87c0bf40f38996 0x23a4085810700d6 0x1d0426f89170d9a) (w 0x89c07983c50146 0x14e4109809d0dbe 0xfec2b082110e12 0x1b1c33186c50c7a)) (q (w 0x132c4d486c10f52 0x12423e8441013e 0x1d1402280b5004e 0x14242724027800a) (w 0xa0c15b82d301ce 0x175c453802902e6 0x180a04ec53910a6 0x2144095809d093a))))) (q (q (q (q (w 0x1b7c39983cd149e 0x9c39a839b072a 0x11429c889b0ac2 0x12404f80050e8a) (w 0x834108847d0882 0x2bc4d540058416 0x166c1cb8238804f 0x13bc41082b8808b)) (q (w 0x252c1a6873e8093 0xf9c3f584390572 0x1c9c39b839d0b52 0x1b342f0802d006e) (w 0x1d8443788331422 0x19dc33a85ef0b8e 0x1cf444d8133088e 0x1c6402e849f0a76))) (q (q (w 0x20ca04ec739041a 0x1e62051c1bf0d4e 0xcc42778a4b050a 0x1a3c11380a30d9a) (w 0xf9c4da8439061e 0x127c29d839d0b52 0x2d639c889b0266 0x1b744e480a9080d)) (q (w 0x1c9a073c1330f3a 0x188443785e1006e 0x3ce099805d0bce 0xfec083c6570fd9) (w 0xf3c1ca8735127e 0x1ea436e80e70382 0x1a3c114822b01e6 0x226c09980b50e6e)))) (q (q (q (w 0x17404e850b041a 0x1c6439e872f08be 0x1ce43a0849f0422 0x128439a409d800a) (w 0x1d140028211016e 0x10e204ec467013a 0x3c2b440b58662 0x1ce4073c2110e32)) (q (w 0x1b7c04e8733000a 0x3c36f409d8426 0x28e19280a281e7 0xefc16388110af5) (w 0x189433186bb1352 0x181430385c70f76 0x4f62b081f10bfe 0x155a09fc3f311f5))) (q (q (w 0x124c06084270892 0x3c3bd415980ba 0x3c481889a82bb 0x2e428887dc82db) (w 0x1b9400787688173 0x276105809c82eb 0x271c1f5806f0219 0x226a086c3c30012)) (q (w 0x83438c817981e6 0x39c399417b8422 0x11fc39c85a50f9e 0x142a58a53013a) (w 0x39e10584670416 0x258429e821302f1 0x5e60028739013a 0x12743dd8a770a01)))))))))) (q (q (q (q (w 0xd041ad884f0c72 0x15843998275079a 0xe6c0b686de831b 0x21320b6c7390e6a) (w 0xd041fd818d061e 0x27423f817902da 0x1ccc1e680050e72 0x5b604e85a701ce)) (q (w 0x1eec3b081350561 0x17b43ce87a90b06 0x51c43785e70bca 0xa1c144828f0676) (w 0x4d602e856108be 0x284448b87fd0385 0x1e7432d8195101a 0x191c3d285ef0b8e))) (q (q (w 0x10ec09a84130c9e 0x27423f84e9013e 0x1ce4099873d0e5e 0x27e07383fb000a) (w 0x28440178699132d 0x204c0ca880d10de 0x1b0c2f785c70f52 0x17409986c90d82)) (q (w 0x26a4265809e805f 0x1ce439e845f005e 0x119c2b080e7000a 0x27e4c48734805f) (w 0x5b404e847f005e 0x2b44ed402f8ad2 0x1bcc3d687a3014a 0x70c40640a580ba)))) (q (q (w 0x1e5436485ef032a 0x46c36688e90482 0x8ac11485a7014a 0xd1c1fd813d044e) (w 0x274274845f0692 0x145439e872f01ce 0x1ce4099802f0a1a 0x27c2b4805d000a)) (w 0x119c0b6809d08fe 0x5f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3173137230899041058820),(2,16711999717),(3,163),(4,119860593524869),(5,32038674262801896899411984),(6,119860593524871),(7,454910295165706265),(8,119860593524883),(9,1008886589873487968),(15,120958896783493),(19,102763306790158905553362969),(23,1121523313023098921),(34,1139547610023682263),(35,8191250689517163757703),(36,8117526762517597134982),(39,10330568516987066195975),(40,1261029338288168967),(42,1477224662806241285),(44,136349105725449),(45,2150158270771006118239077379776518),(50,92369178460297),(51,131956429430928),(59,71938096854073946101915783),(65,571993285661066193087746924678),(66,62871743390167550533894278),(71,1481734860644581396),(78,16712073447),(80,1085494519158989007),(81,4169450571960519172113),(88,16980385975),(90,9445746396616225038481),(91,1139536064345866327),(92,30528513198035831756193812),(94,1261090910469521416),(99,2031797),(100,1116993323573371012),(102,118209782145156),(109,9335092931777203462169),(110,16979255381),(111,1012719580152844817852717539348),(116,216057927393298),(120,71939609694265668510605484),(121,6715299445504678993961),(122,968376734893375635),(123,1603340847884836949),(124,66498963705999737104801932),(126,7010614015760444596366),(127,57430950030625308885000333),(131,1360499282686944387093446715847649129130197033),(134,42540367064273329611994768036806688901),(140,34155733486812333420478472),(143,1139537711398584407),(144,218259904036963),(145,1026919682631073957),(146,1035947775090065607),(147,14021056788619625930829),(148,1153060609002799277),(155,13135468944695324999685),(159,1139547609352544404),(160,810742502202318980),(161,1153058409375523029),(162,1720443783642538031),(166,13208332681418425835527),(167,11953940565911115702276),(172,4990007617582793082260203461935129),(174,76170738909512336157253657),(175,1035923583082487942),(181,1711498158918287452),(184,1806001728584532012),(186,68917036543978810460512297),(189,1121496372974755925),(191,102266259734690),(192,14021128846212858257453),(193,15385147562958698979373),(194,604187585475324561788092661965),(195,4575269946479180365861),(196,37782695435645196773670965),(197,9003042556542897758381),(202,10920927384338631565337),(203,136354543165655),(208,1612345296145604655),(210,67102135280663800927477910),(213,76473745654672370307825840),(215,74357793388417197140459718),(216,67102983763327300746215558),(217,4868347824397788202099940827185287),(220,9335151512112028172450),(225,33853833920188962826453008),(227,8117364618637360636044),(229,8892267488468435869836),(231,8191151594932198842510),(233,1085481871016599694),(241,117110270582931),(242,9335174023513430991036),(246,1013428127954034847),(252,633901471333153050184327233708),(254,10330415394599735599109),(257,1499188),(258,10330613552982870114321),(260,1153060607929024717),(270,8117549264022321381516),(273,9076897086833086128283),(274,9445872513900344991932),(278,117661570228358),(281,9445746394417134690449),(282,267425577478387965482737369108),(286,1085491220154384592),(290,1130522268155822230),(291,6530877072654057218190),(297,633898146455071686178555314335),(298,3579082725450399875080),(299,633901471333126028036807303330),(304,15054263590886797008958),(305,32039670540121858879045636),(306,138554573168781),(307,1139536065151566037),(308,9187478468785342161058),(309,950348591616016516),(316,9076811514592278274183),(317,115465919339359775612452942),(322,125358017388676),(332,604184865318402917431044767892),(334,936845491127328910),(335,126457663250566),(337,1022572326136232493918474911748),(338,4612194981816908365865),(340,107),(346,15053020595190753755202),(348,9798992004),(350,73752777022235678772707524),(352,37783101282031963524636692),(353,139102583947446),(355,1477234009930588168),(357,114860939934234693262360653),(359,1711436586065436741),(370,136354073247823),(371,13209409044479287631951),(372,609128766018722270408799862928),(373,609136020532996765649718132870),(375,102770058275970783923052564),(376,227056735150159),(378,1842030525603495980),(379,62129319952471),(380,126457864577158),(384,8191322758108935544991),(385,307042076661112988414421516332),(388,932349587141902486),(395,12581165902558564524052),(399,61151141169391593562327507002926112785),(405,1117016417277452433),(414,9335151512112028041378),(423,5192893617573409778599405383106694),(426,14094852755069543628822),(427,74357461319992923332534415),(436,990910679573102740),(438,999917327058460826),(440,72237118192657723724185622),(443,73752924623212613851259028),(444,188022595969046),(445,14508622630532926236950536),(447,12101528030948404568089),(448,4612100396326377136148),(450,1724931989905834064),(452,999917878962077846),(455,4612194984565083340848),(466,32039855016569794759639046),(473,1531276106215890964),(474,124826092304153396034289690),(476,32040334654437557770166290),(477,1121518367436087494),(478,1117018055470555173),(479,210015110283311),(480,123160269267102),(481,1126023616599310495),(483,74961518311344329976963220),(489,67299104108408413215215053980158861333),(490,307041169708493863709275947074),(491,9445746396066469290143),(492,180326148710470),(513,262472306053458114634320543810),(522,193520556802127),(530,8032745361071041046989189721571369),(531,29319919473851127208026134),(535,75264524615086170844102863),(543,222108194734179),(546,309521886228293919864236187716),(552,262472003526832783400886222854),(555,1062977070777794724),(558,131401304367238),(560,1612350795918622807),(561,13208377720165357707305),(562,1612345298024448007),(565,126035128835757662777286697),(567,8523368657784918950023),(571,13134545706772720951337),(581,1153045214363574485),(584,33854018585804027250196524),(586,945823972414286739894553821245),(588,9445872502353861918882),(589,986391135013683362),(592,1139547610224976085),(596,968374537145335967),(597,67103315912816914985115793),(598,83572547723273),(599,277331515939669825596911108140),(600,14056914439506230026321),(605,15089733919008555704326),(606,487303126926414804873430394193598350737452),(610,10330559516385485201430),(611,4259943248836475756883808318666123194986348588),(612,14020088513050473570349),(616,8117540287063461625989),(621,1139543211171397791),(624,74357461319989076585472166),(625,7932955736241568268423),(626,131957436039342),(627,77380144848956866030076110),(629,1121531563320582360),(631,990909028627521669),(634,14499438108649850052614),(638,1139547611097506004),(639,1585335794821341216),(641,34155733495824480947347476),(647,932341889620869256),(651,1909593318791725106),(653,1153060608063275196),(657,9076784491345179041942),(658,1121514519011033236),(666,9335178530961013309619),(673,77380587588826833874288788),(675,8892375605650314944687),(676,9445818456959042101453),(683,2951794321361308139528),(684,15385147558008749203476),(689,30527332484809677464608790),(690,1711436585125765173),(691,8276168938333729681868740755030082),(692,2039860),(695,981897982155833478),(696,508966136084504593),(702,8191286718314182787217),(703,16980549732),(704,121510330744965),(706,140754468831459),(708,1153060608667254972),(710,604187283280763150677002821838),(711,122603130642519),(713,1085491219751674061),(714,8523251546600273862791),(719,69219231389185426411004063),(721,9002997515050207035540),(727,18135842865286575351300104),(728,16913473660),(729,20771479621279251839931340023090495532),(730,1787965337157812228),(731,1783483730447679532),(732,8892253977669553758348),(733,1823994134176776196),(734,1842008532686258180),(735,3514711),(736,9335137994714465665188),(737,16711860310),(738,1607818055877165076),(739,3547445),(740,1031445275444158597),(741,1657456062095818800),(744,3449113),(746,3547417),(751,1153045214564909137),(753,633901773675207330398156898449),(756,3449129),(757,3481897),(759,3547433),(760,477416199010238508),(761,262472305979671137239970709570),(762,37783433354950489835978772),(763,14499618272979467206722),(764,1819512527466643500),(765,1387141674538803220),(766,15436669071),(768,10920927384338228887577),(772,279807698139001511263187812377),(773,4575269945379467411500),(774,3350845),(777,1126021967331893407),(778,224854356213806),(779,8412719718539650654308),(782,3252549),(785,1481746407194722384),(786,3481929),(787,1153025970024071330),(789,14794766178158820032578),(790,986405427054018700),(791,14610298737421724516418),(793,8449599695888791928980),(794,7932955736241568268447),(795,12618036868861837647879),(797,12138340443856163864596),(798,3481969),(800,2150190453584585897409895756611588),(802,113260906021007),(804,12685000866),(808,77380292445404361280209055),(809,6862963503626974257287),(810,15385039458423552778281),(811,4501514520122959978537),(812,51177427936563469212387987540404125700),(817,3514721),(818,3984951637364395507720),(820,51177427936563469212387987541813526534),(821,136354073264332),(823,8892321532763677384852),(824,3449189),(825,8301967182756440096913),(828,3383655),(829,13577312604387119833129),(830,3449191),(831,2031769),(833,1387141674135879699),(834,2271899778577775274351287710793772),(835,9003002018100078477460),(838,1261061223655587857),(839,4612194980714644938793),(840,990895283725615249),(845,33551491928950896100589612),(847,1860053722890649650),(848,16711483432),(849,279807698323468936056290852881),(850,340323245631276408314010312469946798882996),(852,7674638255618497020039),(853,34156139337704901708029969),(854,8449599695888791535749),(856,75566940623001156706558099),(857,6973432271944817221673),(862,4612122917624860950560),(863,140754468946133),(869,8855121781692070961176),(876,995412625301930000),(877,1031444175731146949),(880,14228693133),(885,63473172377260798487650416222160789548),(899,4237626170582651432904893260144566382616428548),(901,1477242806694608904),(902,27808430103891370167140360),(903,15385039467769401614361),(904,62568921720526025079791752),(907,2039966),(910,11363577184513824161817),(911,1540282755445891091),(914,12987985061900783452168),(915,12101573072442370629657),(916,986405429000265876),(917,8855247886883912065045),(918,9335178530960543686844),(920,102266460979345),(931,139102919516319),(932,1603420021110743107),(933,3023129),(934,126451421151299),(937,136349240836228),(938,8117540287063797498004),(940,16711843924),(944,3514697),(945,34155733378734739530481672),(946,14020088513050473963612),(950,1008926177124515936),(953,141303955292256),(955,15237506057473787895815),(966,1540287703718486098),(967,1139548160517644476),(968,2892057),(969,29319919527894322736472084),(970,210015110283326),(971,1540282755446382614),(973,2951794321361308123144),(974,3416421),(975,34156213174253781957345348),(976,28412966809682178847457288),(978,3383639),(979,14094924823110016024646),(980,3416445),(981,37783433305410893599178784),(983,604183656060532902276514807956),(984,1720443784716410942),(985,66498594654009828322672776),(986,31133049971380634846961686),(987,1661854653530554376),(988,1531274456680013844),(989,3383679),(990,37783433377478385121067088),(991,105014904504479),(992,1612349146651205702),(993,10330613552982870097937),(994,9002984003701568995476),(995,136351925542928),(996,3137889),(997,1724931989905735712),(998,9335174030110970544343),(1000,37783433282875301464145940),(1001,1139547611097522392),(1002,3416405),(1003,29319919527918515348176916),(1004,210015110414430),(1005,3449173),(1007,33853833920188962692194320),(1008,1860096053819924562),(1010,210015110414398),(1011,1724940787072729168),(1012,9445872508951536042172),(1013,1098999269854716051),(1014,262470492037476332793191841836),(1015,1121528813736173783),(1016,9003002017000365596805),(1017,9335137996365948010660),(1018,31133049971388881184170004),(1019,32040039493021579400593414),(1020,3416373),(1021,16980517069),(1023,131957302001805),(1024,14020088513049064284205),(1025,8191210140077483237511),(1026,4612194985664729186352),(1027,4169459608299785142320),(1028,9076798002144060530711),(1029,2064508),(1030,1333091880732491801),(1031,123615100264526885496700934),(1034,3137879),(1035,36876406926329292692013126),(1036,3449161),(1037,2892105),(1038,13577366650331427348521),(1039,16711352344),(1040,990909028627636371),(1041,1117015317564457119),(1042,596759038545247553771170816135),(1044,3023145),(1045,123314344747334449559617602),(1047,102762605791365006471888902),(1048,4259612494375747470105333765986047986839797804),(1049,10920981420936351916049),(1050,105016045355167),(1051,1711436585461653596),(1052,14295408774),(1053,67102135271651103913197710),(1054,13134568224770857803817),(1055,1333091880732508185),(1056,1585329197751697440),(1057,792728651904958600),(1058,1477224662940590105),(1059,34155733495824480477544465),(1060,4612122914324513988633),(1065,9187541525778134745284),(1066,2031656),(1067,29319845686869884097691656),(1068,208915598762076),(1069,9335174032860555051224),(1070,1711436584052031547),(1071,1261030437799796756),(1072,1265559329550417942),(1073,15237506057473788264470),(1074,37782510923167362886049817),(1077,1261030437799796758),(1078,16711991398),(1081,1477242804882251784),(1082,1720442135448969310),(1083,62129319977047),(1084,228703787843592),(1085,187472101801992),(1086,9076811514592278274246),(1087,74961592143371466979074180),(1088,1117010915759415428),(1091,210014908588079),(1092,77379554463060768196911254),(1093,40545916533931333262759113591248592904),(1094,1657386792527913008),(1096,9445818456959042117839),(1097,1153045214363582679),(1098,9076870067985173766183),(1099,633900261816929527805172768861),(1101,1474612),(1102,1080990368634101844),(1103,855771350442295391),(1104,4612194981816438489136),(1106,73753035317191151377784965),(1112,1612349146651090982),(1114,202865264607240),(1115,4169428079251954999304),(1117,8855391997672062066729),(1118,792725353370058887),(1122,9003002018100077436949),(1124,16712073328),(1125,999917878962077719),(1127,972895723387936791),(1128,100067437314064),(1129,1720442134375030846),(1130,210014103388219),(1134,3579091739247529984008),(1136,307041169708493863709275889730),(1137,76473561164703735578198178),(1138,74961370777932934717628548),(1139,136354073264205),(1140,1153054008510218385),(1142,309519165997544756919495245870),(1144,936845489248256133),(1145,73752887684684622807072900),(1146,8892262976071775912072),(1148,262472608284849956897687650308),(1149,1121517267924459668),(1150,132503634845858),(1151,29319919473846178935898120),(1152,1135007168165814357),(1157,990904630581035153),(1158,6493970066010503446663),(1162,936861434247258248),(1163,1585320401456799761),(1164,4612194984565821636688),(1165,9187451443338951557268),(1167,9445872513900143747292),(1168,31133418946813199999303688),(1171,279808000370424893023302664236),(1173,9076770979996407218326),(1174,1540287703718486038),(1176,12544200348022960726041),(1177,56826646987983072070380302455355416580),(1178,4501514520123564343376),(1181,4169428079251955064849),(1182,1477242804748099601),(1183,62128246087688),(1185,3137865),(1187,1121520017173348568),(1188,9003002018649834406021),(1189,9187469459386929922181),(1190,9445818456959444811921),(1194,140754468831445),(1197,9076770979996205965462),(1198,1121518367436087446),(1201,9076798002144061571207),(1202,1121518367436087431),(1203,74357461301979076927676551),(1205,8523220018653901873302),(1206,9076770979996205637767),(1211,74357129229057803783684231),(1212,1130525566757953671),(1214,1139534415682830552),(1219,1085480221950484616),(1221,1117020816129425449),(1225,7932955736241568268438),(1228,131957436039345),(1230,8191250689517163823239),(1231,8302016714654820188293),(1235,1130507972356915350),(1238,3579091727149680435208),(1241,9261364524271848161428),(1242,1153045214430691535),(1244,1117016417612955807),(1245,1540287703248216083),(1247,11363433067675876753413),(1249,37783101282034714920910880),(1251,1153054010859307213),(1253,8707854109071898083473),(1254,36876406926330942429200416),(1257,262472003526792244406432153644),(1259,1022438075987951764),(1260,1657386792662081584),(1264,1022421581635739802),(1266,10920927384338698674184),(1267,9150670551780159004831),(1269,77380403053827703516528799),(1270,123709890871443),(1272,1860043277261791294),(1277,563010433473847383),(1278,37783101322565461494538257),(1279,1585329197751697495),(1282,6973432260398871388180),(1286,141302009331852),(1288,1387177408666705956),(1289,1720442134777831503),(1290,188023401308247),(1291,10920756244804012417049),(1292,1657386791655301168),(1293,1477224662806372377),(1294,15089828501747556081668),(1295,517249969098023311461261407400700556984364),(1297,1720443784716410974),(1298,1657386792661942317),(1300,990900232534524037),(1301,1612356293946564646),(1303,1612345298024652847),(1304,116561924366473),(1305,10330568516986596392967),(1312,59847953106111429574983815),(1314,14610330271413866733609),(1315,119688268305299409180672066),(1318,819738700769828885),(1320,76472675441733133778714769),(1321,16711942240),(1323,105015642783906),(1324,13577312601638340788271),(1328,14094969864054763257903),(1330,9445818437715709345954),(1332,4612122915425703084052),(1335,136354543149262),(1341,74961592098329422049042582),(1345,6530710414176392298576),(1346,2535563671855448907461402672087084),(1347,12987016787981905371153),(1350,9445818456959310561485),(1359,7268431542942029185032),(1360,1121524412534620260),(1361,2039832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695513,get4 s2695513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe01782110e31 0x2dc1d0820f023d 0x1f4c00283730586 0x27e0178745013a) (w 0xe541cd817b0e65 0x1d143e9809f0e6a 0x2740028739005e 0x4cc05c40058416)) (q (w 0x16044a4402f84ea 0xd2c1ca8366813b 0x274479409f8a76 0x242c084d0813b) (w 0x2962648a1e8013 0x111205bc5750ae1 0x2e62b08275093e 0x242073c34d0b45))) (q (q (w 0x4d64cc84e5036a 0xeea006c00d0add 0xf6c006413d87ee 0x320b6c3eb13da) (w 0x224c119800d8022 0xbcc2014011816a 0x6f4097880c816b 0x4bc414867a825f)) (q (w 0x5e626988ec825f 0x6361f083f50019 0x63e1ee83ef0019 0x6d63e18791150d) (w 0x13cc27c82c9124d 0xd4c065838a837b 0x79e2a6887c8383 0xd9a0bdc20b02f5)))) (q (q (q (w 0xe1451141fb8db6 0x8361f8809e83ff 0x122107c1db1229 0x87e1f8806d117a) (w 0x1ca110c5191365 0xaec394862d046e 0x22c01f82f880e7 0x22e2fe806b053a)) (q (w 0x1eba119c58109dd 0x1a1c356827f0c5a 0x10ba11cc58100d2 0x15140c242498812) (w 0xa0e2ec811c830b 0xa7626a888709ed 0xab2094c5a10251 0x90a158c2cf0636))) (q (q (w 0x7a405f42cf8c22 0x8560f48214817f 0x48a0a0c1e90281 0x31c44d412383d2) (w 0xb660f4872a818f 0x1a9206dc1e901b5 0x7a408f42db83d2 0x1d740028756823f)) (q (w 0x164405a879483d3 0x225415540b58ac2 0x4b40fb416782ce 0x1a140ca87ec85bf) (w 0xf7c1f8800c85e7 0x46602e811885fb 0x7ea185c0ad137d 0xce61c9834b0a8a))))) (q (q (q (q (w 0xb561db82d50cd5 0x210a06ec0dd1015 0x5de0bb86d70f8e 0xcee1c6842b0721) (w 0xbbe3fc87d505dd 0x19621a4c0c1113d 0x4b4098851308c6 0x29621a6c1f703e6)) (q (w 0x1d2c3e143538376 0xc9e0df832709f2 0x13e06f804f0975 0x242a06fc6150acd) (w 0x8ec277435b87e2 0x1a84390435f87e6 0xd9e18984f086cb 0xe5c0f38279053d))) (q (q (w 0x66c51541e78a9a 0xafc0f3419b910e 0x28bc25e41e7800a 0xafe2ba836084f3) (w 0xd921c2c92d0ecd 0x136c38242118422 0x1ffc08443998e2a 0x15b41f9878f01da)) (q (w 0x8e605d82388737 0x3540aa82511325 0x55600c87c481ab 0x4c41a6864108c9) (w 0x7dc28981dd03be 0x2404399425183e6 0x1e2c1e681e8869b 0x16421d0c45f000a)))) (q (q (q (w 0x86446a43a38fce 0x1044207876c876f 0x7460e8819887b7 0x159426482790f61) (w 0x1a4c3d486790f76 0x13c41e783c90d2a 0x158424f843d1232 0x36a13cc4cd0642)) (q (w 0xbec16a40d781ae 0xb5620583da81b7 0x3720bec17d0935 0x2ec0044027804e) (w 0x61615b81848013 0x372107c333041d 0x137c41241898312 0xf7624784ae87b7))) (q (q (w 0x3fa1efc48f0d09 0x67c0cd40ff906a 0x5e626a81788337 0x4ba0cfc24f05d1) (w 0x1fc0d9412f8946 0x93e12c82568367 0xd9212bc2b30dd5 0x7341b24259890e)) (q (w 0x7160e28364839b 0xd920eac1d506c9 0x12141b241d783ae 0xba624083648567) (w 0xd92103c20706c9 0x1841b241d983b2 0x17e02f836480c3 0xd920a8c15106c9)))))) (q (q (q (q (q (w 0x4e41b2415382a6 0x4ee09d83648273 0x57a0b7c16f06c9 0x5840a0415f82c2) (w 0x48e0b081228283 0x1232032c16100c9 0x584244436582c2 0x18e0b0806287c3)) (q (w 0xc7a0b0c1610429 0x123c418421589d2 0xfa63df8650863f 0x116422981930281) (w 0x3dc15f870e8327 0x1e743ea80af04ea 0x2844019870681ef 0x4cc300819513ca))) (q (q (w 0x6043ef403380ba 0xa0a0b2c16902ca 0x8c110418189ea 0x15ac11d82248507) (w 0x14542888234844b 0x8d6099831706ba 0x1fa215fc4d70f81 0x1a043d343178b42)) (q (w 0xd2c3f843ef8d8e 0x9261cb8248880f 0x21ca15ec34b0579 0x2152209c6d700b2) (w 0x163c089442b873a 0x292216c7150f7e 0x24ec49f8a150336 0x127425f878b0ac2)))) (q (q (q (w 0x66e3a88783058a 0x212217c39d018d 0x18c04d8099085a 0x71c35440998572) (w 0x275c04c87050137 0xaf43b387150326 0x6414c40998a8a 0x2120c9c5450036)) (q (w 0x26400181930f66 0x1dfc1cf8715085e 0x66c1014085873a 0x1ea43d286790f76) (w 0x1b5c20986210c3e 0x130c3c38365010a 0xadc25b82d704ca 0x1d0c058805d051a))) (q (q (w 0x1dfc1cf86ef0856 0x9f42a282bd0ece 0x20ca042c39d07c6 0x18a422b85ef0256) (w 0x1b5c274841306ca 0x840a082028133 0x3ec4f08a648327 0x64c22d89d70202)) (q (w 0x1c42d5854514ae 0x2643c3832f05c6 0x10ac3a1828d0e2a 0x1d9c3bf839f0dde) (w 0xf8c13e8545057a 0x272a038c085073a 0x9f404280710662 0x133c1b3407187c6))))) (q (q (q (q (w 0x25401c8090810b 0x26605d80c88073 0x3ee0f1809b0571 0x1f1c11182310211) (w 0xd8c05982b90072 0x872043c087073a 0x1ac4299826b0b2a 0x154c38a822106de)) (q (w 0xd1c1ff87e08203 0x13e42f9804b0d26 0x24fc1c7815b06ae 0x78c0cf82b902fe) (w 0x6fc19287050192 0x40404386d700ca 0xb8c24e84c314ae 0x1e0c1ac82c5056e))) (q (q (w 0x1e1c22087510e2a 0x215402e82bb030a 0x1bbc06b878b082e 0x151415e8767073e) (w 0x154c1ce83e304fa 0x6440a0404b80e2 0x110402582e108b6 0x15141ce807110aa)) (q (w 0x8422d404b84fa 0x2ec015402185c2 0x4d4078408780ca 0x61415b84ef0462) (w 0x8417184c30576 0x9f41f185450882 0x21c22781ae8203 0x8b401082e30202)))) (q (q (q (w 0x110415b804b0006 0xe7c42a82bb030a 0xf8c13e8545057a 0x860388553073a) (w 0xbd40b882cf04c1 0x1324209829d13a6 0x1d8434e85611422 0x17bc3fc87a90f76)) (q (w 0x5a42f385e50bda 0x1b5c22d81bf0256 0x84187832b05ae 0x11043a88783058a) (w 0x17415d81850f0e 0x1bbc06b878b10aa 0x151415e8767073e 0xe7403883e304fa))) (q (q (w 0xe74063839d0e86 0x12e00c80628043 0x1c605581df03e9 0xc6018803501c1) (w 0x21e1f8827d06d1 0x4f2063c2810f89 0x9f410640d7850e 0x24aa080c6fb05aa)) (q (w 0x740aa403f807e 0xee01d803e826b 0x3ac07686530571 0x17ea01fc113022e) (w 0x203c15a413d8452 0x55647684a51422 0x24320c2c61d029d 0x2184519419180be))))))) (q (q (q (q (q (q (w 0x16ba0c9c0c5052a 0x18da029c0530262 0x2c4399419b87f6 0xa60148140835f) (w 0x5063af815d0de1 0x224424585490019 0xc2c499415d8726 0x77e3c68515068e)) (q (w 0x8361eb840d0019 0x137c0a883db069d 0x4320a8c44105d2 0x14bc15c82010176) (w 0x20403e85290a62 0x137c0ab81b706ae 0x154c00381e30c4e 0x54431340818496))) (q (q (w 0x1ec006410d83ae 0xf2c2ba81bc82a3 0x66416b8336836f 0x66603580950a1e) (w 0x54c02f80d11481 0x1cc44cf41538536 0x57e0d6815e837b 0x57a0d6c15b0571)) (q (w 0x8a442e40418082 0x17416381de843b 0x88e06889768443 0x17e02f80610571) (w 0x3415c806d0321 0x11c14f40618472 0x2ec35640478bfa 0x31e2a280c6845b)))) (q (q (q (w 0x18ca130c0710065 0x54404942658db6 0xcb40064093930e 0x24e0ec89870126) (w 0x115a0a8c3ad0bed 0x12e409c81d10dc2 0x3420884aa8273 0x76625f84c10e8e)) (q (w 0x762135c96d05d5 0x12c04a41d9800e 0x342c68a5100da 0x11bc4ad896b08d2) (w 0x14ac2968245134e 0x7642f1858b04b6 0x8ec29f84410aa2 0x916003824b0e8e))) (q (q (w 0x1ec0e984111075 0x96e00380d3065a 0x7cc0fa812d045d 0x13540dd89d8845f) (w 0x7cc0c381f48503 0xa562968534830f 0x1b5c02c83231115 0x180435687788533)) (q (w 0x401680510572 0x21ac07280a90156 0xdcc2f485d103fa 0x11da028c05d0ea2) (w 0x167a0fec1330b8a 0xa4229429d8822 0x12d448f85290fe6 0xa62cc85370906))))) (q (q (q (q (w 0x17c15c80250331 0x2944084819101d6 0x1ac0e6823f02e6 0x12fc0064025800e) (w 0x4ec452816e8213 0x82c25087328277 0x185a0b7c7cd0906 0x5bc0bd86fd0ff6)) (q (w 0x19920b7c7cd0906 0x2a8421e81fd0aea 0x1d1425680050e76 0xf04068892b050e) (w 0x50c1428259041e 0xec10584eb0b4e 0x1fac13680a90572 0x27c47d894b0a76))) (q (q (w 0x13a42a683c50696 0x5d201dc16f0eb2 0x13ac1088141079a 0x15340b7803b06b2) (w 0xc1c2ad81aa8077 0x1fec112800d05f6 0x1c29b833d0392 0x50601d83c50b42)) (q (w 0xca0b7c20b0699 0x17bc2e3879d0f52 0x199c32e80ad0156 0xc8c48b88ff084e) (w 0x294c1ca816e8067 0x6e201dc03b0282 0x50600381290f7e 0x82c0a080f30df9)))) (q (q (q (w 0x84409480290a6e 0xf1401d82690eb2 0xd3439b40f3800e 0x9a4079816f8416) (w 0xee00383c50076 0x25540a1844d0941 0x3ce1e2809f0b3a 0x5ce1f787610e4d)) (q (w 0x2362fe82f90119 0x1a8c49a81a70691 0x157c24e825d0d9e 0x161c2c4824d0bc6) (w 0x1be4003823b0932 0x7a43ad889d0642 0x167429b8005078a 0x56420d893482eb))) (q (q (w 0x178c19383210da6 0x934295855f093a 0x8ec24c85870b12 0x167429b8005078a) (w 0x82c3a080070a9a 0x666057820b0dea 0x104408b83830619 0x340d381a900ce)) (q (w 0x93425f825d0bc6 0x8ec11284990b12 0x14dc1e281a9800e 0x5d40cc87170b3a) (w 0x5d6108803b01e6 0x16243ff80f90a85 0x1ccc007873881f3 0x13341d141998416)))))) (q (q (q (q (q (w 0x5d40cc82108357 0x3ce529881f01e6 0x1ce20bac29d0de9 0x1bfa0dcc745054a) (w 0x6e439d41c982e6 0x1410581750e82 0xf1404f826907ee 0x84401d80f3000e)) (q (w 0x5d611582de8077 0x90c05a89430555 0x1fb430883130516 0x6dc12840b582e2) (w 0x17942f786790d3a 0x2d40dd814b107e 0xf441e5813d02ea 0xec0b740b580ba))) (q (q (w 0xa4402d403b81e6 0x6a40ac405b8516 0xf1449a841b0e0a 0x255424e85410696) (w 0x1e1c19086bf0abe 0x55c27040f38ee2 0x19ac079877f052e 0x155418b8499097e)) (q (w 0x146c4aa8541044a 0x3ce00383c50476 0x20e445e84a901f1 0x1aac08586d70f8e) (w 0x4cc1cc87870ffe 0x14b42b680f30ef2 0x8944aa86bf093a 0x15043b883c50476)))) (q (q (q (w 0xec0b0803b0dde 0xf54312872481e7 0xfe41fe85d30cbe 0xf1428180e500a2) (w 0x1741ac87510f06 0xf40bb88e281f3 0xa54271807501aa 0x46c36b81d90092)) (q (w 0x1c1412581e301f2 0x1e1c2a08573078a 0xae201ec0070476 0x78c14e82650446) (w 0x18cc35687050e8e 0xd2c1e2803d0152 0xb5c396403d8aaa 0x1b410f809b134e))) (q (q (w 0x12403a81171046 0x3e408d86d70f8e 0x92c06981e30736 0x1e1c2b983c50e0a) (w 0x356003803d0476 0x112c30584ed076d 0x6ec3ce86550f76 0x1c2c3b186210c3e)) (q (w 0x354054868704da 0xf43bc8133025e 0x1e0c1e2805d0642 0x5843c385410ae6) (w 0x3cc2d086ef0ee2 0x93412e403d8076 0x12640e2870501ab 0x2382079c0070476))))) (q (q (q (q (w 0x10f43cf83f907fa 0xa6207cc4cd139a 0x1dfc0a9896707ee 0x1d443c183c501f2) (w 0x64207cc34b06b2 0x3e408d86d70f8e 0xc8408588390e0a 0x157c290849d078a)) (q (w 0x15cc3ff87870ef2 0x15b44aa823b0a82 0xf1407983990d7e 0x20e435682b881e7) (w 0x88c47383d481f3 0x1e0c1fb83f907fa 0x4be1a583590ea2 0x943df871100c1))) (q (q (w 0x1d1c2a081d500be 0x96003823b1042 0x154416281b30cd5 0xfe41fe812f07aa) (w 0xd643a8878307ee 0x18608d829880bf 0x9436b806700be 0x15cc3b883c501a2)) (q (w 0x1a1a012c7470a82 0x9441c82b91452 0xf142a0823b1042 0x1dc407985a10e0a) (w 0x5e00b814e804b 0xec377803d0049 0xf601d8854804b 0x174c14386250e4d)))) (q (q (q (w 0x1dc41d5885f0712 0x106c38280d30dde 0x1d7437780af07ee 0x943c3803d0e86) (w 0x19aa02fc03b0ee2 0x92c06988230afa 0x91413540678e8e 0x162c254852b0756)) (q (w 0x1c1406981d9052a 0x1b5c2aa823b0a7e 0x1e1c3ae80af108e 0x1de2068c7710dde) (w 0x1d0c02f80d1005e 0x1bbc05783c5007a 0x9601d80250eba 0x4a411d83e90281))) (q (q (w 0x942d08705000e 0x44a012c03b078a 0x32c0758821106a 0x127c3bc402f800e) (w 0x10c14080f9014a 0xc0435a8697022e 0x1d0c028824b01a6 0x106c1fe8705005e)) (q (w 0x1d443c183c507ee 0x1d741a583c9079e 0x1e1c3c58561079a 0x1dc4377802510aa) (w 0x19f4128403d8076 0x16c2ba84a70b8e 0x5cc49a86c90d86 0x15841e483cf1446)))))))) (q (q (q (q (q (q (q (w 0x1f407e405b8642 0x18cc272899901aa 0xa6c208829d08f2 0x1dfc4b3844102b6) (w 0x1e0c1e280f900b6 0x15543c3834b0ea2 0x92c1e6875d03c6 0x1d4123405b81a6)) (q (w 0x89c36b825d0092 0x127c099868f0d56 0x92c069805b0ef2 0x1e1c1e6875d078a) (w 0xf43a18705000e 0x942d688550f16 0xf601d87710dde 0x16e18887cb1425))) (q (q (w 0x17e36b80591359 0x11a03ec2370d21 0xc0412589670446 0x11e15c87430aaa) (w 0x296017834b045a 0x171c3ce801504c1 0x18a431082b90bde 0x45c42285570086)) (q (w 0x92c06986b5050e 0x1743a180510602 0x1c141a587510f06 0xbc05287790266) (w 0xfdc20c841b0e0a 0x561e6875d078a 0xc02021c55112cd 0x1b404d40a5933a)))) (q (q (q (w 0x1b5a068c0070666 0x29441180d100c2 0x15141a587430496 0x18ca030c22d1102) (w 0xae4059802f053a 0x1922030c22d00c2 0x1bc28f810b12d6 0x17f4182866b080e)) (q (w 0xc041b6811701de 0xd2c3a1824b01a6 0xd2c02380070176 0x11e1e283cd0eba) (w 0x48c01585b900c9 0x9fc0858649046e 0xae00380bb00de 0xce02b811b0065))) (q (q (w 0xac15c80d10dae 0x1d443c180471046 0x215400a80610ef2 0x1e2c1e6875d007a) (w 0xf143b886ef004a 0xb7416d40158076 0x14b428f85311046 0x29c01781050a4e)) (q (w 0x32c0f180eb01ea 0xd2c1e280150166 0x943c583cd0eba 0x59200ac03b0ee2) (w 0x1e743d485eb1422 0x962e785d30ff2 0x5601d80150e09 0xce2015c0b10e85))))) (q (q (q (q (w 0x492017c4050812 0x154438288e50786 0x20e413e896312f2 0x1514116836b057a) (w 0x1d0a01dc3930696 0xe4201ec70503da 0x3bc29081110bfa 0x152023c3510786)) (q (w 0x8b443f405584ee 0x12a202bc34b0726 0x17f419d853302be 0x1862aa80d3022e) (w 0x14cc17f86450951 0x3bc18081170656 0x19612580d306da 0x2bc2e787f90169))) (q (q (w 0x10d42fe806480df 0x1861258061022e 0x3041e280030e0a 0x1fc05f83c680cb) (w 0x45c075807f846e 0x92c1b68061007e 0x195c5424061800e 0x4f41288575010a)) (q (w 0x171c33e863d02ea 0x21d436486c30d8a 0x18438240858ac2 0x1bc26280c100ca) (w 0xdcc3a180570eba 0x1d443c18417078a 0x54015878b0dde 0x15e3bf88550f0e)))) (q (q (q (w 0xee1c9803b0861 0x100c17688b51431 0x6fc192880500c3 0x1fe409e87ec80cb) (w 0x13141bd85cf025a 0x59a037c05d015e 0x16ca053c5eb0c4a 0x17bc50b40b189aa)) (q (w 0x13dc403869d0be2 0x1814264813d0162 0xc9403080a70d6e 0x1e0c36b845d037e) (w 0xf2c05785610ea2 0x1eca030c05d07a2 0xcac11b83c70032 0x18425580690ce6))) (q (q (w 0x105c1e283730006 0x45c2a8802b0f16 0xdb407780d30496 0x18600387050e86) (w 0x18401f807f0571 0x34c1b6811701d6 0x1e1c1e287050496 0x1bbc3a1801510aa)) (q (w 0x283201fc0070eba 0x1a0c2de40198032 0x2a140a481310aea 0x4f441f816909e6) (w 0x1fe42f5863d02ea 0x17405785cf0ba6 0x1861e883cb056a 0x15c220803b007d)))))) (q (q (q (q (q (w 0x540cb8015078a 0x3c01e875c807f 0x54377803f0ef2 0x191409d403d90aa) (w 0x45428c85291102 0x3bc1e1804704a6 0x271c335835103ae 0xfe00382b30b56)) (q (w 0x43441a81390f7d 0xacc2d5815d007e 0x3dc43c403f800e 0x7c440404784ea) (w 0xba4021824f0362 0xfc3bc80470efe 0x19ac1a8870501de 0xc3c19480590eba))) (q (q (w 0x271c11e894d02ba 0xac3c586ef078a 0x1c01e80150b56 0x58200fc015032e) (w 0x1c1401fc0ef06da 0x271c11e83290cd6 0xf400f85ab078a 0x7e00a8197002a)) (q (w 0x824006403d8422 0xe5c022897d0812 0x22ec40240438b52 0x212022c75b113a) (w 0x1c0c37b86ff0e02 0x1b2c4504047815e 0x11402386e90dda 0x3418782d3013e)))) (q (q (q (w 0x10e444983f70816 0x16c44a38011136a 0xe5c00285a90086 0x5401e83c5003e) (w 0x79c546800c807b 0x16941cb83c50492 0x5600a801f007a 0x16ac0ae401f8cfe)) (q (w 0x54109801e807b 0xd141a183b8802b 0x8a411585b6803f 0x4644628254808b) (w 0xa52023c32100ba 0x1b425480fb05ae 0x91c3a18067043e 0xd7c024888100ea))) (q (q (w 0x11c08d87050dae 0x5411d83f30a82 0x1c42a87710dde 0xac40c28a44808f) (w 0x1ea440c89c3101a 0x197c11481ef0bde 0x1eac05686670cba 0x1e0c08c884104aa)) (q (w 0x19a202bc32100ba 0x1c9c140881d006a 0x188434a85c701c2 0x15ec2ac86bb0b9e) (w 0xd62b0832100ba 0x22403d82fd038d 0x99202cc007048e 0x2a4208840f01b6))))) (q (q (q (q (w 0x1e425580910ef2 0x8dc07f868f006a 0x16412e82270c92 0x1b5c0b080d30496) (w 0x158402b811b0e0a 0x54023878b0b5a 0x1e1c42a87510f06 0x1c377877106b2)) (q (w 0x1c9c4678420806b 0x173c310865d098a 0xa5c08440478642 0x1544220838708b6) (w 0x8bc10c81ab0efe 0xc0c15a83f70c1a 0x1e0c00a84150842 0x1de419085730ea2))) (q (q (w 0x234c41740578afe 0x1c9c1408031030e 0x17543dd88190c7a 0x199c32d865f0cc2) (w 0x1c74095812d00ae 0xcfc1a1826d04de 0xd741b085150a1a 0x11c3fc87d505de)) (q (w 0x1c143a383ab001e 0x1d7405787830ae6 0xd43b88787002a 0x2a0a018c6ef10aa) (w 0x92c1c5825d07ee 0xd0c0bc855501a6 0xd742bb8161067e 0x11c38287d50f52)))) (q (q (q (w 0x2bc3a883ab0642 0x8a41138561002a 0x1bbc3ae88551092 0x127c11a40578ee2) (w 0x16b402b40598ef2 0xd43c380310f16 0x15dc27f82f28063 0x17ac3338175027a)) (q (w 0x174c2ea87f90f52 0x3941fc83fd0b9e 0xd62b0805d0f26 0x15e474824b02c1) (w 0x29441183f101a1 0x34c12582390572 0x19e1a581e304b6 0x12a43bc81470c01))) (q (q (w 0x584033851f0a8a 0x1bbc2e985eb00d3 0x15141de81f680ff 0x1d0c35d80670b8e) (w 0x2162b080150af6 0x401682330571 0x1de40998071026e 0x78c12d80670a8a)) (q (w 0xdcc3fc879d02c2 0x1bbc04282270ea2 0x1c42f3806880e3 0x46c36b807f01c2) (w 0x13a43a88783006a 0xc41cc878b00ba 0x54377877110aa 0x4cc01240698e0a))))))) (q (q (q (q (q (q (w 0x45c1828390804b 0x1ca41f88823001a 0x1eac32f822700a2 0x15541a580150852) (w 0x1463a180d303c6 0x11ac15c82270465 0x180400085e7005a 0x12a43bc81470ac6)) (q (w 0x96c033851f0a8a 0x92c02883230dae 0x541b9874303c6 0x2ac05680a90ea2) (w 0x1c26d878b0ac2 0x1ca41ad866a8003 0x18042f3846b044e 0x15142548779028e))) (q (q (w 0x1d0c12d80670a3e 0x1e2c000811b0dae 0x1c054801509b6 0x1bbc03487710e0a) (w 0x1e2a000c03110aa 0x4b42e083df0aee 0x1434188871d0256 0xecc11384290a2a)) (q (w 0x1ea4177866706ba 0x9b413787f90faa 0x1e4c38685cf0baa 0x2bc274875110be) (w 0x146007877900ba 0x15e2d0823b00ad 0x19e1a1826f07bd 0xd741b08577082a)))) (q (q (q (w 0x17543ea87a90cce 0x15da034c5610b9e 0x1ea41ae836100ce 0x7440bf40678faa) (w 0x18c081801b01da 0x12dc01c81cb0096 0x76c107833300da 0x148c006401b800e)) (q (w 0x6c0b0855504b6 0x89c03484c50182 0x15c3c588490456 0x14408d87050dae) (w 0x541d5800f0ef2 0xc427488550ea2 0x43ae80af0ee2 0xdc15540018dde))) (q (q (w 0x70c2db83230b6a 0x6544f286010306 0x1fe42f586251422 0x4cc02e85cf0ba6) (w 0xc6017803a8037 0xde13b808f00a9 0xf9c01882c10ef1 0x4015878b002a)) (q (w 0x1acc3bc40398f0e 0x2a41f380310eaa 0x1e1c015878b0072 0xc600083930696) (w 0x1c1418084690c69 0xd94220845b0a3e 0x4ac12083f708ae 0x5e438e831f0fb2))))) (q (q (q (q (w 0xcfc1a1826d093a 0xd8409385770a2a 0x1f543d487bb06ba 0x3c2e785cd0ff2) (w 0xe04115822900b2 0x1e1c3a18561015e 0x264a01cc0150ea2 0x17f418085330082)) (q (w 0x45c05280828077 0xcfc54f818a8083 0x69419280410a3a 0x45c39881a70f8e) (w 0x11041b680ed0496 0x5e40324041800e 0x29a025c4a50686 0xd7431f863d0b96))) (q (q (w 0x6fc192838f0096 0xae400c80948097 0x1ac03a832b14de 0x12c36b86730956) (w 0xec220804104ba 0xdb408b80eb01de 0x1e0c1b9840b0496 0xac3c584170ea2)) (q (w 0x30438280070aaa 0x1743a18039098a 0x8a4113878700b2 0x5437780af0702) (w 0xac3c580310eba 0x5fa00cc8550002 0x1c3df4031800e 0x10600388fc8073)))) (q (q (q (w 0x9a2025c00709b5 0x1c1294051800e 0x166003866e80af 0x189a031c007039d) (w 0x1c07d4065800e 0x1c6003809a80d3 0x62003c0070379 0x215201ec001007a)) (q (w 0x28401d407f82c2 0xfc4e381170cd6 0x16ac205824b01a6 0x3c3bc807f0032) (w 0x2154377803d0eba 0x7ea000c7050002 0xd2c4ad8523031e 0x633f80008033))) (q (q (w 0xee50987c90829 0x1ea410e81270fd9 0x8a4476403d8faa 0x1fe1088000807f) (w 0xd4c0dd814b0f6d 0x143c51888528107 0xe4260806b0b0a 0x104403d806304ba)) (q (w 0x6a42ad818d07ea 0x1b4c2ce823b00c7 0xe5400287750dfe 0x1b32035c537072e) (w 0xe5c1ca873900c6 0x82c11d859d0a6e 0xfe418140638e2e 0x108451284f104de)))))) (q (q (q (q (q (w 0x197434a8a1b082a 0x61a042c3210c42 0x4b418181ab0552 0x14341a1871d0076) (w 0xd841ae826f0a2a 0x20c04287f90faa 0x1d342b9806b099a 0x6d4002800f0642)) (q (w 0xe543ac80af00ba 0x216002886c80d7 0xe0401d83f9007d 0x16c42b081ff1232) (w 0x17403580850106 0x1d341ca8759015e 0xfe40f80050642 0x3c42b811b00c5))) (q (q (w 0xc8c031406b80ba 0x23e2031c00f00d6 0x211421183450522 0x1f54312866706ba) (w 0x9bc2e785d30baa 0xdc02e870d01ca 0x20bc288814c80d7 0xc443ea867906ba)) (q (w 0x1ac15085cf0b9a 0x1ae02e870d01ca 0xfe413183df0be9 0x2114210826f0522) (w 0x158401d80371436 0x68c1ee85f48113 0x12543ca87d90686 0x1b040448319083a)))) (q (q (q (w 0x8ac03386210cba 0x1584424803b0452 0x3c03580630f12 0x1df43a7878105b2) (w 0xe543ac803f0dda 0x21ec1b0403b800a 0xec1cb8a52807f 0xd7400f88448077)) (q (w 0x173c2e987d50c4a 0x1fa00fc05d007e 0xee00080150076 0x18e36886d504f1) (w 0x199c39380d70841 0xc842e985d50c4a 0xa1c1fb81c880cf 0x14495895d0032))) (q (q (w 0x4fa00cc5370a9a 0x6406080e10152 0xd7200cc05d00ce 0x7c3ea84c51012) (w 0xc841548733008e 0xcfc3eb87328113 0x1c9c0608287071a 0x197c2ea881901c2)) (q (w 0x2241fb84210cce 0x82c190805d0e76 0x1d64057854d000a 0xf8442d40198032) (w 0x14dc002854d0032 0x206c21040199192 0x257414383f70e4e 0x226190854d1256))))) (q (q (q (q (w 0x259415c80cb0de9 0x33413688dd07ee 0x38405480c71236 0x17403380890182) (w 0x222047c34b0642 0x19e02e8067017a 0x1904493828b0c11 0x1ea442c813d007a)) (q (w 0x7d409683450686 0x1fe43ea835d0a2a 0x21404185b1015e 0xdc01f825f04de) (w 0x1743ac8047015e 0x1b4a01bc3210032 0x1d2404686d900c6 0x18841fb879d0776))) (q (q (w 0x8c0018a1b11ba 0x23ec479826d003a 0x564054811b1236 0xd2c29d808f00ce) (w 0x142a68321006e 0x207c464801900ba 0xec000801500fe 0x661f380508007)) (q (w 0x127c41b84b11231 0x20e4063401d899a 0x1bec4b281c10026 0x32009c54d0202) (w 0x64204802f07c6 0xc01d801303ce 0x743b9400d8002 0x143b5876f0ed2)))) (q (q (q (w 0x341f0855d0b52 0xc01d854d002a 0x429d800500fe 0x41f68042801b) (w 0x4e000800314a6 0xfdc366830f13f9 0x4621980110872 0x7c09288cb0989)) (q (w 0xfac20485df086e 0x1ccc057801102da 0x82c39d84cd0552 0x23240f380050b52) (w 0x5452980130b62 0x403f80030076 0x84c000881f001a 0x128400040038002))) (q (q (w 0x304045892a801b 0x9447480e10072 0x89c37a86cd11a2 0x13a401a87d10236) (w 0x158402e872f0552 0x81436640118266 0x4d401180c111ea 0x149437a801b12b6)) (q (w 0x2b4055809d11e6 0x342d880110152 0x82c39786df0e72 0x541a583950a76) (w 0x13a403f854d000a 0xc00084830b4e 0x82c39c400d8552 0x4e0bd86e28023))))))))) (q (q (q (q (q (q (q (w 0x34008c0110332 0x4001807f0906 0x23a450285b0801b 0x1bd4366805709fa) (w 0x1ccc526806b0236 0x82c39786df0e76 0xaa400885a7000a 0x1fc00a800d0286)) (q (w 0x3600080030b4e 0x82c39b85a702b9 0x5624181990023 0x4400a80130dcd) (w 0x1fbc52940118906 0x4e2d381430332 0x1b8c3f7817b0dcd 0x440a180130dca))) (q (q (w 0xc00085a7001a 0x6000821300fe 0xac3bf88770ee1 0xe0008767023e) (w 0xb44164862307b1 0x1d441ac85f2801b 0x18ec02a40118f06 0x287418783a50262)) (q (w 0x1ed421880c50186 0x443ae83a7015e 0xfdc1d7800d056a 0x133414682f70ee2) (w 0x1e0c3a8877f10ee 0x43b3893f078a 0x972006c6ef00ba 0xdac3e3807501fa)))) (q (q (q (w 0x211c29981e10dae 0x154c12584bb0402 0x1d0c016815b019e 0x1c143f585c90ea6) (w 0xea42d68545056a 0xfec1d083c9079e 0xf143c18751082e 0x1d9c001878b127e)) (q (w 0x1bbc02e80010f0e 0x12406488028023 0x4e277824b1372 0x1ea42bc82270e0a) (w 0xab42b886210dae 0xb1416882cd0592 0x563a18561078a 0x4f428b83d3087d))) (q (q (w 0x13243ca85f103ba 0x1adc32586c50c0a 0x201426584d5014e 0x158402e81bf064a) (w 0x1c064401988be 0x4c03d86730462 0x20e2003c24b0cd6 0x84043806d00e2)) (q (w 0x6436b832b000e 0xec41ff83ad078a 0x1d0c2a980150be6 0x110c1ac87710882) (w 0x1d9c3c3805d127e 0x1c143a887830002 0x1bc26a8060800f 0x661e583d1098a))))) (q (q (q (q (w 0x28741d280b700a5 0x6fc00c80c50186 0x24fc1e582b5015e 0x18200cc3d100ba) (w 0x5d40588a850376 0x2bc2e787f9027a 0x6c08e885e8037 0xf2c31585dd0032)) (q (w 0x1c3ae80af07a2 0x1e0c3a8800d0022 0x1d9c001878b127e 0x215402e80010f0e) (w 0xf3c08340078dde 0x362b083fb0792 0x13bc009806d00d1 0x4e19587050023))) (q (q (w 0x17cc1d680a30dae 0x8ac0068771002a 0x1d743a182270452 0x3c099849f0d1e) (w 0x1e2c49f80070ef2 0x1d4442a805d0006 0x1d9c3c386ef0f06 0x205a003c3c50002)) (q (w 0xc2006c2930802 0xc3c5401581da 0x85408e40038f0e 0x1d443a18207009e) (w 0x6600087670f0e 0x6200dc11d009d 0x206435d85ef0baa 0x1de435b863d0d6a)))) (q (q (q (w 0x1d4431585dd056a 0x1e1c35782f10f06 0x1de42a280010ece 0x1e1c34788548033) (w 0x27fc37780190006 0x15842bd86b90cc6 0x1d9c3c380070006 0x60407140198002)) (q (w 0x207414783750cd2 0x81c02e8215108a 0x1e0c3a88a610e86 0x1e1c18d84a50ac2) (w 0x1d0a00ec0010ece 0xf9c1bb821701e2 0x9cc05485bb0bf2 0xa1c147866904da))) (q (q (w 0x2154422881d1436 0x13c400e84cb0e3e 0x17543c1875114c2 0x1e9435d85c70bde) (w 0x1ad440c86af0f76 0x27fc3b886b70c7a 0x15842bd86b90cc6 0xc6c25280010ece)) (q (w 0x1de42a284410f0e 0x9c441e8854803b 0x1dfc00c84a5003a 0x15ec35a86710dde) (w 0x1e1c00380030ac2 0x1d7405787b88033 0x15ec35a87db0032 0x1c37780010ece)))))) (q (q (q (q (q (w 0xab200cc0030ac2 0x17bc40c8169002e 0x5e27b869d0d2e 0xc94008c0110dad) (w 0x6ec3a18017061e 0x18741f3885500ba 0x18bc3b8870509aa 0x1d4420083fb13a6)) (q (w 0x43c387670f06 0xc8400d401786b2 0x1b2440285d5064a 0x13541df81bb0bba) (w 0x24fc3f6862b056a 0x1d4400b885500ba 0x43c387670f06 0x1bbc1158229044e))) (q (q (w 0x131a00bc0190006 0x1adc3dd82f10c7a 0x5c24f87650d5e 0x1c3b387830ea2) (w 0x8a400085610f0e 0x5e00180190456 0x13bc23c80970359 0x1b5c26585530b6a)) (q (w 0x1d0c143828f04e6 0x211450d82150f7a 0x1e0c3a88855084a 0xc6c1578229044e) (w 0x1ad440c86bb0bde 0x1dc41f386b70c7a 0x15dc35c866313fe 0x1d9c3c38561094a)))) (q (q (q (w 0x15143bf84410002 0x6e00180070dde 0x298449e883d0015 0x6c3bc8271071e) (w 0x1eec40c86710c7a 0x15dc35786b50d6e 0x1e0c00b84a50636 0x1bbc2b08787000e)) (q (w 0xc00c822b0452 0x81c0f5880c8017 0x67409087430d3e 0xbc43f287ed0c5e) (w 0x12940bc85ef0f76 0x1ee42fa86430c72 0x1d7405783410172 0x64114822b0016))) (q (q (w 0x1d9c37787830ea2 0x15843c380070002 0x3a4307400b8006 0x1e541df821b0486) (w 0x1e943dd83b50e3e 0xd1c1ff85610d5e 0x17c200bc0010ece 0xffc3dd8795077e)) (q (w 0x1b5c1f380128033 0x4e1d68545042a 0x1dc400989310eb9 0x18e432d869313fe) (w 0x81c00c85e50c3e 0x20043bc82270e86 0x5c41b821d0af6 0x1e1c00386ef0f06))))) (q (q (q (q (w 0x2c1a380030ac2 0x2232005c0010ece 0x81c0aa81f102c6 0x1ec428981a10e86) (w 0x18f44dd84611162 0x1e9433c87bb0eee 0x1aec35786b70b8e 0x15843c187510af6)) (q (w 0x10041ff828d099a 0x4e000876705ee 0x6ec45b830f0021 0x1c14103805d0106) (w 0x4643b877107ce 0x17c4476831b0355 0x1bba00bc5610fda 0x4600087670022))) (q (q (w 0x19e43dd81a10f61 0x1d7405787b90c72 0x8ac3a180170022 0x100400982270452) (w 0x1d4417b828d07fe 0x1bbc00087670f06 0x1e1c00180070016 0x1b5c08d805e8007)) (q (w 0x2e0258002800f 0x90c04981510c1d 0x38409e804d00ba 0xc2403b80148023) (w 0x74c47880c90ea6 0x81a009c32d00f6 0xbf41b4826d06fe 0x78c00880a90026)))) (q (q (q (w 0x132c12081db0e86 0x1f643ca8a130dae 0x1b1c1658917028a 0x171c3d486250cb6) (w 0x192c3d285bf0baa 0xea41c2864f0c8e 0x1e0c3a8841707f6 0x1e2c2b086ef0006)) (q (w 0x43b3877f0016 0xadc19489ea8023 0x18b41418612802b 0xcbc4dc866b00e6) (w 0xaac18e869a802f 0x189409e8175142a 0x174c3fc87a510c6 0xa3407085cf0b9a))) (q (q (w 0x10f41b8401980ba 0x843bc898b03f2 0x8f44f5843907ee 0x1dfc1f385ab051a) (w 0x97411b80170037 0x1b5c00c80a900b2 0x1bbc00087670ea2 0xf9c00a878b0efe)) (q (w 0x6a00bc0030b56 0x76c19a88e9046e 0x1d0c1258207002e 0xc00887710b56) (w 0x4600087670016 0x5e3468791122d 0xb2c1aa814501bd 0x1e943dd8667027a))))))) (q (q (q (q (q (q (w 0x17342ea87f90f52 0x81c02e80e10b9e 0x158422f84e90512 0x174103401987f6) (w 0xdf432785d501c2 0xc3c187510032 0xfec08f878b0dde 0xde200cc0010ece)) (q (w 0x1a2c15a827b102a 0xa2414784f50976 0x200410e84908037 0x9b4153841f0622) (w 0x132c00982fd06d2 0x16fc36381450fb2 0x174435801b06fa 0x187c32d82cb040e))) (q (q (w 0x76c15186af0b9a 0x6436b80a9015a 0x15841fd81e3002e 0xc27487830ea2) (w 0x47c3c5845f0dde 0x420b83a90ece 0x5e00887430496 0x16400a8099033d)) (q (w 0x2041f381db0082 0x662a985ab0002 0x4400b87710e86 0x2bc53440118006) (w 0x43b380dd0dde 0xd7444b8796802f 0x173c2e687d50f4a 0x1dc42d58207098a)))) (q (q (q (w 0x2bc1a08743002e 0xc3b380110eba 0x882008c6ef0002 0x1e9431286670596) (w 0x174c2ea87f90f52 0x1d4a00bc5cf0b9a 0xbf4004866b01a2 0x1e40be80308013)) (q (w 0x24077807d021e 0x78c009800985fa 0x27ec00384cb03b6 0xa34005878b07f6) (w 0x92c06080030efe 0x1d9c37780110e86 0x1e00084170752 0x1040768309033d))) (q (q (w 0x23fa005c24b03b6 0x4a00dc3230236 0x78c125800909ba 0x9ea004c5530016) (w 0x21c34580e705ca 0x2a427a85450f76 0x245c00d87790cb6 0x1d442b083fb0066)) (q (w 0x13a400087670f06 0x1b5c377805d0006 0x47c3c582070012 0x105c1d4800708be) (w 0x1d0c06280c10006 0x43b386ef0022 0x16ac4e38a7a800f 0x19e415f81de8013))))) (q (q (q (q (w 0x19dc33685c70f4a 0x4cc273849d088e 0x843bc898b087a 0x26e4162832f0b26) (w 0xf9c00a800907ee 0x1e0c3a8877f051a 0x16ac37780010ece 0x1dc410380190006)) (q (w 0x92c0608003000e 0x1bba003c0110e86 0x1d9c14680dd10ca 0x279c21c40138002) (w 0x16ac4448a6f0012 0xc3bf80130ee2 0x443a1824b0182 0x400383a70eba))) (q (q (w 0x95c18c84948013 0x21243eb87bb0456 0x6241fd86390512 0xd0405783cd004e) (w 0x2c032401381ba 0x151c00987710b56 0x3c3bc847b0882 0x2422f8553040e)) (q (w 0x1d0c12580070eba 0x1e0c3a880110182 0x13a437780010ece 0xe33f87050006) (w 0xa002c0050e75 0x21400140078422 0x82c43b87368013 0x2400180010b86)))) (q (q (q (w 0x99a004c0031192 0x16c41ce823b03ca 0x16c2005c0030012 0x3740058009035e) (w 0x2e00080030b86 0x3e00085c30005 0x248435e804f1055 0x2324001401180ba)) (q (w 0xbdc1fb89468027 0x170c042839d07ce 0x4c00180090002 0x243ac80028013) (w 0xbdc00684508013 0x30c3fa83410ac2 0x64c00587b50e7a 0x2405780070682))) (q (q (w 0x82c001800f010a 0x23240018aa30006 0xff402d40098006 0x10cc2a4820c8017) (w 0x14001400d87ce 0x4e0948028800b 0x1d1437a804b0e65 0x56007800901ba)) (q (w 0x2c39e80170021 0x542b08005051a 0x3c1fd872f000e 0xb0c02586f48017) (w 0x107c0b585048023 0x1ea43128845061e 0x15ea00ac6470c96 0x189435d8845083e)))))) (q (q (q (q (w 0x5e0f986050b8e 0x16d44f885ff0615 0x8a411580450be2 0xdf428a80d9002e) (w 0x540cd878d1376 0x234426584d90b4e 0x1414689fb0e7a 0x46c00887450ac2)) (q (w 0x13a400180010016 0xfec39780070012 0x4c133400b801e 0x1cdc161839d07ca) (w 0x1c00480030002 0x361ce800c8003 0xfdc187839d086d 0x1ed43d085570e66))) (q (q (w 0x4639b828d00ba 0x19e43dc82e7148d 0x17342da87d50f4a 0x3943cd82770b9e) (w 0x3439980af0fea 0x4406180c50dea 0x1cf4146805d0e5e 0x169c00780070e6e)) (q (w 0x1bd2008c0030012 0xc54523400d801a 0x1f5431287b9108a 0x1fdc3c686470c96) (w 0x9dc2da85db023a 0x1ed43fa81930186 0x343998341015e 0x1cf439b85a70022)))) (q (w 0x43a28005051a 0x3c39780070012 0xa000c00b0006 0xc55180010416) (w 0x15a2001c2030003 0x187430002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h36 h44 h52 h58 h59 h63 h64 h78 h80 h92 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695513 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1393,(R u63 Z2399 63),Z3564⟩,⟨Z346,Z1758,Z2680,Z3791⟩,⟨(R u78 Z714 78),(R u101 Z1995 101),Z2906,(R Z3975 u15 15)⟩,⟨(R u21 Z1077 21),Z2201,Z3193,Z4154⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1490 85),(R (R Z2456 u44 44) u64 64),Z3653⟩,⟨(R u65 Z446 65),(R u36 Z1819 36),Z2765,Z3835⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z2028 36),(R u121 Z2935 121),(R Z4031 u60 60)⟩,⟨(R u21 Z1140 21),Z2265,(R u96 Z3305 96),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1553,(R u121 Z2516 121),Z3713⟩,⟨Z512,(R u101 Z1898 101),Z2797,Z3882⟩,⟨Z930,(R u57 Z2067 57),(R u121 Z2978 121),(R Z4061 u27 27)⟩,⟨(R Z1203 u32 32),(R u101 Z2322 101),Z3331,(R Z1203 u32 32)⟩⟩,⟨⟨Z179,(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u52 52) u59 59),Z3761⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1941 101),Z2851,Z3927⟩,⟨Z989,(R (R Z2143 u44 44) u58 58),(R u63 (R u57 Z3106 57) 63),Z4125⟩,⟨(R u121 Z1274 121),(R u78 Z2365 78),Z3501,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 (R u92 Z1426 92) 96),Z2413,Z3570⟩,⟨Z382,(R u36 Z1770 36),(R Z2696 u100 100),Z3818⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 Z1999 101),Z2911,(R Z3986 u27 27)⟩,⟨(R u21 Z1085 21),Z2218,Z3208,Z4163⟩⟩,⟨⟨(R u65 Z71 65),Z1507,(R (R Z2461 u44 44) u64 64),Z3660⟩,⟨Z459,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2769,Z3861⟩,⟨(R u85 (R u65 Z875 65) 85),Z2045,(R u121 Z2939 121),Z4045⟩,⟨(R u85 Z1159 85),(R Z2274 u100 100),(R u96 Z3309 96),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1584 96),(R (R Z2565 u52 52) u58 58),Z3719⟩,⟨Z550,(R u37 Z1907 37),Z2804,Z3886⟩,⟨Z942,(R u57 Z2080 57),(R u121 Z2982 121),Z4087⟩,⟨(R u96 Z1217 96),Z2332,Z3341,(R u96 Z1217 96)⟩⟩,⟨⟨(R u78 Z284 78),(R u101 (R u65 Z1698 65) 101),Z2630,Z3769⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1960 37),Z2859,Z3933⟩,⟨(R (R Z1015 u28 28) u52 52),Z2165,(R u63 (R u57 Z3118 57) 63),Z4133⟩,⟨Z1288,Z2369,Z3510,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R u92 Z1438 92) 96),Z2426,Z3610⟩,⟨(R Z403 u80 80),(R u36 Z1775 36),(R u37 (R u21 Z2716 21) 37),Z3825⟩,⟨(R Z772 u80 80),(R u36 Z2016 36),(R u57 Z2926 57),Z4008⟩,⟨(R u85 Z1108 85),Z2222,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 (R u78 Z1529 78) 96),(R Z2483 u80 80),Z3666⟩,⟨Z489,(R u37 Z1875 37),Z2777,Z3874⟩,⟨Z897,Z2052,(R u121 Z2943 121),(R Z4052 u27 27)⟩,⟨(R u85 Z1169 85),(R u37 Z2281 37),Z3318,(R u85 Z1169 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1596,Z2586,Z3733⟩,⟨Z556,(R u37 Z1913 37),Z2813,Z3910⟩,⟨Z969,(R u121 Z2102 121),(R u121 Z3039 121),(R Z4097 u60 60)⟩,⟨(R u96 Z1223 96),Z2346,Z3434,(R u96 Z1223 96)⟩⟩,⟨⟨(R u78 Z293 78),(R u36 Z1724 36),Z2642,Z3778⟩,⟨(R u78 Z651 78),(R u37 Z1971 37),(R (R Z2880 u52 52) u64 64),Z3938⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2169,(R Z3155 u127 127),(R Z4138 u60 60)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u78 Z2373 78),Z3517,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1449 21),Z2437,Z3620⟩,⟨(R u65 Z434 65),Z1809,(R u101 (R u85 Z2742 85) 101),Z3829⟩,⟨Z776,(R u36 Z2022 36),(R u121 Z2931 121),(R Z4018 u27 27)⟩,⟨Z1128,Z2256,Z3301,Z1128⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1541 96),(R Z2487 u80 80),Z3707⟩,⟨Z500,(R u101 Z1890 101),Z2792,Z3878⟩,⟨Z922,(R Z2060 u100 100),(R u121 Z2974 121),(R Z4057 u27 27)⟩,⟨Z1182,(R u101 Z2310 101),Z3323,Z1182⟩⟩,⟨⟨(R u36 Z159 36),(R u96 (R u92 Z1645 92) 96),Z2591,Z3756⟩,⟨Z566,(R u101 Z1936 101),(R u63 Z2824 63),Z3916⟩,⟨Z981,Z2117,(R u92 Z3091 92),Z4119⟩,⟨Z1227,Z2358,Z3470,Z1227⟩⟩,⟨⟨Z334,(R u36 Z1728 36),Z2646,Z3784⟩,⟨(R Z670 u69 69),(R u101 Z1985 101),(R (R Z2885 u52 52) u64 64),(R Z3970 u15 15)⟩,⟨(R u85 Z1066 85),(R (R Z2193 u44 44) u59 59),(R (R Z3180 u58 58) u64 64),(R Z4145 u60 60)⟩,⟨(R u92 Z1316 92),(R u63 Z2385 63),Z3524,(R u92 Z1316 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 (R u92 Z1421 92) 96),(R Z2404 u15 15),Z3566⟩,⟨(R Z349 u69 69),(R Z1760 u100 100),Z2684,Z3810⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 Z1996 101),Z2907,(R Z3977 u15 15)⟩,⟨(R u21 Z1078 21),Z2205,Z3205,(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1493 85),(R Z2457 u44 44),Z3654⟩,⟨(R u65 Z449 65),(R u36 Z1822 36),Z2766,Z3839⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2029 36),(R u121 Z2936 121),(R Z4034 u27 27)⟩,⟨(R u21 Z1144 21),Z2268,(R u96 Z3306 96),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1574 u15 15) u27 27) u32 32),Z2541,Z3715⟩,⟨Z516,(R u101 (R Z1904 u69 69) 101),Z2798,Z3883⟩,⟨Z931,(R u57 Z2070 57),(R u121 Z2979 121),(R (R Z4062 u27 27) u60 60)⟩,⟨(R Z1206 u32 32),Z2325,Z3333,(R Z1206 u32 32)⟩⟩,⟨⟨(R Z191 u100 100),(R u37 (R u1 Z1677 1) 37),(R (R Z2616 u52 52) u59 59),Z3762⟩,⟨(R (R Z590 u28 28) u44 44),Z1957,(R Z2854 u127 127),Z3929⟩,⟨Z990,Z2147,(R u57 Z3111 57),Z4128⟩,⟨(R u121 Z1277 121),Z2366,Z3505,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 (R u92 Z1427 92) 96),Z2415,Z3598⟩,⟨(R Z400 u80 80),(R u36 Z1771 36),(R Z2697 u100 100),Z3820⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 Z2000 101),(R u57 Z2923 57),Z3992⟩,⟨(R u85 Z1103 85),Z2219,Z3209,(R Z4165 u60 60)⟩⟩,⟨⟨Z87,Z1518,Z2467,Z3661⟩,⟨Z462,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2770,Z3866⟩,⟨Z883,Z2046,(R u121 Z2940 121),Z4046⟩,⟨(R u85 Z1166 85),(R Z2275 u100 100),(R u96 Z3310 96),(R u85 Z1166 85)⟩⟩,⟨⟨Z139,(R u96 Z1585 96),(R (R Z2567 u52 52) u58 58),Z3721⟩,⟨Z551,(R u37 Z1908 37),Z2806,Z3895⟩,⟨Z943,(R u121 Z2093 121),(R u121 Z3027 121),Z4088⟩,⟨Z1218,Z2335,Z3427,Z1218⟩⟩,⟨⟨(R u78 Z287 78),(R u101 (R u65 Z1703 65) 101),Z2636,Z3773⟩,⟨(R u78 Z645 78),(R u37 Z1961 37),Z2862,Z3935⟩,⟨(R u92 Z1017 92),Z2166,(R u121 Z3137 121),Z4134⟩,⟨Z1293,(R u78 Z2370 78),Z3512,Z1293⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 (R u92 Z1439 92) 96),(R Z2429 u127 127),Z3611⟩,⟨(R Z404 u80 80),Z1782,(R u37 (R u21 Z2719 21) 37),Z3826⟩,⟨(R Z773 u80 80),(R u36 Z2017 36),(R u57 Z2927 57),(R Z4011 u60 60)⟩,⟨(R u85 Z1109 85),Z2250,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u78 Z1536 78),(R Z2484 u80 80),Z3668⟩,⟨(R u78 Z492 78),(R u37 Z1879 37),Z2778,Z3875⟩,⟨Z898,Z2053,(R u121 Z2944 121),(R Z4054 u27 27)⟩,⟨(R u85 Z1170 85),(R u37 Z2287 37),Z3319,(R u85 Z1170 85)⟩⟩,⟨⟨Z155,(R u96 (R u92 Z1637 92) 96),Z2588,Z3742⟩,⟨Z557,(R u101 Z1932 101),(R u63 Z2814 63),Z3911⟩,⟨Z972,(R u121 Z2106 121),(R u121 Z3040 121),(R Z4098 u60 60)⟩,⟨Z1224,(R Z2351 u14 14),Z3436,Z1224⟩⟩,⟨⟨(R Z296 u69 69),(R u36 Z1725 36),Z2643,Z3780⟩,⟨(R u78 Z654 78),(R u37 Z1972 37),(R (R Z2881 u52 52) u64 64),(R Z3964 u15 15)⟩,⟨(R u85 Z1060 85),Z2170,Z3158,Z4139⟩,⟨(R (R Z1311 u28 28) u58 58),(R u78 Z2374 78),Z3519,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1461 21),Z2439,Z3632⟩,⟨(R u65 Z437 65),Z1811,(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨Z795,(R u36 Z2023 36),(R u121 Z2932 121),Z4023⟩,⟨(R u21 Z1130 21),Z2259,Z3302,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 (R u78 Z1542 78) 96),Z2488,Z3708⟩,⟨(R u78 Z503 78),(R u101 Z1891 101),Z2793,Z3879⟩,⟨Z925,(R Z2062 u100 100),(R u121 Z2975 121),(R Z4058 u27 27)⟩,⟨Z1189,(R u101 Z2316 101),Z3325,Z1189⟩⟩,⟨⟨(R u36 Z160 36),(R u96 (R u92 Z1650 92) 96),Z2592,Z3758⟩,⟨Z567,(R u101 Z1937 101),Z2829,(R Z3919 u15 15)⟩,⟨Z982,(R (R Z2138 u44 44) u58 58),(R u92 Z3098 92),Z4120⟩,⟨(R u96 Z1228 96),(R u78 Z2359 78),Z3471,(R u96 Z1228 96)⟩⟩,⟨⟨Z335,Z1737,Z2674,Z3786⟩,⟨(R u78 Z702 78),(R u101 Z1986 101),Z2887,(R Z3972 u15 15)⟩,⟨(R u85 Z1068 85),(R (R Z2194 u44 44) u59 59),(R (R Z3181 u58 58) u64 64),Z4146⟩,⟨(R u92 Z1328 92),(R u63 Z2388 63),Z3525,(R u92 Z1328 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1424 92),Z2409,Z3568⟩,⟨(R Z352 u69 69),(R Z1761 u100 100),Z2686,Z3816⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z1997 101),Z2909,(R (R Z3978 u15 15) u60 60)⟩,⟨(R u21 Z1080 21),Z2211,Z3206,(R Z4157 u60 60)⟩⟩,⟨⟨(R u65 Z69 65),Z1496,(R (R Z2458 u44 44) u64 64),Z3656⟩,⟨(R u65 Z450 65),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2767,Z3840⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2030 36),(R u121 Z2937 121),Z4040⟩,⟨(R u85 Z1156 85),(R Z2271 u100 100),Z3307,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1580 96),(R (R Z2562 u52 52) u58 58),Z3716⟩,⟨Z521,Z1905,Z2802,Z3884⟩,⟨Z932,(R u57 Z2074 57),(R u121 Z2980 121),(R Z4063 u27 27)⟩,⟨(R u96 Z1213 96),Z2329,Z3337,(R u96 Z1213 96)⟩⟩,⟨⟨(R Z192 u100 100),(R u37 (R u1 Z1678 1) 37),(R (R Z2618 u52 52) u59 59),Z3763⟩,⟨(R (R Z591 u28 28) u44 44),Z1958,(R Z2856 u127 127),Z3931⟩,⟨(R (R Z1013 u28 28) u52 52),Z2158,(R u57 Z3112 57),Z4129⟩,⟨(R u121 Z1280 121),Z2367,Z3508,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 (R u92 Z1433 92) 96),Z2417,Z3604⟩,⟨(R Z401 u80 80),(R u36 Z1773 36),(R Z2698 u100 100),Z3821⟩,⟨Z763,Z2009,(R u57 Z2924 57),Z4000⟩,⟨(R u85 Z1106 85),Z2220,Z3210,(R u85 Z1106 85)⟩⟩,⟨⟨Z88,(R (R Z1521 u14 14) u32 32),Z2472,Z3663⟩,⟨Z473,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2771,Z3868⟩,⟨Z894,Z2047,(R u121 Z2941 121),(R Z4047 u60 60)⟩,⟨(R u85 Z1167 85),Z2276,(R Z3311 u127 127),(R u85 Z1167 85)⟩⟩,⟨⟨Z141,(R u96 Z1587 96),Z2579,Z3722⟩,⟨Z554,(R u37 Z1910 37),(R u63 Z2811 63),(R Z3902 u27 27)⟩,⟨Z946,(R u121 Z2096 121),(R u121 Z3028 121),Z4089⟩,⟨Z1220,Z2341,Z3432,Z1220⟩⟩,⟨⟨(R u78 Z288 78),Z1712,Z2639,Z3775⟩,⟨(R u78 Z647 78),(R u37 Z1969 37),Z2863,Z3936⟩,⟨(R u92 Z1020 92),Z2167,(R u121 Z3138 121),Z4136⟩,⟨Z1294,(R u78 Z2371 78),Z3514,Z1294⟩⟩⟩,⟨⟨⟨Z35,(R u92 Z1444 92),(R Z2432 u127 127),Z3612⟩,⟨(R Z405 u80 80),Z1785,(R u37 (R u21 Z2720 21) 37),Z3827⟩,⟨(R Z774 u80 80),(R u36 Z2018 36),(R u57 Z2928 57),(R Z4012 u60 60)⟩,⟨(R u85 Z1111 85),Z2252,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1539 96),(R Z2485 u80 80),Z3670⟩,⟨Z495,(R u37 (R Z1888 u5 5) 37),Z2790,Z3876⟩,⟨Z899,Z2057,(R u121 Z2945 121),(R Z4055 u27 27)⟩,⟨(R u85 Z1171 85),Z2299,Z3321,(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u96 (R u92 Z1639 92) 96),Z2589,Z3747⟩,⟨Z558,(R u101 Z1933 101),(R u63 Z2815 63),Z3912⟩,⟨Z979,(R u121 Z2109 121),(R u121 Z3041 121),Z4099⟩,⟨(R u96 Z1225 96),(R Z2354 u14 14),Z3439,(R u96 Z1225 96)⟩⟩,⟨⟨Z331,(R u36 Z1726 36),Z2644,Z3782⟩,⟨Z656,(R u37 Z1974 37),(R Z2882 u52 52),(R (R Z3965 u15 15) u27 27)⟩,⟨(R u85 Z1061 85),Z2188,Z3178,Z4141⟩,⟨(R (R Z1312 u28 28) u58 58),(R u78 Z2375 78),Z3521,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1481 85),Z2444,Z3635⟩,⟨(R u65 Z440 65),(R Z1813 u100 100),Z2753,Z3832⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z2024 36),(R u121 Z2933 121),Z4024⟩,⟨(R u21 Z1131 21),Z2261,(R u96 Z3303 96),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u78 Z1545 78),(R u57 Z2490 57),Z3710⟩,⟨(R u78 Z504 78),(R u101 Z1894 101),Z2794,Z3880⟩,⟨Z928,(R Z2063 u100 100),(R u121 Z2976 121),(R Z4059 u27 27)⟩,⟨Z1195,(R u101 Z2317 101),Z3327,Z1195⟩⟩,⟨⟨(R u36 Z161 36),(R u96 (R Z1656 u80 80) 96),Z2593,Z3759⟩,⟨Z570,(R u101 Z1938 101),Z2838,Z3921⟩,⟨Z983,(R (R Z2140 u44 44) u58 58),Z3099,(R Z4121 u60 60)⟩,⟨(R u57 Z1242 57),Z2361,Z3472,(R u57 Z1242 57)⟩⟩,⟨⟨Z343,Z1755,Z2675,Z3787⟩,⟨(R u78 Z703 78),(R u101 Z1987 101),Z2889,(R Z3973 u15 15)⟩,⟨(R u85 Z1069 85),(R (R Z2195 u44 44) u59 59),(R Z3183 u58 58),Z4150⟩,⟨Z1339,(R u63 Z2390 63),Z3545,Z1339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 (R u92 Z1425 92) 96),Z2412,Z3569⟩,⟨Z353,Z1765,Z2691,Z3817⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 Z1998 101),Z2910,(R Z3985 u27 27)⟩,⟨(R u21 Z1081 21),Z2217,Z3207,(R Z4162 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),Z1500,(R (R Z2460 u44 44) u64 64),Z3658⟩,⟨Z455,(R (R u36 Z1840 36) u44 44),Z2768,Z3854⟩,⟨(R u85 (R u65 Z873 65) 85),Z2031,(R u121 Z2938 121),Z4042⟩,⟨(R u85 Z1158 85),(R Z2273 u100 100),(R u96 Z3308 96),(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1582 96),(R (R Z2563 u52 52) u58 58),Z3718⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 Z1906 37),Z2803,Z3885⟩,⟨Z936,(R u57 Z2076 57),(R u121 Z2981 121),Z4086⟩,⟨(R u96 Z1216 96),Z2330,Z3339,(R u96 Z1216 96)⟩⟩,⟨⟨(R Z193 u100 100),(R u101 (R u65 Z1692 65) 101),(R (R Z2619 u52 52) u59 59),Z3764⟩,⟨(R u92 Z607 92),(R u37 Z1959 37),(R Z2858 u127 127),Z3932⟩,⟨(R (R Z1014 u28 28) u52 52),Z2164,(R u63 (R u57 Z3117 57) 63),(R Z4130 u60 60)⟩,⟨Z1282,(R u78 Z2368 78),Z3509,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1435 92),Z2421,Z3608⟩,⟨Z402,(R u36 Z1774 36),(R u37 (R u21 Z2710 21) 37),Z3823⟩,⟨(R Z771 u80 80),Z2011,(R u57 Z2925 57),Z4002⟩,⟨(R u85 Z1107 85),Z2221,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1524 u14 14) u32 32),Z2482,Z3665⟩,⟨Z475,(R u37 Z1873 37),Z2776,Z3873⟩,⟨Z896,Z2051,(R u121 Z2942 121),(R Z4051 u27 27)⟩,⟨(R u85 Z1168 85),(R u37 Z2278 37),Z3317,(R u85 Z1168 85)⟩⟩,⟨⟨Z149,Z1591,Z2580,Z3724⟩,⟨Z555,(R u37 Z1911 37),Z2812,Z3907⟩,⟨(R Z962 u27 27),(R u121 Z2100 121),(R u121 Z3029 121),Z4095⟩,⟨(R u96 Z1222 96),Z2343,Z3433,(R u96 Z1222 96)⟩⟩,⟨⟨(R u78 Z291 78),(R u36 Z1723 36),Z2641,Z3776⟩,⟨(R u78 Z648 78),(R u37 Z1970 37),Z2875,(R Z3937 u60 60)⟩,⟨Z1038,Z2168,(R u121 Z3150 121),Z4137⟩,⟨Z1305,Z2372,Z3515,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1447,Z2435,Z3613⟩,⟨Z406,Z1808,(R u101 (R u85 Z2736 85) 101),Z3828⟩,⟨(R Z775 u80 80),Z2019,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4017⟩,⟨(R u85 Z1112 85),Z2255,(R u63 (R Z3237 u59 59) 63),(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 (R u78 Z1540 78) 96),(R Z2486 u80 80),Z3680⟩,⟨(R u78 Z498 78),(R u101 Z1889 101),Z2791,Z3877⟩,⟨Z903,(R Z2058 u100 100),(R u121 Z2973 121),(R Z4056 u27 27)⟩,⟨Z1180,(R u101 Z2304 101),Z3322,Z1180⟩⟩,⟨⟨Z158,(R u96 (R u92 Z1643 92) 96),Z2590,Z3752⟩,⟨Z565,(R u101 Z1934 101),(R u63 Z2823 63),(R Z3915 u60 60)⟩,⟨Z980,Z2112,(R u92 Z3088 92),Z4117⟩,⟨(R u96 Z1226 96),Z2356,Z3443,(R u96 Z1226 96)⟩⟩,⟨⟨Z332,(R u36 Z1727 36),Z2645,Z3783⟩,⟨Z660,Z1983,(R (R Z2884 u52 52) u64 64),(R Z3967 u15 15)⟩,⟨(R u85 Z1062 85),(R (R Z2191 u44 44) u59 59),(R (R Z3179 u58 58) u64 64),Z4143⟩,⟨(R (R Z1314 u28 28) u58 58),Z2382,Z3522,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1487 85),Z2450,Z3652⟩,⟨(R u65 Z443 65),(R Z1814 u100 100),Z2764,Z3833⟩,⟨(R u21 (R u1 Z842 1) 21),Z2025,(R u121 Z2934 121),Z4025⟩,⟨(R u21 Z1133 21),Z2262,Z3304,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u78 Z1546 78),Z2511,Z3712⟩,⟨Z509,(R u101 Z1895 101),Z2796,Z3881⟩,⟨Z929,Z2064,(R u121 Z2977 121),(R Z4060 u27 27)⟩,⟨Z1201,(R u101 Z2320 101),Z3328,Z1201⟩⟩,⟨⟨Z173,(R u37 (R u1 Z1666 1) 37),Z2594,Z3760⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1939 101),Z2839,(R Z3924 u27 27)⟩,⟨Z985,(R (R Z2141 u44 44) u58 58),Z3105,Z4122⟩,⟨(R u57 Z1245 57),(R u78 Z2362 78),Z3500,(R u57 Z1245 57)⟩⟩,⟨⟨Z344,Z1756,Z2678,Z3789⟩,⟨(R u78 Z705 78),(R u101 Z1988 101),Z2897,(R Z3974 u15 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2198,Z3186,(R Z4151 u60 60)⟩,⟨(R u92 Z1369 92),(R u63 Z2394 63),Z3563,(R u92 Z1369 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
