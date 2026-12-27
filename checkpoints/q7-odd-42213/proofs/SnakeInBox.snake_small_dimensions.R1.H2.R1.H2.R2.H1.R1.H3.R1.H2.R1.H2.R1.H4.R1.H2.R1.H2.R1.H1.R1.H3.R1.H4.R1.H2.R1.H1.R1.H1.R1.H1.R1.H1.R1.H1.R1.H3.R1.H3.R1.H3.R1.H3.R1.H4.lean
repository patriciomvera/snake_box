import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2466317 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879702671) (lf 1585320401457250336) (lf 3539321)) (node (lf 13758505101) (lf 1859779) (lf 132507192058031) (lf 11274838056)) (node (lf 1261025489527668744) (lf 7449747535) (lf 17249009904) (lf 1261025489527668744)) (node (lf 2751766533) (lf 1761367) (lf 3195211) (lf 2751766533))) (node (node (lf 2483200005) (lf 132503030849705) (lf 59930162274341) (lf 83572547584016)) (node (lf 5570207763) (lf 1630279) (lf 141303419117745) (lf 15033983072)) (node (lf 10403094669) (lf 12396716465226540220432) (lf 3178761) (lf 10403094669)) (node (lf 127005338443943) (lf 14967087323) (lf 3408215) (lf 127005338443943))) (node (node (lf 4765048839) (lf 20804059158) (lf 131407143297191) (lf 117657945423896)) (node (lf 5704458261) (lf 14027382981) (lf 1859763) (lf 15772319828)) (node (lf 105014031999119) (lf 8855446076609906966672) (lf 3424553) (lf 105014031999119)) (node (lf 792726454291169416) (lf 123709890928845) (lf 3309923) (lf 792726454291169416))) (node (node (lf 9731907719) (lf 9224227824150620029082) (lf 7584194661) (lf 1294443)) (node (lf 5838659603) (lf 1053962173398220994) (lf 140754200477940) (lf 126459138850916)) (node (lf 15100813471) (lf 1744981) (lf 3506487) (lf 15100813471)) (node (lf 3288703013) (lf 123710025162959) (lf 3375473) (lf 3288703013)))) (node (node (node (lf 1204357) (lf 16040452263) (lf 1013431976714698912) (lf 3391869)) (node (lf 113810124972175) (lf 11953868503918561476612) (lf 1076488969238724782) (lf 123156577386536)) (node (lf 828750302635278484) (lf 14027448519) (lf 3187075) (lf 828750302635278484)) (node (lf 6778298373) (lf 1540282755446259734) (lf 3342667) (lf 6778298373))) (node (node (lf 13221568645) (lf 797232803100295312) (lf 130307497435301) (lf 13087408144)) (node (lf 12013707411) (lf 12027736546106338197510) (lf 1153054011731607728) (lf 1925187)) (node (lf 12684796045) (lf 132506252353743) (lf 3277079) (lf 12684796045)) (node (lf 1035923583015338118) (lf 14698569883) (lf 3178845) (lf 1035923583015338118))) (node (node (lf 13355835527) (lf 16644513944) (lf 1108012517094375590) (lf 10201423896)) (node (lf 117108257235091) (lf 114362498449544) (lf 16443547861) (lf 125358687682646)) (node (lf 7010483411371519295630) (lf 5704933395) (lf 3309867) (lf 7010483411371519295630)) (node (lf 385069) (lf 1008927827197329612) (lf 3424613) (lf 385069))) (node (node (lf 84122371432581) (lf 2621472) (lf 110016382146554406048989228) (lf 11275624488)) (node (lf 118207768879251) (lf 7315497029) (lf 16846119099) (lf 136354743648356)) (node (lf 10805780625) (lf 1531274456545771588) (lf 3375425) (lf 10805780625)) (node (lf 12685025453) (lf 122609976598687) (lf 3482023) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 3288719401) (lf 1153045214430625952) (lf 3506557)) (node (lf 6493974569610265067656) (lf 13758931077) (lf 62129856716849) (lf 15771959336)) (node (lf 155037179535378) (lf 16040714439) (lf 3260675) (lf 155037179535378)) (node (lf 774711505958748292) (lf 1108003719927611542) (lf 3162451) (lf 774711505958748292))) (node (node (lf 13221798021) (lf 102266595197074) (lf 1099004218327990436) (lf 125353990062096)) (node (lf 14161240211) (lf 15503909063) (lf 2023669) (lf 16107724912)) (node (lf 846764701211852940) (lf 14027432081) (lf 3490073) (lf 846764701211852940)) (node (lf 1333088032240467976) (lf 6241869909) (lf 3408225) (lf 1333088032240467976))) (node (node (lf 7305658333200028598407) (lf 12685107379) (lf 893035) (lf 1335454)) (node (lf 117108257235077) (lf 13960249480) (lf 2039929) (lf 131955757547606)) (node (lf 8191210140627843072142) (lf 102157552558725185994768402) (lf 3391797) (lf 8191210140627843072142)) (node (lf 1925293) (lf 53332690001999) (lf 3408231) (lf 1925293))) (node (node (lf 11342520453) (lf 1597507) (lf 1067481769849749676) (lf 14362632278)) (node (lf 118208171532435) (lf 15906513101) (lf 3113052) (lf 136354877866086)) (node (lf 303139) (lf 1531274456545656852) (lf 3522881) (lf 303139)) (node (lf 15906218149) (lf 1008928926440472734) (lf 3424627) (lf 15906218149)))) (node (node (node (lf 873787397950718084) (lf 7583703081) (lf 15504023779) (lf 3408255)) (node (lf 7674638256168252850312) (lf 125908377247941) (lf 141303419363565) (lf 14228676692)) (node (lf 14698143899) (lf 1712209) (lf 3416479) (lf 14698143899)) (node (lf 6912548903) (lf 6376104027) (lf 3424597) (lf 6912548903))) (node (node (lf 2617319431) (lf 20669825044) (lf 1612349146651181126) (lf 10939990040)) (node (lf 46730922074131) (lf 118211393151111) (lf 2056439) (lf 123159530176596)) (node (lf 990895282853150860) (lf 16175079633) (lf 3309861) (lf 990895282853150860)) (node (lf 101716705222821) (lf 12839366271999406669900) (lf 3514795) (lf 101716705222821))) (node (node (lf 22541666164741) (lf 12819325083) (lf 1958123) (lf 14362591318)) (node (lf 47830433718291) (lf 1794253) (lf 3080313) (lf 15033262176)) (node (lf 6509830169) (lf 14698602707) (lf 3359031) (lf 6509830169)) (node (lf 1532067) (lf 6376054863) (lf 3309933) (lf 1532067))) (node (node (lf 11342651529) (lf 811075) (lf 7584210991) (lf 1335403)) (node (lf 18143619768341) (lf 15906611405) (lf 3129454) (lf 16644923512)) (node (lf 1368227) (lf 1098999269653364884) (lf 3211591) (lf 1368227)) (node (lf 7449485359) (lf 53332690051105) (lf 3408249) (lf 7449485359))))) (node (node (node (node (lf 155655) (lf 16040468655) (lf 1585320401323032608) (lf 3187075)) (node (lf 918828891648401540) (lf 1613893) (lf 131407143362735) (lf 13087604776)) (node (lf 84122774184073) (lf 6375989319) (lf 17249009888) (lf 84122774184073)) (node (lf 6778331173) (lf 1540282755446358086) (lf 3244363) (lf 6778331173))) (node (node (lf 4630683653) (lf 132503030849681) (lf 1603340847750594628) (lf 10604380176)) (node (lf 10109185061857406386195) (lf 56630687948871) (lf 1153054011731837136) (lf 15301640259)) (node (lf 12684845197) (lf 15101206735) (lf 3358995) (lf 12684845197)) (node (lf 127004935774343) (lf 16846135515) (lf 3424599) (lf 127004935774343))) (node (node (lf 10134560903) (lf 136901614182553) (lf 1108016365720846534) (lf 123155503644696)) (node (lf 5704425477) (lf 13356277897) (lf 9224480056518695862450) (lf 131955623329876)) (node (lf 122606218043535) (lf 1728595) (lf 3457321) (lf 122606218043535)) (node (lf 828755251310133384) (lf 15101305045) (lf 3342691) (lf 828755251310133384))) (node (node (lf 92919001325703) (lf 12685099180) (lf 7584194637) (lf 1925278)) (node (lf 5838659591) (lf 1679437) (lf 136905708437688) (lf 15301697636)) (node (lf 88521357598865) (lf 51132995624981) (lf 3522871) (lf 88521357598865)) (node (lf 7315267629) (lf 123710025162911) (lf 3408241) (lf 7315267629)))) (node (node (node (lf 1335429) (lf 16040583343) (lf 1153045214564941984) (lf 3416479)) (node (lf 113810124955783) (lf 11953940561512599404548) (lf 1974385) (lf 125355600674856)) (node (lf 828746454143238280) (lf 14966989007) (lf 3195139) (lf 828746454143238280)) (node (lf 88255274378863047984037892) (lf 1108007568553951430) (lf 3211601) (lf 88255274378863047984037892))) (node (node (lf 11074117765) (lf 1080961229026328744) (lf 1099008066820260036) (lf 116557896908816)) (node (lf 14161191059) (lf 14430101703) (lf 1153054011597390000) (lf 1597547)) (node (lf 14832279693) (lf 123709085573265) (lf 3375385) (lf 14832279693)) (node (lf 1384489) (lf 9224371956933029675162) (lf 3211615) (lf 1384489))) (node (node (lf 11208417415) (lf 1531963) (lf 1108016365720617126) (lf 15771828248)) (node (lf 14295408787) (lf 114362498449544) (lf 16712130791) (lf 126458199326806)) (node (lf 8191075032088930599054) (lf 6107619411) (lf 3326251) (lf 8191075032088930599054)) (node (lf 10994736881380318609442) (lf 1826911) (lf 3457381) (lf 10994736881380318609442))) (node (node (lf 9731907717) (lf 21475229728) (lf 132507057823949) (lf 1335363)) (node (lf 87421443301511) (lf 7315628109) (lf 138004414546106) (lf 15435915366)) (node (lf 15100813465) (lf 1531274456545771540) (lf 3408193) (lf 15100813465)) (node (lf 15906250925) (lf 1008928926708973774) (lf 3539313) (lf 15906250925)))) (node (node (node (lf 1597575) (lf 7583703087) (lf 1859683) (lf 3539325)) (node (lf 7674566190327676371080) (lf 15369674949) (lf 1657386792662171728) (lf 131952670539816)) (node (lf 155037179789339) (lf 16040845519) (lf 3293443) (lf 155037179789339)) (node (lf 1026915284114751620) (lf 1108007568553853078) (lf 3342675) (lf 1026915284114751620))) (node (node (lf 7231862348606289805445) (lf 2523172) (lf 1099008066820014244) (lf 131951059927056)) (node (lf 7748434236364146507923) (lf 14430036103) (lf 2056437) (lf 16643981379)) (node (lf 990879889287708812) (lf 132506252353741) (lf 3522841) (lf 990879889287708812)) (node (lf 101716168335525) (lf 6510321749) (lf 3440993) (lf 101716168335525))) (node (node (lf 1122313) (lf 12685107355) (lf 909419) (lf 11275583528)) (node (lf 14295408773) (lf 12175328519692063703106) (lf 3080313) (lf 136353804124246)) (node (lf 1318945) (lf 14430150867) (lf 3424565) (lf 1318945)) (node (lf 1433763) (lf 6510338135) (lf 3424615) (lf 1433763))) (node (node (lf 92919001391241) (lf 565315) (lf 1957999) (lf 15033720928)) (node (lf 118208171532423) (lf 14832738501) (lf 25502253148) (lf 16107044971)) (node (lf 319523) (lf 134705007206549) (lf 3547567) (lf 319523)) (node (lf 15906349229) (lf 1004422578034032798) (lf 3539315) (lf 15906349229)))) (node (node (node (lf 1409359877) (lf 7583703057) (lf 8634112179769926238370) (lf 3441023)) (node (lf 7674638256168252833928) (lf 117111747289221) (lf 141303419363537) (lf 14362001475)) (node (lf 14698111123) (lf 62128917192783) (lf 3449251) (lf 14698111123)) (node (lf 6912598055) (lf 6241869907) (lf 3473749) (lf 6912598055))) (node (node (lf 4764803079) (lf 2539558) (lf 1612349146651181094) (lf 92369177608216)) (node (lf 5704425491) (lf 127007486173319) (lf 2023651) (lf 125358553464916)) (node (lf 105014032031895) (lf 15101206673) (lf 3309863) (lf 105014032031895)) (node (lf 101716168319113) (lf 123709890978005) (lf 3539297) (lf 101716168319113))) (node (node (lf 22541666230281) (lf 16845889723) (lf 1925347) (lf 15033679968)) (node (lf 1677910023) (lf 1695939) (lf 3080313) (lf 15772418144)) (node (lf 6509830161) (lf 14430134419) (lf 3408183) (lf 6509830161)) (node (lf 1925307) (lf 12913153249393756520526) (lf 3211631) (lf 1925307))) (node (node (lf 6198790635083801870468) (lf 1614019) (lf 7449927759) (lf 1925283)) (node (lf 1261025489527685140) (lf 15906480269) (lf 3129438) (lf 136355548954736)) (node (lf 1466531) (lf 1098995421161226388) (lf 3227975) (lf 1466531)) (node (lf 7449468967) (lf 53332689952801) (lf 3424633) (lf 7449468967))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819226791) (lf 141302345490641) (lf 3219847)) (node (lf 87420906365063) (lf 55531042086981) (lf 1080995317913796814) (lf 116559507521576)) (node (lf 6789122479188201341064) (lf 7449731143) (lf 17248944352) (lf 6789122479188201341064)) (node (lf 55528088969221) (lf 1540282755446358038) (lf 3260747) (lf 55528088969221))) (node (node (lf 10000343173) (lf 132503030833297) (lf 1603340847750594596) (lf 10939924496)) (node (lf 10134659219) (lf 56630687883271) (lf 1153054011731837104) (lf 15302418532)) (node (lf 14832328845) (lf 16174948559) (lf 3178773) (lf 14832328845)) (node (lf 127005338427527) (lf 14832853147) (lf 3490135) (lf 127005338427527))) (node (node (lf 11208302727) (lf 12416516248) (lf 1108016365720846502) (lf 125354526933016)) (node (lf 10182981044251920580612) (lf 14027382921) (lf 16712114405) (lf 136353669906516)) (node (lf 122608365592727) (lf 5839167571) (lf 3522857) (lf 122608365592727)) (node (lf 828759099802173576) (lf 15101305037) (lf 3375461) (lf 828759099802173576))) (node (node (lf 10268778631) (lf 12819316910) (lf 7584194605) (lf 16107421808)) (node (lf 10256777027746147745798) (lf 5436448837) (lf 140754200477880) (lf 15772450916)) (node (lf 123705863954585) (lf 46734814781461) (lf 3359035) (lf 123705863954585)) (node (lf 7315234853) (lf 123710025097375) (lf 3441009) (lf 7315234853)))) (node (node (node (lf 1597573) (lf 8781505959783715618958) (lf 9445746397716005126304) (lf 3441021)) (node (lf 114908697043081) (lf 14295867589) (lf 62129856946257) (lf 126455112319016)) (node (lf 828750302635278472) (lf 16040730831) (lf 3227907) (lf 828750302635278472)) (node (lf 125905692598437) (lf 999917328870719638) (lf 3244369) (lf 125905692598437))) (node (node (lf 13221601413) (lf 1080961229026328720) (lf 1099008066820260004) (lf 117657408552976)) (node (lf 12013723795) (lf 15503843527) (lf 811091) (lf 1925315)) (node (lf 14832607381) (lf 15101206733) (lf 3408153) (lf 14832607381)) (node (lf 26940786663461) (lf 1810525) (lf 3318163) (lf 26940786663461))) (node (node (lf 13355901063) (lf 21072666650) (lf 9076870067985174806694) (lf 131951596797976)) (node (lf 10268876933) (lf 13289160840) (lf 16712130775) (lf 14362173526)) (node (lf 8191210140627843104918) (lf 5839151123) (lf 3211569) (lf 8191210140627843104918)) (node (lf 1433773) (lf 53332690034775) (lf 3539301) (lf 1433773))) (node (node (lf 92919001325701) (lf 21475229728) (lf 132507057823917) (lf 1597603)) (node (lf 118208171548823) (lf 14027432133) (lf 25502253148) (lf 15772467302)) (node (lf 15100813457) (lf 1531270608053633044) (lf 3440961) (lf 15100813457)) (node (lf 12684992677) (lf 1008928926708973726) (lf 3359091) (lf 12684992677)))) (node (node (node (lf 1335443) (lf 7583703085) (lf 6913040483) (lf 3359103)) (node (lf 7674638247921714299016) (lf 14295801989) (lf 1657386792662171696) (lf 136350717116456)) (node (lf 10671579283) (lf 14966972559) (lf 3326211) (lf 10671579283)) (node (lf 1368103) (lf 9076798001593970114710) (lf 3375445) (lf 1368103))) (node (node (lf 1105927) (lf 2523156) (lf 1892455) (lf 136349106503696)) (node (lf 1220629) (lf 15503777927) (lf 2007267) (lf 16644595832)) (node (lf 990895282853200020) (lf 123709085556881) (lf 3195163) (lf 990895282853200020)) (node (lf 101716705222823) (lf 6510321741) (lf 3473761) (lf 101716705222823))) (node (node (lf 13745036271623) (lf 16845873339) (lf 876643) (lf 1597598)) (node (lf 1237015) (lf 1695949) (lf 3080313) (lf 125359358771296)) (node (lf 2214797329) (lf 14698586323) (lf 3506485) (lf 2214797329)) (node (lf 1532079) (lf 6510338127) (lf 3457383) (lf 1532079))) (node (node (lf 10268844169) (lf 581699) (lf 7584211047) (lf 15302156388)) (node (lf 711652314142883974) (lf 15906480325) (lf 25502253148) (lf 16108052592)) (node (lf 811043) (lf 1098999269653364932) (lf 3178821) (lf 811043)) (node (lf 15906218125) (lf 1843297) (lf 3252619) (lf 15906218125)))) (node (node (node (lf 2483101701) (lf 91882494582086001678942224) (lf 1876069) (lf 3506559)) (node (lf 1204243) (lf 125908377182341) (lf 141303419363505) (lf 14362894422)) (node (lf 102815008776339) (lf 62128917192781) (lf 3547567) (lf 102815008776339)) (node (lf 6912532487) (lf 6376087635) (lf 3490133) (lf 6912532487))) (node (node (lf 2617434119) (lf 2539542) (lf 1612345298024710182) (lf 13087473688)) (node (lf 1677893637) (lf 127008023044231) (lf 2023635) (lf 126458065109076)) (node (lf 105014032031887) (lf 16174948497) (lf 3375401) (lf 105014032031887)) (node (lf 101716705222793) (lf 15101305051) (lf 3162467) (lf 101716705222793))) (node (node (lf 9740061023700435124228) (lf 12550824091) (lf 2056427) (lf 15302115428)) (node (lf 47830433718279) (lf 1794255) (lf 141303956299961) (lf 131956428636256)) (node (lf 10805829785) (lf 14698569875) (lf 3424567) (lf 10805829785)) (node (lf 1053944579064430754) (lf 123710025195735) (lf 3285391) (lf 1053944579064430754))) (node (node (lf 9731940485) (lf 1630403) (lf 110620845065368920025317422) (lf 16107462768)) (node (lf 1261021641035644936) (lf 1695823) (lf 25636487262) (lf 1261021641035644936)) (node (lf 1859747) (lf 9003002017000365523092) (lf 3342663) (lf 1859747)) (node (lf 11879702695) (lf 1585320401457348688) (lf 3449251) (lf 11879702695))))) (node (node (node (node (lf 1106053) (lf 11745419407) (lf 1153045214564942032) (lf 3375485)) (node (lf 96217938927759) (lf 55531042021381) (lf 1080995317913600174) (lf 117659019165736)) (node (lf 720660063086346376) (lf 7449862223) (lf 3162371) (lf 720660063086346376)) (node (lf 6778363941) (lf 1540278906820018198) (lf 3293515) (lf 6778363941))) (node (node (lf 11074084997) (lf 132503030800529) (lf 1603336999258325028) (lf 92368640737296)) (node (lf 10403094675) (lf 12027664488512300269574) (lf 1085498367919390896) (lf 15436636262)) (node (lf 10805747853) (lf 14027448465) (lf 3293461) (lf 10805747853)) (node (lf 783718705347707014) (lf 14967070875) (lf 3539287) (lf 783718705347707014))) (node (node (lf 13355786375) (lf 16644513960) (lf 1071983720075411622) (lf 126454038577176)) (node (lf 10268876947) (lf 13960265924) (lf 16712114389) (lf 123159664394326)) (node (lf 122608365592719) (lf 6107603027) (lf 3195179) (lf 122608365592719)) (node (lf 828759099802157192) (lf 14832804045) (lf 3391845) (lf 828759099802157192))) (node (node (lf 11342520455) (lf 2621488) (lf 7315693645) (lf 16644292728)) (node (lf 87421443301523) (lf 6241755205) (lf 140754200461496) (lf 131956697071716)) (node (lf 123705863954577) (lf 51132995510293) (lf 3391803) (lf 123705863954577)) (node (lf 11879686309) (lf 122610245099679) (lf 3457393) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 1450033) (lf 1153045214564843680) (lf 3473789)) (node (lf 114910844559501) (lf 15369609413) (lf 62129856946225) (lf 11275165736)) (node (lf 828750302635262088) (lf 14966972615) (lf 3252619) (lf 828750302635262088)) (node (lf 125905424130181) (lf 1108007568553951382) (lf 3342673) (lf 125905424130181))) (node (node (lf 13221666949) (lf 12550824083) (lf 1062975421309026468) (lf 123154966773776)) (node (lf 12013756563) (lf 13893165191) (lf 24831082578) (lf 16107044931)) (node (lf 14832607373) (lf 16174948557) (lf 3424537) (lf 14832607373)) (node (lf 1333091880732508196) (lf 6510321755) (lf 3375457) (lf 1333091880732508196))) (node (node (lf 13356032135) (lf 12819341499) (lf 1925227) (lf 136349643374616)) (node (lf 14295441557) (lf 13960265864) (lf 16577781975) (lf 15772336214)) (node (lf 8191210140627843104910) (lf 6107586579) (lf 3375413) (lf 8191210140627843104910)) (node (lf 1417379) (lf 6510338139) (lf 3359079) (lf 1417379))) (node (node (lf 10268778629) (lf 21475229728) (lf 1080994218401956012) (lf 14228414548)) (node (lf 118207768879239) (lf 14832771277) (lf 3113068) (lf 131956831289446)) (node (lf 123705863905425) (lf 12544200348022960848916) (lf 3506497) (lf 123705863905425)) (node (lf 11611185293) (lf 1008928926708908190) (lf 3391859) (lf 11611185293)))) (node (node (node (lf 1597587) (lf 3288670225) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 7674638256168252850316) (lf 15369543813) (lf 1657386792527724592) (lf 14227767363)) (node (lf 12550660251) (lf 8781650092566125265038) (lf 3350935) (lf 12550660251)) (node (lf 2751782919) (lf 1794139) (lf 3391829) (lf 2751782919))) (node (node (lf 1543577607) (lf 20669825044) (lf 61029808136231) (lf 10604445720)) (node (lf 1677893651) (lf 127008023109831) (lf 2007251) (lf 117661971955796)) (node (lf 990895282853200012) (lf 132505178579089) (lf 3277083) (lf 990895282853200012)) (node (lf 101716168335497) (lf 6241820749) (lf 3490145) (lf 101716168335497))) (node (node (lf 22541666164743) (lf 12819325107) (lf 1941739) (lf 14228373588)) (node (lf 1677910035) (lf 1679555) (lf 3080313) (lf 126458870415456)) (node (lf 53328528744465) (lf 14295916691) (lf 3522869) (lf 53328528744465)) (node (lf 1925295) (lf 6376087639) (lf 3506535) (lf 1925295))) (node (node (lf 11342585993) (lf 680003) (lf 7584211023) (lf 15436374118)) (node (lf 1253401) (lf 13758931085) (lf 25636487262) (lf 16643981419)) (node (lf 1351843) (lf 990909030104334484) (lf 3227973) (lf 1351843)) (node (lf 3288719399) (lf 53332690051153) (lf 3375481) (lf 3288719399)))) (node (node (node (lf 4630585349) (lf 97318524493969) (lf 59930162520101) (lf 3539327)) (node (lf 1543675923) (lf 8412670172895966150788) (lf 141303419347153) (lf 15033172035)) (node (lf 981886983952621714) (lf 62128917192721) (lf 3383707) (lf 981886983952621714)) (node (lf 88859811084653856798556166) (lf 6376087579) (lf 3359063) (lf 88859811084653856798556166))) (node (node (lf 4764917767) (lf 20804059158) (lf 1612349146650951718) (lf 116558433779736)) (node (lf 46730922074117) (lf 8486466157489704943750) (lf 1859795) (lf 14227955796)) (node (lf 122606218076303) (lf 132506252353681) (lf 3408169) (lf 122606218076303)) (node (lf 828759099802173604) (lf 14832853205) (lf 3228003) (lf 828759099802173604))) (node (node (lf 84122371432583) (lf 16845856923) (lf 1941613) (lf 15436333158)) (node (lf 5838675991) (lf 1794243) (lf 141303956283577) (lf 136354475212896)) (node (lf 10805829777) (lf 8043744303020015894674) (lf 3473719) (lf 10805829777)) (node (lf 1417261) (lf 123710025195679) (lf 3342703) (lf 1417261))) (node (node (lf 11611021453) (lf 1728707) (lf 132507192058063) (lf 16644333688)) (node (lf 1261025489527685128) (lf 5436465223) (lf 141303956250849) (lf 1261025489527685128)) (node (lf 1351717) (lf 1098999269653250196) (lf 3162443) (lf 1351717)) (node (lf 12819243183) (lf 1585320401457348640) (lf 3506553) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bf615183d10705 0x1bfe29785fd0b65 0x4c2380c3450709 0xc5a381c1ed03de) (w 0x47c1f28151009a 0x47e0ea81ff0406 0x1c16032806f0031 0x20a2e3c60b0b8d)) (q (w 0x30411a408385ee 0x1c1e30b859e85ef 0x1822384c6170ab1 0x1c362d8870b8c16) (w 0x10be21784b50865 0x13e2219c0df01f5 0x186c27d470f88ea 0x1c4e2d187118a36))) (q (q (w 0xdde1bf84b706ed 0x18521bfc22f04c9 0x1c5e30387158c2e 0x1c6607380eb0031) (w 0xe361c684bd0725 0xdea1c9c3e10556 0x1c2c2f1471b852a 0x4322f1c49309da)) (q (w 0x185c2fb471d82ca 0x136238fc4d70c2a 0x16cc28dc51b0bf6 0x167c30b85948b67) (w 0x1c8e305856a8e43 0x139e27384b109c9 0x16ba392c6050b01 0x1ca630a87278c2e)))) (q (q (q (w 0x17b628f85ed095d 0x13ea395c4c709c1 0x1cb62b4851f0c2a 0x153a2a9c5fd0aa5) (w 0x182c2cb472f8e12 0x167a398c5b10b2f 0x153a393c3830e4e 0xac422447338a3e)) (q (w 0x16de2dc85b68e6b 0x9ac20087378ade 0x1ce6391855084d7 0x1cee28c8551046d) (w 0x166239ec2b10721 0xf8c1c745998bfa 0x1d0614683748e7f 0x1d0e28c85f909b1))) (q (q (w 0x15a23a2c2b30719 0x146c2b647478c2e 0xce4167474984da 0x14d630285348e97) (w 0x15a23a6c6170c0d 0x154c11c474f8e12 0x1d0c2a847518ada 0xa341bb4743846e)) (q (w 0x173c30b85e08ea7 0x15242d685868bc3 0x622a4c1cb05a6 0x145c2a547558566) (w 0x182c2fc454b8396 0xd4c1bc47578aa2 0x1d6e0ae81068eb3 0xb3a3aec47509f9))))) (q (q (q (q (w 0x15423afc2cd05da 0x1ad400c47618c16 0x16e42aa46b58cfe 0x17a42cd47638b3a) (w 0x109c1b6859b8b96 0x1d9e3a386148ecb 0x1d522cec5b90b39 0x57432d475584fa)) (q (w 0x5e40e1476982d6 0x17f42fd476b82ee 0x1d123b7c56d0edb 0xf8c1c6477187ba) (w 0x1dd630b85ce8ee7 0x623bbc3e30ca5 0x68c0e24779818e 0x1df618884888ef7))) (q (q (w 0xb823bfc2f50945 0xc3c3c0c3a105e6 0xeaa3c1c40f0822 0x6208dc35d0236) (w 0x3a432ac6510caa 0x19623c2c0ed01de 0x1e14338869d0e32 0x19bc38c86568f0f)) (q (w 0x1d3c13447198d32 0x154e2a9860c8e9f 0x13c23c4c5fd0c19 0x15ac13445538aa6) (w 0x8d43c5c5510a32 0x1e3e1d184c28f1b 0xdda3c8c3c70ea5 0x1c1414682d105de)))) (q (q (q (w 0x1c161aa835705c2 0xb0423884a70a09 0x1c141bd828d0526 0x32400c470584fa) (w 0x9f4382879381a2 0x1de606687788e0b 0x8ca3cac075020d 0x90c34381830aa6)) (q (w 0x1adc1d984c50d92 0x54c1374797898e 0x14c1684799841e 0x1e2c119479b8632) (w 0xdec3c083788f17 0x1c5c27747818f26 0x1e7638486068f27 0x1e061a98781071d))) (q (q (w 0x1e7e278879d0475 0x9a23d0c3cb09f5 0x1d3c11d47a38ad2 0x1e9e21686448f4b) (w 0x43a391c7230c11 0xe9c1f547a9819a 0xe9e0a88149061e 0x13c0bc82ad0e09)) (q (w 0xa4c21843eb8882 0x1eae27484c28e0b 0x167c3d6c3d30705 0x1c942ed451f8a3e) (w 0x1ebe23e85db85a6 0x1c4611d87110ab9 0x17f42d147b187a6 0x1ece1c1861b0b47)))))) (q (q (q (q (q (w 0x17f42ae47b589f6 0x17d4286455d8c36 0x10c40f8846e8f6f 0x17f42a047b98856) (w 0x143db85828a83 0x17d42c147b785a6 0x147e28f85948f77 0x109a3dec1190755)) (q (w 0x96413247bf8306 0x145212cc1510296 0x16dc1fe45158a2e 0x16e42d245178c3a) (w 0x6ba3e0c5610c3b 0x6543d847c38306 0x1f1615886410f63 0x1ed23e3c3d30f69))) (q (q (w 0x132c27047b5868a 0x1c3638684028f93 0x9a23e5c60709e1 0x1f3e1ff87cd8e6e) (w 0xe0a393c72707fd 0x5643c647d1868a 0x7ac25147d38182 0x1f5625184710952)) (q (w 0x1f5e0fe81b5034d 0x9bc391c72309dd 0x1f6e0ac87a48fb3 0xe243eec7c1047d) (w 0x1f8623284ee8fbf 0x14ca3f1c48f09dd 0x6543ed45338a3a 0x1f962cc860c8fb7)))) (q (q (q (w 0x117c14184ed06e2 0x123f3c42d0862 0x8d2286c50f0a1a 0x1314215450f8aa6) (w 0xd1428f836a8fd3 0x12a417884708a3f 0x30428747eb894a 0x1fbe17484ec8fdb)) (q (w 0x158a2a2c51d0a89 0x6840ee45638a3a 0x147628e85568fe3 0x1fce27687e506d5) (w 0x13c22c1c58305a5 0x179a3fac5190c12 0x125c2da85e78bd2 0x182c29645b58806))) (q (q (w 0x8643e145518aa2 0x2be05782308f87 0x1fde08086ff0805 0x123fcc5970a59) (w 0xe1a283c5090a0e 0x17a42a145098fba 0x1ed61e987b48ff7 0x1fe61b587f901f5)) (q (w 0x15aa3fec2a10f69 0x200613487ff8fea 0x15b4297c5fd0a5d 0x1c9e1e987269007) (w 0x167a3ebc1790fad 0xeb41bc459f8e8e 0x1002402c0b50e8f 0x182427644918922))))) (q (q (q (q (w 0x182623085198a32 0x6c2403c4c50859 0x1f6c3e248098306 0x1f6e08a81348f8b) (w 0x24a405c29d06ed 0x131c271480d80d2 0x204608c8134901f 0x13921d3c15d074d)) (q (w 0x90c27344e58486 0x20560ae81089027 0x54c08448178ef2 0x35428f8727016a) (w 0xecc15081950a12 0x202228fc4df068a 0x156434386170a7a 0x1e1c029823f00da))) (q (q (w 0x57440b810f01aa 0x147c36486590ef2 0x13c13e8179032a 0x147e26f84c50f8a) (w 0x156626387b10d6d 0x1562053c0a70295 0x13b228fc2b10a3e 0x6543cf455988c2)) (q (w 0x65438847278766 0x1ec6121880e8ef3 0x1b3c404c353071d 0xadc3c048178d82) (w 0xe9c32c478184fa 0x69c10382050f02 0x132c0bc880f0486 0xe9e3e283f5009e)))) (q (q (q (w 0x8140a881530f49 0x138c12181a7040e 0xf4c40b83a70cae 0x65439387790796) (w 0x1f1402784cb02f2 0xf4c3ef42078a3e 0x65432b80ed0d6e 0xfaa1d3c0d50542)) (q (w 0x90c3eb81a7039a 0x13c2658179101e 0xfae28f87c507ea 0x97e12f825d0985) (w 0x1f141f58727074d 0x90c2714207840e 0x81c0eb81a7074f 0x1f1402784cb02f2))) (q (q (w 0x1c942d542078a3e 0x1f440643eb85a6 0x94e12982628a3f 0x98e1218079021d) (w 0xe1a2d5c21704dd 0x17a430747258f82 0x11843e1854309de 0x5e427281a68a87)) (q (w 0x81c3e2804f0996 0x1aec2a186c289cb 0x65427084c50fd6 0x150e39586850e56) (w 0x13843da82b10f2d 0x6842a182a109ce 0x13940e681d703fa 0x132c22087c5040e))))))) (q (q (q (q (q (q (w 0x13963978234840f 0xdea2a1c3e30811 0x185c2e2472786a6 0x1de60ae82628b8b) (w 0x184c2b98557046d 0xe1c25684388aaf 0x1e5e04380988f03 0x17222e2c5c50c29)) (q (w 0xf841c545c98f12 0xd641ee838a8f83 0x1c04390836a8f87 0x10fc2dc85d68e43) (w 0x173a21fc4750b4a 0x118421d84ef0e9a 0xc4424345a5882a 0x173e256843c8623))) (q (q (w 0x174c24a85fd0bc9 0x4322e9c4610876 0x11d42d245d7808a 0x105423a85d28bcb) (w 0x1d363f284f28ba7 0xdbe142846706de 0x18522cdc59b0845 0x17a42ea46158e66)) (q (w 0xca41f0840e8bab 0x1f161e284108e67 0x1f5e1ee83bd0815 0x13ba3efc06f0f51) (w 0x17a42e547eb88c2 0x17a626284e28b97 0x13fc273480d8996 0x17ee3c485fa902f)))) (q (q (q (w 0xe1a3c4c4d309e2 0x45c13045cf8b9e 0x206638f84fa84c3 0x13e240dc0470891) (w 0x133c226481d8c32 0x208619c84a8903f 0xe3228ac5150009 0x17ec269482387ba)) (q (w 0x209604280988bf7 0x134a413c4150875 0xad416748298bee 0x86410b86329057) (w 0x15c62b98570842f 0x102a2b9c1e70455 0x1064221482d8796 0x1c861a28720905f))) (q (q (w 0x15da418c79309f5 0x1eee14582d30f76 0x8c2041c02d0105 0x1174275423182f6) (w 0x122622c848889d7 0xafa242c4590909 0xa0420d42bf84fa 0xd7e13f835e8837)) (q (w 0x69a14fc27b053d 0x5e40d441a782f2 0x121e22c84868353 0x11c2237c45708dd) (w 0x5dc0c8447188ae 0x64e0bb81928323 0x1caa3bec4590ef9 0x9740574833899a))))) (q (q (q (q (w 0x976266880e815f 0x11a2188c4590621 0x5cc0cf446988a2 0xd4613b8350833f) (w 0xa9a145c2730515 0x9d415442a784ea 0xa2613982888553 0x105a23ec45308f9)) (q (w 0x5c40c5441788aa 0x1dee033877a8317 0x147a382c4c90e09 0x132c271451f82d2) (w 0x1e0e13d8782906b 0x47a1b7c3b706dd 0x144c002411f8402 0x142e28580048a27))) (q (q (w 0x28a002c5110009 0x151c0e540a38a46 0x14462b2824c8397 0xb4a126c5670499) (w 0x160416945238afe 0x15962c282d28a8f 0xb4a2b3c58705a5 0x164c1a842d38b12)) (q (w 0xd462c883508aff 0x105a2c0c5bf082d 0x170420b45858b86 0x105e2de84168b0f) (w 0x12ba2c4c5ef095d 0x17cc25745918be2 0x28e30b80a2895f 0x932288c6170a21)))) (q (q (q (w 0x182c2c4424d8c16 0x16462fe85908b13 0x148a298c5b90a61 0x180c1a845238c06) (w 0x105e301841686a3 0x72a285c6050a15 0x18142a341cb8c0a 0x15de2fa85768a8f)) (q (w 0x16022bdc5f50af5 0x177400245818bea 0x15962ee8564800b 0x144a293c5ad0a4d) (w 0x16b42b345138b5a 0x164e35680188acf 0x6216dc2db0031 0x9ec00c427f84fe))) (q (q (w 0x16b6355801884f7 0x62138c2710031 0xa0400c427d84fa 0xb5e16b80188503) (w 0x6216fc2df0031 0x1a9400c45b98d06 0x16fe34c80188b7b 0x622e0c6b10031)) (q (w 0x1a9c00c45c38d3a 0x17be31e80188bbb 0x622f8c6a10031 0x5c17040198c52) (w 0x17ce33682e0802f 0xb82006c00d05c1 0x19ec2f940138026 0x164e33d859285c3)))))) (q (q (q (q (q (w 0x2ba20dc17d0835 0x19e42d640af82f6 0x9c633582708b5b 0x1612140c17d0501) (w 0x5d42c3458582ea 0x105e0ba84168b0f 0x16e20bac1750b01 0x19d42de45818cd2)) (q (w 0x16f633785be8b73 0x170a2dfc67d0b81 0x19dc2ee45c18ce2 0x177631c85ee8b87) (w 0x622f7c6730be1 0x3c08f40198c4a 0x17c60c18236823f 0xb422f9c1830465))) (q (q (w 0x17ca2fac3390526 0x5c35a45fd8ec2 0x180e37c800d0026 0x184c302c51d0465) (w 0x182e0c1846109de 0x187c30bc5630479 0x70c0f381928c4b 0x8d2314c1a30ef6)) (q (w 0x9a231ec4d50eae 0x9ea336c4d70ede 0x1c4c380467b86ae 0x1a661d683fe8d07) (w 0x1eda34ec5750511 0x8d21a4c349068e 0x35c28646a18ec2 0xc6c18e82d28d4b)))) (q (q (q (w 0x1a9e0cc88268637 0x2ca355c21904dd 0x180a356c35b01e2 0x8fa358c3e907ce) (w 0x1ac04d4757832e 0x184412476f80fa 0x1a9606d86a48ef7 0x100a3a2c0f30e89)) (q (w 0x114427748258766 0x11841d98518906f 0x20e61f4838c8a33 0x1dbe3b7877b0d69) (w 0x1dee07880f30d69 0xda241dc1f909f1 0x13e2139c27704e6 0xac41c5483d88a6))) (q (q (w 0x1144276483f899e 0x210e01f843c9083 0x209e0fc81f7104d 0x211618183070871) (w 0x1802421c03d1085 0x211e26c80ff0a66 0xd42424c4150845 0xd461b1839b0142)) (q (w 0xb2a1cdc2b10885 0x107c2f6484b867a 0x5c00985b8909b 0xd4c39e484f801a) (w 0x214e29880fa90a3 0x9f242ac0f30b71 0x17642344857802e 0x177c23e48598ace))))) (q (q (q (q (w 0x3400985c08bbf 0x1dba42dc6cf002e 0x1cb4134476f82be 0x14bc2b6826890bb) (w 0x2186401810090bf 0x1ac63bd86b10719 0x3fa431c72d04d9 0x172421148658a66)) (q (w 0xc1421e442389da 0x17260cc84150d4e 0xb3a41fc353107d 0xcbc30148678562) (w 0x1c8c1344869864a 0xf541e785828e47 0x1cde39b83fe879f 0x40437fc6ff0801))) (q (q (w 0xaac159885690d7 0x5c00985be90af 0x1c2411e486d8dea 0xfa41c5486f8ad2) (w 0xa7c16648718556 0x8240d348738ebe 0xdc243ac4490886 0x116c20d47318e62)) (q (w 0xb3c01482c68837 0x21e614f82c690ef 0xb2243dc0430591 0xa4603582910662) (w 0x9fa1d1c3a309d5 0x1ca427b487d86b6 0xde2394c47507fe 0xc34243487f897a)))) (q (q (q (w 0x209e413826c9103 0xa9a422c8450801 0xbfc21c42a78082 0x17fa180c8450602) (w 0xc8c20748458b6e 0x1862442c3e51107 0x1c2c3f548878b12 0x222e18782be9113)) (q (w 0x1602446c4c706f5 0x13ca447c0e701d6 0x3b439f44f388ce 0x206e022881a9123) (w 0x224e2d787070709 0xffa211c4610845 0x19413f48939126 0x86c18f85b4912b))) (q (q (w 0x225e075810c8b6b 0x22660848043021d 0xa2a44dc0ed0211 0x13d244ec5070aea) (w 0x3342c0470d8e1a 0x81c222489f818e 0x10643f442078886 0x228e1a983909143)) (q (w 0x22962658419040d 0xdd2453c2b1058d 0xa4c1ba48a986a6 0x1c1c3ba87809157) (w 0x22b619c84aa8f03 0x224a2cdc59b06d9 0xd2e1d783cd0696 0x103a38fc71f09f1)))))))) (q (q (q (q (q (q (q (w 0xe741b548af8672 0x37c1c3439d8732 0x135c38485f69163 0x214c2aa48b3847a) (w 0xde245ac23510a7 0x131c45bc375005e 0x157c2ea843c9173 0x1ea603687a89177)) (q (w 0x1c4a139c3b304e5 0x1f8c27c471387a6 0x186430388bd84ce 0x9dc2c485ed0ad6) (w 0x1d8c11a48bf84f2 0x135c2c485f89183 0x101a461c27904ee 0xa541bb48c58672))) (q (q (w 0x17b43d148c781a6 0x9e413b840902a6 0x232615684428f47 0x232e0668069020d) (w 0x9e413b85ed0f95 0x2336267839a8f97 0xe42467c06f020d 0xa4c1bd48d1899e)) (q (w 0x7c40c848d38992 0x1cf6267873c91ab 0x21e246bc2b10599 0xce4204487990ee) (w 0x1c1246cc3e302c2 0x167c13448db8832 0x237626684e08b3f 0xe4246fc51d0b99)))) (q (q (q (w 0xe3a470c38f061e 0x58c3ca48e3899a 0x17b42a7823491cb 0xde4179837a91cf) (w 0x23ae30984f091d3 0x17b2476c86f04d1 0x9cc2ca827904ee 0xac43af42738d3e)) (q (w 0xf2c44384fa91df 0xe3a478c27904ee 0xd4c479c38b009a 0xd6400948f5899a) (w 0x1d7c1c8838d0616 0x11402584cd059e 0x133427f84e0808b 0x116022844891ef))) (q (q (w 0x1f1a47cc04b0721 0x101a3e3c27704ea 0xce43d148fb8796 0x22fc3e586af075a) (w 0x23c634f87a391e2 0x13ea47ec2930855 0x2d411a48ff87a6 0x1a6c3e388f09203)) (q (w 0x23c619282d08f8f 0x1d12461c8c30d65 0xf0c1bc490387c6 0x241e1968408920b) (w 0x2426196828f0591 0x1032485c4750e3d 0xa4c1bb490d8672 0x24460b58410921f))))) (q (q (q (q (w 0x1dc61c987710025 0x1dc2489c35706f1 0x19407782b31212 0x11be0fa846e8ee3) (w 0x10c2484c35711a5 0xf9420449158832 0x2306460836c922f 0xb2248cc079059d)) (q (w 0x5ac204491b80de 0xf140b08408923b 0x248606f823c923f 0x1cf2491c3bd0755) (w 0x11443a492586b6 0x1064022c2b1099a 0x9ce3d18272924f 0xeb428e89010eb1))) (q (q (w 0x1a5c26387cb095e 0x1f1c13c827704e6 0x1e8e040809a84e7 0xb1a3e3c195037d) (w 0xad422147cb8526 0x9ce13988c29253 0xe3a461c2931151 0x2354215492b86b2)) (q (w 0x235625b84bf0862 0x2422496c33905a1 0x5ac084492f8192 0x24ce1d083ee9263) (w 0x64249ac0790219 0xbd414f493783de 0x16f249cc2c710ee 0x1b04009800d002e)))) (q (q (q (w 0xe3c15e887c9277 0x16f21c6c4cf071a 0x1c4243ec0c7019a 0x24f63d2879f07f2) (w 0xb4a49fc203090d 0x21424a0c2eb0732 0xc40c84851899e 0x2ec06185149287)) (q (w 0x251e1d987f4928b 0x3400980170bb9 0x29405349498c96 0x1bd4006886c814f) (w 0x252e054823090db 0x13bc01085151281 0x253611984f1046a 0x1d6a461c4c91185))) (q (q (w 0xd9c11a475b81d6 0x1d061e0874086cf 0x1c1c11f8041070d 0x38c30085f70ac6) (w 0x254617f82a8929f 0x1c820b8c1710465 0x49c04a4721875a 0x16c08040958132)) (q (w 0x49e3ee838480b7 0xe6a3eec35311a5 0x157427c439b8832 0x25561e984f692a7) (w 0x255e264829306f9 0x25660d182b50891 0x10aa4adc2f105a1 0x5cc11d495d85e2)))))) (q (q (q (q (q (w 0xf4c1fe41738e12 0x5ce0b9854e92bf 0x41a10fc21f0f2d 0xc2c208479780f2) (w 0x22b43cc841092c3 0x5c60b981708f33 0x24920b9c0ed1029 0x13ac261481581d2)) (q (w 0x2be12f80af0232 0x5d212fc2790b0d 0x9e42c2417584f2 0x9e613c841689d7) (w 0x1d6217dc2fb08dd 0xd4c4714417898e 0x81e265820688df 0x1cfa2c2c4c91155))) (q (q (w 0x11444a04587899a 0x47e16e811e8e7f 0xfc2314c0070c51 0x112a1f6c3ed05ba) (w 0x18a21f8c4470976 0x19c35a444780ce 0x10543df444b8d2a 0x6642b1823a8c53)) (q (w 0xd3e1a784ae8eb3 0x15dc1448349095d 0xa260b882e90b06 0x12bc28383470d39) (w 0x10941748289069e 0x9cc3ac85cd084e 0xec35384530b92 0x10540cc843d0362)))) (q (q (q (w 0x5c444e428982e2 0xd1e3b1823885d3 0x10421a7c709047d 0x237c21344258676) (w 0x1b944274577846e 0x134c42284028b93 0x36415187b68b9b 0x1a760b887010706)) (q (w 0xba416983b106d1 0xda2353c1710a2a 0x1c2c2cb83b70fde 0x13541a785f68ec7) (w 0x11cc106434f81be 0x1ede4b0840a841b 0x1efe19983c50819 0x1364300851d0be1))) (q (q (w 0x211643782668fdf 0x8f411d803d01c9 0x133c15887c281cb 0x213e2be82a88f87) (w 0x5c41eb83d90a91 0x21be2b882668a93 0x12fc1be489d8c26 0x5c4283437d896a)) (q (w 0x160b880048a0f 0xd22285c1710a15 0x5c428a434982e2 0x14360b8850c8a2b) (w 0x152a289c1710a25 0x5c40e5454b82e2 0x1a960b886a48397 0x2512455c1711299))))) (q (q (q (q (w 0x11ec377417182e2 0x33435a48df88ee 0xa5416648e3818e 0x144c29d819e924b) (w 0x1b240c18686833f 0x17428385208a77 0x62c289853880bb 0x3400985ee8a27)) (q (w 0xb4a290c6db002e 0x9c0df49418a2a 0x7cc09c4945838a 0x5e43f8494d83ea) (w 0x148c2d483b88fe3 0x8d401085128773 0xaf422445138466 0x160a291c4cf0346))) (q (q (w 0x11f22d4c3d1079a 0x3441bb447d83f2 0x150430d40d1852a 0x11d40cc84f9035e) (w 0x25860bf842c8a83 0x17dc4b1c71511fd 0x1164494496589a6 0x15ec154492988b6)) (q (w 0x29408749678b06 0x66411d4969821a 0x25b638a870e92d7 0x198a4b7c4cd0bd1) (w 0x1c244b5497181da 0x60c0cc81af0a7a 0x14f605a863c835f 0x69a427c515109d)))) (q (q (q (w 0x6541a741a79252 0x116c46686cf088a 0x250c215434f88b2 0x115c0e88929885a) (w 0x3841c2494388b6 0x175e02585d692e7 0x1bd411d88890ab5 0xcfc25149758dca)) (q (w 0x116410386db09fe 0x111219fc45b08ae 0x83c13341a7834e 0x135c300857112ef) (w 0xcfc4bdc6f912f3 0x75c0e882290456 0x134024825883a3 0xf4c0ac88628093))) (q (q (w 0xf4c38983888453 0xf4c46686ce867f 0x206436d845b08b2 0x1b6c22c82070df2) (w 0x158c490471388b6 0x25d24bec601119b 0x6540da8817101a 0x25e437c84cb088a)) (q (w 0x1c4c0e8845b08b2 0x74640c86f8836b 0x99a389c70f0dd9 0x83c17b87398e72) (w 0x1c3c437861e92eb 0x105c0ac869892ff 0xf2c11880a90db6 0xd4c23784c30b0e))))))) (q (q (q (q (q (q (w 0x16dc3678663099a 0x21142b780d501be 0x116c0ed845d04ce 0x25d436084c7041e) (w 0x22aa054c9790df2 0x1aa422784fb07b2 0x38c38a87610e16 0x21142b4856b01c2)) (q (w 0x83c12e86cf04ce 0x5c439f42318486 0x13bc278819d08f6 0x8ec27c84fb046a) (w 0x1c2438a87610e16 0x97613385690ad6 0x6d4376820f0d52 0x2a432582310d82))) (q (q (w 0x1b92054c9790df2 0x6d4376820f035e 0x13144a141af8d22 0x1802054c0a9035e) (w 0x2a44bd41af8eb2 0xa9407185ce8153 0x8c602788f8836b 0x173e26d89470bf1)) (q (w 0x1a6622d8457100d 0x1b3a0d3c4cb034d 0x11640d3480791ba 0x24820d3c45b03ae) (w 0x20cc36741d78e9e 0x5643e981d70d82 0x21fa3a7c2430c96 0x1b0405a872b0786)))) (q (q (q (w 0x1d3c36d82f7046a 0x201a3a7c2430c96 0x1d3c2a787091242 0x1a623a7c2430c96) (w 0x174c2a086e502fe 0x69c10c86ed0332 0x129437a874f0d22 0x69e22b84590152)) (q (w 0x14742a0c61309dd 0x90c32582f70ba7 0x1b04230860b0d22 0x69c26284c70dca) (w 0x116405484a50dea 0x138a0d3c4e708ae 0x189427e474f899a 0x21fe1e980df100f))) (q (q (w 0x1a44119817f037d 0x187c0ca81990a3a 0xf4c05484fb127a 0x81c376874f0d9e) (w 0x1b3a3a7c45b08b2 0xf4c05a81531136 0xecc1fe850f0806 0xecc27886110b6e)) (q (w 0xc643a784c70d82 0x69c1fa8505094e 0x198c22b84590152 0x1d3e0cc893c8c23) (w 0x1bb430882430d22 0x184622d8459040e 0x8d411e809f0a25 0x1f843f5819d12d6))))) (q (q (q (q (w 0x187c28e85630476 0x1f8638786190e16 0x1aa4265889b8dda 0x184436d84ff0dea) (w 0x65411d48dd834e 0x23e622d8459088a 0x1c5430985630e26 0x23744bac7eb0c0e)) (q (w 0x184436d84ff0dea 0xe9c4a14611834e 0x237430886e5098a 0xcfc21b8710874f) (w 0x10de06f887f07a6 0x1b6c27f87e10de9 0x133437686cf086e 0x69c35484e30996))) (q (q (w 0x1792308c3a70c96 0x8e4376817f0f8e 0x184c2b1851d11f2 0x118430584ef0d22) (w 0x30436d84ff0dea 0x131c37286c10fa6 0x2a430884b1098a 0x17961d3864b034e)) (q (w 0x5641e987cd0801 0x129c18c83a70c96 0x2a40d383f50a0a 0x2002308c45708b2) (w 0x130c0ed894b0e8e 0x1b0430886cf06a6 0x137c26e845d0fa6 0xe9c32581590bca)))) (q (q (q (w 0x25d20edc1a708b6 0x13fc37a85e509ba 0xe9e0d381db0db6 0x250c0d984451135) (w 0x1bd41d386e50d32 0x137c0ed86db09fe 0x11640d385e509ba 0x9ba0d3c6a908b6)) (q (w 0x189427d41db8e6e 0x1d7222dc0df074f 0x22743f5445d8f66 0x115c22c84a489bb) (w 0x11ec27b44a58152 0xf0c2a144df87aa 0x129c19c85028bcb 0x69c054845708b2))) (q (q (w 0x614143842688af 0xf5c1ec8582830b 0x18461ec82d288b3 0x1bd425284570de9) (w 0x1296060863c88af 0x742312c8890bf1 0x133c1cd41d1834e 0x86443786008737)) (q (w 0x69c37c845709b6 0xcec20446918d22 0x1b0610c82668d33 0xffc20083af0635) (w 0x36406e85148803 0x192c267834e8db7 0x9a21a7c1a70df2 0xe411f46e582b2)))))) (q (q (q (q (q (w 0xcec20646ed81be 0x136c4be864a881b 0x192e36781a70df2 0x17dc38a834f0e25) (w 0x69c37c845709aa 0xd143b1434f8c96 0xf40b883b888af 0x13e418383990e7e)) (q (w 0x8ec27d863d047a 0x1c5427784f105d6 0x17e42fb85630e16 0x1aa422784d50c02) (w 0x202a227c1a70df2 0x17c3ad464b81a6 0x1bd625b838e8d53 0x74622783d303a1))) (q (q (w 0x6d2227c0e30a19 0x6b411941b5833a 0x158c28e82670476 0x1429441ad8ae2) (w 0x5fc0e0400581ca 0x2a411d8743032a 0xd3c03181a70df2 0x2d406680c70b26)) (q (w 0x136c3008563069e 0x198a054c1a70df2 0x39603c810702ba 0x3920d3c15b0b55) (w 0x2a6348834f0152 0x2a2072c1930381 0xd3c0e886cf12e2 0x746061850c8153)))) (q (q (q (w 0xe1a1a7c1610ca9 0x14a636d8515054a 0xf641c1830509ed 0x198e4a883828b27) (w 0x6c2348c1610ca5 0x7c3dd46cf8082 0xe741c380fd0606 0xdac1b682e70e02)) (q (w 0x115c16946f9868a 0xb1a389c3d707b2 0x38417447378672 0x1cfe22a85ec85d3) (w 0xbfe17f83050925 0x9e2182c181046d 0xa2c3dd85750546 0x160a13cc2e70bda))) (q (q (w 0xc12145c3b70762 0xec36742e78186 0xf401b81b0860b 0x24da0d8c305070e) (w 0x5c4389402b8056 0x9e41748386860b 0xdac1b6839d076e 0xb9c2fc85970e0e)) (q (w 0x17dc39f86010a3a 0xc141a284d9129e 0x1cfc2fc881904e6 0xd1426c894f0bee) (w 0x1364300851d0be6 0x8c13987ba84f3 0xba6070823c85cf 0x772182c4190855))))) (q (q (q (q (w 0x2a43c141dd8152 0x15d605487b8873b 0x32367c0a90fa9 0x2a4009400d8152) (w 0x5e05480168027 0x1dc23a1c0a910ad 0x2a402247478152 0x1dc60548926808b)) (q (w 0x125a054c0a90fe1 0x1c5441e44978432 0x5c23c1c4d90bee 0x1e449647b3929e) (w 0x634236842c8f73 0x3400b8580831b 0x1eee060863688db 0x99a3d9c3450f65))) (q (q (w 0x1f1e119851303c2 0x1d2a3e6c0c10c85 0x105421347d580f2 0x1fc6060864c884f) (w 0x43a405c0c10c89 0x89c0e2483d80e6 0x31c06685ee844f 0x21be17882ca90af)) (q (w 0x11b20c3c1870465 0x3ac082446d8026 0x78c133410580c6 0x11e427c41e389de) (w 0x1c7603c871c9113 0x99a44dc1e50465 0x11e424a483b9076 0x30c286828a88f3)))) (q (q (q (w 0x12561b683690176 0xfd446ec7691269 0xbfe17f884e91f3 0x249e4a28193037d) (w 0x17e42cb82730929 0xf6428e836709a6 0xd14269894f0c02 0x2d43b4879686cf)) (q (w 0xd9c40c449587ea 0xa1413987c686cf 0x9e41eb83d905a6 0xda4300851d0ae2) (w 0x2ec139894f0f66 0x165c1a2836706d6 0x1e0c40c84d30bf2 0xd9e188844484f3))) (q (q (w 0x1e0e21782fb0065 0x1ad23d9c8870e1d 0x1a0a49bc0e701d6 0x1204222494387a6) (w 0x253e1de86028903 0x1be24b8c0df1285 0x15842cb85310c3a 0x1c5c27d49758ab6)) (q (w 0xb4c0da851492f3 0x39c32e497b8dfa 0x25b4303497d8b72 0xc2414f82d092db) (w 0x11124c0c87305aa 0x70a4c1c4f908e6 0x3f41208053032a 0x14cc2b1864d01be))))))))) (q (q (q (q (q (q (q (q (w 0x213e020884e930b 0x3f24c3c55b0479 0x221c27c498980a6 0xef41e28016910f) (w 0x263637680fc9317 0x119c142874d06d1 0x263e1e5845a8e9b 0x253a4c8c4ff115d)) (q (w 0x2a4240494f878a 0x21342ca40a983ba 0xd141b687650b36 0x112a240c0c1082a) (w 0xa8404e82cd00e2 0x1acc0d583870a52 0x1084277459b8c9e 0x168428e870b0472))) (q (q (w 0x166c30849938b4e 0xa0c14389930e02 0x1fb41b783b10902 0x1acc1a2864f0182) (w 0xbc49b459b84f2 0x5943dc871d021e 0x9e4333859b00f2 0x1846308869c932b)) (q (w 0x1d941d881890db6 0x193c06087ed06de 0x174442186670e3a 0x1acc1a285890b42) (w 0x1a7606a841504f2 0x1b6c4c983b10c21 0x193c06087ed01ba 0xa0c14382850f72)))) (q (q (q (w 0x1acc1a289950d3a 0xbc13e428784f2 0x1f543dc810f12d2 0x259a017c07902ca) (w 0x1c041c383d90076 0xd1429685a101fa 0xdbc1d886a10c23 0x193c34ec0c10fda)) (q (w 0x1acc1a28667005e 0x37c327402f8cfe 0x111c01780d511f2 0x9e437482870de2) (w 0xa84392823c805f 0x166c34e42878faa 0x1acc1a282870c9e 0x2d4460428784f2))) (q (q (w 0x1ee40b587970506 0xa1c06a82490b37 0x9e4374802f068a 0x2ec06182fe805f) (w 0x8d41c384150082 0x1c1c2f685e7047e 0x181c30785630a3a 0x11841a287eb0c26)) (q (w 0x147424a82348083 0x1402124c7eb0c26 0x39c2df402f805e 0x225a143c9311132) (w 0xa1c06385bf00c6 0xfd433287690f52 0xfd43b48262850f 0xbfe109847884c7))))) (q (q (q (q (w 0x184c28e890104c5 0x1842131c2870fd6 0xd141b786a10902 0x14c44c4436f8762) (w 0x8e41508555059a 0xa0c4c98421070e 0x37c3f6834506de 0x26121b7c4ff0d5e)) (q (w 0x13bc2ab861302fe 0x13fc3f8864d06de 0x1086139804086df 0x8ec3f080e3033d) (w 0x2ec06182ff0842 0x184c2b184610356 0x1fac139860f0bce 0x1fac309851d046a))) (q (q (w 0x13fc131836f05ff 0xbdc397892084c7 0xbfc210c64d06df 0x98e27f82630486) (w 0xb341688309057d 0x98e131802e88f3 0x24c408287a912f9 0x19740b080b51016)) (q (w 0x15ac30988bc820b 0x153c3b0851d0e2a 0x1b9c0828481846a 0x25d4490410589fe) (w 0x19142f3c0df0aaf 0x1a8c08282431016 0x180a017c02f04c6 0x14743e34105865a)))) (q (q (q (w 0x6d40b842638ae2 0x18742b3823504be 0x1c4c2c484570baa 0x15841ec83d70ec2) (w 0x8f4341855b0abe 0x107406a825f868a 0xbc13c86b30c23 0x37c2cd864e8d07)) (q (w 0x10741a2825f0a02 0x1a0c01782790d66 0x14c42ce86f88d07 0x16762a785550e0e) (w 0x184234ec41d04bd 0x90c47c46f984e6 0x1a76139869c8e27 0x98c0b884eb095d))) (q (q (w 0xd1405d87e101c6 0x15ac45e44eb84e6 0x98c3b086130c3e 0x1c7607180e1046a) (w 0x1c4c210869d09d6 0x1be4139841d0356 0xbe34184ff005e 0x163c210c15b0641)) (q (w 0xf340b883ff07fa 0xd144bd81b50dfa 0x213a0b8c0c30176 0xe1c380823f0606) (w 0x25441fe41b5868a 0x140a2c7c5a90fa2 0x90c46e4503805e 0x8cc20f84ee8d07)))))) (q (q (q (q (q (w 0x107e3b0870b0b12 0x83c0ca80790389 0x15ac2ad82670476 0x1a761a286d5083e) (w 0xf4c37cc97909e1 0x1a74389c3b30e03 0x1a762818243005e 0x190a2dac15b0b69)) (q (w 0x1c4c34e802f06de 0x184613986110d3b 0x1a0c3e685e70c85 0x1074281802f0c22) (w 0x6a2017c2730d3a 0x71c0e181fd83fa 0x179e4a3855a8a07 0x143c06180bb036a))) (q (q (w 0x98c30f46118766 0x24f44a188ff007a 0x1a0e1d9850f0176 0xbc20e82730356) (w 0x1042ce402f8d3a 0x1fca020c0c105ee 0xecc1a28955091a 0x165c38a85b107fa)) (q (w 0xecc1a2836b0b2a 0x107c2ad459587a6 0x97e1a2825f047a 0x166c37d82490e39) (w 0xd1412f80d5092a 0x9e436f86b30356 0x163a124c2790c9e 0x38c285850d0af2)))) (q (q (q (w 0x16c42e88171036a 0x251c3a6855b0b42 0x143c06180bb068a 0x198c1fe41718766) (w 0x9263898248883f 0xeb40b0898f1219 0x125613c86670fda 0x125437d80df0081)) (q (w 0xbc36f82790d66 0x9243e982790492 0x92619784aa8083 0x205a24ac86104d1) (w 0xf144a4450b8486 0x103c20883df0af3 0x97a2c7c339110a 0xf2c390459b81be))) (q (q (w 0xce406f840f0822 0x142c017858f0182 0x9cc2cd458f8082 0x142c2c7859d8c6e) (w 0x142c2ce81610082 0x24e4456458f8082 0x10401788128b3b 0x97c17f84ea8cc7)) (q (w 0x13ae13981ab0c9a 0x13ac12f82ff0e39 0x9cc0d586630c9a 0x464099425f8b1e) (w 0x97e1b7825e85ff 0x118427a85ed0c0d 0x191c1d98171082a 0xbc1a288130c86))))) (q (q (q (q (w 0x107a0b8c2730082 0x1454286857d0b52 0x2ec061861101c6 0x1d3428785a10b62) (w 0x204c32183b3128e 0xbc1a28171086a 0x190a0b8c2730082 0xbc0d586831026)) (q (w 0x166c0b882730082 0x6fa017c27304be 0x2502020c17702f2 0x14220b8c2a50546) (w 0x169a12fc19d054a 0x38c12f441f8c2e 0x654150850884bf 0x81a275c4450886))) (q (q (w 0x11fc1f8457d88e6 0x38c0cb81268b1f 0x17b602584488b37 0x2452308c0790ed5) (w 0xa2230bc297031e 0x171c3fd85d5030a 0x60c20a855b0abe 0x198e30f875c830b)) (q (w 0x21d21b3c3670891 0xab42c7400f801e 0x1a0e23f88c88b1f 0x25aa0c2c18512d5) (w 0x79c216469d8e5e 0x7d4098471d9252 0x1c862b5826683eb 0x26c04982010455)))) (q (q (q (w 0x14fc2d081b08403 0x35447286268363 0x1c9602b80fe8a7f 0xd7a135c15b04d5) (w 0x21f2058c0b10752 0x13143e4435f819e 0x17960b085e48753 0x1382397c16f0d31)) (q (w 0x90c49a474d898a 0x9de13b83488ecb 0x5c21a4c27512cd 0x60c144417184ea) (w 0xa2613b86a684eb 0x26420dac2730369 0x20b2353c1530796 0x1b64017476982a6))) (q (q (w 0x1ee6324802e8ed7 0x323e8c065059d 0x3fa3eac32d0646 0x15b4384852f0dda) (w 0x1154443452f8ad2 0x245a22ac02f08a6 0x5c32a456d8646 0x5c00682808ddb)) (q (w 0x35411e482d8026 0x213e03c864c9087 0x36606c8853046d 0x392429c1ff03b9) (w 0x1f6a072c93f039a 0xd5c1ba47db8196 0x4c00b827a90fb 0xa7414c888585c2))))))) (q (q (q (q (q (q (w 0x23060ac866c8533 0xe9a392c0dd0e49 0x46c00b48c987a6 0x1bfe37f80fe91bb) (w 0xb601680290125 0x141c292c5250189 0xd344b9450784e6 0x240604f850691f3)) (q (w 0x4a486c0850125 0x1d5a176c2ed061a 0x152c2ef475781c6 0x177e12188348a97) (w 0x8d239cc7390be5 0x12b445d45518aa2 0x1132284c509047e 0x69624181a50576))) (q (q (w 0x9fa15dc4e51241 0xd5c44a448385c2 0x13960688379020e 0xddc07580e704f5) (w 0x139245dc0d109ca 0x772272c15d019e 0x23e428342238446 0x8ae0f4822a91f3)) (q (w 0xb42164c0750591 0x16436d491780ea 0xffc21083fc926b 0xe1401f83488843) (w 0x33c1bb403f8706 0xcc4193846c8707 0x113e070844e9273 0x250605e80b70a29)))) (q (q (q (w 0x144a165c2930595 0x5f438241e183c2 0xcbc006495182ee 0xa941c44967864a) (w 0x5b434c497381ba 0x374152878092eb 0x12fc25e89588f03 0x25e606f88c892b3)) (q (w 0x8ca19fc0df067d 0x8f4071819f0312 0x158c28e823b05d2 0xe961d283c892f7) (w 0xe2a4c2c47f105d 0x117c2774993896e 0x14341458506932b 0xf40cf499784e6))) (q (q (w 0xf7c1dd84089333 0x13ec1fc84f09337 0x153c28e87150c26 0x12c425d8574933b) (w 0x10360b3840c933f 0x130a4d0c20b04c9 0xe2a0bdc17b02fa 0x7bc49444c38556)) (q (w 0xf8426141ef885a 0x220e1f088828987 0x1cda494c3e30ca9 0x34436827b0e86) (w 0x264a4d1c013002e 0x1e1408649938962 0x269644886548f0b 0x119623284610a25))))) (q (q (q (q (w 0x6e07f801b01f5 0x9da289c4cb105d 0xdc41b58037003e 0xe2a01bc0fb0202) (w 0xee213bc27d04fe 0x13e2417c3d707b2 0x183427746158c2a 0x8644bf451b8a36)) (q (w 0x16ae0aa85aa934f 0x8e40bf8995085d 0x5e40be84489353 0x19c426782b11357) (w 0x26be27f87c8935b 0x60c2f9899d0f15 0x102c1de82e0933b 0x207a399c7bf0e66))) (q (q (w 0x19ca3dfc17d02f2 0x24f438887a50d4e 0x2c00a84750b7e 0x26b433b46a78022) (w 0x26742c0481f88ea 0x184640b86110ce6 0x25bc2dc881f0b7e 0xe04008800b002a)) (q (w 0x170c0cc86a68ce7 0x541218581008a 0x19cc0be80110016 0x83c02086688ce7) (w 0x15c428e82670be6 0x25bc2dc84f90c3e 0x4400580150ce6 0x170c4a9896a8083)))) (q (q (q (w 0x1041218581008a 0x44005801502fa 0x1cc11640418ce6 0x440e781bf0a06) (w 0x73e0e9817902ee 0xf404f8021033d 0x140e34e8232845b 0x4400580150c21)) (q (w 0x140e0c185028c23 0x5430882430b02 0x8ca339c0110016 0x90c2c081830c2a) (w 0x132c22284730c22 0x5f40bc86730cee 0x5400580110cfe 0x111424c87c88c23))) (q (q (w 0x5dc21681790996 0x1f1a339c17d098a 0x8ec174896b033a 0x184c2b885630a3a) (w 0x117c33985c309de 0x184433a84c5085a 0x19c4335817d02ee 0x2c008867f0082)) (q (w 0x90c0e74041802a 0x73e020867f086a 0x440e789a70b01 0x10433e80150016) (w 0x5e41b341cf8c72 0x19dc26581d302fa 0x18e433f8041039e 0x73e239871e8083)))))) (q (q (q (q (q (w 0xee2308c3c306e9 0xfac1ed43b985d6 0xfae15887be87b7 0x1fac23e84670bb5) (w 0x1c2c2dc826709de 0x18042fc88db0ae2 0x13542de83d907ae 0x19ac0bb82791032)) (q (w 0x4433b871f0cf2 0xfac338800b002a 0x16020e7c1cf0cee 0x5400884d5035e) (w 0x25dc0e041af8016 0x18042b881af00f2 0x73c0bc817709aa 0x241a020c0410c72))) (q (q (w 0x30c0024177878a 0x1e5c12340058176 0x2ec0e841af8212 0x74626986b4839f) (w 0x10e21f5c73107f9 0x17e2153c43b054e 0xf0c1bb44398a32 0x5e424583668877)) (q (w 0xd9e26581d302fa 0x1f8223ec1610ca1 0x541b385c30cd6 0x9ba1b3c0110016) (w 0x16a137c21b02aa 0x133c39a405b82aa 0x176e1a989a48a33 0x1c2c30085711179)))) (q (q (q (w 0x13542fb87150bf2 0x5400583670d6a 0x13341c543678022 0x65422685c28cd7) (w 0x13e4120847308ea 0x9f4140839501aa 0x1dca226c36704fe 0x133c2e1467381da)) (q (w 0x1c5422686778e1e 0x134c30085f70ac6 0x9f413f866b0d6a 0xe42226c92906ce) (w 0x19ae1b3827f04fa 0x133c35a890b0b85 0x25243c3866b099a 0xb7c226852102b2))) (q (q (w 0xe041b382d705b6 0x19ae03b82cc889b 0x218c33cc3cb04ed 0x133422683670432) (w 0x13341b386788d4f 0x86c33580188cf3 0x1a9c2c0867910c6 0x11341b3827d04f6)) (q (w 0x14820e8c1d10cd7 0xf2c1f184fd0922 0x124433b83948923 0x9b445980d50caa) (w 0x17fc2b887150b6e 0xb7c0e886010bee 0x9fc16b82db04fa 0x19ac35a844d06ce))))) (q (q (q (q (w 0x110c104848683a3 0x158c331426d8892 0x12462628574889b 0x16e2308c4c70c21) (w 0xa0424584910c16 0x12461b382d704f6 0x132405a87ef0b71 0x9fc13d837506ee)) (q (w 0x74442d82790b7a 0xd9c16f82d705b6 0x1fbc2ba85c88cc7 0xa0424580b506e6) (w 0x198c13d82790b7a 0x74442d84910d6a 0xd9c16f82d705b6 0x234c30485b886e7))) (q (q (w 0x9fc33183ad06e6 0x13542fc82790b7a 0xb5c16d81d110b6 0x124435a836705be) (w 0xdce264837483a3 0x131c35a862509b1 0x9ec1b985b906ea 0xd021b9c36704fe)) (q (w 0x122c16382cd00ee 0xb5c16d827d04f6 0xf0c0e8858106ce 0x554430437386e6) (w 0x177400c80c104de 0xb34029807900ee 0x7442c083730b7a 0x7461b3827d04f6)))) (q (q (q (w 0x23ca1b9c2790b79 0xf74479449187c2 0x198e4ae85748c4b 0x184486466b858e) (w 0x19de156887880c3 0x203a33cc4150601 0xed420146a78996 0x1cc615b89848e3f)) (q (w 0x24aa3b9c199047d 0xd4c446479787ce 0x110c189838a8f7f 0x17b443a47c7899e) (w 0xf1c1df800c8bdb 0x133c15b87c08fdf 0x15de20a85768f83 0x243a181c3030691))) (q (q (w 0x94c09c43498786 0x60c2bb42538266 0x207e1ee892a8aef 0x218619484ff080d) (w 0x26a2431c4c51229 0xf9c14c488d8e16 0x1cde1588736917b 0xde246dc49f05a1)) (q (w 0x33c21d48f3877e 0x241e1e184088877 0x43c1bc80290cf5 0x5ac1e1843b1132) (w 0xaac0064029819e 0xc3433b467b8e86 0x19de221826d05aa 0x1d723a1c0cd119d)))))))) (q (q (q (q (q (q (q (w 0x8fa467c57b079e 0x9da226c199089a 0x24561c680f301e2 0x1f224aec0ed0489) (w 0x12d40224977898e 0x81c25a84e2930b 0x734493499d8996 0xa9e46782a6924f)) (q (w 0x2ba467c7750e2a 0x133c39840af8162 0xc1623583048163 0xe2a398c3c706e9) (w 0x3b449549a586a6 0x13344d2492b899a 0x10641048448934b 0x121424384cf0562))) (q (q (w 0x1be03788948413 0x69a051c1130145 0x17c48641138ae2 0xaf615e88d0890b) (w 0xb2e03382af0595 0x21f6264829310f9 0x124a398c28d0e61 0xd4c39844938bc2)) (q (w 0x29413e45e1898e 0x1cc64d288f508de 0x1ef208ec11d0d59 0xefc17f47bd877e) (w 0x2256263837485ff 0xd4c45c8731082d 0x112416188628e63 0x132c20c81b70376)))) (q (q (q (w 0x93c0f488528587 0xcc6198806083d3 0x1ce0398243044d 0x89e0b683c30849) (w 0x1eaa212c35d0f1d 0x7442df478f86ba 0xd9e1b3867c8b7f 0x19f626482990855)) (q (w 0x123c18383990f5d 0x99c27d84f903f2 0x17dc38a86010ae2 0x13c427782eb106e) (w 0x11b23d5c5f90e16 0xb32429c3bb0782 0x9a2431c27d04f6 0xd1c1b648b981f2))) (q (q (w 0xdb608b814e868f 0x472468c3e71255 0x132c221411d845e 0x18961ac86248887) (w 0x1f823dec3550f79 0xadc3e347e1917e 0x22fe26789148f8f 0x268a2a5c4530a95)) (q (w 0x1ccc1b3490d85c2 0x36605b80d88e67 0x1233bc4cb0ced 0x7b409c400584e6) (w 0x94a015c02b04a6 0x94a0f6c2fb129a 0x210417340838106 0x1eea129c36906d6))))) (q (q (q (q (w 0xa3c18242e782c2 0x94e22b8252860b 0xdae23881cd0911 0x16fa22bc77f0d9d) (w 0xa3c486477f801a 0x122c39b80b10f86 0x1cde1cc84f08163 0x17ba3ddc3b30f9d)) (q (w 0x1cd2420c0e901de 0xcc239ac4cf0832 0xca428043318102 0x244a194c7b70812) (w 0xc0c1c2490d8196 0x10c2181c0df1162 0x13240c7829d06fa 0x4c40f4814e853b))) (q (q (w 0xb3a053c0a7022a 0xc4c1b54913836e 0x1f2c0de86cf115a 0x1d0419c87c90e96) (w 0xdae39584bd098e 0x1cc20b7c16f1079 0xf0c34c47cb8786 0x20f61e188c48d33)) (q (w 0x245616382f310f1 0x1d842f880bd04e9 0x157c2ea87fb0ab6 0x2536044802c9257) (w 0x19ea4d1c3c3118d 0x46449149a982ee 0xd541dd85849247 0x52c1d083c88b0b)))) (q (q (q (w 0x14143e443c9826e 0x26ce24d87c89363 0x113606f83d30899 0x133c1f385ed0729) (w 0x21bc215439586b2 0x24d408045ed851e 0xc6c38f486f81f6 0x10041e883cd05a6)) (q (w 0x1c7e44e84ee8803 0x209244ec50512ed 0x1342df493582b2 0x13608687df12d2) (w 0xdda297c0df0a5d 0x6f4456429b8536 0x88e112822292ef 0x24b2112c1610f89))) (q (q (w 0x1f1617982f912ee 0x10ba4bbc4c511ed 0x1414270442f85e2 0x44c30f49b5898a) (w 0x235401387048227 0xd141b449b7897e 0xf4c3e743698766 0x44e08988fe9373)) (q (w 0xde24ddc2e10cf5 0x124400949bd898e 0xba406244918c4a 0x840c585390a4e) (w 0x62e0ad8268818b 0x231c472875b12f9 0x3ac4be4527819e 0xd5412880b28a73)))))) (q (q (q (q (q (w 0x2142e481dd0b72 0x19d40a48089010e 0x1ef412a81dc84a3 0x2240a180870b92) (w 0x50e040807f0cea 0xd0c4de84d70dd1 0x9563b685a3070a 0x4bc12a861b11fd)) (q (w 0x50c0a783cb01aa 0x1fc03e812904a2 0x956040812302be 0x18961ef83e50b91) (w 0x1d6e07980f10b71 0x189436a82550d92 0x57c1288143029e 0x4a403e808100fe))) (q (q (w 0xf9c2e441438246 0x10dc322425187d2 0x69404c86e100be 0xd5c13f85c90616) (w 0x26f425e84bf06aa 0x94436489650dd2 0x21c33a86250daa 0x9560ac88ec834b)) (q (w 0x35412a86990da9 0x6940a585390c8a 0x7a41278265010e 0x4a4091812f0286) (w 0x1f4040815f0cea 0x23604683168247 0xae4102820b00a2 0x464079801302a2)))) (q (q (q (w 0x57c3ed81350b72 0x944043812300fa 0x1d6c0a541298102 0x57c1288129024a) (w 0x4a6043807d0102 0x50e29c89790c89 0xf0c09286d50296 0x21fc107820c824b)) (q (w 0x47c04c41a58452 0x69436a411f8656 0x10c0258645023e 0x16e4009813b0a72) (w 0x57c04381250fb6 0x464040807d0246 0x4ee02f85268097 0x262046c0470119))) (q (q (w 0x7fc04680510612 0x12c0a882050416 0x4d42dc81190026 0x2040af81250fb6) (w 0x1b24043812300fa 0xefc408404b8252 0x191429c88e4824b 0x12c31286d512f2)) (q (w 0x1f404081290d92 0x1b2408e88548097 0x52c29c864512f2 0x2394322411d822e) (w 0x522094c14512f2 0x94436481290286 0x4d41e186d5023a 0x19d402581dd022e))))) (q (q (q (q (w 0x1724044807d00fe 0x2040af8123024a 0x1b5411486c88097 0x1b5208bc62504a2) (w 0x3cc36482290812 0x83c04781170296 0x484095808102be 0x16e404280cf0c8a)) (q (w 0x23e03e804b0196 0x187c47f833b0da9 0x8f436480950ac6 0x52c06a80f30086) (w 0x16e4042812102be 0x23c03e804b0196 0x1b544bc86c8811f 0x1914047862504a2))) (q (q (w 0x12e040804b019e 0x1b52047c7f50c31 0x12c35d86250e26 0x25604082510d92) (w 0x46c117812f04c1 0x17240ee85b909d2 0x19d40448087010a 0x25403e808100fe)) (q (w 0x47c4a186d4822f 0x16e407980430d92 0x4540ee80d50b92 0x53c1b681510232) (w 0x1fc0af8675022e 0x12c35d807d0102 0x25c43644043812a 0x1b5429c80f30c8a)))) (q (q (q (w 0x264184832b00a2 0x268410281ff011a 0xaa2028c67503ba 0x22c42a4857b0336) (w 0x168c0f182410b06 0x15c42b1870b0ec6 0x13e430f86190c36 0xcac1eb831708e6)) (q (w 0xd144b886d508b6 0x14e407986450d92 0x92c024825901aa 0x1b8c17e805103aa) (w 0x1022024c0350d46 0xcec4b886d5077a 0x25c436a809502be 0x2042e4804b0d76))) (q (q (w 0x14e407986450d92 0x1242e481190296 0x1aec03e808102be 0x1fc02180950096) (w 0x1b2440585568093 0x35429c80f10c8a 0x1242dc81150296 0x1aec0af86a30dc6)) (q (w 0x12604a807d0096 0x95c059812b0755 0x7742dc835d04b6 0x21c042813d0b92) (w 0x10c02481410112 0x1fc040807d012a 0x1f4c36a40438cea 0x77412d89230093))))))) (q (q (q (q (q (q (w 0x12e0a380870cea 0x13bc183848f10b1 0x184c27d84f904ce 0x1d8428e87150ad6) (w 0xedc11a80518a9e 0x77c35186e30fda 0x2242e483970096 0x32c35d80ab016a)) (q (w 0x1022025c0c70c8a 0x12c024898b066a 0x32c06386bb0c8a 0x12e0a3808902be) (w 0x1ab438a88ff0d91 0x1b54278837f0c0e 0x12c09983ad1316 0x10c0af8089010e))) (q (q (w 0xc2c2e4404b822a 0x7a41d0809705de 0x1f633a81310266 0x52c02186250791) (w 0xf14024407f82be 0x52c03e812d00fe 0x12635d815f0086 0x189203fc15910d5)) (q (w 0xc6403f86d5066a 0x7a4048809700a6 0x31c3228049026e 0xf2c03e80b50196) (w 0x57c33a804b0296 0x262a024c1150086 0x95436a404b8656 0x29c09980970096)))) (q (q (q (w 0x5040a280a50c8a 0x19d402480d50a72 0x12608a804302be 0x262c04483e5029d) (w 0x191409982550daa 0x57c06a8539014a 0x12e02481150086 0x5341d683cb0df1)) (q (w 0x1b2203ec15f022a 0x1f4c36a83e308b6 0x32c06386bb0c8a 0x5341e5807d0266) (w 0x454021815f0096 0x57c19840498092 0x172419580608097 0x1860b083bd078a))) (q (q (w 0x29c049806b0b71 0x224021832b012e 0xf1431283bd0b92 0x10c030867502c2) (w 0x1ae032889680c3 0x1f603580e70b7d 0x25aa03fc0d30e35 0x1a941e740859256)) (q (w 0x222c023892c811b 0x26e2023c339073a 0xf7c49140918766 0x2560c186048127) (w 0x8d404cc02111f1 0xf043a940a78466 0x2ce15782c68157 0x45620783a10821))))) (q (q (q (q (w 0x45e33782790ce1 0x46642d82791275 0x1af208dc3dd1189 0x7cc0fa411d8182) (w 0x5a08fc703085a 0x1f4c36141218f1e 0xfd444e41238c9a 0x231c48681d0824b)) (q (w 0x4ae19a84108253 0xaf2096c9851069 0x174c11a40f381e6 0x4d628a8400825f) (w 0x4de06087510b55 0x117c3cc413d8c46 0x184c27884ef075a 0xce43b0851d0ad6))) (q (q (w 0x4542bc84108283 0xb3c24d83f08287 0x22da0a2c0670346 0xadc1f841478fde) (w 0x1cb4372414988fe 0x14c44c683028297 0xedc1d887090e0e 0xbdc3f6854f0aaa)) (q (w 0x5361a280df0182 0x53e167849b1101 0x41c465805f04fd 0x87c1f2848680bf) (w 0x22a20a8c1670812 0x1fbc14d415f898e 0x1ec4361419b801a 0x86c13541a58c9a)))) (q (q (q (w 0x84c4bd80c483ab 0x3162b18273042a 0xb341f882ed059d 0x4a415a80670346) (w 0x1474232883083bb 0xe9c30f80e301c2 0xf4c0d5827311fe 0x77e353863e81c3)) (q (w 0x7a613381f712f5 0x8cc11a80e30131 0x158c28e85a3047a 0x26647f861f0c36) (w 0xf1c4a441f387a6 0x22fc2ee83e7121a 0x6540798149028e 0x19041a9893d0c6e))) (q (q (w 0x18fc263863903e6 0x1904282883281e7 0x90c07983f50c7e 0x90c079864d01c2) (w 0x65438a898281c3 0x3ce278879f0c0e 0x147413380c50465 0x118c22c40c58ae2)) (q (w 0x1fac27784fb02ea 0x314309861f095e 0x120413984350686 0x31624080b5120a) (w 0x105c47483bb1291 0x31432083530f82 0x26bc3268481016a 0x18fc26380e10c86)))))) (q (q (q (q (q (w 0x3160d582430c92 0x2d410d816f0c55 0x694282848109ba 0x77c3d8880d0d76) (w 0x5ca070c4cb018a 0x12d4291865706be 0x77c3d886b70bbe 0x18aa0a3c4cb018a)) (q (w 0x187c03985710316 0x1ae449e88ff032a 0x1ec40a380e109fe 0x139c26580c503be) (w 0x142c36840c5818a 0x205c14340e18c82 0x3143dc81478486 0x1dac36340e181c2))) (q (q (w 0x312070c0c501c2 0x5ce36386d9005e 0x132c41a84b501e5 0x3141a284548317) (w 0x2d40b7862c834b 0x90c26e84810436 0x3840b981a50c82 0x1ea444c897c82df)) (q (w 0x90c0b58931101a 0x54422241a5816a 0x47c04181b30582 0xb0c450842d04da) (w 0x18dc0f6856d015e 0x203407983ad05ce 0x69432284c50832 0x31405a83610996)))) (q (q (q (w 0x2be1d680f28107 0x5bc24580830901 0x3ca041c0e102e6 0x20d41d984b50996) (w 0x38604180c50486 0x1208fc1cf0b51 0x8ec11b8005807a 0x5462b1851d047a)) (q (w 0x181c2b187070369 0x1c4c320416f8c26 0x20e04180c501c2 0xe441e580d5100d) (w 0x54430f40e18716 0x5ce23980e082a3 0x1e9a0d2c3b30189 0x16240f687eb0826))) (q (q (w 0x1e942ad81530e16 0x2d40ca81b30476 0x8ea0d9c64d0902 0x84c2b1823d1332) (w 0x19143f584dd0c26 0x30c1b181b30e6a 0x20d432684810176 0x6ac139843511ee)) (q (w 0x6ce04183ad018a 0x102c3f584ff0c99 0x156c0a983cb0e16 0x65411d87a50e22) (w 0x12d426286450a32 0x190c04183ad0366 0xd9421141a5834a 0x26bc2c886450c9a))))) (q (q (q (q (w 0x12d420984190c1a 0x143c26580f309e2 0x8f20d9c1a5018a 0x13c43098563000a) (w 0x1411d41b5927a 0x6d43214005847a 0x20c1c0850f0366 0xfc20d2c1a5018a)) (q (w 0x5ce26582b102e6 0xc4449f8441124d 0x123c18387ae8367 0x13bc133883b09f2) (w 0x1c2c2b4861f106e 0x1c442ad87090ac6 0x6cc22281950476 0x9b40c583b70762))) (q (q (w 0x203413984cb086a 0x21041c7418b896a 0x1c440a983cb0f52 0x81c22281950f4a) (w 0x177c25b84b50996 0x54427e41b38486 0x9f4074838d0796 0x11040df894502fe)) (q (w 0x6cc239849d01c2 0x148c3e3818b09fe 0x177c27384b5096e 0x31426581a50486) (w 0x20e02080830702 0x131404182451069 0x13fc12284e6818b 0x1932070c6430106)))) (q (q (q (w 0x31432280e10c16 0x1b52062c0830c76 0x86428284dd0752 0x38604186890916) (w 0x724108873908d1 0xc1c2b387af0bb2 0x13ec27c839905d6 0x187c278815189de)) (q (w 0x9cc21a81ad0c26 0x38404186890db2 0x13c441b815081c3 0x9cc0d686130c3e) (w 0x1ebc1cf851082a3 0x5420c5c3070a96 0xf7c32941a5886a 0x1edc205833308da))) (q (q (w 0x3cc1d6816b1222 0x1a4c27f89af096a 0x31407084cb034a 0x65c45541b38106) (w 0x13ec27c823b08ee 0x27c22887090ec2 0x15a42b586130c3e 0x1b040d688450e3e)) (q (w 0x27e24082730432 0x1064216816b0055 0x117c1d6868b098a 0xae27784f10fd6) (w 0x8ec11988890459 0x158c28e8715047a 0x27c01586130c0e 0x9cc21a8481016a)))))))))) (q (q (q (q (q (w 0x20c06280e10366 0x27e07688388057 0x31602284b50f91 0x1a9a070c35511e5) (w 0xaa0cbc083048a 0x65c31f41b38e26 0x12120cbc6410366 0x127404d41b382c6)) (q (w 0x131445287c900ea 0x1ff416741bf8056 0x6fc35d802b00ea 0x16fa0e4c19702c6) (w 0xbcc1d240498092 0x15cc09c81310066 0x147c04d80870456 0x58c02480cd00d2))) (q (q (w 0x1c72019c3f50366 0x1d404d820103d6 0x21e04184c50832 0xac04181c90066) (w 0x66a019c19702c6 0x124070851f0112 0x122c0a84089819e 0x10d434580890137)) (q (w 0x21a044c4c70106 0x6cc0198089037e 0xbea019c19702c6 0x13143e481ef0932) (w 0xac04188a50832 0x1412019c0330086 0x258c2a740878932 0x20aa098c2330113)))) (q (q (q (w 0x21c21641399036 0xac452841907ea 0x4c2043c4c50f92 0x21e015808702fe) (w 0x21c34581130c61 0xce01580830066 0xac04181130d15 0x149c0348048810f)) (q (w 0xc9c2e440498276 0x33c02482ff078e 0x18c4021848b02c6 0x1c4c35d4043810e) (w 0x65c019802b0086 0x10c19e86e68087 0x10e01980870c62 0xac45284c51365))) (q (q (w 0xcc02184c51362 0x26c2019c02b07ea 0xac021c4c507ea 0x122c0a886528093) (w 0x197404184350092 0x10c36440338066 0x26a021c0330056 0xcc3438043086a)) (q (w 0x69434340338106 0x1b42021c48b0106 0x20c34380430c16 0x33c34240438066) (w 0x5bc2da853e8093 0x13d405a80c30176 0x20c21a83b30a1e 0x118402181970056))))) (w 0x34c0330c16 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1396163169189298197),(6,119860593524869),(7,9076838540037124849811),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(13,1261025489527685125),(20,9003024534996757266585),(21,136904700592152),(22,7674732831760427630725),(23,92915846799445),(25,1121523315170377752),(27,56497869158019043824780075127055523860),(31,6936846558568276579038940627583052),(32,1335320),(33,1121523315170263064),(34,1121523315976626344),(35,633898146381262188588589179040),(36,756688860037677096),(37,112710613344391),(38,8855333472872239931528),(40,93393430725383176032108588),(45,1261030437329993745),(46,19948751844240868136501252),(47,522459663977772105292355616913),(48,8412728729034420265060),(52,75264155630630458953998360),(53,828750303037956231),(55,950348592085876873),(57,9187564009137426866321),(62,72542338299360237419946116),(63,134154714497157),(65,136904701190168),(66,56631627161625),(68,20737433687),(70,262472608284849956898157551620),(71,3137628),(72,53332153114656),(73,1126023616599310495),(74,29058965545),(76,436900846740602904),(77,16174071849),(79,968387732626989209),(81,1022623705040790198747970830355),(83,103374521194786398887149574),(84,609139345632452554493869236386),(85,123709353992340),(87,135255434215645),(88,1085494519159070935),(89,114363102429319),(98,1153058409308414120),(104,120960574496901),(108,391832960938221587),(112,134155117174932),(114,4868370109131551878333828047110276),(121,135255434215516),(130,9150598490336890830968),(138,1153045214363517088),(139,117661972586617),(140,8043744303019680432249),(141,9445818456959310586071),(142,1035944469373067285),(143,2150175607069896760875761625374726),(144,609140252142259762632718696595),(145,1080980469002928225),(146,1121528264114479201),(147,423386199231873046),(148,1098999269652742257),(149,9445746396615486472337),(150,1121523315238174888),(151,884756),(154,58488323989294119036182413722093928452),(155,382828510730985489),(156,1108012517094457479),(158,5829819692370555600921),(160,169891728335073),(161,77379554427031419408810008),(162,9482711948403787767943),(163,1121520013616029808),(164,1085494518219399334),(165,6510329881),(166,477437641433456665),(167,1157556509162717320),(168,7517028393),(175,1121517267924459716),(184,262474421489161483201370275844),(185,1121523315238387878),(186,218259904036963),(187,123709957972128),(189,1126035163149123747),(194,56631627522089),(195,20670357549),(197,68623667187126619944884405067072258092),(198,9003096601389706879145),(200,94569275629700),(201,125355869642884),(207,252559716987521837668862312452),(211,175928370339857),(212,126455515504774),(214,3547177),(215,1116980678786990228),(216,15348082927576656674823),(217,7674561691126296838279),(218,3579082728750075543573),(229,1769972931565568044),(231,1787975785739624454),(232,80273342496881),(234,508960090515701777),(235,5838733337),(237,436900847075852320),(238,73752998383166212554432625),(240,762601289780475531171345874950),(241,25503989805),(244,1072152791850299190828916342823),(254,126455716831366),(259,1121527164602957921),(260,1080995317578129614),(267,131951059410985),(273,1085469776657268881),(274,1153045213625295007),(275,140752589594769),(280,1108003719927357575),(292,1153054011597365424),(294,27984879642),(297,69293717437767580764027276996855349326),(302,56630553624624),(303,56630687973383),(305,15975330764081776967686),(310,9076879075184429613254),(311,175929443950609),(312,80273342496835),(313,67),(314,13209201878897367785476),(315,74357129229031411410845828),(316,8120885333),(317,887298196832829572),(318,896305396087570564),(319,950348591616016516),(320,124804368744580),(324,56494340003890612084253989675800248324),(325,14610298739071461736514),(328,112713230590085),(332,1031444175731146949),(334,8449599694786327117957),(335,1026937276964839556),(339,4259929636046356571905761915381018138847576130),(349,5838675988),(351,1035945575865442438),(353,9187519006127777194121),(356,936857587298803857),(357,8449568166842706763911),(361,15053020595190753755202),(363,923326993851793540),(365,932334193106534532),(367,986377388634980484),(368,119860593524899),(371,1013398437045641237),(372,20804460563),(374,1076480171736342663),(379,20670226457),(384,108211847827261846859669536),(386,1099010815733571789),(397,123314603042287727034376258),(404,9150598492536652292256),(415,53332152991769),(419,382851052866928660),(420,125909182619796),(421,436899197472735254),(423,1013398436643389572),(424,1751951388109856789),(435,1966243),(436,1531277205459083332),(437,5192913425520474418941801348407465),(439,5839167513),(441,7822077086474584399959),(443,120960574849172),(446,1022438075987951764),(449,120960574849177),(454,8523395679379461947524),(457,123709488226454),(458,69823804997472680739668127),(461,130857387729111),(465,16846135482),(468,140754200355045),(476,269902968640626434002379194434),(493,262472306053458114634320543810),(501,29319919527918515213860884),(502,123160269340830),(504,130857387475110),(512,1010265461698437987236072407072),(518,9445746397716004724881),(523,1121517267924459668),(525,15436906723),(527,2809878),(528,871611341558262915737674432588),(530,74357940935342691024519315),(531,1603338098971279396),(535,1031439227391869092),(537,1261055726567235604),(539,56631359103001),(540,1697919188704436309),(541,123709353918617),(543,1544796801507835942),(545,1121527164602958022),(547,1040456870597566599),(549,9150242661430939549736),(550,4169428084752130580505),(551,1787976885251268612),(555,9445818464106672947397),(557,6308945945),(558,4169428083102863474758),(566,981897982156013608),(567,1121518367436087446),(568,130307430383788),(572,1035945575193837702),(574,15100829857),(576,925716),(577,65894242622850078675615876),(579,131957436039342),(580,131407076245678),(584,9076811512392852275335),(585,1616854396015837264),(586,17593863929864),(587,1657386792527724585),(594,8120868889),(609,1108009217821393103),(623,210013633912911),(626,73752592523240603603116182),(627,17181909176),(629,74357719596934544566665238),(633,208913988026445),(641,6913040425),(643,3099161102320341663748),(644,463918595072901142),(645,1121528813467279513),(646,1787965337157812228),(647,753684),(649,1121527164602982598),(650,1842008532686258180),(651,1724931989905834064),(652,127008761372838),(653,991340),(654,3547445),(656,1008926177124515936),(658,14315051716762860142596),(660,8296352310013454361379438493581316),(663,1445703311289425927),(664,3514649),(665,3547417),(666,3219739),(669,1026938374059638821),(670,1220729),(672,3539052),(673,8302025743298779676831),(674,3547433),(675,14499618272979467206722),(680,2301972),(681,2531420),(684,208914793406556),(686,3137847),(689,3547447),(690,14794766178158820032578),(694,1013430876330262687),(696,3547457),(698,9003092097790079762628),(699,463926291520102420),(702,1121523315975774305),(703,15052948535398095282194),(704,756685010740740136),(705,14610298737421724516418),(706,125909182669013),(707,9187491976835109216406),(711,132506654990502),(713,1720563079983022159),(714,508960090045980692),(715,3416405),(716,3449173),(717,423386199231897607),(718,633898146307475206246034358448),(719,2809888),(721,3449175),(722,508967237945434150),(724,119687567288493311217205314),(725,175924612112401),(726,80273342496875),(729,2891897),(731,3514721),(732,1026900988382969956),(734,954843394345042004),(735,131951194325124),(736,963850593599782998),(737,1035908187637710950),(738,3137893),(739,3416421),(741,3481957),(742,544988887400448032),(743,8120967253),(746,3481959),(747,828754151395762311),(749,609134509338819720679621968004),(750,684627416702812184),(752,136903627808973),(753,508967238280904784),(754,1013428127954239647),(755,20871651413),(756,136905708314808),(758,9003042556543501910152),(759,1008886589873487968),(760,169331569008660),(761,20670357545),(762,1085493419378909320),(765,3121273),(766,27985223721),(769,1117012568181407864),(772,229255758520412),(773,7584129065),(776,1121520016569286852),(778,2531438),(779,1099005318040723589),(782,3514711),(788,1603338098971279401),(798,991252),(805,125908847075461),(810,86871217586308),(817,9003092097790079803588),(821,9003092097790079713476),(822,991264),(825,1013428126947205273),(827,75264487748622920126726342),(828,108211847827263496127111200),(829,981902929958592674),(830,8707894651365021622478),(833,1108018014988288207),(840,123706333732904),(846,20737482793),(848,3416084),(851,136904701550776),(852,716156463324733575),(853,175929444081696),(854,7932901679850289528979),(856,74961333834901890245099640),(858,1116972980930379896),(871,9445818464106672947404),(877,15089828501747556081668),(882,21475631129),(886,8043708269821393158276),(890,1108020213407473814),(894,12618036870511105556559),(895,29319919473846178935914504),(896,6510313559),(898,125909249728676),(899,3383639),(900,3383607),(901,3416445),(902,486442092244631584),(903,25636511847),(904,770086),(905,6510272597),(906,3383679),(907,3137917),(908,954847243776589908),(912,3407920),(913,884768),(914,10330568516987066195975),(915,1098996520874180756),(916,4169428084752600760352),(917,140754200477909),(919,1013431976714248337),(920,9187478468785342161058),(921,9445746397715669213344),(922,127008962699430),(923,25502146651),(925,27984691220),(926,127008023134358),(927,27716837458),(928,1099002018432434381),(929,87971199107205),(930,122060220391559),(931,1031448024155627655),(932,8120565792),(933,132506252263560),(934,140754200477925),(935,6913007657),(938,968383332164452484),(939,170430141112327),(940,29058981929),(942,210014305050718),(943,13758939272),(944,3416373),(946,1121489226686472342),(947,3137857),(948,1153045214429700129),(950,3449209),(951,74961075454362627395952760),(952,1121523316177952936),(953,170431214854166),(954,3383655),(955,1013432526134640680),(956,1121489226619363476),(957,9150553421901131186296),(958,131407076188334),(959,8855419053362740609158),(960,15237506057473787895815),(961,72543998668459206308331653),(962,7932928701997742358660),(963,84122774044758),(964,991324),(965,294944),(966,262164),(968,14295867540),(969,3137644),(970,720660063086346385),(971,1108005919286091926),(973,13154000905),(974,3121463),(975,753702),(976,3129567),(977,7674768869354546274440),(978,311328),(981,25300877378),(982,1540284404713799750),(985,62129319985234),(986,53332153114694),(989,53332622876704),(991,1121514519011033236),(993,127008694296791),(994,77380144799411221137137833),(995,1040455773166649551),(996,140754200461543),(997,9187491980683735900322),(998,1008889885857849365),(999,53332622934048),(1000,114362498097287),(1001,6510256153),(1002,123709689569413),(1003,1153045214363574432),(1004,7248150560),(1006,125908511531156),(1007,101165808427141),(1008,925799),(1009,208914793488433),(1010,3121493),(1011,73752924623181820545638420),(1012,1121526064957112516),(1013,25502294117),(1014,6174711833),(1016,1080947480969519125),(1017,486439342995816468),(1019,29319845686869884097691656),(1020,27808430166941764950343700),(1021,3481897),(1023,2629724),(1024,753696),(1025,2629913),(1026,1098995421160382485),(1028,1108007568553975958),(1030,136904701681848),(1031,136905708183736),(1033,140754199847065),(1034,127008022667411),(1035,136905372737720),(1036,991326),(1037,1108012517093875847),(1038,3407982),(1039,1108009218089869462),(1040,1153054011731746992),(1041,1013430327111630998),(1042,1585320400853270560),(1043,13209309965288424726560),(1044,3375225),(1046,124809201172684),(1047,262472306053471625983361122370),(1049,140754200223957),(1050,136905574113464),(1051,3113067),(1054,1153054010859307221),(1055,127008492937429),(1057,2539671),(1058,393238),(1059,544953148775776264),(1060,1603340847884836932),(1061,1085476375001964680),(1062,1860046576266395685),(1063,1080956828496298008),(1064,127008023158934),(1065,8302030245798761267240),(1067,1008890439170834528),(1070,770080),(1071,2301984),(1072,9187564039927511089359),(1073,729663413110751364),(1074,1950076232515371016),(1075,127008023117960),(1076,1117025213370474616),(1078,1080983771162443888),(1079,1012719580152844817852717539348),(1080,1108003719927685279),(1081,1026937276561686660),(1082,9076838540037124849798),(1083,13960265861),(1084,1026937277233332422),(1085,936857587298787463),(1086,125908847075475),(1087,60479649800217),(1089,1153045214095073440),(1090,981897982156251268),(1091,7382777938),(1093,1035950524204638342),(1094,1878170384773709844),(1095,6198822165229935296552),(1096,9076811512392851906713),(1097,29319919527919614859411478),(1098,1121517267790217412),(1101,20670423085),(1103,756688860038086696),(1104,1121526065091354820),(1105,1108003720128938134),(1106,1121527164602982497),(1107,127008023118020),(1109,940927521056136963846194741254),(1110,1153054011597529264),(1111,1153054010859307168),(1112,1540278906820018201),(1113,991254),(1114,17593863946260),(1115,1098999269653364869),(1116,175923538354197),(1117,604181237950387025266886254740),(1118,69219231389185426411004063),(1120,8120967193),(1121,125908847091925),(1123,14765695109),(1124,6510272534),(1125,720660063086321797),(1126,29058850841),(1127,562165247730158334401667718816080211836994),(1128,1121516718168203417),(1129,125908377288852),(1130,1031440326299287684),(1131,127008023019656),(1132,1085491220020125855),(1133,1157557611291771016),(1134,9224371956932157210771),(1135,131956831281231),(1136,1108003719927685270),(1137,1116976830227726456),(1138,716156463458975889),(1139,6577340436),(1140,1098995421161300116),(1141,3539036),(1142,262166),(1143,127008023093384),(1144,132505044287624),(1146,1121518367436087431),(1147,1121530463808921815),(1149,1153045214430625887),(1150,1099008066820260053),(1151,25636380759),(1152,3099161103420054618116),(1153,123709487833223),(1155,1013431976244936864),(1156,125908376780947),(1157,8121098343),(1158,134155184283795),(1159,125908847075476),(1160,1153045214430625945),(1161,936857586560737447),(1162,1026942225304125638),(1163,114362363879569),(1164,114362498228377),(1165,936857587298803845),(1166,1013431976714698905),(1167,1013431975909367967),(1168,20804460569),(1170,117111277027461),(1172,8302039254093500825732),(1174,132506252247176),(1175,125908376821907),(1177,1008928926910234782),(1178,1585320400853270553),(1179,9150301217023463555192),(1180,981899629007347752),(1181,981901280825409620),(1182,794662),(1184,1842008533156143110),(1187,27985190997),(1189,12483715221),(1190,62871780459304331032797317),(1191,1117016417478754424),(1192,15369674915),(1193,2547822),(1194,210014103674967),(1195,1031445275242807444),(1196,127007754363015),(1197,130305886814344),(1198,968375635985817751),(1199,1585320401323090000),(1200,1099008066820259877),(1202,8120967255),(1203,132505782591621),(1204,828750302635253896),(1206,25569402983),(1207,136904567349432),(1209,12618036868861837647879),(1210,123709958094993),(1211,1121528813736173783),(1212,6510272537),(1215,7584145456),(1216,1026937277165666436),(1219,3407894),(1220,1261083213888143380),(1223,14965989401),(1224,1121528813467713696),(1225,134705074331846),(1226,3113197),(1227,262471398731606831842753298436),(1229,8302021238599640678559),(1230,1121527164602613857),(1231,1112521064725446852),(1233,15101239429),(1234,1121518367436087494),(1235,7584145449),(1236,68010268689594547740885152),(1237,135255433986211),(1238,15503482966),(1239,1121530463808970977),(1240,1121530463741862112),(1242,1121531563253473504),(1243,8449568168491235999881),(1245,981902930092851399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466317,get4 s2466317 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466317 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a434281250055 0x1a601980830c16 0xcc2f980890085 0x1a401580830d26) (w 0x1994305865280d3 0x122c019808300d2 0x187c2b881e880d3 0x9cc47f893d02a2)) (q (w 0x10c019802b086a 0x1414062403380d2 0xcc01583f50106 0x4cc26080ae8087) (w 0xb5c09f80c70d5a 0x2041c681b3012e 0x3b423688cb066e 0x194c313814911a2))) (q (q (w 0x24f40a881950c76 0xcc02084cb086a 0x9a40ad81530916 0x10c0158267041e) (w 0x7ec0c540698106 0x13ec27c818705c6 0x234438a876108da 0x194c2b4856b0292)) (q (w 0x1a40ca868f0c76 0x9cc21a893d02a2 0x122c019802b0106 0x19f434240698086) (w 0x234407984990766 0x52420c88a50752 0x5440ca868b0ca6 0x20c2658435127a)))) (q (q (q (w 0x10c24580330056 0x1dc4322402b80d2 0x1a401980830056 0xce3ea88768057) (w 0xd1406f841f1161 0xad440d82cc8087 0x20e006848280d3 0xa842f7833f0b81)) (q (w 0x101c11283f2810f 0x5c009877e8113 0x2be0b6812a812f 0x1860b380610811) (w 0x20a062c30707b5 0x60c0cf40838026 0x1e343c580d7017a 0x53a079c27311da))) (q (q (w 0xe6c39a82c30342 0xea440682b10ee2 0x49628283a88227 0xb0c1d488db1141) (w 0x203401580f7048a 0xb0424d85128257 0x48611781208263 0xb3c04380150152)) (q (w 0x63409581310272 0x1a0c12282c30c2e 0xea40898125060a 0x132c2628419101a) (w 0x382054c02b01ee 0x2a414f81258196 0x1092095c0170012 0x132c44a837b1296))))) (q (q (q (q (w 0x1b640a6413186ba 0x1ada099c6b90d8e 0x4ee01587d310fe 0x235a09fc7d30d6d) (w 0x4ea0a4c519036e 0x5240a6c1330afa 0xac07b8435048a 0x5c090812b0262)) (q (w 0x1fa090c4cb09c6 0x4ec099412b86aa 0x21e2098c02b086a 0x5320a4c4430936) (w 0x10d428281490562 0x53e01587c90152 0xad4043812b0019 0x53c01581210562))) (q (q (w 0x6dc49288628257 0x4ac4d584490346 0x3dc0908245029e 0x48626584e30056) (w 0x1412095c13910e9 0x132c3e481210d06 0x1c14f80688243 0x139c0a48340829f)) (q (w 0xc3422481b700ee 0x53c43a844310f2 0x132c0548121098e 0xe2c1f380f48293) (w 0x2400681310e7a 0x11cc186814910e6 0xac07b844310f2 0x484263814f096e)))) (q (q (q (w 0x532004c4cb0152 0x13aa098c02b086a 0x1b1c35c80df068a 0x52601584cb040e) (w 0x10e36380430d71 0x52409dc4730275 0xac15082b10086 0x2609084c70012)) (q (w 0xac021c13f0d8d 0x10d44bc81328243 0x196a090c1210056 0x195a09fc52107ce) (w 0xb320a4c93b07ce 0x16ec14185331312 0x3041d983fd07d6 0xc64185813f0292))) (q (q (w 0xe2c43c80d50796 0x132c09082b10e7a 0x2425f80a90056 0xb3c0db8244827f) (w 0x3dc189830b07e2 0xac41c584e30056 0x8c40b941498996 0x57c45b80a504f6)) (q (w 0x52441683a1082e 0x132c158873d0716 0x29625a84bf02fa 0xad412281450a09) (w 0x3dc3e484cb09c6 0x51600484b50056 0xdd445b812504f5 0x5f44168145077e)))))) (q (q (q (q (q (w 0x2409f84b5097e 0x2425a89b0824b 0xc9448941458916 0x1b420a6c2ad0b1e) (w 0x9140a686dd12f2 0x12d4271802b01ee 0x2409f80a50996 0x2252004c145024a)) (q (w 0x296004828d078e 0xa340af82ef114d 0xfbc07882d6824b 0x23bc4c9817900e2) (w 0x4c428c873d0562 0x203c22384b5096e 0xb5405484cb106a 0x23ba054c00905b2))) (q (q (w 0x4c409fc519036e 0x2a400484b5098e 0xd5c06588e8828b 0x6dc0388449010e) (w 0xa3403481450056 0x24054813f0262 0xcbc28240878996 0x4c4146808705a2)) (q (w 0x1f240548009027e 0x3c41f74087828a 0xe2c03880670502 0x48415888ef0e7a) (w 0xb5426584bf014a 0x26043800905b2 0x4ca043c9530479 0x10d4122812d101e)))) (q (q (q (w 0x2401580f70996 0x203c09d899c814b 0x240528245025a 0x2601580f70996) (w 0x83c36184ff1041 0x21c42280c108e6 0x29601580df0576 0x2a617b84ff0281)) (q (w 0xac05286b70da2 0x1f8c04340a58012 0x1c24385856904ce 0x3c606f89210ab6) (w 0x30424041218056 0x29409086b7025b 0x39424340a58056 0x19c16e858507e2))) (q (q (w 0x4a40ee82b50346 0x131c4d783c31346 0x25642df40e58012 0x268c48680b506f2) (w 0x39436882bb0786 0x131c35389af048a 0x2401580f7014a 0x5244d78096814b)) (q (w 0x1f0c263812506a6 0x12fc0b940e58012 0x26bc1228677036e 0xac07b84cb09c6) (w 0xcc08980e510e6 0x29415880090f86 0x6dc40b826c8057 0x12dc02284490f8e))))) (q (q (q (q (w 0x394439802b096a 0xac408987c30066 0x2600484cb014a 0x13ca015c32d012d) (w 0xeb44004033876a 0x15ac30981e2808b 0xec43b0851d00a2 0x14613982f7076e)) (q (w 0x29627c87670dc9 0x1c8c3c5845f12c1 0x7ec06d80f281cb 0x564052893d11da) (w 0x36e44d84ee814b 0xbdc2a7873f005d 0x1c5c3f5402f868a 0x1e8a089c75d01e7))) (q (q (w 0x18cc436833b00ee 0x54c0aa83e507be 0x99c1348665041e 0x13420289188243) (w 0x213c121881302d6 0x15c409041258c9a 0x4941e584fb0c3e 0x19741f186c88243)) (q (w 0x1e40268918824b 0x3ce07984fa809b 0x204c0b584050099 0xd2435e404d8486) (w 0x1b8432380b50182 0x3cc02687e10902 0x13609083cb0012 0x10a40e0820f0fb1)))) (q (q (q (w 0x1d2c027892d08be 0x10b2079c04d00ce 0xa7c07984ab0372 0x138425d8339102e) (w 0x19c496800709fe 0x80c3be40f3809a 0xa3c17a84570956 0x19c496874b01e6)) (q (w 0x13419c84ff0012 0xf2c3c984f681e7 0x2084456847308be 0x3cc445874b037a) (w 0x13fc47b88170012 0x6f441040f3809a 0x48618783130e96 0xb1c43b87c51109))) (q (q (w 0x54c0238411022a 0xce400488f701e6 0x13427f88170242 0xb8433d804681e7) (w 0x104408a87c5122a 0x22b2023c1210672 0x45610181cd08e2 0xce443c86cf0efa)) (q (w 0x11c0a987228263 0x13fc40b80f3098a 0x22b422f8009009a 0x2427f877d0406) (w 0x6f44964047809a 0x4ce19c84a908ae 0x122410180470b39 0x48407984c50266))))))) (q (q (q (q (q (q (w 0xce440b84ff0012 0x4542444047809a 0x1d0403385f50266 0xdac25e888b061e) (w 0x11c263872b1066 0x13427f8009102e 0x1364b68558808f 0x3ce00487e10c8d)) (q (w 0x1f7c3b2807d0cbd 0x1f84004824302d6 0x101a079c48b01e6 0x264419c8153008a) (w 0x3cc0a3864d09fe 0xeec33d4045808e 0xf0c48640f38e62 0x304230812e822b))) (q (q (w 0xb444a689808243 0x24c19d807710da 0x54c0aa863302ee 0x12dc259866504d2) (w 0x4ce090856b098a 0xce409887c5080d 0x4ee00484ff102e 0x4ce06086a10265)) (q (w 0x24c0bb856d012d 0x1c2c27883ad02c2 0x18c419d8060827f 0x197409f856b04de) (w 0x131409d81330dce 0x154a030c4b3096e 0x4b4379823500a2 0x210c1c741338182)))) (q (q (q (w 0x153c1a184cd0e12 0xbc11a88e70da2 0x30400486ef082a 0x48402380450266) (w 0x1f9a017c0450266 0x8e425d83ad02fe 0x50409d874d080e 0x18401784ff0672)) (q (w 0xbe02280c1008e 0x75a030c0f10d85 0x186030899102a6 0x4ec090c7e10d85) (w 0x4ce00486bd0e9a 0x133409984ff0241 0xbc35e80610d6e 0xbe02280470012))) (q (q (w 0x23dc3a0836701e5 0x1862638353134a 0x116a079c3c3005d 0x237c3b0870b1156) (w 0xaec043855b016e 0x1bcc36880df1242 0x1f8407886ca8267 0x24342df80350266)) (q (w 0x11400480f31346 0xbc03084c704e6 0x13fc41e4061808e 0xbe023802f00c2) (w 0x178c303831d119d 0x105423a84610ab2 0xfdc24982a6808f 0x1d7426f8047076a))))) (q (q (q (q (w 0x11e23a8461082a 0x11b2030c3c5015d 0x1044205832d07ba 0x3b432940af9106) (w 0x133437a84e081e3 0x4ce28b875c81e7 0x156209dc74d0d15 0x1e42023c0470e2e)) (q (w 0xaac04f413f819e 0x51613c8686813f 0x240c32941478d2a 0x5361f386528293) (w 0x1a320a7c1450d09 0x13b4004848d0f02 0xe2426b83f70d2a 0x14c438587070bfe))) (q (q (w 0x1a2a0a8c52d0a56 0x1a142e888d30c12 0xd0c2568345087a 0x1b6c1c4852907ee) (w 0x2d4340868f0636 0x3ec01c8003087e 0xc6c36d803b02a2 0xe0ac86810d1e)) (q (w 0x1c1c1c483f70f11 0x2434a84d70bee 0x1b6c01d80030d1a 0xe340868f0636) (w 0xa941a5815101fe 0xe606e800102b2 0x1a54423834b0005 0x56401c868d0012)))) (q (q (q (w 0x23f2000c0dd0002 0x118434584c90832 0x135c34a400388be 0xee33986528073) (w 0x1a3206ec0cf0c75 0x1a4c28084750012 0x58e1f0886082a3 0x23a40b3c0b50f19)) (q (w 0x3720b7c4c706a6 0xd4c474816f02b2 0x227c3ca40dd898e 0x189c19b80810366) (w 0x2004076815302b6 0x1a141d987d30c76 0x4ea040c65301ba 0x1a3c3408505008e))) (q (q (w 0xe041fa80090d1a 0x1a141d98693099a 0x1b92023c5e10102 0x20621985310ade) (w 0x3760ac8791016a 0x1a1c06e813f0c75 0x223c47240dd808e 0x2435482bf0522)) (q (w 0x56c313865305aa 0x97c08f413b808e 0x1a0428783450f76 0x2434682e30d1e) (w 0x1a1c06e86850766 0xc8208fc13b008e 0x3fc49a80550002 0x1c1c2c585330b5e)))))) (q (q (q (q (q (w 0x14341c385470b4e 0x2e40b883d10b52 0x1fe41a58893017e 0x47c31d815901be) (w 0x1a34171868f0d02 0x1a141d983450012 0x6023868701ba 0xecc00080b50a1d)) (q (w 0x143a000c0dd0d0a 0x11e02480b50766 0x126468809f08d9 0x15602387d30c75) (w 0x11bc470814d08d9 0x23b204fc353099a 0x1a140ac809f01aa 0x11c31d800100aa))) (q (q (w 0x2d4040868680ab 0x11c31d805502b2 0xc74231870c808f 0x18ec024865280ab) (w 0x12600086850fa6 0xe8423683e90ca5 0x19ec05684248103 0x11bc47a89a50b02)) (q (w 0x20426384cd0cd2 0x105c3ee82950836 0x400480490f7e 0x116c31d4049808e) (w 0x1a1c1fa83ed111e 0x1c0434340818796 0x160204fc3ad0092 0xb4c28a8035118e)))) (q (q (q (w 0x224c05b80bd076a 0x56406f834b116a 0xbf41e5868f0d02 0x2b62cf8384806b) (w 0xfd433484e507d9 0xebc3e740b9898e 0x2b406a80b8817f 0xd5c01a863b0796)) (q (w 0x1a1c26383790686 0xb4040805e815b 0x2b40a9815b0c4e 0xc5418580350c76) (w 0xd0c1aa835708da 0x131c04f837706f2 0x1a1c02380010cd2 0x1c4c342402d8092))) (q (q (w 0xb60248687005a 0x21242e5860f09dd 0x21fc31d403588c2 0xc9418b87d108e6) (w 0xabc34580350d26 0xa0c149846d0116 0xddc070890d0b02 0x243468001118e)) (q (w 0x124343802d0ca6 0x1a1426383ad008e 0x12434387010766 0xd4405085248003) (w 0x1b1400486bc805b 0x13e406284fa806b 0xefc1e38096808f 0x4c00686ec80bf))))) (q (q (q (q (w 0x22e3ff86aa8103 0x1f62015c3230055 0x104204bc1550436 0x220c4a787d7020a) (w 0x1561da8054813f 0xb4c2bf847b110d 0x10542788033075e 0x28638584ee8067)) (q (w 0x2b6159887b1145 0x344064804104f9 0x32c49440b981ee 0x12c405680ab118e) (w 0xcb414683530e82 0x32402082d6818b 0x202206ec0f701a2 0x179406580c501ea))) (q (q (w 0x1d0425880ad01ba 0x2ac196828d06a6 0x207c4dd83908157 0x2b6261849101ea) (w 0xacc1c988230025 0x228c08182cc818b 0xd4c24880b904f6 0x10406480d10156)) (q (w 0x3bc06240b981ee 0x2e4258837504f6 0x3dc06880c90082 0x199a05cc0ab06a6) (w 0x2ac06280d51166 0x1952062c4cd1206 0x3142df83390bca 0x1792062c0cb118e)))) (q (q (q (w 0x124405685bf0672 0x2e446380cb018a 0x5a05cc0ab06a6 0x2b2062c8dd07ba) (w 0x31419c85e50bb6 0x12c424884b30986 0xa54055835306f2 0x3142df80b906ee)) (q (w 0x130c2598377052a 0x2e41bc84b10922 0x2ae1e180ab06a6 0x1e2428d87370771) (w 0x2b626a85f90e16 0x1b9205cc7ab09a9 0x11dc4cb40c58ae2 0xa3c235842a8193))) (q (q (w 0x1c2c28a803281a3 0x15ac0ce80d7017a 0x9a43d288ed0f1a 0x1b2c34d86cd02b2) (w 0x1de429d40338012 0x19643c6878b016a 0xa543c340d78c82 0x33c19e88e5122e)) (q (w 0x190406b815b0c5a 0x1adc32c86c90066 0x35e3a786868067 0x1b2c00480b90da5) (w 0xb4206bc69b01ae 0xeb43b440dd92ce 0x6643cf87a50e22 0x38634380090d96)))))))) (q (q (q (q (q (q (q (w 0x38427f89a70da1 0x1b4c00486cb0d0e 0x142c3f086d081c3 0x1b4c00486cb01c2) (w 0x56c039862c81c3 0x1b1c49e80e5032a 0x1ce36984c501c2 0x138a077c1b50a1d)) (q (w 0x90c26280730976 0xecc07740738da6 0x1414039803301df 0x1b4c07086c701ee) (w 0x9d2019c6d31026 0x8e2f886290046 0xcc07080d70d8d 0x1ce06788d28067))) (q (q (w 0x24bc4a8806f05a1 0x3543b940d78526 0xbc4184808281c3 0xa4c264842b059a) (w 0x25440378355097e 0x9f206bc0d7125e 0x19616882c700ca 0x402039c0d700e5)) (q (w 0x180429985cd0f36 0x26dc46940d789ae 0x961498071004a 0x34403388f10025) (w 0x12fc1aa88d504fe 0x25441ba864b121a 0xb2a068c2930992 0x20c46a827f064a)))) (q (q (q (w 0x20e149895106ae 0x2ce00983250165 0x55c27380d70d69 0x127c03d80190376) (w 0xb1c382842b067a 0x177414085ef059a 0x234c05a80cb04fa 0x1cc26489510106)) (q (w 0xefc05983c3075a 0x1ee14980d1078e 0xefc03d802501b9 0x22d2012c29301a2) (w 0x7436d407b81be 0x18d428082268107 0x940ac81550dbe 0x2422059c0730c9e))) (q (q (w 0xeb404540cb8196 0x32c03f83750896 0x1bec14984c9097e 0x15d203fc0b3004a) (w 0x9414984c9078e 0x19c4db407f80fe 0x132403f83750252 0x1fe01286fb0526)) (q (w 0xb42068c3d30e51 0x9436f85850056 0x250206bc29300fe 0xb3206ec86f0e4a) (w 0x1bc406886d30556 0xa4c26485750832 0x35c03f80b30df6 0xf1c012805f075a))))) (q (q (q (q (w 0x16bc06e840081a3 0x1eb42d387070a66 0xa744ab86950686 0xad443e85bf01a6) (w 0x10642ba85ed0542 0x1bdc35982930992 0x9437d807f0166 0x35c06888c30da6)) (q (w 0x223203fc0730c9e 0xa4c1be80b50ec2 0x20c20040d381a2 0x14b42d8810101f6) (w 0x2cc37b86b301a6 0x230c36980250df6 0x2d4039864f01ae 0xa4c0bf870506fa))) (q (q (w 0x6c09a408381a2 0x8f200dc5310b6e 0x37c06c801b0ac2 0x156c05a873a8037) (w 0x6741a1823f12ae 0x20c06f801b04be 0x1bdc35980250df6 0x1cc32780d70166)) (q (w 0x230c369807f0de2 0xce4483401b81a2 0x20e329816100ff 0x194c1f281610651) (w 0x15c4137863a8167 0x2ca068c4d50c02 0x247a059c4d10786 0x2cc23683330f42)))) (q (q (q (w 0x135c2fb87150ca6 0x34c1ef807e81a7 0x1a2a03fc65302c2 0x214c48780d38fd6) (w 0xf2c3ae868c81af 0x140428d84070006 0x17dc38a885309a2 0x2cc03f869309aa)) (q (w 0x189c06780d08007 0x2cc06b80030676 0x13542fc870b0d26 0x2594344400380fe) (w 0x2304344407f8006 0xb442640038006 0x1a2c1b082330312 0xd4c1d683790992))) (q (q (w 0x1fc343863b019e 0x180428e84ef046a 0x13c400184d70bee 0x19a43e540038bf6) (w 0xc34a80490d12 0x1a5402486890eee 0x1f84346402d8006 0x1fe00186950012)) (q (w 0x1fe03f80830d25 0x1a5403f80010d11 0x168c053407f8006 0x187c30d819d0a3a) (w 0x1a1c1b084fb0e22 0x1a3403f83cb005a 0x3dc00186950012 0x1a1c4c7807e8007)))))) (q (q (q (q (q (w 0xe001863b005a 0x6742b182e904c5 0x1a1c27d87110c3e 0x1a04000868912ee) (w 0xb63f08693083a 0x13ec30d876d0071 0x124344402d805a 0x240a3404992ee)) (q (w 0x4aa03fc0030d0a 0x10643e180b10056 0x3a041c2b1099e 0x10bc1a0400f899e) (w 0x24e41868967004e 0x29e14b8877059a 0x160403482ed0271 0x133c20c800f014e))) (q (q (w 0x3e04182b10736 0x1a6016868d00fe 0x1a4041c3950ca5 0x1a3420c807f0562) (w 0x1064041402d805a 0x12007c00f0562 0x1a4420440058182 0xecc34483cb0672)) (q (w 0x1a4a034c0030d0a 0x1a3401680691216 0x17e438584f1001e 0x2574329400f89aa) (w 0x12fc034c38f12de 0x1a54266802d0796 0xf2c034407f801e 0x3c34a84cd005a)))) (q (q (q (w 0xf2c3a2865280d3 0xa5c262866a8107 0x19ec013895a814f 0xa5c3f480a70862) (w 0xd6c1ac808304fe 0x1314024807f00d2 0xb4334800f0d2a 0x3e0018685028a)) (q (w 0xf2c4c887e10d25 0x1a240b080090d1a 0x194c00786950002 0xf411e400f805a) (w 0xb9401b40278476 0xffc1ea80c106e2 0x14cc2cb85b70806 0x135c30085f90bfe))) (q (q (w 0x56400783ad0d1e 0x1a52016c0030d0a 0xb601680378002 0xc342871301dd) (w 0x23c3ae402d805a 0x24346800f075a 0xc34282790d2a 0x165c3858252807b)) (q (w 0x18643874049868a 0x3c1d6841d0092 0xf641eb80090d1a 0x1a1413c8695007a) (w 0x674131403d8006 0x8d43cf86130176 0x1a4c27f814109e2 0x1a54004868d007a))))) (q (q (q (q (w 0xc342868104f2 0x1a2400783ad083a 0xef4236403d805a 0xb4344800f078a) (w 0xc3f686848093 0x1a631d800f075a 0x3a42c082971235 0x12433d83230726)) (q (w 0x1a43a383c5077a 0xb4344803d0d0e 0x2452007c669001e 0xef4236867b0646) (w 0x3c0018669078a 0xb142a18652805b 0x227c07881070076 0xb60a4802d02d6))) (q (q (w 0x1a1401685cf0d11 0x1a2400086950006 0x1e2434a402d805a 0xc34283b30002) (w 0x150c1d687ec8077 0xc342865302c2 0x1a2419c802d0c76 0x10e426b402d8076)) (q (w 0x3c34580030d0a 0xde01b802d0d26 0x3c34583ad0ab1 0x1a4c00780d28077) (w 0x54427c403d805a 0x181c38a8691015e 0xdc344802d007a 0x1db40048038806f)))) (q (q (q (w 0xec026860d0d1a 0x3c3458037075a 0x4c2016c02d0d26 0x4c201bc00909fe) (w 0xc01b403985b2 0xf140444037801e 0xce401c803705aa 0x1a5427f8009001e)) (q (w 0x1a1c001868504f2 0x1ecc3494037805a 0x243468415006e 0x3c34582790d2a) (w 0x1a140168687068a 0x53c34a400f8006 0xb400786890002 0x201427840018006))) (q (q (w 0x3e06088b48007 0x2016c15b0cd9 0x18c0004037838e 0x1c2c00182348073) (w 0x182c00040038ec2 0x70c000403b808a 0x860108900807b 0x18ba022c715008d)) (q (w 0x190a024c62102b2 0x2b2026c15502b6 0x1c5427c881908f6 0x202031c4d70bee) (w 0xb7c16d827d0ce6 0xcf4164406985ae 0xf741f082e080ff 0x135404a86008103))))))) (q (q (q (q (q (q (w 0x408b89510b72 0x11f44c8408384f6 0x158c30f84fb0796 0x242e181990482) (w 0x170406f80830cfe 0x20e13d80010b7e 0x24a4204815304d1 0xce426c86010ae2)) (q (w 0x16fc055829f05e6 0x13fc24484568113 0xa7c16a80890cfe 0x9ec1c089ad03a6) (w 0x2262df83390156 0x1fb41d6834f0811 0x16f4044828f0102 0x16fc05583390082))) (q (q (w 0x104041808184f6 0x11f413d408984f6 0x266c2b682e0811f 0x1e2432883ad011e) (w 0xce4044802f0d6a 0x226146827b0b7e 0x19fc020802f0105 0x170404485bd04f2)) (q (w 0x102017c27b0102 0xbc2f7827b0fa6 0x26b413d40818b7a 0x151c39b80be8107) (w 0x209c3a4821d0a9a 0x1c2c300857102b2 0x134c2fb87750bf2 0x119c0ac8301005a)))) (q (q (q (w 0x109c314884903ca 0x17fc2e387750b6e 0x105426985f90bee 0x16b40e880830b86) (w 0xbc2f7828304e2 0x5640b3402d8b72 0x17bc0ec83a306f2 0xd4c263817b005e)) (q (w 0x19fc040827b099a 0x10413d85c1005a 0x10413d402d84f6 0xbc2f788c10107) (w 0xbc21b85ee8113 0x242e18083005a 0xb613d80890cfe 0xb413d89510101))) (q (q (w 0xae19c802a805b 0x752017c04d0091 0x90c0004049863e 0x2040c4e7009b) (w 0x1dc00040838442 0x1e603c800080ef 0x2036c06d0001 0x63c000406780ce)) (q (w 0x1c603880008113 0x642000c1c50001 0x6ac122408f8356 0x29e0d58246812b) (w 0x23a015c02b058d 0x1fa4218808f83e2 0x23c21540ad898a 0x134271408f8862))))) (q (q (q (q (w 0xb32057c4c5099a 0x16cc41240b180f2 0xeb405a87f68167 0x1bfa068c3750e4e) (w 0x264c1c883cb01aa 0x2cc2de80d10962 0x2ce13f827d005a 0x2ca03bc0771095)) (q (w 0xb3416380530632 0x177403b801902ae 0xb401585210162 0xb7c16b827d0b7e) (w 0xb421d402b85b6 0x2ce07b804080a7 0xb4059827d0161 0x1a0c07689328163))) (q (q (w 0xddc41f873d099e 0x17c43ac80b50b86 0x16e426a86010a3a 0xb42df80730156) (w 0x17041a980b10502 0x34601285be8167 0x1dd406880230b71 0x171c300851d0a8a)) (q (w 0x34605884d70bf2 0x34e0bc858f05c1 0x34c032831912bd 0xe0c3c883ad077e) (w 0x170c067802d0b7e 0x135c2ff85b701a2 0x20a405980530bde 0x14c015811880a7)))) (q (q (q (w 0x10416d82df05ae 0x104034402b81ee 0x14c1b985c101ee 0x1fc0d3801880a7) (w 0x17bc26d86010ae2 0x9f401685bf00a6 0x6601580f70082 0x16e2015c04d102d)) (q (w 0xa0401680ad0a06 0x6435a80090b86 0x12942ee40198162 0x1f4c2ee40418032) (w 0x54c39940538032 0xf8c06a8277001e 0x23dc25b86550b0e 0x177402985ef09fe))) (q (q (w 0x1ad42df84cd0032 0x564400400f8082 0x17bc0af83ad0083 0x16f41a9802d0c22) (w 0x14e00c85dd001e 0x1e241d6853d06ed 0x1ad400785bd005a 0x12f4395400f80a6)) (q (w 0xb42df84ff0c22 0x14c31e86b480a7 0xb41e18377016a 0x644bc85dc805b) (w 0x3c2e0802d0bde 0x3c1b785c0805b 0x642ee802d0b7a 0x661d984f4801f)))))) (q (q (q (q (q (w 0xb604482970f05 0x22ba029c079059d 0x3cc06a88ed02a6 0x19627f84fb0796) (w 0xc3409c8877001d 0x133c1cd84190412 0x113c42240698562 0x2054034407f8b06)) (q (w 0x175c044800e80d3 0x54c000803712d2 0x22612e80e5041e 0x215a047c4bf011d) (w 0x2b6084810d0072 0x2c601b81fd0079 0xe0400384790062 0x1e03c804d0012))) (q (q (w 0x13c16784a10a09 0x2401e80370162 0xc60408079009a 0x17a435c84bb0111) (w 0x1b5c34f84c500e6 0xde03c804d0012 0x1ac085815302cd 0x432d81a901d6)) (q (w 0xdc0c981cd03ce 0xc403c804d0012 0x2ec4cb4001800e 0x13c42c9825f0186) (w 0x1cc35c8345046a 0x187430f80230daa 0x171c38587fb0baa 0x157c2b085630ec2)))) (q (q (q (w 0x3dc36c823b0ab6 0x2436b80010332 0x1e23a86148003 0x9e436c869f00c5) (w 0x2e2011c0010dbe 0x436f80230d3e 0xd1420a88e68003 0xa4c04788948047)) (q (w 0x20c2444031898e 0x3a01bc2490946 0x3600b8013001a 0x4e01c806d001d) (w 0x188a00bc0010d8d 0x93201cc16d02c2 0x153429a81cb0222 0x5c321403d843a))) (q (q (w 0x13e199800c802f 0x18e08780e70025 0x3a036c9470e41 0x2e00a800b0022) (w 0x460ae80ed0219 0x23b40a580bd0119 0x6ba00ac1590f1a 0x193a041c0cf02ba)) (q (w 0x231c3bd8083002a 0x1acc37b83ad0cce 0x20e1d986c5076a 0x1862044c1210069) (w 0x131c1e584fb0006 0x23600583530e62 0x23e34b86bf0029 0x18fc02680790021))))) (q (q (q (q (w 0xed40468657011e 0x20e04183ad0766 0x1dec42885030de1 0x6c46386e90cce) (w 0x171427d40b18d8a 0x2ce32f865d0c52 0x2cc43883e70019 0x230c1e58283051a)) (q (w 0x241a9873102be 0x2c4047800b099a 0xeb404183b3076a 0x2ce0678646811f) (w 0x22f205cc0cf0c89 0x33c31b40d187d2 0x2cc2bb80b901a2 0x57c20b8283016a))) (q (q (w 0x34e00580090e62 0x23c069874f0069 0x20c1d683b30162 0x20e04a896e806b) (w 0x23e36a80d10cb5 0x195a058c4ff0235 0x2c40068333044a 0x34635c816309fe)) (q (w 0x13fc48880b1009d 0x234068404f82c6 0x1b74089808e811b 0x23e1e580090dae) (w 0x49433281130cbd 0xf8c14c80d18796 0x57c04783e107ba 0x2c00483810e62)))) (q (q (q (w 0xd41d6808d0112 0x16c40185aa8113 0x1460c2805080b7 0x8d4046c0450a9d) (w 0x1f3434f86d90702 0x1b5a047c3b70762 0x35e00480d38fc2 0x23e01a808f0111)) (q (w 0x1b6411d855d008d 0x1b5c1c081990d3e 0x3b405640478012 0x2b6026865b02ba) (w 0xedc1d8808f008e 0x18da023c089006a 0x8940928183027a 0x341998061080e))) (q (q (w 0x25dc0b184ff0162 0x1b82030c3ad0702 0x18ca047c6e7134e 0x182c326813712ea) (w 0x20c04740d98306 0x23e1f180d90012 0x20c06880d90cb9 0x18404780090702)) (q (w 0x1860238089075a 0xf8c33988d11351 0x1992041c00b02d6 0x24041865f134e) (w 0x11c03083ad009e 0xf2c0a9885c809f 0x3419984070822 0x1860b184ff0162))))))))) (q (q (q (q (q (q (q (w 0x1bcc326808d05ed 0x1841c087e104e6 0x191c09686ee8107 0x18603080090106) (w 0x13403c87df0f09 0x11c027806102d6 0xeb404483b1076e 0xeb446c4047806a)) (q (w 0x199c02380350dbe 0x58404f404f808e 0x1b7c02785010cce 0x24a01ac047006a) (w 0x11e1ac881f0972 0x13e0ac80351001 0x180a030c6df0c9e 0xb2023c393008e))) (q (q (w 0x2c45d402d80e2 0x1be005806e8107 0xa2044c00b0445 0x2c3aa40298016) (w 0x2ac3f686c48017 0x18601a864f00c2 0x1cf4434806f10cd 0x205426780ed0f2e)) (q (w 0x424063801280df 0x1f8437d4013821a 0x1d7c358408d8de2 0x6bc3a180c70016) (w 0x199c030815d01da 0x2a047c06100f2 0x5a44b482cf0fbe 0x69c31a8075067a)))) (q (q (q (w 0x29c11d87090ad2 0x23404780610332 0x11a005c6f10dbe 0x5ac07683e302ee) (w 0x2e030800b0cce 0x184034860b0dd1 0x11e04786fb0016 0x2c023806f0ccd)) (q (w 0x3e44c3400b80c2 0x11e400850f0006 0x1b82030c1ad11d5 0x1f843238069814a) (w 0x14143a680d70012 0x191a037c00b099a 0x2363f08481023a 0x2c004806f0156))) (q (q (w 0x193402786dc80df 0x1fc4287404f80de 0x1bc02780ab0d86 0x182c370404f806a) (w 0xec32e406f934e 0x3dc28288910cca 0x138c25b84e7015e 0x13c03084cd009a)) (q (w 0x11a027c0350016 0x1ae2047c353098e 0x181c38a87ed00ca 0x1f4c35e406589e2) (w 0xbe426180368127 0xf8c20384b70262 0xce447b897709fe 0x19201bc4cd0012))))) (q (q (q (q (w 0x1ae2020c041011e 0x25440b40658fda 0x13c01a8040811f 0x67401040418016) (w 0x8d43cf823d0466 0x158c004864706c2 0x27e27886130a3a 0xe0404f80ef0c7d)) (q (w 0x2ac04a8036813f 0x27c3218637102e 0x2c02780350082 0x1060778656806f) (w 0x10204fc02b0159 0x1e407b83810022 0x184266804d101e 0x13c01b8061013e))) (q (q (w 0x1172005c0350016 0x184a008c2a307b2 0x1ba43f58035919a 0xde00586d30036) (w 0xfa003c00705ed 0x18d42d0840d0796 0xd1437b80970142 0x1f4c36f800b0da6)) (q (w 0x239a01fc64f0d8a 0x1c01f846102ea 0xd141db83b10516 0x1acc01b86c50182) (w 0x199c28083ad0dee 0x1bec327800b0da6 0x1b1406086a0806f 0x1c2c3f586e90036)))) (q (q (q (w 0x11dc1ec84f70c32 0x1b4c37d864f006e 0xd4278401b8016 0x193c00586d30036) (w 0xd602e88648037 0x1c2c05b80db0079 0x156c15d81f90ec2 0x37c4908845010e)) (q (w 0xf62a880fc806f 0xd1a01fc0c10929 0x3ec36d801d003e 0xd14060803f10be) (w 0x763f683b705a6 0x193c00580df0da5 0x5542458036803f 0x1b141ec83d7003a))) (q (q (w 0xf2c3338161120e 0x1b4c1e986df0672 0x1bdc327800b0036 0x92c051403f8d66) (w 0x1dbc11a80890a9e 0x15c02c850d013a 0x18d400f803d007e 0x159429b801d02aa)) (q (w 0xd143f683b70516 0x58448386c50182 0xf6436f86670672 0x1bdc35983d307ae) (w 0x6c1e5864f0da6 0x116c369401b8016 0x6e327801b0016 0x8200ec1990a11)))))) (q (q (q (q (q (w 0x232411a823301c6 0x23fc30f87130a3a 0x2c369801b01ee 0xf60d685ea803f) (w 0x8d4119802111d9 0x15ac38487610eae 0xb201fc2690ad2 0x2d4240402d819a)) (q (w 0x24dc027c1af0083 0x1b7c0b586fb005a 0x13a016c01b003e 0x7c36f801b02d6) (w 0x1fac3ce823c809f 0x1ba402780d500af 0xb633386fb005a 0x253c38a87a11239))) (q (q (w 0x238c11a82af0a9e 0x7c36f801b016a 0x1c2c4ca84a6809f 0x21c2ad820f08e6) (w 0x6bc06a823d108a 0xce40298165009e 0x7c36f801b005a 0x1d9c27c402d8cce)) (q (w 0x24dc0d7404f84ce 0x29c03587df11c6 0x7c36f816b005a 0x1b8200dc6670036) (w 0x20200fc64700e6 0xcc320402d8a0a 0x225425f86628067 0x14e263829305a2)))) (q (q (q (w 0x1660ae80630025 0x3a018c8c70061 0x17a02ec07100ce 0x14c1668479055e) (w 0x2414980cb00ba 0x9a4297894080a7 0x25cc09a405d80f6 0x169c2dd80bd016e)) (q (w 0x17e0ac80c500f6 0x1b2406284610a81 0x17416940638016 0xf340ac805504e6) (w 0x2dc01a405587a2 0x37c0ce821b017a 0x16943ec812f0c26 0x114422988370dc6))) (q (q (w 0x15402f403584e6 0x18c034803500ab 0x2c0ac805304e6 0x24069801b0012) (w 0x10dc36e40358036 0x2c01a86ef0da2 0x22a01ac01b0012 0x1b2401883ad02b2)) (q (w 0x17600d800b0c16 0x76c37083ad0061 0xf4c0ac82190c16 0xd402e844d0012) (w 0x267c4da405d8036 0x1b541498031078e 0x6c01a805d0c16 0x2c1e986d080bb))))) (q (q (q (q (w 0xc41d687ce80bf 0x37433c82d280c7 0x17f429685b10ba2 0x18c37387cf076a) (w 0x1b740ac805f017e 0x1bbc35786f30da2 0x24005803500ba 0x13402c40358036)) (q (w 0x2432380b30cbe 0xcc1e9801680bb 0x197202fc0350016 0x18e32280b900b2) (w 0x44c031804d0c89 0x6c029805f00ba 0x49a02ec00b006a 0x7a02fc59b0042))) (q (q (w 0x174305801f8fc2 0x17601a801b0012 0x1d40b480e1020d 0x15ac2ad81a70c66) (w 0x1cc373802d0bfa 0x174377864d019e 0x240058035002e 0x1f8436540358036)) (q (w 0x17600d80090016 0xa6263804d0051 0x37c3f080570dc1 0x2c029800900ba) (w 0xc403740538036 0xf0c00d800900a6 0xec00f4053806a 0x6c0048053006a)))) (q (q (q (w 0xf5c0aa8036803f 0xde06f845b11da 0xa637980290c9a 0xcec025899b0019) (w 0x199431980390ada 0x268c00783c30b56 0x1992007c4c7022a 0x1934067816b0106)) (q (w 0x1b9c2fe856b001e 0x7c36880290062 0x2c26380350786 0x24c36b400f8036) (w 0x6642f3823a803f 0x1c2c2ac82888053 0x186418e82a50b2e 0x2ec061813308ba))) (q (q (w 0x16541e9801112aa 0x461d9834508ea 0x7c35f869700a9 0x3c00580430012) (w 0x1ae2018c01b0fa6 0x2400f8031000e 0x1c62003c00f0036 0x57402680130fbe)) (q (w 0xf424b401f8cae 0xfc03f83fb08c6 0x86413983cd07a2 0x354152801c8063) (w 0x18ac1a688e50a0e 0x18fc018804900be 0x8d405a81990cae 0x1afc34e82330302))))))) (q (q (q (q (q (q (w 0x2435e863f003e 0x2c019800f0036 0xb410c806c803b 0x4400fc0090c8e) (w 0x5c019801d0036 0x4600382730016 0x1fcc02680b500b1 0x4422886490cc2)) (q (w 0x741d983450036 0x1c00580170066 0x5c00e801f0052 0x1e00d800b000e) (w 0x1b74091802d0035 0x1b0c0148007001e 0x2400386ef0dba 0x1af2003c00f0036))) (q (q (w 0x232008c0090fc2 0x43a00ec0f70012 0x5ac02680790082 0x743f080090c8e) (w 0x76003800f0036 0x2400780f70119 0x222c163401f8036 0xf7c006828f0096)) (q (w 0x322006c33b12ea 0x2ec061804f01c6 0x1bac0308481108a 0x444bf82190012) (w 0x7400f80330432 0x46007801b0016 0x2c36886f3006d 0x15b4006401d8022)))) (q (q (q (w 0x8c02d86e70c66 0x19941d68161003a 0x30400486ef0a1e 0x2c368800f0d86) (w 0x3600d80070022 0x4c3ef807d0cc9 0x19340b5864d009a 0x85c1e5872e8027)) (q (w 0x66412e83ad0e22 0x1abc00486ef00c2 0x1b0c00680130c9a 0x1c00d8011001e) (w 0x541da8800800f 0x2c366869b02b2 0x9a43b484fa801b 0xc1d6856b0c32))) (q (q (w 0x13fc39584bd008e 0x1c263800d0d8e 0x3600586b70036 0x3e00d808f000d) (w 0x6c00380a90085 0x3600683610016 0x12f449080030ab5 0x3400d84c70e56)) (q (w 0x4435f80368023 0x4600680070916 0x32009c6d9006d 0x32008c01106de) (w 0x564009401583ae 0x4427f848b002a 0x4600d800d000e 0x32009c09b000d))))) (q (q (q (q (w 0x360088013086e 0x205c04280250da9 0x4404a800d0026 0x5600d800701ee) (w 0x1b6435c805100c9 0x4c0068015102e 0x3dc003801b012a 0xf4c019400d8022)) (q (w 0xca008c00b001a 0x44005800d0132 0x243a786468023 0x2072009c00d0036) (w 0x1d0436784730006 0x1cac0128339097a 0x3400b84c709fe 0x44005801b000e))) (q (q (w 0xeb447d87108007 0x560cc833900c2 0xc35e863f0056 0x24008801709fe) (w 0x2c00680070036 0x166414183688007 0xa84017860d00ee 0xecc3da809109e2)) (q (w 0xcc0018007002e 0x782008c00b001a 0x8cc12e80bb04be 0x4427f8141046a) (w 0x24323834504e6 0xcc001801b000e 0x4c00ec00b001a 0x3400e800f002e)))) (q (q (q (w 0xb9c0a1400f8016 0x4c40a082d5046a 0x2400884ff0672 0x1c006800306c2) (w 0x46007841d0036 0x4e2c685a90841 0x119c1b487e50031 0x73c0094019850a)) (q (w 0x16842d881b10dfa 0xd141d98019128e 0x4432480230306 0xcc00180070916) (w 0x24323800f0016 0x4600682730036 0xce409882250c6d 0x1074008801709fe))) (q (q (w 0xc1b08009001e 0x6c003800b001a 0x2438980008013 0x2c00680330006) (w 0x404d802a8003 0x54003801b0012 0x24000802b09fe 0x8d2000c0070036)) (q (w 0x12001c23d1172 0x426a86010ac6 0x8d411980270042 0x14740014005847a) (w 0x135c30085710ac6 0x259400040038002 0x14742b18004800f 0xe00184d50c02)))))) (q (q (w 0x206422882eb105d 0x9cc000851b0f12 0xe641fc8044800b 0x1e2440c85f705d6) (w 0x9cc33684d50a36 0x12004c0010d9a 0x24000800704f2 0x141c08002800b)) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h14 h15 h26 h27 h28 h32 h44 h52 h58 h59 h62 h63 h64 h78 h91 h100 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u30 := (R u62 (R u32 (R u26 Z1513 26) 32) 62)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2466317 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1158 85),(R (R Z2460 u44 44) u64 64),Z3864⟩,⟨(R u78 Z288 78),(R u101 (R u65 Z1704 65) 101),Z2839,Z4020⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1961 37),(R (R (R Z3312 u96 96) u126 126) u127 127),(R (R Z591 u28 28) u44 44)⟩,⟨(R u26 Z897 26),Z2170,Z3663,(R u26 Z897 26)⟩⟩,⟨⟨(R u1 Z43 1),Z1215,Z2560,Z3895⟩,⟨(R u1 Z415 1),Z1765,Z2905,Z4086⟩,⟨(R u78 Z702 78),(R Z2034 u36 36),Z3351,(R u78 Z702 78)⟩,⟨Z969,(R u101 Z2304 101),Z3718,Z969⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2639,Z3930⟩,⟨(R u26 Z475 26),(R u100 Z1845 100),(R u121 Z2943 121),Z4119⟩,⟨Z767,Z2061,Z3510,Z767⟩,⟨(R Z1038 u116 116),Z2366,Z3773,(R Z1038 u116 116)⟩⟩,⟨⟨(R u100 Z174 100),Z1496,(R u62 Z2764 62),(R Z3975 u15 15)⟩,⟨(R u27 Z528 27),(R u101 (R Z1904 u69 69) 101),(R (R Z3099 u108 108) u116 116),Z4141⟩,⟨(R u78 Z807 78),Z2117,Z3578,(R u78 Z807 78)⟩,⟨(R u21 Z1077 21),Z2413,Z3826,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1168 85),(R Z2483 u108 108),Z3874⟩,⟨Z335,(R Z1734 u36 36),(R Z2858 u127 127),Z4025⟩,⟨(R Z614 u108 108),(R u101 Z1985 101),Z3318,(R Z614 u108 108)⟩,⟨(R u26 Z903 26),(R (R Z2195 u44 44) u59 59),Z3670,(R u26 Z903 26)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1229 u96 96),Z2586,Z3905⟩,⟨(R u65 Z440 65),(R Z1788 u36 36),(R Z2910 u116 116),Z4092⟩,⟨(R u78 Z714 78),Z2045,Z3427,(R u78 Z714 78)⟩,⟨(R Z988 u91 91),(R u101 Z2320 101),Z3742,(R Z988 u91 91)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z2644 u116 116),Z3934⟩,⟨Z489,(R (R u100 Z1866 100) u108 108),(R u121 Z2980 121),Z4125⟩,⟨Z771,(R u57 Z2074 57),Z3524,Z771⟩,⟨(R u21 Z1044 21),(R Z2376 u126 126),Z3778,(R u21 Z1044 21)⟩⟩,⟨⟨Z178,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z2776,Z3982⟩,⟨Z542,(R u37 Z1911 37),(R u121 Z3150 121),Z4145⟩,⟨(R u78 Z814 78),(R (R Z2138 u44 44) u58 58),Z3614,(R u78 Z814 78)⟩,⟨(R u85 Z1104 85),Z2426,Z3830,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1187 32),(R Z2487 u108 108),Z3878⟩,⟨Z400,(R u100 Z1751 100),Z2869,Z4029⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1996 101),Z3323,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R Z930 u90 90),(R Z2220 u108 108),Z3697,(R Z930 u90 90)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1282 u90 90) u91 91),(R Z2591 u116 116),Z3910⟩,⟨(R u65 Z450 65),(R u100 Z1799 100),(R u121 Z2930 121),Z4096⟩,⟨(R u78 Z718 78),(R u100 Z2050 100),Z3437,(R u78 Z718 78)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u62 Z2335 62),Z3759,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z139,(R u85 Z1478 85),(R u37 (R u21 Z2710 21) 37),(R Z3962 u15 15)⟩,⟨Z500,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3052,Z4129⟩,⟨Z775,Z2086,Z3564,Z775⟩,⟨(R u85 Z1064 85),Z2387,Z3786,(R u85 Z1064 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1659,(R Z2804 u126 126),Z3998⟩,⟨Z551,(R u101 Z1934 101),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),Z4151⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2143 u44 44) u58 58),Z3619,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1109 85),(R Z2433 u127 127),Z3837,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1200 32),(R u121 Z2516 121),Z3882⟩,⟨Z404,Z1755,Z2887,Z4082⟩,⟨(R u78 Z648 78),Z2011,Z3331,(R u78 Z648 78)⟩,⟨(R u27 Z945 27),(R u37 Z2278 37),Z3710,(R u27 Z945 27)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z2615 u52 52) u59 59),Z3921⟩,⟨Z463,Z1809,(R u121 Z2935 121),Z4115⟩,⟨(R u78 Z723 78),(R u100 Z2054 100),Z3495,(R u78 Z723 78)⟩,⟨Z1026,(R Z2351 u14 14),Z3763,Z1026⟩⟩,⟨⟨Z155,(R u85 Z1487 85),(R u101 (R u85 Z2742 85) 101),(R Z3971 u15 15)⟩,⟨Z516,(R u101 Z1891 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4135⟩,⟨(R u32 Z796 32),(R u121 Z2102 121),Z3572,(R u32 Z796 32)⟩,⟨(R u85 Z1069 85),(R u63 Z2399 63),Z3816,(R u85 Z1069 85)⟩⟩,⟨⟨(R u100 Z187 100),(R u37 (R u1 Z1678 1) 37),(R u63 Z2815 63),Z4007⟩,⟨Z566,(R u101 Z1939 101),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),Z4157⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2166 u108 108),Z3644,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1133 21),Z2439,Z3859,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1159 85),(R (R Z2461 u44 44) u64 64),Z3866⟩,⟨(R Z296 u69 69),Z1712,Z2851,Z4021⟩,⟨Z593,(R u37 Z1969 37),(R (R (R Z3313 u96 96) u126 126) u127 127),Z593⟩,⟨(R u26 Z898 26),(R (R Z2191 u44 44) u59 59),Z3665,(R u26 Z898 26)⟩⟩,⟨⟨(R u1 Z44 1),Z1218,(R (R Z2562 u52 52) u58 58),(R Z3897 u15 15)⟩,⟨(R Z429 u25 25),Z1782,(R Z2906 u116 116),Z4087⟩,⟨(R u78 Z705 78),(R u100 Z2042 100),Z3401,(R u78 Z705 78)⟩,⟨Z972,(R u101 Z2310 101),Z3719,Z972⟩⟩,⟨⟨(R u65 Z116 65),Z1440,(R Z2641 u116 116),Z3931⟩,⟨(R u26 Z479 26),(R u100 Z1848 100),(R u121 Z2945 121),Z4120⟩,⟨Z768,Z2064,Z3512,Z768⟩,⟨(R Z1039 u116 116),(R u78 Z2368 78),Z3774,(R Z1039 u116 116)⟩⟩,⟨⟨Z175,(R (R (R Z1548 u90 90) u96 96) u126 126),(R u62 Z2767 62),(R Z3976 u15 15)⟩,⟨(R u27 Z532 27),Z1905,(R (R Z3102 u108 108) u116 116),Z4142⟩,⟨Z808,Z2124,Z3579,Z808⟩,⟨(R u21 Z1080 21),Z2415,Z3827,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1170 85),(R Z2484 u108 108),Z3875⟩,⟨Z344,(R Z1735 u36 36),Z2859,Z4026⟩,⟨(R Z615 u108 108),(R u101 Z1986 101),Z3319,(R Z615 u108 108)⟩,⟨Z906,(R Z2217 u108 108),Z3690,Z906⟩⟩,⟨⟨(R u65 Z67 65),(R Z1230 u96 96),(R Z2588 u116 116),Z3907⟩,⟨(R u65 Z441 65),(R u100 Z1796 100),(R Z2911 u116 116),Z4093⟩,⟨(R u78 Z715 78),Z2046,Z3432,(R u78 Z715 78)⟩,⟨Z989,Z2325,Z3752,Z989⟩⟩,⟨⟨(R u65 Z128 65),Z1447,(R Z2645 u116 116),Z3935⟩,⟨(R u78 Z492 78),(R (R u100 Z1867 100) u116 116),(R u121 Z3027 121),Z4126⟩,⟨Z772,(R u57 Z2076 57),Z3525,Z772⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2382,Z3780,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u100 Z180 100),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2791,Z3991⟩,⟨Z543,(R u37 Z1913 37),(R (R Z3155 u126 126) u127 127),Z4148⟩,⟨(R u78 Z816 78),(R (R Z2140 u44 44) u58 58),Z3615,(R u78 Z816 78)⟩,⟨(R u85 Z1106 85),(R Z2429 u127 127),Z3832,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1191 32),Z2488,Z3879⟩,⟨Z401,(R u100 Z1752 100),(R (R Z2880 u52 52) u64 64),Z4030⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1998 101),Z3325,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R Z934 u90 90),(R Z2221 u108 108),Z3706,(R Z934 u90 90)⟩⟩,⟨⟨Z87,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z2593 u116 116),Z3914⟩,⟨Z455,(R u100 Z1800 100),(R u121 Z2931 121),Z4097⟩,⟨(R u78 Z719 78),Z2051,Z3439,(R u78 Z719 78)⟩,⟨Z1017,(R u62 Z2341 62),Z3760,Z1017⟩⟩,⟨⟨Z141,(R u85 Z1481 85),(R u37 (R u21 Z2716 21) 37),(R Z3963 u15 15)⟩,⟨(R u78 Z503 78),(R u37 (R Z1888 u5 5) 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4130⟩,⟨Z777,(R u121 Z2093 121),Z3566,Z777⟩,⟨(R u85 Z1065 85),(R u63 Z2388 63),Z3787,(R u85 Z1065 85)⟩⟩,⟨⟨Z184,(R u37 (R u1 Z1666 1) 37),Z2806,Z4000⟩,⟨Z556,(R u101 Z1936 101),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),Z4154⟩,⟨(R u21 (R u1 Z842 1) 21),Z2162,Z3620,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1111 85),(R Z2434 u127 127),Z3841,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1202 32),Z2537,Z3883⟩,⟨Z405,Z1756,Z2893,Z4083⟩,⟨(R u78 Z651 78),Z2019,Z3333,(R u78 Z651 78)⟩,⟨(R u27 Z954 27),(R u37 Z2281 37),Z3712,(R u27 Z954 27)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59),(R (R Z2616 u52 52) u59 59),Z3922⟩,⟨(R u26 Z469 26),Z1810,(R u121 Z2936 121),Z4116⟩,⟨Z762,(R u100 Z2055 100),Z3505,Z762⟩,⟨Z1029,Z2356,Z3764,Z1029⟩⟩,⟨⟨Z158,(R u85 Z1488 85),(R u101 (R u85 Z2745 85) 101),(R Z3972 u15 15)⟩,⟨(R u27 Z520 27),(R u101 Z1894 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4136⟩,⟨(R u32 Z797 32),(R u121 Z2106 121),Z3574,(R u32 Z797 32)⟩,⟨(R u85 Z1073 85),(R Z2404 u15 15),Z3820,(R u85 Z1073 85)⟩⟩,⟨⟨Z188,(R u101 (R u65 Z1692 65) 101),(R u63 Z2823 63),Z4008⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1941 101),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z4162⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2167 u108 108),Z3645,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1142 21),Z2444,Z3860,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1166 85),Z2469,Z3868⟩,⟨Z331,Z1729,(R Z2853 u127 127),Z4023⟩,⟨Z612,(R u37 Z1970 37),(R (R (R Z3314 u96 96) u126 126) u127 127),Z612⟩,⟨Z899,(R (R Z2193 u44 44) u59 59),Z3666,Z899⟩⟩,⟨⟨(R u65 Z63 65),Z1224,(R (R Z2563 u52 52) u58 58),Z3899⟩,⟨(R u65 Z434 65),Z1785,(R Z2907 u116 116),Z4088⟩,⟨(R u78 Z706 78),(R u100 Z2043 100),Z3412,(R u78 Z706 78)⟩,⟨Z981,(R u101 Z2311 101),Z3722,Z981⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z2642 u116 116),Z3932⟩,⟨(R Z481 u14 14),(R u100 Z1851 100),(R u121 Z2974 121),Z4121⟩,⟨Z769,(R u57 Z2067 57),Z3515,Z769⟩,⟨(R Z1040 u116 116),(R u78 Z2370 78),Z3775,(R Z1040 u116 116)⟩⟩,⟨⟨(R u100 Z176 100),(R (R (R Z1601 u91 91) u96 96) u127 127),(R u62 Z2768 62),(R Z3977 u15 15)⟩,⟨(R Z534 u15 15),(R u37 Z1906 37),(R (R Z3103 u108 108) u116 116),Z4143⟩,⟨Z810,Z2126,Z3589,Z810⟩,⟨(R u21 Z1083 21),Z2417,Z3828,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1180,Z2485,Z3876⟩,⟨Z392,(R u100 Z1749 100),Z2862,Z4027⟩,⟨(R Z616 u108 108),(R u101 Z1987 101),Z3321,(R Z616 u108 108)⟩,⟨Z922,(R Z2218 u108 108),Z3691,Z922⟩⟩,⟨⟨(R u65 Z68 65),(R Z1232 u96 96),(R Z2589 u116 116),Z3908⟩,⟨(R u65 Z446 65),(R u100 Z1797 100),(R u57 Z2926 57),Z4094⟩,⟨(R u78 Z716 78),(R u100 Z2048 100),Z3433,(R u78 Z716 78)⟩,⟨Z990,Z2329,Z3756,Z990⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1470 u25 25) u30 30) u31 31) u61 61),Z2646,Z3936⟩,⟨(R u78 Z496 78),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z3028 121),Z4127⟩,⟨Z773,(R u57 Z2080 57),Z3546,Z773⟩,⟨(R u85 Z1060 85),Z2383,Z3783,(R u85 Z1060 85)⟩⟩,⟨⟨Z181,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2792,Z3992⟩,⟨Z545,(R u101 Z1932 101),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4149⟩,⟨(R u78 Z818 78),(R (R Z2141 u44 44) u58 58),Z3616,(R u78 Z818 78)⟩,⟨(R u85 Z1107 85),(R Z2431 u127 127),Z3833,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1197 32),(R u57 Z2490 57),Z3880⟩,⟨Z402,(R u100 Z1753 100),(R (R Z2881 u52 52) u64 64),Z4031⟩,⟨(R u78 Z645 78),(R u101 Z1999 101),Z3327,(R u78 Z645 78)⟩,⟨Z936,Z2222,Z3707,Z936⟩⟩,⟨⟨Z88,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2594,Z3915⟩,⟨Z459,(R u100 Z1801 100),(R u121 Z2932 121),Z4098⟩,⟨(R u78 Z720 78),Z2052,Z3443,(R u78 Z720 78)⟩,⟨Z1020,(R u62 Z2343 62),Z3761,Z1020⟩⟩,⟨⟨Z146,(R u85 Z1482 85),(R u37 (R u21 Z2719 21) 37),(R Z3968 u15 15)⟩,⟨Z512,(R u101 Z1889 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4133⟩,⟨(R u32 Z794 32),(R u121 Z2096 121),Z3569,(R u32 Z794 32)⟩,⟨(R u85 Z1066 85),(R u63 Z2390 63),Z3789,(R u85 Z1066 85)⟩⟩,⟨⟨(R u100 Z185 100),(R u37 (R u1 Z1672 1) 37),(R u63 Z2811 63),Z4002⟩,⟨(R Z559 u91 91),(R u101 Z1937 101),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z4155⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2164 u108 108),Z3632,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1112 85),Z2435,Z3854,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1205,Z2541,Z3885⟩,⟨Z406,Z1758,Z2894,Z4084⟩,⟨Z656,Z2025,Z3339,Z656⟩,⟨(R u27 Z956 27),(R u37 Z2287 37),Z3713,(R u27 Z956 27)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59),(R (R Z2618 u52 52) u59 59),Z3927⟩,⟨(R u26 Z473 26),Z1811,(R u121 Z2937 121),Z4117⟩,⟨Z764,(R u100 Z2056 100),Z3508,Z764⟩,⟨Z1032,(R u78 Z2359 78),Z3765,Z1032⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1490 85),(R u101 (R u85 Z2746 85) 101),(R Z3973 u15 15)⟩,⟨Z521,(R u101 Z1895 101),Z3085,Z4137⟩,⟨(R u78 Z804 78),(R u121 Z2109 121),Z3575,(R u78 Z804 78)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2409,Z3823,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u101 (R u65 Z1698 65) 101),Z2829,Z4010⟩,⟨(R (R Z589 u28 28) u44 44),Z1958,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2168,Z3651,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1156 85),(R (R Z2456 u44 44) u64 64),Z3861,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1167 85),(R Z2482 u108 108),Z3873⟩,⟨Z334,Z1732,(R Z2856 u127 127),Z4024⟩,⟨(R Z613 u108 108),(R u37 Z1972 37),Z3317,(R Z613 u108 108)⟩,⟨(R u26 Z901 26),(R (R Z2194 u44 44) u59 59),Z3668,(R u26 Z901 26)⟩⟩,⟨⟨(R u65 Z64 65),Z1227,(R (R Z2565 u52 52) u58 58),Z3900⟩,⟨(R u65 Z437 65),(R Z1787 u36 36),(R Z2908 u116 116),Z4090⟩,⟨(R u78 Z708 78),(R u100 Z2044 100),Z3418,(R u78 Z708 78)⟩,⟨(R Z983 u91 91),(R u101 Z2317 101),Z3724,(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1442 u90 90) u91 91) u96 96),(R Z2643 u116 116),Z3933⟩,⟨(R u78 Z486 78),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2975 121),Z4124⟩,⟨Z770,(R u57 Z2070 57),Z3519,Z770⟩,⟨(R Z1041 u116 116),(R u78 Z2373 78),Z3776,(R Z1041 u116 116)⟩⟩,⟨⟨(R u100 Z177 100),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R u62 Z2770 62),(R Z3978 u15 15)⟩,⟨Z539,(R u37 Z1910 37),(R (R Z3104 u108 108) u116 116),Z4144⟩,⟨Z812,Z2135,Z3591,Z812⟩,⟨(R u85 Z1103 85),Z2421,Z3829,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,(R Z2486 u108 108),Z3877⟩,⟨Z395,(R u100 Z1750 100),Z2863,Z4028⟩,⟨(R Z617 u108 108),(R u101 Z1995 101),Z3322,(R Z617 u108 108)⟩,⟨Z925,(R Z2219 u108 108),Z3696,Z925⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1280 121),(R Z2590 u116 116),Z3909⟩,⟨(R u65 Z449 65),(R u100 Z1798 100),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z4095⟩,⟨(R u78 Z717 78),(R u100 Z2049 100),Z3434,(R u78 Z717 78)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u62 Z2332 62),Z3758,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),Z2700,Z3937⟩,⟨(R u78 Z498 78),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z3039 121),Z4128⟩,⟨Z774,(R u57 Z2083 57),Z3563,Z774⟩,⟨(R u85 Z1061 85),(R u63 Z2385 63),Z3784,(R u85 Z1061 85)⟩⟩,⟨⟨(R u100 Z182 100),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2803 u126 126),Z3996⟩,⟨Z547,(R u101 Z1933 101),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z4150⟩,⟨Z821,(R Z2142 u58 58),Z3618,Z821⟩,⟨(R u85 Z1108 85),(R Z2432 u127 127),Z3835,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1199 32),Z2511,Z3881⟩,⟨Z403,(R u100 Z1754 100),(R (R Z2885 u52 52) u64 64),Z4081⟩,⟨(R u78 Z647 78),Z2009,Z3328,(R u78 Z647 78)⟩,⟨(R u27 Z944 27),Z2276,Z3708,(R u27 Z944 27)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2613,(R Z3919 u15 15)⟩,⟨(R u26 Z462 26),Z1808,(R u121 Z2933 121),Z4114⟩,⟨(R u78 Z721 78),Z2053,Z3446,(R u78 Z721 78)⟩,⟨Z1023,(R u62 Z2346 62),Z3762,Z1023⟩⟩,⟨⟨Z149,(R u85 Z1484 85),(R u101 (R u85 Z2736 85) 101),(R Z3970 u15 15)⟩,⟨(R u27 Z515 27),(R u101 Z1890 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4134⟩,⟨Z795,(R u121 Z2100 121),Z3570,Z795⟩,⟨(R u85 Z1068 85),(R u63 Z2394 63),Z3791,(R u85 Z1068 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u37 (R u1 Z1677 1) 37),(R u63 Z2814 63),Z4004⟩,⟨Z565,(R u101 Z1938 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4156⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2165 u108 108),Z3635,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1130 21),Z2437,Z3858,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1214,Z2548,Z3886⟩,⟨(R u1 Z408 1),Z1763,Z2899,Z4085⟩,⟨(R Z670 u69 69),Z2031,Z3341,(R Z670 u69 69)⟩,⟨Z959,(R u37 Z2291 37),Z3716,Z959⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R (R Z2619 u52 52) u59 59),Z3929⟩,⟨Z474,Z1817,(R u121 Z2942 121),Z4118⟩,⟨Z765,Z2057,Z3509,Z765⟩,⟨(R Z1037 u116 116),(R u78 Z2362 78),Z3769,(R Z1037 u116 116)⟩⟩,⟨⟨Z172,(R u85 Z1493 85),Z2753,(R Z3974 u15 15)⟩,⟨(R u27 Z522 27),(R u101 Z1898 101),Z3091,Z4138⟩,⟨(R u78 Z805 78),Z2112,Z3577,(R u78 Z805 78)⟩,⟨Z1076,Z2412,Z3825,Z1076⟩⟩,⟨⟨(R u78 Z287 78),(R u101 (R u65 Z1703 65) 101),Z2838,Z4012⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1959 37),Z3307,(R (R Z590 u28 28) u44 44)⟩,⟨Z883,(R Z2169 u108 108),Z3661,Z883⟩,⟨(R u85 Z1157 85),(R (R Z2458 u44 44) u64 64),Z3863,(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
