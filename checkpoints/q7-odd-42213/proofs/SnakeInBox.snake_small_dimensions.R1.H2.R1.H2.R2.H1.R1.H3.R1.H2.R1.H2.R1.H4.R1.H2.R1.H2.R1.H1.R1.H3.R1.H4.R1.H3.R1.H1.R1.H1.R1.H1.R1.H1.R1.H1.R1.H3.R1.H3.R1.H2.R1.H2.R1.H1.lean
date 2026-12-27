import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172003) (lf 57349) (lf 57349)) (lf 99517413531813) (lf 14027448519) (lf 16712122552)) (node (node (lf 9731907717) (lf 14228095060) (lf 9731907717) (lf 9731907717)) (lf 15906349229) (lf 9076798001593970114710) (lf 3277083)) (node (lf 46730922074117) (lf 20804157462) (lf 123710025195735) (lf 3359063)) (node (lf 828750302635262088) (lf 14295867589) (lf 909419) (lf 126453501706256))) (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 6912598055) (lf 15101206733) (lf 1711436585126035516)) (node (node (lf 918828892453707908) (lf 139653010145376) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 53332555817045) (lf 3309863)) (node (lf 117108525703317) (lf 12685107355) (lf 141302345490653) (lf 3228003)) (node (lf 51129237069845) (lf 13893165191) (lf 1957999) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 101716705222823) (lf 14698569875) (lf 17249009888)) (node (node (lf 114910844559503) (lf 17046683755) (lf 114910844559503) (lf 114910844559503)) (lf 97318457409680) (lf 105181121517887267174711324) (lf 3408183)) (node (lf 2080579607) (lf 33538661785629) (lf 7315693637) (lf 3408249)) (node (lf 8117414157133615939732) (lf 647235) (lf 7449747505) (lf 126454307012636))) (node (node (node (lf 13355835527) (lf 15436636262) (lf 13355835527) (lf 13355835527)) (lf 1925295) (lf 990909030104334484) (lf 3383707)) (node (lf 10403111059) (lf 1387137825643986964) (lf 53332690001999) (lf 3178821)) (node (lf 117657878806662) (lf 2621500) (lf 1108016365720846534) (lf 3408255)) (node (lf 123156108116112) (lf 7315628109) (lf 1859795) (lf 15435874334)))) (node (node (node (node (lf 548871) (lf 15435874339) (lf 548871) (lf 548871)) (lf 125905424130181) (lf 16040714439) (lf 8389615707)) (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 3288719399) (lf 104576584825608357357961242) (lf 3440925)) (node (lf 46732801122309) (lf 101716973658265) (lf 140202833862863) (lf 3539287)) (node (lf 50029859676187) (lf 14295801989) (lf 1958123) (lf 85772107743256))) (node (node (node (lf 4630585349) (lf 125355600674856) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 1008921229322190992) (lf 210015244730462)) (node (node (lf 25840603750407) (lf 136354743648356) (lf 25840603750407) (lf 25840603750407)) (lf 3288719377) (lf 68725718605853) (lf 3244331)) (node (lf 99516339626117) (lf 9224227824150620029082) (lf 141302345474209) (lf 3457383)) (node (lf 51131384569877) (lf 127008023109831) (lf 8523735119) (lf 10201563160))) (node (node (node (lf 1543577607) (lf 136351522422836) (lf 1543577607) (lf 1543577607)) (lf 828759099802173604) (lf 51132995510293) (lf 3227907)) (node (node (lf 7674638247921714299016) (lf 17046683772) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 434227) (lf 123709890928845) (lf 3522871)) (node (lf 5838675991) (lf 95509714816837451367415836) (lf 129757741859012) (lf 3539321)) (node (lf 17044242358287) (lf 1679555) (lf 1657385143260282928) (lf 10469998620))) (node (node (node (lf 7305658333200028598407) (lf 16644595832) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 52232641372183) (lf 3457297)) (node (lf 14161240211) (lf 103915996995749) (lf 53332689936415) (lf 3342663)) (node (lf 1261021641035644936) (lf 1597507) (lf 1108016365720617126) (lf 3539327)) (node (lf 811043) (lf 14832738501) (lf 17114800375) (lf 17046683678)))) (node (node (node (node (lf 1204357) (lf 16643981347) (lf 1204357) (lf 1204357)) (lf 8412490009117514285188) (lf 1712209) (lf 114248139091603012690067514)) (node (node (lf 6198790635083801870468) (lf 14362312790) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 14832853147) (lf 3408159)) (node (lf 86321931657363) (lf 101716906541208) (lf 1843297) (lf 3211615)) (node (lf 120407060603027) (lf 125908377182341) (lf 8389501029) (lf 92369177608216))) (node (node (node (lf 4630814725) (lf 136350717116456) (lf 4630814725) (lf 4630814725)) (lf 1035923583015338118) (lf 5704933395) (lf 141304358887647)) (node (node (lf 113261375774854) (lf 15772467302) (lf 113261375774854) (lf 113261375774854)) (lf 401453) (lf 68725987057741) (lf 3457327)) (node (lf 6641530511650192507012) (lf 8389107771) (lf 1153045214564941984) (lf 3482023)) (node (lf 10478164998020038557708) (lf 14027382981) (lf 140203773452495) (lf 92369446043676))) (node (node (node (lf 2617434119) (lf 14228676692) (lf 2617434119) (lf 2617434119)) (lf 828759099802157192) (lf 12544200348022960848916) (lf 3318163)) (node (lf 1204243) (lf 417811) (lf 1008927827197329612) (lf 3350935)) (node (lf 47830836371463) (lf 103916332548252) (lf 129757741613220) (lf 3375485)) (node (lf 1288081172555055126) (lf 1794243) (lf 679987) (lf 11274616862))) (node (node (node (lf 22541666164741) (lf 17047249022) (lf 22541666164741) (lf 22541666164741)) (lf 7315234853) (lf 1540282755446259734) (lf 3277077)) (node (lf 29138736029715) (lf 846777897163571364) (lf 69825364451359) (lf 3260747)) (node (lf 101715094462613) (lf 811075) (lf 991335) (lf 92368640737296)) (node (lf 1859747) (lf 15906480269) (lf 17114783959) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 17046683683) (lf 1335431) (lf 1335431)) (lf 3154452519) (lf 6510223377) (lf 1144052309766652090)) (node (node (lf 112710479126669) (lf 15033262176) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 14698569883) (lf 3227941)) (node (lf 117108525670547) (lf 1531963) (lf 193520556818524) (lf 3440993)) (node (lf 119857237680274) (lf 56630687883271) (lf 68726792233005) (lf 116558433779736))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 3288670247) (lf 14698586323) (lf 9408965512754617893054)) (node (node (lf 44533509398537) (lf 16643981419) (lf 44533509398537) (lf 44533509398537)) (lf 401425) (lf 51132995575837) (lf 3473717)) (node (lf 17044108140563) (lf 8389107765) (lf 106993846205060452603936802) (lf 3506547)) (node (lf 121508719730843) (lf 114362498449544) (lf 1076488969238724782) (lf 116558702215196))) (node (node (node (lf 10134560903) (lf 15033983072) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 121510330671253) (lf 3449251)) (node (lf 10134659219) (lf 837768498751226002) (lf 1826911) (lf 3473729)) (node (lf 118207768879239) (lf 17047216314) (lf 61029808136231) (lf 3506557)) (node (lf 123705863938201) (lf 6241787981) (lf 2023635) (lf 14227767326))) (node (node (node (lf 92919001325703) (lf 126458065109076) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 999917328870719638) (lf 3424537)) (node (lf 15944596496389) (lf 846777897163456660) (lf 69825364353055) (lf 3391829)) (node (lf 720660063086346376) (lf 1859779) (lf 827433) (lf 116557896908816)) (node (lf 55528894308389) (lf 7449747535) (lf 141303956299961) (lf 14227767331))))) (node (node (node (node (node (lf 155653) (lf 15033720928) (lf 155653) (lf 155653)) (lf 125905692598437) (lf 14966989007) (lf 17181909176)) (node (node (lf 92919001325701) (lf 139652204838996) (lf 92919001325701) (lf 92919001325701)) (lf 15906218125) (lf 1794139) (lf 3293467)) (node (lf 46732801155093) (lf 170427658059798) (lf 140202833862875) (lf 3408215)) (node (lf 1269787) (lf 15369609413) (lf 876643) (lf 136349106503696))) (node (node (node (lf 872488965) (lf 116559507521576) (lf 872488965) (lf 872488965)) (lf 6912532487) (lf 14027432081) (lf 2089087)) (node (node (lf 1171471) (lf 126459138850916) (lf 1171471) (lf 1171471)) (lf 16040452239) (lf 68725987057755) (lf 3375401)) (node (lf 99516071190661) (lf 12819325083) (lf 141302345490641) (lf 3342691)) (node (lf 51131384569883) (lf 15503909063) (lf 8523735143) (lf 10201423896))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168335497) (lf 8043744303020015894674) (lf 3162371)) (node (node (lf 114910844690577) (lf 17047576702) (lf 114910844690577) (lf 114910844690577)) (lf 97318457376912) (lf 123709890978005) (lf 3424567)) (node (lf 47830836387863) (lf 68723570810925) (lf 6778560549) (lf 3424633)) (node (lf 8117414157133615939724) (lf 745539) (lf 893009) (lf 10469859356))) (node (node (node (lf 11208417415) (lf 876611) (lf 11208417415) (lf 11208417415)) (lf 1532067) (lf 120960574849172) (lf 3178761)) (node (lf 12013723795) (lf 1387141674136010772) (lf 69825498701911) (lf 3227973)) (node (lf 1253401) (lf 21475328048) (lf 1108016365720846502) (lf 3441023)) (node (lf 303139) (lf 14027432133) (lf 1859763) (lf 876574)))) (node (node (node (node (lf 548883) (lf 15436374118) (lf 548883) (lf 548883)) (lf 125906229502117) (lf 13893165199) (lf 8389615675)) (node (node (lf 10268844169) (lf 14362173526) (lf 10268844169) (lf 10268844169)) (lf 3288719375) (lf 14967087323) (lf 3490077)) (node (lf 83417800140907063963435012) (lf 136901614280873) (lf 140202699612375) (lf 3391835)) (node (lf 10404224882845128286226) (lf 15369543813) (lf 1925347) (lf 10200793112))) (node (node (node (lf 4630618117) (lf 126455112319016) (lf 4630618117) (lf 4630618117)) (lf 127004935774343) (lf 1728595) (lf 210015244632158)) (node (node (lf 43433863667727) (lf 15301836900) (lf 43433863667727) (lf 43433863667727)) (lf 401455) (lf 53332555767885) (lf 3260715)) (node (lf 117108525670533) (lf 1548349) (lf 141302345375905) (lf 3539303)) (node (lf 51131384569869) (lf 118211393151111) (lf 8523735087) (lf 139648178307096))) (node (node (node (lf 2617319431) (lf 12080611380) (lf 2617319431) (lf 2617319431)) (lf 792726454291169416) (lf 1531274456545771588) (lf 3252619)) (node (lf 7674638256168252850316) (lf 3959857203) (lf 123709890928797) (lf 3359035)) (node (lf 2080563219) (lf 103916399665309) (lf 129757741858980) (lf 3187075)) (node (lf 52228882915351) (lf 1794253) (lf 1007699) (lf 139648446742556))) (node (node (node (lf 1122313) (lf 1015875) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 1540282755446358086) (lf 3522833)) (node (lf 7748434236364146507923) (lf 103916265447589) (lf 69825498701855) (lf 3162443)) (node (lf 153933305790472) (lf 565315) (lf 843877) (lf 83572547584016)) (node (lf 1351843) (lf 15906480325) (lf 16712130791) (lf 11274616867)))) (node (node (node (node (lf 1335429) (lf 16644333688) (lf 1335429) (lf 1335429)) (lf 8412526037914533249156) (lf 6510223439) (lf 17114816731)) (node (node (lf 1155085) (lf 139652339056726) (lf 1155085) (lf 1155085)) (lf 11142328842871013425166) (lf 14967070931) (lf 3490079)) (node (lf 99516071190675) (lf 136351858458792) (lf 53332690051153) (lf 3318163)) (node (lf 120409073885339) (lf 8412670172895966150788) (lf 8389501005) (lf 98966247473176))) (node (node (node (lf 10000343173) (lf 11275305000) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 6107619411) (lf 141304358887615)) (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (lf 3288670225) (lf 53332555702301) (lf 3375413)) (node (lf 7822230218758660702340) (lf 68723570860085) (lf 1153045214564843680) (lf 3539313)) (node (lf 88521223397517) (lf 13356277897) (lf 140203773452463) (lf 98966515908636))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 1531274456545656852) (lf 3326211)) (node (lf 1543675923) (lf 12550840499) (lf 1008927827197329564) (lf 3375425)) (node (lf 5838725143) (lf 103916332482716) (lf 1892455) (lf 3391869)) (node (lf 1288081172555055118) (lf 1053962173398220994) (lf 1666398938913718322) (lf 12080021534))) (node (node (node (lf 22541666230281) (lf 117661971955796) (lf 22541666230281) (lf 22541666230281)) (lf 7315234829) (lf 12617996332616565440534) (lf 3293461)) (node (lf 46730922074131) (lf 846777897163571348) (lf 69825364418639) (lf 3293515)) (node (lf 101715094462601) (lf 1614019) (lf 843817) (lf 98965710602256)) (node (lf 1351717) (lf 1695823) (lf 16577781975) (lf 548899)))) (node (node (node (node (lf 1597575) (lf 17046986878) (lf 1597575) (lf 1597575)) (lf 2751782919) (lf 15101206735) (lf 1711436586065690716)) (node (node (lf 112710479093893) (lf 15772418144) (lf 112710479093893) (lf 112710479093893)) (lf 12819226791) (lf 16846119067) (lf 3309861)) (node (lf 117110136283283) (lf 4094124083) (lf 1585320401457348688) (lf 3490145)) (node (lf 981886983818403986) (lf 12027736546106338197510) (lf 130307497500845) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 2751782921) (lf 14295916691) (lf 141304358969569)) (node (node (lf 10035389090457605750796) (lf 16644923512) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 97318524493969) (lf 68725718556701) (lf 3506485)) (node (lf 1677910035) (lf 4094009373) (lf 15504023779) (lf 3539315)) (node (lf 121508719763613) (lf 13289160840) (lf 1144045712696787118) (lf 117658213859356))) (node (node (node (lf 11208302727) (lf 15301640259) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 120960574963908) (lf 3514795)) (node (lf 10403094675) (lf 1482805) (lf 53332690034775) (lf 3506497)) (node (lf 83573018345606) (lf 17047216302) (lf 13208364209366475784230) (lf 3539325)) (node (lf 123705863938193) (lf 7315529805) (lf 2023603) (lf 14362001438))) (node (node (node (lf 10268778631) (lf 14227955796) (lf 10268778631) (lf 10268778631)) (lf 12684992677) (lf 1108007568553951382) (lf 3473689)) (node (lf 29139004497941) (lf 3422871575) (lf 105784551419033653416149022) (lf 3424597)) (node (lf 828750302635278484) (lf 1613893) (lf 8120999977) (lf 117657408552976)) (node (lf 55528894275589) (lf 6375989319) (lf 17181909238) (lf 14228414548))))) (node (node (node (node (node (lf 548869) (lf 15301640227) (lf 548869) (lf 548869)) (lf 99517145063557) (lf 16040730831) (lf 2056315)) (node (node (lf 10268778629) (lf 123159664394326) (lf 10268778629) (lf 10268778629)) (lf 8707709976289488437388) (lf 6376104027) (lf 3326235)) (node (lf 29139004465157) (lf 20804059158) (lf 123710025162959) (lf 3424599)) (node (lf 17044376608787) (lf 13758931077) (lf 1007723) (lf 9664692240))) (node (node (node (lf 1409359877) (lf 117659019165736) (lf 1409359877) (lf 1409359877)) (lf 88859811084653856798556166) (lf 123709085556881) (lf 1720444884832075870)) (node (node (lf 17043571204103) (lf 15301697636) (lf 17043571204103) (lf 17043571204103)) (lf 1450033) (lf 53332555816989) (lf 3162411)) (node (lf 117108257235077) (lf 12550824091) (lf 141302345490593) (lf 3457381)) (node (lf 33537050976269) (lf 14430036103) (lf 7449927759) (lf 15771828248))) (node (node (node (lf 1105927) (lf 12080472116) (lf 1105927) (lf 1105927)) (lf 101716168319113) (lf 1744981) (lf 3187075)) (node (node (lf 6493974569610265067656) (lf 16644014200) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318323159184) (lf 123709890977949) (lf 3473719)) (node (lf 1677910023) (lf 68723570810909) (lf 59930162274341) (lf 3449251)) (node (lf 8117414155484147122316) (lf 12175328519692063703106) (lf 7315529777) (lf 15771861020))) (node (node (node (lf 13355901063) (lf 1925187) (lf 13355901063) (lf 13355901063)) (lf 1925307) (lf 1761367) (lf 3227913)) (node (lf 14161207443) (lf 101716973740197) (lf 53332690001951) (lf 3293509)) (node (lf 1261021641035644936) (lf 2621488) (lf 1071983720075411622) (lf 3473791)) (node (lf 319523) (lf 14832771277) (lf 1728691) (lf 16643981342)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925155) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 16040845519) (lf 8523833435)) (node (node (lf 11342585993) (lf 15772336214) (lf 11342585993) (lf 11342585993)) (lf 7449485359) (lf 14832853203) (lf 3522845)) (node (lf 83418980732527781374738436) (lf 136901614280857) (lf 140202699579599) (lf 3178845)) (node (lf 10404369013426366930962) (lf 125908377247941) (lf 2056427) (lf 10200834072))) (node (node (node (lf 2483200005) (lf 11275165736) (lf 2483200005) (lf 2483200005)) (lf 127005338427527) (lf 5839167571) (lf 141304358985967)) (node (node (lf 9961593105863934074886) (lf 139653278580836) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288703017) (lf 68725987057749) (lf 3309867)) (node (lf 117110136348821) (lf 4094124085) (lf 1153045214564942032) (lf 3285391)) (node (lf 10478164998020038606868) (lf 127008023044231) (lf 69826438291535) (lf 10469228572))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 828755251310133384) (lf 1531274456545771540) (lf 3260675)) (node (lf 7674638256168252850312) (lf 3557187603) (lf 123709890863261) (lf 3391803)) (node (lf 5838659603) (lf 103915996946589) (lf 125909249589412) (lf 3219847)) (node (lf 52228882882575) (lf 1695939) (lf 1007667) (lf 286750))) (node (node (node (lf 22541666164743) (lf 1597564) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 1540282755446358038) (lf 3178773)) (node (lf 1220629) (lf 103916265447573) (lf 69825364451415) (lf 3195211)) (node (lf 153933305774088) (lf 581699) (lf 8121016421) (lf 85771570872336)) (node (lf 1368227) (lf 13758931085) (lf 16712130775) (lf 11275624488)))) (node (node (node (node (lf 1597573) (lf 1015843) (lf 1597573) (lf 1597573)) (lf 8412526040113556504708) (lf 6510223437) (lf 17114816699)) (node (node (lf 86321394720901) (lf 125359358771296) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 16846151899) (lf 3522847)) (node (lf 117108257235091) (lf 136351858458776) (lf 1585320401457348688) (lf 3375457)) (node (lf 120409073868947) (lf 1630279) (lf 8389500973) (lf 10201096216))) (node (node (node (lf 11074084997) (lf 139649252048936) (lf 11074084997) (lf 11074084997)) (lf 26940786663461) (lf 5839151123) (lf 9445881521099734106334)) (node (node (lf 26939175854089) (lf 15436054630) (lf 26939175854089) (lf 26939175854089)) (lf 401449) (lf 68725987057693) (lf 3391797)) (node (lf 7822230220957683957892) (lf 4094074925) (lf 1153045214430625952) (lf 3359091)) (node (lf 121506840682651) (lf 13960265924) (lf 131407143362735) (lf 10469531676))) (node (node (node (lf 79187223900077411688054791) (lf 14362894422) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1433773) (lf 121510330785989) (lf 3350935)) (node (lf 1812111379) (lf 12148170899) (lf 1008927827197264028) (lf 3408193)) (node (lf 5838659591) (lf 103915929829532) (lf 6913024039) (lf 3416479)) (node (lf 1288081172555022350) (lf 1679437) (lf 2056439) (lf 548894))) (node (node (node (lf 9740061023700435124228) (lf 123159530176596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686309) (lf 135804653068439) (lf 3375385)) (node (lf 29139004465171) (lf 828761849185206420) (lf 52232641437727) (lf 3342667)) (node (lf 101715631349909) (lf 1630403) (lf 8121016361) (lf 9664225296)) (node (lf 29140078370853) (lf 5436465223) (lf 2039929) (lf 1335363)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 6912548903) (lf 14027448465) (lf 1711436586065690684)) (node (node (lf 918820095555379332) (lf 136354475212896) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745419407) (lf 9224371956933029675162) (lf 3211559)) (node (lf 86321931657349) (lf 8254890043) (lf 193520556818512) (lf 3514795)) (node (lf 119859250946194) (lf 14430101703) (lf 130307833233612) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 10920688686960707141640) (lf 14698602707) (lf 17249059064)) (node (node (lf 10035389090457605750792) (lf 1015915) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 97318390276241) (lf 68725718491165) (lf 3522869)) (node (lf 47830433718291) (lf 8389107757) (lf 8634112179769926238370) (lf 3252619)) (node (lf 6936696433977169445004) (lf 13960265864) (lf 909421) (lf 123155772080156))) (node (node (node (lf 13355786375) (lf 15302418532) (lf 13355786375) (lf 13355786375)) (lf 1433763) (lf 120960574963860) (lf 3547567)) (node (lf 12013707411) (lf 1387141674136125476) (lf 69825498701915) (lf 3522881)) (node (lf 117657945956498) (lf 21475328048) (lf 127008828350631) (lf 3359103)) (node (lf 123705863905425) (lf 6241755205) (lf 2056419) (lf 15033171998))) (node (node (node (lf 11342520455) (lf 15772319828) (lf 11342520455) (lf 11342520455)) (lf 11611185293) (lf 1108003719927611542) (lf 3490073)) (node (lf 46731190542357) (lf 170427658059798) (lf 105785658228184424664121374) (lf 3490133)) (node (lf 828746454143238280) (lf 55531042086981) (lf 991273) (lf 123154966773776)) (node (lf 88255274378863047984037892) (lf 7449862223) (lf 140754200477880) (lf 14362001443))))) (node (node (node (node (node (lf 155655) (lf 15302156388) (lf 155655) (lf 155655)) (lf 125906229469349) (lf 14966972615) (lf 8523849851)) (node (node (lf 11342520453) (lf 125358687682646) (lf 11342520453) (lf 11342520453)) (lf 1433647) (lf 6376087635) (lf 3391773)) (node (lf 46732801187861) (lf 170427658059798) (lf 140202833862871) (lf 3490135)) (node (lf 32437673631771) (lf 15369674949) (lf 1941739) (lf 139647641436176))) (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (lf 96218610196615) (lf 15101206673) (lf 210015244730478)) (node (node (lf 25840603766799) (lf 15772450916) (lf 25840603766799) (lf 25840603766799)) (lf 3288719401) (lf 68725718605909) (lf 3195179)) (node (lf 117110136316053) (lf 16845856923) (lf 141302345474257) (lf 3424615)) (node (lf 51129237020685) (lf 15503777927) (lf 7449927727) (lf 136349643374616))) (node (node (node (lf 1006706695) (lf 15772057652) (lf 1006706695) (lf 1006706695)) (lf 6789194545579406164104) (lf 51132995624981) (lf 3195139)) (node (node (lf 7674566190327676371080) (lf 139654620758136) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 121510733455517) (lf 3506487)) (node (lf 47830433718279) (lf 68723570745373) (lf 13134568224772871192612) (lf 3506553)) (node (lf 8117414157133615890572) (lf 1695949) (lf 663601) (lf 136349911810076))) (node (node (node (lf 13356032135) (lf 16643981379) (lf 13356032135) (lf 13356032135)) (lf 1053944579064430754) (lf 52232641470487) (lf 3211535)) (node (lf 12013756563) (lf 101716973740181) (lf 69825498701903) (lf 3227975)) (node (lf 153933305790484) (lf 21475328048) (lf 1108012517094375590) (lf 3506559)) (node (lf 417827) (lf 15906513101) (lf 1126035161941164210) (lf 1015838)))) (node (node (node (node (lf 1106053) (lf 1925283) (lf 1106053) (lf 1106053)) (lf 6641602578041397330052) (lf 8781650092566125265038) (lf 8523833403)) (node (node (lf 11342651529) (lf 136353804124246) (lf 11342651529) (lf 11342651529)) (lf 3154436111) (lf 16846135515) (lf 3359007)) (node (lf 83418980840616371454885892) (lf 136901614182553) (lf 1144037465621479630) (lf 3277149)) (node (lf 102814874558611) (lf 125907840311429) (lf 1941613) (lf 10939990040))) (node (node (node (lf 4630683653) (lf 15771959336) (lf 4630683653) (lf 4630683653)) (lf 783718705347707014) (lf 6107603027) (lf 141304358953199)) (node (node (lf 113811198713999) (lf 15435915366) (lf 113811198713999) (lf 113811198713999)) (lf 3288702993) (lf 53332555767837) (lf 3326251)) (node (lf 117110136283269) (lf 4094124061) (lf 1013431976714698912) (lf 3457393)) (node (lf 10478164998020038606860) (lf 8486466157489704943750) (lf 69826438291503) (lf 10940022812))) (node (node (node (lf 1543626759) (lf 14227767363) (lf 1543626759) (lf 1543626759)) (lf 828759099802173576) (lf 1531270608053633044) (lf 3293443)) (node (lf 7674638256168252833928) (lf 483379) (lf 121510330736797) (lf 3277117)) (node (lf 2080563207) (lf 103916332548268) (lf 1062975421309026468) (lf 3277179)) (node (lf 1288046537603203086) (lf 1794255) (lf 811059) (lf 1335326))) (node (node (node (lf 13745036271621) (lf 17046683715) (lf 13745036271621) (lf 13745036271621)) (lf 4094009381) (lf 1540278906820018198) (lf 3227925)) (node (lf 15944596496403) (lf 101716973625493) (lf 52232909938719) (lf 3244363)) (node (lf 88520954929301) (lf 680003) (lf 6913040425) (lf 10939924496)) (node (lf 1466531) (lf 15906611405) (lf 17114783975) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 1335420) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 53331750395921) (lf 16846119099)) (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 14967070875) (lf 3178789)) (node (lf 99516339626131) (lf 136351858360472) (lf 1585320401457348688) (lf 3408225)) (node (lf 102265051635858) (lf 56630687948871) (lf 68726792429645) (lf 13087473688))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 22542605918217) (lf 14430150867) (lf 9445881521099733975230)) (node (node (lf 44533509398543) (lf 139653412798566) (lf 44533509398543) (lf 44533509398543)) (lf 3288670225) (lf 68725718556749) (lf 3424565)) (node (lf 1237015) (lf 4094074909) (lf 1859683) (lf 3391859)) (node (lf 121506572230805) (lf 114362498449544) (lf 1144045712696983758) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 15033172035) (lf 9597689991) (lf 9597689991)) (lf 1417379) (lf 121510330785941) (lf 3416479)) (node (lf 1812127763) (lf 12550824083) (lf 1008927826794610844) (lf 3440961)) (node (lf 118207768879251) (lf 12819316910) (lf 6912794663) (lf 3441021)) (node (lf 88521223381137) (lf 5436448837) (lf 2023651) (lf 1597470))) (node (node (node (lf 9731907719) (lf 125358553464916) (lf 9731907719) (lf 9731907719)) (lf 12685025453) (lf 1108007568553951430) (lf 3408153)) (node (lf 46732801122323) (lf 846776247694688404) (lf 69825364418591) (lf 3375445)) (node (lf 101715094446217) (lf 1728707) (lf 991333) (lf 13087408144)) (node (lf 29139809902597) (lf 6376005711) (lf 3080313) (lf 1597603)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 3154436103) (lf 123709085573265) (lf 1711436586065559612)) (node (node (lf 918828891648401540) (lf 15033401440) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 1810525) (lf 3227943)) (node (lf 99516339658901) (lf 11585104750433446281242) (lf 193520556802128) (lf 3539297)) (node (lf 1286173) (lf 15503843527) (lf 130307833036972) (lf 125354526933016))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 101716168335525) (lf 14430134419) (lf 17249059040)) (node (node (lf 10035389090457605734408) (lf 1925244) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 97318457409704) (lf 105181121531399715726917660) (lf 3359031)) (node (lf 17044108140551) (lf 8389107741) (lf 1876069) (lf 3375481)) (node (lf 8117288054694580748428) (lf 13960249480) (lf 7449976881) (lf 125354795368476))) (node (node (node (lf 11208351879) (lf 15435874371) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 117112082825364) (lf 3358983)) (node (lf 14161191059) (lf 1387141674136125460) (lf 53332690034719) (lf 3547567)) (node (lf 117657945956486) (lf 21475328048) (lf 131407143297191) (lf 3383707)) (node (lf 88521156264080) (lf 7315497029) (lf 2056403) (lf 15301640222))) (node (node (node (lf 84122371432581) (lf 136353669906516) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 1108007568553853078) (lf 3522841)) (node (lf 29138736029701) (lf 20804157478) (lf 105785658223678075989245982) (lf 3539285)) (node (lf 828750302635278472) (lf 11953940561512599404548) (lf 893035) (lf 125353990062096)) (node (lf 88255274414894044026257412) (lf 6375989263) (lf 140754200477880) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c62308c5850c21 0xbe2465c6790e8a 0x18a2466c129040a 0x10b423648cf8c0e) (w 0x9ec13e81bc91a3 0x186c2e5844a91a7 0x235e2e5862891ab 0x236603d80850041)) (q (w 0x19d4330870108e1 0x139446ec16b11b7 0x27e1f6809e91bf 0xb7a470c4e508e1) (w 0x11da471c2c90206 0x1c02472c5f10a1a 0x1d7c35f48e78ebe 0xc04475c67511d3))) (q (q (w 0x23b608182c902ce 0x1d4a477c4eb119d 0x23ce38b88f18eaa 0x3247ac5190c36) (w 0x59a47bc06d00e2 0x168c31348f98292 0x17642ef863491f7 0x71c190819c91fb)) (q (w 0x239c33a48ff837e 0x240e2e683009203 0x1d8c36389058c52 0x1c1438386590cb6) (w 0x24262e8846c920f 0x117401f81190041 0xb24180490b88b6 0x1132487c153121b)))) (q (q (q (w 0x17c423d4911885a 0x24563af875c9227 0x187c31489178ea2 0x246e30384f71233) (w 0x11b248ec15308dd 0x10b40a984f7120e 0x11e42ec847e923f 0x141423fc39d08f3)) (q (w 0x248e1c4845e9243 0x3ec16f4925825e 0x23860a188e0924f 0x1a1a494c30b0c01) (w 0x1d7c39f46878eaa 0x1172495c5f70eba 0xc34301492d824e 0x24c61878602925f))) (q (q (w 0x1a2635b87450d11 0x1bb2499c7550da9 0x1d7c38a49358e9a 0x174a49cc75d126f) (w 0x20c239ac6610e6a 0x180a49dc309061a 0x1d1435b493d8c76 0x25061858602927f)) (q (w 0x1be24a1c8e90d65 0x251e38b89458eaa 0x159a49bc9370e01 0x1c7438d49498746) (w 0x1ad24a6c6db1297 0x25461ae894f9266 0x254e3b3894b0a35 0x11f24aac7170a35))))) (q (q (q (q (w 0x1d1437d49578746 0x256e2e5862492b3 0x145e22989470a2d 0x21224aec38108b5) (w 0x24ee49d881d061e 0x80410388a704cd 0xe9423c420183d6 0x1b4a4b0c50712bf)) (q (w 0x23a436949638ebe 0x259e1b282ff12cb 0xd7436b893f05c5 0x1f1c18787b092d3) (w 0x1ecc09387b892d7 0x25be2ed82f292db 0xb824b8c38108c5 0x17b444949738592))) (q (q (w 0x49c40e49758bd2 0x25941b249779046 0x1a2e32d868a92f3 0x25ee44081271095) (w 0x25f642681271105 0x1c6c2fb865b0e8d 0x1ab438986f292ff 0x17fa4c0c253078a)) (q (w 0xb5417949838bda 0x824c3c11b130b 0xe9401049898236 0x94c32a86ae9317) (w 0x26362f686008d5f 0x263e35a87550e81 0x264e4b989918bee 0x20ea4cac43708b9)))) (q (q (q (w 0x25b64b6811f0242 0x265e26384cf07a5 0xef24ccc94d06c9 0x1ad24cdc3bb07c6) (w 0x21a4010499d8eaa 0x1c7435d48699026 0xb844d0c6fd133f 0x147a4d1c2c9089e)) (q (w 0xe9423e49a5928e 0x26a608c8462934f 0x1e7a4d5c381099e 0x258c3ae49ad8aee) (w 0x1bf24d7c3650ebb 0xc2c2fe49b18e3a 0x262e1ba898a9367 0x26d60f581ed0499))) (q (q (w 0x26de36b87450e85 0x17dc22789450e81 0x257a4ddc42d1373 0x183431449bd8a02) (w 0x27062e8844e937f 0x22724e1c6ad04a5 0x12724e2c827061e 0x23ea4e3c4410322)) (q (w 0x235c23649c98eba 0x1f3c3eb80209397 0x6c625a81b08faf 0xc0a4e6c96506c1) (w 0xb7c35986610d7e 0x24fe49f8756939f 0x12d41a2861f05be 0x265c48549d181f6)))))) (q (q (q (q (q (w 0x274e3a28756932f 0x26224eac93f0c3d 0x16443104989825e 0x195c36a836093af) (w 0x276e16f89d98d6a 0x12d430f49dd8592 0x278619b89dc93bf 0xd417b49e381f6)) (q (w 0x118c1f28353077e 0x10ec1e980210702 0x179a4f2c5e50872 0xf4c16a89e7891e) (w 0x11741c483810042 0x26264c489e508be 0x133c1c0812b08c5 0x10e421d83d30042))) (q (q (w 0x133c4b849e5932e 0x27ae21c83d313d3 0x118a4f6c121132e 0x23641c083bf07ca) (w 0x236621c843b07a6 0x122c24786390c7d 0x117c22e838107a6 0x8246cc37511b2)) (q (w 0xdd446c8125022a 0x27be4a782de91b3 0xd9a4f8c08b02f1 0x1ac1df49f3856a) (w 0x117a4fbc41113eb 0x152c43b49f98722 0x27f648b861c93f7 0xbf61b0896505f9)))) (q (q (q (w 0xbfc4ffc8e90ea1 0x20ea500c6070c3e 0xd82501c799061a 0x273417f4a058da6) (w 0x24ce4998752940f 0x282e3108a0986c2 0x602506c2b906cd 0xfac2cf4a0f823a)) (q (w 0x11cc32e87089423 0xe7c46c4a138d92 0x23662af806703da 0x15324f7c9ef06cd) (w 0x185c2f34a15870e 0x265c09689ea8c2f 0x8bc12a825f1312 0xb2419b8a069313))) (q (q (w 0x1e7a4cbc793042e 0xc2c4c449eb8af2 0x265c4c4c60103da 0xdd41cf89e50f12) (w 0x157403381ed0bd6 0x13943c549978f4a 0xfc06c8020942f 0x125422d845d08f6)) (q (w 0xd9a50cc437091e 0x1d143824a1b867e 0x1b0a50ec7630e0b 0xbfc361c7630e8a) (w 0x1cf43244a1f8c52 0x288e00686a91443 0x15242a6827f0b3d 0x9e413f8250944b))))) (q (q (q (q (w 0x28843774a278b3e 0x187a510c3c5001a 0x187a514c6570ea6 0xb2416e4a2b91e6) (w 0x28be39e86ee945b 0xbfa518c4e308d5 0x24e43144a338592 0x28de275851d146b)) (q (w 0x3aa329c6550ca5 0x9e4508465585aa 0x81c2a582510a9a 0x184c2f34a118616) (w 0x112c1bd85489473 0x28f638b85189477 0x1b1c51fc71d0e0d 0x290e38a85189483))) (q (q (w 0x1c042354a45895a 0x29162168a450cc2 0x1e6c3d48a17072a 0x265e4cb87990746) (w 0x844c2c1171309 0x19845214a47919a 0x292e2358a498e02 0x17ea526c6070c35)) (q (w 0x23cc28f4a4f8bd6 0x14644a6836094a3 0x295619c88e294a7 0x295252bc9470a31) (w 0x295637e865b0d76 0xb7a52bc4ad14ad 0x10b42354a598672 0x2976504861e94b7)))) (q (q (q (w 0xb2452fc33913b5 0x198435f8a3294c3 0x28ae515851894c7 0x11c2532ca4911c1) (w 0xad41b24a679482 0xa54120822e94d3 0x185630a82668483 0xd9c535c9330c39)) (q (w 0xce45034a6d8672 0x29041814a6f8592 0x52416484711483 0x29ce2ca861c94e3) (w 0x187246fc14311bd 0x197433f4a758b7e 0x29de20c851c8cff 0x1d5a53cc0fd0f65))) (q (q (w 0x186c229895992b2 0x152c2a6858f06f6 0x187c2e5844c94f7 0x196432d87570dfa) (w 0x3253ec6b70d76 0x113253fc64b0c92 0x1d5c2e886590df6 0x1bee53e861f05be)) (q (w 0x163c2c88549110d 0x2a0619c86fa8eaf 0xc0a541c4eb0fa5 0x5aa542c61b0b9a) (w 0x1041074a8780e6 0x2a060818a809513 0xd92545c3df0c35 0x3b42294a8d854a))))))) (q (q (q (q (q (q (w 0x1b2632e86c8951f 0xbcc46682d50041 0x25ce0818972919b 0x94a32ec65d0d79) (w 0x29f416f46bd9446 0x40c53ec5cd1447 0x12b4540ca810672 0x12b454089969523)) (q (w 0x2a5635482529527 0x99a377c6ef0789 0x233454bc34d0696 0x24cc31048cd8616) (w 0x229c2c88a0a9533 0x2a6e2e5861e9417 0x195c37c87530896 0x1cbe398872e953b))) (q (q (w 0x1f9a54fc4d90c71 0x1d5433b4aa18282 0x9ec1794aa38d6a 0x2a9e08182e0954b) (w 0x29e2554c14111d9 0x39c16c4a798206 0x2ab62e686289557 0xd92557c095038d)) (q (w 0x5041824ab18dae 0x2ad6475816a9567 0x3255bc9450ced 0x291a321c6450c86) (w 0x1b541b346458616 0x2ae6257844c948f 0x1c1c32d86c70609 0xe54383c14908de)))) (q (q (q (w 0x265c55dc42d042e 0x1f9a55ec3a31122 0x11ba55fc1670286 0x2b060a488f91202) (w 0x12bc28c4ac3885a 0x2906520846e958b 0x1f4a563c1490592 0x10b43834ac989ca)) (q (w 0x170e2e1851e8e0f 0x1852532c4e514c9 0x181454f46158b1a 0x1d4c38d861f0a32) (w 0x1b5436d86570cb6 0x2adc0b3465b86ce 0x144431f471b889a 0x2b2e2f58928953f))) (q (q (w 0x2af455d8a93107a 0x23da566c9970746 0x2b3e0b3816d0276 0x114c30d837b0ead) (w 0x19dc32b86f90ea6 0x1aa43258649159e 0x196c19e833104a6 0x214c2568a9f056a)) (q (w 0x28f232dc88b0ffa 0x1be431c865709b2 0x1814303844d1126 0xa6c256865b0b96) (w 0x2b341178825050e 0x157c03381ed0bd6 0x2af45278abb0aba 0x8ba2afc9970746))))) (q (q (q (q (w 0x112a302c1ed119a 0x172c51d465b86f6 0x188430f88870b1e 0x23363a986f913ae) (w 0xf143ab842f0cb5 0x2a14445885307b6 0x15428c851f07fe 0x196432f86bf0e32)) (q (w 0x5ac33a86790cc2 0x1bcc47b800d028a 0x1ab432586510c92 0xcf419882530d52) (w 0x12b437c8753119a 0x15644587fd10a6 0x341ffc14502d5 0x1aa4325864911ee))) (q (q (w 0x27cc19e833104a6 0x15432b86770daa 0x18141438229104a 0x3cc08080fd0f76) (w 0x2a4c41e855f01da 0x214c3fe888b111a 0x85c1ca83751576 0xe8c4cb855d00ce)) (q (w 0x1d1433c4055957a 0x59c302c6d70abf 0x1744181464b86ca 0x196655987da8ca3) (w 0x196e0a481410fb5 0xd9a120c1ed0481 0x19e6330865f8da6 0x1ab61b389630e01)))) (q (q (q (w 0x117237cc3a310e5 0x59c28f80ed093e 0xefa38cc6750e2a 0x15e445347578822) (w 0x258e2e0851c919b 0x17ac1ba839f1311 0x11ba4c4c55d00ce 0xe442a646518ca2)) (q (w 0x28ee2e8846e93af 0x1afe35f87010ca1 0x5aa380c2611311 0x2a161b38a3d8c0a) (w 0x7b45658701045d 0x52435f470180ce 0x12d453287d89527 0x22044cb83950df2))) (q (q (w 0x2972532c0550e02 0x2a5c3224abb8c0e 0xd92322c1ed0452 0x52435f86610da6) (w 0x208c15a83a310e6 0xdd453287b90c8a 0x265c0338217072a 0x191602a870110fa)) (q (w 0x1c0632b87530c35 0x163c2c881f313f5 0x1acc3a8861d05ba 0x172c35f86610672) (w 0x27ee1648ac70292 0x187251cc4411471 0xad45364a658672 0x15744fd8880957b)))))) (q (q (q (q (q (w 0x191441d8395042e 0x15437c899700aa 0x7b41ba89e480ab 0x279644686f980ce) (w 0xb7c4fdc5cd0c3d 0x195c35a8753159b 0x1d4e28f87170caf 0x282a52fc0fb14bd)) (q (w 0x10ac2a5890b093e 0x27943008ac7047e 0x9842c3822f0746 0x17ac1ca83750df2) (w 0x1574033821703da 0x298c369490b8672 0x1541cf890a93cb 0x144c30f490b932e))) (q (q (w 0x1afc33087510e32 0x29c40a4842b0b96 0x1eea330c395158e 0x15410b86610746) (w 0x297c4858339132e 0xb7a330c9970592 0x1c660b3867d133e 0x29c4485c4e50fcd)) (q (w 0xe5433083a31122 0x1472330c997042e 0x1f9a4cfc471126e 0xcfc31048df91be) (w 0xefc1c388410b22 0x5ac28f806b0822 0x12d43a886750e2a 0x1be435f87b30ebe)))) (q (q (q (w 0x20f442588470292 0x265c1ca82170cc2 0x1541d1839f0c8a 0x1d6435d8acc80ab) (w 0x19864a6851e8c8b 0x180402a830d1095 0x1fc06349978bd6 0x297e0a987e69417)) (q (w 0x27b4440842d1482 0x22fc1ca8217073e 0xb240f6837500ce 0xe8c448899700aa) (w 0x1d7c52f86be93db 0x20cc15a83670da6 0x297e4488395042e 0x297c531c30f0c01))) (q (q (w 0x27b43e483370746 0x265e4cb80550bd6 0x27b61a281071445 0xce4511c9d905b9) (w 0x2926524847094bf 0x11ea538c5910c35 0x1c743224acf886e 0x1b0451946fd8dfa)) (q (w 0x1c42569c75515a3 0x13fc49ac3c5126a 0x282e04a8a0a89ff 0x6021a7c321069d) (w 0x2b5e1878ad5811e 0x29ba56cc5cb08d5 0x2b6e4cb8a6f842e 0x180256ec5eb0c01))))) (q (q (q (q (w 0x144446c4adf861a 0x2b2452248d9908e 0x8bc14d88d91076 0x7b4186830f107a) (w 0x15403383950bd6 0x18041d18adb132e 0x9641aa40558bd6 0x138c467429b86a2)) (q (w 0x17ac02a85fa86a3 0xd562bc88ac80ab 0xc1246cc94305bd 0x59a4cbc36512ca) (w 0x1ad2475c30511d6 0x27d411e4a4595a6 0x10ac56388929593 0x132c37c845d0752))) (q (q (w 0x3b407d88830f96 0xe5410b82df11c6 0x228446483391186 0x85c52282c900aa) (w 0x15341f5854a95a7 0x1ad416e81f315b7 0xce41af86d50eaa 0x20d415a82c91192)) (q (w 0x152a35ac601061e 0x1ad42cf8a251512 0x20d412a8579115a 0x7b4300830f045e) (w 0x1eac16d88c300ce 0x1ad62ae85eb15a6 0xc2c544c5791069 0x1ad442685eb0c02)))) (q (q (q (w 0x2134461898895a7 0x19e435f4ae18d6a 0xe541d188930292 0x4040ff4679856a) (w 0x19d4351823d02d2 0x1afc168875f11ee 0x224c0a4842d1482 0x1cf434b86490746)) (q (w 0x94c35286a90e96 0x220c33c8331067a 0xa1c15a8ad315c2 0x1804185822f106a) (w 0x19c1ca81ed042e 0x232443788191182 0x1ad44268adf0f56 0x3f456141ff8bd6))) (q (q (w 0x19264ac844a847b 0x20fc19c89e506bd 0x2b7c15a889f042e 0x7fc31d80550bd6) (w 0x1be443a4679949e 0x226c07d81030f7a 0x15e444a46a580aa 0xb2435289ee8d53)) (q (w 0x19e43ce82b50672 0x7fc31d889f073e 0x2b2235ac055149e 0x15342a481f307ce) (w 0x28e401046bf944a 0x1afc1c1838b07a6 0x29041638579112a 0x1d7c43a86a3085a)))))))) (q (q (q (q (q (q (q (w 0x22140a48a931312 0xdd41ca85eb03da 0xad444d855d00ce 0x85c1cf86790f3a) (w 0x7fc31d86b5107e 0x117a2aec055149e 0xe8c2ae4679886e 0xb2435289ce8abb)) (q (w 0x15444f82170672 0x1a8e52781ff0c76 0x5243518acb107d 0x18ec02a855d104e) (w 0x1802351ca4f03fe 0xe7c351879d138a 0x18ec02a85eb0bea 0x15762ae8a4f03fe))) (q (q (w 0x2212351c4bb13d9 0x293c0ff863b0aba 0x18820ffc3a300aa 0x18a22aec6b713a6) (w 0x256430f46a589ee 0x2ad455946b59222 0x12ec48846b78282 0x189237cc0fd0d7f)) (q (w 0x12ec22648f78b46 0x61c0c489809313 0x17ac29d85668313 0x273e2828476938b) (w 0x279621e850108ed 0x16ea4f6c43f08f9 0x9f40e34a398812 0x16b42d789809527)))) (q (q (q (w 0x16be02d817e8b5b 0x48c0c0803505e9 0x2b0e27b88ce956b 0x14c2394c7310e51) (w 0x283a564c501098a 0x29c35e4a0f810a 0x7540c38185014a 0x164430e40a583a2)) (q (w 0x232427b87e6814f 0x268422846bd9122 0x1c9639887249343 0x2b4e0bf803302f5) (w 0x2b8610b83950acd 0x1d0e30f89d30e85 0x23424e9c8e70e7d 0x10b44444ae3943a))) (q (q (w 0x2b8c5614ae590f2 0x159a571c15309ee 0x49c22f4ae780ba 0x2bae2f182f095d3) (w 0xbd2576c5ef0acd 0x10dc5744aef8bc6 0x194e329800c95e3 0x11e2579c50108f1)) (q (w 0x17cc2b34af58a0e 0x12ec30f4af78a76 0x2bee10682f495f3 0xd8c57ec75d0c55) (w 0xe9c1de4aff8b46 0x2a9655282f49603 0x582581c5071225 0x11ca582c011001e))))) (q (q (q (q (w 0x2bfa583c767147e 0x12ec48d4aff856a 0x1b7c36e491b867e 0x1da4584c3630dbb) (w 0x2c36303861e9617 0x84215bc2b70ed5 0x2c3e17a845f070e 0x17e02d805f0189)) (q (w 0x5760af801702b9 0x26220afc7450e4d 0x15cc4594727820e 0x2c4629d85608e8b) (w 0x164454cca9906c5 0x181c58586a49627 0x1a5636f86948d4b 0x189a4fec9fd119d))) (q (q (w 0x26dc1b24b158c0e 0xcfc3e04b178bee 0x28bc3714b19916a 0xd92517c37f078a) (w 0x26bc5614b1b8dba 0xee01d809e963b 0x186204fc1ef05b1 0x16242db42d98b1a)) (q (w 0xebe1ba83ae8b1b 0x14f22dbc5890b71 0xddc221453d86f2 0xe4e1b983928887) (w 0x8c2117c1ed045d 0x16242dd423183da 0x16762c3859c8b73 0x8422cfc5870b3d)))) (q (q (q (w 0x7ac107421183d6 0x84e0f58212841f 0x17ea10ac1eb0429 0xc9455545bb8bda) (w 0x28e62c48a388c33 0xdfa112c1e50449 0xdb41cd437f86d6 0x14e62c185388737)) (q (w 0x282a0fec1e303f9 0x54c1824a0b83ae 0x289e2c38a269557 0x16b250cc3d11431) (w 0x193c00645ad8b02 0x191e323800c8c9f 0x94a006c64d0019 0x1aac129464d8d4e))) (q (q (w 0xa4e358829284a7 0xc7a353c6cb063d 0x1bac1e2431f8d9a 0x1ac637683c48d57) (w 0xf12365c6f10789 0x1bd41e246cd8de6 0x12263858488878b 0x14e2375c7210a71)) (q (w 0x1cdc2e945398e46 0x1bc639d85d28ddb 0x18422e9c7390ba5 0x1d7c34746118e9e) (w 0x1a9e3af86a68d1f 0x122218fc755063d 0x1d5437644898eaa 0x19a639886688ddb)))))) (q (q (q (q (q (w 0x19f2149c7310525 0x1c74349467d8e3a 0x1a3636f868c8d27 0x1aaa335c6df0cd5) (w 0x1d3432346ab8e96 0x19363a6864c8c8f 0x1992358c74d0d61 0x1cf433746658e7a)) (q (w 0x1a6639e86988cdf 0x1b8a34fc73d0d3d 0x1cf437346df8e7a 0x1b9e39e86ea8dc7) (w 0x94a006c72d0019 0x1cb436542538e5a 0x19ce38986728d97 0x1b92341c7130d05))) (q (q (w 0x1c4c32746e58e26 0x1b3638986cc8c9f 0x82342c6d10d09 0xddc01043cd879a) (w 0xdce1b9802086ef 0x821b4c3690041 0xde4010437586ea 0xf261e4802086f3)) (q (w 0x821e8c3d10041 0x217401046d19042 0x1bce42880208dd7 0x8237ac86d0041) (w 0x2154010470b90e2 0x1c7643080208e27 0x82390c7970041 0x20e4010472390b2)))) (q (q (q (w 0x1cc63bb80208e5b 0xf4a010c7b70041 0x1fdc1e9401f803e 0x5600a83d28e6f) (w 0x1cda00dc01b07a5 0x7c429e43d3901e 0x18660f786188a7b 0xde21b4c7f506d1)) (q (w 0x7a429c437983e2 0x1b9e0f486e68a73 0x1baa368c7ed0da1 0x1fec37946eb900e) (w 0x1bd640b86f48de7 0x1c4a385c81b0e15 0x202c38e47138ffe 0x1c863c787208e3b))) (q (q (w 0x1cb2391c8030e45 0x1dbc398472d8fe2 0x863d780208e63 0x153a39bc5d51431) (w 0x127c2f086210b1e 0xd7239cc46308be 0x1c9a39dc90f12ca 0x1bf608384bb0dfa)) (q (w 0x1c9e19b83390f91 0x21a239ec387077d 0x22ec00a801b003e 0x1d3632b86d48e97) (w 0x41c19b84bb06ce 0x1d560a983008e9f 0x1da43afc6c90601 0x140c284801a8edf))))) (q (q (q (q (w 0x29c0d1861a8eef 0x1d8434a88f103a2 0x181c27b8ac30ed2 0xb5417a47978b22) (w 0x168c42147af840e 0x1fde2bb88408f6f 0x22aa407c5771159 0x15dc43b48218aee)) (q (w 0xce419f87b29073 0x215621d837290a3 0x243a39dc3370e75 0x17da42cc2c911b2) (w 0x21861b0885d936e 0xcdc1b0486d867e 0x23660a087e490e3 0xbc24dbc60f0c51))) (q (q (w 0x10bc5104a19807a 0x2adc2294a218862 0x25144e082de963f 0x29f437d49c1933a) (w 0x26fe26e89be8df7 0x29f620984150789 0x146207cc0f902d9 0x5143294b2189be)) (q (w 0x5b40b5810101e6 0x4ec07981669647 0x1c40368652964b 0xc02591cb251646) (w 0x2c9e09d8b2585a2 0x2ca62be85791151 0x2cae25084dd0a31 0x59a250c4a11641)))) (q (q (q (w 0x1d2a09cc0f30272 0x17441804b218a16 0x2514474844d165b 0x5040b386770cea) (w 0x2cc627587e4965f 0xd261a482530d9d 0x18aa006c00d0ce1 0x4bc1b446cf89d6)) (q (w 0xe841db4b338236 0x2cde096845c966b 0xbfa59cc39d11c9 0x6c3854b3b8b9a) (w 0x33a59ec8c3002a 0x147a59fc0950102 0x4fc0b54b41882a 0x5041804b4380da))) (q (q (w 0x2d1e34a81d0968b 0x1b24482c9151209 0x147a5a4c71f0e2a 0x187445e4b4b895a) (w 0x29a5a6c57f0b0a 0x3b422e4b4f8c0e 0x2d4e2c2861a96a3 0x187a5aac2cf0dd9)) (q (w 0x1ac0b24b578c16 0x2d6e146862696b3 0x2d761b7836b0895 0x2d6a146c28d0c55) (w 0x11da59dc2891676 0xc125adc5f30746 0x15fc5a94b5f8512 0x2d86135862096a7))))))) (q (q (q (q (q (q (w 0x43a5abc33116ad 0x4040b6400d801a 0x19fc3a44b6380e2 0x2d9e14581d496cb) (w 0xd825b4c3a30ac1 0x10dc59b4b6b8656 0x2dbe020837296db 0x59a5b8c33106c1)) (q (w 0x1b41ff4b5196a2 0x7c00d86ea87ff 0x9b45b04b73802a 0x2dd621b895696c3) (w 0x11825bbc3ed0725 0x2dba5bcc437025a 0x183c3134b6f83d6 0x2b3e567884e96f7))) (q (q (w 0x2df622f83e909a9 0x23525bfc01f06e9 0x14621edc3d707b6 0x270a5c0c4ad1332) (w 0x1c4a156c2a7055a 0x223400f80150036 0x1b4c48a86289707 0x46c5528b0e970b)) (q (w 0xd82587c92505aa 0x2e141b04b878dba 0x2e26217844a970b 0x2e2e2af86d706c1) (w 0xd925c6c60502d9 0x199c0564b8f95fa 0x241647489049723 0x2e561b28b938da6)))) (q (q (q (w 0xef25cbc43716b5 0x2d8c53f4b998746 0x158209ccb430272 0x29725a1c6350bba) (w 0xd8252ec4b5067e 0x13743664a6b94d6 0x13743774b6389ce 0x7c59e44dd89ce)) (q (w 0x253428c4b3d9186 0x1b1c33e81649737 0x2e7e0a08a3c973b 0x14625d0c0fd165d) (w 0x105c28f4ba3895a 0x2e9625a8518882f 0x2dfe1ce83a516fd 0x29725d3c5790fbd))) (q (q (w 0x131c5b94ba98c0e 0x4b422f89950702 0x2ce42bc88a70f7e 0x2eae288863f086e) (w 0x147a5d6c6230c7d 0x252c5918baf94fa 0x1b5c36d84df0abe 0xad425683651702)) (q (w 0x201442d88771156 0x2e52591c579114a 0xd540a084eb056a 0x2e9c5d58b2286ab) (w 0x1b4c47483009647 0x2eae1b085cd1703 0x2ec60a0833f14ba 0xe8c5cb86310ad1))))) (q (q (q (q (w 0x2ecc2bc88a29767 0x23a41828217043a 0x17b415a83650da6 0x46c1ba4bb58282) (w 0x2e9c5da8354976f 0x22ac2568ba086ab 0x2c8c1aa857910ee 0x24921aacb29174e)) (q (w 0xe141df4b23886e 0x182430d43858846 0x1d5e1bd87569743 0x2a6619e85951531) (w 0xeea5dac0770779 0x8ba5dcc99b0726 0x2eee2b38561053e 0xe12558c55f1561))) (q (q (w 0x266c21443858102 0x100c1de4bbd877a 0x2f062c5853c977f 0x2f0e1de80370769) (w 0x265a5e2c3930769 0x46c22f4bc7843a 0x2f2e19586209793 0x14644a3c9470899)) (q (w 0x286650c82f2979b 0xeda150c2a10b6d 0x27241b24bcf80b2 0xd542fd49c98c0e) (w 0xdda5e8cb290bda 0x24e43124bd3887e 0x181c31249398a32 0x2f5e2b7888897ab)))) (q (q (q (w 0x2f665e88579110d 0xd925edc4050b71 0x3f44c44bdd8552 0x2f864bf851897bf) (w 0x10445f1c97f0a3d 0x2f9e5ae884e97cb 0x235235bc6b70fc9 0x23c44a2859706fa)) (q (w 0x2ec65d887e491ab 0xbfa5f4c14103a9 0x13a428e4beb8442 0x2fbe2c7862097db) (w 0x17da5f8c50b08ed 0x2fd64a28bf38e82 0x7fc2b14bf796ba 0x17a4311856103ff))) (q (q (w 0x2fee070819c97f3 0x134e26b83cb09a5 0x84226bc94b0e8d 0x106c2994bfd870e) (w 0x3006376876097ff 0x300e3b088f1014d 0xd661ac825f06b5 0x6021adc1530f2d)) (q (w 0x18aa3cbc0850246 0x16c5734c058ece 0x23ce479851a95cf 0x11b2603c4b51065) (w 0x147249bc519126e 0x15dc41444d789ae 0x181c51487609813 0x30362e58a2a9817)))))) (q (q (q (q (q (w 0x474607c07f0301 0x304e02e86d09823 0x24da60ac07b06ed 0x168c3154c1789ca) (w 0x306e0ac817e9833 0x30760bd80590301 0x307e51585cb126d 0x15325fec38917f9)) (q (w 0x10441dc4aef95de 0x190c370837e9843 0x294652886209847 0xbd4108caa50421) (w 0x44408e86d0984b 0x158402a8562984f 0x301651f8c0480ab 0x152a614c4e50a39))) (q (q (w 0x14ec2a44c2b8a76 0x30be21b847c985b 0x1b42618cbfd08c5 0x1462619c12f0236) (w 0x14ec02a4a35946a 0xe8c1da4c358bd6 0x30e621b845a986f 0x74261dc38708b5)) (q (w 0xd1448c41a38346 0x24da48cc6070976 0x30f625184db0866 0x2d8619e8b6106cd) (w 0x30fe303892b0c4d 0x6c20d8bcf1241 0xe9426184590992 0x1214243844c9883)))) (q (q (q (w 0x7940f382fe890f 0x31160a4846e9887 0x1a0e4e186830319 0xd9405a82af039e) (w 0x1fcc0ed816b0eea 0x274c2fb42af8f6a 0xdbc1b68c45188f 0x312e2bb885a9893)) (q (w 0xdac1b781031371 0x313e474873e989b 0x314e1808c518bee 0x14ec2f34c558592) (w 0x31662b9881e98af 0x31760ad8c5b861e 0x317262fc2c905bd 0xe8c42f847b01c2))) (q (q (w 0x125c24c85ed08ee 0x116c01f845c98bb 0x2c7e58f816698c3 0x2aea631c0fd095e) (w 0x25142254c658976 0x13ac5a3876898cf 0x31744c64c6991de 0x31ae070815a98bb)) (q (w 0x2dba636c4ad16b9 0x31be17c82f305aa 0x31c616487550fa9 0x1c22639c0fb02cd) (w 0xae46228c759636 0x11ca63bc36f06da 0x18ec43784f7120e 0x1dd4213852d0faa))))) (q (q (q (q (w 0x125c1b7836d18ee 0x114a63bc1490922 0xda263cc0fd095e 0x318422e8c7b81b6) (w 0x241a63ec4910932 0x31b44354c7f89c6 0x1c0c4a28c7d109e 0xdb463b8857188a)) (q (w 0x20da63bc85306de 0x1b242fe830d18e2 0x54c3ea4c718e12 0xdb46388c8188de) (w 0xdb46404c7186de 0x31c43ca4c8386de 0x31c662e885318ee 0x31b437b88e71901))) (q (q (w 0x189a640c36f06da 0x1d843a8835f14ea 0xce437687350daa 0x181c1b8836f0592) (w 0x1f5448d87b494eb 0xc343cb81d9190b 0x21bc4358a75106e 0x32044354c878c76)) (q (w 0x31c464388571913 0x1e5463e884f10a6 0x214a63bcc5d18ee 0x317463e884f1912) (w 0x21bc642886a990f 0x31c41b4863b138e 0x213c429849b18ee 0x3174643885718fa)))) (q (q (q (w 0x2c1a638c4970922 0xdb40a98ac309ee 0x31de3ea8b0786de 0x31f61b7836d1889) (w 0x1c22642c4e31589 0x321e2398b47968e 0xdb43ea815309ee 0x2d72644c18306de)) (q (w 0x32244374b5d8976 0x31744298c710bd2 0x31c60928c7a98bb 0x31b263dc12306d1) (w 0x54c60b4c8997ea 0x323639f85f69917 0xfc0984c8f8e6a 0x126422e845b01b6))) (q (q (w 0xe242314c918922 0x5043ea4c938256 0x2d141678348992b 0x71c0eb8795189a) (w 0xae41958775012a 0xd941b0826b0556 0x1ed40c887d506d2 0x2f9c22784af01da)) (q (w 0x1d0436e86c9128a 0xdbc42785f70e92 0x12441b588630fe6 0xda40958c90992f) (w 0x117406d8b3318e2 0x32462488499192e 0x1e52308c2530c21 0x73c17b81410246))))))))) (q (q (q (q (q (q (q (q (w 0xcdc10480ad106e 0x1ed43ea83690cce 0xc940c981950c9a 0x218c3f983c10632) (w 0xbda0cac1830012 0x20dc06d80e7040e 0x1ed40cf8337032e 0x1dd4213852f03b6)) (q (w 0xaac15c881f032a 0x2c5c1b0826b056a 0x1a542bb885b16d6 0x125c2fb87490dba) (w 0x65664888570922 0x1264192cc7108b9 0x4dc23d4c918922 0x325e3aa830110a6))) (q (q (w 0x65662e819510cd 0xc2440f82ad162d 0x113c0858ab50ce6 0xb2441b892d109e) (w 0x325c1b482c7059e 0x1b244a2819103b2 0x21b43a487410f6a 0x1fcc1b781630bee)) (q (w 0xdac005800510c6 0x1f5424884970932 0x193405a8b90800b 0x2d7c0b581cf067a) (w 0x19fc34a836116e2 0x2c5c3a486dd0d92 0x218c3f983c10bee 0x1e5405ac1410012)))) (q (q (q (w 0x6540c187d5000a 0x2472002cc5d10ce 0x18f2339c36f06da 0x14c433988530be2) (w 0x2d743da81d90faa 0x1d0439f894511ce 0x219c24884970bee 0x2ad619f8c64923b)) (q (w 0x213a5aec1d90f6a 0x1f5248ecc91123a 0x1e5405ac183016a 0x654002891d1723) (w 0x320a002cc5d10ce 0x24762fb873f11ce 0x32443ca4c9790a6 0x215c644884f016a))) (q (q (w 0x31744338195000a 0x656623846e800b 0x158262ec20d05ed 0x32462f785b1073e) (w 0x3266184820705f1 0x2d1a64dc33906c1 0x19ce33984e502a6 0x1ed25a3c1830faa)) (q (w 0x33432681b3065e 0x2b404486670192 0x147420880b70eea 0xf042fb87471296) (w 0xa9400488630fe6 0xa2c051836104d6 0xd940c1869503a6 0x8e417f40b78dba))))) (q (q (q (q (w 0x2b4333864d059e 0xa2c05b881f0566 0xd841b281d304d6 0xf0436e86c90d2a) (w 0x60c00488630fe6 0x3263a485f6816f 0x249441b41b3816e 0x21ac070833906d2)) (q (w 0x1b741b084371226 0x326442d42398e92 0xa2e15a8577103e 0xcb437682890c21) (w 0xa2c41b82c91466 0x213c644844f01da 0xd84195826b0472 0x1d0436e86c9128a))) (q (q (w 0x21bc2fb8b170e92 0x1f540d984d909d6 0xdac43187f306de 0x6ce42b83c306e2) (w 0xdc41b7831d16a9 0x2d1c0d988528473 0x10dc19241b390ae 0xc7604d88fe8517)) (q (w 0x21941b48199002a 0x18460ec8198864b 0x14ba47fc0ed1371 0xc924dcc5050836) (w 0x26e41b48199023a 0x14ec2f98b68864b 0x168442d885f16ab 0xacc5c7857b0aea)))) (q (q (q (w 0x14bc40f877509b2 0x1084437808f0116 0x38400f8b0302f2 0x26e419280db01d2) (w 0x2d74435432590ca 0x3a40708b0310de 0xa2c42783250c22 0xdbc1b68c868517)) (q (w 0x26e60d48360864b 0xa2c5b4cc8310a5 0xa2e62380050366 0x327600f801506d1) (w 0xcdc4d0c9a105bd 0xdac1b782c9020e 0x17dc6338740993f 0x2fde24f8bf698cf))) (q (q (w 0xc4c0c04ca1909e 0x153c01a8209041a 0x96422f859f0bc2 0xda4308819b0722) (w 0xe1c22f419b800a 0x216c0cd80e91947 0x213c26484cb0aee 0x6cc14585f517ee)) (q (w 0x48c64f88368337 0x31c41b487b5109e 0x127c0cd80db036e 0x41c16f419b8516) (w 0x6de13f820e8367 0x5f2145c3870e71 0x17cc4ab4739811e 0x2fde06d8c7a92af)))))) (q (q (q (q (q (w 0x217a63dc3a30775 0x2f0c5e24c9f92ae 0x36c0958368978b 0x329e5a287d4994b) (w 0x66e435819b1721 0x28523afc75f0e11 0xe1c2a84ca98a76 0x32b613583489957)) (q (w 0x17a42fd4caf8472 0xa94125881e9963 0x28cc1b28217046e 0x1b2433f816d00d6) (w 0x268c37f81f30dba 0xdac1b78103089e 0x11ec203847c846f 0x268e2f6847a880f))) (q (q (w 0x32ce0a08b490a31 0x6b265ac30d05e5 0x207a344c2df0d12 0xb245a24cb78616) (w 0xdbc08389a09973 0x3ec34449a186d6 0x117a344c2c9068a 0x2df44ca4cbb87d2)) (q (w 0x32ec22e4cbd886e 0x2df65be845c9977 0x10c102823b103d 0x2df407483770712) (w 0x19fc0b5806b0fea 0x1a340d780930292 0xdb41b78c450e12 0x20dc5998cbd10a6)))) (q (q (q (w 0x21ac25a81830d12 0x2902049c7b510ae 0x23c40a4809313f6 0xdb41b78c450e06) (w 0x20dc5998cbd10a6 0x1ed442b84b50d12 0x21ac19f818310d6 0x3a40cc40938f6a)) (q (w 0x24c3ca8c7116fa 0x10dc5a388528127 0x6be1b48ca51246 0x1a260f982a50495) (w 0x2b1c16e8367042e 0x24a4fdc2c90672 0x6be42b8005035e 0x1ac32e86dd13f5))) (q (q (w 0x3114384867f02d6 0x27ee0a4836d06de 0x14344d14ac7906e 0x19ce339886f10a6) (w 0x3840c183391576 0x2d1e074845d093e 0x1e540a08c690ce5 0x7c5a38837196a)) (q (w 0x1f5422e8cbb0372 0x6bc07480e101ce 0x60c4328093194a 0x21ac0cd8867000a) (w 0x1434489409390ae 0x245447787d481cf 0x39c4378c6d0dee 0x1f54634886e81cf))))) (q (q (q (q (w 0x4dc43581831672 0x24c427885701ce 0x2e041b040e790d6 0x19ce1648339035f) (w 0x4741908cb5106e 0x4dc0ad8199033a 0x66c433886b000a 0x39c21f83770bca)) (q (w 0x143423f4b478fea 0x2f640948c5c88ff 0xcfc3ca881f0f6a 0xcac50c830d0616) (w 0x1d64164861f106e 0x31b437b89b10e6a 0x2d1c23f886f0c0e 0x39c2f2843f06ee))) (q (q (w 0x219c1b8836f0fea 0x213c42b84ad0336 0x39e429886b0126 0xe8c23b8bc317a5) (w 0x18e42db851f0822 0x1fd412f83270646 0x3a4489447f8bda 0x21bc23f819d17f6)) (q (w 0x214c25687d511de 0x251438b86f7122a 0x213c435885718da 0x215c52b8c6c88ff) (w 0x213c23f84d910d6 0x16de159836488ff 0x20dc31cc21d1465 0x23be187830d103e)))) (q (q (q (w 0x11fa50cc3a31335 0x66c433800501ce 0x24c4278c810126 0x18da002c86b10ae) (w 0x20da049c3270646 0xc8e18680e794ea 0x15cc0ec8ad7103d 0x2a9442f832106a6)) (q (w 0x2fdc2ed85eb196a 0xc8c53a883715be 0x15e440f432190d6 0x17a431d85fa8647) (w 0xc8423fc86f064f 0x54c509890e8643 0xdb428387d510a6 0x233a509c4d906de))) (q (q (w 0x284c43786071802 0xb241b8836f09b2 0x219c19080049427 0x13dc19243218336) (w 0x295e0a48472864b 0x17b4552cc7d10a5 0xad458d4b478c02 0xdbc1b68a569637)) (q (w 0x17ec2f6885294af 0xdbc16485d297ef 0x207a2e9c60706e2 0x20dc384830b1636) (w 0x217a2e9ca3f0ba6 0x174c30085eb11f6 0x174e51f87670c0e 0x2a925fdc4c908c5))))))) (q (q (q (q (q (q (w 0x17ac29d8bbb0746 0x15cc2bc885f10b6 0x21ac2e9830b103e 0x66c43383210f2a) (w 0x1e5443585d3168e 0x39c0cd88670642 0x219c002847f10d6 0x19423d40058336)) (q (w 0x125c0ce40e788ee 0xc8609081988337 0x1e521d5c3ab08f1 0x17b4300830f046e) (w 0x17b421b80e6846f 0x40c52a844e88ff 0x31622e9c36b06de 0x2a9641b8a558616))) (q (q (w 0x7445a3c6930d8d 0x2632600c141168a 0x1f41dd4c5d861e 0x216c42783a5070e) (w 0x1804188856b046e 0x8de0b188370bda 0x8dc2f68a550c01 0x1e5462d8600846f)) (q (w 0x17b4002823718b7 0x8b420685b8846f 0x6a634c5670ac2 0x1f41de899b0806) (w 0x14ec42d8579103e 0x17b4432849718d2 0x17840734c71875a 0x18c42fd4c818bda)))) (q (q (q (w 0x159c2b48c8118e2 0x2f6a638c3ad0bda 0x15842fd84790c62 0x15e442d853b077a) (w 0x8b402d822b103e 0xeb42f68c7100c6 0x100c21e801a98e3 0xef44cd847d08f2)) (q (w 0x320602d80630bda 0x18c57a8c6908f1 0x31a62f683ad0ace 0x1411b8c7110bd) (w 0x31c6031847c846f 0x18d431b85b306ad 0x5c049819d0936 0x24e31d85eb000a))) (q (q (w 0x13643ea8153190d 0xd5e0c1836f06da 0x24e11b88530126 0x2b1a191c30f0645) (w 0x1e542bc881f0616 0x2b1e435885b0646 0x25141c38c6d109d 0x311438183a70776)) (q (w 0x14ec573836f06da 0x166c1074c878bd6 0xe342a48ca58a9a 0x179c24c84430036) (w 0x1e541878adf0c32 0x30d42d8862d190e 0x21943008ac70a76 0x214c002800f002e))))) (q (q (q (q (w 0x24c42b85eb046e 0x24e2f585fb10d6 0xef2643c57910b5 0x15841168cbd97b6) (w 0x321c29d89c515ce 0xe9c56e830b103e 0x21ac53a88370bd6 0x24e002809310de)) (q (w 0xdac1b78103089d 0x18d41508636997f 0x21ba31ac5e90543 0x6c24d8635064a) (w 0xd5c29684210836 0x54c42b818310ca 0x21ba192c8530faa 0x106c2998777160e))) (q (q (w 0x13340da886b0036 0x219419284910332 0x214c3ea8857002e 0x21bc583886a836b) (w 0x214c3ea81b50c76 0x24c11b800510ae 0xc961c38548836b 0xd5e41b89fb0f29)) (q (w 0xd5a24dc4e31831 0xd5e3008a630616 0x126a299c5e910d6 0x14cc4378a31143a) (w 0x6d462c836f06da 0x8dc429809310be 0x24c48e88668127 0x21bc27587d4836b)))) (q (q (q (w 0x124428c801b1672 0x219465d845d093e 0xa3c6564237886e 0x73c167836506c2) (w 0x218c3f98ab3168a 0x126e34a86c90dba 0xd941b08b5f195d 0x1b2436e88630fe6)) (q (w 0x32fc24d87d48a67 0x8dc4278c8918c6 0x1d043a389451296 0x140c1836b0bee) (w 0x59c07681b510a6 0x1e5404988670cfe 0x32604988670192 0x32211bc5cd18a5))) (q (q (w 0x323a064c795192a 0x126e1b8836f0592 0x11e426c80b70fa9 0x5642fb8749074a) (w 0x140da88530192 0x219a05bc09310ce 0x124422e40c9992e 0x175c50a41b58932)) (q (w 0x18de1d383ba8c6b 0xe9c29d822b15d9 0x66624b8198923b 0xc024fdc6c91689) (w 0x26f2518c1d1168e 0x31dc4354aed82b2 0x2e4457680c898a7 0x20da064c86710d6)))))) (q (q (q (q (q (w 0x11e45098199023e 0x5c0ac83a502f2 0xc84427419980f6 0x214c1b580ed1376) (w 0x1e5400b86110332 0x1a241af4321816a 0x23a44ce86d305ba 0xce448783130d82)) (q (w 0x207a344c2db0592 0x2e461848aed8afa 0x18c3ea8689106e 0x214c190818102f2) (w 0x1e54308807b0332 0x5c433886b016a 0x24c05b88570192 0x10842974005800a))) (q (q (w 0x10841c183b68127 0x2de07689ba816b 0x326303892b0c51 0x118a0ccc7470bed) (w 0x8e41574321870e 0x1dd40a0836117ba 0x3f43da81db0faa 0x19fc34a8945089e)) (q (w 0xdbc3a487410dba 0xf0c1b5800b10c6 0xb5421f80ea8473 0x6a075c1570226) (w 0x1172157c921137a 0x6c64e46118876 0x26f642e83668d13 0xeaa344c8650d11)))) (q (q (q (w 0x2d415743ab82b2 0x2d603d8159074a 0x167a157c865192e 0x318e2a88bdd8506) (w 0x10a63bc41b077d 0xda4091820d18c6 0x318e157800501d6 0x1534647c20715d9)) (q (w 0xeec63183af0a76 0xefa631c2af18ee 0xbd2631cc630842 0x44c16a8c8f1722) (w 0xabc631838b06d2 0x2e4621d8ca2855f 0xabe157808f15d9 0x1ed41b0832b0381))) (q (q (w 0x1b744a2844f01fa 0x17dc3a487410472 0x3284002836b06de 0x14ec2a64239888a) (w 0xabc11c879495db 0x8e61b5836f11fe 0x310621b8c4108b5 0x2ccc6208ac110a5)) (q (w 0xdbc432836d01da 0x13242f08a249883 0xe1c62084631946 0xabc3ca8239109e) (w 0x23fa11ccc4b10ca 0xabe427836b06de 0x1a2247fca0d0ee9 0x11ac42985010a0a))))) (q (q (q (q (w 0x23fc213852f09b2 0x23fa620c36f06da 0x7041958c410132 0x41c3da81d9037e) (w 0x239c5f3844f093e 0x1cfc3ca86dd128a 0x17dc62687490e82 0x20dc002836b06de)) (q (w 0xabe11c82af109e 0x6fc19583ed1881 0x1409084630382 0x239c3a486dd0996) (w 0xabe15785f70e7e 0xb241578ca70f29 0x20dc2fb87490d92 0xae458b42af8472))) (q (q (w 0xabe15781db0eea 0x23fe28186130939 0x1b7415788710f69 0x8e441b85f70e92) (w 0x1ed41a289a08473 0xabe24f84cd10d6 0xeda4d0c08f0779 0xe045784c41810a)) (q (w 0x29d4429884f106e 0x21ac3ea8b0716ba 0x14b4297863b10de 0x17b403d83ae960f) (w 0x2b7456f83bf076a 0xb241574b5d861a 0xfa44278b5d106e 0xfa61e38b070992)))) (q (q (q (w 0x15ac42d838316b9 0xc341e38add10be 0x21bc53a886a960f 0x284c4354b5d8c76) (w 0xfa61f48b07106e 0xabe26482af109d 0x21ac1578a130a59 0x8e443382c916ba)) (q (w 0x127c2648be6855f 0x2504039881e9427 0x23743da81db0eea 0x8f60a4836d047a) (w 0x213c0b380ed12e1 0x25145098535047a 0x52438487030cfe 0x2fdc1f4879514ae))) (q (q (w 0xa3c341423d89b2 0x2fa40e8833f067a 0x5041b08b711566 0x1b7436486950faa) (w 0x21bc43588cf0ed2 0x1fcc26c823d0c76 0x1e541e1800b10c6 0x2640e1423d87d2)) (q (w 0x1ed43ba84cd03b6 0xd94195833f0572 0xa3e435800506c2 0xcfc55d81a102cd) (w 0x1a0405681cf031a 0xf0432682530cce 0x2c00488630fe6 0xcf4539400b8786)))))))) (q (q (q (q (q (q (q (w 0x1a7c5438224815b 0xa440568a950016 0x2acc47d8627059e 0x2454478855f168a) (w 0x1b5436b868f11d2 0x1fcc0a0828f0da6 0x21ac303800910c6 0x8e4433863b10de)) (q (w 0x219c1f487950faa 0x31f45fb40098472 0x3f422886f711ce 0x1324266884f0f6a) (w 0x8f4004852d093e 0xfa43ca82af106e 0x8e4433836b06de 0x2e0a4890c8013))) (q (q (w 0xc3c1858795106e 0x168c2ad821d103e 0x17ac437885310be 0xdc41b685e90bda) (w 0x8e45278866847b 0xabe2b5885a851f 0x207c1878c7d0f29 0x8f43638573147e)) (q (w 0x17ec2f688530c06 0x8e4433828f10be 0x1e540a48300847b 0x1cac3648c59061e) (w 0x214c30182c9047a 0x8e443385fb0bda 0x180c552828f10be 0xa3c42f823910ce)))) (q (q (q (w 0xa3e140859e847b 0x175c2ed854b05e2 0x216c18582070c02 0xf062b9856b103e) (w 0x8f431d8c5310dd 0x56a1e1c23910ce 0xe8c5dd43e98022 0x207c643853b18d2)) (q (w 0x217c2f586010616 0x214c5ae88370782 0x8e4433823d0786 0x39a004c0090473) (w 0x108411c423d887a 0x301463e40098012 0x168c004885709c6 0x17ac42f85e910de))) (q (q (w 0x24c43ca42398bf6 0x15cc42f42398472 0x8e440f85fb0bd6 0xce4310423997ee) (w 0x8e40048bac8783 0x37c57383688787 0x30c422d83bf007a 0x289413f83ef07ce)) (q (w 0x213c1c38a15185a 0x21ac4328c6d06ae 0x215c3008ac70a76 0xf0c43785e90012) (w 0x1a0e19c82dc8ccf 0x199e38189450ccd 0x11aa395c3ef08c5 0x199e1b7836d0cce))))) (q (q (q (q (w 0x21ac2f4835718b1 0x199c42f83c310de 0xd5c27287d486af 0x214a1abc00910ae) (w 0x197a1e1c357131a 0x23bc64f465f8672 0x199e21b8ca302e2 0x213c2568a9d148d)) (q (w 0xad432f88e90cce 0x215c1b5881f0622 0xb6c004835710a6 0x127c3a9465f8672) (w 0xe1c651845b01da 0x1e542e9884f086e 0x215c19c865f14c6 0xd5c42985ed0012))) (q (q (w 0xfbc28586888cbf 0xbbc599855101ce 0xe1c59c8ca308b6 0x26946364667886e) (w 0x17b4333884f095a 0x199c32f88368ccf 0x214c1e1863f10ae 0x197e11c800906ae)) (q (w 0x1a241b4850b0479 0x31843da83810232 0x127c25a899508b6 0x213c21b8b3914a2) (w 0x164431f83390ba6 0x197c42d83230f2a 0x2442b85ed0472 0x199e1ab88530786)))) (q (q (q (w 0x199c41b8355196d 0x197c42d83230f2a 0x8e400488570786 0xf0a191c35710a6) (w 0x38c567435594aa 0xda439b850b0bce 0xe241d286890a7a 0xef459c8381070e)) (q (w 0x213c0468437077e 0x1fd40b185d30622 0x1dd420885ed10ca 0x214c1e1863f0832) (w 0x2442b832306ae 0x217c1aa88370472 0x214c2f6885f18b6 0x14ec5e8423986ae))) (q (q (w 0x207c3ca83111776 0xef4046808b00ee 0x1dd41e182390746 0x215c19184110832) (w 0xd5c42985ed0012 0xc8e21f89568473 0x17b45dd8c810acd 0xe1c15743558746)) (q (w 0x8e611c886a855f 0x147a1abc53b06a9 0x3b424f816d13ee 0x252c65183c388b6) (w 0x1d1c1c384370cfe 0x17dc42788530e92 0x2442b8c891892 0x14ca29ec23910ce)))))) (q (q (q (q (q (w 0x313463c87d50282 0x1d2429e836b109e 0x215c2fb8741128a 0x14ce11c88670012) (w 0xe1c21b83c308bd 0x1d1c33f894b0a66 0x31242fb88530e92 0x8e4433800910ae)) (q (w 0xf0e11c88671896 0x14ce11c857710cd 0x154229ec3870769 0xe7c1de45d383e6) (w 0x1ec20183b68cbf 0xda2333c15908f2 0x215a344c15902ae 0x127c39bc0090a32))) (q (q (w 0x219c2fb87471296 0x4944fc47538472 0x10dc2f8847b0d12 0x1e543a984d916d2) (w 0x17dc39f88e70786 0x219c24d860710de 0x14cc42d886b0472 0x1a244af83688937)) (q (w 0x1421b80eb124a 0x1cdc26c83c30f2a 0x219c2fb87471296 0x1cfc4738b690472) (w 0x20dc11c88670bee 0x1462002c49f0936 0x319c42740eb89ca 0xdac1b7849f000a)))) (q (q (q (w 0x932002c23910ce 0x1422e449b8456 0x269c1b44533886e 0x14cc09281150d12) (w 0x213c21b83c30f2a 0x2442b886b1912 0x217a1b4c23910ce 0xda42f9845b055e)) (q (w 0x32244278005086e 0x219c004885710d6 0x8e44338c970472 0x260938994800b) (w 0x11ea11cc3871871 0x6dc2a442af887a 0x2e420dbc5e10a9a 0x1ec0bf4369822a))) (q (q (w 0xad42d18b8e8787 0x14ec104854c8a67 0x1cde04783be8d13 0x143a3a9c12705e9) (w 0x44c17a47758796 0x23c0bf4795840e 0x1fce13e820e8f6b 0xc0a3fac10311f1)) (q (w 0x7c379485b9212 0x218e43e801b002a 0x11e423d83ad17a5 0xa642dc486b8be6) (w 0x65621681948533 0xf1246ec5ef0ac1 0x2dd21f0c3e1090a 0x181c47a48ef8be6))))) (q (q (q (q (w 0x104107495f895a 0x24e63038938934b 0x42432949a7895a 0x12b454e49f781ee) (w 0x6c00f872093f3 0x1952509c7a5002a 0x6a52ac43b0236 0xc0252bc41b0842)) (q (w 0x239c47481491212 0x374173809e94e7 0xb432983e0813f 0xb7430f82df0c3a) (w 0x17c421e8bf085cf 0x181c1a289de87c3 0x2576264895c93bf 0x9c43104a878bc2))) (q (q (w 0x23c44ce834305ba 0xc0c029846e954b 0x1d2439f86c911ce 0x15e43f54ac782aa) (w 0x79c3414acf8616 0x28fc46841e383c6 0x266453b46838d8e 0x2b7440449998572)) (q (w 0x25e45554b0791f6 0x11b449588d692f3 0x28aa46bc4f7188e 0x59a599c4b5067e) (w 0x170c3104b5d9716 0x1b5436d88f11296 0x17dc5b2816c8b87 0x66633e819896cb)))) (q (q (q (w 0x2bda46bc14311ad 0x256c2364af78746 0x2da6039816c92b7 0x310a5bac5e505e9) (w 0x5241814b8b98a2 0x2f4621b8ca2975b 0x20425e9c5e11429 0x2b7c3c648119716)) (q (w 0x260e18689829717 0x203456783571009 0x15cc3f54be78616 0x2f9e5f388090616) (w 0x26325f8c6c30c4d 0x3b453d4be797ce 0x20643038b0694f7 0x310c3648769127a))) (q (q (w 0x2b0c3e64b07902a 0x1da440a863b1032 0x1e340a483030d92 0x2c1c5f387fd061a) (w 0x1bb23e6c1e703ca 0x7a60f481e7085a 0x201450a82ef1945 0x17642f588090ade)) (q (w 0x7a43fc85fb0bae 0xc2c3f588150c0e 0x1e340a483030d82 0x2c1c5f387fd061a) (w 0x1e363e681e703ca 0x1f343c68cb11031 0x79c0f28bac8f1b 0x79c0f28a1e8f9b))))))) (q (q (q (q (q (q (w 0x1ff427188150c0e 0x2c1e3c6880117ce 0x285451282ef0e55 0xe1c4048c2d0a76) (w 0x2b3c3f588050ae6 0x17a440686010616 0x2e2a395cb071032 0x1fe40f486c10f9a)) (q (w 0x17a45f387fd0e56 0x30820f4cb071032 0x5ac28f837b00d6 0x19f44a583950896) (w 0x1b043638a41128a 0x79c0f281490f9a 0x1fe42e584ad1716 0x20642f4872b03d2))) (q (q (w 0x2f9c3fe8815160e 0x24420f3c78d1002 0x79c40841e9895a 0x1cae21d8b0e83cf) (w 0x79c3f7899d03c5 0x1e361c3846083c7 0x1f3611583a70acd 0x15243f5c3e7077d)) (q (w 0x1ff61f385488ff3 0x1fbc0f281e315a1 0x12ac5a041e383ce 0xe5420883b483cb) (w 0x78c40a41e786f6 0x1fbe4c882dc83c7 0x14d2400c08f02f1 0xf6426048058806)))) (q (q (q (w 0x181c3ad861e8983 0x20361ca83ba9013 0x14c2408c4ad0df5 0x55c19148158a0e) (w 0x206621b89228647 0x24460ed8427167d 0x14e2373c3710dcd 0xfc45ee437186e2)) (q (w 0x14e621b89a287e3 0x315a02ac5eb00a9 0xc243ca49a38bd6 0x1cae00e872a8f2b) (w 0x2eca46ac4b711a9 0xd1437e4a418be6 0x2a661588a988dfb 0xb0e16182550589))) (q (q (w 0xb162b285d70ad1 0xf6a2b2c2d50f29 0xfc5dc43db896e 0x2343c145698776) (w 0x1f443447959062 0x3644f64acf9062 0x7ee0fd82e093db 0x216a568c1e31845)) (q (w 0x234242dc8e911ce 0x2622480c1671202 0x17342e8861f12b2 0xc6e18d82fe92b3) (w 0x5a2583c59114a1 0x229c5b94b0f8292 0x2d0609e846c967f 0x2dce00b800f0269))))) (q (q (q (q (w 0x1ac6358871109f9 0x11745c5c12f176d 0xf14253844a975b 0x2ece0f1865315a2) (w 0x2ede0a682d10605 0x251425b8a8b0895 0x19b40854a8b91e2 0x303a5eec1e30c86)) (q (w 0x44c0bd4be78246 0x8443a94bf782ae 0x13944494211824e 0x138c3f4475389d6) (w 0x179a3a9c7530fb6 0x14c2317c62f0c5a 0x5545ee4805900a 0x17da5eec149029a))) (q (q (w 0x2e041af47438e86 0x19c23c4b818592 0x17423c4c0580c6 0xe8c4f24c0f80b2) (w 0x13bc23649e58be6 0x8dc3134c218286 0x1ba6374839a846f 0x78c27684f31301)) (q (w 0x2c26584875a9847 0x5aa230c5e108c1 0xf6428c4c318286 0x78c0524c438a3a) (w 0x6260f18188814b 0x190a2d6c1e30b59 0x78c323464383c6 0x28860f18a208c8f)))) (q (q (q (w 0x29fa329c1e30ca5 0x78c3274a7f83c6 0x270e0f189c28c9f 0x2a52357c1e30d5d) (w 0x78c3264a9583c6 0x94e0f182528c9b 0xab24c0c1e31301 0x78c1a442ad83c6)) (q (w 0x4e60f181388693 0xb9a006c1e30019 0x78c4fb42e783c6 0x44408e886883c7) (w 0x311e1c483ba93ef 0x31262758aad13b5 0x1a8632786a10449 0x312e26086cb0e1d))) (q (q (w 0x7440e9804f0ca5 0x313608281a101ea 0x6340e8804f03a5 0x313426080f703c6) (w 0xf1435586850e1a 0x146428e8c4307f2 0x252c369868f0b02 0x122c287404f8db6)) (q (w 0x221c65488888983 0x1c3632789c28d57 0x31241b08005009d 0x233c4df86290c1e) (w 0x1da2027c4eb0c56 0x13e027860f970e 0x198e03a86430cc5 0x31260fe864f0d35)))))) (q (q (q (q (q (w 0x31362f485eb116d 0x7c00a801b0e45 0x194c1e24c539136 0x316e0fc82e098b3) (w 0xcc631c3e5076d 0x31a61c08cbb18c2 0xa0e1418281038d 0x31b60ac8c0f02f1)) (q (w 0xb7416f802d1891 0x24060a189009893 0x17cc11583ad0acd 0x138426d86ee875b) (w 0x12ec0838acc98ef 0x6ca566c8f1133a 0x49423141b3866e 0xcc1db4c7d8712))) (q (q (w 0x11b2640c38908c6 0xc92643c4f70286 0x1582192c58b0b0e 0x1624644c56300ce) (w 0x1b8c1cd4c8f8b16 0x3640c0439b8dde 0x87455946e382fe 0x325e30388fa992b)) (q (w 0x84264ec5951301 0x49c56a4211924a 0x32861ca82c4993f 0x11c2653c14910b5) (w 0x194c3744cad8292 0x32be0f9854a8dd3 0x32de18185d11889 0x26962a589a50a91)))) (q (q (q (w 0x96e2c5858704b6 0x8ba65fc14d08d9 0x18c2d74cc180c6 0xfc06d83748b5f) (w 0x138c0a48b949987 0x331e19589bc998b 0x5e408e811106e9 0xfdc62c4cc983ae)) (q (w 0x229c100854a9997 0x162c2c3826504c2 0x5245968c448403 0x1cfc47387490d92) (w 0x2cb619c88be84cb 0x932666c065075d 0xef2667c083040a 0x47c3e24cd18116))) (q (q (w 0x1a6634c8a948f8b 0x31c2669c5db05e1 0x169c4c04c7180ce 0x162c2c3854a8b4f) (w 0x33562b988b08b0f 0x17ac2b18c8f045d 0x335e2dd888c991f 0x162c1308589191d)) (q (w 0x323e4e6800a84c3 0xce418787a519ae 0x335e45f830b108e 0x2336417825b1199) (w 0x3356417826119a9 0x181c30e4cd799ae 0x335e66b860299b3 0xbca66dc56b1161))))) (q (q (q (q (w 0x1dbc3154cdd824e 0x138c0a48c7f1212 0x20ba670c5a319bf 0xad44174ce38ae6) (w 0x339e2f4860099cb 0x33a66738a9f19ad 0x33a4187830d1199 0xc040698c48919b)) (q (w 0x88c164863905be 0xce451980ad014e 0x1da432e86c90c0e 0x33a664b876111e2) (w 0x29c1af820119c9 0xcfc3e28cb499cb 0x33a442385db0656 0x18ec46185eb1162))) (q (q (w 0x335c45f88cd1136 0x33a44238ce510ca 0x1da43b086dd11e2 0x21942f588b1192e) (w 0x226c31d88c30c0e 0x1f1645f8cd7119a 0x16242b182171465 0x1b2466d8cb58b16)) (q (w 0x230c30380a70eb6 0x2b7c42383390c76 0x22fc466889b0f8a 0x298c12d489b99ae) (w 0x1f1456f889b114e 0x16245fc8cda8f8b 0x804671489b8b16 0x16245fc88b11136)))) (q (q (q (w 0x81c2c348cd8b16 0x8744538847105e 0x1b24182856b19d2 0x22340a488fb0ed2) (w 0x18042f585ed1162 0x219467388c30c0e 0x1e963e287a5117e 0x211c19c82c91445)) (q (w 0x229c2c381f3119a 0x336a3e2c8bf1136 0x9863d2830b04c2 0x32d444dcce91161) (w 0xce4053875b0d92 0x17e44328261108e 0x1f1446186070f4a 0x3352130ccd7117e))) (q (q (w 0x226a466c7a50616 0x211c12d823f0ac6 0x9844538587119a 0x1e942fc87c51186) (w 0x162c2c48cd7117e 0x10b4225423f90ca 0x9865cd836684b7 0x161e1b286051861)) (q (w 0x1dba2c4cb8d06cd 0x233c483858b9212 0x7e416e46058292 0x1e9658480a68edf) (w 0x32b23e2cb0b192d 0x4ec0b3489b89c6 0x806100882e917f 0x1bba417c4a71711)))))))))) (q (q (w 0x14ba461c4ed09e6 0x86c53f48cd884e 0x128c53e4b09952a 0x194a585c5190a3a) (w 0x23da5c4c13d028e 0xac41af4b8d8c0e 0xdec4dd4b9b867a 0x1340258cb69863)) (q (w 0x193434e4cad8292 0x1a762d18c3e8c9b 0x2a2a326c64d0449 0x85c1824cb7885a) (w 0x15dc2be820099ab 0x100c23f1176 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,990910129817165977),(5,170430141210649),(6,207993875794555023565875363844),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(29,108313439240333),(39,572010483016966175),(42,1121527164602957921),(47,6494006103054195196039),(73,1013431976714674336),(79,102266997989525),(82,47522051017481405818504279895360806916),(83,1711436586065633340),(86,208915598884909),(90,8634107674520225783943),(91,671102870770851908),(100,69827377963102),(115,1108007568553951367),(117,1585320401323089951),(124,1261023840260128773),(156,119996218156275477900419097),(174,14362542231),(175,3449191),(196,2150128559605231334346751075393563),(202,544983389372465174),(204,2302073),(205,122608030015634),(209,86441664509200145917911062),(215,4026941462),(216,85838345315539249942134796),(217,1387155418031472669),(218,120410818699412),(219,8449559153044570308740),(241,15089819494550180372486),(242,193520556744781),(243,5436399685),(244,12544348973408069525524),(253,11363649242107861958661),(254,10773348923201055662084),(255,75264709141078651300274302),(256,1925301),(263,810742502202318980),(264,564565040962489157164750667929),(265,1026919682362613892),(266,1026919682631049348),(274,10847144907794660253702),(279,95668787273862),(280,126455515504774),(283,1720444884764966934),(284,125908847091925),(286,1108007568822427783),(287,2040043),(288,101716705206406),(297,1806001728584532012),(301,1531274456680013892),(304,436900847075950640),(306,207263780880409),(321,8744747577974843482260),(325,114856402431532421088256060),(326,1720444882952527919),(327,15906472125),(329,15680227885003563122702),(332,139654017433777),(333,12685050012),(336,77380661420849021262217422),(342,1819512527466668073),(343,1108007568822427798),(347,684626311486185496),(353,11879645328),(354,130857387475110),(364,139654822838458),(371,34714098371530974360876913147404806476809793323014),(382,32988704587798),(397,170428396429350),(398,544759511306622050728527675525),(399,15385134029617613914138),(400,125908847075476),(401,127008022667411),(402,15772459221),(403,17114800353),(420,307041168527758110209454997532),(423,103915929829531),(424,1720444885033295959),(426,9187532518028922773672),(427,9187532518029124100264),(428,2080959),(429,4686036000206823350301),(436,125908376821907),(440,224307217989731),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(447,1459221259950268420),(450,13758505093),(457,1026937276964839556),(461,262474119257666047147430658054),(469,999917328669024391),(470,1040455773166313607),(471,1035945575865442438),(480,1711436585126035509),(481,828750302635278471),(482,15053020595190753755202),(484,923326993851793540),(486,932334193106534532),(488,986377388634980484),(489,119860593524899),(493,14021056788617746849869),(496,140202431144134),(500,83573018247301),(504,1941645),(511,153934379556871),(515,1108003719927685270),(523,1585320401323008017),(545,981902380739747986),(560,1022438075987951764),(572,122060220711062),(575,1121518367436087431),(579,1531276106215890964),(580,126035018123768025208995866),(589,8523224517304988532871),(592,1585320401255964703),(608,1144037465621504206),(617,123160135106716),(619,207264452165712),(622,119688342092277903713206338),(639,2555846082063747991168796903096350),(651,29319919527918515213860884),(665,69825901346857),(668,1121518367436087446),(670,125908377272518),(686,1391681011582730300),(687,3449113),(690,1031423831812808851),(692,1026937276561793160),(707,391839557940879368),(708,270242367599181832),(709,1725066680080195606),(710,139654017630414),(718,15906668748),(719,15906472108),(723,2251609940426824538008949281472556),(726,314470321470415540720478142508),(727,828754151395762311),(731,21475172369),(732,139654017433774),(733,17181909207),(737,1445724206372978748),(745,129757741613093),(770,572025878461734937),(775,3137596),(776,120960574455955),(778,1148555905367113890),(779,9076816018191502762162),(780,12081062043),(791,9482775003198496850098),(794,135805055705252),(795,127006747459719),(796,170431214952489),(801,1751936540138848260),(802,15790975927630359339028),(803,1769950938648330244),(804,1715922041267961924),(805,26389956968468),(806,262474118076930293647676858374),(807,1823994134176776196),(808,12618969110135271899158),(809,1842008532686258180),(810,7748447747163028619411),(811,15385147558008749203476),(812,1396233538000699417),(813,14361501719),(814,3547445),(815,127007553347720),(816,176478126571600),(817,19948751844240868136501252),(818,3252489),(819,7933032305682778628231),(820,3481873),(821,3547409),(823,3252501),(825,8389042198),(828,118211795779732),(830,3514649),(831,3547417),(833,1400671166997897238),(834,3350811),(835,3416349),(836,1040457421158686853),(837,3514653),(838,3547421),(839,3383583),(841,3514655),(842,3547423),(844,1319612968828518444),(846,69827377963111),(847,3252519),(848,252559716987521837668862312452),(849,562996686222671901),(850,4686035992508430155807),(851,15237560077027937501210),(852,125359358738473),(853,7896165820435117408342),(854,23018831920),(855,1842030525603495980),(856,2555846082366163931527589801771038),(858,37783433282890147018801172),(859,1116958680835891208),(862,139652339040351),(863,12544348967910376710164),(865,3137847),(868,3547447),(869,14794766178158820032578),(870,14942340130748496445506),(871,1720444884026662943),(872,756685010740740136),(878,3547457),(879,3252549),(881,828750302635253896),(882,3318085),(883,218259904036963),(884,30830486412040401280090116),(885,1026900988382969956),(886,1878068121400131634),(887,14610298737421724516418),(888,1945622115810689074),(889,954843394345042004),(890,80273342496892),(892,12544348967910376710169),(893,4612100396326377136148),(894,562996688168853533),(896,1878069772278399068),(898,3449175),(899,391859901523345433),(901,1143994578694602878),(902,262463237744553761983627837444),(905,963850593599782998),(908,2213848007114865426452),(909,3394583760612538630164),(910,1035908187637710950),(912,684627416702812184),(913,1008886589873487968),(914,3481957),(915,10469482549),(916,3481959),(917,959367887847751827),(918,810728206269186100),(919,3481969),(920,657604719426961424),(922,1860053722890649650),(923,114362364010649),(924,828755250437603476),(925,391842307860848669),(926,125908377272456),(929,563017031751532604),(930,136354877866025),(933,1117012568181407864),(934,11843372695856515293204),(935,562996686222655517),(937,139652338819167),(938,170430141186079),(939,9127469125),(942,3137857),(943,23018749974),(951,11363649245956354228265),(954,1144037465621381325),(955,9408893443614701092999),(966,1031445275242807444),(970,1116968032187777040),(971,828761847977156741),(978,563017030409093168),(983,8449437547607555735699),(986,828755250907390102),(987,1035926878865449012),(994,572025879065493552),(998,1108012517094137991),(1003,80273342496798),(1013,130305886814344),(1015,544968543817842724),(1017,810740302977540228),(1018,1261055730124234777),(1019,125356406153268),(1020,1031448573240705160),(1022,1031448573509214404),(1024,761196308224721044),(1026,1153045214430617760),(1028,1945624866401779772),(1030,13154451527),(1031,139653278580857),(1032,4612122914324513988628),(1034,9445881507354093740192),(1036,118211795386501),(1040,15301836921),(1047,1531292598890307652),(1052,125358553636948),(1064,98966516506685),(1066,7859263343234412232836),(1068,391846156487090196),(1069,1860038328989302806),(1070,2629753),(1072,991292),(1073,981901280825409620),(1076,1116972980930379896),(1077,8523395679379461947524),(1078,8389599261),(1080,21475270685),(1101,12618144956902162350105),(1119,153933305774099),(1121,119688342092276803664707650),(1125,2892057),(1126,1013431976714305681),(1127,210015244755038),(1128,1540282755446382614),(1129,6383316631413488566420),(1130,1878069770868924493),(1131,572023678968258585),(1132,136347495112727),(1133,1265563178176659478),(1134,1148548762367180998),(1135,4575229427277277372424),(1136,12618009843414641926169),(1137,1387155418501259289),(1138,1148536116574019782),(1139,3383639),(1140,3383607),(1141,20892398829588),(1142,46732801155094),(1143,127008023158934),(1144,3416445),(1145,1715924790651093072),(1146,4612235516962065334364),(1147,1720444884832018526),(1148,153937466564628),(1149,210015244730471),(1150,1153061708313116883),(1151,9408852908469007302810),(1152,3468379745756301697044),(1153,20804755478),(1154,227057674731542),(1155,188574767759382),(1156,1540282755446104086),(1157,68176231260247),(1158,20804182038),(1159,170430141210655),(1160,1013406683718885509),(1161,1148539965200285846),(1162,3383679),(1163,3137917),(1164,4686035996358398615581),(1165,4686035992510107738141),(1166,1148544913941799047),(1167,69824827531295),(1168,123709488226454),(1169,117112082432133),(1170,117112082702469),(1171,11363464594523139842073),(1172,136905707921577),(1173,3137657),(1174,990909030104211609),(1175,140754199945369),(1176,140754199847065),(1177,3121473),(1178,12950091770787864870978),(1179,3579091739247999860758),(1180,4686036005155297280092),(1181,833250051756556328),(1182,140204444491960),(1183,3121461),(1184,140754199945385),(1185,2548021),(1186,3416405),(1187,1589821251701587988),(1188,1108012517094514854),(1189,3514721),(1190,2892097),(1191,2629941),(1192,20737130544),(1193,1724931989905834064),(1194,1873550777609060432),(1195,127008023134358),(1196,37782326446705681365180436),(1197,115465033918161135642271766),(1198,123709354033357),(1199,4686036004055785652309),(1200,1148541614467235975),(1201,1585328098240086065),(1202,2629943),(1203,3355836454),(1204,270245117921886228),(1205,6825997952935096811548),(1206,689132662241525788),(1207,1112492474403037332),(1208,120960574922900),(1209,1387155418031357977),(1210,136905774579798),(1211,6198795141428650868776),(1212,47831977345055),(1213,689132664926142516),(1214,9371635122109512581172),(1215,2891897),(1216,262470492037476332793191841836),(1217,1153058408234393753),(1218,846777897163399315),(1219,959370087072440467),(1220,12544348966810663755796),(1221,968383332164452484),(1222,16711868600),(1223,3088693),(1224,2531449),(1225,66524010545172),(1226,120960709206164),(1227,3221536790),(1228,6510329873),(1229,13758939272),(1230,3416373),(1231,3579091736498750930966),(1232,114362498228377),(1233,9224493560170953719986),(1234,8707894651362471149736),(1235,4686036005155297280085),(1236,990909029164490899),(1237,117111746961555),(1238,125354527105048),(1239,3137584),(1240,3514709),(1241,1153058410314768553),(1242,101166412488840),(1243,210015244501051),(1244,175928101806101),(1245,544983389372448788),(1246,8120664112),(1247,210015244525659),(1248,15384967400829514850324),(1249,1819512527466643500),(1250,1121523316177813670),(1251,9224371956933029240979),(1252,69827377815600),(1253,14094852773211955453974),(1254,2547772),(1255,9076811512392852299974),(1256,37783433305389451108917273),(1257,3088727),(1258,1391681012522254396),(1259,1031448573777313925),(1260,2531388),(1261,32988906012692),(1262,4026966036),(1263,14020097521897922011165),(1264,3557007380),(1265,3557007385),(1266,127008694296791),(1267,9076816019291618558130),(1268,117111746961556),(1269,125354526449688),(1270,1108003719121903763),(1271,270245118056202260),(1272,720660063086346385),(1273,21475328041),(1274,13960249353),(1275,9150292209824074612856),(1276,15385147560759206117436),(1277,238047623110681),(1278,4686036011753105244220),(1279,3121463),(1280,4686035995257209241638),(1281,9187433413538822389784),(1282,3375164),(1283,4026941478),(1284,3121212),(1285,7674552683927042113669),(1286,21475328017),(1287,828750302903738501),(1288,75264266378685733825486984),(1289,981897982155882520),(1290,125909249728676),(1291,684600476050317336),(1292,127008023093384),(1293,175930249445405),(1294,3137879),(1295,572024229193990182),(1296,262468981064678267941168398340),(1297,32988906012708),(1298,1053968222054351044),(1299,1067465274222256264),(1300,1878069772278267964),(1301,4612235510914550038588),(1302,169328817643556),(1303,262473514794756239832709087236),(1304,423365854844108822),(1305,20804182054),(1306,572024229395677276),(1307,572024229395562527),(1308,139654017376430),(1309,1540278906014556182),(1310,176473294159880),(1311,3514711),(1312,9482774998799712166054),(1313,226505905651804),(1314,20737073190),(1315,27917778992),(1316,3579091739247999762454),(1317,3579091739247999860806),(1318,1711437685778645084),(1319,17181909223),(1320,4612172460519632535612),(1321,53332622934076),(1322,959366236768223379),(1323,1053966022494265479),(1324,1387177408264028180),(1325,1540282755446382662),(1326,68727664812061),(1327,68723033915428),(1328,8389042196),(1329,136905707823257),(1330,1711436586065690677),(1331,1400671166997774358),(1332,2621481),(1333,68727664902204),(1334,563017030878797872),(1335,11208204341),(1336,1711436586065633372),(1337,227055460081689),(1338,69827377520693),(1339,193520556818449),(1340,810733700538114069),(1341,567044848352715553701045698645),(1342,15053020599039849799746),(1343,1787965337157812228),(1344,563000536660877337),(1345,810717758425391156),(1346,270242367599198216),(1347,124809670992077),(1348,139649252048997),(1349,15385147574503101579341),(1350,2621617),(1351,1531305793096949828),(1352,563003285439946777),(1353,66497856833789775383339156),(1354,1783483730447679532),(1355,8633927506343123763357),(1356,8389361709),(1357,1711436584052219964),(1358,15385147558010427047996),(1359,17249058913),(1360,8321703959),(1361,2531609),(1362,15385147558008279416877),(1363,11363577184513824161817),(1364,46732801204249),(1365,170430141087775),(1366,210015244501043),(1367,66497856775238581375606917),(1368,2302000),(1369,170426852696089),(1370,69827377668125),(1371,2793753),(1372,12544222866021097381908),(1373,69827377725500),(1374,563017030878797865),(1375,1261076071223336980),(1376,391858252255797268),(1377,1720444885033213983),(1378,1585320401457291293),(1379,1697904893777821703),(1380,9445746396066401747101),(1381,136904701288617),(1382,15385147554160458506269),(1383,9150242661430939549736),(1384,30225949706249592599789572),(1385,828750302635278469),(1386,828755250907390100),(1387,1121489226686472340),(1388,1540298698834763846),(1389,125909249663140),(1390,16711999672),(1391,136905707921561),(1392,1108012517093335079),(1393,572025877991956511),(1394,1035945576267300947),(1395,1108012517093875847),(1396,959382182505652377),(1397,1022420481855627428),(1398,127008962543780),(1399,8449491592453157060756),(1400,968391031027835033),(1401,1013430327111630998),(1402,1148541614467629206),(1403,127008962699430),(1404,14020088513048594579485),(1405,8449437547608159715461),(1406,176480139984990),(1407,572013783833608233),(1408,127007552766087),(1409,1148541614467727510),(1410,14362534021),(1411,4612140935322240942140),(1412,2150098843603384418182525842767876),(1413,123323420671528301392281666),(1414,1711437685778513980),(1415,1261055726097432584),(1416,1108016365720871110),(1417,563005484933021744),(1418,210015244755054),(1419,991280),(1420,126454307012669),(1421,3547177),(1422,572025877991653407),(1423,3394583752915957235732),(1424,77078171589914098054824056),(1425,118211795656837),(1426,20803928083),(1427,20803952659),(1428,16644866089),(1429,1585336894333083733),(1430,15771082805),(1431,414377897042845716),(1432,1116962534630105183),(1433,563017030140936221),(1434,936862535100989575),(1435,990909030104211613),(1436,140202162667727),(1437,1720545490481061935),(1438,1144034165945630846),(1439,1026940575633997924),(1440,12617996332616565071891),(1441,77380661402830224773333190),(1442,170427658002457),(1443,2547999),(1444,194072325898262),(1445,1585335794821406800),(1446,25502244924),(1447,1711437685778587708),(1448,10331167590307451838486),(1449,208915598762076),(1450,130857387729111),(1451,208915598639163),(1452,1261083213888143380),(1453,127008492937426),(1454,32987026735124),(1455,170427591024662),(1456,1711543788650594349),(1457,122408425186410819356295234),(1458,66522131365896),(1459,10551960975468025602070),(1460,1261030437329993745),(1461,2621629),(1462,990910129817165981),(1463,108312969494662),(1464,21475860539),(1465,954862087519248519),(1466,950360688592978068),(1467,1026937276494618756),(1468,8117535783463230546077),(1469,210015244632123),(1470,8265123246852728389780),(1471,70730204196258027511496836),(1472,32988905996310),(1473,981902380337037398),(1474,69827176415292),(1475,3547196),(1476,15089828501747556081668),(1477,7859209291242790887558),(1478,1720444885033345118),(1479,69826371108912),(1480,125908376780947),(1481,176480139853846),(1482,69825296990230),(1483,127008492937429),(1484,127008023117960),(1485,21475860525),(1486,1400633229484130312),(1487,176473696837640),(1488,1711436585126035547),(1489,1585335794821480533),(1490,1585335794821480477),(1491,15301156894),(1492,69827377766429),(1493,8254881814),(1494,66498779337645340180627590),(1495,123323420585954960334340162),(1496,9150148076490566377497),(1497,3791296842547965798877896812522907600360095748),(1498,114362498031751),(1499,170430141087763),(1500,1026937276561686660),(1501,9076838540037124849798),(1502,1008919579517386888),(1503,122609439654024),(1504,15436906723),(1505,13960265861),(1506,1026937277233332422),(1507,56628070391830),(1508,959382182505652371),(1509,1711471770639106140),(1510,3579091739247865643028),(1511,936857587298787463),(1512,125908511531156),(1513,125908377297060),(1514,1720444885033402462),(1515,1035945568818085929),(1516,8412530502476195242009),(1517,139654017458350),(1518,26296571781038489540403204),(1519,12544348966810663755801),(1520,66526963810396),(1521,66526963794000),(1522,114907086069852),(1523,6789217058628868120709),(1524,1288081172555046926),(1525,170431214927919),(1526,1585320400517718047),(1527,1711498158918041660),(1528,170982581944430),(1529,3407993),(1530,2793593),(1531,7932928713543084351635),(1532,1148554810150936802),(1533,1013427027905642644),(1534,959375034069352613),(1535,1153045214564835488),(1536,423365854844108825),(1537,1724947384947744828),(1538,122060220457095),(1539,756658069953642525),(1540,125355600846888),(1541,1724948484660625468),(1542,4612122919274464043068),(1543,122060220211335),(1544,6789122481387425898629),(1545,7342560826347343609896),(1546,7785255666367503343748),(1547,3579082729299630088214),(1548,210015244574814),(1549,7932928701997742358663),(1550,828750302635262087),(1551,37782510954696409709248534),(1552,12617982821817683009561),(1553,2576128491667288936085707345477676),(1554,68915560935102388437680260),(1555,6198813158030546354216),(1556,1585320400987488287),(1557,129757876101284),(1558,129757876101316),(1559,1108003720128938134),(1560,887275652884635668),(1561,7859128219301800099880),(1562,1121527164602982497),(1563,127008023118020),(1564,120960709206212),(1565,125908847075538),(1566,563003285842878486),(1567,69827377963118),(1568,936857587298803845),(1569,193520556818509),(1570,1540278906820018201),(1571,117111277027461),(1572,51177306242105847302383458256748167174),(1573,20605184100368234344513846969725632540),(1574,136905774579814),(1575,3088695),(1576,2547833),(1577,1008926177124515936),(1578,8120606742),(1579,9224480049372071608498),(1580,262470492037476332790507159556),(1581,11363649242107862130708),(1582,136903627448473),(1583,169328817643540),(1584,120960574963845),(1585,995408230879887496),(1586,572025877857533981),(1587,544986138151632964),(1588,959382183109771397),(1589,85222352937094),(1590,8191322730618124664967),(1591,7268863942938726662278),(1592,1108003719927357575),(1593,1261037034668236822),(1594,2809904),(1595,119687567288493311217205314),(1596,12544222866020157857817),(1597,127008023019656),(1598,120960574496901),(1599,1544804497686716438),(1600,990909029970133125),(1601,22951944259),(1602,12987079838376353505309),(1603,12618144951404268347417),(1604,1108016365720846471),(1605,436899747228958751),(1606,3375225),(1607,47832782774297),(1608,140203236540623),(1609,120960574529669),(1610,1396172512085401625),(1611,210015244755047),(1612,8449455562006065258644),(1613,21475860533),(1614,2535571103424878000936832075251758),(1615,7859141737248850182297),(1616,130857387212871),(1617,125908377288852),(1618,586852797963294854826985586820),(1619,1860038328989302809),(1620,127008962683044),(1621,129757741752484),(1622,12618969110132251762695),(1623,129757741858853),(1624,17181958393),(1625,4685909895569301823513),(1626,1396251140187545653),(1627,15385147574503235821645),(1628,170427859329049),(1629,117112082899092),(1630,1144045710280605832),(1631,1540282755446358035),(1632,95668787273879),(1633,7342691439533838475398),(1634,572010484828864537),(1635,12684566576),(1636,492749102924242514252317917318),(1637,2150170653798360943369593620054020),(1638,1035945575865442455),(1639,6789217063577542926469),(1640,114362498097297),(1641,1112492474403037348),(1642,20805115926),(1644,1711437685778645052),(1646,7859159753297432559769),(1647,572017632325853209),(1648,572013784035155993),(1651,17114800312),(1652,572025879065542709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x335e11f857d1175 0x336e11f85711175 0xd7c624826905b9 0x19741808b2d029a) (w 0x1d2456386dd0d92 0xc9443e842d0bee 0xb244328577114e 0x8fc45d8201108e)) (q (w 0x314465a432599ae 0x22c4192888d0be6 0x211c11f88bb19b6 0xfe44c042018402) (w 0x54c4848754847f 0x12c420b432589ca 0xd7c11a8a3287f3 0x85610a824a846b))) (q (q (w 0x105e036814702d1 0x12fa423c33f15f1 0x5aa25fc6cb0e1e 0x1d0a365c14700da) (w 0x2b42387c4a70c12 0xa451748658052 0x121c237816907f6 0x113422783dd11a2)) (q (w 0x1564182487d885a 0x1ba438884fd046e 0x5aa27ec3fb0c8e 0x16145324559809a) (w 0x40c3e946478afe 0x223603d86f48e23 0x160e2c285830e69 0x229e5a683391179)))) (q (q (q (w 0x22c625b84a70ddd 0x113422783dd15a1 0x2cb62e6861a9177 0x1a6a01cc0390fe5) (w 0x13dc3e9469b8dca 0x5360a68b248dcb 0x99a3f9c2b5162d 0x80450842678402)) (q (w 0x2a5e1008a969423 0x52512c2011449 0x80400d40158402 0x7e100801e8037) (w 0x2dfa3bbc2010eed 0x80405a4b258402 0xd561008354816b 0x295a1abc20106ad))) (q (q (w 0x2d4c45e42018402 0x2dfe00a872c94af 0x1bd2358c3fb0d61 0x80400a8c51803e) (w 0x2cf265ac4210836 0x1c7266bc4210836 0x336e00a801f0036 0x2bba671c2c9158d)) (q (w 0x6c5bf4aef840e 0x7ac17a4ce5803e 0x2f2c17b4ceb83de 0x15342a885e30b1e) (w 0x5400f86d09797 0x1c46388878a99db 0x3142677c5cd05b9 0x270a628c0150036))))) (q (q (q (q (w 0x1ec2678c32d066a 0x76456a4cf3867e 0x33be677861e99eb 0x1e4a67bc7550fd1) (w 0x29e653c8789020e 0x203609b880d08dd 0x2b5267bc2c919ed 0x81c5764cf98612)) (q (w 0x33f60a987d299f7 0x1c4267fc14302cd 0x252c5d14d0185b6 0x6c0104d038e8e) (w 0xee2682c015003e 0x18242444d0787ce 0x22ee01888ba8913 0x1db60ec81dd0ed9))) (q (q (w 0x2c5a676c01b19d9 0x19fc47c4d098556 0x13dc3e84d0b8e92 0x3cc08086529a1b) (w 0x34462d586269a1f 0xd7a085c0010215 0x7f2689c6270b7e 0x2454313426f84de)) (q (w 0x345e08f8cf49a2b 0x34663e380fd0f4d 0x10e2a883f10085 0x251a68dc4e50fc9) (w 0x251e2168c85095e 0x1d2a642c4c50e95 0x23e268ec41f084a 0x2ade216844f156e)))) (q (q (q (w 0x234268fcc170fc9 0x21f2690c4e318fe 0x1b1c4a2867d147e 0x54c3f2487d8d82) (w 0x12b42168d1e9a47 0xae45894d1f9a46 0x152c1f5859e9a47 0x2a5c17c4d258a9a)) (q (w 0xe4c1df4d27823e 0x34a65dc83c70802 0x158a399c6dd0e65 0x1ba2695c6270b42) (w 0x3f455b4d2d80a6 0x34be03e849a956f 0x267a698ccad02d5 0x267e2708413072e))) (q (q (w 0x3482699c4ad0e35 0xe0c1474d218292 0x334c2a68d358a96 0x34de10386010bae) (w 0xdca64ec5931939 0x1ebe6758aef0f5e 0x2bbe26284cd003d 0x5a2675c2910c4d)) (q (w 0x247c3f24d39995a 0x34f602983049a77 0x34fe0b48029089d 0x2f2a558cab102d5) (w 0xd925e5c44b06f6 0x13346424d418556 0x140c284874a990b 0x351648f87e69a87)))))) (q (q (q (q (q (w 0xeec1df8401075d 0x351e2d082c4875f 0x1f2a2dfc5bf14c9 0x3b40838ad703b2) (w 0x8241c585509a93 0x3536210874a9a97 0x2b726a7c90905bd 0xdc43784d51861e)) (q (w 0xc44e041e383c6 0xdc62eb854c8063 0x34b26a9c2090716 0x11bc468830307f6) (w 0x41c4a34d2d885a 0x242c48087e6928f 0x8c614a82309203 0xc0a485c251049a))) (q (q (w 0x24fc1e04d55842e 0x12dc25389809aaf 0x356e20c851e9ab3 0x3576586891706a1) (w 0x1e2a2c4c2b90b11 0x240444f4d5f90b2 0x7ac0f682489203 0x3586498879e8493)) (q (w 0x358e1cc839718b1 0x231a6a3c3951a8d 0x1a0c3aa4d3b9a76 0xae41b2468389ca) (w 0x1a0e0a986829acb 0xaee15e82bb04cd 0x7f215ec75f11a1 0xae45c046998d32)))) (q (q (q (w 0x270445d82e28ebf 0x1fd245dc99d128a 0x359e16481b31546 0x1e82476c14911d9) (w 0x13dc15e4d699262 0x153215ec2c902a6 0x159a6b5c38b041a 0x15f46044d6d80c6)) (q (w 0x35be2be87b09813 0x1fb26b8c57d1069 0x15dc44a4d738afa 0x26d604789b49aeb) (w 0x35de420857b1039 0x20726bcc57d0f21 0x15f44154d7b8afa 0x1a261c586889afb))) (q (q (w 0x5242fb89d311a1 0x25cc13788e293a7 0x35fe68585f684df 0x1f926c0c5711145) (w 0x15bc44b4d83809e 0x2ab63ae8aac9b0b 0x152a6c3ca0706c2 0x351a13ac9a504ea)) (q (w 0x33fc3e84d47842e 0x362e2b988969b13 0x22da6c6c5731145 0x15e43df4d8f8ae6) (w 0x364e2bc8d8c9b23 0x1f426cac4e50fa1 0x15ac4154d9790b2 0x31c14b82be9b33))))) (q (q (q (q (w 0x10b45e64d9b819e 0x36762b98c4c979b 0x28ca6cfc5730f41 0xd42a64da18d86) (w 0x15e44204da3806e 0x369e658884c9b4b 0x210a6d4cc8b0fa5 0xb240d94dab8ae6)) (q (w 0x33c61558cf09b5b 0x169a6d7ca730ce9 0x47455745a58b4a 0x5e401e854c8b4f) (w 0x276a557c0850716 0x36c61af8aad955a 0x3a607484990885 0x333a221c2c913dd))) (q (q (w 0xc2468b44998612 0x333e0ee88cc93df 0x28823dac30f0f69 0x10cc610436f86de) (w 0x2b461b58ad09443 0x1ba2610c309193d 0xdb443246e986da 0x256625d895890cb)) (q (w 0xe6a1b5c36b145d 0x15fc64e439b86da 0x32761b68d62945f 0x20322d2c5810b49) (w 0xdbc5d9480d82e6 0x320e6418d2c9767 0x219227ec36d09f9 0xc2c69b4865809a)))) (q (q (q (w 0x2b361a28acc993f 0x2b7268bc143182d 0x52438d4d2d861a 0x358e2b788ac9a6f) (w 0x20d26d9cc8b0fd1 0x1f7a6dac8b70ae6 0x15ac45b491f923e 0x36e655487dc9b6f)) (q (w 0x1eaa15ec2bd0f15 0x13dc60c4dbb864e 0x110a6dec90f0d86 0x1ec1de4dbf866e) (w 0x108420d80149b83 0x37162848bfe9b87 0x2712556caad06c1 0x2ac2116c3a7045a))) (q (q (w 0x10b460b407380e6 0x10643308d649563 0x54c63a89088cc3 0x2fe2341c68309ca) (w 0x1ec260bc53b0b62 0x1f0263ac79101fa 0x37264218dc7820e 0x23a4473855f1a61)) (q (w 0x2dfa698c6d30dae 0x14242818777003e 0xac415586ae8a13 0x2dfe2be87d08eef) (w 0x1f7a6e5c57d1059 0xe9c1ba48d791ae 0x22b42b688b69b9b 0x21042b688429b9f))))))) (q (q (q (q (q (q (w 0x138465686e89ba3 0x274c0a48c4502d6 0x1b2421680f30202 0x1cfc47387490cfe) (w 0x15b45684dd38bee 0x147c0268dd307ae 0x3cc0a48c4502d6 0x1cfc47387490cfe)) (q (w 0x112c01787471296 0x17dc3a08945089a 0x15b43d04dd3885a 0x541bc4dd58f3e) (w 0x36026ebc01b003e 0x35fc4d64d818aee 0x37662bb87be9aff 0x210a6edc5770fbd))) (q (q (w 0x15c444b4ddd8ae2 0x37863aa87dc9bbf 0x4dc4864de38592 0x360e19b8d829bcb) (w 0x1e2a46dc8db02cd 0x232c0b34de79852 0x275c01e84629bd3 0x33c41b24deb8722)) (q (w 0xfec3744cf186c2 0x85612a82149bdb 0x8244eb4def8532 0xcec4e14df18a76) (w 0x3284132432f865e 0x245411b85f70b42 0x5244748cd50292 0xcee21383be846f)))) (q (q (q (w 0x256a650c2371919 0x216e44d885b1a8e 0x2a44dc1190e59 0x256e47c867511d2) (w 0x524473891510b5 0x1d543c5485b89c6 0x116a6f9c2c91a8f 0xae44de4df58876)) (q (w 0x37e615a87d09bef 0xf4c00d801f06e5 0x1ba26fdc391071a 0x19ac38f4dfd809a) (w 0x138c521466b817e 0x10e41e983749487 0xe9c1c483810876 0xef41df845d073e))) (q (q (w 0x2b9c0f683769bff 0xecc2f0843b0ace 0x37fc22e8463006e 0xc443004dff8bd6) (w 0x380e36189ca9c03 0x37f2702c9c7003d 0x37f6236846f09c2 0x432219c43308d9)) (q (w 0x43600286430cda 0x1dc2336c435197d 0x323265fc2b50572 0xcdc0d74e07920a) (w 0x101400d4e098592 0x25443b743e387c6 0x17642ed821092a3 0x7ee08281fa8423))))) (q (q (q (q (w 0x317a705c43908b5 0x1c62551c1671546 0x1c66164814901f6 0x19d44ce88e71a9d) (w 0x1d526a7c1670cee 0x299e164815314ce 0xc9647488e70649 0x35616880d51801)) (q (w 0x3782600cd550acd 0x378a6aac7490d92 0x2a8a6f0c7490d92 0x3640984aa38292) (w 0x3836210852c9bc7 0xdda39dc2b50e75 0x36bc67f4e0f87a6 0x36be197836099ff))) (q (q (w 0xd92259c4b30a3d 0x272a153cdaf054e 0x162e0a989070b16 0xc944e5c71501d5) (w 0x19b6336810c9b5f 0x12ca708c3250fa1 0x1c45c444b3882a 0x3e603880f89713)) (q (w 0x33b2709c0eb0fbd 0x146270ac423083a 0x29f270bc4db094a 0x129628e8519094a) (w 0x1b341b08d41065d 0x1cde1c38736865f 0x300270cc04b14fd 0x197a234c39508d2)))) (q (q (q (w 0x12cc1974c01883a 0x31ce0a48c729c37 0x387607f80f10ca5 0x387e39f83250f15) (w 0x135a710ce171c35 0xeea26bc5f70822 0x23c1b483871b9a 0x15b43ef4dcd9be2)) (q (w 0x32a40f58dcc9c47 0x38962b887a09b9b 0xdda713c5710f81 0x7c450a4e29802a) (w 0x21c43d84e2b83d6 0x1741da4e2d903a 0x15c46be4e2f877e 0x13dc0a989049afb))) (q (q (w 0x38ce09787209c63 0x38d60a3839908e1 0x23325a0c4351681 0x2f4c61d48cd83b6) (w 0x17842ec87cc97a7 0x37866f085f68f9b 0x288a71bc0d30219 0x193c1534e39866e)) (q (w 0x38ee19b8950854f 0x162a71ec5a1171d 0x141c23b458b89ee 0x390619c8a6a9c7f) (w 0x16142bf8abd1179 0x390e2568742957b 0x1f24448873b0fcd 0x28bc30e473b9066)))))) (q (q (q (q (q (w 0x85c17f8e45859e 0x1684420853b0ac6 0x29c27c84f11086 0x233c47d86271a22) (w 0x391e31d884d0c0e 0x29f4724c4e90a35 0xbfc10c86af145e 0x2d5c54c85cd0c12)) (q (w 0x1b4c4748a5d0c42 0x1b6c4a586d511e2 0x392e25a833f06c2 0x24544788e47107e) (w 0xd8436986d511d2 0x20743e9833f108a 0x17e400287b31096 0x2c22723c30d061e))) (q (q (w 0x1a9c17f8b098432 0x23a4002861f0342 0x7dc0fa88f10da6 0xb2416f80f505ba) (w 0xad41af86d5133a 0x182c5848a329c9b 0x1407a8e4d1c9f 0x7d416f86d311d2)) (q (w 0x267416482dd03ee 0x393615a835f0daa 0x181c728c58f14c9 0x18ec29d87cb0a96) (w 0x39343de87bf0f82 0x254416e8b4d03e6 0x1b54478899d0592 0xd7c36988e90c72)))) (q (q (q (w 0x391c3f38727056a 0x158c26c8e3c9c9b 0x28cc09b82170a72 0x18ec44088c9121a) (w 0x22d4448853b0366 0x17e445587c9113e 0x243c36a899d0592 0x1c9c1af86d311d2)) (q (w 0x52c27c82e68bf3 0x181c48688cf029e 0xa4c54a4e538592 0xb9c35383fd1612) (w 0xb740fb8a7f03ea 0x53c0e681cb0592 0x7d40fb814b1c9e 0x72e47482c905ba))) (q (q (w 0x1bbc45884a90219 0x270a149c00514fe 0x2ae05581c90d4e 0x7263de863b0f95) (w 0xa4c05581a103a5 0x299430f85930396 0x53c0a5864f1c9e 0x23a434786d9000a)) (q (w 0x7d416f88f10da6 0x267416482dd03ee 0x2ae15a835f0daa 0x393c5848187063d) (w 0x72405580f5060a 0x2d340fa81f71ca6 0x39342fc82dd05be 0x24544ce88f10c72))))) (q (q (q (q (w 0x254436986d511d2 0x58c00282b506be 0x2ae72382c90e4e 0x24543ad85bf0c4d) (w 0xb7c22186b30cba 0x32ba0c3c6070592 0x163c4148a230a76 0x6863038a65014e)) (q (w 0x34440e4c0510d41 0x1b2448a890d1466 0x4140d0875b0ea2 0x33a4415818701ea) (w 0x209c31d88350c0e 0x1405588330f62 0x391c1648727061e 0x7cc2c78caa8157))) (q (q (w 0x267447882dd0c42 0xb2439383670daa 0x26543aa87ba8343 0x276c36980ed11d2) (w 0x127c25a87ad06c2 0xb434c41cb8592 0x297471c89db0c16 0xac4155882d0f62)) (q (w 0xc3c0e581a1056a 0x68629f82c90e4e 0x23a431c83571169 0x20cc39d83610da6) (w 0xc3c72387270342 0xad471d41a18156 0x20cc45587c903a7 0x15e472587de863f)))) (q (q (q (w 0x23c431045bf957a 0x38b441486d50b22 0x15e42df87be8bf3 0x68418f81cb0bf2) (w 0xc3c1648727061a 0x6860558e47000a 0x2af43a78e4b0fb1 0x2b3436a41cb856a)) (q (w 0x72e0e58e2d1046 0x23a44788e4f0c3d 0x1b4c36a80f70212 0xd8425689db1532) (w 0x72c3e1896b0f72 0xb24393830d0bea 0x2ac7238005061e 0x41c4ed41cb8342))) (q (q (w 0x6840e587c91102 0x68672382c90e4e 0x158c2b08067045d 0xc7e2eb8a248397) (w 0x221a2dfc7330b91 0x98c0cb45f98aee 0x109c0ef853084c7 0xb3445d46398a5a)) (q (w 0x7413142cd8ba2 0x1a661ce847684c7 0x9f62a5827d1349 0x2ffa34cc5050d31) (w 0x17c471f46a78a0a 0x11f4249850e8e67 0xa4229449388f2 0x1c7c33f810102da)))))))) (q (q (q (q (q (q (q (w 0x312239dc717128a 0x59a3aac5950b22 0x308a45dc16b004a 0x194a4a8c33d0662) (w 0x23a42af8b271176 0x2aaa4b5c6d30dae 0x11c0258be9168e 0x5ac5d1800d1557)) (q (w 0x19d438a80d51176 0x524272832519fe 0x5ac05c851c957b 0x52453986750e2a) (w 0x22ec70c816a8173 0x1b2433f8b27060a 0x13841e283f90e3e 0xaa454a86af0172))) (q (q (w 0xd841b2833d0662 0x316205cc149187a 0x22ec0b583f90096 0x252c593830509c2) (w 0x1b6c4748a730abe 0x30f405c86d30dae 0x2d5c54a40b98292 0x17ac58842a996c2)) (q (w 0x37ec264845a87f3 0x124014836e9623 0x59c0b68453089a 0x17dc6278b5e86df) (w 0x12c3864b47962e 0xc1445d816b059e 0x2c9c33f8b470602 0x2fa62fb87490d92)))) (q (q (q (w 0x11da495c92b1675 0x1e9259dc37506ee 0x2de401047a58c0e 0x127c25684b50de6) (w 0x2de619c804e8043 0x15425ffc33906bd 0xb7c0f985cd1ca2 0x1fba611c33905c6)) (q (w 0x7c42b347ef8672 0x17cc1d18c4f83da 0x142c6724c598ffe 0x7e452f4caf8a1a) (w 0x13141e94e198592 0x38e61c1859e9c5b 0x95c2bc8d25100d 0x1a82692c1f103d6))) (q (q (w 0x38ee02880d3005a 0x1b4271fc30f1369 0x204c71f8d259a4a 0x64009801d0f1e) (w 0x38b62668e2c9c7f 0x1cb227dc93509f5 0x92c18482a517fe 0x746b9808f136a)) (q (w 0x7b40f580190026 0x205c2fb87490dba 0x24e2668092926b 0x1e3e3c789351c7d) (w 0x2b6a49ac4310899 0x152c2cf81f103d6 0x26d60f881eb04ae 0x2e8256dc5710e39))))) (q (q (q (q (w 0x26d44034ba18946 0x26d64348577100f 0x35ce00c801d0026 0x934124808d0581) (w 0x9740f681eb04ae 0x92c04687308493 0x4c00e82a50572 0x1fb40f681eb0032)) (q (w 0x1ab423741eb856a 0x5241ca83390856 0x159c40b863f0c5e 0x17ac02a8a4f18b2) (w 0x38ac375856b1016 0x14440f881ed03de 0xc2c39681eb0f1e 0x4c00c8d730492))) (q (q (w 0x2aa43e741eb803a 0xc2c39681eb0ff6 0x64009801d0492 0x746928d730f1e) (w 0x118a0f5c0190026 0xc9c51c41ef8996 0x17ac4e285630493 0x158c124856684af)) (q (w 0x17ac12e81f103da 0x1c720f5c1eb1006 0x4c00e81eb0ad6 0x4c4da88070032) (w 0x2522009c019003a 0x132c5b640198be6 0x7b62f6847683d7 0x187a124c4270769)))) (q (q (q (w 0xdd4399425d894e 0x2cfa160c01306ee 0x12b408646ad944a 0x1fee09b86728f9f) (w 0x47c0eb81830381 0x1a5468284d103a2 0x1c7c195833f15e2 0x146452987d702b6)) (q (w 0x11dc23e84d9026e 0x1bd462980210be2 0xdcc01086610e62 0xb04629837706ea) (w 0xf241e883cd0dea 0x1fec23e40218026 0xdd4010872d0be2 0x8600986f506ee))) (q (q (w 0x1ab20c1c4a1175d 0x92439842c18aee 0x241436983650572 0x1c2c009837506e6) (w 0x11f409b850f0042 0xf34010837706ea 0x8626c801307a2 0x17b42f98adb10d1)) (q (w 0x11da010c0210493 0x4c1bb83750492 0x40432740218042 0xa7c2dc424981e6) (w 0x1baa356c5670ac2 0xdcc1bc8a250af2 0x116a3ebc0130792 0x201e009837706e6)))))) (q (q (q (q (q (w 0xed41dd808d0851 0xf241e6837506e6 0x25263eb86d10026 0x132c098808f0775) (w 0xdd41b9845f1292 0x1f5c36882db06ee 0x1622403c013100e 0x1c8439881030672)) (q (w 0xeec035808f011a 0x1b4440386f30dea 0x4c1ba83730fae 0x327c2b586ea8b13) (w 0x1cb41858add0e3a 0xb0443445898b12 0xf441b983790b12 0xb0600983c9079a))) (q (q (w 0x1c742c4c5eb1775 0x1b442be85730e96 0xdd41e883790582 0xb0600983c9079a) (w 0xa0c2a7827b1525 0x153e2e6874287a3 0x39a379c50501cd 0x1ff451247218a02)) (q (w 0x18723fec3b50faf 0xd1e3578a2f068e 0x117a156c2ad06c9 0x20c3894807824a) (w 0x2c006494980f2 0xb024dac005029a 0x80400f8a93802a 0x14d42818adb8842)))) (q (q (q (w 0x201631d8531100a 0x36d259fcca31ac5 0x130c2648b3d073e 0x188449989f2975f) (w 0x2f12692c33f1a0b 0x23c46774d63873e 0x12b44644cef933a 0x36d64b786009ae7)) (q (w 0x17643004e3f861a 0x3094020845f1c97 0xba671f82e9061a 0xc341748e4b1945) (w 0x2b54294863e85d3 0x24c430085d9125a 0x220c4be82e9061a 0x2b746db42e9909a))) (q (q (w 0x38824bec8ad0616 0x19f433f86db0e3e 0x25f24cfc99f02ce 0x25f6463884d040e) (w 0x32612c4b10a3d 0x3541ff88bb054e 0x29cc67f86d30cea 0x50443788c109ca)) (q (w 0x224c5e88bd8854f 0xba43d58883054e 0xa9e42682ef106a 0x12cc26d84e1065d) (w 0x19fc36d871f0a32 0xa9c3f442e98cfa 0x15cc56e88b6854f 0x25f41538835118e))))) (q (q (q (q (w 0x2cfc62642a7918e 0xed2437c8350bb2 0xc841c38527175e 0x21bc2fd8579115a) (w 0x1802437c83505de 0x228441a886f1b3a 0x231c426897d054e 0x10410942a79106)) (q (w 0x30ea020c4630642 0xf41098387036e 0xe1c0db40418082 0x297c46441b79946) (w 0x21be0f982c90427 0xf024bec2b517fd 0x15ac4564b3f8eb6 0xa9a6cec239175f))) (q (q (w 0x103423b42a790de 0x2eea437c5f30ac2 0x131c00a4d6d9ada 0xea44e74e21899e) (w 0xc2439c49cf8be6 0x36407081bc9c7f 0x2f2621d8bc89c9b 0x393e1d380770771)) (q (w 0xa9a728c3fb0735 0xb243f74e538afa 0x2134103880e8fdf 0x7cc15388c90fde) (w 0xc82153ce53106a 0x1d4c28c4e538996 0xc9439f4e559296 0xd3c0e34e578bee)))) (q (q (q (w 0x1404157434f837e 0x19744788c229cb3 0x201a611c7490e82 0x131c22e48078712) (w 0x328c2f0854c9cb7 0x4840f74e5d870e 0x10ec08d845c83df 0x31340ff83f89cbf)) (q (w 0x2141df41ff8a76 0xb2407d89da9cc3 0x233c1fe86269cc7 0x3d402889150526) (w 0x6bc25e86d3005a 0x2aec1b08a5f13b6 0x398c30382c9140e 0x234c1074a07867e))) (q (q (w 0x232449e889e91a7 0x399e2b588aa9ccb 0x22446decdbd0fcd 0x22d42888e65131a) (w 0xdc42a4e6595ba 0x7bc60e818108ba 0x22d201bc1d90996 0x14a44a041ef95ba)) (q (w 0x298c2ec845d15ae 0x1114732897b1096 0x25ee2b988b490ab 0x180442a88330bd6) (w 0x2ac60a18ab090ab 0xf6e25683db17c5 0x39961e383cf09a9 0x10a2734c08d0ee5))))))) (q (q (q (q (q (q (w 0xe7400a4e6b8806 0x39a41df4b25964a 0xf1c2028d629cd3 0x37726b1c5610d5a) (w 0x32a44214e6d972e 0x39be2bc85731082 0x17b4531815b0a71 0x2c92738c00f0022)) (q (w 0xf9473883bb0916 0x31841c48087077e 0x3392738c4370fe2 0x39ce245840307ca) (w 0xfbc2b58cab1081 0xe8c59282451086 0x122c73983b5077e 0x263421b87f108b6))) (q (q (w 0xae471e884c9957 0x90c3b98a41058a 0xe8c4c685bb011a 0xa6410a8bda9c7b) (w 0x3640108063058a 0x39cc672845d07c2 0xe8c71e83bd0806 0x21042b5884311de)) (q (w 0x136465583870702 0x15ac4204215886e 0x3644218bd11957 0x11fc29c8b3b172e) (w 0x30b271ec5ed0fe2 0x210c107838704fe 0x15e42b98e6f1082 0x85671e8215103a)))) (q (q (q (w 0x11c271ec6310c7d 0x5244738ca715c2 0x12d44b6845c95c3 0x2fea653c445093e) (w 0x302c4674bfb871a 0x15cc40e4c0b90a2 0x39be52788431262 0x175c4ae83871449)) (q (w 0x1b942394e758bb2 0x181c2aa86ed05f6 0x325c3b187050ec2 0xbee31d884d1096) (w 0x17241338287145d 0x4d415c81930406 0x1dcc241849d0a96 0x33945138ad50dc6))) (q (q (w 0x14ac293841b084e 0xef44cd84110a46 0xb3c2ad8395072e 0x20dc3f883070b9e) (w 0x33f43b2872f0b46 0x57c2b9881d011e 0x325c3b486c90ec6 0x155c17d41359096)) (q (w 0x39d441d842d026a 0x17642f6883d1aa6 0x24ec30085d50bae 0x21342fa8573103a) (w 0x272209ace6f0c76 0xf441a7415f856a 0xc7204dc09b071e 0x28920c9c3cb099a))))) (q (q (q (q (w 0x26a143c53b0716 0x26e29d8287099a 0xfac1f8828f1c99 0x3844698aed0a96) (w 0x5c4032809b0e5a 0x14ec6a885eb1ada 0x210c56e8e4703b2 0x2eea04dce6f026a)) (q (w 0x1ab2143cae70766 0xe9c0e583bd080a 0x5e4088872d045a 0x17ac31d8a25050e) (w 0x391c0ec853b1aa2 0x39bc09a884315ba 0x329461642878136 0x14ec6a882870706))) (q (q (w 0x5e2143c1351086 0x26c143811d1b46 0x14ec56e8e4703b2 0x26e73781351086) (w 0x21046a885791039 0x4740bc41358136 0x210c04d8caa850f 0x245c538409b826a)) (q (w 0x29aa09ac607119e 0x164442882fb9756 0x233c4288c02860f 0xacc58e431d8c0e) (w 0x5640ab872c871f 0xf462b58842872f 0xb122aac4c71c8d 0x29cc4e545c98b62)))) (q (q (q (w 0x22ec6b286628b9f 0x1e4c0a08b2702d6 0x17b441b881d14c6 0x1bb600781308dcb) (w 0x3392397c4bb1a49 0x17b421b895d0d32 0xb041958e4c8ecb 0x1f4369836107da)) (q (w 0x241418e83b51786 0x136429185251336 0x255c23b8ce5026e 0x358c2f085fb0d32) (w 0x17b4425884d0a7e 0xc764f287650746 0x2d5411482431979 0xc74420898d138a))) (q (q (w 0xc4456e431d8746 0xc7604d831d0ecb 0x2074421815f1095 0x234e2568bcc82bf) (w 0x2eca4e5c3a307a1 0xb3c5844bab94e2 0x300e5a5883a979b 0x179a588cb1119c9)) (q (w 0x36406e847b092a 0x329607185e6892b 0x2e5c1d18e730769 0x8e424f8be29aa7) (w 0x368e6f4851e97c7 0x1e4a5f1c41117c5 0xefc39b806b16ca 0xe1c5e880ed17c6)))))) (q (q (q (q (q (w 0x354c4218575103a 0x5aa2bac3870472 0x23c3c981998332 0x255c09b8b9900d6) (w 0x31f41cb4be3886e 0x136426b8be29aa7 0x15d46e88d77172e 0x273c2808b1089af)) (q (w 0x20fc6ee87f71cda 0x21ba26bc43709ae 0x32bc48945758752 0x2f8e21b847690df) (w 0x2f9641f849f17c9 0x26f26bbc42d1b51 0x339426282b910a2 0x109c3b983e50836))) (q (q (w 0x33925f2c84b17ca 0x28926e8c41b13ca 0x39363fb83870a76 0x23925b9cb7318d9) (w 0x106c67248e591fa 0x29e435a48fd87ca 0x130c262883b10a2 0x181c04d849f11fa)) (q (w 0x1ad65f288491096 0x1ad447ec5bb1079 0x369c2938be51092 0x20fc5f288490a4e) (w 0x101420088e48d6b 0x2f94658884891cb 0x104451b87d298db 0x31b442686070d6a)))) (q (q (q (w 0x17b45f14a379096 0x138c4a9835097c7 0x35dc41d4351893e 0xf94672849f098e) (w 0x2c1c42049538d6a 0x2144246849f1946 0x212c672895309a6 0x1ad428883e50822)) (q (w 0x15562aa8600960f 0x15543c982e911f1 0x1ecc2698b0701da 0xd4442685e912a6) (w 0x1044422883719ca 0x1ad428883e5093e 0x28dc5f288491096 0x356c4a68a0c85d3))) (q (q (w 0x15562f08a2486a3 0x36944a6cca3070e 0x17a45318121103a 0x254c05c879292a7) (w 0x211441b841d0ee6 0xba41e784d11cca 0x1ad4288863f07ca 0x2f944248a371096)) (q (w 0x10045f184d08173 0x2a2a174c3e5079e 0xc042d6841d8ba2 0xd822d6c6070c4e) (w 0x300c42584c710a2 0x1d6c3ac86dd1296 0x12c37249539096 0x24ec3c98ab302d6))))) (q (q (q (q (w 0x1b244248365056a 0x1c7c5a546e58cfe 0x2d2a545c84b0dca 0x212c54586db1296) (w 0x2c1e424898d1517 0x163c2c885511081 0x391c6f1803d0c42 0x131c4c6867910a2)) (q (w 0x1f4c4a98b071076 0x11dc15783b1026e 0x17b41748ce5091a 0x144451b80b9107a) (w 0x2f94424884b0d6a 0x104424f8e7307ca 0x32ac21c8c3b0173 0x106428d42e99076))) (q (q (w 0x1ad626b8848891b 0x28de23e89538bda 0x2c1e21b80b91aa6 0xdaa5f2c1411c0d) (w 0x2d543db4c03805e 0x12843e94c6d8b42 0x354e59284789957 0xe8c29d829f0acd)) (q (w 0x16362c685b90be6 0x30525b7cb6f0775 0x13ac5f24c15810a 0x1dd61e3877497cb) (w 0x2ac24d4c3871351 0xe9451b4ab1895a 0x22ec3274a37886e 0x2c9c19e8b671386)))) (q (q (q (w 0x1a541b0836516e2 0x1da436986750d92 0x211441b88cf120a 0x4dc3c980451096) (w 0x39c26c8a370fa6 0x32ba5b3c43712a6 0x39c5b3884d1336 0xe9451b805912a6)) (q (w 0x2c1c6e040e7886e 0x2062073c3a501ce 0x260240cc397024a 0x17cc23d49538c16) (w 0x4540738374946f 0x21344378cbb024a 0x20642f6847d0fe2 0x49626b8849086e))) (q (q (w 0x11144b684c108b9 0x21bc0cf8c0a90df 0x20fc65381250c46 0x14e404d840709b2) (w 0x135c424884b0bda 0xc72092c4371032 0x188c2dd863f0c46 0x57c73882149033)) (q (w 0x4ac44d42159032 0x14e406c83749033 0x1ad223fcbe308fe 0x5c3764215842a) (w 0x116c661849c8ddb 0x14042828ce490df 0xa8630982a09137 0x39c1c0881908c5))))))))) (q (q (q (q (q (q (q (q (w 0x2c1e1358be892db 0x25b43d984b51095 0x141c41f8caf093e 0x26524b6c215109a) (w 0x2d9e21b8c6108fe 0x1fc424f896d0d6a 0x378c01983be8d6b 0x15ac4208bd1070e)) (q (w 0x4740c9496d824a 0x6fa0c9c1d90022 0x10fc4f6847d01c2 0x20cc18787a8837f) (w 0x159c1d98aec9987 0x17ac29d8243048a 0xc8c1d18b6e9aef 0x369e21f815a96df))) (q (q (w 0x381e3cd80fb0f75 0x23124f3c44113cd 0x185a736c8330afa 0xa0417b46178882) (w 0xdca140c20b0a96 0xb02737c54d13ae 0x27ca737ce6f041a 0x26bc3134a3d947a)) (q (w 0x39c627b8b8e935f 0x45e08b81290581 0x4a6351810712b1 0x1bb2351cdfb0a91) (w 0x10e422f845b098e 0x28e412f82d892b3 0xd7c688895085b3 0x28fc36e8cb70ece)))) (q (q (q (w 0x39ce30387090e06 0x122621784a70911 0x24543a486dd1a25 0xce43038a650e7e) (w 0x38ca689c74111e2 0x39841074e338236 0xdd41b983ba9cc3 0x13402586509cef)) (q (w 0x1cfc47387490d92 0xbcc16a82c08ca3 0x26d273cc2f9041a 0x23e418288bb00a6) (w 0x19fc364814904ca 0x10fc39642658e92 0xd7c136861c9cf7 0x13243a5426d867a))) (q (q (w 0x24cc5864e7d8986 0x2b7a499c33f06be 0x154c0ff4e7f8bda 0x2066096881883ff) (w 0x169a719c1271c65 0x17ac2b045a783ae 0x1c8621e87209d03 0x33a2472c50d11c9)) (q (w 0x10846e84a7594ea 0x37461a2812899d3 0x1e9a12bc53b04ad 0xacc0394dbb9b76) (w 0xf661ec8c4a80e7 0xaa22e7c4e50b9d 0x17ac6b142a996a6 0x31c14b80b09897))))) (q (q (q (q (w 0x1a2473b40b1819e 0x1f82344c91d052f 0x34bc14b4d639c46 0x388e2be8832852f) (w 0x652741c5711169 0x1d2433f816910ca 0x1d044a2844d07ba 0x21964dd842d0bee)) (q (w 0x1ea2742c5710fc1 0xfec1b54e879a16 0x65443288d10006 0xe2fb873f11ce) (w 0x3a263d481031095 0x40c611cc311845 0x3b44324c318bee 0x2a5c16382d105e6))) (q (q (w 0x23742f785b308d2 0x311411b83951ae2 0x35ec18b814913a6 0x58c37c8d6f1862) (w 0x1d243648013085a 0x1cfc4738741128a 0x14fc71185f50bee 0x8de6048d7d0a76)) (q (w 0xe6c33780070215 0x12dc25d84a71162 0xfec3fe837b0896 0x10b40ca88d1072a) (w 0x1cfc4738741128a 0x2b42085c0050bee 0x54c5bf43df87be 0x388c2b88dcb0216)))) (q (q (q (w 0x35f4604853b046e 0xe5426c8a5a8217 0x28943fe81d90126 0x26ec4c4837b1ade) (w 0x1d044a2842d0216 0x388c2fb873f11ce 0x35e46048d7d0a76 0x308c2fb410b846e)) (q (w 0x33bc2c785d28cdf 0x23c41bd84490782 0x9ec0e344498672 0xd3a01cc039069e) (w 0xd3a13dc3f10506 0x9ec2a5403b8076 0x1124225849f0072 0x35bc0ec866f01da))) (q (q (w 0x35e408582db0dfa 0x35f4711853b046e 0x1d044a2842d1812 0x338c27e410b8bee) (w 0x8de07b8109121e 0x1d24364842d1bba 0x1cfc47388d1122a 0xd3e1018c2a8507)) (q (w 0xa0c1a782370fed 0x1214213827b0076 0x26ec22589a1093e 0x654468837b072a) (w 0x2b544008137101a 0x1d24364842d0a22 0x24544738741128a 0x42c4f785f70e7e)))))) (q (q (q (q (q (w 0x36043378e828077 0xdec1dd83a71bba 0x44408e89bb0582 0x23c4f7803b01da) (w 0x3b467c403b8216 0x3a0c37e86bf1bba 0x1d044a2842d1c4e 0x8de01d810b0bee)) (q (w 0x2b54400837b1019 0x1afc25d80ed0896 0x239c3a08945085a 0xa0e08585f70e7e) (w 0x15946b5849b0581 0x1ecc1a7c309040e 0x212a24dc53b011e 0x23c24d8283069e))) (q (q (w 0x8dc29d803b0216 0x1c9c0838c5e869f 0xb2464144fd8f92 0x3dc0848801026e) (w 0xd3c27e866f01da 0x239c3a4865d0d92 0xec08585f70e7e 0x376211bc2370aa6)) (q (w 0xec11b88210506 0x1ce41848cfc8077 0xeec1ca846f026e 0x12ec076844b06f6) (w 0x25142168acd0d7e 0x17dc39f88e70e82 0x37da11bc10b011e 0x376424d876d0e4e)))) (q (q (q (w 0xa5a141c1d91c4e 0x212c18482070aca 0x8dc4108e8309fa 0x23c01d81d90506) (w 0x17dc3a4865d0026 0xb1c641403b8216 0x3b408080f30502 0xe0c743859f0292)) (q (w 0x1b241038cfb0a96 0x1ea439f88e70e92 0x2084741853b0ae2 0x8dc7448abe846f) (w 0x17dc3a4867f0f52 0x19bc0818df2846f 0x8dc2fb87490d92 0xa141c10b0076))) (q (q (w 0xf742a182cd028e 0x2d3417182df1376 0xce40818a810e1e 0x19740028283135a) (w 0x17dc3a088f10e92 0xa0e085803b046e 0x1ba214bc03b1afd 0xb3608080f30ab2)) (q (w 0x65446883fb052e 0x26b46c085530292 0x1cfc47387490cfe 0x342a14bc03b0bee) (w 0xfec3a4867f059a 0x17dc39f88e711a2 0x2eca166c1950aa6 0xfec1b684b71a7a))))) (q (q (q (q (w 0x3b408080f31796 0x25143a486c9085a 0x65429f874111e2 0x17dc39f88e711a2) (w 0xf74001434f840e 0xd3c4dd844d090e 0x10b446882cd1bba 0x1cfc4738741128a)) (q (w 0x42c01d82370bee 0x52414b853f0506 0xa041638d468007 0xe0c4dd859f01da) (w 0x81c67d854b06f6 0x1b2471287930a76 0x42c01d85f70e92 0x2da01dc2970506))) (q (q (w 0x22bc57682f706f6 0x15c4103832b058e 0xc4228b4d0b06 0x42c14182970076) (w 0x17dc3a0873f11e2 0x2d4c6014003885a 0x2fa201dc44b089a 0x2a743a040b7867a)) (q (w 0x8de65b803a8217 0xa0e455857b1065 0xd0c66c82711459 0x1d0447887490cba) (w 0xb362f68928852f 0xd0e30484850c3d 0x24da1a7c60f1585 0xce4529436d8292)))) (q (q (q (w 0x49c486884287bb 0x12163da8ad7026e 0xcac24f8d5d1169 0x17641878cdd125a) (w 0x298c2f688890bb6 0x13f619c88b48937 0x3b415281f312d1 0x85c39c824f049a)) (q (w 0x13f40d78d87026e 0x138c24d88430592 0x17b4444808f061e 0xd6c451449b94c6) (w 0x215461d87c10fc2 0x126c44b852903b2 0x17b444485d9061e 0x1b4c438449b94c6))) (q (q (w 0x49c47487c11086 0x126c56b84850242 0x151a242c7a11ad2 0x181c538449b8b22) (w 0x150e1a2892689fb 0x1c8a2a3c38b0a99 0x28922acc15702b2 0x14ec231866f87de)) (q (w 0x183e30786268df3 0x11b2308c1190c21 0x524622870f9ca2 0x1ece2ab8c828edb) (w 0xab209cc1390ddd 0x1b7436588f90492 0x4040b448018cfe 0xcdc3af416980e2))))))) (q (q (q (q (q (q (w 0x203665c87e68ebf 0x1b1c51f84d91c05 0x1ea4425880d0292 0x237621b895c90cb) (w 0x314446e8aa91101 0x249e28085050fce 0x276a4b4caa90fcd 0x7643e481070e4e)) (q (w 0x25a444049898592 0x274e2e686269377 0x399c64f8dbd1095 0x18ec4648add116a) (w 0x263441988910c06 0x132c39381ae94b7 0x205c29c8b67026e 0xc2c42589270592))) (q (q (w 0x26ec4198a5b1986 0x296c661830b1096 0x10e45a845399066 0x14bc212841f18a2) (w 0x1c9c44084cb03b6 0x212c16481af0fea 0x224466181490616 0x1e144198a5b0a72)) (q (w 0x19f447486d31aca 0x2194425800b0d8e 0x14e4448830f0616 0x14e64198a5b1986) (w 0x14e43fac3271191 0x21962648c508a73 0x1af45278c191169 0x224448786c90ed2)))) (q (q (q (w 0x32c4464830d1096 0x249e2dd86030fce 0x169c36985b70f09 0x1bd4474832b0e4e) (w 0x5640ab890d1702 0x396465a45a7826e 0x17b429382b50b4e 0x1b4a52dc539124e)) (q (w 0x109c3c285b71c62 0x249c31d88c90a72 0x296e3f38a5b1122 0x5ec56981131119) (w 0x2afe425830d02fe 0x56435e853303dd 0x249c31d88c90a72 0x55c35e853283df))) (q (q (w 0x1e5c56e86f5116a 0x249c31d88c90a72 0x2afc0f7c30d03de 0x249c2958a5b1096) (w 0x7be0f7884a8a67 0x1b4c7188e7f1121 0x18ec46485b714b7 0x1f9c3c28539124e)) (q (w 0x7be42581ef03ba 0x7743e4875f0f09 0x1d7e0f7813703b2 0x1e1455fc39519a1) (w 0x224435e85b708e6 0x14e42998891085a 0x23a436986c7147e 0x4dc31d81ef121a))))) (q (q (q (q (w 0x9640ce46bd924e 0x1fc04a8d9b037a 0x169c08e8785098a 0x5640ab86f50b6e) (w 0xcac39386d30d7a 0x1d7c4868b8111d2 0xad4119813703de 0xa1a03fc5330a72)) (q (w 0xe9c37a4095810a 0x2540bc83bd0222 0x4462bc88aa812b 0x2bbc01c41bd8a72) (w 0x16241d9839f15da 0x25403d81770dea 0x180429d80ab155e 0x14e411985eb037a))) (q (q (w 0x262416d807f0a66 0x14e44bd8511124e 0xd9452d87e680ff 0x1fc4258539056a) (w 0x1fe493863b1192 0x15bc45a8cb51bfd 0x178421c854b1156 0x132c22e827b0072)) (q (w 0xc3405581d90242 0x249c03f888110aa 0x1fe29c82330a22 0x37fc22e84391969) (w 0xc042d089d2812b 0x85c4748915058a 0xe7c1b289970da6 0xad426184c918a2)))) (q (q (q (w 0x1fc3d481490a72 0xbbc654811082ef 0x8cc1888177012a 0x14e44bd807f0a72) (w 0x1fc55087a8812b 0x2d9c261886480ff 0x273c03f890509b2 0xd943698573116a)) (q (w 0xad404a8891086e 0x180204ac539102e 0x22d42b788ab1cea 0x1fd2088c53915ba) (w 0x2e5204ac111012a 0x17840f6807f09b2 0x14e411983550746 0x1fc6a2889080ff))) (q (q (w 0x2544408573116a 0x1fe3fa8539056a 0x2c9204ac4cb1925 0x130c61d40938126) (w 0x273418241118872 0x126417c82170656 0xa0a0bbc123040a 0x23a418082c715f6)) (q (w 0xbe4195835d0da6 0x6f41068282837b 0x4dc0bb88330566 0x48c0c081dd0f0a) (w 0x1b2436e823482ef 0x1fc00188c4837b 0x7be19287e683db 0x227c46285f70e7e)))))) (q (q (q (q (q (w 0xad4341420d83da 0x20cc3f381ed113e 0x216042888c846b 0x298a141c9310f51) (w 0x1ea40f6863f0bd2 0xa1e10682350506 0xa1c08181ed1201 0xa1c565884a850f)) (q (w 0x1f9a1aec20d046a 0x1ea43e484af1a2e 0x17a45758a63152e 0x10b440b863f1422) (w 0x93414a81ed113e 0x22ac103830b04a2 0x212c1ae88b50ad6 0xa5611a8287041a))) (q (q (w 0xa0c2f48ce11191 0x212c0f6889f1366 0x22d411a8287041a 0xcac1a8428386ba) (w 0xb543e482f1095e 0xb043d781170f0a 0xa54043807d011a 0x15ac45582070506)) (q (w 0x7b444f835d116a 0x8d4143884b0616 0x17a431f41ed841a 0x8d63008603041b) (w 0x3a0a141c30900fe 0x7b444088211b9a 0x1942141c283118a 0x341c2a442878092)))) (q (q (q (w 0x31dc25242958706 0xd460068a7f0ca6 0xd760ac81570de9 0xd841958db51cd9) (w 0xa0c18288e90da6 0x22d456e8e6c894b 0x20cc09b84a5043a 0x12961ae88910506)) (q (w 0x1294299c30d1cd9 0xa0e1ae88910506 0x129621c84c31259 0x21229cce831189) (w 0x49c0be87390e56 0x2141848532810b 0x2bc41c4835c810b 0x2c141414533810a))) (q (q (w 0x21604281270a66 0x7b444882cd0a71 0xc2469780851102 0xa0e09181130dea) (w 0xe9414182070ad1 0x23c09181130dea 0x21444081ed1122 0x14ce06181e08507)) (q (w 0xe8c11489a11a4e 0x814485849904a2 0x6040ac835d02ee 0x23c46282831c7e) (w 0x7b44488817059a 0x5de18480851102 0xf0a141ce7f1189 0x10fc581435d82b2))))) (q (q (q (q (w 0xa0c44843c382ae 0x388c042888103da 0xe841de408582ee 0x59c5c4816c82ef) (w 0xf1453e8c248507 0x126658584e109b6 0x60229cc3250fa5 0xeac67245a78242)) (q (w 0xae450d43ab8e42 0x23c468883468ca3 0xd8436986d5122a 0x12f419f8607078a) (w 0xe9c5da43478952 0x1b8c03282c08953 0x29f225ec17f141e 0x20ea35ec5911742))) (q (q (w 0x181235ac4ad0d6a 0x2b746d546f589c6 0x1cae0b182330622 0x1ce619882cf035d) (w 0x87c4a5896b0931 0xaac1b289970db6 0x524698421f8292 0x134383810e8ebf)) (q (w 0x5240b581670096 0x28ea000c001000e 0x239c182830100a6 0x19c4000867511d2) (w 0xd84155833f04a6 0x1ce43af8b9b06ca 0x155c11240018292 0xaac2378a950d3e)))) (q (q (q (w 0xc045cd83650ba2 0x23a447386db060a 0x1ce442286750cfa 0x199403a40079096) (w 0x12e15c82ab152a 0x173465b88b11755 0xc044da83fb14fe 0x29cc4a288f1029a)) (q (w 0xd9436986d511d2 0x5ac39c88370096 0x400388bb02ce 0xcfc0a4872b108a) (w 0xc02026c84b067a 0x14e47488e71476 0x14c369804b06c9 0x22ec0b58739009a))) (q (q (w 0x1cac4228001000e 0x1e425833d0292 0x164c1fd83430789 0x29ac539805311e2) (w 0x173436986d512d6 0x400381af06c2 0x5244258837108a 0x1814739846e8003)) (q (w 0x1e4a003c149085a 0x1272025c09b0002 0x12c47e404d98d6 0x18ec0af884c80eb) (w 0x12ec499409b80ea 0x57e12489c2821f 0x14ba1a1cd590c35 0xd8442881db15de)))))))) (q (q (q (q (q (q (q (w 0xe2c1c180211136 0x272c1d2839d1082 0x109c04683bd077e 0x1da436e8d650ee6) (w 0xc743db809b0c4e 0x1d431d884d0c0e 0x12e425804b107a 0x10f42f68a630099)) (q (w 0x12c4b684d2809b 0x1d605c83a31086 0x26e1c58087077d 0x26041558221132d) (w 0x2a2c39c8413082a 0x131c41d8a990fa6 0x4dc026849f00ea 0x210c24182af0c26))) (q (q (w 0x1fc41d283a3164a 0x20fc4c68837108a 0x17b42fd863f195e 0x1362fa804b1096) (w 0x1bfc3e986dd0dc9 0x12b4512837b0896 0x20ec09b842b0bc2 0x1345f1847908ee)) (q (w 0x17ec31f898d195e 0x12c41f85ed1096 0x17843fe404d8bea 0x1044734407588ee) (w 0x20ec2568a8b0cc2 0xe9401080d90cf2 0x17d4025883f1096 0xf9c2a8431d826e)))) (q (q (q (w 0x266c1da824508df 0xfa418e44d38706 0xe0c2f68a630fa6 0x263402684d3074a) (w 0x352c1f3809a863b 0x155e4cc877287d3 0x1996025883f0846 0x19941df808d0aad)) (q (w 0x10fc18e847b09b2 0x134c1d283e90042 0x20fc4c6804d0706 0x27ea026c5ed0096) (w 0x2e8c47a871f0b9a 0x2064183431d895a 0x212c21b8cbb01ce 0x28641e840e78282))) (q (q (w 0x12b43308773011a 0x13442080e71076 0x39e025883f1096 0x1f4a183c63f0bf5) (w 0x39e62e879301ce 0x21021f4c4e91301 0x18fa2abc04d1396 0x17842fd8477195e)) (q (w 0x52332c5ed0096 0x15462585b107c2 0xe242b588430cca 0x20fc04385570776) (w 0x39c02688410096 0x11dc65786ac8aaf 0xeb4010843f0aea 0xf442f683a30cca))))) (q (q (q (q (w 0x13442080e70aae 0x39e48a85ac809b 0x212a1e8c4eb1469 0x155e025883f0d6a) (w 0x14642bacb1b0e3d 0x20fc026881d0aae 0x33222abc4d90096 0x11e42d6c3a50116)) (q (w 0x16dc1828773026e 0x233c3b486dd0d92 0x17ec72385570fe2 0x210c10e884b0bda) (w 0x13440e898d06ae 0x1d41c583968ccb 0x1044545407588f2 0x5cc1c587d3077e))) (q (q (w 0x20fc2fa8137072e 0x2634092883b0096 0x2c941c587f882e7 0x178421f8c1506ee) (w 0xe940b98913055e 0x155c2f687f100ea 0x2134541866480eb 0x3694025883f00ea)) (q (w 0x263203ac04d103a 0x13603a804d0622 0x602680011079 0x20fc42584ad1b51) (w 0x20f441d842d0096 0x15e44208387009a 0x17d400087931276 0x9fc1f38e60809b)))) (q (q (q (w 0x1d65768c2d144a 0x2104187853b009a 0x43c9893b0af2 0x12b412d404d8bea) (w 0x24ec0268daa82e7 0x600085f50f26 0x6000804b0469 0x292c38b85cb1451)) (q (w 0x179a025c4e501d6 0x1522026c0e90c32 0xfa45d140eb8cde 0x96e2508b7107b6) (w 0x21221cbc97f1745 0xd821f4c0011bba 0x135c41d4557867e 0x199645d8c9c89af))) (q (q (w 0x2d04332466f88e2 0x199627288e10286 0x20f4064c4e30191 0x212441f884b042a) (w 0x32442542158002 0x19c60008849107e 0x212c27e8c6d1081 0x17dc3a08c3f11e2)) (q (w 0x20ec2568671107a 0x4424884b042a 0x32344244215907e 0x14e441f46718002) (w 0x340c42545398ce2 0x135c00088490bee 0x20f40008849107e 0x2d7c1b246718a72)))))) (q (q (q (q (q (w 0x13fe27f89810282 0x212429c84d71079 0x32ac27f44d78002 0xf6c5b08b4b07ee) (w 0x20dc42284ad16ae 0x1e4c3388539042a 0x25143a486c90dba 0x1d1c4a5874111e2)) (q (w 0x212441f84d70bee 0x2bda10ac84b0002 0x96c3e944d7842e 0x211442584ad16c2) (w 0x1d2436e883b106e 0x252c3a088f1128a 0x49468485f70e8e 0x20fc29c883d042a))) (q (q (w 0x2da10ac0011092 0x85205bc3610282 0x106c10a425b8a12 0x17bc62b87f689ff) (w 0x10e424e88430c32 0x13fc672861305d2 0xc41d80b904b6 0x8540008849107a)) (q (w 0x1cb205cc2150842 0x247404d84c91bea 0x37743fb8e4d070e 0x20f4001883b1af6) (w 0x2e410a80011092 0x1b745cd8be88173 0x213212dc5f70e92 0x33a410a40b98172)))) (q (q (q (w 0x44248ddd0172 0xa861e782a085d3 0x1cb46bd809b0fed 0x141c000884916e6) (w 0x49410a884d0786 0x102c5e141258172 0xeac672872d1416 0x14bc09284cd098a)) (q (w 0x85428383c303ba 0x49642680b90be2 0x2114092825b0f25 0xba40008849106e) (w 0x1fdc26b8996824b 0x212405c82b91bba 0x212c09287730002 0x21241d18ddc824b))) (q (q (w 0x4dc23c80b90002 0x213405c8507024a 0xe041da40b9842a 0x212472682150842) (w 0x39ec34c41258002 0xeb467486ad0136 0x20ec001883d0be6 0x35ec3fb853b024a)) (q (w 0x188c10a80011092 0x1cb204dc3e90172 0x37c40888b110876 0xe9c41e80031076) (w 0x35ec3fb83a3073e 0x26c10a80011092 0x600088491bba 0x8fa04dc3d31649))))) (q (q (q (q (w 0x26dc621851d04d6 0xd84367828d137e 0x1d1c36e89151296 0x2e658b87490e7e) (w 0x496083834518bd 0x17dc3a486dd016d 0x85603383ba816f 0x6a11fc56b110d)) (q (w 0x220212dc7210de6 0x384c5ec428d895e 0x52c0a7810c85d3 0x297c4ed81af005a) (w 0x2644471410d8592 0x138c48481ae8757 0x34444c043ad98fe 0xfa6467862707fa))) (q (q (w 0x28b2205c2ab1301 0x2c820dec65d037a 0xb445e644ff8a1a 0x22440f688808a13) (w 0x19c628582a08a73 0x1ad609581190581 0x27f2095c12b1245 0x40c40846e58c0e)) (q (w 0x142c4e3898a8de7 0x1b0c46747218c26 0xb4336472b9972 0x17c428582ae8cdb) (w 0xd1425d89d48e5b 0x13244b84773824a 0x1e4e1ae82c08f0b 0x332a3d7c79717ee)))) (q (q (q (w 0x10bc01483d7028a 0x59c28f816d0862 0x3f455c8c79158a 0x25143a4867f095e) (w 0x17dc3a3894b0e82 0x10c61fb851e885f 0x150c1a284b50a9d 0x1e6a2a7c5f7131e)) (q (w 0x220a3dbc7990006 0x1ee23e9c8930006 0x218a3f8c7bb0006 0x21e23facb830006) (w 0x1ea23fbc8890006 0x12d43dc4085810a 0xcc1e647f9895a 0x205e08188789023))) (q (q (w 0x28e45ed8dc1045d 0x14ec2f581cb04ae 0x71a12bca4f0c76 0xfac57682ef05d6) (w 0xfae1f8859f07de 0xe1c17786f91859 0xd9a37ccadd1952 0x185c00f45bf8b7e)) (q (w 0x20665bc87da8c2f 0x207630984411345 0x299241bc59f1349 0x2c743c5483b8b9a) (w 0x1f6215bc791056e 0x1fc44f483d869e 0x21063038e40907f 0x210e64986110581))))))) (q (q (q (q (q (w 0x273c23c85e11ad9 0xc421d4c3a90a0a 0xb6c188484597b2 0x212e19e86ae9093) (w 0x21363cf85790f21 0x20d241dc83b05bd 0xd3c3ef4855864e 0x172c599800c90cb)) (q (w 0x24dc45d816711a2 0x239c5a0871f0cfe 0x1262446c5190e2a 0x2f64000489b8ca6) (w 0x23d625a8d2491c3 0x5247ec5e112ad 0x36ca480c4cd098a 0x2426449842d1ae6))) (q (q (w 0x239c33e8d390ed9 0x1aec25b84a711d2 0x40c4718a810d66 0x7b419c842d0292) (w 0x24746a887aa923b 0x224c00088c10aa6 0x268a491c5eb1252 0x1f2c16c81c501d2)) (q (w 0xfc439783cb07de 0xbac1778a250ffa 0x30b4576858f05ca 0x20d444981ed088a) (w 0x7fc29d8add1246 0x11a416886e885b3 0x105c0b48c4507f6 0x1bdc33f88e715c2)))) (q (q (q (w 0x154c43e844f0dfe 0xb960a4842d000a 0x162414f805b1979 0x195214fc53b138a) (w 0x2cf4220819102ba 0xe9c1cf83b31cee 0x1f2c17280ed053e 0xb641bd8383156e)) (q (w 0x14fc29d81ff1ad6 0x20d4460881b0bd6 0xc343d588931246 0x248c544419195ba) (w 0x1eaa0c8c191115a 0x224c4608553123a 0x296216cc1910002 0x7a40f642e58592))) (q (q (w 0x1acc4748cf683d3 0x152c12a8e3887f7 0x7cc29d825715da 0x20d43b782dd115a) (w 0x224c19c83fb0592 0xb6448488a10002 0x224c0f689230322 0x95e54f8a4e8323)) (q (w 0x19f43f4814102c9 0x1ac47181030d76 0x26841de83390f56 0x22844f28cd71192) (w 0xe8c565800104ae 0x6fc3e542578322 0xfb402c870b0e5e 0x30dc5e183bd0b22))))) (q (q (w 0x149429188c9167a 0x22b44f283a90a42 0x11dc4ab8a4f106a 0x17ac12b83550bc2) (w 0x21120dfc1910746 0x84a16cc83502c6 0xc3400082c903f2 0x6fc45082d90f56)) (q (w 0x22b412b883515ba 0x32f20dfc19108ca 0xd5c57b8d770452 0xe8c0df81ff0c02) (w 0xc8c5eb0322 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,123703179010133),(2,67),(3,2576175536713327825010979949117465),(4,990910129817165977),(5,170430141210649),(6,207993875794555023565875363844),(9,163),(10,119860593524869),(12,127008761372838),(13,119860593524871),(15,119860593524883),(16,118207298977924),(24,126033652911562739270451205),(27,68009936495049693761577108),(28,66497561663366597893660820),(29,63145226128563981892316692146670911564),(32,990909028090839205),(33,8449491581455825961093),(37,37782510945686460534587423),(38,75566940541929766276989083),(39,572010483016966175),(41,227054990180374),(42,1121527164602957921),(47,6494006103054195196039),(57,22541666271249),(58,69823915709451873820147865),(63,16711950460),(66,12147720216),(73,557140121105158535093331165341),(74,123709353599109),(77,981902930092851399),(79,102266997989525),(82,47522051017481405818504279895360806916),(83,1711436586065633340),(85,9482747951909220589664),(86,208915598884909),(88,62871743399174749788635270),(90,1031448024155627655),(91,4612231012260845445145),(92,933445177480538992481072070687),(100,572025880273756247),(106,423355409080950803),(115,4650267571873949327553135573861946491710832662),(116,117661972979867),(117,125909249794244),(124,1261030437598470149),(133,13909408032113662918716),(134,37782031186206661695209496),(135,572025877857435677),(136,125909182669013),(139,99516339626118),(146,1387177410411536413),(148,562996686692458525),(149,117112082505861),(154,572025878931554396),(156,46525130010744942251767831227258888217),(166,20804460563),(174,14362542231),(175,2150145887743171632728846970822662),(180,10330559509787341668357),(185,12544348973408069525572),(187,114363101937799),(193,1010265461440143035058579062815),(195,572025876179755028),(196,2150128559605231334346751075393563),(200,1144051210052943957),(201,1013422626637553797),(202,544983389372465174),(204,66522131382280),(205,122608030015634),(208,1157562005848293529),(209,86441664509200145917911062),(215,4026941462),(216,85838345315539249942134796),(217,1387155418031472669),(218,120410818699412),(219,8449568151446926557316),(222,238048294379561),(228,252559716987521837669197955076),(229,9076870067985174610088),(233,454892702778335261),(241,588028202835370778104799794103038349844486),(242,193520556744781),(243,5436399685),(244,1531277205459083284),(245,1013428127954018461),(246,8322211925),(247,227057473429591),(253,11363649242107862032389),(254,10773348923201055662084),(256,123709689569415),(262,141303956300000),(263,810742502202318980),(264,74659582035868850941395097),(266,107763347816583),(271,37782843009597785174827033),(274,10847144907794660253702),(278,1121523316177625223),(279,95668787273862),(280,126455716831366),(282,16711942328),(283,4650222659586080175621638772194707298239266894),(284,125908847091925),(286,1108007568822427783),(287,125358687707222),(288,101716705206406),(292,14942245541958624911366),(297,1806001728584532012),(301,9076811512392852275335),(302,14020088513048997437500),(304,436900847075950640),(305,10940022939),(306,1697904893911859225),(307,102266259734690),(310,1711543788650840109),(311,762659319474357767117593583620),(314,8707894651362471190696),(317,8744747581823134179476),(318,8707894651362471116941),(320,8449626698792509481108),(321,123622995624126564679229460),(323,207263780380679),(325,114856402431532421088256060),(326,954831297233788957),(327,15906472125),(329,20771337599837721755763337266649415684),(330,1031448573240721544),(331,1697926886896082989),(332,139654017433777),(333,12685050012),(335,76775977100564979854655656),(336,9445881518899636977883),(339,139649050722388),(340,14611532850166615474222),(342,1819630178432139305),(343,1108007568822427798),(347,50780492882601006760386584),(349,837766848812695697),(350,5608382203394840240152),(352,9798992004),(353,11879645328),(354,130857387475110),(358,136903627546793),(370,169333179719700),(371,34714098371530974360876913147404806476809793323014),(372,871578703106797515370024738841),(381,68726724984854),(382,32988704587798),(387,139654688850144),(397,170428396429350),(398,37782916796577929578668057),(399,135805055631556),(400,125908847075476),(401,127008022667411),(402,227055661408287),(403,17114800353),(407,96717976684280812919078941),(413,123708212650120),(417,517249969381982002508503476739809894318124),(419,314474552821478168263240663069),(420,307041168527758110209454997532),(423,572025877991751711),(424,3925075450783618377343316166826187305271738372),(426,1121523315976626344),(427,1121523316177952936),(428,2080959),(429,4686036000206823350301),(430,968375085693083783),(436,125908376821907),(437,32040223973969267557703684),(438,3579091739247999860761),(439,6896712543703496560642099014475796),(440,135805055565988),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(447,1459221259950268420),(450,13758505093),(455,4686035992507154948113),(457,1026937276964839556),(459,563016480385122389),(461,32040297760945562395926534),(468,9076838539488510206120),(469,544982288182976537),(470,572010484828962838),(471,1035945575193837702),(480,1711436585126035509),(481,1148541614467260563),(482,15053020595190753755202),(484,923326993851793540),(486,932334193106534532),(488,572024229395660831),(489,119860593524899),(492,2515281262251981731508037960089628),(493,114860497212376374477234253),(494,563003286044246069),(495,4021840605965778468868),(496,140202431144134),(497,1076480171736342663),(500,63473212974271282663259052722669174828),(501,586853402536795046344408694941),(504,1941645),(508,1121527164602982598),(511,153934379556871),(515,1108003719927685270),(517,262470492037476332793191866412),(526,15385147574503101538355),(535,36573917189982056488345625),(536,1585320401524457551),(537,1540282755714834454),(545,32988905996308),(548,126038965866607537734197269),(560,1022438075987951764),(567,1031439227391869092),(572,122060220711062),(575,75263823593770421912248452),(578,75264118732644210405326872),(579,1531276106215890964),(580,15385147559110341468186),(582,1585320401457348625),(585,76775866352537745550262422),(586,74357276821027540949966995),(588,123323420671528301392224322),(589,13134644785966536491044),(592,1585320401255964703),(594,1013430326977274009),(596,127007552839815),(601,193520556679197),(606,7342632891639305281672),(607,2515281263158786803703400460992540),(608,1144037465621504206),(617,1031437027898761385),(619,127008962699303),(622,119688342092277903713206338),(637,2150173131189928875084353894891550),(638,1711437685778587740),(639,9408956492909435781240),(644,32038969419713175794016260),(651,29319919527918515213860884),(665,1008921227375681692),(668,14363033724),(670,125908377272518),(673,11363757328498918924313),(675,125909249327237),(679,4612231007312170688537),(682,125908243022020),(683,21475860509),(684,8265109703064537825376),(686,1391681011582730300),(687,3449113),(690,1031423831812808851),(692,1026937276561793160),(698,2891817),(705,227056332455986),(707,391839557940879368),(708,9187519004479382159494),(709,8523538463),(710,1144045712361316558),(718,15906668748),(719,15906472108),(722,33551491928950896100589612),(723,7859141725703172726920),(726,64987105338097116107686033),(727,828754151395762311),(731,21475172369),(732,139654017433774),(733,17181909207),(735,495455338007855152),(737,1445724206372978748),(740,1148544912465641638),(743,436899747228540953),(745,129757741613093),(764,125358687854678),(770,572025878461734937),(775,69827176546364),(776,120960574529683),(778,1148555905367113890),(779,74357276762474696936931475),(780,12081062043),(791,9482775003198496850098),(794,135805055705252),(795,127006747459719),(796,9445746397716004700312),(801,1751936540138848260),(802,15790975927630359339028),(803,208915598762037),(804,1715922041267961924),(805,26389956968468),(806,262474118076930293647676858374),(807,1823994134176776196),(808,175930249289745),(809,1842008532686258180),(810,7748447747163028619411),(811,15385147558008749203476),(812,1396233538000699417),(813,14361501719),(814,3547445),(815,127007553347720),(816,6510313489),(817,19948751844240868136501252),(818,56830176156968597781785874137180528665),(819,7933032305682778628231),(820,3481873),(821,13023761630398553096200),(822,6936816843473492732752789715984390),(823,465552803077886752121695516220810607116306),(824,9445881518899636953303),(825,8389042198),(828,118211795779732),(830,3514649),(831,3547417),(833,436896998315393055),(834,3350811),(835,3416349),(836,77077544427611897973588104),(837,3514653),(838,3547421),(839,3383583),(841,3514655),(842,3547423),(844,1108009217821393103),(845,2662693),(846,69827377963111),(847,3252519),(848,252559716987521837668862312452),(849,8707894651365021622478),(850,4686035992508430155807),(851,1153045214095073440),(852,125359358738473),(853,7896165820435117408342),(854,9372054001961546662086),(855,1842030525603495980),(856,2555846082366163931526489954598942),(858,117108525670534),(859,1116958680835891208),(862,1010273924621897149609019056194),(863,12544348967910376710164),(865,3137847),(868,3547447),(869,1261055727171215367),(870,14942340130748496445506),(871,1720444884026662943),(872,756685010740740136),(878,3547457),(879,3252549),(881,828750302635253896),(882,572025879401316412),(883,218259904036963),(885,1026900988382969956),(886,810733705035423879),(887,14610298737421724516418),(888,1945622115810689074),(889,4612122914324513988633),(890,572025878663061529),(892,1121523316177936565),(893,4612100396326377136148),(894,562996688168853533),(896,1878069772278399068),(898,3449175),(899,391859901523345433),(901,1143994578694602878),(902,262463237744553761983627837444),(903,56826647007790112698964401252586405894),(904,810731501514899477),(905,963850593599782998),(908,391846156487073817),(909,3394583760612538630164),(910,1035908187637710950),(912,631415919036265032420110344324),(913,1008886589873487968),(914,3481957),(915,10469482549),(916,3481959),(917,4686035996356250951705),(918,140202431144086),(920,657604719426961424),(921,1148541614467727558),(922,1860053722890649650),(923,1031441426616230041),(924,8389091350),(925,1589821251701121029),(926,125908377272456),(929,563017031751532604),(930,136354877866025),(933,1117012568181407864),(934,11843372695856515293204),(935,562996686222655517),(937,139652338819167),(938,51177813408810595619684113652467777542),(939,9127469125),(942,3137857),(943,176477454934023),(946,1121523312889233560),(950,6936846558568128991572802886901766),(953,563017029335293981),(954,139653010940109),(955,224857241894961),(962,123709353992340),(966,1031445275242807444),(967,1335320),(969,7932928701997742440580),(970,1116968032187777040),(971,828761847977156741),(978,572025878931275824),(983,968375087102427289),(985,56830784582209544713455014067371655172),(986,1121489226686472342),(987,8301998720047989596184),(994,572025879065493552),(998,127007754363015),(999,2535541388932638598572930024652804),(1001,9371959417022582866041),(1003,125909249695940),(1013,130305886814344),(1015,68727597342756),(1016,8301998720048258031644),(1017,991273),(1018,68010121097625910757654649),(1019,8486515701484524347494),(1020,954848891298914397),(1021,10134462517),(1022,125909249605828),(1024,1072088113765475416817336131609),(1026,1148554809278431392),(1027,117112082473093),(1028,1945624866401779772),(1030,170432624238617),(1031,139653278580857),(1032,7637681711578803675270),(1034,9445881507354093740192),(1035,8486457093106046279701),(1036,7895778489426351145013),(1038,77078208519438739946487955),(1040,15301836921),(1047,1531292598890307652),(1051,8449626711437027410088),(1052,125358553636948),(1053,114859316620748507757060116),(1054,7821991513130841833532),(1055,16711123040),(1056,69827377856565),(1057,120960574529670),(1059,1711436586065502237),(1060,101716101103669),(1061,15089999660526044921902),(1062,125355601100824),(1064,98966516506685),(1066,1121520013548699688),(1068,391846156487090196),(1069,15238051006223510855705),(1070,2629753),(1072,991292),(1073,981901280825409620),(1074,8412287323490419925052),(1076,1116972980930379896),(1077,8523395679379461947524),(1078,8389599261),(1079,41542878107970445532528149560772698246),(1080,21475270685),(1086,6308091860250353609142682482032660),(1094,20771155060631400615686471342157381638),(1101,7139717697535322614285582689419268),(1107,25502244917),(1112,119688268305299409180672066),(1117,153933305790469),(1119,153933305774099),(1121,119688342092276803664707650),(1125,2892057),(1126,1013431976714281105),(1127,210015244755038),(1128,1540282755446382614),(1129,4612122919274128515092),(1130,1878069770868924493),(1131,8412287321291396669465),(1132,136347495112727),(1133,3468379737509561810964),(1134,123709488275661),(1135,4575229427277277372424),(1136,8412152194057900466201),(1137,1387155418501259289),(1138,1153061706769506511),(1139,3383639),(1140,3383607),(1141,20892398829588),(1142,47834460495897),(1143,127008023158934),(1144,3416445),(1145,1715924790651093072),(1146,563009333559107613),(1147,1720444884832018526),(1148,153937466564628),(1149,210015244730471),(1150,127008828481686),(1151,9408852908469007302810),(1152,1013431426018943109),(1153,20804755478),(1154,227057674731542),(1155,188574767759382),(1157,8486331029157569429638),(1158,20804182038),(1159,170430141210655),(1160,1013406683718885509),(1161,1148539965200285846),(1162,3383679),(1163,3137917),(1164,4686035996358398615581),(1165,4686035992510107738141),(1166,3911169158622877229081),(1167,1026890540740436053),(1168,123709488226454),(1170,117112082702469),(1173,1396185711593791535),(1174,990909030104211609),(1175,140754199945369),(1176,140754199847065),(1178,1531274456545263635),(1180,4686036005155297280092),(1181,833250051756556328),(1182,140204444491960),(1183,3121461),(1184,140754199945385),(1185,2548021),(1186,3416405),(1187,4685909891720541544477),(1188,7895967656007152246870),(1189,3514721),(1190,125908377239700),(1191,2629941),(1192,2576175536713622981926657091674158),(1193,2535605765745977991584529250631724),(1194,1873550777609060432),(1195,127008023134358),(1196,8080633278769633886343),(1197,47832312782868),(1198,123709354033357),(1199,4686036004055785652309),(1200,1148541614467235975),(1201,1585328098240086065),(1202,2629943),(1203,3355836454),(1204,68175425609753),(1207,1112492474403037332),(1209,1387155418031357977),(1210,136905774579798),(1211,6198795141428650868776),(1212,47831977345055),(1213,15436054569),(1214,175930249486377),(1216,262470492037476332793191841836),(1217,1153058408234393753),(1218,846777897163399315),(1219,959370087072440467),(1221,968383332164452484),(1222,16711868600),(1225,66524010545172),(1226,120960709206164),(1227,3221536790),(1229,13758939272),(1230,3416373),(1231,2150190462954831009652140807471124),(1232,114362498228377),(1235,4686036005155297280085),(1236,1031445275242373267),(1237,117111746961555),(1238,125354527105048),(1239,69827176546352),(1240,3514709),(1243,210015244501051),(1244,175928101806101),(1245,116556554477593),(1246,8120664112),(1248,15384967400829514850324),(1249,1819512527466643500),(1250,1121523316177813670),(1251,9224371956933029240979),(1252,69827377815600),(1255,1040455223410835663),(1256,37783433305389451108917273),(1258,1391681012522254396),(1259,1031448573777313925),(1260,2531388),(1261,32988906012692),(1262,4026966036),(1263,14020097521897922011165),(1264,3557007380),(1265,3557007385),(1266,127008694296791),(1267,9076816019291618295955),(1268,117111746961556),(1269,125354526449688),(1270,1108003719121903763),(1271,1013409433303359641),(1272,720660063086346385),(1273,21475328041),(1274,13960249353),(1275,9150292209824074612856),(1276,15385147560759206117436),(1279,3121463),(1280,4686035995257209241638),(1281,9187433413538822389784),(1282,3375164),(1283,572025879266762781),(1284,3121212),(1286,21475328017),(1287,828750302903738501),(1288,9187509997278986576008),(1289,981897982155882520),(1290,125909249728676),(1291,684600476050317336),(1292,127008023093384),(1293,175930249445405),(1294,3137879),(1295,572024229193990182),(1296,1540281106178498585),(1297,32988906012708),(1298,125909249654980),(1299,1067465274222256264),(1301,4612235510914550038588),(1302,169328817643556),(1303,37782953658532082238308398),(1304,423365854844108822),(1305,20804182054),(1307,1040453574143393942),(1308,139654017376430),(1310,270238519308501000),(1311,3514711),(1312,9482774998799712166054),(1313,1855552871975321687),(1314,20737073190),(1315,27917778992),(1316,3579091739247999762454),(1318,1711437685778645084),(1319,17181909223),(1320,4612172460519632535612),(1321,53332622934076),(1322,959366236768223379),(1323,25502244956),(1326,68727664812061),(1327,68723033915428),(1328,8389042196),(1329,136905707823257),(1330,1711436586065690677),(1331,423386198426689567),(1332,2621481),(1333,68727664902204),(1334,563017030878797872),(1335,11208204341),(1336,1711436586065633372),(1337,227055460081689),(1338,69827377815605),(1339,193520556818449),(1340,810733705034899477),(1341,567044848352715553701045698645),(1342,15053020599039849799746),(1343,1787965337157812228),(1344,563000536660877337),(1346,270242367599198216),(1347,124809670992077),(1348,139649252048997),(1350,2621617),(1351,1531305793096949828),(1352,563003285439946777),(1353,981897982155833478),(1354,1783483730447679532),(1355,851279847053607069),(1356,8389361709),(1357,1711436584052219964),(1358,15385147558010427047996),(1361,391846156487041044),(1362,15385147558008279416877),(1363,11363577184513824161817),(1364,46732801204249),(1365,3468379716069084962823),(1366,572008833749524500),(1368,4612122915425703157785),(1369,170426852696089),(1370,69827377668125),(1373,69827377725500),(1374,309514329482501458472519041049),(1375,114359478132807),(1376,391858252255797268),(1377,1720444885033213983),(1378,1585320401457291293),(1379,1697904893777821703),(1380,9445746396066401747101),(1381,136904701288617),(1383,9150242661430939549736),(1385,828750302635278469),(1387,1121489226686472340),(1388,1540298698834763846),(1389,123709689569486),(1390,16711999672),(1391,136905707921561),(1392,124830667713750492433276953),(1393,572025877991956511),(1394,1035945576267300947),(1395,1108012517093875847),(1396,959382182505652377),(1397,1022420481855627428),(1398,127008962543780),(1399,1013431426018943123),(1400,968391031027835033),(1401,1013430327111630998),(1402,1148541614467629206),(1403,127008962699430),(1404,14020088513048594579485),(1406,176480139984990),(1407,572013783833608233),(1408,127007552766087),(1409,1148541614467727510),(1411,36573917050357272759443478),(1412,262463237744544753136515039236),(1414,1711437685778513980),(1415,1261055726097432584),(1417,563005484933021744),(1418,210015244755054),(1419,991280),(1420,126454307012669),(1422,572025877991653407),(1423,3394583752915957235732),(1425,118211795656837),(1426,981902929958592674),(1427,20803952659),(1428,16644866089),(1429,1585336894333083733),(1430,1711436585126035507),(1431,414377897042845716),(1432,1116962534630105183),(1433,563017030140936221),(1434,936862535100989575),(1435,990909030104211613),(1436,140202162667727),(1437,74357129229031411410845828),(1438,1144034165945630846),(1439,1945623765749301301),(1440,1540282755445891091),(1441,77380661402830224773333190),(1442,170427658002457),(1443,8120557590),(1444,194072325898262),(1445,1585335794821406800),(1446,25502244924),(1447,1711437685778587708),(1450,130857387729111),(1451,208915598639163),(1452,1261083213888143380),(1453,127008492937426),(1454,32987026735124),(1456,1711543788650594349),(1457,122408425186410819356295234),(1458,66522131365896),(1459,9187478468785342161058),(1460,1261030437329993745),(1461,2621629),(1462,990910129817165981),(1463,8523364126693675565190),(1464,21475860539),(1466,950360688592978068),(1467,1026937276494618756),(1468,572025878662783007),(1469,210015244632123),(1470,8265123246852728389780),(1472,32988905996310),(1473,981902380337037398),(1474,69827176415292),(1475,3547196),(1477,7859209291242790887558),(1478,1720444885033345118),(1479,69826371108912),(1480,125908376780947),(1481,176480139853846),(1483,127008492937429),(1484,127008023117960),(1486,1400633229484130312),(1487,176473696837640),(1489,1585335794821480533),(1490,1585335794821480477),(1491,15301156894),(1492,69827377766429),(1494,66498779337645340180627590),(1495,139653278580839),(1496,9150148076490566377497),(1499,170430141087763),(1500,1026937276561686660),(1501,9076838540037124849798),(1502,1008919579517386888),(1503,122609439654024),(1504,15436906723),(1505,13960265861),(1506,1026937277233332422),(1507,56628070391830),(1508,117111143178387),(1511,936857587298787463),(1512,125908511531156),(1513,125908847075492),(1514,1720444885033402462),(1515,1035945568818085929),(1516,8412530502476195242009),(1517,139654017458350),(1518,26296571781038489540403204),(1519,12544348966810663755801),(1520,66526963810396),(1521,1121518367436087494),(1522,572023679639347225),(1523,6789217058628868120709),(1525,170431214927919),(1526,1585320400517718047),(1527,1711498158918041660),(1528,170982581944430),(1529,3407993),(1530,2793593),(1531,7932928713543084351635),(1532,1148554810150936802),(1533,1031448024021835924),(1534,959375034069352613),(1535,175930249486384),(1536,127007485730952),(1538,122060220457095),(1539,756658069953642525),(1540,15302197369),(1541,6641530497904686121052),(1542,4612122919274464043068),(1543,122060220211335),(1544,6789122481387425898629),(1545,7342560826347343609896),(1546,950348592085876873),(1547,1148554809681158351),(1548,210015244574814),(1549,7932928701997742358663),(1550,828750302635262087),(1551,37782510954696409709248534),(1552,959366237774938265),(1555,6198813158030546354216),(1556,1585320400987488287),(1558,129757876101316),(1559,1108003720128938134),(1561,7859128219301800099880),(1562,1121527164602982497),(1563,127008023118020),(1564,120960709206212),(1565,125908847075538),(1566,563003285842878486),(1567,69827377963118),(1568,936857587298803845),(1570,1540278906820018201),(1571,117111277027461),(1572,51177306242105847302383458256748167174),(1573,76775977064534533367038150),(1574,136905774579814),(1575,135255433986211),(1577,1008926177124515936),(1578,8120606742),(1580,15503482966),(1581,11363649242107862130708),(1583,169328817643540),(1584,120960574963845),(1585,995408230879887496),(1586,572025877857533981),(1587,544986138151632964),(1588,959382183109771397),(1591,7268863942938726662278),(1592,1108003719927357575),(1593,1261055727976554521),(1594,6198808653876867432469),(1595,119687567288493311217205314),(1597,127008023019656),(1598,120960574496901),(1600,990909029970133125),(1602,9150598491985956544632),(1603,12618144951404268347417),(1604,1108016365720846471),(1605,436899747228958751),(1607,47832782774297),(1608,140203236540623),(1609,120960574529669),(1610,1396172512085401625),(1611,210015244755047),(1612,8449455562006065258644),(1613,21475860533),(1614,262474421489161483201370275844),(1615,136904567070889),(1616,1040401341031833625),(1617,125908377288852),(1618,9224480046622016987283),(1619,64383048216109430539526196),(1620,127008962683044),(1622,12618969110132251762695),(1625,4685909895569301823513),(1627,15385147574503235821645),(1628,170427859329049),(1629,117112082899092),(1631,11275468849),(1632,95668787273879),(1633,1121498020362649624),(1634,572010484828864537),(1635,12684566576),(1638,1035945575865442455),(1639,1013431976714248337),(1640,114362498097297),(1641,1112492474403037348),(1642,20805115926),(1643,1144038015041675390),(1645,1035947774888738918),(1647,572017632325853209),(1648,572013784035155993),(1649,1697904893777846279),(1651,17114800312),(1653,1720444884831559719),(1654,981897982156013608),(1655,15385147558008749203492),(1656,222122824515637),(1657,756690507694317608),(1658,8301863588420004290708),(1663,423386195809214484),(1664,684593876161511445),(1666,563009333223718953),(1668,991279),(1670,756674562762661928),(1671,15089819494548301324294),(1672,210015244730415),(1673,207266465685557),(1674,227057674961006),(1675,3579082729299630088217),(1676,9150287705672744869909),(1677,1116958684795887703),(1678,9150598490336890331256),(1679,9150148076490566852693),(1680,572010484829167641),(1681,563005484933021713),(1682,563009333223563293),(1683,55617266207344130883035289),(1684,1026937277165666436),(1685,115461492611737121161470074),(1686,136904701288601),(1689,37782510914158511343714324),(1690,1031448572703776932),(1691,3394592769464886042644),(1693,1144050652847726677),(1695,841883854657747412419073966085),(1696,2621487),(1697,9408956494009484279928),(1700,5152348601475401448999324421103637),(1702,9150598490336890830968),(1703,28412966764657727445843988),(1704,136904701190297),(1705,8191336271656999207062),(1706,1697980211264151602),(1707,1391681011582730293),(1708,2535563671855448907461402672087084),(1709,193520556802065),(1711,5608202044564190724116),(1712,9445854487402173464600),(1713,126459139006494),(1714,2621457),(1715,391859900382421017),(1717,125909249466501),(1718,9076838540037124849815),(1721,1143983581094977621),(1722,125359358943328),(1723,9187519006127777194121),(1726,15436415097),(1728,15436906617),(1729,9150157083689821315101),(1730,1035951066376306729),(1732,10330933333846187515924),(1733,126458870366249),(1734,126459138834473),(1735,139653412798505),(1736,125354794885148),(1737,15436906537),(1738,756658070088245288),(1739,6198497854922896506900),(1740,126455112310824),(1742,9371936899574268936295),(1743,126454038077464),(1744,25703129126),(1745,3579082725447514112020),(1747,968389928563171462),(1750,169330495365149),(1751,53332488675359),(1752,4685896366076104933396),(1755,139653412798565),(1756,1008859098793811993),(1757,1013393487498772504),(1759,29140279599124),(1761,123709689569413),(1762,1153061707440578720),(1763,8486204891529061244949),(1764,8486313007608073199637),(1767,1144040764491153529),(1768,68725181423645),(1769,4464548965584940474393),(1770,1035953268822319128),(1771,124809201172684),(1772,125354795540508),(1773,15301812254),(1775,126458870571104),(1776,1008872843427635253),(1777,6641530511650326749316),(1778,20804984885),(1779,12987192428367037726744),(1780,194065480204308),(1781,1031448574247477381),(1782,3763563672035219521540),(1783,42207836926629275949386845703558463620),(1788,11274690590),(1789,1031444175731146949),(1790,6936836653536546730996887590084612),(1791,9187519001181854236820),(1792,1121531559226441880),(1794,75566055071188231870718099),(1795,7895909108658213396501),(1796,3557007382),(1797,120960977641668),(1798,1153045214564942029),(1799,65894242622850078675615876),(1800,1860079011591020584),(1802,981899629007347752),(1803,1585320401255981085),(1804,68726255165481),(1805,871606505633623526136498110493),(1806,15089733919008555704326),(1807,1697940628912660504),(1808,995412629462950021),(1810,126454038732824),(1811,126454307168284),(1812,65894242622850079749456006),(1813,15369674915),(1814,1013431426018992285),(1815,13960249479),(1816,227057674674207),(1817,959366236432547864),(1818,12618036868861837647879),(1819,25388475337674377253666820),(1821,252559716987521837670137520149),(1822,141303285022943),(1825,4612235524108890841148),(1826,7707625171273014369665196663136302),(1828,12986944727638283509791),(1829,16711835832),(1831,1040445876286398599),(1833,1031448024021442708),(1834,1932183892480761948),(1835,66526963752991),(1836,1108009218089869462),(1837,986405430476644500),(1838,125908376912020),(1839,120960574726291),(1841,32988905840665),(1842,123160135065756),(1843,15301836903),(1845,1008928926104912016),(1847,69219342060625074274320518),(1848,572017631654445087),(1850,135805055803605),(1851,729663413110751364),(1852,8449455563656137965702),(1854,9150598491986426708088),(1855,136903627546777),(1856,1121527164602958022),(1857,15436054649),(1858,15436029982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ac12582990589 0x122c4ca89ed1cee 0xef41c48403167a 0x17ac40d8c7b1432) (w 0x6444418b97054e 0x122c59e41bf8746 0x27b4206845d1976 0x21c121870b058a)) (q (w 0x10dc1d181bf00fa 0x220c2f58601172e 0xf941da41bf8322 0x323c3d541f98702) (w 0x6fc44988c90672 0x17ac565800114c6 0x7fe19c8c8e837f 0x32a445681bf1511))) (q (q (w 0x6460c88883054e 0x6fe16a811b05ed 0x31f4231812f0621 0x74e16481d28427) (w 0x2a1212bc4db0865 0x2cb216cc1490656 0xfd41ec43fb8b26 0x13945338c291442)) (q (w 0x28fc4a587e71b5e 0x40c002800b0d8e 0xf6607d81ff117a 0x5240b381ef0ce9) (w 0x59c33b899d05ca 0x1aba0f7c14907b2 0x87e0028499043e 0xf660f78acb0001)))) (q (q (q (w 0x105e2568daf0f15 0x2e1a219c59314a1 0x144c23544698672 0x164405386210b96) (w 0xef41c383950f3e 0x10643b5808d077e 0xef2235c7990822 0x1ba6162851387c6)) (q (w 0x1f4115872f8776 0x379a3b5c843074e 0x1c2438f875b08d6 0x2b2c000833908d2) (w 0x43619c810c88d7 0x4dc396476f8f16 0x276c07681af16fa 0x10dc19c85110592))) (q (q (w 0x16ec31f876f033e 0x330c28887990f36 0x8cc1858001061e 0xc3c1198cc308d6) (w 0x85c48a8d2a88d7 0x181c5868a010ea2 0x1b9c2c988c28b77 0x1bc45a7861d119e)) (q (w 0x10ac5c3875b0ed2 0x181c16480050aa6 0x119c48646e78672 0x1d4429b86c90e6a) (w 0x2c342dd8c0b0eb6 0x1b9c22e849f0996 0x61c07686070592 0x284a233c0010672))))) (q (q (q (q (w 0x273c4ca8cbb0986 0x3b4233879b086e 0x20fc0c88339030e 0x11ac3ce85fb0c76) (w 0xc2c3d187990002 0x119e56e85eb061e 0x1e72235c153035d 0x354415e45bb9aa2)) (q (w 0xaf623380010322 0xaf4373cd510f35 0x419c8d5e857b 0x1c42378c63b1262) (w 0x18ec49886f108d6 0xb2419c86e7057a 0x2b2c2dd84670002 0xf443ed42bd907e))) (q (q (w 0x105c3d445bb8c0e 0x35443cd82bd08ce 0x243220bc2cd057b 0x136409b862b0d86) (w 0x1b0e2d0847708fa 0x1b9e23384ad0f51 0x28ca378ca6f0001 0xaac364890d0392)) (q (w 0x1e7c05387a50eb6 0x3dc08486f115ee 0x8cc0028553030e 0x419c82bd08ce) (w 0x105c373883f0c0e 0x7261938190814f 0x29e373879d014e 0x415ec3391411)))) (q (q (q (w 0x16443cf46e7882e 0x1bfc225837b185a 0x187c2c785cb170e 0x29c19c86e70782) (w 0x29e23384170002 0x17ac1d186c30589 0x354405387a8882f 0x119e2f08416814f)) (q (w 0xa7a361c1590581 0x14ec2f581cb1472 0x284c24b852e8397 0x2bbc1c183b10382) (w 0x2eec1608c2d073e 0x95411683eb022e 0x29c2f58d6b0396 0x1e6a0e5cadd0a76))) (q (q (w 0x14ec0ed82b706aa 0x72c19f8789014e 0x4195879d0c46 0x1ea419f87890672) (w 0x1e2a0e5c79d0392 0x36ec4f986d31c62 0x17d40e583570f36 0x27ac3ce80a70f22)) (q (w 0xc120e5c0a70f22 0x8b600283010a12 0xade3ef85790fa1 0x22121d8c6a9104d) (w 0x1b4c474890f06ae 0xec441f87dd17fe 0xad456e830d0002 0xec605381cb104e)))))) (q (q (q (q (q (w 0xb9a1f5c6c310d5 0x189c51985a90436 0x15fc474899d119e 0x1b543ad876901a6) (w 0x6f45c08a6d0da6 0x181c00282b512fa 0xb9e19c81870592 0x152c05581d90071)) (q (w 0x127c414853b149e 0x299430f8b4f0b1e 0xc3400083390c0e 0x344471d4039907e) (w 0x24544868a3305ba 0x1d6c3a886c90cba 0x61c07682e70072 0xc3400082c90672))) (q (q (w 0x142a9860715ba 0x29c0e583b1107e 0xc040698b088073 0xb24002860b1466) (w 0xec401c81c88397 0x17ac56f80748073 0x7261c380758a76 0xb9e1f5815710d5)) (q (w 0xec605382db0ec9 0x1be43cc86830f15 0xe40538791056a 0xec63cd83b10002) (w 0x21321f5c4391cb5 0x1e2a1d8c3b1014e 0x9e413a45098b16 0x2b7c1f8827c84eb)))) (q (q (q (w 0x2c0213ec53b0bd6 0x75c02f468395ce 0x2b9c1d389c5177a 0x37e202fc53b0bd6) (w 0x1b743648367121e 0x152c0f98a228d87 0x1b0c3ad83c10b1e 0x17c1608e05093e)) (q (w 0xe0c1c5883704ea 0x18b4164833900ea 0x6840008c170c62 0x2b7413e8adf0c7e) (w 0x144405385eb149e 0xe461a853b0762 0x1d669683b080bf 0x54c3398d2d0001))) (q (q (w 0x17e1d8805f0fbe 0x152c0e5858f14d9 0x7cc0fb81f511d2 0x25f452f89db0da6) (w 0x41648339056a 0x222c443853b00ea 0x17e053805f104a 0xec46968e190001)) (q (w 0x7d6053882500be 0x7de32e84b5167d 0xce42bc846b0fa1 0x1d400042758592) (w 0x17c05381f504ea 0x1d625687d880bf 0x47c5f38c1d0041 0x20a2010c30d17ee))))) (q (q (q (q (w 0xd5c3ef41f58b22 0x29c3e8805f0af2 0xb1409b8cd484eb 0x72c3aa427d88fa) (w 0x1454c83c10c3e 0xb244ed8a5f005a 0x2d344ce86d311d2 0xce41b086d511e2)) (q (w 0x72c25a87ce8397 0x297c01680d3029e 0x19cc164833913b6 0x34e01c82750002) (w 0xb120e5ce7f00bd 0x85c2f084771c7a 0x265c1aa83a3149e 0x17ac0e58791056a))) (q (q (w 0xe402f80a70a22 0x23f41aa403981a6 0x17c01c813701a7 0x39fc0004039814e) (w 0xd5c01c88aa80bf 0x72429c41cb814e 0x72c4558039014e 0x72601c87a90072)) (q (w 0x860eb80210001 0xe405385791065 0x2d244b140398392 0x138c0a48cdf198a) (w 0x31140f38b4a814f 0x2514473871f0896 0x12b433b86750cfe 0x1d5c5a541c9885a)))) (q (q (q (w 0x239c4a287150896 0x5ac0358dfd0e06 0x1c6c08080f30392 0x5242a984ad085a) (w 0x239c3b641c98072 0x341421a86d30962 0xcf42ca865313e6 0x1ce4002821f0932)) (q (w 0x1b40388149187a 0x3411d8bb68397 0x1b2433f8a1b02ce 0x1b40e5871f0dba) (w 0xad40a4800500e2 0xcf438f821e80db 0x1b40b58a3d0cfe 0x724411887b0e72))) (q (q (w 0x2b2c01c85530292 0xbac194406d8002 0xa041c1826715da 0x207407480df1706) (w 0x18bc2d9862d0c66 0x18fc16a853b0ffe 0x35ac38985890812 0x15d45a540e98a76)) (q (w 0x30d407486830822 0x21cc4128bd90a76 0x2b2c01c851100da 0x14e42f58601149e) (w 0xa7c1fc406d8002 0x158c10b865881d3 0x23a448a86270b42 0x221c29d8a690da6))))))) (q (q (q (q (q (q (w 0xc9c0c886070af2 0x2b2c01c8885104a 0xdd20e4c5390bd6 0x1a0e5c90115de) (w 0x2c7400287d90fc6 0x2f0a003c2b5072a 0x2c745d341e79b86 0xe400380e9056a)) (q (w 0x1b40e485391596 0x3912003c0010322 0x245447883011a22 0xd7c36986d511d2) (w 0x1f4210fc607000a 0x2b2c003882315c6 0x403681c90a72 0x3a45e240078322))) (q (q (w 0x161c11d899684eb 0x8b211dc2b50292 0x8ec3ee416982d2 0x724003863b104e) (w 0x293c565803900da 0x85c4cb40078002 0x18c4162806d856a 0x34c09b88270c7e)) (q (w 0xe8c1aa85e108ee 0x286467641c98bd6 0x6440358b3907c2 0x1c5433f890502d6) (w 0x20cc4118ba30e3e 0xd5c232803917b2 0x11dc26c80d3026e 0xe8c56583550bc2)))) (q (q (q (w 0xa8c065422d8bd6 0x32a11dc2990b72 0xb146608241053a 0xfb402c80910476) (w 0x79c61b83bd04ea 0x27941d485230a4a 0x11dc11681c9064e 0xd541d180d30bc2)) (q (w 0x2b2c01c8163000e 0x42f58601149e 0x96c00f815a800f 0x34c4f283a9150e) (w 0x58c2f58355086e 0x196c0b241c98072 0x16845ea87690cfe 0xef4035805b058a))) (q (q (w 0x117416080ed074e 0x136429085231cbe 0x32fc4cb422d924a 0x16c1de84270cb6) (w 0x97c2dc82c5042e 0x65e1d38017032e 0x8ee3038d150ce9 0x117424e812d032d)) (q (w 0x6c35684c30bba 0x724116895d074e 0x1fc19381911596 0x452785eb000e) (w 0x130c00f41978072 0x25740cb82c11cbe 0x65e0008007124a 0x20a43df833f13e5))))) (q (q (q (q (w 0x1d8436e88f109fa 0x2bc117422d8ed2 0x183a120c2c5081e 0x8b43134275867e) (w 0x9042d0822d8c0e 0x397c24f85210996 0xe40b182c10122 0x1be403f8a4f1596)) (q (w 0x106c1de83270322 0x132c1164091873e 0x8b2120c5a1093e 0x222c3dd8319068e) (w 0x594142814904ce 0xbbc176812d013a 0x8ec120845d01da 0xb0c16285a10b6a))) (q (q (w 0x1ac04884a900b6 0xfcc20d839f077a 0x2574492859d032e 0x17ac3008039000a) (w 0x64400986f900fe 0x2b2c00381c9064e 0x4bc1bb40918002 0x17842f586831bfe)) (q (w 0x804714409d8876 0x520cbc4210836 0xddc2c484c9073e 0x10ec0cb8683013a) (w 0x4c04885e10872 0x1c0008acb0bd6 0x20fc46f88908123 0x15e41748894813b)))) (q (q (q (w 0x23c44a5862103ea 0x32fc1b386d50db6 0xd417b832b013a 0xe141f283bf00d6) (w 0x39bc1ca839f002a 0x2b2c01c83770b12 0x10e42f085e5093e 0x115422b843b086e)) (q (w 0x2b9c1dd409d8026 0x5470741c9874e 0x11540e4809c83eb 0x2e2a04ec5eb0bc2) (w 0xdd2116c45f0026 0x58c0ae423b8026 0x164469242418072 0x90452a42818f7a))) (q (q (w 0xe0411d801f0922 0xe7c1d183a7045a 0x20fa116c09d124a 0xa0624f84c70502) (w 0x209c142c3870d51 0x221214ccbc91596 0xa7609b814901a6 0x146c4cb85c10d9d)) (q (w 0x1b245a482170ed2 0x103413e8191058a 0x122c3e8801f1672 0x34c5cb813709b2) (w 0x2b2c01c8bd9104a 0xe1c1c0849f0bd6 0x33cc419427d9792 0x22f447a87c2853f)))))) (q (q (q (q (q (w 0x119412042a38afe 0xb0e42d8a428483 0x8bc0df825517f9 0x16c45be82c50372) (w 0x6d400f82c30322 0xa6413e82410caa 0x5c5e4811b0702 0x27424f8acb0072)) (q (w 0x36bc15b41b5845a 0x1c56586f9093e 0x31c452041b98002 0xb0437c8bd9104a) (w 0x17ac5278acb0072 0x144c63d4241924a 0x31c402c848b058a 0x209436880d3172e))) (q (q (w 0xe412080e917b2 0x6e42f589251596 0x2440da822d013a 0x265a074c001000e) (w 0xb1444282170292 0x100c2028b97056a 0x209c01c83e50036 0x64473887dc8373)) (q (w 0x22142d085b104ab 0x6c15980d3058a 0xe043be805900b6 0x6e41da84a9077a) (w 0x1be444a405b904e 0x209c391805b0502 0x249411681b501d2 0x1c0008acb013a)))) (q (q (q (w 0xa14705405b8122 0xe204ecacb104e 0x16437440e9853a 0x10dc0698c711872) (w 0x18c39741b58bd6 0xad412a41b980b2 0x116c1c0801b0b62 0x159c16285e10b42)) (q (w 0x6d444288270bd6 0x209c036809d1596 0x2492036cacb01d2 0x1b42c487230bc2) (w 0x84a036ce5f1596 0xe9c036409d8712 0x180404e8e5f0e46 0x386a036cacb0bd6))) (q (q (w 0x136c1518d91000a 0x1b6c38f851d09c2 0x4b40b3867d0cfe 0x3a601c814901da) (w 0x178421c83e30ac1 0x2f620dac45d08c6 0x147a074c03901d2 0x23e433f871f180e)) (q (w 0x1a540d142138072 0x18ac28d83610ed2 0x24142d08b490da6 0x13643e882c50322) (w 0x2e5c6388241026e 0x84c412843701a6 0x4b465480e90f62 0x10440da80ed05de))))) (q (q (q (q (w 0x17ac72f86011596 0x209420c821281d3 0x1f9a0d1c7710f62 0xad454287ad067e) (w 0x5240b28675064a 0x2b2c01c81a317b2 0x164076812d01a6 0x12a41de8dff00d6)) (q (w 0x1b456580e90a7a 0x1b41bc858880db 0x17ac300809d1cbe 0xe9c11d406d9596) (w 0x16c72f809d00da 0x17ac30080070122 0x1dd2003c0011596 0x162c3ee405b8c62))) (q (q (w 0x181c13a87ba80db 0x27615a821e8123 0x2aea069c33f0f75 0x6c54940e9893e) (w 0x133457784c50347 0x68e00f81a2836b 0xc02109c14102d5 0x87e2e885cb17e2)) (q (w 0x12dc1be864914e1 0x9061528996845b 0x1eea0fac01b03e9 0x28ba12ac8911752) (w 0xcb432642758b52 0xa0619689da84fb 0x10145ed83e10345 0x134c6bb8229077a)))) (q (q (q (w 0xe8c1ab8b5515ee 0x40c58f422995ba 0x21d40f78872850b 0x127424f865b050a) (w 0xdec1c38441009a 0x8a42f58a250346 0x2fe4318862d1922 0xc446bb86890a76)) (q (w 0x2b7400382db149e 0x136009803902c6 0x1341c187eb1859 0xe40b183111aee) (w 0x18fc56e800705b6 0xb5c30b404d949e 0x52427188da850b 0x2144647425584aa))) (q (q (w 0xb6c01c883f110a 0x214417e4299800e 0x196c14c81ef1122 0x18bc1f080dd07d6) (w 0x3a042b386ad042e 0xe400382c905b6 0xa762208a4f0bd6 0x21442c8855d0a85)) (q (w 0x224444387bb0547 0xa8c3de42b385b6 0xacc1ec883f112a 0x37424e83eb093e) (w 0x18b431786310c32 0x58c188863f17f2 0xe400382c905b6 0xa8e22085eb0c02)))))))) (q (q (q (q (q (q (q (w 0xa8a15bc11907d5 0x1341c9829d0746 0x4600f8011149e 0x116c22f809f13cd) (w 0x27e22085eb0c02 0x21d444288991239 0xa8e5488872853b 0x1c01c853903de)) (q (w 0x641218c7a8587 0xa76161829c85af 0x58c2a9831105ae 0xb0e00382db0072) (w 0x7c1428011013e 0xa72008c5eb0c02 0x27e00380390aa6 0x18fc04f83a307c1))) (q (q (w 0x1341618393002a 0xa162f58601149e 0xa7615983d90531 0x127c01c80070592) (w 0xe2421c845b0256 0xe8c1d3823b002a 0xb6c1888011009a 0x58c2f58601000e)) (q (w 0x39da00ac2850072 0x159c1158243188e 0xc441428015189e 0xb6c01c81630022) (w 0x462f58601000e 0x293c0088c910c7d 0x5615188848023 0xf840c8872b0fb9)))) (q (q (q (w 0x1c01c883f18a6 0x1cac3ec428589b2 0x220443183e10322 0xa8e26c80070072) (w 0xdec33f8b590775 0xb0e28a85170e3e 0x40c16184ad12d1 0x104420182850546)) (q (w 0x11dc5e2813709b2 0x17ac04f83a312ae 0x17840268039000e 0x90c18842858022) (w 0x103420182c5077a 0xe400382db02c6 0x17ac1d184770c02 0xdcc63884168547))) (q (q (w 0x265461c8c6101b2 0x375c1f0848b0322 0xe8c4ab84770546 0x17840f880070bd6) (w 0x127c263829c8587 0xa7601c80070592 0x225216bc49b110d 0x1c9416b83d90936)) (q (w 0x117407682e10d72 0x30412581f3053a 0x1f41de8069177a 0x178416483110456) (w 0xb0c2f586010a6e 0x25641bd83a7009a 0x375c142803902c6 0x1a6008800705b6))))) (q (q (q (q (w 0x1ef42c88d570a85 0x30615983d9112a 0xe40b1815d00d1 0x1a600882850586) (w 0xe400382c90181 0x7bc25a87ba8183 0xadc0aec2990182 0xa7422d8c6106e6)) (q (w 0xb6c01c81630622 0x1a42f58601000e 0xb0c2f081f11bae 0x1a60268011050a) (w 0x221c3bd83391a45 0x7c6003803903de 0x30040f881ff1109 0x18fc2d882c50486))) (q (q (w 0x58c421849f0622 0x180401c800705b6 0x1341618a4f0bd6 0x441428069073e) (w 0x18fc11585c883e3 0xe40b181f10622 0x1804527800705b6 0x1a6034839f0bd6)) (q (w 0x17ac300815d0621 0xe40b1804d0586 0xb6c142801100d2 0x7bc4484069800e) (w 0xb0c034883f02bb 0x1c01c8011050a 0x7e41d1815c8023 0x20fc01c800708b6)))) (q (q (q (w 0x572034c0110702 0x1c01c8069086e 0x16c23b4069907e 0x90c00c82c50bc2) (w 0x1a429c83a31432 0x442f58a4f0c02 0xe40b185eb1c02 0x30da034c00705b6)) (q (w 0x5761c08c3907ca 0x6600c82431431 0x37412a862f0321 0x10ec65d80ed0232) (w 0x21c2b3823b072a 0x15452780390486 0x6404f83810392 0x3762f5801115ba))) (q (q (w 0xce415c85910b7d 0x104421181ef0ef6 0x27c1c080dd077e 0x1c02a85a10032) (w 0x2b7403480110072 0x127c26780c080ab 0xe040ae80c188b6 0x3760348011009a)) (q (w 0x90c16286310a1d 0x27c1d18a1908ee 0xf1c2f585e101ba 0x293c56e80110796) (w 0x1540f7888681bb 0xe456e80dd0032 0x156008804d000e 0x5240348673000d)))))) (q (q (q (q (q (w 0x15601c8055110a 0x4402a801915b9 0x90c02d82c48033 0x441d18a1908ee) (w 0x17ac3008a4f0bc2 0xe0406040558032 0x642f08055013e 0x460348011009a)) (q (w 0x4400382db1c01 0x462f5803902c6 0x1c19c8c8f0071 0x238a00cc01100fe) (w 0x64439804d93b2 0x1fc01c80070672 0x37bc2dc40198022 0x1f41e78111058a))) (q (q (w 0x210c3b583a70456 0x2d3a02ac4cb012a 0x253436087bf11e2 0x1eec076800b0f0a) (w 0xce416d8055030e 0x1fc193819113c6 0xc4401c80070022 0xe40b1801915ba)) (q (w 0x68a005c00705b6 0x27940ae84370546 0x90c23340198022 0xc9c1888c4b0322) (w 0xe40b185eb0c02 0x645dc800705b6 0x444f281e70452 0x11b2003c00b0746)))) (q (q (q (w 0x37a45a5400b9bda 0x2da44658d5a8023 0xe619c81868033 0x1e7a02ac23f1111) (w 0x37140da405b8ad6 0x2034c63b100a 0x245c5a7409f8616 0x21e206ecb8d0183)) (q (w 0x1f0448c8e63090a 0x40038a7510a2 0x34a4666415d80fe 0x1e5c49689a10f6a) (w 0xb3464f8007011e 0x64618586010bb2 0x1f43bc8e5f0e61 0xe541de8bc3011a))) (q (q (w 0x52410f88d108e6 0x168c02d8d650122 0x1d8c38287690dba 0x228a048c6070c52) (w 0x6440488b19169e 0x1494314876111e2 0x327c16685230a42 0x1c303815d1282)) (q (w 0x2832048c07f09b2 0x1eac3c38543129e 0x57619f808f011a 0x220a0c8c0071b6d) (w 0x1e1c08882b90e9e 0x220a0f7c42719ae 0x7bc1df83870252 0x327c00082c902ba))))) (q (q (q (q (w 0x1f2c19f8191115a 0x24603f83270122 0x4a604784bd1341 0x221a0aec9ef0001) (w 0x7be456879f0c0a 0x22dc3d086051111 0x327c16681ef0ad6 0xc9c003800102ba)) (q (w 0x30446741ef89b2 0xb7c6a487aa8183 0x3046db41f191c6 0x7c2060c339000e) (w 0x2d143f441f18592 0x148c09441f98592 0x4a6187893103b2 0x39d44ba88ed1105))) (q (q (w 0x250c0fc4229864e 0x2f4a0f8c32703e2 0x14840f88883054e 0x22b46dd82290bf6) (w 0x7bc06083390bea 0x4a419384d900fe 0x394c43c41f18122 0x228c3d080ed0206)) (q (w 0x4a40f88a75030e 0x1c0f783390182 0x24403f84d9064e 0x3064b28d648123) (w 0x176449685291841 0x358453a8a630002 0x1c242856b0f3e 0x327c53a80008253)))) (q (q (q (w 0x20fc00384850252 0x327c02d41298a22 0x1c3d08a750002 0x211c3df418780fe) (w 0x327c478856b10ee 0x189c000815d0ec2 0x1fc30385a314ea 0x222448d87e083df)) (q (w 0x40ae82cd0f82 0x33d46e4415d800e 0x216444441f181da 0xb6c0f8898d0fc2) (w 0xce4003830f10f2 0x61c0f7887902ba 0x4a6003812900fe 0xd74485803d1675))) (q (q (w 0x1b8c56b80070bda 0x268201ec30f011e 0x242c2d780670a56 0x1c22282a7049a) (w 0x576498808f061e 0x23a4000890f1125 0x22b43698c9f131a 0xae403f8d2306c6)) (q (w 0x1f2c3f4833f0976 0x1fc0ee81d90f0e 0x61e0ae8883061e 0x201fc03f075d) (w 0x15a464f81ef94c2 0x1fc0ae870b00ca 0xc3c04786e30f6a 0x5760c38ad701da))))))) (q (q (q (q (q (q (w 0xf40ae800f007d 0x1eac047818715ae 0xc9c003878f0252 0x132c308403d8122) (w 0xd843ae8c96807f 0x4a607680388123 0x30ec1df843b032d 0x1efa0aec3870222)) (q (w 0x8040bb41878ad6 0x215441341778346 0xebc00781b683e3 0x117c2ec8c1515be) (w 0x6de1b48387000e 0x3b44bb83391b2d 0x119441187ed036e 0x7e635f81ec836f))) (q (q (w 0x8a62f684370d31 0x1c2f485030541 0x8fe49780008477 0x29fc62485970ddd) (w 0x182407a8105158e 0x1d0c62f86210b96 0x19741648345154a 0x90e3a088f10e92)) (q (w 0x90c3a183f515b1 0x95639f88e7068a 0xea142c12113d1 0x251465b861b0a82) (w 0xc0a01dc42d11e2 0xbc01d85cd0f66 0x5cc0f4814d032a 0x25143a486c9095a)))) (q (q (q (w 0x17dc39f88e70e82 0x131c59c8cec8077 0x33b20a6c437099e 0x3024210841b0222) (w 0x88c0af41959062 0x13ac1cb415f8442 0x1b4472f820e8533 0x289401a859b0992)) (q (w 0x32a429d83bf0a92 0x30246be8195070e 0xe74333429d9062 0x2e627580b88547) (w 0xed41df8deb1825 0xe1c22d843b0bc2 0x31a44f686d0854f 0x318a159c4371976))) (q (q (w 0xe04159845b00b2 0x2ce42f88ced185e 0x20a2159c3e1086e 0xa7c63242b78ad6) (w 0xc4c1ae42c38f62 0x5c007813303b2 0x1e440a08c548267 0x20943d88133184e)) (q (w 0xa645718773104e 0xb6c22286070bea 0x1c53a882a8267 0x2d72099c1331062) (w 0x23a407342cd8282 0xcf433b8675094e 0xb3439c8167165e 0x4b414f8b5c81cf))))) (q (q (q (q (w 0x3b40a086730002 0x1e4401c8976859b 0xb5e41180ed059a 0x39a0f5c1eb0001) (w 0x20c4003882b0282 0x3b4416881f016e 0x4cc00040e785ae 0xb0c0738791023e)) (q (w 0x47c0f740e785ae 0x1ec20f7c0ed0267 0x20c40f782c390da 0x9cc015870c83df) (w 0x2fac0d884510c42 0x1a1c4a288f10296 0x1b4c36a81af11d2 0xd842e685cb0c16))) (q (q (w 0x1b44413804514ba 0x24ec0898123127a 0x3b4416881f0002 0x1c41585f5106a) (w 0x12ec073829f03de 0x3b414f89dd0f62 0x2cba015c0ed0266 0xc9c4184133895a)) (q (w 0x20b440f80b703df 0x1e440998827106a 0xae07680e70056 0xce4096c12d0001) (w 0xb344114133853e 0x267462f42738056 0xd843c886d512ee 0xac411813304e6)))) (q (q (q (w 0xf443e8402b81da 0x2cbc0af8ab284e7 0x23c45ab87d1059b 0x147c38f87170d92) (w 0x1c415882d103e 0x20cc41184ad1532 0x124011866285af 0x6b40b3816d01ae)) (q (w 0x12633f868d0362 0x1bfc3ad8a9b17bd 0x1ec414f8c750092 0x58c41984ad103e) (w 0x260436d8d408093 0x2a641b784870cfa 0x350435740d7895a 0x2d5c38f8a990306))) (q (q (w 0x73a0d6c4ad0eb6 0x634054813f0d1e 0x1a143578d0f0da6 0x3cc0c184a1035a) (w 0x1d6c5d18b5701ae 0x12b454c86ff0e3e 0x1b245b882cc8153 0x1f44054c0a90dba)) (q (w 0x104c20c8049033e 0x20ac416881f05ae 0x12b454c83d5000e 0x9ca024c8231066) (w 0x60e256813f8c0e 0x63625685c306c1 0x63414f83390041 0x20cc25686610ee2)))))) (q (q (q (q (q (w 0x124010c8230f22 0x195c36a8c9a8093 0xe0461c849f031b 0x10dc65d813301da) (w 0x20d41d282b2835b 0xd843698915171a 0x4bc619847f09b2 0x32ec09981ad0002)) (q (w 0x20cc3f68049086e 0x3622024c0071056 0xd8441286d70abe 0x3b409989770f22) (w 0x27a43d84133888a 0x73e0998ba5035b 0x19fc4738b410cdd 0x20b40e7871f0e2a))) (q (q (w 0x20ac1ea8149187a 0x20cc6ca8825000e 0x2b7a0e7c049104a 0x73c3c88cbb0bb2) (w 0x20cc02481330002 0x31dc0118a7e8267 0x2e940d88147027a 0x1c5c345816702da)) (q (w 0x3ec32b86450cee 0x1b6c64d413d896a 0x27a40768d890cfa 0x20b440f813d0f62) (w 0x6320a3c33907aa 0x1ec20d8c339096a 0x51c3c881b1050a 0xce402587d0828f)))) (q (q (q (w 0x182426d8b328097 0x3d4082804b193a 0x1c415882d096a 0x51c1ea80ed035a) (w 0x1244198133104a 0x10b464587d08097 0x12c4118833095a 0x2024c049104a)) (q (w 0xce437d404b823e 0x33b42868d5281eb 0x35a082c7ed0e5a 0x1c7c5ab851907ee) (w 0x19fc1eb894511e2 0x2c7c0b380110cee 0x20b440f8105026e 0x4fc41a4011895a))) (q (q (w 0xac3e840d78022 0x107417f402b9066 0xfec181411f8c0e 0x47c41a8105026e) (w 0x23c45b08b5702be 0x1c7c38b86dd0d92 0x1c415882d103e 0x12b406b81e5095a)) (q (w 0x47e20a843281af 0x1e44256805f0672 0x35e419804901ae 0x4ce41981831045) (w 0x179c39485370ab5 0x16940af80e30d8a 0x2a6439c815b059a 0x8f41ca813702c6))))) (q (q (q (q (w 0x120c285861307c2 0x20b440f8b3919da 0x1f442f680071056 0x33b41f980a881c7) (w 0x4407e80e3087a 0x20d454c8021020a 0x12b406b87d10266 0x20cc416881f1046)) (q (w 0x4602480071056 0x184c3968ca50da1 0xacc5e08ced074a 0x10dc5e88b390712) (w 0xac2f680110cf2 0x20ca010c0070092 0x444ca849f027e 0x4601088350056))) (q (q (w 0x28aa010c2d50001 0xf72024c6090946 0x12b464540a9895a 0x84430040d7885a) (w 0x42fa893b036e 0x223206bc0d71046 0x38e2728a490732 0x52407184b51579)) (q (w 0x20ac40f80d70f22 0xa2c15b40d7800e 0x11c438188f10082 0x20b424f84b1193a) (w 0x12416d80071056 0xce46a780ff01e2 0x1046068d168083 0x2a441183390286)))) (q (q (q (w 0x6dc15b404189ca 0x35c05480410f22 0x1c41587d109ca 0x20cc0158011104a) (w 0x1062b888788057 0x93a054c15911dd 0x206bc24b05de 0xc3400040e3869a)) (q (w 0x4ce1788000820b 0x209fc2f50001 0x49c000414785e6 0x60e17b8000824f) (w 0x4c20d6c2f90001 0x44c000413185b6 0x46e08d80008227 0x2091c1230001))) (q (q (w 0xbbc000412f825e 0x73e1848000836f 0x2102c2050001 0xd2c000421185a6) (w 0x81e1038000847b 0xc52105c20b0001 0xb6c189427385b6 0x83e16d820e850b)) (q (w 0x2145c2db0535 0x2a5c000429b9422 0xade57480008567 0x2166caf10001) (w 0x249400042d395d6 0xb5e5b6800085ab 0x2170cc990001 0x260c00042e998de))))))))) (q (q (q (q (q (q (q (q (w 0xbb6591800085d7 0x2004c0090001 0x2eb400042ef8aca 0xbce5c5800085e3) (w 0x29e217accd30001 0x25bc00042f785b6 0xbf6693800085f3 0x2184c9850001)) (q (w 0xb6c6f1430b9ad6 0xc4672f8000861b 0x2189cbc90001 0x39bc0004315930e) (w 0xd1e71980008633 0x1bb208bc1170001 0x39e4000434b85b6 0x9ee16d827a869b))) (q (q (w 0x216dc4a50001 0x214000435596ea 0xd5e3d78000810b 0x20dfc1bf0001) (w 0x35c000435d966e 0x113c2e88aa68003 0xdda014c029004e 0x21e206bc43b0f9a)) (q (w 0x19ca1b1c87f000e 0x14ec2a3437982a6 0x233c1fe84fa86fb 0xb8a1c2c6070c4e) (w 0x19743a081090062 0x133c0d140318e92 0x66c1504397898e 0x181c4e8419d833a)))) (q (q (q (w 0x88415589668753 0xf462b988248763 0x17da1ecc08d1801 0x1452121c4b50486) (w 0x252c12184e104aa 0x17dc3a187470b0a 0x90e1a28005096a 0x1e9a12ac56b0f41)) (q (w 0x1fc46243dd864e 0xfe62aa8ca287eb 0x20c21fdc7851299 0x15ac45943fd93e6) (w 0xf6645483d90813 0xff41ec86510f05 0x39f4310875b0dba 0x22a42c8852f093e))) (q (q (w 0x19421ecc7c7067e 0x35c22e43fd8daa 0x20c41c48e7d01af 0x102459483bf1802) (w 0x350c00983d903be 0xfd41fd88a90f0a 0x2cc594879483bf 0x17342a183108167)) (q (w 0x23c4310861d093e 0x21a432886d5133a 0x2ca4418808700fa 0x22a42c880b30f06) (w 0x1172059c7c7067e 0x106c73e874b0872 0x1e141ee80b303be 0x22ca059c3f507f6))))) (q (q (q (q (w 0x15e4418856b01ae 0x4c05984cb1926 0x27ca059c3fb1152 0xc9c05940d78e9a) (w 0x77e20d8ada8167 0x8f6108823d0305 0x14d21c4c9651565 0x1a9c6428ac91a9a)) (q (w 0xc642f08ca287b3 0xed41df805d05e6 0xcc4425405d8626 0x11dc2f08c908663) (w 0x47a1eec3a30be6 0x2d2424643fb8962 0x127c47083bd0f2a 0x29433144098282))) (q (q (w 0x5940ea8341008e 0x1a4c62d81fb05be 0x1b1c0c2899d0cfa 0x3ec65c8a310d82) (w 0x2c9420184090592 0x1f943ba84c10282 0x136440988671172 0x1f1c28886230916)) (q (w 0x11e4478bd11152 0x1f940a089f502c9 0xb242a186bb0cfa 0x21a41d283b4814b) (w 0x2314052811b05da 0x1164076888f07ca 0x19d44748c94814b 0x16447781651166)))) (q (q (q (w 0x50440983cd159e 0x2e7465c418580d6 0x1ac01981850236 0x1f9420183b70282) (w 0x1164052874b164a 0x122c447881301da 0x231c65d84fe814b 0x223c21b80a5008e)) (q (w 0xf943a540478f8e 0x23cc4ef41858916 0x61422d41fb896a 0x6161dd839d086e) (w 0x20ea1a0c4371671 0xdd21e6c99d11e2 0x65c1da834b0066 0xe1c0ae83210876))) (q (q (w 0xf220cbc1111876 0x21a2190cc930232 0x8e46c043758ada 0x14044058b671166) (w 0x303c1de43c993ca 0x320422e80d90e3a 0x106c28289cf073a 0x68a201c4371242)) (q (w 0x10dc4ae84030792 0x100e5e78c2e8793 0x7a204c56b1151 0x248423c801d10de) (w 0x1754630830d0262 0x11f200ec8dd086e 0x96c0ad8e590136 0x140424e409b8d32)))))) (q (q (q (q (q (w 0xdcc490826307a6 0x56e04d85d502b6 0xe944908af30035 0x11d431e86388037) (w 0x318422d815b0036 0x10dc04d85ed0be2 0x74157415b91ba 0x364490801f0a02)) (q (w 0x56c46e80170622 0xdcc0ac801a803b 0x31f408a878f08b6 0x56e46e843702c6) (w 0x96e2a98dd50f4d 0x32e2131c5531b01 0x98c3f287830182 0x6c12d8475119a))) (q (q (w 0x740f585ed11ba 0x6e11c83c902b6 0x17b400d83750dd5 0x46464983c90472) (w 0x46404d815b003a 0x237421b815b003a 0x22ca00dc43708ba 0x3604204401d9b02)) (q (w 0x273c06c8bd1003a 0x10dc00f82291242 0x7e00d84c90986 0x15ac45483870ff9) (w 0xedc60788108137 0x30621b83871946 0x4c0608d810135 0x1a642eb80c1003a)))) (q (q (q (w 0x2c941148505139e 0x10dc00981a303be 0x7c00d84c90986 0x21ec05b87d88037) (w 0x7e440801d909e 0x2d5204dc32b01d1 0x176c09f40c18b1a 0x56e1a28af881d3)) (q (w 0xa4a0f5c7f10f8d 0x1c5eb42298b52 0x81c2a8425b904a 0xf412d888684c7) (w 0x222212dc88f02c6 0xa4e447800707a2 0x29d417789490535 0x224c30085d71122))) (q (q (w 0x96c149830f127a 0x96e44780071112 0xa6e43984ad0b75 0x2212157ca63111d) (w 0x21ca177c25b0b76 0x22141778ca7095a 0x206412d82af0bb2 0x222212dc25b110a)) (q (w 0xaba177c0070ad6 0x96e12d888f12ea 0x2242074c0ed01d1 0x15cc444425b84b6) (w 0x96c14942af800e 0xce422489f884b7 0x17da07ac4ad01ea 0x840a340b98172))))) (q (q (q (q (w 0xa4e58b825a828f 0x2242188c04b0301 0xcac170804b01a6 0x209415a829285c3) (w 0x96c42e836105c2 0xb860908ca28527 0xda47158c150e79 0xdd61f284d486e7)) (q (w 0xf261a284b50cad 0xeec1f3840103e9 0x10e42f083870a92 0xdcc1b48e2b182a) (w 0x80459a81a286e7 0x30ec1c381110992 0x201c1b482c100f6 0x122c1ba420186e6))) (q (q (w 0x5641d28479076e 0x30c12743d180f6 0x80c05043d382fe 0xca415d824b018a) (w 0xa841e9817506b2 0x123c2f186410516 0xc7c512848b0922 0x19403380610852)) (q (w 0xeec73283e506ea 0x38ac2fa8d7d0e6e 0x1ec31b8ca3056e 0x201c1b482c10402) (w 0xe1c1b982e11876 0x231c3a981fa80cb 0xa8444e87c7118a 0x13944aa40a18bf6)))) (q (q (q (w 0x1f1c46287e50792 0x3b405081a1113a 0x190405040c584b6 0xc7c24580c50c02) (w 0x328c15b84010346 0xf4403d8637093e 0x201c1b482c10402 0x1044032838705c2)) (q (w 0xeec1b98c3b07ca 0x201c1b482c100f6 0x1ec1df838706e6 0x201c1c383690582) (w 0x10e40fa406586e6 0x2dc3ee407b8876 0x3161d383b88143 0x15420bac0b70fb5))) (q (q (w 0x1c620d0c8f117de 0x4645c841f5868a 0x231419c80d68233 0x116c0768acf093e) (w 0x178408c8ca30256 0x133c512412b870e 0x83c1198acf1352 0x28542a4803504fe)) (q (w 0x1552095c3870256 0x4ac0968ca313d2 0x28343ca412b870e 0x19f436d833713e6) (w 0x1f1c03580fb02da 0x7ee03287a70256 0xae456782d9037d 0x20c43ca8087040e))))))) (q (q (q (q (q (q (w 0x80e03580650f4e 0x2da405f81a71ab5 0x1b6c2af86691296 0x106415a86d70db2) (w 0x6943358d5a834f 0x2fa0d2c4190352 0x6433d81ab0cd2 0x69c50681a502da)) (q (w 0xd4200cc2b50832 0xc5c18a40bf8966 0x1b2c05f41a58466 0x157c4a580f902da) (w 0xcac4f986d70db6 0x1dc43480d1034a 0x80c00c87830102 0x1ac45c8867088a))) (q (q (w 0x1943d3812b0f8e 0xea4462401983f6 0xb240528913118e 0xc4c06c888f086e) (w 0x1f1c03287a7070e 0x223c5e882390256 0x11c60740818032 0x8e401980810582)) (q (w 0x1e9c00c888f17a2 0x17200cc12b00ca 0xe1c71580330262 0x4440ef812b00ca) (w 0xfe2019c019113a 0x22741c3803317f6 0x195c1fe40198032 0x127c03287a701f6)))) (q (q (q (w 0x10ec462834508b6 0x64189812b0f8e 0x35c3ca4033870e 0x1943d380fb0066) (w 0x23141a2845b093e 0xc4c09587c70876 0xb0200cc3870032 0xce5e882ed0236)) (q (w 0x11e459853b01d5 0x38ac08881df00b9 0x10ac5604081870e 0x296231845b01da) (w 0x2fe36d871f1c35 0x8e444783870149 0xeec1ca80650f4e 0x11a052c019070e))) (q (q (w 0x34605283870ae6 0x20c413183ef144d 0x641c380a501a2 0x4bc10a886881b3) (w 0x9e40c181bf0002 0x178c1f7859f051e 0xe1c1038263142a 0x34441840018032)) (q (w 0x168c49c40018002 0x5244cf40d189c6 0x22cc3d388b910ce 0x4b40db87c71952) (w 0x223c03280d901da 0x20c206cc0010472 0x101403d40eb8e8a 0xe9c64483b9052a))))) (q (q (q (q (w 0x17641c38e2b0632 0x81c50a407b8876 0x1e34230807b01d6 0x400c838701b2) (w 0x1ec0ae889c80f7 0x600c8e2b0002 0x227408881df077d 0xdd203dc019070e)) (q (w 0xa8206cc3b707c2 0xefc0c283750c82 0x641c385f10746 0x4f2075c07b0a22) (w 0x3ac06c40f9823e 0x219c1c380f9111e 0x6445c80650f4e 0x231403d85110002))) (q (q (w 0x254a06cc19f093e 0x98451580490556 0x22e44338a991a36 0x223c03d88c5023e) (w 0x1f1c1cb83f30682 0x3872024c49f01b2 0x199206cc2830d96 0xce402440eb9442)) (q (w 0xeea024c001118a 0x22cc068888f073a 0x641c38a250a76 0x231c24f88c500f6) (w 0x6626783970092 0x24540238b311719 0x643e389df0ea2 0x41c38049118e)))) (q (q (q (w 0x126200cc8c500f6 0x64052404781b2 0x6541c38e2e8033 0x1262fa829d1812) (w 0x1cfa03dc20b0305 0x12441385f71c22 0x34619c8860814b 0x2e441a814d05ad)) (q (w 0x209440f882d0fa2 0x12441380d1014a 0x1d2436e85568093 0x20cc02482c2814b) (w 0x4400d88268093 0x14b2008c0491062 0x18ec41a40f983be 0x109c14f852d0122))) (q (q (w 0x20cc003882b119a 0x18ec15080f8823f 0x32fc58e88350bd2 0x20940038833023e) (w 0x1f4402488310022 0x4f60a98e088257 0x20cc14f834f03e1 0x14443e8812b0996)) (q (w 0x4441280491062 0x4ac01588268257 0x19b2095c0491062 0x1c1462f82dd140e) (w 0x1da43b182230cba 0x20d430388cf143e 0x444128445105a 0x1c415812b09b2)))))) (q (q (q (q (q (w 0x20cc02488310672 0x58c11f83270592 0x124418802b104e 0x13643028834829b) (w 0x1e4400888250256 0x209c1938833029a 0x4602488310056 0x442908523054d)) (q (w 0x124418802b104e 0x1c6cc40118256 0x126024812b9062 0x4602480111051) (w 0x24ec0258c1d0699 0x39c3e8404983b2 0x76c65f836481cf 0x209432d88d0829b))) (q (q (w 0x26424b8ced0a0a 0x7046b28771119a 0x1e440a680e7038e 0xcac14f83390092) (w 0x20c40158091104e 0x1b7400888230ae2 0x2e343b187050ed2 0xac41840919066)) (q (w 0x33b20a6c57101cf 0x19c429688e51c1a 0x20c20aec5070be2 0x154c0ae416d9afa) (w 0x61605b87d082bb 0x154c0ae863b02d9 0x5344138091106a 0x209400181ee82bb)))) (q (q (q (w 0x20d40a6882702ba 0x24600888230122 0x20c20a6c3390755 0x208c256800717c2) (w 0x3d45f9415d8022 0x6561348a2c82db 0x7b4001815d104d 0x208c0038831104a)) (q (w 0x1a0c5dd41a58022 0x17cc29d89e503be 0x5c5dd41a78746 0x11bc21440178be6) (w 0xeec70a8405006a 0x1a0a01ac38b1786 0xd436881c907c6 0x2d542f9853b002e))) (q (q (w 0x20ca00bc1a70746 0x6940d3882702ba 0x120201ac0911056 0x14ec26c843d1ada) (w 0xd400b83a30be6 0x2722048cd7d002f 0x20cc31f811f197e 0x5c415803509b2)) (q (w 0x20c42f685fb0c46 0xac0f840178122 0x5e00b80911062 0xd40018d95104d) (w 0x444118017104a 0xac19388268123 0x20d2015c0911062 0x5c412802b1a1a))))) (q (q (q (q (w 0x246c0f64017806a 0x28cc028890c8057 0xf5c080836a806b 0xdba028c44b089a) (w 0xd92048c45307ae 0x1d2436e84df0816 0x17dc3a088f116ae 0x20cc1ed8b610fa2)) (q (w 0x127c40f882d07ee 0x25143a486dd002e 0x208c2fb874111e2 0x5c24f85190022) (w 0x147c2fb87471296 0x1d1c4a58017093e 0x2a3c0c1411f8bee 0x39e08f80e682bb))) (q (q (w 0x1243c8814911a1 0x2c34195829f0672 0x1d843b188f10e0a 0x20ac00b849f11ee) (w 0x20c40f88607000e 0x7b407388270006 0x8da024c0111046 0x7b4216894511e2)) (q (w 0x47c3b088fa823f 0x181c00b849f0a7e 0x13b4003882b03da 0x20c40f8804909e6) (w 0x209c00888230006 0x69c6be401181ce 0x39c4138011104a 0x10fc03b83768093)))) (q (q (q (w 0x24c34c81e7077a 0x1dc414f84c5036a 0x1b744788d65161a 0x14a431387690ec2) (w 0x17b42fd85210a4e 0x181c2d180491062 0x20ac00b849f0fda 0x209c0088825034e)) (q (w 0xc5a03bc83301ce 0x209c03b8835064e 0x1314676407781ce 0x39c4138017099a) (w 0x207c4168184834b 0x1dc4c688311066 0x1de3c88011104a 0x17b44c680ab0bf5))) (q (q (w 0x1dc0738011104a 0x2ac02488308157 0x1b441c58c408093 0x2c9420d892102ae) (w 0x12426684c5034a 0x444128077016a 0x1fb400b80e7104e 0x20a4604812a8023)) (q (w 0x138401d40118022 0x1cfc4738bdd11a2 0x17dc3a0894503d2 0x3f469b401783da) (w 0xee0f684bb085a 0x1263a5800719b5 0x1f6a03bc5010e95 0x1932055c8731552)))))))) (q (q (q (q (q (q (w 0x33ac51940e7806a 0x2b0a07ec8e9122a 0x11e2095cb4f122e 0x182412e41858126) (w 0x69e68985f6834b 0xc0409d81450c85 0x1f2209dc26f0d2e 0x4ea0d4c7f9051a)) (q (w 0x17dc3a486c90cba 0x172c38087408277 0x1cca0d5cc670bee 0xb2409d41bf8746) (w 0x42e08585f68277 0x420f7c2510021 0x8409f41f1840e 0x316473b41fb8226))) (q (q (w 0x51e08981468407 0x21a2103c98b08f9 0x7b2105c15702b2 0x64454417382e6) (w 0x1e603c8010842b 0x420adc60702b5 0xda01ec03d0af2 0x12d431040378242)) (q (w 0x9340084121868a 0x11941918202846f 0x9364cd8c528407 0xd4016c02d1c6d) (w 0x1c444425198aa 0x1e0c001877884bb 0x14340d142638ef6 0x18ec11d42698a16)))) (q (q (q (w 0x9be2f886708477 0xf720e5ce2d0395 0x234c0f642838a1a 0xa3655881ec8517) (w 0x1252147c01305cd 0x16ac13a40df81be 0xa5619c83cc84eb 0x42014c1010051)) (q (w 0xa7e301829d861e 0x42044c0890021 0x23c008408d811a 0x20e0418010811f) (w 0x4203ec07d0021 0x89c0084205840a 0x8ae1158010844f 0x42104c2090021))) (q (q (w 0x9140084087810e 0x73e0e78010848b 0x4204fc09f0021 0x93c0084247848e) (w 0x461258010849f 0x83a117c233045d 0x8cc15f420f8466 0xa8611988488497)) (q (w 0xfa2119c2330509 0x2c1c1b042858afe 0xaee0a082a786ca 0x15242a6827f041d) (w 0x9fe14e8600841f 0x23c1dd42bf8bda 0x22e400388ae8587 0xb862758cb285b3))))) (q (q (q (q (w 0xf3c1e388131aa5 0xc3e25683c085cf 0xdfa18bc4131c91 0x10a18cc5930b22) (w 0x1da021c2090716 0x15c06540778a0a 0x34ec43f4057819e 0x2240bf40cb911e)) (q (w 0x1a0c5e182c082ff 0x2d5429d858d080a 0x314a18fc3a30be6 0xc4c391432987c2) (w 0x3884649434d85da 0x27a41f58c52869f 0x131c3904351825a 0xd661a0834f07c2))) (q (q (w 0xe8c14183e10499 0x15f42b8808f112e 0x28cc4b2897c849b 0xdbe0038d8486d3) (w 0xdce043807d0581 0xe5623e899b087e 0x4213fc5e904fd 0x8ac162439d854a)) (q (w 0x2240f042c5874e 0x81a0f0c17d02f6 0x4cc091816f0bca 0x275a099c147035a) (w 0xeda0a3c53b0412 0x314c1c0845b06ea 0x5be1a0843707c2 0x2df41d18bc113cd)))) (q (q (q (w 0x262c17980330042 0xb540b783a505e2 0x5be21b85f11006 0xd041c083b30651) (w 0xe9402c8c2e840f 0x5bc103834d00b3 0x27c300416f8be2 0x1742eb87d6840f)) (q (w 0xc7a16ac3870c02 0x15cc04f42f18646 0x83a191c60105e7 0x1b4450420f8bc2) (w 0xd3604181808653 0x8c60f78231046d 0xa7430085e90651 0xca600388970ae6))) (q (q (w 0x21d43de8bf503f1 0x227407681270096 0x378444e41f98652 0x35542fb43ab8652) (w 0x7c40e7813f058e 0xeac0fc8329113a 0xca444e857d112a 0x7e6194889d0aee)) (q (w 0xce40a1810316b9 0xe1c107845a8287 0x1e404182c0841f 0xeae0fc88848653) (w 0xaea1d9c7770789 0xdfc41743c9800a 0xf243ee43cd8202 0x1b741e487e6879f)))))) (q (q (q (q (w 0xf243f043d18e92 0x1b8c3c943d3915e 0x5b474143d7941e 0x2fb21eec24d1b02) (w 0x1b3467843e38826 0x1d2436e81e507c6 0x1d1c4a584a1000a 0x7bc1528b1687cf)) (q (w 0x25cc5b281f300d6 0x17d41398e250206 0xf742fb87490cba 0x389c08e804287bb) (w 0x3a0c05a8dd10582 0xf741e1808f1b02 0xdfc34d81fc823b 0x270425b82710a8a))) (q (q (w 0x2a0414a803105c6 0x1d2432e87410672 0x53474140318206 0x476020811d1c4a) (w 0x53644583e70fb5 0x15c444b816d1169 0xc43ce41fd9b02 0x1fc2138c3ab113e)) (q (w 0xc42fb429583b2 0xb8e2b887f68063 0x1f6208ec11d03fa 0x17dc3a486c9121e) (w 0x47608e804083fb 0x76c1de84c50125 0x4c213808d119a 0xdec2f1815c8127)))) (q (q (q (w 0x5762c785510a96 0x18821bfc2170739 0x22c40d286ef0b26 0xc460ec8310834b) (w 0x7bc09982a5198d 0x17c404781cf06ae 0x4746c081f10026 0x1d2436e83d28267)) (q (w 0x4cc71285710bee 0xe761e48e848267 0x8c21e8c3d10bed 0x73c17e8237044e) (w 0x12b46e94227811e 0x38942b888971112 0x36040f88013044e 0x1d041bd81a0844f))) (w 0x12ec19f85f70216 0x7c429c82271c4e 0xb8c099811d1b02 0x20c0410266))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117018615964434484),(1,123703179010133),(2,67),(3,2040039),(4,990910129816936500),(5,6936836650514047664979981656702980),(6,207993875794555023565875363844),(8,792724804889280552),(9,163),(10,67707742059714627722715161),(11,2454411749613514542711185428676612),(12,136354811519096),(13,15101255893),(14,954831848600141849),(15,116556353404953),(16,12013690932),(20,102770058244427991996243973),(21,572004987136368669),(22,25388807397082652425232390),(24,4612231000715101011993),(25,1031442526463115316),(26,20804182023),(27,8301994201055870820505),(28,69827377405972),(29,47834460299289),(30,136904297979928),(31,123709353599123),(32,1148544363044741160),(33,1031405687656194088),(35,58491711198742370810111272035281084441),(36,981897982155620454),(37,86321931657268),(38,46733271146521),(39,572010483016966175),(40,56494340003892728147200714242853027865),(41,227054990180374),(42,126459139768406),(43,7674638256168252833927),(44,1108003720128438407),(45,125354526957592),(46,8449568166841968508980),(47,136903627317300),(50,15369674905),(52,1148554809277939869),(54,123153825923159),(57,22541666271249),(58,954831846989602846),(59,9150598493086072537208),(60,84121834545192),(61,8449455560357066211380),(62,9195020328),(63,16711950460),(64,125909182619700),(65,84121834528808),(66,8321925144),(67,9195003944),(68,84122371432488),(70,9731907624),(71,10268778536),(72,6896712543703496560643748416135188),(73,8302034750494611742760),(74,123709353599109),(77,121508719485053),(78,38388006864149755128520726),(79,136901613223976),(80,67704458129431496642543641),(82,25301065757),(83,69825498636313),(84,1040449725718012039),(85,963886874261626905),(86,208915598884909),(88,62871743399174749788635270),(89,9408852904616219803768),(90,1031448024155627655),(91,4612231012260845445145),(92,4686017988557764313119),(95,1069709552916413965108075053085),(96,1144041314314805454),(98,1040445876286324871),(100,572025880273756247),(101,1144050659156983928),(104,8389599285),(105,963856090553565245),(106,423355409080950803),(107,4612100382582011928596),(108,123622995624126565484666905),(110,4686036001307275018300),(111,9076816018191837995155),(113,103915459944500),(115,6287809451250094793243592747188263),(116,1112490274036547605),(117,6937277362911205783907758458003481),(122,15385615950514420883509),(124,1153045214564942042),(126,1860056473280094255),(130,136901614051380),(134,4612064349935225765912),(135,572025877857435677),(136,125909182669013),(137,84122639949876),(139,86321663098932),(140,125908376854675),(141,117107988783156),(143,1032478868691268590847188967502),(144,14020088505352818434077),(145,84122639835188),(146,1387177410411536413),(147,117108257234996),(148,81922140119093),(149,4686036000206823587871),(150,117108525670452),(151,117107988668468),(152,5756068780064155664437),(154,572025878931554396),(156,46525130010744942251767831227258888217),(157,299611715788796151500728639492),(158,47832312832029),(159,828760198978109492),(161,4612077878327770341401),(163,1040457422299242536),(166,13909808855229345210421),(173,14020097521897116704797),(174,841868444653945946434894995508),(175,2150190459327278751536607739977749),(180,767607453075401368266445365270),(182,8449171802239359688757),(183,77077286110168660109426740),(185,1531277205459083332),(186,64682143580394923034689561),(187,1013429776617111687),(191,6789122479188201316392),(193,846774597487591476),(194,557140121105158514752231809174),(195,125354795393052),(196,2150128559605231334346751075393563),(198,563000534983155732),(200,139654687866981),(201,1013422626637553797),(202,1387141674136117293),(203,567044548187584237018620821557),(204,66522131382280),(205,122608030015634),(206,77380661402825823706374290),(209,14631420108),(210,980563363679048014214071861308),(211,69827377963061),(212,116558702321757),(213,4612231013362102345796),(214,846777896022474804),(215,4026941462),(216,563003283292266516),(217,1387155418031472669),(218,123709890871453),(219,101715899752500),(220,1040451373978804359),(222,238048294379561),(223,1148544913673740498),(228,1108012517094359175),(229,8302030241950000717958),(231,101715093651496),(233,55528894308381),(239,15101280465),(240,67706635002884023475404840),(241,588028202835370778104799794103038349844486),(242,193520556744781),(243,123709689479301),(244,1531277205459083284),(245,9150598488138068492316),(246,8322211925),(247,828759099466383400),(248,125905154768936),(250,562997785734127641),(251,11400650846886062104605),(252,123155570753623),(253,828752501658509364),(254,954829647295184949),(255,68725315641369),(256,125909182619801),(257,8523364120095464931460),(258,90718635196456),(259,136905706864680),(260,125905155432488),(261,9150553418602596302968),(262,141303956300000),(263,8449599694783843311657),(264,12550823988),(265,153933708468232),(266,136353737015396),(271,69826371018774),(274,10847144907794660253702),(276,172884213834880816153901659474347939643396),(277,127004801294376),(278,4612235513112969232461),(279,95668719894569),(280,8486331026406911295528),(281,136351857418281),(282,16711942328),(283,828753601908244520),(284,125908847091925),(285,140204444491995),(286,842263300809064500),(287,140754199715892),(288,11878580246),(289,37783396411919995588902941),(290,101715899654184),(291,6789194543930004275240),(292,14942245541958624911366),(293,97318457409577),(294,9408848402116170948704),(295,828759099600601128),(296,767559397462270828476291547157),(297,1806001728584532012),(298,126454038568984),(299,1540284404982276118),(301,117658012811350),(302,136903559790678),(304,436900847075950640),(305,9150598488138068394000),(306,1697904893911859225),(307,102266259734690),(308,140202699579596),(310,1711543788650840109),(311,1153061707776221399),(312,113949523603846924115288104),(313,136351858229301),(314,38388006958742391747002426),(317,8744747570827816501301),(318,2150187976193165593699170983927814),(319,140204443901992),(320,32439150198804),(321,140203236450511),(322,63473212974271282773939517164926484524),(323,207263780380679),(325,436900846740611092),(326,436896998315253785),(327,1040453574142926980),(329,1031441972680376372),(330,68009973514638080722542620),(331,1697926886896082989),(332,4686036011202611159071),(333,7896161296496068403286),(334,136901614051368),(335,140754199715880),(336,101715026550825),(337,968387732492722311),(339,11806461201007570526230),(340,14611532850166615474222),(342,1819630178432139305),(343,136903559659561),(345,851275997957562420),(347,959382182505422900),(349,11806461201007570575385),(350,25569501237),(351,136903627317288),(352,9798992004),(353,108864805740584),(354,130857386958888),(358,968391031027605556),(361,1022420481855488052),(362,9187509990132362264628),(363,990910129816969268),(364,8053940326),(365,1013430326977044532),(368,572010485164269593),(370,169333179719700),(371,9150584977888606601336),(372,7268863942936511954996),(373,1153058408234164276),(374,118211795263540),(375,136903559782486),(376,1144041314314805401),(377,136901613641780),(378,1112492474402897972),(379,702645110458195989),(380,1112492474402766900),(381,68726724984854),(387,139654688850144),(388,846777895552704564),(389,125909249073204),(390,5756068781163868618805),(391,14020088505352818696245),(392,8301863581822665949236),(393,117111142899764),(394,959370087072161844),(395,1585320401323024415),(396,1459235006060208132),(397,170428396429350),(398,37782916796577929578668057),(399,1144041314314805394),(400,66498779315106999467942022),(401,136905707282484),(402,227055661408287),(403,17114800353),(404,84122438541352),(407,96717976684280812919078941),(408,1842040974185308206),(413,123708212650120),(416,140202162692303),(417,517249969381982002508503476739809894318124),(419,959348643239198744),(420,307041168527758110209454997532),(421,702645114753835061),(422,6789122479188067000360),(423,117111814070405),(424,8265100725002743578676),(426,950360687451996212),(427,968375085693083700),(428,9408825884122060963997),(429,4686036000206823350301),(430,990909030104014900),(433,116556286443604),(436,68723033841702),(437,32040223973969267557703684),(438,3579091739247999860761),(439,1121519459296346153),(440,135805055565988),(441,9799016488),(442,1008927827197304988),(443,950348591616016516),(444,68725315641375),(446,127008962281605),(447,738665108968112167),(450,63473212974266446591045718230008610846),(452,176474166648857),(455,4686035992507154948113),(457,1026937276964839556),(458,9076766470898214682664),(459,121510330744989),(461,32040297760945562395926534),(462,1441278332716793881),(468,38388006895661207953580057),(469,123159664861280),(470,572010484828962838),(471,1035945575193837702),(472,6912622639),(473,32039854985043497655418929),(480,1711436585126035509),(481,1148541614467260563),(482,15053020595190753755202),(484,1441218408325832729),(486,6896821488169646492206404125007893),(487,11806925080018211831833),(488,68177841963033),(491,7932928701998010933384),(492,77380403053824951515848824),(493,114860497212376374477234253),(495,4021840605965778468868),(496,140202431144134),(497,193520556695583),(501,120410818715796),(504,1941645),(506,15100510328),(509,68725986926652),(511,153934379556871),(513,74356870965632472479989895),(515,1108003719927685270),(516,136354743648359),(535,36573917189982056488345625),(536,1585320401524457551),(545,32988905996308),(564,29059162165),(575,75263823593770421912248452),(580,15385147559110341468186),(585,76775866352537745550262422),(588,123323420671528301392224322),(592,1585320401255964703),(596,127007552839815),(607,2515281263158786803703400460992540),(608,1144037465621504206),(619,127008962699303),(622,119688342092277903713206338),(644,83571407249432),(665,1008921227375681692),(668,14363033724),(673,11363757328498918924313),(679,4612231007312170688537),(684,8265109703064537825376),(687,3449113),(692,1026937276561793160),(705,227056332455986),(709,8523538463),(719,15906472108),(723,7859141725703172726920),(726,64987105338097116107686033),(731,21475172369),(735,495455338007855152),(743,436899747228540953),(745,129757741613093),(764,125358687854678),(770,572025878461734937),(778,1148555905367113890),(794,135805055705252),(801,1751936540138848260),(802,15790975927630359339028),(803,208915598762037),(805,26389956968468),(807,1823994134176776196),(809,1842008532686258180),(811,15385147558008749203476),(814,3547445),(815,127007553347720),(817,19948751844240868136501252),(820,3481873),(825,8389042198),(830,3514649),(831,3547417),(833,1108012517094457479),(842,3547423),(844,1108009217821393103),(846,69827377963111),(847,3252519),(848,252559716987521837668862312452),(849,8707894651365021622478),(850,4686035992508430155807),(853,7896165820435117408342),(855,1842030525603495980),(856,2555846082366163931526489954598942),(858,117108525670534),(859,1116958680835891208),(862,1010273924621897149609019056194),(868,3547447),(871,1720444884026662943),(878,3547457),(879,3252549),(881,828750302635253896),(882,572025879401316412),(889,4612122914324513988633),(890,572025878663061529),(894,562996688168853533),(898,3449175),(899,391859901523345433),(903,56826647007790112698964401252586405894),(909,3394583760612538630164),(915,10469482549),(918,140202431144086),(924,8389091350),(925,1589821251701121029),(930,136354877866025),(933,1117012568181407864),(935,562996686222655517),(937,139652338819167),(942,3137857),(943,176477454934023),(954,139653010940109),(962,123709353992340),(970,1116968032187777040),(978,572025878931275824),(987,8301998720047989596184),(994,572025879065493552),(1001,9371959417022582866041),(1003,125909249695940),(1015,68727597342756),(1016,8301998720048258031644),(1017,991273),(1018,68010121097625910757654649),(1021,10134462517),(1024,1072088113765475416817336131609),(1028,1945624866401779772),(1030,170432624238617),(1031,139653278580857),(1034,9445881507354093740192),(1035,8486457093106046279701),(1040,15301836921),(1052,125358553636948),(1054,7821991513130841833532),(1055,16711123040),(1056,69827377856565),(1057,120960574529670),(1059,1711436586065502237),(1068,391846156487090196),(1074,8412287323490419925052),(1077,8523395679379461947524),(1078,8389599261),(1080,21475270685),(1086,6308091860250353609142682482032660),(1101,7139717697535322614285582689419268),(1107,25502244917),(1117,153933305790469),(1119,153933305774099),(1126,1013431976714281105),(1127,210015244755038),(1128,1540282755446382614),(1130,1878069770868924493),(1131,8412287321291396669465),(1132,136347495112727),(1136,8412152194057900466201),(1137,1387155418501259289),(1139,3383639),(1140,3383607),(1141,20892398829588),(1143,127008023158934),(1144,3416445),(1149,210015244730471),(1151,9408852908469007302810),(1153,20804755478),(1154,227057674731542),(1155,188574767759382),(1160,1013406683718885509),(1162,3383679),(1163,3137917),(1167,1026890540740436053),(1173,1396185711593791535),(1178,1531274456545263635),(1182,140204444491960),(1183,3121461),(1186,3416405),(1187,4685909891720541544477),(1189,3514721),(1190,125908377239700),(1192,2576175536713622981926657091674158),(1197,47832312782868),(1199,4686036004055785652309),(1200,1148541614467235975),(1210,136905774579798),(1212,47831977345055),(1213,15436054569),(1216,262470492037476332793191841836),(1221,968383332164452484),(1222,16711868600),(1225,66524010545172),(1226,120960709206164),(1227,3221536790),(1229,13758939272),(1230,3416373),(1235,4686036005155297280085),(1236,1031445275242373267),(1237,117111746961555),(1238,125354527105048),(1239,69827176546352),(1240,3514709),(1243,210015244501051),(1244,175928101806101),(1245,116556554477593),(1246,8120664112),(1249,1819512527466643500),(1251,9224371956933029240979),(1255,1040455223410835663),(1258,1391681012522254396),(1262,4026966036),(1263,14020097521897922011165),(1264,3557007380),(1265,3557007385),(1266,127008694296791),(1268,117111746961556),(1272,720660063086346385),(1273,21475328041),(1275,9150292209824074612856),(1276,15385147560759206117436),(1279,3121463),(1281,9187433413538822389784),(1282,3375164),(1283,572025879266762781),(1286,21475328017),(1291,684600476050317336),(1293,175930249445405),(1294,3137879),(1296,1540281106178498585),(1298,125909249654980),(1303,37782953658532082238308398),(1305,20804182054),(1307,1040453574143393942),(1314,20737073190),(1315,27917778992),(1318,1711437685778645084),(1321,53332622934076),(1323,25502244956),(1326,68727664812061),(1328,8389042196),(1332,2621481),(1333,68727664902204),(1336,1711436586065633372),(1337,227055460081689),(1338,69827377815605),(1339,193520556818449),(1341,567044848352715553701045698645),(1342,15053020599039849799746),(1343,1787965337157812228),(1344,563000536660877337),(1350,2621617),(1352,563003285439946777),(1354,1783483730447679532),(1356,8389361709),(1358,15385147558010427047996),(1361,391846156487041044),(1365,3468379716069084962823),(1366,572008833749524500),(1369,170426852696089),(1370,69827377668125),(1373,69827377725500),(1375,114359478132807),(1378,1585320401457291293),(1385,828750302635278469),(1392,124830667713750492433276953),(1394,1035945576267300947),(1402,1148541614467629206),(1403,127008962699430),(1406,176480139984990),(1407,572013783833608233),(1409,1148541614467727510),(1411,36573917050357272759443478),(1412,262463237744544753136515039236),(1414,1711437685778513980),(1415,1261055726097432584),(1417,563005484933021744),(1418,210015244755054),(1420,126454307012669),(1426,981902929958592674),(1427,20803952659),(1428,16644866089),(1429,1585336894333083733),(1431,414377897042845716),(1432,1116962534630105183),(1433,563017030140936221),(1436,140202162667727),(1441,77380661402830224773333190),(1442,170427658002457),(1443,8120557590),(1445,1585335794821406800),(1447,1711437685778587708),(1450,130857387729111),(1451,208915598639163),(1453,127008492937426),(1454,32987026735124),(1456,1711543788650594349),(1457,122408425186410819356295234),(1458,66522131365896),(1459,9187478468785342161058),(1461,2621629),(1463,8523364126693675565190),(1464,21475860539),(1467,1026937276494618756),(1468,572025878662783007),(1469,210015244632123),(1472,32988905996310),(1474,69827176415292),(1475,3547196),(1478,1720444885033345118),(1479,69826371108912),(1481,176480139853846),(1483,127008492937429),(1484,127008023117960),(1487,176473696837640),(1489,1585335794821480533),(1495,139653278580839),(1496,9150148076490566377497),(1500,1026937276561686660),(1503,122609439654024),(1504,15436906723),(1507,56628070391830),(1512,125908511531156),(1518,26296571781038489540403204),(1520,66526963810396),(1521,1121518367436087494),(1522,572023679639347225),(1536,127007485730952),(1538,122060220457095),(1543,122060220211335),(1544,6789122481387425898629),(1548,210015244574814),(1549,7932928701997742358663),(1551,37782510954696409709248534),(1556,1585320400987488287),(1564,120960709206212),(1566,563003285842878486),(1567,69827377963118),(1570,1540278906820018201),(1574,136905774579814),(1578,8120606742),(1583,169328817643540),(1584,120960574963845),(1593,1261055727976554521),(1602,9150598491985956544632),(1603,12618144951404268347417),(1605,436899747228958751),(1607,47832782774297),(1608,140203236540623),(1609,120960574529669),(1611,210015244755047),(1614,262474421489161483201370275844),(1616,1040401341031833625),(1617,125908377288852),(1620,127008962683044),(1622,12618969110132251762695),(1629,117112082899092),(1633,1121498020362649624),(1634,572010484828864537),(1639,1013431976714248337),(1640,114362498097297),(1648,572013784035155993),(1649,1697904893777846279),(1651,17114800312),(1655,15385147558008749203492),(1663,423386195809214484),(1664,684593876161511445),(1666,563009333223718953),(1668,991279),(1671,15089819494548301324294),(1672,210015244730415),(1673,207266465685557),(1676,9150287705672744869909),(1678,9150598490336890331256),(1679,9150148076490566852693),(1680,572010484829167641),(1681,563005484933021713),(1682,563009333223563293),(1689,37782510914158511343714324),(1690,1031448572703776932),(1695,841883854657747412419073966085),(1697,9408956494009484279928),(1708,2535563671855448907461402672087084),(1713,126459139006494),(1714,2621457),(1715,391859900382421017),(1721,1143983581094977621),(1722,125359358943328),(1728,15436906617),(1729,9150157083689821315101),(1733,126458870366249),(1734,126459138834473),(1735,139653412798505),(1737,15436906537),(1742,9371936899574268936295),(1743,126454038077464),(1744,25703129126),(1745,3579082725447514112020),(1747,968389928563171462),(1750,169330495365149),(1751,53332488675359),(1752,4685896366076104933396),(1756,1008859098793811993),(1757,1013393487498772504),(1759,29140279599124),(1763,8486204891529061244949),(1767,1144040764491153529),(1769,4464548965584940474393),(1772,125354795540508),(1773,15301812254),(1775,126458870571104),(1778,20804984885),(1789,1031444175731146949),(1794,75566055071188231870718099),(1795,7895909108658213396501),(1803,1585320401255981085),(1806,15089733919008555704326),(1807,1697940628912660504),(1810,126454038732824),(1811,126454307168284),(1815,13960249479),(1818,12618036868861837647879),(1825,4612235524108890841148),(1829,16711835832),(1831,1040445876286398599),(1834,1932183892480761948),(1835,66526963752991),(1838,125908376912020),(1843,15301836903),(1845,1008928926104912016),(1857,15436054649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2735175 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42e04781cf0621 0x19e11b80670461 0x184c30a80af0345 0x2340f740af8026) (w 0x4ce195815c823b 0xd8401a826b04f9 0x57651983650512 0x1e720a6c1ed0299)) (q (w 0xe2c10141a18756 0x8ac1d1808f0586 0x5b43d4420395ee 0x8241be42278f3a) (w 0x4ec0138b6484fb 0x89c08180051326 0x68a013c53f0406 0x23c1f082831336))) (q (q (w 0x9c4d682278746 0xa42bb813a804f 0x1d045b2865d128a 0x9c08185f70e92) (w 0x532013c041000a 0x9c2fb827102da 0x3dc08483de8053 0x7a40b9830f19c6)) (q (w 0x251444381ed085a 0x17dc2bb874111e2 0x9c2fb82710052 0x10fc0dc8376804f) (w 0xe8c0df8af503ce 0x23fc3fa402993ca 0x154407280e10706 0x10c13d81790582)))) (q (q (q (w 0x3b40f981b503b2 0x6cc17282dd0fe2 0x14e419c82c9011e 0x9c014853b1922) (w 0x14e2070c0130082 0x104009802914c2 0x41c14a817881cb 0x10401480e501da)) (q (w 0x23a46f2808f0026 0x159c1d380e10d66 0x104013853b0bde 0x8ac52280e081cb) (w 0x17e402080e5042e 0xc00980410052 0xc429c40e1804e 0x1e6c00980410052))) (q (q (w 0x4c020802901c2 0x6aa013c0270006 0x152c2a6858f06f6 0x102018c53b03e2) (w 0xf243ef40e1844e 0x2b14218832e81cb 0x4ee0f28005095e 0xdf40a6c22b0581)) (q (w 0x22f41e841ab95ee 0xf320d9c027010a 0x2444c086df0d7a 0x2d8420982a90d5e) (w 0x26b45a58d0907b6 0x1d2433f86dd000a 0x2d5c3a3894b128a 0x17dc3a088f114ae))))) (q (q (q (q (w 0x1040188227095a 0x6fe0d984ad004e 0x1e72115c5ef1685 0x6fc44c82270142) (w 0x28600280410366 0x95c00b41b38a72 0x385c09d401797ba 0x5cc0f4802f002e)) (q (w 0x252c52b8577110e 0x1b744a288f111ce 0x1d243a0873f0e8e 0x1425680310bee) (w 0x28401380410366 0x31143588ae0802f 0x239c25384b70792 0x1cfc29d80310dba))) (q (q (w 0x10b42fb8d750e92 0x226444281a1113e 0x17bc311801710ae 0x5e05080270082) (w 0xbe3a486dd01c9 0x104014c0130051 0x5d43cd40a1802e 0x222c42980270526)) (q (w 0x17e400b80030a72 0x5e00b80030142 0x1b2412840279102 0x1de2050c5f70e92) (w 0x26f450682a5023a 0x7cc36e822704e6 0xce42fb87ef0e92 0x5c02085f5004e)))) (q (q (q (w 0x3960fe8872804f 0x1e62013c017004e 0x5c070811d803e 0xd942e38c2881c3) (w 0x1f6419286d30e2a 0x5c070887510e6 0x42c43681ea8277 0x9c440811d0bea)) (q (w 0x15f400b80e10276 0x9e07b8934802f 0x386199860b1c85 0x7941f184a10271) (w 0x1ee071807a823b 0x38e283872d0309 0x14ec0e485b3045d 0x17c41c18b5515ee))) (q (q (w 0x3d419c8a468273 0x193c12488be8277 0xce40de4173800a 0x5c0328d8082eb) (w 0xd945b883b2830b 0xb0403e83b68367 0xc4c1cb83751316 0x4c21b82ed08b6)) (q (w 0xe720dfc1a30702 0x23c445387490dba 0x6fc71285f70e82 0x6141a0864104de) (w 0x389a0c2c0170bea 0x36042a78239072e 0x6c0c241bf9d06 0x22641e741c9802e)))))) (q (q (q (q (q (w 0x2e5c0e441e98dba 0x26ac59241c9802e 0xd041a783591316 0x28417241fd8026) (w 0x19743f780a50143 0x722117c5f70e92 0x7a43a441c98afa 0x94619c889e8493)) (q (w 0x61411782270f51 0x7242838017088a 0xdd420141858afa 0x116c09683471316) (w 0xbb41c08cbb0626 0x5c21b85f1030a 0x143428581a30a0e 0xc320c2c0130392))) (q (q (w 0x21c1f2845d0642 0x23bc1dd83b50372 0x4c1c084370746 0x68c00b81bf0373) (w 0x58c0e4850d0a16 0xb020c2c57d030a 0x4b41ba898b0806 0xe0465d845b0626)) (q (w 0x10dc2f8818505da 0x142c0d18507002e 0x61600981c90a1a 0x68c6ef824d0371) (w 0x141c0c2850d0a16 0x6e62be80170392 0x6140dc835102dd 0x5c0e485070a1a)))) (q (q (q (w 0x16142c0862682df 0x6e61658280830b 0x22da0dfc0070fc1 0x360c46341c99b3a) (w 0x22cc2b58214845f 0x68c5e080de842b 0x9360a081ae81bf 0x1d2c4f480ed13b9)) (q (w 0x13c4638b3906b2 0x1f1c3f28013086e 0x12b425a833910fe 0x9a431f404f918a) (w 0x95e2f685fb0702 0x144424f8b671872 0xb2412642718026 0x43413dc33904e7))) (q (q (w 0x9c40d484ad033e 0x9c403a41a9809e 0x26ea03ac04f0352 0x330c4c641a984e2) (w 0x6a602780750352 0x1f62138c27b0fb1 0x75c4f8427b821a 0xa2600388b48503)) (q (w 0x6a2027c04f00ea 0x2ab2027c04f0ae6 0x141c0e484d90672 0x30e44ca80ed04ae) (w 0x4c41f800716ce 0x8ec28380f880eb 0x29d444180f98c76 0x1d40d4c36310ea))))) (q (q (q (q (w 0x18ec40a4075907e 0x13c24f80748393 0x8ee6dc879c80eb 0x1d214ac0071b15) (w 0xda211dc04f0476 0x1c44b82a9843a 0x13c41f823b057e 0x107c21281a28477)) (q (w 0xb2e150898c8587 0x1b4c2ca89150509 0xce415a87c4850b 0x86c22381e285c7) (w 0xb241b481bd0886 0x181c1718579056a 0x22da0dec0050672 0x7640de81c90552))) (q (q (w 0x1d4003849f0596 0x6f611d804f107e 0x21041b081b90509 0x29d442f87a10206) (w 0x6e619c80070c0e 0x6e407c804d0f55 0x23c1eb404d8672 0x1340ec829d0373)) (q (w 0x129c25b823b037a 0x13c24f8075107e 0x8e41c080de809b 0x31841868131080e) (w 0x1c21b8c39132a 0x6a441f40758bda 0x27843de407580ea 0x29d43e040df85ee)))) (q (q (q (w 0x12ec3e584bb000e 0x127c06f80f9107e 0x134027849f00ea 0x9a457f88a080eb) (w 0x225c2b78895071a 0xafc26c8251000e 0x4c43a8b671872 0x4c62b9836281bf)) (q (w 0x14142808dfb1145 0x21e45b38c390af2 0x4c06f80070ae6 0x14941948c1a8353) (w 0x31842ff81150582 0x17b421b8b67132a 0x220a08ac013053a 0x20fc08a836314ea))) (q (q (w 0x37e06f80f90352 0x1f046e382b51b7d 0x37c15f80070ae6 0x13c24f804d00ea) (w 0x1d600d887e809b 0x37e027804d113a 0x37c0818a611189 0xa0206fc04d0f4e)) (q (w 0x231c26c8db101da 0x141c03b81930416 0xad406f804f113a 0x92c02b40f9809a) (w 0x66c4fb825904be 0xcac0e181c701b6 0x127c06f81d901f2 0x1dc04c85011a3a))))))) (q (q (q (q (q (q (w 0x15e026804f113a 0x31c058806119a1 0x347404c80570112 0x1dc280850503b2) (w 0x13406f804f113a 0x183446784be80af 0x1b4c2d489150c52 0x1e0c15c8365171e)) (q (w 0x1dc46383d500ae 0x219c45c84d90a0e 0x134027889d033e 0x22cc608828e80af) (w 0x1860ec82330ae6 0xa3c1198de515a5 0x1b4c47485731166 0x15c03087830b6e))) (q (q (w 0x13444e80df03b2 0x188c31e4061809e 0x76424f80570a62 0x13406f804f113a) (w 0x3b43fd817880af 0xca4462833913ba 0x18402b88c70786 0x13444e80df03b2)) (q (w 0x12ec03a4057809e 0x7740bf4061918a 0x15c03087c680eb 0x136027804d113a) (w 0x13e45a84ad10f1 0x220a02bc94b0239 0x275462f40619ae6 0x164415e83c080ef)))) (q (q (q (w 0x13400c88a9118a 0x40c59787e48033 0x1e9c026801910fe 0x31e17087e48033) (w 0x99a021c0870085 0x4c15940878026 0x37e009837681b7 0x11fa07cc01310d5)) (q (w 0x4c2d641158026 0x5e60098196823b 0xda02ec01300b9 0x4c4c540378026) (w 0x64e00982d482ff 0x2772009c01301c5 0x854071c87f020e 0x14341734107866e))) (q (q (w 0x41e08387c6832f 0x66e00c8227045d 0x1944ce8dad10fd 0x74c4f988a90daa) (w 0x2274083819b066e 0x38a083c7c70032 0x1f1c08383370036 0x231c53a88c481c7)) (q (w 0xf140118652820f 0x73426f80bd0176 0xc5c28d82230296 0x19a44a58a330602) (w 0x1b4c36c86db11d2 0xb2415c8d650832 0x1e0c08e83948047 0x1cb43a583d50046))))) (q (q (q (q (w 0x22e4433804d032e 0x8e00c80e30be2 0x8c09b86731189 0x41c44e85730fca) (w 0x52c53f40239166 0x35943c140bb829e 0x76431e83d8817b 0x41e00c80e30046)) (q (w 0x82c0b880430811 0x7640dc81070026 0x6407180231166 0x2de446240138e8a) (w 0x22744f281de8047 0xef446387e50046 0xe8c00c808f044e 0xbc459440238026))) (q (q (w 0x6601180130032 0x163c1c185d319dd 0x27cc68288a90daa 0x1d2c46283390af2) (w 0x13400c828307c2 0x4e01180130746 0x6643a8a81113d 0x8e1938a8110e9)) (q (w 0x10e19c81751011 0x38e0ad893f0249 0x41e00985ed060d 0x29d401c88170f41) (w 0x496046833a823b 0x2834228878706f6 0x1dc4d886d50b96 0x238c08186bb133a)))) (q (q (q (w 0xce408e87ab1106 0x41c288801b107e 0x6e0098007009a 0x116a03bc1f70a85) (w 0x7f41cb8be304ae 0x1c9c13987e68207 0xd0411c8397020f 0x13641048114823b)) (q (w 0x17142c7851b0aa2 0x1c5c3ad83670782 0xb9432b865d0daa 0x3b41cb8727023a) (w 0xd045e883870472 0xd041938102822b 0x41e0838103886e 0x3ec3df856b0f81))) (q (q (w 0x1c08a8107031a 0x16a083c1030e4e 0x1ea453080ed17a2 0x41e00381070f42) (w 0x41c3de89e30f39 0x9c2081c3270206 0x6408189bb1522 0x63200cc103064e)) (q (w 0xc5c0d241078672 0x145c3871f0eb6 0x340433980bb0672 0x1e8c00281070212) (w 0x1e643d483270f3a 0x6c02680190206 0x1c6c940198026 0x4c16580188037)))))) (q (q (q (q (q (w 0x2ee21f80de8033 0x21e206fc00712f5 0x2c241b441038ae6 0x3dc08488f116ae) (w 0xd944ee8a990daa 0x21e445a82b50672 0xafc0328573115e 0x4c00c8007000a)) (q (w 0x15e415f404d809a 0xafc2b980071146 0x4e0098019009a 0x6643c8a911169) (w 0x13dc6438a1d1719 0x1b8c0b0404d885a 0xde446241078952 0x456009888f0fca))) (q (q (w 0x47643f8d1f03d9 0x190c18786e10631 0x4240a888f1153a 0xa2c60f871701ee) (w 0x7b419c84ad1746 0x2d3c4ff83008297 0xd7c3ae8b14829f 0x56e09e87e882a3)) (q (w 0x17841d7834b1945 0xa842a88549048a 0x16444438601070e 0x1dc4ba88730b1e) (w 0x1c16483a90de6 0x22441a2825b0f36 0x2fa03bc1150026 0x14639867d0cfe)))) (q (q (q (w 0x1945d740bf9182 0x22dc44180bf0f56 0x7b426d84e109c6 0x3ec4ad40bf800e) (w 0x5c6144811482c3 0x1fa42d18afd06c1 0x5c403b8337027a 0x2fe03b8115017e)) (q (w 0x4f62f48cc30c01 0x14e43d480651155 0x4c08a813d03a6 0x2fe03b80bf02c2) (w 0x5c63d080651145 0x1e8c50341758ae6 0x3974456418d8f56 0x33bc4ef81f31106))) (q (q (w 0x27cc07686d511e2 0x12d41a280d70af2 0x63414f82b50e9e 0x1a8a06bc1f50c7e) (w 0xf1c1e583ef0bc2 0x3b44a68ca308c6 0x1e8402d83870362 0x16e0038601053a)) (q (w 0x17a402d827f0f31 0x10b437e405b822a 0x16e0fa805b031b 0x1d3c081800702e9) (w 0x16c00382b50af2 0x1dc05f80d703ea 0x19cc3e4405b822a 0x1940c340778292))))) (q (q (q (q (w 0x4c3dd81ed0f72 0x45400387c10f12 0x29d413f87ca817f 0x2fc2b980070f82) (w 0x4543c480070f82 0x1de00987bb00ee 0x584442405b80b6 0x16c3de80130342)) (q (w 0x2fe12d879a80b7 0x35e08a807f00b5 0x224a081c18d10f1 0x4c12d8e070072) (w 0x22bc50388b682c3 0x1ac33e8b0e82eb 0x77c24f83bf0c8a 0x58c0888179070e))) (q (q (w 0x61e53a88ac80d7 0x3ec0ba806b0ad6 0x29d46dd406b868a 0xf40b881870402) (w 0x1c193816100d6 0x1ae06b811500b6 0x21cc0b084bb0045 0x1444009825b0f36)) (q (w 0x1ac06b805b022a 0x29d46b388828047 0x3ee0038103064e 0xa7449e80e3116d) (w 0x38e00387a110f2 0x38c1938a7502b5 0x454035802301f6 0x5d2011c0d700b6)))) (q (q (q (w 0x45400383270ae6 0x1dc01180d700b6 0x116c2f087d68047 0x399c02dc387077e) (w 0x38ba035c84300fa 0x3b435a8da30822 0x133c7338387129a 0x20fc0a4806b093e)) (q (w 0x8c00988910512 0x4f431f406b822a 0x45403587a9053e 0x1de06f811480d7) (w 0x1aa06bcc93041d 0x22440f6888100ee 0x1ae08a807f0026 0xeec1d783a1072d))) (q (q (w 0xe1c08c837300b6 0x1d7c70e405b800e 0x1de19c8aa306c2 0x3fc0788e351135) (w 0x11a455187090e3e 0x4c02a40e38672 0xf1202ac115000e 0xde43f0407780ee)) (q (w 0xfec002807681e3 0x1de27084db0672 0x38a07dc56b1149 0x3c407d807780ee) (w 0x4c02d800500aa 0x1ac0118115000e 0x154647888480ab 0x15603580130672)))))))) (q (q (q (q (q (q (q (w 0x38e00982af0229 0x1b5c1e2855f01b1 0x138419c89f307f6 0x1c457885f09b6) (w 0x228c24f80d681b3 0xce415a857904c2 0x1f5206cc00701b2 0x252c323804701d6)) (q (w 0x1b6c47388f10abe 0xfec36986d50dae 0x38c06c833913e6 0x1540358023022a) (w 0x11e08a8055052a 0xa7430085e90fd1 0x13942718a1700ab 0x4c02380bf0342))) (q (q (w 0xde40df40d9822a 0x67c08687de81c7 0x1543c540eb888a 0xce402d80eb01ba) (w 0x4c05f80e301b2 0x1ac08a8023008e 0x1114011819f021a 0x5c202ac04700d6)) (q (w 0x15403585790552 0x11e0238115000e 0xa7414f820d0c01 0x4c13987da80ab) (w 0xda06cc06b0672 0x323c06c40dd853a 0x61a06cc06b0672 0x8c009805b064e)))) (q (q (q (w 0x1ac023803d02e2 0x16e08a800701b2 0x1e7c0ec8069030d 0xf40b8805b01ae) (w 0x454035800701b2 0xf601180470996 0x1da00cc019112d 0x1c00c887b109e)) (q (w 0x2a4401e8013002a 0x1f7200cc11500d6 0x5400c88750286 0x56035803d0026) (w 0xf4011819f04f5 0x4ec451401980d6 0x1e8402a82b50af2 0x543c54047800e))) (q (q (w 0x52a02ac11500aa 0x2fc00c805509ca 0x5400280130342 0x68400c80470ae6) (w 0x1ac08a8013002a 0x1e6c01e80aa802b 0x21e200cc01304b6 0x602023c00714ea)) (q (w 0x76414e808f0252 0x15653a80070f42 0x60407688590fd1 0x76414e808f00d2) (w 0x640ff80551b76 0xce400a8023022a 0x554114401980d6 0x12dc07b810902a2))))) (q (q (q (q (w 0x22bc02180391702 0x15cc15a8339000e 0x1a46c74039808e 0x2fc01c8dbb03b2) (w 0x1c009801901b2 0xf40358023022a 0xce441e4013802a 0x16a42738624802b)) (q (w 0x8e05c878a8033 0x222201cc0b90fb5 0x1fa201ec8b702de 0x2282021c7db02de) (w 0x2302023c88502de 0xd7a02ac88b02de 0x28ca02dc335032a 0x77c5cc406981ce))) (q (q (w 0xf24021406b93ca 0x1de3a486dd0087 0x2ae456816f110d 0x35e0a389a90581) (w 0x203203bc0770bed 0x4c2fb87490d92 0x1de02a807681b3 0x4a071c57d0025)) (q (w 0x220a068c0d901a2 0x69c00940d9802e 0x2d8c0c5848881cf 0x164c4e18a2f0d02) (w 0x3f400c802704a6 0x12b40708297149a 0x3443d180050c0e 0x24543a088f1128a)))) (q (q (q (w 0x6600985f70e7e 0x10fc4e780c11359 0x27940ef8b9906e6 0x3443cd801302de) (w 0x9e06880131c4a 0x168410b8da10d9d 0x1e744d68b5515ee 0x5bc3d5878b004e)) (q (w 0x389406880130f36 0x5e2013c0d10026 0x77c2648e2f01ae 0x14ec1c38111144a) (w 0x4c01384650f6e 0x34400989ad01a2 0x344009879d1c4a 0x35c03e80c481c3))) (q (q (w 0x163c1f781210f12 0xe1c2a48a250fae 0x17dc3a088f10a76 0x316068801301c2) (w 0x34406289ad0025 0x251c14c8018818b 0x31400b87990f56 0x4c01380e101a2)) (q (w 0x1ea406880131c4a 0x10fc34c401981a2 0x9e2f980c1063e 0x66009857d0031) (w 0x1aa060c1cb1c09 0x35d4443806b811e 0x31600985770032 0x19400b81a70fa5)))))) (q (q (q (q (q (w 0xeac44880130032 0x62068c0c50032 0x31606280d10406 0x4c01e80e71169) (w 0xde43ef403d818a 0xf400988210aee 0xc072801900ca 0x119400c81f90026)) (q (w 0x90c050403d807a 0x197400c81630fde 0x4c01e85f70e92 0x17dc39f83250fce) (w 0x4c2228553007a 0x1b74364815c8143 0x28402a85f70e92 0xb7a02ac0130aa6))) (q (q (w 0x640b182dd005a 0x1d4c21b8a36805b 0x1a4148862b09b2 0xd40c2802d065a) (w 0x2454438805b05fe 0x4dc36e86c90cba 0x17dc62a87490e7e 0xb242228553007a)) (q (w 0xb602a86230026 0x5c44180f5101d 0x17dc3a08d130026 0x2a3400840358026) (w 0xd445e815c80ab 0x17dc3a486dd0d92 0x4c0168553007a 0x640328d81005b)))) (q (q (q (w 0x5b46e740358026 0x220c3e981ed0756 0x4c01680350082 0x390c3ec403d8032) (w 0xd4009833916f2 0x5202dc03d0c0e 0x4c02d83ab0006 0x3a0c01e8019006a)) (q (w 0x224a00ac02d0026 0x4c016804101ce 0x14e200ac015006a 0x4a00ac015006a) (w 0xe1200cc02d1d06 0x6201ac4b7094e 0x15c445b401981ce 0x540b7802d0032))) (q (q (w 0xe4a009c0e30026 0x1dd420682a316aa 0x56405480f90926 0x3e1d185f3001e) (w 0x5246628b070759 0x15c465488b4802b 0x662be801303e2 0xcc1d2807d0775)) (q (w 0x1aaa016c013070e 0xb40f8853f0ae2 0x1060098206807b 0xcc1d280590775) (w 0xce00985ed070e 0x6600980190001 0x17a402040598066 0x22d467088c900b7))))) (q (q (q (q (w 0x164448883f000e 0x16600c80650f52 0x6602c80df0031 0x7c404f86350c01) (w 0x4c04f85fc80b3 0x4c149879a80d3 0x2e12016c02d0143 0x6b419584e30c0e)) (q (w 0x7c400c8127039e 0x3243d340a98026 0xb400c80a9018b 0x91c031817c8153) (w 0xe4413b82c100f2 0x7ec15b821106a6 0x6b41aa813f006e 0x4c0f88127039e))) (q (q (w 0x119405481a10a12 0x4c040402d805a 0x1943f987a680c7 0x387c2fb402d805a) (w 0x5bc3cd879d0103 0x1943d3802d0f56 0x4c01e402d80c6 0x2a612485f6807b)) (q (w 0xcc41b040d1805a 0xb4421a85830932 0x66445d8cad001a 0x1405281671a12) (w 0x1d2433f86c90dba 0x1cfc47387471296 0x111400981490bee 0x344016803d0032)))) (q (q (q (w 0xb6009800100c6 0xb201ec0531409 0x600980010afa 0x164000402d8066) (w 0x163c69240338026 0x15cc01940598aa2 0x1c0168889014b 0x132c1ae402d8002)) (q (w 0x18c44b40d18026 0x127c02c878880c7 0x328c22d812d036e 0x64c02e87d70bc2) (w 0x400c8065070e 0x368a00cc0330026 0x328c22d80ed093e 0x17420887d70bc2))) (q (q (w 0x640a48013070e 0x1c0528063005a 0x4cc52640018002 0xb0404182308033) (w 0x5c01187aa805b 0x73c019c7a70f46 0x16600980050002 0xef44cd80c31cd5)) (q (w 0x7bc11b8067180a 0x80c0478357005a 0x17600981f103f6 0x6600980191619) (w 0x28402c851100b9 0xce00280010066 0xf8402440598afa 0x22cc14181390746))))))) (q (q (q (q (q (q (w 0x188c17887448093 0x231c2b9804880bb 0x1e9c019805d0093 0x14e2019c059111e) (w 0x16606484650002 0x2142b88031116d 0x5c02c88831ae6 0xcc2be80130002)) (q (w 0x16606487a88063 0x47202ec27d0299 0xc601980010062 0x5c441887b0029) (w 0x374c6908060802b 0x560028017002a 0x5c4418be50fb1 0x230402140338002))) (q (q (w 0x1a7c2d182248087 0x26dc5bd831b09ba 0x9ac25684ab0692 0x343c53e40618026) (w 0x2f8428f84e70122 0x10bc495814500c2 0xd9459582a706c2 0x19fc36486dd030a)) (q (w 0x24543a089450e92 0x17dc3a3894b0e7e 0x1b7400b804300c3 0x401985f70e92) (w 0xc400280150afa 0xb4c53d40158002 0xab2019c013035a 0x23c41ff817316ae)))) (q (q (q (w 0x1c5c39d86dd0cfe 0x12b446240638e3e 0x19e000887f00cb 0x1e540084083818e) (w 0x23ac15282b9042e 0x2463f281410c96 0x712052c01303e2 0xfc4137819d09a2)) (q (w 0x15342a581ab0706 0x40c185e30042 0x4c2f881f1047a 0x137c1b589f88043) (w 0x294c1fd86d509d2 0x223c010832b06c2 0x144429f87e51b5e 0x443f88c71172))) (q (q (w 0x3b408088c50c82 0x21fc2888067014a 0x5401880830002 0x19e2f2847a8043) (w 0x4c18580bb0bcd 0x8468c80908107 0x21fc018816303e2 0x8600980150002)) (q (w 0x15cc4cb84d71165 0x24615a888f0282 0x443f81ed0fca 0x29600a80310042) (w 0x15a048cdaf0121 0x24401040578cfa 0x21fc05284ad0062 0x543f28001002a))))) (q (q (q (q (w 0x2aec1958032802b 0x4c04240218c0e 0x188c31f86028063 0x220a042c5110067) (w 0x280c042809199ce 0x21600980150002 0x1c02f83230f41 0x2fc052c0130bda)) (q (w 0x542fa808503da 0x322c082878a8177 0x12b405280bf085a 0x144411a80130bea) (w 0x21600a80850176 0x17d4052c0010261 0x2ee009898d013e 0x30e00982f31319))) (q (q (w 0x1f8402b86db14d1 0x27c05d80c305b2 0x4c2fa8007131a 0x21cc670809080af) (w 0x1404280570002 0x2460098015013e 0x348444884ad0041 0x1a40748d328043)) (q (w 0x14e431f8149085a 0x7c428880011126 0x846738013013e 0x15c0f8809f0122) (w 0x4c0028015010a 0x1a60f688908043 0x142010c5730041 0x18c4008b4b0dfe)))) (q (q (q (w 0x1ce462684e10082 0x5246908c3d06da 0x22245728069009e 0x15c01082d910f2) (w 0x1c00280010a7e 0x5604280150bea 0x4b2010c0130359 0x4c089404f8026)) (q (w 0x15e009811a80a3 0x4ba031c0130245 0x4c06d40698026 0x24600982cc810b) (w 0x3205dc0130691 0x4c470400d8026 0x35e00982d68187 0xbaa06dc01305d1))) (q (q (w 0x4c17640df8026 0x26009800881c3 0xbe2071c01305e9 0x4c18440e58026) (w 0x3a6009823e81cf 0x17a075c0130615 0x4c18a405f8026 0x3c6009835681db)) (q (w 0xb6a07ac01306b9 0x4c08240f78026 0x12e009804a81f7 0x45a07ec013024d) (w 0x4c04f40ff8026 0x40e00981f0813f 0x812082c013039d 0x4c0fd41098026)))))) (q (q (q (q (q (w 0x42e009810a821b 0x1ea088c0130621 0x2d401640138026 0xb60818105021a) (w 0x1f1a03dc09f0c05 0x34d41b840b5956a 0x2632071c5d701c6 0xd400c410d813e)) (q (w 0x23c448a85810576 0x1cfc61f86dd128a 0x742fb87490e82 0x6600a80050002) (w 0x32a00ec0c10581 0x34fc53f40358c46 0xb3c1368a9502be 0x1b2459383010b9a))) (q (q (w 0x1d4433a86f70e12 0x52453988d10da6 0x3061118221085a 0x6bc43e833d02bd) (w 0x32e0a487390602 0x8840af8d590e35 0x4042cc8c9c8227 0xcf45ae8a6b007a)) (q (w 0x52427784f50226 0x32c2e682d1085a 0xf60a487390182 0x30fc44b85a116a9) (w 0x18fc06f889d0d3a 0x54311879d0062 0x2272054c0150152 0x30600a80a9021a)))) (q (q (q (w 0x2a4065c2951139 0x377a054c0c1002a 0x2a40d088851942 0x27c01940a9802a) (w 0xce00a80a9113a 0x54019857d0195 0xcc0168e248067 0x2a408687a68153)) (q (w 0x188c0138033005a 0x6474140a98066 0x66054810308ca 0x12e41bd8d1908a1) (w 0xecc09280930176 0x35941b287830562 0x1b0447489450da6 0x13e45a2824d0762))) (q (q (w 0x30642e6860d09b2 0x22e40b18b7b11f6 0x2ee2d18141043e 0xd94559879506fd) (w 0x1da436e86c91aca 0x2f205dc7e50176 0x1da41ec86dd03b6 0x188c47d863d016a)) (q (w 0x21fc45980bb0c0e 0x40c00280010032 0x9c0548033021a 0x1fcc00cc0330c46) (w 0x2d64bd80188153 0x2d205dc83f1189 0x2d60198623004e 0x13c405682750685))))) (q (q (q (q (w 0x86448288f10b52 0x1b4c36a8739135e 0x181c0a08a69132e 0x1e843f080bd856a) (w 0xb6400288b300be 0x15cc00080a906c6 0x188c0138019016a 0x85c4bc40198066)) (q (w 0x7bc11b87d9054a 0x40c3db8105011e 0x400f800110e6 0x1b7415d87da803f) (w 0x222c05085f70e92 0xcc002801f0006 0x38c020401f8032 0xd2020c103013e))) (q (q (w 0x10400f80010032 0x223a01ac57d003f 0x109c55f40a984ba 0x13dc131890708e6) (w 0x1e9c3f28153071e 0x19dc0b440b58002 0x127c19e811f0d82 0x2f43f2409d813a)) (q (w 0x10b416c8005016a 0x429c85730152 0x6400f8035014a 0xe3c3c040b58066) (w 0x3ec08887e10116 0x27446640bd800e 0x136427684f30f02 0x1e840a4860500e6)))) (q (q (q (w 0x2d400387c1017a 0xb6415a810f0a7e 0x14e430385730152 0x4019801f014a) (w 0x2c9a00cc019006a 0x7e0a480f310fa 0xb2019c0d910fd 0x400b87ab004e)) (q (w 0x11c44e40278142 0x1e9c014802c806b 0xd40508027118e 0x1b740214027802a) (w 0x400b85f70e92 0x1bc0b2402d8032 0x2b44e1815f0c9e 0x157c1808b270b9a))) (q (q (w 0x88411188e911e2 0x265c36986d50dae 0x10e39c82b906ca 0x14049878311b2) (w 0x22cc28388b90066 0x231c01480010176 0x20a023c0150032 0x2c0c03385df0bc2)) (q (w 0x19e28385f112c2 0x1b542e688f1108d 0xcfc037c361035e 0x2ec01980470f8e) (w 0x19c09b80150002 0xd40168019118e 0x9e00c8027002a 0x9c44780171125))))))))) (q (q (q (q (q (q (q (w 0x2282013c0190002 0x902016c0170006 0x54c11b81ef042e 0x1e9c3f28105011e) (w 0xe640128662808f 0x2acc38386b710fa 0x7c0a481ed007a 0x14fc02187e51172)) (q (w 0x7b40a488b9000a 0xcc0168103008e 0x9c00080150032 0xdcc02e8010804b) (w 0x167c30989c704f2 0x32141c18d430346 0x14ec648854d0a96 0x22ca008c8c70206))) (q (q (w 0xec0f58011004a 0x1194016889d008e 0xcc0818015004e 0x4602080010032) (w 0x963ce81f90069 0x64024857d0021 0x5c3d540278022 0x5c3e9403d8f4e)) (q (w 0x94013888f0083 0x10e0008019002a 0xad43f28153178d 0xefc1f68d42808f) (w 0x22c66786830162 0x12664885ef084e 0x214043818f0381 0xe9c2d980130582)))) (q (q (q (w 0xc042b38563058e 0x1b4c4cb88e9042e 0x54c02482630b6e 0x17bc00084650fca) (w 0x764025853b01d6 0x4e29d8c91036a 0x7b419f815300dd 0x22cc00981eb0fca)) (q (w 0xcc01688c7008e 0xf40218465056a 0x400a8019004a 0x5c44e40138022) (w 0xe24534402d9142 0x10e5cf8a68807b 0x44459821d0079 0x5401680410026))) (q (q (w 0xf60008019004e 0x14c03888e70015 0x10c369875f003e 0x10b40a488b914d2) (w 0x14fc01e85530fca 0x10444787e5000a 0x4400a802d004e 0x400c80330026)) (q (w 0x1c00a8d8a8003 0x363a009c0110002 0x4400080070032 0x60008013064e) (w 0x2312008c7a30045 0xb02009c7e717ca 0x78200ac05700d2 0x6ec0724019820a))))) (q (q (q (q (w 0xd3200fc17b080e 0x55c06d82c10376 0x10dc1cb801f02b2 0x414048800901fa) (w 0x55c07082c0803f 0x3f400f801902b2 0x4600280108033 0x40088b290031)) (q (w 0x2f940008dda8023 0x4d401840118022 0x127c45487e509d6 0x2600087a70012) (w 0x35c3038a5d0f8d 0x2e5c60084c10026 0x30c3118795042a 0x24143698d650f06))) (q (q (w 0x43f2814109d6 0x20e2004c0110012 0x26004887f0002 0x2444780010bf1) (w 0x22740008d748013 0xe444240098012 0x15a45b580208023 0x3c1d1810516de)) (q (w 0x1f7c6b1857b011e 0x111431180010f16 0x61405c87490dba 0x242fb873f122a) (w 0x5fc2b4400f800a 0x23c0be805100c6 0x85c02a40138002 0x4dc2ac83050212)))) (q (q (q (w 0x15ec082808f0026 0x1b743ce8895088a 0x42fb87490d92 0x182007c009001e) (w 0x7a400080050186 0x2400785f70e92 0x4e5c98d64801f 0x75c0be8783026e)) (q (w 0x14cc0f740198096 0x2ee41de80190212 0x22cc07883a31662 0x2ca42b58105011e) (w 0x1e9c44e88a9088a 0x6600780090002 0x6444e8065018d 0x42004c009001e))) (q (q (w 0x24429888f1116 0x3e08480208013 0x1a400740118582 0x3fc008400f8582) (w 0x3e076800e8023 0x3d200cc10d0011 0x18042ec80e50136 0xa6c448809f009e)) (q (w 0x7e00c80091122 0x12d45868e550eb1 0x6444887bb01a6 0x221200cc623003e) (w 0x6600c8009021a 0x1c00c80c31b3d 0x2407d80010012 0x7e00485ed0c02)))))) (q (q (q (q (q (w 0x225400c836f0011 0x1e6a00fc001003e 0x7c12d88850186 0x400485f50032) (w 0x22a406480308013 0x1643d340198002 0x29c004401f820a 0x445540218062)) (q (w 0x1e40eb85a68047 0xcac53b800f0f06 0x1d9c37287c71296 0x164406488cf1666) (w 0x138c0628019003e 0x8400486f50c0e 0x21fa007c0011652 0x16f44af401992be))) (q (q (w 0x42718877134e 0x16442bb8018803f 0x138c010800f003e 0x3a46cf400f8012) (w 0x2437a800700f6 0x188c010863f001e 0x3c0368008801f 0x3e01785f68013)) (q (w 0x219200cc0b70fbd 0x41401b87bf067e 0x7e000879f0012 0x2d6c07c8c0f1b4d) (w 0x9e2bb87a68043 0x15ac00085711151 0x1e7c03588a2805b 0x22ca017c001110e)))) (q (q (q (w 0xbc2bb80bf00d6 0x2401780270012 0x9e0008b29005a 0x9c2fa805f017d) (w 0xb412a879e805b 0x9e0008027000e 0x21dc64b8917108d 0x430387bf1146)) (q (w 0x4452800e805b 0x4a007c0270aee 0x504010879509b2 0x77c0f387e5077a) (w 0x15ac45983a313ca 0x22a401381630012 0x45948001001e 0x3632009c10d001f))) (q (q (w 0x1c00985790002 0x15dc447400f801e 0xbbc000800f110e 0x3e000800f110e) (w 0x21da009c5770045 0x3c0048003003e 0x3c46b80010026 0xe2be85770002)) (q (w 0xc45480071b19 0x22406640138002 0x1dfc05181dd0586 0x1a9450681d5054a) (w 0x1f7c19f84f702a6 0x3c06e80f70f7e 0x325c3b486950dba 0x1c451800900fe))))) (q (q (q (q (w 0x7e00080031152 0x3441528a1b0f7d 0x180404685d9049e 0x3594182877f042e) (w 0x1b2400f879f0292 0x1fc64b87690dba 0x1c4518013013e 0xc00780091152)) (q (w 0x4143d3401f8002 0x4ac3f04021813e 0x1c3d080dd1632 0x2428880bb001e) (w 0xd6c3e340278006 0x3c3d380370fca 0x2428880bb003e 0x9a017c0030042))) (q (q (w 0x9e00f802f0ad6 0xc3f2858b001d 0x342019c09f005f 0xbea01cc0091c96) (w 0x3c0a4856b1632 0x144400180bb0b22 0x1c01c803d8012 0x7c0138033005e)) (q (w 0x2200fc01f0af2 0x21da013c00307ea 0xce000800f123e 0xcc12a810b0011) (w 0x26017801f000e 0x21e43e0802b0fc1 0xb4003800f0ad6 0x9c01780070012)))) (q (q (q (w 0x1343ef4009803e 0x3c00388771146 0xe6c622402b8002 0x344402287630e0a) (w 0xcac4a880e70022 0xc2b582d90c0e 0x3c30284ed09e6 0x53c16783b28023)) (q (w 0x13cc27680110f4a 0x21e45728605045a 0x524015856b05b2 0x1c001800f08ca) (w 0x240028607013e 0xe00f802f004e 0x9c001803d0059 0x7c004802f000e))) (q (q (w 0xc2bc80128007 0x1e0008b768007 0x225401b886d0f7d 0x2ac45680171cae) (w 0x1f7c0018001020a 0x1e7c00088a90046 0x229400c40098002 0x22a401180090002)) (q (w 0x262b58001000a 0xc9467f86d31371 0x32007c4e50b9e 0x33fc33a80d51176) (w 0x524272800f064a 0x3e1cb80d6801b 0xc5c28d84150311 0x46348871703a2))))))) (q (q (q (q (q (w 0x203a009c28d0fc9 0x2aa00cc0010006 0x7e00080030aee 0x2541b981770581) (w 0x13c01f83eb13d2 0x9e01287890047 0x42c0128e571bb5 0x9a012c0030002)) (q (w 0xc00b80250102 0xc443680011bb2 0x68c0ef865e804b 0x64012801e804f) (w 0x7c0018076803f 0x17dc2228264804b 0x2c6224017802e 0xa1c35083030ba2))) (q (q (w 0x5ac5a388bb01de 0x140a4801702ce 0x239c3a4867f0d92 0x9400485f70e7e) (w 0x22ca005c01f0032 0x231c4478009044e 0x5e001800b0f4e 0x231c4478341001d)) (q (w 0x1f1a007c0030016 0x2c46240199762 0x79446a8716803f 0x23c44818a70804b) (w 0x6cc36986d511d2 0x50418e84df09d2 0x943f284ad0b22 0x22a445c8005003e)))) (q (q (q (w 0x3c005800906c6 0xd2007c001002e 0x231c00780258052 0x2c44780091166) (w 0x64012400f8006 0x223c00b800f003e 0x2400588b3118e 0x2efc115400f8006)) (q (w 0x19040d185b1073e 0x4200bc9e907d6 0x2c4c47882b10556 0x164419f84b50c42) (w 0x139400b87c7118a 0x1404787e502a6 0x22cc46388a91172 0x3f400785110012))) (q (q (w 0x4001800b0f4e 0xd8c68f85388023 0x2c23280090022 0x2aac1094011801e) (w 0x139400683250cea 0x3c00884450fca 0xd8a002c00b000a 0x2400880050026)) (q (w 0x9a002c00b001e 0x3dc07e808f0f0a 0x227400488b30f4e 0x16fa006c00b000a) (w 0x231415c8591067e 0x168420884270f06 0xe9c03e82c5077a 0x8c05987c7002a))))) (q (q (q (w 0x2445988c71152 0x340b18005113a 0x3600180010016 0x774213810700e9) (w 0x12ec19f8d230f06 0x22a4047810b0f8e 0x14e4002889d1166 0x1194004800d06c6)) (q (w 0x2c3d38021001e 0x288438740118002 0x1d7c473805311aa 0x52421686d30daa) (w 0x393c1cf801c8027 0x1c0578d430772 0x33406780970132 0x1e5421381db1222))) (q (q (w 0xd9415282b90f06 0x22cc46388b90026 0x119429c8005113a 0x341b1803b0f8e) (w 0x4400788a90012 0xc000800b0fca 0xc4568191000b 0xe002805b0002)) (w 0x4001801b1651 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h16 h27 h28 h31 h32 h44 h52 h56 h58 h59 h64 h79 h100 h108 h120 h122 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3999,(R u1 Z3 1),(R u1 Z3 1)⟩,Z920,(R u101 Z1985 101),(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨(R u100 Z180 100),(R Z4122 u126 126),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1111 85),Z2222,Z3446⟩,⟨Z474,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2409,Z3716⟩,⟨(R Z617 u108 108),(R u100 Z1749 100),(R u37 (R u21 Z2716 21) 37),Z3911⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z954 27),(R u100 Z2048 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4140,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),Z2330,Z3505⟩,⟨Z498,(R u85 Z1481 85),Z2464,Z3769⟩,⟨Z678,(R u100 Z1798 100),Z2806,Z3933⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1020,(R u121 Z2109 121),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨⟨Z389,Z4160,Z389,Z389⟩,(R (R Z1232 u96 96) u120 120),Z2354,Z3574⟩,⟨(R u27 Z518 27),Z1517,(R u52 Z2553 52),Z3859⟩,⟨Z720,(R u37 Z1878 37),(R u56 Z2869 56),Z3954⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4090,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1068 85),(R Z2168 u122 122),Z3341⟩,⟨(R u65 Z443 65),(R (R Z1312 u28 28) u58 58),Z2387,Z3632⟩,⟨(R (R Z564 u79 79) u91 91),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R Z2641 u116 116),Z3882⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1913 37),(R u121 Z2942 121),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4003,(R u1 Z11 1),(R u1 Z11 1)⟩,Z925,(R u101 Z1996 101),(R u57 Z3111 57)⟩,⟨⟨Z184,Z4126,Z184,Z184⟩,(R u21 Z1130 21),Z2299,Z3454⟩,⟨Z479,Z1434,Z2416,Z3724⟩,⟨Z622,(R u100 Z1753 100),(R u101 (R u85 Z2742 85) 101),Z3918⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4026,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R Z2061 u120 120),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨Z317,Z4145,Z317,Z317⟩,(R u32 Z1190 32),Z2339,Z3521⟩,⟨Z502,Z1496,Z2477,Z3789⟩,⟨Z690,Z1808,(R u56 Z2814 56),(R Z3938 u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4047,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1037 u116 116),Z2135,Z3321⟩,⟨⟨Z402,(R Z4167 u126 126),Z402,Z402⟩,(R u57 (R u27 Z1239 27) 57),Z2366,Z3579⟩,⟨(R u27 Z522 27),Z1525,(R (R Z2588 u116 116) u122 122),Z3864⟩,⟨Z735,(R u101 Z1890 101),(R (R u56 Z2883 56) u64 64),(R Z3959 u126 126)⟩⟩,⟨⟨⟨Z139,Z4098,Z139,Z139⟩,(R u21 Z1077 21),Z2188,Z3395⟩,⟨(R u65 Z450 65),Z1319,Z2391,Z3651⟩,⟨(R (R Z589 u28 28) u44 44),Z1659,(R Z2645 u116 116),Z3886⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1936 101),(R u121 Z3026 121),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,Z2011,Z3129⟩,⟨⟨Z188,(R Z4131 u126 126),Z188,Z188⟩,(R u21 Z1142 21),(R u101 Z2311 101),Z3462⟩,⟨Z486,(R (R Z1441 u91 91) u96 96),Z2435,Z3752⟩,⟨Z651,Z1758,(R u56 Z2764 56),Z3922⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4031,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z988 u91 91),(R u57 Z2074 57),Z3245⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4149,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u56 (R u32 Z1197 32) 56),Z2343,Z3540⟩,⟨Z506,(R u32 Z1504 32),(R Z2484 u108 108),Z3830⟩,⟨(R Z697 u16 16),(R u100 Z1845 100),Z2849,Z3943⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4082,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1041 u116 116),(R Z2142 u58 58),Z3326⟩,⟨Z406,(R u57 (R u27 Z1251 27) 57),(R Z2376 u126 126),Z3613⟩,⟨Z530,(R (R Z1549 u96 96) u126 126),(R (R Z2593 u116 116) u122 122),Z3873⟩,⟨(R (R Z747 u16 16) u31 31),(R u101 Z1898 101),(R u57 Z2928 57),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z155,Z4102,Z155,Z155⟩,(R u21 Z1083 21),(R (R Z2195 u44 44) u59 59),Z3417⟩,⟨Z462,(R Z1336 u122 122),Z2398,Z3666⟩,⟨Z594,(R u37 (R u1 Z1678 1) 37),(R u56 (R u52 Z2652 52) 56),Z3900⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1941 101),(R u121 Z3037 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z941 27),(R u56 Z2031 56),(R Z3155 u126 126)⟩,⟨⟨Z288,Z4135,Z288,Z288⟩,(R u85 Z1159 85),(R u101 Z2320 101),Z3491⟩,⟨Z492,Z1447,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3760⟩,⟨(R (R Z666 u69 69) u79 79),Z1785,Z2773,Z3929⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u52 Z996 52),(R u121 Z2096 121),Z3263⟩,⟨⟨Z372,Z4156,Z372,Z372⟩,(R u56 (R u32 Z1202 32) 56),Z2347,Z3568⟩,⟨Z513,(R u32 Z1513 32),Z2511,Z3840⟩,⟨Z707,(R (R u100 Z1867 100) u116 116),(R Z2855 u120 120),Z3950⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4086,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),Z2161,Z3333⟩,⟨(R u65 Z434 65),(R Z1282 u91 91),Z2382,Z3617⟩,⟨Z547,(R (R (R Z1602 u79 79) u91 91) u96 96),Z2613,Z3878⟩,⟨Z816,(R u37 Z1907 37),(R u121 Z2937 121),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z175,Z4117,Z175,Z175⟩,(R u85 Z1106 85),(R Z2218 u108 108),Z3434⟩,⟨Z470,(R Z1340 u122 122),Z2402,Z3708⟩,⟨(R Z613 u108 108),(R u101 (R u65 Z1704 65) 101),(R u56 (R u52 Z2660 52) 56),Z3907⟩,⟨Z898,(R u37 Z1961 37),Z3085,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R u1 Z5 1),(R u1 Z5 1)⟩,Z922,(R u101 Z1986 101),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z181,Z4123,Z181,Z181⟩,(R u85 Z1112 85),Z2276,Z3447⟩,⟨Z475,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2411,Z3718⟩,⟨Z618,(R u100 Z1750 100),(R u37 (R u21 Z2719 21) 37),Z3915⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4023,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z956 27),(R u100 Z2050 100),Z3211⟩,⟨⟨Z300,Z4141,Z300,Z300⟩,(R u85 Z1171 85),Z2332,Z3508⟩,⟨Z499,(R u85 Z1487 85),Z2469,Z3774⟩,⟨Z681,(R u100 Z1799 100),(R u56 Z2811 56),Z3934⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,Z1023,Z2112,Z3317⟩,⟨⟨Z399,Z4161,Z399,Z399⟩,(R (R Z1233 u96 96) u120 120),Z2356,Z3575⟩,⟨Z519,Z1518,(R u52 Z2557 52),Z3860⟩,⟨Z721,(R u37 Z1882 37),(R u56 (R u52 Z2871 52) 56),Z3955⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4091,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1069 85),(R (R Z2169 u108 108) u122 122),Z3351⟩,⟨(R u65 Z446 65),(R (R Z1314 u28 28) u58 58),Z2388,Z3635⟩,⟨Z565,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R Z2642 u116 116),Z3883⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R u121 Z2943 121),(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4004,(R u1 Z16 1),(R u1 Z16 1)⟩,Z927,(R u101 Z1997 101),(R u57 Z3112 57)⟩,⟨⟨(R u100 Z185 100),Z4127,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1132 21),(R u101 Z2304 101),Z3456⟩,⟨Z480,Z1435,Z2420,Z3735⟩,⟨(R Z639 u5 5),(R u100 Z1754 100),(R u101 (R u85 Z2745 85) 101),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4027,(R u1 Z42 1),(R u1 Z42 1)⟩,Z972,Z2064,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨Z320,(R Z4146 u126 126),Z320,Z320⟩,(R u56 (R u32 Z1191 32) 56),Z2340,Z3522⟩,⟨Z503,Z1500,Z2481,Z3792⟩,⟨Z691,Z1809,(R u56 Z2815 56),Z3939⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4048 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1038 u116 116),(R (R Z2138 u44 44) u58 58),Z3322⟩,⟨Z403,(R u57 Z1242 57),Z2368,Z3589⟩,⟨(R u27 Z524 27),Z1532,(R (R Z2589 u116 116) u122 122),Z3866⟩,⟨Z737,(R u101 Z1891 101),(R u57 Z2924 57),Z3960⟩⟩,⟨⟨⟨Z141,(R Z4099 u126 126),Z141,Z141⟩,(R u21 Z1078 21),(R (R Z2191 u44 44) u59 59),Z3399⟩,⟨Z455,Z1325,Z2392,Z3661⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R u56 (R u52 Z2648 52) 56),Z3895⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1937 101),(R u121 Z3027 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,Z933,(R u56 Z2019 56),(R u121 Z3143 121)⟩,⟨⟨Z247,Z4132,Z247,Z247⟩,(R Z1154 u31 31),(R u101 Z2313 101),Z3465⟩,⟨Z488,(R (R Z1442 u91 91) u96 96),Z2437,Z3756⟩,⟨Z654,Z1763,(R u56 Z2767 56),Z3923⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4032 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,Z989,(R u57 Z2076 57),Z3246⟩,⟨⟨Z353,Z4151,Z353,Z353⟩,(R u32 Z1199 32),Z2344,Z3563⟩,⟨Z509,Z1507,(R Z2486 u108 108),Z3832⟩,⟨Z699,(R u100 Z1848 100),Z2850,Z3944⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z2143 u44 44) u58 58),Z3327⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),(R Z2378 u126 126),Z3614⟩,⟨(R u27 Z531 27),(R (R Z1550 u96 96) u126 126),Z2594,Z3874⟩,⟨(R (R Z748 u16 16) u31 31),(R u101 (R Z1904 u69 69) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z158,Z4114,Z158,Z158⟩,(R u21 Z1086 21),(R Z2196 u59 59),Z3418⟩,⟨Z463,(R Z1337 u122 122),Z2399,Z3668⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),(R u56 (R u52 Z2654 52) 56),Z3901⟩,⟨Z883,Z1958,(R u121 Z3039 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4016,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z944 27),(R u100 Z2042 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z291,Z4136,Z291,Z291⟩,(R u85 Z1166 85),(R u101 Z2322 101),Z3495⟩,⟨Z495,(R u21 Z1452 21),(R (R Z2459 u16 16) u64 64),Z3762⟩,⟨(R Z669 u69 69),(R Z1788 u36 36),Z2798,Z3930⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u52 Z999 52),(R u121 Z2100 121),Z3296⟩,⟨⟨(R Z377 u16 16),Z4157,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1214,Z2348,Z3569⟩,⟨(R u27 Z515 27),(R u32 Z1514 32),(R u121 Z2516 121),Z3841⟩,⟨Z713,(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z2856 u120 120),Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4087,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),(R (R Z2164 u108 108) u122 122),Z3337⟩,⟨(R u65 Z437 65),Z1288,Z2383,Z3618⟩,⟨(R (R Z559 u79 79) u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z2620 u59 59),Z3879⟩,⟨Z818,(R u37 Z1908 37),(R u121 Z2938 121),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4118,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1107 85),(R Z2219 u108 108),Z3436⟩,⟨Z471,(R u27 Z1355 27),Z2404,Z3710⟩,⟨(R Z614 u108 108),Z1712,(R u52 Z2662 52),Z3908⟩,⟨Z903,(R u37 Z1969 37),(R (R (R Z3099 u108 108) u116 116) u122 122),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4001,(R u1 Z7 1),(R u1 Z7 1)⟩,Z923,(R u101 Z1987 101),Z3105⟩,⟨⟨(R u100 Z182 100),Z4124,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1128,(R u37 Z2278 37),Z3449⟩,⟨Z476,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2413,Z3719⟩,⟨Z619,(R u100 Z1751 100),(R u37 (R u21 Z2720 21) 37),(R Z3916 u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4024,(R u1 Z37 1),(R u1 Z37 1)⟩,Z959,Z2052,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z305,Z4142,Z305,Z305⟩,Z1182,Z2333,Z3517⟩,⟨Z500,(R u85 Z1490 85),Z2471,Z3780⟩,⟨Z688,(R u100 Z1800 100),(R u56 Z2812 56),Z3935⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,Z1029,Z2117,Z3318⟩,⟨⟨Z400,(R Z4165 u126 126),Z400,Z400⟩,(R (R Z1234 u96 96) u120 120),Z2359,Z3577⟩,⟨(R u27 Z520 27),Z1519,Z2560,Z3861⟩,⟨Z722,(R u37 (R Z1888 u5 5) 37),(R u56 Z2875 56),Z3956⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4092,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1073 85),Z2170,Z3353⟩,⟨(R u65 Z447 65),Z1316,Z2389,Z3639⟩,⟨(R (R Z586 u16 16) u28 28),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R Z2643 u116 116),Z3884⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),(R u121 Z2944 121),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z929,(R u101 Z1998 101),(R u57 Z3117 57)⟩,⟨⟨(R u100 Z186 100),Z4128,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1133 21),(R u101 Z2307 101),Z3458⟩,⟨Z481,Z1436,Z2425,Z3742⟩,⟨(R Z643 u5 5),Z1755,(R u101 (R u85 Z2746 85) 101),Z3920⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4028,(R u1 Z43 1),(R u1 Z43 1)⟩,Z981,(R u57 Z2067 57),Z3239⟩,⟨⟨(R Z323 u5 5),Z4147,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1193 32),Z2341,Z3524⟩,⟨Z504,(R u32 Z1501 32),(R Z2482 u108 108),Z3823⟩,⟨(R Z694 u16 16),Z1811,Z2823,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1039 u116 116),(R (R Z2140 u44 44) u58 58),Z3323⟩,⟨Z404,(R u57 Z1245 57),Z2370,Z3591⟩,⟨(R u27 Z528 27),Z1543,(R (R Z2591 u116 116) u122 122),Z3868⟩,⟨Z742,(R u101 Z1894 101),(R u57 Z2925 57),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z149,(R Z4100 u126 126),Z149,Z149⟩,(R u21 Z1080 21),(R (R Z2193 u44 44) u59 59),Z3412⟩,⟨Z459,Z1326,Z2394,Z3663⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R u52 Z2649 52),Z3896⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1938 101),(R u121 Z3028 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4013 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z934,(R u56 Z2025 56),(R u121 Z3144 121)⟩,⟨⟨Z284,Z4133,Z284,Z284⟩,(R u85 Z1156 85),(R u101 Z2316 101),Z3467⟩,⟨Z489,(R (R Z1443 u91 91) u96 96),(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨Z663,Z1765,(R u56 Z2768 56),Z3926⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4033,(R u65 Z64 65),(R u65 Z64 65)⟩,Z990,(R u57 Z2080 57),Z3258⟩,⟨⟨Z359,(R Z4152 u126 126),Z359,Z359⟩,(R u56 (R u32 Z1200 32) 56),Z2345,Z3564⟩,⟨Z510,(R u32 Z1511 32),(R Z2487 u108 108),Z3833⟩,⟨Z701,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2851,Z3947⟩⟩,⟨⟨⟨Z113,Z4084,Z113,Z113⟩,(R u85 Z1060 85),Z2148,Z3328⟩,⟨(R u1 Z411 1),(R u121 Z1271 121),(R Z2379 u126 126),Z3615⟩,⟨(R u27 Z532 27),(R (R Z1552 u96 96) u126 126),(R u52 Z2598 52),Z3875⟩,⟨(R (R Z749 u16 16) u31 31),Z1905,(R u121 Z2935 121),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4115,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1103 85),Z2215,Z3432⟩,⟨Z465,(R Z1338 u122 122),Z2400,Z3670⟩,⟨Z603,(R u101 (R u65 Z1698 65) 101),(R u52 Z2656 52),Z3904⟩,⟨Z894,(R u37 Z1959 37),Z3052,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z945 27),(R u100 Z2044 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z295 u69 69),Z4138,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1167 85),Z2325,Z3500⟩,⟨Z496,(R u21 Z1456 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3763⟩,⟨(R (R Z670 u69 69) u79 79),(R u100 Z1796 100),(R (R Z2800 u120 120) u126 126),Z3931⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1010 u28 28),(R u121 Z2102 121),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨⟨(R Z378 u16 16),(R Z4158 u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1220,Z2349,Z3570⟩,⟨Z516,(R u32 Z1515 32),Z2537,Z3854⟩,⟨Z718,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u56 (R u52 Z2860 52) 56),Z3952⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1065 85),(R (R Z2166 u108 108) u122 122),Z3339⟩,⟨(R u65 Z440 65),(R (R Z1310 u28 28) u58 58),Z2385,Z3619⟩,⟨(R (R Z561 u79 79) u91 91),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2636,Z3880⟩,⟨Z821,(R u37 Z1910 37),(R u121 Z2939 121),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4119,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1108 85),(R Z2220 u108 108),Z3437⟩,⟨Z472,(R (R (R u27 Z1362 27) u28 28) u31 31),Z2406,Z3713⟩,⟨(R Z615 u108 108),Z1729,(R u56 (R u52 Z2665 52) 56),Z3909⟩,⟨Z906,(R u37 Z1972 37),(R (R Z3100 u116 116) u122 122),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4002,(R u1 Z9 1),(R u1 Z9 1)⟩,Z924,(R u101 Z1995 101),(R u57 Z3106 57)⟩,⟨⟨(R u100 Z183 100),Z4125,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1129,(R u37 Z2287 37),Z3452⟩,⟨Z478,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2414,Z3722⟩,⟨Z621,(R u100 Z1752 100),(R u101 (R u85 Z2736 85) 101),Z3917⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4025,(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,(R u100 Z2055 100),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨Z308,Z4143,Z308,Z308⟩,(R u32 Z1187 32),Z2335,Z3519⟩,⟨Z501,(R u85 Z1493 85),Z2475,Z3787⟩,⟨Z689,(R u100 Z1801 100),(R u56 Z2813 56),Z3937⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4045,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1036,Z2124,Z3319⟩,⟨⟨Z401,Z4166,Z401,Z401⟩,Z1235,Z2362,Z3578⟩,⟨Z521,Z1520,(R Z2566 u58 58),Z3863⟩,⟨Z723,(R u101 Z1889 101),(R u56 (R u52 Z2878 52) 56),Z3958⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4097,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2183,Z3384⟩,⟨(R u65 Z449 65),Z1317,Z2390,Z3645⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2644 u116 116),Z3885⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122),(R (R Z3979 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4008,(R u65 Z19 65),(R u65 Z19 65)⟩,Z930,Z2009,(R u57 Z3118 57)⟩,⟨⟨(R u100 Z187 100),Z4130,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1141 21),(R u101 Z2310 101),Z3460⟩,⟨Z484,Z1440,(R Z2432 u79 79),Z3746⟩,⟨Z650,Z1757,Z2753,Z3921⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4029,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z983 u91 91),(R u57 Z2070 57),Z3242⟩,⟨⟨Z336,Z4148,Z336,Z336⟩,(R u32 Z1196 32),Z2342,Z3525⟩,⟨Z505,(R u32 Z1503 32),(R Z2483 u108 108),Z3829⟩,⟨(R Z695 u16 16),Z1817,Z2824,Z3942⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4081,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1040 u116 116),(R (R Z2141 u44 44) u58 58),Z3325⟩,⟨Z405,(R u57 (R u27 Z1248 27) 57),Z2373,Z3602⟩,⟨(R u27 Z529 27),(R (R Z1548 u96 96) u126 126),(R Z2592 u122 122),Z3870⟩,⟨(R (R Z745 u16 16) u31 31),(R u101 Z1895 101),(R u57 Z2927 57),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z152,Z4101,Z152,Z152⟩,(R u21 Z1081 21),(R (R Z2194 u44 44) u59 59),Z3415⟩,⟨Z460,Z1328,Z2395,Z3665⟩,⟨Z592,(R u37 (R u1 Z1677 1) 37),(R u52 Z2651 52),Z3899⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1939 101),(R u121 Z3036 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4014 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,Z2026,(R u121 Z3150 121)⟩,⟨⟨Z287,Z4134,Z287,Z287⟩,(R u85 Z1158 85),(R u101 Z2317 101),Z3488⟩,⟨Z491,(R (R Z1445 u91 91) u96 96),(R (R Z2457 u16 16) u44 44),Z3759⟩,⟨(R (R Z665 u69 69) u79 79),Z1782,Z2770,Z3927⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,Z992,(R u121 Z2093 121),Z3260⟩,⟨⟨Z363,Z4153,Z363,Z363⟩,(R u56 Z1201 56),Z2346,Z3566⟩,⟨Z512,(R u32 Z1512 32),Z2488,Z3835⟩,⟨Z704,(R (R u100 Z1866 100) u108 108),(R Z2853 u120 120),Z3948⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4085,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1061 85),Z2150,Z3331⟩,⟨(R u1 Z417 1),(R u121 Z1280 121),(R Z2381 u126 126),Z3616⟩,⟨Z542,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u52 Z2604 52),Z3876⟩,⟨Z814,(R u37 Z1906 37),(R u121 Z2936 121),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4116,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1104 85),(R Z2217 u108 108),Z3433⟩,⟨Z469,(R Z1339 u122 122),Z2401,Z3707⟩,⟨Z605,(R u101 (R u65 Z1703 65) 101),(R u56 (R u52 Z2658 52) 56),Z3905⟩,⟨Z897,(R u37 Z1960 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z953 27),Z2046,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z296 u69 69),(R Z4139 u126 126),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),Z2329,Z3501⟩,⟨Z497,(R Z1470 u31 31),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3764⟩,⟨Z671,(R u100 Z1797 100),(R (R Z2803 u120 120) u126 126),Z3932⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1017,(R u121 Z2106 121),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,⟨⟨(R Z379 u16 16),(R Z4159 u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1230 u96 96) u120 120),Z2353,Z3572⟩,⟨Z517,(R u32 Z1516 32),Z2541,Z3858⟩,⟨Z719,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u56 Z2863 56),Z3953⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4089,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),(R (R Z2167 u108 108) u122 122),Z3340⟩,⟨(R u65 Z441 65),(R (R Z1311 u28 28) u58 58),Z2386,Z3620⟩,⟨(R (R Z563 u79 79) u91 91),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2639,Z3881⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1911 37),(R u121 Z2940 121),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z178,Z4121,Z178,Z178⟩,(R u85 Z1109 85),(R Z2221 u108 108),Z3439⟩,⟨Z473,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2408,Z3715⟩,⟨(R Z616 u108 108),(R Z1735 u36 36),(R u37 (R u21 Z2710 21) 37),Z3910⟩,⟨Z908,(R u37 Z1973 37),(R (R Z3101 u108 108) u122 122),Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
