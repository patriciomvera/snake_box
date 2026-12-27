import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2751003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139649252048936) (lf 57349) (lf 57349)) (lf 163831125229612) (lf 16040845519) (lf 69826572574823)) (node (lf 9731956871) (lf 1080961229026295952) (lf 122609976631495) (lf 8255135803)) (node (lf 1270064576834273307) (lf 4228341811) (lf 139103053717661) (lf 3260675)) (node (lf 10773348923201055662084) (lf 6912925767) (lf 1062977070778040516) (lf 3244363))) (node (node (node (lf 10000343173) (lf 131955623329876) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 123709085573265) (lf 140203907735727)) (node (lf 1812111379) (lf 837769598330101906) (lf 6376104027) (lf 16980599021)) (node (lf 414347110381682700) (lf 139100905971885) (lf 15101321435) (lf 3227927)) (node (lf 30239724216359) (lf 5436399625) (lf 131407143526599) (lf 3318163))) (node (node (node (lf 4765048839) (lf 138553766936676) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 14295916691) (lf 62129655382064)) (node (lf 46731190509587) (lf 846776247694688404) (lf 68725987057755) (lf 69827176415294)) (node (lf 10403111055) (lf 17114325179) (lf 53332690051105) (lf 3227941)) (node (lf 127004935774343) (lf 6241787981) (lf 136904835899561) (lf 3252619))) (node (node (lf 9740061023700435124228) (lf 3288702993) (lf 119311307415701) (lf 2056371)) (node (lf 954848892909928580) (lf 105015642841255) (lf 105180088500219139439820828) (lf 17114734817)) (node (lf 6509830161) (lf 6778560517) (lf 1859683) (lf 3326257)) (node (lf 101716168335525) (lf 5436465223) (lf 13429788193594314162220) (lf 1867876)))) (node (node (node (node (lf 1106053) (lf 138550545711156) (lf 1106053) (lf 1106053)) (lf 12483674284) (lf 6510223439) (lf 69826572574767)) (node (lf 13892706439) (lf 3959857203) (lf 999917878962176150) (lf 16980598971)) (node (lf 14698127515) (lf 12819341499) (lf 1826911) (lf 3350935)) (node (lf 125905692598437) (lf 47834057990151) (lf 1062977070777794724) (lf 3178833))) (node (node (node (lf 11074117765) (lf 123159664394326) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 132506252353681) (lf 140203773255855)) (node (lf 3422740499) (lf 3557179412) (lf 6376087579) (lf 139105067180221)) (node (lf 121506572230805) (lf 1135011022429847708) (lf 15101321423) (lf 3195163)) (node (lf 56628540153895) (lf 5369282568) (lf 1071984270166999206) (lf 3309923))) (node (node (node (lf 10134610055) (lf 139653412798566) (lf 10134610055) (lf 10134610055)) (lf 11745419407) (lf 981902380739747986) (lf 16175177961)) (node (lf 46732801187861) (lf 30239992635415) (lf 68725718605853) (lf 17114816703)) (node (lf 14966841499) (lf 17114325167) (lf 53332622934048) (lf 3211559)) (node (lf 127005875298439) (lf 7315628109) (lf 1117024664621465768) (lf 3342715))) (node (node (lf 92368171745412) (lf 62125695639569) (lf 990909030104334484) (lf 137454121795762)) (node (lf 1252030384766599174) (lf 855785096552530070) (lf 123709890978005) (lf 16712081633)) (node (lf 15100813457) (lf 11953940565911115702276) (lf 15436906723) (lf 3309887)) (node (lf 128105521160357) (lf 7449731143) (lf 132507057823917) (lf 2064508)))) (node (node (node (node (lf 1089541) (lf 123157516910646) (lf 1089541) (lf 1089541)) (lf 3020201997) (lf 7583965261) (lf 13503584177088541540430)) (node (lf 6493974569610265067656) (lf 3959840787) (lf 123709622509781) (lf 1144052860663316666)) (node (lf 14698373275) (lf 16845889723) (lf 69825498701911) (lf 3293453)) (node (lf 99517413499013) (lf 127008023109831) (lf 61029808136231) (lf 3178845))) (node (node (node (lf 13221798021) (lf 125359358771296) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 5839167571) (lf 1974385)) (node (lf 12013707411) (lf 103915996995749) (lf 14832853147) (lf 139104127525053)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 17114587355) (lf 3178785)) (node (lf 10846928735012546469894) (lf 745551) (lf 132506789404901) (lf 3244397))) (node (node (node (lf 13355901063) (lf 138555109113976) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 51132995510293) (lf 1007699)) (node (lf 99516339626131) (lf 30239925518358) (lf 68725987057741) (lf 140204578824383)) (node (lf 999887088542466190) (lf 4161142816) (lf 123709890961617) (lf 3326247)) (node (lf 1384489) (lf 15906513101) (lf 62129722662989) (lf 131951059927056))) (node (node (lf 86321394720901) (lf 132503030849705) (lf 52232641372183) (lf 16711884985)) (node (lf 14429642899) (lf 101717107974313) (lf 139103053766813) (lf 139654621692128)) (node (lf 29140078370853) (lf 125908377182341) (lf 59930162274341) (lf 3227973)) (node (lf 8560118009301034123428) (lf 4058707078566841466894) (lf 139104127590605) (lf 117658213859356)))) (node (node (node (node (lf 2483200005) (lf 138550679928886) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 6510223377) (lf 140203907735783)) (node (lf 7674638256168252850312) (lf 12148170899) (lf 123159866687700) (lf 8389607532)) (node (lf 51129505521691) (lf 103916399665309) (lf 12913153249393756520526) (lf 3293461)) (node (lf 810742502202318980) (lf 117661570228358) (lf 60480052314150) (lf 3342685))) (node (node (node (lf 2617319431) (lf 139653010145376) (lf 2617319431) (lf 2617319431)) (lf 4228243471) (lf 5839151123) (lf 62129722499121)) (node (lf 14161240211) (lf 101716973625493) (lf 16846119067) (lf 69827243532351)) (node (lf 12819112091) (lf 69823216672815) (lf 17114587343) (lf 3293473)) (node (lf 96218610196615) (lf 1794255) (lf 132506789404841) (lf 3244399))) (node (node (lf 1140924423) (lf 3288719377) (lf 50583239688212) (lf 679987)) (node (lf 117108525670533) (lf 101717107957911) (lf 51132995575837) (lf 17114833137)) (node (lf 999903581216882830) (lf 6778626117) (lf 15101304993) (lf 3260715)) (node (lf 26391030841380) (lf 15906611405) (lf 62129722466349) (lf 1490998))) (node (node (lf 112710479126669) (lf 132503030833297) (lf 51682885550102) (lf 8389615707)) (node (lf 14429905047) (lf 101717040857256) (lf 123709890863261) (lf 3195139)) (node (lf 55528088969221) (lf 1630279) (lf 59380406452260) (lf 3260743)) (node (lf 8560118009301034107016) (lf 14027448463) (lf 1080994217999302828) (lf 116559507521576))))) (node (node (node (node (node (lf 155653) (lf 100067638165556) (lf 155653) (lf 155653)) (lf 1433773) (lf 16040714383) (lf 62129856897103)) (node (lf 11745239183) (lf 1080961228892078224) (lf 118211661586583) (lf 13946306041455445753914)) (node (lf 1270064576834265106) (lf 4228341787) (lf 139103053652125) (lf 3293443)) (node (lf 10773348927599370608644) (lf 5839052807) (lf 1062977070778040484) (lf 3260747))) (node (node (node (lf 11074084997) (lf 136353669906516) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 132505178595473) (lf 140203773452495)) (node (lf 3422724115) (lf 1482805) (lf 8255152219) (lf 16980599005)) (node (lf 88521223397525) (lf 139100905971869) (lf 123710025162959) (lf 3277079)) (node (lf 25841275035655) (lf 5436383241) (lf 127008828350631) (lf 3342687))) (node (node (node (lf 10134560903) (lf 139653278580836) (lf 10134560903) (lf 10134560903)) (lf 11879702671) (lf 14698602707) (lf 16175194349)) (node (lf 46732801122323) (lf 846777897163456660) (lf 53332555816989) (lf 69826371108926)) (node (lf 12819062935) (lf 12819292335) (lf 53332689952801) (lf 3260709)) (node (lf 100617059360903) (lf 7315529805) (lf 136905372803241) (lf 3187075))) (node (node (lf 92918464454791) (lf 7583703085) (lf 990910679573217476) (lf 1859795)) (node (lf 1237015) (lf 100617327796375) (lf 105181121531399715726983196) (lf 16980582641)) (node (lf 1297089471455658000) (lf 55531042086981) (lf 6913040483) (lf 3227955)) (node (lf 101716705222823) (lf 6376005711) (lf 13429788191944442740780) (lf 1884262)))) (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 7583965263) (lf 69826438291535)) (node (lf 13892968591) (lf 3557187603) (lf 972895731106496662) (lf 17114816731)) (node (lf 120407060603027) (lf 12685107355) (lf 53332690034775) (lf 3178761)) (node (lf 99517145063557) (lf 56630151012359) (lf 1892455) (lf 3211601))) (node (node (node (lf 13221601413) (lf 125358687682646) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 1080987069898670284) (lf 1080995317645164718)) (node (lf 3025491222364862709779) (lf 29140413874196) (lf 4501428942933745877018) (lf 16980484317)) (node (lf 103914386186381) (lf 1564735) (lf 17114603743) (lf 3277083)) (node (lf 56627600613383) (lf 5369266184) (lf 1044962122311188646) (lf 3342691))) (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 1744981) (lf 16175177905)) (node (lf 46732801122309) (lf 34638307581975) (lf 53332555767885) (lf 17114718431)) (node (lf 12819030159) (lf 4228259873) (lf 53332622835744) (lf 3227943)) (node (lf 819750800968704134) (lf 3984911095072614285324) (lf 1117024664621449384) (lf 1179664))) (node (node (lf 92368641532038) (lf 7583703057) (lf 990910679573102740) (lf 2039929)) (node (lf 1252047976952643590) (lf 828762948696850582) (lf 123709890977949) (lf 139654890193136)) (node (lf 123705863938193) (lf 125908377247941) (lf 1876069) (lf 3326271)) (node (lf 128105521225897) (lf 5302181903) (lf 139104396091597) (lf 2080894)))) (node (node (node (node (lf 1409359877) (lf 125356540198966) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 62128917192781) (lf 13503521126143398363182)) (node (lf 7674566190327676371080) (lf 11289668611578937106450) (lf 136903762043093) (lf 2072701)) (node (lf 981886983818403986) (lf 12550824091) (lf 69825498701903) (lf 3178773)) (node (lf 125906229502117) (lf 118211393151111) (lf 60480052543558) (lf 3244381))) (node (node (node (lf 7231862348606289805445) (lf 126458870415456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243495) (lf 6107603027) (lf 62129856946257)) (node (lf 14161191059) (lf 103915996995733) (lf 16846151899) (lf 1139548160517701820)) (node (lf 8117414157133615939724) (lf 8523341879) (lf 140202699579599) (lf 3211553)) (node (lf 10847144907794660253702) (lf 181425459019852) (lf 136904835916005) (lf 3309933))) (node (node (node (lf 13356032135) (lf 139654620758136) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 50583239802948) (lf 1007667)) (node (lf 117108525670547) (lf 34088551759894) (lf 53332555702301) (lf 140203773386943)) (node (lf 999903581619568790) (lf 393248) (lf 15101305049) (lf 3162411)) (node (lf 26940786663461) (lf 14832738501) (lf 62129722662957) (lf 1277980))) (node (node (lf 95117487743109) (lf 132503030849681) (lf 51682885648454) (lf 136904768684216)) (node (lf 118209782145171) (lf 136901614297269) (lf 123709890928845) (lf 138555110064352)) (node (lf 55528357437477) (lf 116561924366468) (lf 59380406698052) (lf 3293509)) (node (lf 8560081976655523119240) (lf 14027448519) (lf 139104127590573) (lf 125354795368476)))) (node (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 15906250925) (lf 7583965201) (lf 132507192058063)) (node (lf 7674638256168252833928) (lf 12550856883) (lf 136354006221012) (lf 8389607516)) (node (lf 18143888187405) (lf 139100906021045) (lf 12913288357932669026382) (lf 3326229)) (node (lf 1026915284316102788) (lf 126457663250566) (lf 131407277777095) (lf 3211615))) (node (node (node (lf 4764803079) (lf 126459138850916) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 12470404365078758055954) (lf 62129789829200)) (node (lf 7748434236364146507923) (lf 846777897163571364) (lf 9224371956933029675162) (lf 69826438225983)) (node (lf 10805764239) (lf 11732696719070832541742) (lf 9371954918371161194702) (lf 3326241)) (node (lf 127005338443943) (lf 14631420108) (lf 136904835915945) (lf 3285391))) (node (node (lf 2751537159) (lf 7583703087) (lf 117112149942421) (lf 67076786634802)) (node (lf 117110136348821) (lf 105015777091751) (lf 68725718556701) (lf 17114833121)) (node (lf 1318945) (lf 5167947781) (lf 15101272273) (lf 3309867)) (node (lf 22542538801160) (lf 15906480269) (lf 68726792429645) (lf 1736788))) (node (node (lf 95118293049477) (lf 132503030800529) (lf 119311441748119) (lf 8389615675)) (node (lf 118209782145159) (lf 136351858475176) (lf 139103322218653) (lf 3219847)) (node (lf 55528894341157) (lf 5839118407) (lf 130307766132901) (lf 3293511)) (node (lf 385069) (lf 14966972615) (lf 1135039063399170220) (lf 117659019165736))))) (node (node (node (node (node (lf 155655) (lf 126455917625396) (lf 155655) (lf 155655)) (lf 1532077) (lf 8781650092566125265038) (lf 62129856897071)) (node (lf 13892722831) (lf 1466419) (lf 122609976533143) (lf 17114833147)) (node (lf 10537361555) (lf 8254906427) (lf 9298167940976811344076) (lf 3318163)) (node (lf 99517413531813) (lf 6912794631) (lf 1044961022799544484) (lf 3293515))) (node (node (node (lf 13221568645) (lf 138552693194836) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 123709085556881) (lf 140203773452463)) (node (lf 5570207763) (lf 29140480991253) (lf 6376087635) (lf 16980598973)) (node (lf 121506840682651) (lf 139100905906333) (lf 140202833862871) (lf 3293463)) (node (lf 56628003282983) (lf 5369282628) (lf 131407143297191) (lf 3162467))) (node (node (node (lf 11208302727) (lf 136354877866086) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 14430134419) (lf 132507192107185)) (node (lf 29139004465157) (lf 1499191) (lf 68725718605909) (lf 17114816751)) (node (lf 14966546583) (lf 140200551833775) (lf 53332555735073) (lf 3309861)) (node (lf 127005875364007) (lf 6241755205) (lf 1080992019110461608) (lf 3219847))) (node (node (lf 92918464454789) (lf 3288670225) (lf 990910679573217428) (lf 1859763)) (node (lf 47832446984211) (lf 105015642742935) (lf 105181121531399715726917660) (lf 16980582625)) (node (lf 10805813393) (lf 46734412128261) (lf 194620404039779) (lf 3309875)) (node (lf 101716705222821) (lf 7449747535) (lf 139104396091621) (lf 1966192)))) (node (node (node (node (lf 1204359) (lf 116560447045686) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 62128917192783) (lf 69826438291503)) (node (lf 927837190414786694) (lf 3959873587) (lf 999917878962077846) (lf 17114816699)) (node (lf 12550627475) (lf 16845873339) (lf 69825498701915) (lf 3211529)) (node (lf 125906229469349) (lf 56630687883271) (lf 61029808365607) (lf 3293521))) (node (node (node (lf 11074183301) (lf 131955757547606) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 1080978823360118928) (lf 1144046262788145326)) (node (lf 10134659219) (lf 3557064724) (lf 14967087323) (lf 16980484285)) (node (lf 6936696433977169445004) (lf 4228341815) (lf 140202699612375) (lf 3293467)) (node (lf 56628540203047) (lf 647245) (lf 1071984270166769830) (lf 3178861))) (node (node (node (lf 13355835527) (lf 138554572243056) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 51132995625029) (lf 8892402629997261095088)) (node (lf 10182836931262867980292) (lf 34088551858214) (lf 68725987057749) (lf 17114718399)) (node (lf 14966841495) (lf 507952) (lf 53332488618016) (lf 3260711)) (node (lf 1035927981531660455) (lf 14027432133) (lf 1941613) (lf 92368640737296))) (node (node (lf 92368641532036) (lf 91882494582086001678942224) (lf 1761367) (lf 16712016089)) (node (lf 1252047979033059334) (lf 855785096552431766) (lf 139103053766869) (lf 139654890193120)) (node (lf 123156108116112) (lf 117111747289221) (lf 59930162520133) (lf 3350935)) (node (lf 128105521160329) (lf 7449862223) (lf 139104396091565) (lf 92369446043676)))) (node (node (node (node (lf 2483101701) (lf 126456051843126) (lf 2483101701) (lf 2483101701)) (lf 7315234829) (lf 53331750395921) (lf 13503584177088541343790)) (node (lf 7674638247921714299016) (lf 12282405043) (lf 136904298930391) (lf 68727732019293)) (node (lf 1286173) (lf 16845856923) (lf 69825364451415) (lf 3227925)) (node (lf 125905692565637) (lf 127007486173319) (lf 60480052543526) (lf 3277149))) (node (node (node (lf 1105927) (lf 131956428636256) (lf 1105927) (lf 1105927)) (lf 3154436111) (lf 5704933395) (lf 62129856946225)) (node (lf 14161207443) (lf 103916265447589) (lf 14967070875) (lf 2089087)) (node (lf 8117414155484147122316) (lf 8523341871) (lf 14967038159) (lf 3244321)) (node (lf 10847144912193109417990) (lf 1695949) (lf 128108608659625) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 139654889193596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719401) (lf 50583239802900) (lf 811091)) (node (lf 117110136283283) (lf 279253416822489110) (lf 68725987057693) (lf 1148555359906676926)) (node (lf 999903581619568782) (lf 1613893) (lf 123709890961569) (lf 3195179)) (node (lf 22542605918217) (lf 15906480325) (lf 68727060930637) (lf 1376296))) (node (node (lf 112709673787525) (lf 97318390276241) (lf 51682885648406) (lf 2056315)) (node (lf 12282159239) (lf 136901614297257) (lf 139103322218709) (lf 3162371)) (node (lf 29139809902597) (lf 125358017388676) (lf 59380406698020) (lf 3342661)) (node (lf 8560118005452542083208) (lf 14966989007) (lf 130307497500845) (lf 138548935098396)))) (node (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 62128917192721) (lf 132507192058031)) (node (lf 1204243) (lf 12282388627) (lf 136354476007638) (lf 68727664902236)) (node (lf 51129505521685) (lf 139100906021021) (lf 12913288357382577635406) (lf 3162391)) (node (lf 1026919682631049348) (lf 5436399685) (lf 131407277777063) (lf 3277151))) (node (node (node (lf 2617434119) (lf 131956697071716) (lf 2617434119) (lf 2617434119)) (lf 4058562945784431820814) (lf 14430150867) (lf 62129789829168)) (node (lf 1220629) (lf 846777897163571348) (lf 1810525) (lf 69827176546398)) (node (lf 12819112087) (lf 12819325111) (lf 1843297) (lf 3178789)) (node (lf 100616656707719) (lf 1679437) (lf 136905372803301) (lf 3309935))) (node (node (lf 2751537157) (lf 3288703017) (lf 121510599237829) (lf 2056419)) (node (lf 117110136283269) (lf 105015777091735) (lf 68725718491165) (lf 17114800369)) (node (lf 2214830097) (lf 6778691653) (lf 15101272225) (lf 3326251)) (node (lf 26391030841352) (lf 8707854109071898083468) (lf 68726792429613) (lf 1753174))) (node (node (lf 112711552966797) (lf 1080961229026328744) (lf 122610110881991) (lf 8523833435)) (node (lf 1269787) (lf 136351858458792) (lf 139103053717709) (lf 3227907)) (node (lf 55528894275589) (lf 6912860231) (lf 128108474179749) (lf 3162443)) (node (lf 483373) (lf 16040714439) (lf 1135037413527748780) (lf 131952670539816))))) (node (node (node (node (node (lf 141838207991812) (lf 131953475846196) (lf 141838207991812) (lf 141838207991812)) (lf 1532079) (lf 1712209) (lf 69826572574799)) (node (lf 11745222791) (lf 3691421747) (lf 999917878962176198) (lf 16980599003)) (node (lf 12550643867) (lf 549473243359494170) (lf 9298167940976811278492) (lf 3326211)) (node (lf 95119098552453) (lf 56630687948871) (lf 1062975421309026468) (lf 3342667))) (node (node (node (lf 10000375941) (lf 139652204838996) (lf 10000375941) (lf 10000375941)) (lf 15906218125) (lf 132505178579089) (lf 131407143362735)) (node (lf 1812127763) (lf 3557179428) (lf 8255168603) (lf 139105067180253)) (node (lf 103914386186389) (lf 1135011022429913260) (lf 15101321431) (lf 3326231)) (node (lf 30239321546759) (lf 4698177544) (lf 1071984270166999238) (lf 3228003))) (node (node (node (lf 13355786375) (lf 138553901154406) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 14698569875) (lf 16175194289)) (node (lf 46731190509573) (lf 34638307680295) (lf 51133398294557) (lf 17114816735)) (node (lf 12819062927) (lf 17114325175) (lf 53332622934096) (lf 3326245)) (node (lf 127005338427527) (lf 7315497029) (lf 1117020816129425576) (lf 3309947))) (node (node (lf 79174032212100) (lf 7583703081) (lf 972894631594852500) (lf 1728691)) (node (lf 47832446984199) (lf 855785096552530086) (lf 105181121517887267174711324) (lf 16980517089)) (node (lf 15100813469) (lf 55531042021381) (lf 15504023779) (lf 3277119)) (node (lf 101716168319113) (lf 6375989319) (lf 132507057823949) (lf 2031736)))) (node (node (node (node (lf 9798992004) (lf 117659958689846) (lf 9798992004) (lf 9798992004)) (lf 7315267629) (lf 6510223437) (lf 69826438094895)) (node (lf 97316511015049) (lf 3691405331) (lf 999917328870719638) (lf 16846119099)) (node (lf 14698111123) (lf 12819325107) (lf 53332690001999) (lf 3326217)) (node (lf 125905424130181) (lf 12027736550504854511622) (lf 56631493189671) (lf 3277139))) (node (node (node (lf 13221666949) (lf 139652339056726) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 1728595) (lf 1144045712428351662)) (node (lf 10403094675) (lf 101716973740181) (lf 16846135515) (lf 16980353213)) (node (lf 8117288054694580748428) (lf 8523341883) (lf 14967070935) (lf 3326235)) (node (lf 56628540137479) (lf 745549) (lf 1071983720075411622) (lf 3195245))) (node (node (node (lf 11208417415) (lf 139654083887216) (lf 11208417415) (lf 11208417415)) (lf 16040452239) (lf 51132995624981) (lf 1007715)) (node (lf 10182981046450943836164) (lf 34088551858198) (lf 53332555767837) (lf 140204578824415)) (node (lf 855771900466610318) (lf 507936) (lf 15101321433) (lf 3309863)) (node (lf 1035923583082487942) (lf 14832771277) (lf 68727060930661) (lf 117657408552976))) (node (node (lf 9887652997286160605188) (lf 97318524493969) (lf 52232641470487) (lf 16712016057)) (node (lf 12282159251) (lf 855784546461073558) (lf 121510733455517) (lf 139654890127584)) (node (lf 1351717) (lf 125907840311429) (lf 59930162520101) (lf 3178821)) (node (lf 6789194545579406164104) (lf 7449731087) (lf 132507057627309) (lf 116558702215196)))) (node (node (node (node (lf 4630585349) (lf 131953610063926) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 7584096337) (lf 13503584176538181550126)) (node (lf 7674638256168252850316) (lf 12550840499) (lf 136904298930389) (lf 68727664902236)) (node (lf 18143888236565) (lf 9224227824150620029082) (lf 69825364418639) (lf 3277077)) (node (lf 125906229436549) (lf 127008023044231) (lf 56631426072614) (lf 3293533))) (node (node (node (lf 1543577607) (lf 138553498501216) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 6107619411) (lf 62129856716849)) (node (lf 12013756563) (lf 103916265447573) (lf 14698569883) (lf 69827243663455)) (node (lf 8117414157133615890572) (lf 69823216705591) (lf 17114587351) (lf 3277089)) (node (lf 100617059377319) (lf 1794253) (lf 136905372803303) (lf 3211631))) (node (node (lf 1122313) (lf 62125695688745) (lf 46734747664404) (lf 811059)) (node (lf 99516339626117) (lf 101717107957927) (lf 68725718556749) (lf 17114833145)) (node (lf 999903581619536014) (lf 5704884293) (lf 15101305041) (lf 3244331)) (node (lf 26940786663433) (lf 13758931085) (lf 68727060930605) (lf 1474612))) (node (node (lf 95118293082253) (lf 132503030833321) (lf 47834259308566) (lf 8523849851)) (node (lf 14429642887) (lf 136901614280873) (lf 123709890928797) (lf 3187075)) (node (lf 55528894308389) (lf 125358554259588) (lf 55531914428452) (lf 3211591)) (node (lf 8560118009301034123400) (lf 16040730831) (lf 139104127393965) (lf 100066832859176)))) (node (node (node (node (lf 9463472261) (lf 126458065109076) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 101553901350691461298487312) (lf 140203907735759)) (node (lf 1543675923) (lf 12550824083) (lf 136354476007636) (lf 8389492828)) (node (lf 144131132739452940) (lf 103915996946589) (lf 123710025195735) (lf 3211543)) (node (lf 1368103) (lf 4765294601) (lf 128108608413863) (lf 3293535))) (node (node (node (lf 4764917767) (lf 136354743648356) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 14698586323) (lf 62129789599792)) (node (lf 29139004465171) (lf 828761849185206420) (lf 53332555817045) (lf 69827176546366)) (node (lf 14966595735) (lf 140200551866551) (lf 53332690051153) (lf 3195173)) (node (lf 127005875314855) (lf 5436448837) (lf 132506789388457) (lf 3342703))) (node (node (lf 2751602697) (lf 62125695672361) (lf 121510599237781) (lf 2056403)) (node (lf 810733704834072708) (lf 101717107859607) (lf 105181121531399715726983244) (lf 17114800353)) (node (lf 6509830173) (lf 5704818693) (lf 8302034753247350751392) (lf 3244337)) (node (lf 26391030824968) (lf 1695823) (lf 13429734148748914294828) (lf 1835104))) (node (node (lf 918828892453707908) (lf 1080961229026328720) (lf 119311441649815) (lf 8523833403)) (node (lf 1270064574820999186) (lf 1531963) (lf 121510330736797) (lf 3252619)) (node (lf 10773132750418941878276) (lf 5302181895) (lf 130307497435301) (lf 3195211)) (node (lf 483375) (lf 13893165199) (lf 1957999) (lf 138549740404776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ca42bc38108e5 0x1a42cc3870a1e 0xb0a42dc0e501ce 0x217606b8191063e) (w 0xb0a42fc29505d1 0x1b02430c0d70316 0x10c423a48638cee 0x1a5c328845290cb)) (q (w 0x173c1ae857890cf 0x21ae32886c090d3 0xb42436c533090d 0xb32437c5970cae) (w 0x60410083390342 0x1bdc37f873d0eae 0x21c600386f50dfa 0x1afa439c6650b51))) (q (q (w 0x6142fc48758c02 0x116c1ea82c1031a 0x194c16748778cce 0x11d243dc6c110f3) (w 0x34c007487d8cb2 0x118c232802f10ff 0x220e14382ce9103 0xaf2442c43108a9)) (q (w 0x4b20f3c2c103ce 0x44a443c10501a2 0x1d32444c29d0536 0x158c2c9474d8f76) (w 0x223621884729117 0x1dfa447c62104a1 0xd2410448918f8a 0x22561a382ec9127)))) (q (q (q (w 0xba244bc6550aed 0x1f643f58899868e 0x227629384889137 0x11cc44fc6510d79) (w 0x228e14a88989143 0x152452c3330d81 0x1f1439448a78382 0x22a638f80e88e53)) (q (w 0xb32455c1850411 0xaaa11ac239046a 0x17343594239850e 0x14dc24648ad897a) (w 0x1c163828724915f 0xecc3ad87a10f09 0x2c400747258402 0x22c631082088163))) (q (q (w 0xaf2459c1bd05d5 0x22de06a88b58532 0x228245cc0d5001d 0x1d721f5c3eb07de) (w 0x11921f7c2010e12 0x195c2bb475d887a 0x1c863e087209143 0xeea45dc50108c9)) (q (w 0x22fe27788bd89fe 0x822393c7090e4d 0x6fc2d648c1842e 0x231619182bc9187) (w 0x822463c1b705d9 0x173c3f048c9867e 0x233626687e89197 0x1b02467c43108ad))))) (q (q (q (q (w 0x199c17548d18cfa 0x235627883ba91a7 0x80246bc65908ad 0xf4c1dd475b8eb6) (w 0x42c25d44ad895a 0xa54462410b888e 0x231645f8880888f 0xab246cc0dd1171)) (q (w 0x1c404848db82ee 0x237e0ad835291bb 0x23141b684af0a0d 0x1192470c46708ca) (w 0x1a42256c467095a 0x1b1e10384b30d8e 0x1b1c25682af0cd1 0x238e33b869a855f))) (q (q (w 0x37447086d50fd6 0x122426a80f1001e 0x10f446282af0fa6 0x14f417c87e90fb6) (w 0x1b743f242af858a 0x1f62472c7eb11c3 0x1a6a473c7d705e6 0x19a426a88e98cea)) (q (w 0x1f6446282d70fa6 0xd42475c43d0fd2 0xdac3f048ed8666 0xb32477c46311b6) (w 0x160c3f048f18666 0x1a7c479c5cd0b9e 0x1b743f487e509aa 0xa1c47887eb0dae)))) (q (q (q (w 0x7843e987d90fae 0x1f5446281bf05ee 0x23d6339843d033e 0x76247bc177054d) (w 0xf542fd48f984ce 0x12d625a853a91f7 0x1faa29dc68f0cd1 0xaa2347c5110daa)) (q (w 0x23c43f548fd8cb2 0xbc05848ff8dae 0x23fc283846308ca 0x19a414282d70fb2) (w 0x2c608a819f0a7a 0xb34239832b0d1d 0x240637187e88d1f 0x1fac481c51108e5))) (q (q (w 0x241e16d89058daa 0x241c3ec82870d1d 0x67c1bc80b1085e 0x152a058c67300a6) (w 0x241e288868f882e 0x1b8c3f587e502be 0x135434d49098dae 0x19d448487e91217)) (q (w 0xe641dc83fb0162 0x3a058c05308da 0x12240178909815a 0x12bc259846308ca) (w 0xb5c17c44b3887a 0x7442598669121b 0xe4421e88f50776 0x169402980b10fba)))))) (q (q (q (q (q (w 0x1f5c2cf86730b46 0xa1c47f86c68163 0x12ce0cf87d90396 0xb1447584fd11dd) (w 0x19cc25680bd0966 0x12b60e8843d076a 0x12b424482df05f1 0x10f40e8890d0cd2)) (q (w 0x2c41da839911ea 0x167c33985a300a6 0x23a43f440b18fae 0x19040b788f2895b) (w 0x12ce20b826703b2 0x220425e85010959 0x2c43e980530cbe 0xecc44887b6895b))) (q (q (w 0x2412440c6130d8f 0x10f43ee839907f6 0xb6c16b8669085e 0xbe6029837905f2) (w 0x14c1cc843d1189 0x16940e882f8918b 0x12b42cf86730b46 0x23a619582cc85f3)) (q (w 0x23c43f588eb8daa 0x1f540df87d9050e 0x12b446283fb05f2 0x67c3eb80b10fa6) (w 0x12cc3f440b18b4a 0x57c1a942f98fca 0x1b5c36e82f8895b 0x19cc17b87d5033e)))) (q (q (q (w 0x1f4c0af88ec85f3 0x194c45244b3918a 0xaba462c51111e2 0x12cc13387e50dc6) (w 0x1fac46287dd0722 0x1f540e5824705f2 0xa8c17b82f311ce 0x14c0cf86730162)) (q (w 0x112c2d185a50b3e 0xabe46f81568163 0xaba17cc1610a95 0xa1c16644b384ce) (w 0x23be02f87ca91bf 0x1d5c47ac7c10df9 0x8842fd48ff800e 0x19a2482c5810b0a))) (q (q (w 0xc84104490d8d22 0x199c3578468921f 0x1f62488c2bf0586 0x244e0cf81bf118a) (w 0x66248ac17703b1 0x16042c285f3005a 0x23643eb89150fc2 0x173432049178faa)) (q (w 0x24443eb49198b02 0x7643f0816f02ee 0xc6c48749119232 0x67c48b8910921f) (w 0x1bbc2d1859f00a6 0x99c29e86310d6a 0xd541d249118faa 0x105c4898911122f))))) (q (q (q (q (w 0x124c3ee83790ce2 0xde41d249118162 0x3f40ad81549227 0x130421b84ab0a92) (w 0x1edc37d877f0766 0x1af419583350c26 0x3f633b851110c6 0x1c47ac8f50f01)) (q (w 0x103c07e49198766 0x246e3ee891301fb 0x247635e83350c25 0x222248fc67710c6) (w 0xba40ab815902ca 0xb8419e890c9113 0x38c42d87d91112 0x3f607e87e89113))) (q (q (w 0x247a486c0170751 0x222437c86fb0f6e 0x1f2c3f486b5085e 0x243423982f908f2) (w 0x14441bc891b01fa 0x22a207ec7e90fba 0x1bee00386f90df6 0xffc1ef83b901f9)) (q (w 0x1b8c029839907f6 0x19c42c589110fca 0x3f62d180b10926 0x1b52444c4d10a8d) (w 0x1f6444d83470cc2 0x216e07187eb10b6 0xa7433486c905d1 0x55c0ad854a9153)))) (q (q (q (w 0x3c45487d911d2 0x1bfc37e885b0022 0x11bc44483b30f02 0x196421787eb01c6) (w 0xcac16a4889886e 0x23a63ec819f0daa 0x1f4c486c4d50a99 0x55c0ac815b020a)) (q (w 0x10bc45488e90d92 0x23cc34c48a98cb2 0x48c09284690062 0x1b240ab81590226) (w 0xb543ec41238d1a 0x1b54334832b05c2 0x67c454800f0246 0x48e32c8651085e))) (q (q (w 0x2412092c19f05a1 0xaec3eb42d586e2 0x22a62e786408d93 0xb54474c0ef001d) (w 0x1f5413388a90fc2 0x48c09287d9037e 0x14c0cf86591112 0x1f742d185a50b3e)) (q (w 0x1f9420b87e90fd6 0x49614382a68247 0x167c1bc89171209 0x22263f284170b46) (w 0xeca479c7c10f01 0x11dc285885b11ea 0x216e1ac836108e6 0x23d62b9864f0d31))))))) (q (q (q (q (q (q (w 0x216e20b885b0749 0xafa488c64f0ae9 0x99c3204917852a 0x222442d87e09237) (w 0x1b5c36e87e50246 0xfec33880fd0fd6 0xed41dc83df07fe 0x2c424987dd0732)) (q (w 0x2c62d2805306f2 0x1a7c33b85cf11c9 0x10c448140fd8d36 0x24141aa84528247) (w 0x216e3ed87e9099a 0x1f84444c35d08a5 0x1fac36e885b11cb 0x10c43f484cd0246))) (q (q (w 0x1f5242dc3790fb6 0xb7c17a82db0966 0x1fac3f288c50fb2 0x19cc42d86d70dc6) (w 0xe6424c83b507fe 0x14c0cf853d08da 0x12ce05885a30b3e 0x86c35984bd0a99)) (q (w 0x1f2c13f81610432 0x9fe11f87e5082e 0x11fc189830f02b1 0x78c13a86730412) (w 0x110c34386690b3e 0xaba187c23f0b46 0x72c157c2e105c6 0x94c11f827f061e)))) (q (q (q (w 0x1a1c33486e300a6 0x168c25987dd0886 0xabe13382ae84ff 0x1f62187c15b0131) (w 0xa140cf82af11e2 0x3c085807e855f 0x16040c781890d56 0x15c3f080950b0a)) (q (w 0xe941d4835506ba 0xabc3ea868706f2 0x105c2d1859f00a6 0x6fc47687d8855f) (w 0x247e02f83a890b7 0x9ac0b0885b0faa 0xde413f82af0f96 0x1b5c3f580b10fb6))) (q (q (w 0x19a437187e5082e 0xe441dd84430d0e 0x9fe2d184b30fba 0xabe08484f10975) (w 0xd743f085f10b01 0x17c42c144f186aa 0x248619988de90b7 0xe92491c28705a1)) (q (w 0xde413f84f189e2 0x2c43ed85a30b3e 0x9fe37187e5082e 0x9fc278c4f10855) (w 0x168c2cf853d06f2 0x1f741c880b10fb6 0x1b8c3f284170966 0xc74192820884ff))))) (q (q (q (q (w 0x105c29e84f0863b 0x140c46a49258fca 0x17dc01783dc8a07 0x2bc1dd8209001e) (w 0x4dc0998109020e 0x42a057c503063a 0x1c41dd800f0d0e 0x42e28180af00f2)) (q (w 0x105c267815f0a99 0x59408548d58fca 0x23449288d50fa6 0x14c1bc827f0492) (w 0x2c43ed85a30b3e 0x1b8c25987dd0722 0x9fe0bb85768217 0x1c1a259c37909e1))) (q (q (w 0xa6405d44f18e12 0x86c32588fa8e0f 0x6342c181f90b0a 0x19542b9464b85ee) (w 0x82246ac4530e13 0xafc15e833d043a 0x3a47dc29510be 0x19a2492c0d701a2)) (q (w 0x133434d49278536 0x24a2495c7db1253 0xd542c0492d8cee 0x19443f085cd08a6) (w 0x167c34d80fd0d3e 0x1f6c3f484cd0b46 0x22d207ec10b0162 0x344223410b81a2)))) (q (q (q (w 0x24be14d8208916b 0x1fa2498c0d7088d 0x1b8c3f58933925a 0x2c449ac7db0dba) (w 0x24e633b8696926f 0x142449dc4170a8d 0x24f649b87e501fa 0x1e400780d7026d)) (q (w 0x14bc0a783bb020a 0xbe447687cb02b6 0x1f54124824704ce 0xc8c17982f70396) (w 0x142402987d711ce 0x23b620b848507f6 0x2ba49fc19f1241 0x1f2c03c81650966))) (q (q (w 0x19a434382f90776 0x24fc3ec81c505ae 0x1204339841711da 0xfec284805308fa) (w 0x1f4c25e89370fca 0x1fa436b87eb099e 0x168c07e893d099a 0x2c43ed853d0b3e)) (q (w 0x14c07e83fb0732 0x2c63438668815f 0x3f626780c908a9 0x1f9417cc2670699) (w 0x120632982cc88fb 0x1a6a259c26706a5 0xbdc3eb45a38ca2 0x24de20b854c91db)))))) (q (q (q (q (q (w 0x72a49ec3fb0731 0x8220f1c23f03c6 0x99c0ee49418d1a 0x251620b83a89287) (w 0x1a624a3c5d70d31 0x14bc24449498c6a 0x25361ae84589297 0x1a4a7c4070a99)) (q (w 0x54a37ec6ff0dfa 0x110c29d46ff820e 0x25461f787be8a77 0x1a5a4a9c35d1025) (w 0x24bc1744955878e 0x11624abc1c5125f 0xa5415d4959817a 0x25760dd820892b7))) (q (q (w 0x256a47fc8ff0401 0xbcc48b495f8326 0x258e32982a892c3 0x8024b2c4170749) (w 0x1e041d947578eae 0xc7c18c82088f03 0x25a62d1845292cf 0x12ea4b5c35d0749)) (q (w 0x1a2c298896d8212 0x25c6267845892df 0xaf24b9c2671229 0x8c0344975805a) (w 0x25e610e82bc92ef 0x256a05bc0b70541 0x41c18b42a185e6 0x25f6179885e92f7)))) (q (q (q (w 0x115a4bfc5f30b05 0x194c360498186aa 0x114a4c2c8f11307 0x1bd400349878996) (w 0x133c2a446f58dee 0x262607184788def 0xeea4c5c3470da9 0xcbc4a8498d8212)) (q (w 0x1af4360823b0c26 0x2f425e8464931f 0x264e1b885849323 0x2656112830d0651) (w 0x4c24cbc17703b5 0x9d404d4999820a 0x267603b80969337 0xaa44cfc6530d35))) (q (q (w 0x268e14282e89343 0x11aa4d2c279012d 0xa7433449a786e2 0x41405d49a98882) (w 0xa744d6c0d31357 0xd0436a49af8882 0x26ce08481309363 0x1a5a4dac0c90551)) (q (w 0x10f424449b78b9e 0xc5418986689373 0x24f6242893c862b 0x1e6a4ddc26506a5) (w 0x1474448c3b31122 0xc9e18583268a3b 0x1a340e5833f0da9 0x1a344d8433f840e))))) (q (q (q (q (w 0x236124808c9363 0x22924dec21d0651 0x270628889bf8cee 0x157a4e1c35508d5) (w 0x1b7c3ef49c587e6 0x2bc4e4c7eb138f 0x273621e84669397 0x273e15586570ae9)) (q (w 0x3244e8c4db1109 0x2756249867293a7 0x11dc4ebc6550b25 0x276e041809893b3) (w 0x11524eec6010d79 0x159c2d549df89b6 0x4da4f1c5b313c3 0x189410449e580ee))) (q (q (w 0x27a6291848693cf 0x25d614a89750541 0x27ae221851f090d 0x27b607984450915) (w 0x27be1ae889708ad 0x1a6a4f8c5630b29 0x27d633b89f389b6 0x27de028805305d5)) (q (w 0x4da4fcc3fd0c59 0x183439249fb843e 0x19542cb49fd8c16 0x28062b385a893ff) (w 0x234c1748247039d 0x18044f84a038cce 0x281e3278592940b 0x1af234ec5dd0d39)))) (q (q (q (w 0x173c34c4a098cee 0x17fc1bc85ae9417 0x283e2e78578941b 0x2846245859f05d5) (w 0x26f2509c5b30ce5 0x26f615f82bd0612 0x94250ac41b0755 0x7141734a178106)) (q (w 0x286e4ff84769433 0x26e250ec38108f1 0x8c16149b98922 0x41c0984a1f8042) (w 0x288e02781ca9443 0x11da172c24705ca 0x9044604a258702 0x289e02385aa9183))) (q (q (w 0xaea514c6011411 0x199415f4a2b8cca 0x13c62788006945b 0xbaa517c05f0755) (w 0xe042cc4a318392 0x28d604181569467 0xca2464c3451191 0x65c15f4a37840e)) (q (w 0x28ee12582e69473 0xa5442f824705d5 0x28fe3448209147b 0xbb24bcc979057d) (w 0x18f2520c19f0656 0x17fc36a4a438c02 0x99c13287d0948b 0x29261868668948f)))))))) (q (q (q (q (q (q (q (w 0x55a525c32b05cd 0x29361a182ed0492 0x165a527c41b0c81 0x294e1c08a518ac6) (w 0x23ea52ac21704f9 0x12c04848fb947a 0x240704a57808a 0x13c17340e1801a)) (q (w 0x296e20d87ca94b3 0x277a52ec4f508c9 0x159c2d34a5f8192 0x298e33b86be94c3) (w 0x23ce1d988f30ee1 0x66a532c35d1081 0x232533c029043e 0xc4c05b408d8096))) (q (q (w 0xc4e3548994816f 0xfaa4bac2f312e9 0x1c0c00343eb8a2e 0x1be637c80068e07) (w 0x802003c701000d 0x1d5410047018ea6 0x8063ac82008ea7 0xa4a3aac7630525)) (q (w 0x1df41d942938eca 0x1d8e3bf83b28eb3 0xeca3b2c7830765 0x1e1c1d9477d8f0a) (w 0x10ee3c7843a8767 0x15923bfc7a70ac9 0x1ea42b247838f56 0x15963d285648f0b)))) (q (q (q (w 0x1a0a3c3c7c90d05 0x1f0c38e46838f8e 0x1c063e187008e3b 0x15923acc7c30eb1) (w 0x1f1439f45658f86 0x1e3e3e287ae8e7f 0x1d4a37cc7c50df1 0x1f143b147538f8a)) (q (w 0x1c563e087148ec7 0x1d2a3a0c7c10e81 0x1f043b8474b8f82 0x1d563e087548ee3) (w 0x1d0a3bfc7c10efd 0x1eec3bc47438f76 0x1e3dd80068ef3 0x1d92100c7bb0401))) (q (q (w 0x1e8438847658f76 0x1c663d087188e23 0x1ce2396c7a10e59 0x1e843b947398f42) (w 0x1dee3d0877a8ee7 0x1e5a3c6c7a10f19 0x1e843cf47978f42 0x1c0e3d087028f3f)) (q (w 0x1daa3bec7a10ef9 0x1db43a3476b8eda 0x1cbe3b6872e8e8f 0x1c3a3a8c76d0ea1) (w 0x1db438d470f8eda 0x1cee3b6873a8e37 0xbb23b0c76d0ec1 0x1704325476d92ae))))) (q (q (q (q (w 0x1e860bb89ce8c97 0x1e9634f85cd0b0d 0xa9a3d3c1770af1 0x23fa3d4c1771142) (w 0x5d43d5c28b0512 0x66a3d7c2ad0552 0x1eee15f89790046 0xaf23e0c1bf0b55)) (q (w 0x198434689790652 0x1f0e14382a88653 0x119a3e2c8c905d1 0x293a3e3c42f06aa) (w 0x20123e4c26b0b9e 0xe0c37e48058702 0x255e23a84790872 0xa544cac18b057d))) (q (q (w 0x234c0de800e939f 0x29ae1aa846894d3 0x29b6505865311ed 0x29be07d8a5705d5) (w 0x16bc538c5ff0d7d 0x2292539c65d0cea 0xb415d4a758cfe 0x29e6533813694ef)) (q (w 0x29ee21a84331231 0x17e253ec4170755 0x235c1544a7f8442 0x6940d588fe9503) (w 0x2a162ff863c9507 0x1652543c19f03b1 0x14344684a898352 0x103420983b29517)))) (q (q (q (w 0x2a3633086b2881b 0x27c2547c65f0915 0x22b43204a918352 0xa5c4bd48ad8a9a) (w 0x2a5616581dc9527 0x1a1c2978443055d 0x111407880ba855f 0x3440828299152f)) (q (w 0x1df43d985e29533 0x2a7614782ce9537 0x152254fc4bf08a5 0x2a8e25f8aa18a1a) (w 0xb3a552c52d0775 0x14dc36a4aa78cb2 0x91452a4aa98bfe 0x2a862618aa09557))) (q (q (w 0x1fa556c2170335 0x6a42cb4aaf87ae 0x2ace06d84649563 0x3742324ab58a02) (w 0x158c3008592956f 0x2aee0d382d09573 0x20455ec0770121 0x2b061f6863a957f)) (q (w 0x1192561c6771415 0xac1ba4ac5817a 0x36c09b846907ae 0x2b2633d869a958f) (w 0x2b2e07880f7001d 0x2b3611782310d7d 0x2b3e11782310d85 0xb0c160829505f5)))))) (q (q (q (q (q (w 0x1d643d685e095a3 0x8b42408acc8bc3 0x1d643c44481845e 0x285e1a18a168f13) (w 0x1d5618087550ead 0x3a569c6570b2d 0x2b5e07d8ad581e6 0x2b66117822d05a5)) (q (w 0x2b6e2ed836311a9 0x27c256ec03f0b2d 0x164a4f8c231045a 0x2b7256fc3e707da) (w 0x14dc42a4add807a 0x2b8e2b1857295c3 0x2b961e283c90af1 0x1b02573c3ef0f69))) (q (q (w 0x2bae1978ae98cfe 0x2b72576c3c90ae5 0x10f42344aef8ac6 0x2bce2ee857895e3) (w 0x144c2a583e50d79 0x2bde2ee869895eb 0x196a57cc32f069d 0x3a57dc6950ade)) (q (w 0x1ca407f4afd8062 0x2c0600c81da95ff 0x1bca581c20f0d3d 0xbba582c6d50c32) (w 0x36c2344b078392 0x29e45684b09887a 0x2c2e19586c094f3 0x1232586c0f905dd)))) (q (q (q (w 0xf0c46a4b0f8a12 0xde45874b11877e 0x2c4e3dc8612961f 0x1afa58ac5130d81) (w 0x108c04b4b178cfe 0xe442024b19810a 0x14d404284230c36 0xefc1e188669637)) (q (w 0x1df43d985de963b 0x2c863df8612963f 0xb9636a82e5091d 0x2c8e12a825d0eb5) (w 0x2c9630e81c50b51 0xcea593c33b069d 0x197436a4b298ece 0x2cb621e848e9657))) (q (q (w 0x114a597caeb0e49 0x1a243594b318866 0x2cd62b185769667 0x38c59bc3790919) (w 0x119c1e983749673 0x2c06a8b3b88ca 0x141c0b28092967b 0x141e1dc80850846)) (q (w 0xe9a59fc61d0b59 0x2bca5a0c46706aa 0x225c2294af382e6 0x2d0e0b98578912f) (w 0x1df25a2c1a303b9 0x1e025a3c5130a1a 0x2a7a5a4c5130a1a 0x124c2324a9f8866))))) (q (q (q (q (w 0x3e444c4b4b887a 0x2d3e0cf82ea969b 0x10aa5a8c3fd0da9 0x10542a64b5387e6) (w 0x2d5626a8548882b 0x123a5abc661057d 0x2d6e0718b5986f2 0x2d7624786630b55)) (q (w 0x25a5afc4cd1031 0xccc43d4b6184e6 0x29de53b82bc90f7 0x29525b1c445001d) (w 0x4da5b2c0930486 0x20c04b4b6780f2 0xd0c50c4b6984e6 0x36c4b382bc96d7))) (q (q (w 0x2dbe040809096db 0x2dc653386670581 0x152a5b2cb650135 0x2dce20483a507ce) (w 0x15ca5bac9f106a1 0xdd25bbc3590bb6 0x158c56f4b7987aa 0x2df656f854a96f7)) (q (w 0x1eca5bfcb730a39 0x6b41664b818ee6 0x6bc1684b838662 0xf941f08592970b) (w 0x18525becb7d170f 0x7c04b4b898f6e 0x9841a94b8b8132 0x2e360db82e684c3)))) (q (q (q (w 0x121a5c7c5cd0d3d 0x84c0bf4b918a5a 0x2e564e585a89727 0x24f25cbc6b50b4e) (w 0x10642a5493d80a2 0x2e6e07381b29733 0x25c04c801f00fd 0x1bde0af86f6803f)) (q (w 0x18ea5cec0e305d9 0x17345274b9f8c02 0x14242394ba184d6 0x2e9627a846a9747) (w 0x289a5d3c35d074d 0x173c34f4a27808a 0x2eae2e685729753 0x73a5d6c1c305d9))) (q (q (w 0x2ebe029824b0b4a 0x2ec624483fb0735 0xdf42c94bb38916 0x18043614bb58c06) (w 0xafc4bc819a976f 0x2ee603b809a8337 0x215a5ddc5f30d65 0x64c2c149ff93fe)) (q (w 0x2bc2d44bbd8bd2 0x159c2c14bbf8b4e 0x16cc2b385809783 0x20c11f80909787) (w 0x28ee1268a3a978b 0x3bc5e3c0f5001d 0x2f2e21e848a9793 0x25f25e6c1c913c5))))))) (q (q (q (q (q (q (w 0x73a52cc29514b2 0x67c1764bcf809e 0x16cc2b38bbe97a3 0x2f5630386bc97a7) (w 0xfc25ebc2130bc1 0x181c1bd83eb87d6 0x5fc3a0878087e3 0x2f6e1aa846297b3)) (q (w 0x1d725eec35d0aed 0x8fc0e7475d8922 0x257e18f895e97bf 0x2f2a5f0c0d71471) (w 0x3d41754be381f6 0x2f9e135863e97cb 0x15d2384c70908ad 0x5140974be98ac6))) (q (q (w 0x134449b413f827e 0x2c0e5818352828b 0x2fae25084a508a9 0x11925f6c5670cd1) (w 0x2bf25f7c463005e 0x11a416182bd0532 0x25264a486be97e3 0x55a5f9c5110ded)) (q (w 0x148c4e24bf5849e 0x2fde1fc8156938b 0x1aca5fcc2210331 0xfec2454bfb8a02) (w 0x124c2444bfd8912 0x227624a889c97ff 0x300623283d308cd 0x164a601c39110d9)))) (q (q (q (w 0x9941a84c058bfe 0x302619986be980f 0x302e24380510911 0x303607b83930919) (w 0x303e21e84931815 0x160a608c0f7091d 0x13c2454c138bca 0xa1c19982ce982b)) (q (w 0x306632e8b96982f 0x123a462c1a91189 0x7a41604c1b8726 0x110423241e9857a) (w 0x307e11385fa983b 0xd32610c5670b09 0x59c2af4c238666 0x19dc32d4c2589f2))) (q (q (w 0x9ac20d863e984f 0x30ae11285fa9853 0x19ca616c4431815 0x99c31f4c2f8b76) (w 0x1ab401782c29863 0x16142c1885b06e6 0x30ce17b818d13aa 0x30d621380790135)) (q (w 0x121a61bc15f069d 0x6345e04c398736 0x30f626684529877 0x12224a5c4431295) (w 0x6fc0fa4c3f8886 0x310e1a382ee9883 0x1852622c32b0699 0x14c1cd4c47846e))))) (q (q (q (q (w 0x312e13281de9893 0xbaa626c4f508c5 0x94c1a64c4f837e 0x314e14282a898a3) (w 0x6d262ac4bd0d65 0x87c0cc4c578e96 0x107c3c6874e98b3 0x316e17882bc8f1b)) (q (w 0x3176178818d122d 0x2a4a62fc4610b09 0x8244a089670682 0x318613c82731527) (w 0x1234244839716c5 0xe5c04088a696c7 0xcb404f88fe914f 0x318e1668b8305a2))) (q (q (w 0x7da632c2450c59 0x11da633c1bb04e2 0x12841d94c698862 0x18642d64c6b8792) (w 0xcdc19c872498db 0x31c6018819898df 0x6c2639c581043a 0x31d62c98597046e)) (q (w 0x15ca63bc5670f81 0xf141d24c798b9e 0x31ee2ea84110d2e 0x2cce104831d1665) (w 0x31f606180cb09e1 0x1c1a63fc4cd12d1 0x822640c44101aa 0xd0c19e890f1776)))) (q (q (q (w 0x642788c6a9907 0xa9c34d82a90d32 0x1eae3d582a8990b 0x151a5c8c4431721) (w 0x7437d4c87873a 0xaa415682870516 0x17d42c34c8988a2 0x31de2da8c769917)) (q (w 0x1d040738abb0301 0x32363ad87570e06 0x18aa647c2130d3d 0xa9a648c24f0806) (w 0x10423b4c93991e 0x238a64ac0e705a2 0x3744ca4c97897a 0x22ce07d88b2932b))) (q (q (w 0x11d264cc34305d9 0x280264dc6d50a12 0x227c23a4a01838a 0x327633382be913f) (w 0x25fa64fc19706e5 0x74417d4ca18326 0x328e0b0835285f7 0x18c4534ca584d6)) (q (w 0x329e1e383a4914f 0xdca654c4170c7d 0x32b60128cab87aa 0x32be36a865f091d) (w 0x1af2658c65f0911 0x2212659c6770a22 0x177c34c4cb5899a 0x32e626d8888996f)))))) (q (q (q (q (q (w 0x2cfa65dc4190a99 0x1b1c30a4b3f8376 0x32fe1fe8398997b 0x330e3e08cc18b52) (w 0x19ca662c619172d 0x89c2fc4cc785ea 0x197c2344cc987b6 0x333605e89c29997)) (q (w 0x2bd41f086511205 0xf241e08640999f 0x25ee14d897a99a3 0x2972662c5b71989) (w 0x2fba669c43d0922 0xf6c60f4cd5897a 0x29661798a58983f 0x273a5ffc43d17fd))) (q (q (w 0x3dc4534cd785e2 0x319e2dc8c66914f 0xca259fc5b9167d 0x135c56d43298d0a) (w 0x141e1da850695b7 0x30ca1f8c51707e1 0x240364c338b82 0x80c141406b80d6)) (q (w 0x110459e406d8502 0xa0e1e08b108503 0xfc2588c4d71639 0x132c1d943f18816) (w 0x158c13f4b1d897e 0x2cf6664813684ff 0x2222664c17d0555 0x15a43344cd98862)))) (q (q (q (w 0x337620383a899b7 0x115c66fcc7d1639 0xc42be837499c3 0x33961c0859299c7) (w 0x10bc5354ce78ac6 0x33a623983a514d7 0x6c2675c6850cd1 0x1e6c28d4ced8072)) (q (w 0x17442b94cef8ec6 0x123a678c65506b2 0xa3c1684cf38886 0x25542294cf581ca) (w 0x8dc30b495589ae 0x1bd438980cc99ef 0x22341f183a899f3 0x8340c1488d86f6))) (q (q (w 0x33f639e818299f7 0x1b5267fc6c50cd1 0x24445054d018c4a 0x279e4f385ae9223) (w 0x340e07280e719f1 0x123a682c4fb0d65 0x8dc31f4d078a4a 0x19445ea4d09845a)) (q (w 0x34362488c4c9a17 0x18ec31f820f1535 0x10ee252843a9a1f 0x3aa252c29518b5) (w 0x316e16782cd007a 0x344602180470919 0x15d41e385d30e49 0x145435e4d138aee))))) (q (q (q (q (w 0x5a40a84d158cfa 0x21e643c86be9a2f 0x346628a85170e49 0x346e21284210775) (w 0x152268ec66308d1 0x1c9268fc54b0782 0x17046634d218812 0x1f9c24987dc9a47)) (q (w 0x209437188209a4b 0x1c0c3a781b2904b 0x34a63b287949a4f 0x1f6a695c3850b2d) (w 0xbaa696c66b1a4a 0x16d42d44d2f90e6 0x1932698c567037e 0x1c0c3a24d338c5e))) (q (q (w 0x1d2c0d84d358302 0xcb45914d378eae 0xe9269cc34f06a6 0x2d5269dc40906f6) (w 0x3cc2444b5582be 0x5dc1554d3d888a 0x7dc01181f09a7f 0x296e52d87e49a83)) (q (w 0x89e1138225026d 0x13826a1c95d0b59 0x34d2270c7590f22 0x34d615382a90032) (w 0x351628b837b08e5 0xe041c18c7d0f05 0x2ca61008b289a8f 0x256a6a4c17b054d)))) (q (q (q (w 0xe5c2d54d4b85e2 0x27c67c4d4d8382 0x143c28587809a9f 0x354e11886129aa3) (w 0x24626aac8c90da9 0x31c0608d5786ae 0xdec21889d108a6 0xbc44ca4d598706)) (q (w 0x356e06e8468932b 0xe626aec17710d1 0x2f411c4d5f808e 0x358e2d885a89ac3) (w 0x30426b2c9f70b5d 0x6a446f4c11872e 0x35a633b88749acf 0x1c9259bcb370b31))) (q (q (w 0x195c6724d6b8bae 0x35be0d481dc9adb 0x2f3e1738bcf05d1 0x26226b8c3810749) (w 0x18f24c4c2ef06f2 0x31c42c04d738b9e 0x1ae432d4c718b06 0x35de07284749aeb)) (q (w 0xe626bcc6fb08ed 0x10f46864d7b892a 0x13d421e8bee9a1b 0x35fe46984889afb) (w 0x21d46c0c64f19c9 0xaf40f282c09b07 0x361614a82e683cb 0x28926c3c47105a5))))))))) (q (q (q (q (q (q (q (q (w 0x640bf4d8981c6 0x363611d87249b17 0x215a6c7c6011951 0xa2c5414d9190d6) (w 0x2b4c4784d938512 0xd7413f4ad38352 0x27fe1c089fe9b2b 0x286e1c680e71435)) (q (w 0x1a5a6cbc7410ead 0x123a6ccc679098a 0x26126cdc0f911a6 0x30c37d4d9d8a12) (w 0x2e761958b9c9b3f 0xccc5698d871309 0x14c60a4d878352 0x36860b782a6982b))) (q (q (w 0x1a626d1c6050e49 0xccc6b44da58cee 0x215c32a8ce49b4f 0x105c28885469b53) (w 0x36b632c88569b57 0x36be2e985d10e49 0x115a6d8c04d0735 0x2e4c2b94db386ba)) (q (w 0xa241534db58aee 0x144c30586bc9b6f 0xd742628b309b73 0x10dc28a84729b77) (w 0x1c0c5914dbd8702 0x5cc12e81de9b7f 0x1e263c4841e9b83 0x110414e80ef1359)))) (q (q (q (w 0x5e41b38576935b 0x6ac1c68a509b87 0xd64576854c9b8b 0xcbc58b4dc7881e) (w 0x372e11b83ee9b93 0x1bf26e6c19f05cd 0x1a5a6e7c757034e 0x1a626e8c6790942)) (q (w 0x15c41534dd38cf6 0x375e30487569bab 0xe626ecc2f110bd 0xd7463c4ddb80a2) (w 0x98c1a64ddd8ac6 0x3786107863a9bbf 0x3fc1834de38c7e 0x19fc14483069bcb))) (q (q (w 0x37a6265854c9bcf 0x1d22181c3030201 0xcac1a74deb8ea6 0x1a5c1e0863a9bdb) (w 0x37ac0d94def8baa 0x37c607c89b89bd7 0x37ce19a832f0eb5 0x281c43a4df5968e)) (q (w 0x37e65778c689bef 0xdca4aac43112a9 0x5c46f94dfb8016 0x99402f834d03be) (w 0x37fe1f483b29bfb 0x16524d3c0d9134d 0x18044ee8e018c9e 0x34862608d209c07))))) (q (q (q (q (w 0x27fa702c4cd1111 0x103c2a64e078352 0x142c3924e0989a2 0x105626884149c17) (w 0xd42706c32d0e49 0x1bf212cc2590662 0xcb43ab4e0f81ce 0xd340e988de9c23)) (q (w 0x6be0d78a1a9c27 0x286e119823b0b29 0x385662d80070e45 0x26aa70bc02506e5) (w 0x5dc0924e19853a 0x38760b08c069c37 0x3f64da865901f9 0x1bf270fc047091d))) (q (q (w 0xf8c31f4e218196 0xfc6a74e2387da 0x10c443284731c4b 0xa0c2e98d189c4f) (w 0xcd435d863f0c7a 0x5e40ef4e29865e 0x1b6c3f44e2b8026 0x38be1f384769c5b)) (q (w 0x31a2718c4a11661 0x6ac1c681dd006e 0x12c12481ce9c67 0x2bb42294e3582ae) (w 0x128c32d4aed86c6 0x38e61f48a089c6f 0x13926fcc38d1bf1 0x139271dc7650f2a)))) (q (q (q (w 0x10c46d94e3d8762 0x39066a98b169c7f 0x1d5c721cdf30a2e 0x1ee472087569c8b) (w 0x2bb432786be8f73 0x39063df83b31aa6 0x1edc32b8aed0ec5 0x2c5c33f8613060e)) (q (w 0x390439783ef01fe 0x390633c869a81ff 0x3fc6774e47898a 0x39261b1845281ff) (w 0x6d2180c3010525 0x392e0ed81df045a 0x1392726c04103b5 0x7f41494e4f8f22))) (q (q (w 0x1b9c4274e518306 0x19ec65b48399072 0x1d6439287ad196f 0xa546214e53898a) (w 0x6d272ac81910aa 0x33ec0c181dd03f6 0x394c7274e579c96 0xf1c2294e4f8eb2)) (q (w 0x19fc2c886be9cb3 0x1a0e341865a9cb7 0x1c0c3a487451cad 0xd5c1d94e5d8df2) (w 0x11dc1f385151cbf 0x33ec0ee4e618862 0x9ac3204e6383b6 0x399e59183529ccb)))))) (q (q (q (q (q (w 0xeca734c7030525 0x145428b867712aa 0x39b60bd82ac9cd7 0x1b0436184a31bfd) (w 0x1faa6ffc7031be6 0x39c63ef8e6f9c5a 0x1e0439e874b1cad 0xb247314e738eb2)) (q (w 0x1d4472b4e758cb6 0x15962b287830e7a 0x159432d84a31ce5 0x39d2739ce5d0152) (w 0xecc3c187450946 0x39cc07284f10e06 0x10c41bd839f0702 0x3a2739c03f078a))) (q (q (w 0xd7c7394e758e0a 0x39ce218847310ca 0x1d4a727c4c51c9d 0x1d2465bc78f196e) (w 0x99c72783871c96 0x77c0ed822d04ba 0x39de1e28017003a 0x39e61af837b1231)) (q (w 0x10c422a8e7308ad 0x13c46ff4e3f9c7e 0xe1c0d287249bff 0x315e62b87569ce7) (w 0x29067018a41176d 0xba273dc1c90b55 0x2462585c6751616 0x39f606384c709b2)))) (q (q (q (w 0x77a580c0131601 0x354a73fc0130032 0x39fc133825d12a2 0xfa411b8e7d1c4e) (w 0x361c19986c3130a 0x10c4239803f013e 0x2c8a740caeb10ca 0x27c73f8e759cea)) (q (w 0x2bac74086fb007e 0x11cc01f8e3f013e 0x39c2740c8650862 0x31c37d4e838d26) (w 0x1fac37087e49d0b 0x39fc13387df1d0f 0x1b6c3f54e899c4e 0x3a2426d8e709d17))) (q (q (w 0x1f92740ce3f1d02 0x3a363f58e898db2 0x39560718e5504ce 0x3a3e1f083e90c75) (w 0x1bea748c2a31d01 0x3a562398e93807e 0x2bac1998b230699 0x6c04f87031d2a)) (q (w 0x11cc01f8e9108a6 0xa8c71f88650862 0x39e416588d09d23 0x1d141ae83571cc6) (w 0x10c4239803f0e06 0x5c41564e9790ca 0x3a6e00e82ac9d33 0x367a74ec07b001d))))) (q (q (q (q (w 0x3a6c6ff4d9f8196 0x37fe22b8e99078a 0x1b041f4867d0765 0x83c0ef4e9b8d86) (w 0x39e419b88d09d3f 0x8e40bb817110e2 0x11cc01f828701ca 0x115422b83c510ca)) (q (w 0xd7472e48d18862 0xe7c74b4e5d8036 0x234274bc43108e6 0x3a52468c23902ea) (w 0x1b0a74ac8650862 0xe047254ea18c12 0x5c44384ea3873e 0x1f5a438c177050e))) (q (q (w 0xa2c1544e919d22 0x3a560ba8e951d4b 0x3a54155828b1bfd 0x11544328473007e) (w 0xfc6cf4dff8862 0x10c42398dff1d2b 0x20402a4dff90ca 0x29d443882a69d4f)) (q (w 0xa1c07288d10196 0x11cc01f8e911bfe 0x3a12748c43110ca 0x21647254e85813e) (w 0x1c7c39187630e9a 0x114c54f84cb01d2 0x389c009801b0032 0x10c4239803f1d0a)))) (q (q (q (w 0x114a42cc865013e 0xfc6a784cf1d2e 0x219404f843108e6 0x1ef46a94e8590b2) (w 0x19fc1f7877d04be 0x1b0c3608e9b07d2 0x2b3c16581a90996 0x39fc0ed8453153e)) (q (w 0x3a14009801b0032 0x11cc4328e3f10b2 0x36aa42cce910862 0x6841f486130996) (w 0x359c46f86c31d36 0x234463e87bf0666 0x11cc01f88591bfe 0x216674888650862))) (q (q (w 0x23462d8861914c1 0x37fe01f81750df5 0x3a4c00b8e7503bd 0xfc6ff82ab0512) (w 0x2194218847308ae 0xe043be87849bff 0x1df43414e7586f6 0x196a341c37b1cea)) (q (w 0x3a946ff4e858f0a 0x95c3ab4dff9c7e 0xf242f14e9184be 0x135c26287809d2f) (w 0xe041cf8e5c9d53 0x38f61d68e3c9cbb 0x10c42398e951bfd 0xf043c64eab90ca))))))) (q (q (q (q (q (q (w 0xeac725826504ce 0x389c00980191cfe 0xe0472e84531cfa 0x1bea3c6c43106f6) (w 0x27c3c64ead813e 0x10c4239803f1bfe 0x6d23c6ceab10ca 0xdec1c083b30ea2)) (q (w 0x39e43c28e369bff 0x115422b8177078a 0xe0421882870472 0x3aae0ea83aa9c6f) (w 0x139419683c111be 0x351c32d84a30f0e 0x1e64143843102ee 0x8d411e4eaf88a2))) (q (q (w 0x323459183310342 0x196c1ab8e790d02 0x38dc7578d4708a6 0x10c41bd83810c22) (w 0x26d427887bf0e06 0x18460b88177050e 0x161a6a3c1a918c5 0x5d411c46b18d62)) (q (w 0x1c0c71b4eb18196 0xe7c54a4e379d62 0x3abc1338453069a 0x3ac427884310c22) (w 0x3940738e370192 0x1a7c72c83b28c23 0x4943088e471d52 0x3ac437e84f10862)))) (q (q (q (w 0x18461bd80e501ce 0x1d5a54ace5f08a5 0x196c1a683050662 0x351c0b1878504ca) (w 0xa1c09281711a72 0xf1c34f4d478e6a 0x396673e88889c6f 0xe7c73182cb0699)) (q (w 0x1c0c3a28e7d08a6 0x2c8c3408e789d5f 0xd5c73182c90cb6 0x1d147408453073e) (w 0x1c0c1c087851d5e 0x184471f8e2706f6 0x394073847310b2 0x1a06218878d10ca))) (q (q (w 0x39626acce471ab1 0x39c713843106f6 0x11cc3088e3f01ca 0x21643c688650862) (w 0x3a0422946818d02 0x184471f86810036 0x1e3442c886508e6 0x32242a346118862)) (q (w 0x10c4239803f073a 0xe746708452873b 0x11cc1bd8865007e 0xfc644439d8862) (w 0x1e3664384528d03 0x31f422b8ea51cf1 0x10c425f84cb163a 0xe743084c8786f6))))) (q (q (q (q (w 0x202436c8806873b 0x151469c48079016 0x39541bd83ab0efa 0x11cc133819f100e) (w 0x4c00c81df03b6 0x216421888651c4e 0x133c26684cb097e 0xe7471f84510c22)) (q (w 0x6c0af8e26900f 0x202e21884530a92 0x114c239801b1c49 0x202a42cc43110ca) (w 0x18441ce8e3f100e 0x1b6c36c8834873b 0x201e1448b228c23 0x1fa241ac04b039d))) (q (q (w 0xdc1d44ce19d12 0x39e2644cc891c4b 0x1faa713c3570706 0xec7264ce199c2) (w 0x39361ae87a89c7f 0x11dc01e803703b5 0x201c1a64e3f9c7e 0x37cc3ca84e5136a)) (q (w 0xf14403c77d0eca 0x395622a84571d32 0x16c1d48dfd083d 0x1d8c63e878b1c4e) (w 0x37f606183b30efa 0xd341a7826502c5 0x37f272cc1711be6 0x1b9c3ef4dfd86ae)))) (q (q (q (w 0x33841ce85111d03 0x9747224ea58fca 0x67c0ec8e4584aa 0x159c2d885ab1cb2) (w 0x1c0c42387310f7e 0xe0437a84f10dfa 0xeac1d2805b06f2 0x38ec1e0884d0a22)) (q (w 0x3a944208dfd08a6 0x395406480cb0186 0x145c28a85110862 0x39226fecce1073a) (w 0x30c27883b315ca 0x5dc46d8e3f0196 0x338428a85171bfa 0x146a670c39d0862))) (q (q (w 0x19043cd853f100e 0x3a641e28a9b0ec6 0x388c22a845717d6 0xf1c320480784ce) (w 0x33466688e3a9bfb 0x334262cc02918b1 0xeca668ce230942 0x2a6a206c40d1bfa)) (q (w 0xd4c2a18641078e 0x103463e8e3f02e2 0x10c440382671c46 0x15041a9440d8a16) (w 0x10c4133840d08a6 0x30c435d834c881b 0x396471f4dfd84ce 0xecc3be873b18fa)))))) (q (q (q (q (q (w 0x114c28a8dfd077e 0x3242068cd11ce2 0x10c41338e23100e 0xea2206cce1073a) (w 0xa2c278480780b6 0x1e84155836718d6 0x1e860bb845508ae 0xa2c670c3e71af1)) (q (w 0x115c15587a106ce 0x13923d0c1770862 0x114c57284a11aa2 0x31f437e879906ba) (w 0x1e8406480cb0186 0x10c420681771c7e 0x39405544e5873a 0x37f607284769af3))) (q (q (w 0x1e0c32d83050f0d 0xc1614388df0b32 0x10362728e1b0819 0x13961d98e230bbd) (w 0x1bd427882550f5a 0xab40ba8e990f5e 0x2d123c3c2a90516 0x1df4392805b1646)) (q (w 0x1eb412a8700968b 0xdc01e85df03ba 0xf8c1f684771862 0x1e1c5a2cb4507ce) (w 0xaa432982890d32 0x11545f584d71d32 0x3a8c23b47878862 0x38fc37c87490df6)))) (q (q (q (w 0x30c0658431054a 0x1bf46708ea89c93 0x30c06584311c7e 0xa94724845319c3) (w 0x1392724c7870862 0x391c649869f078e 0x13963da8ac91646 0x358e2b386191ac5)) (q (w 0x32c63e870309c9 0x1e1c2288e490186 0x1a7c1e38b449cab 0x2d162188ac91c8e) (w 0x114472a8e3f02e2 0xe7420687870862 0xf9c07484769cab 0x1c1d987231cb3))) (q (q (w 0x30c065843118fa 0xe0c02d83a6800f 0x9541338e529d47 0x37cc28d4e5389ae) (w 0x1d8c3cd8e53069a 0x135c25084cd0efa 0x1d9c0b18b269ca7 0x1d9e3ad82010e72)) (q (w 0x2c9e2ef877f0f61 0x1d9c33d8dd30cb6 0x7742cc826504aa 0x11dc6188037007a) (w 0xf9c1f183ed0a2e 0x135c26684311ca6 0x196c59386989d4b 0x5c47528006964f))))) (q (q (q (q (w 0x114c25084d719c2 0xe743c38e491caa 0x1e1e218840d14be 0x38fc3d08ce11111) (w 0xe74218878702ee 0x6a42cc4787881a 0x297c2668d468f43 0x1f0c06186fd0e06)) (q (w 0x3ac42188287192a 0x297c272845294bf 0x1f0c0618c7d0e06 0x3254758840d073a) (w 0x23dc3c38431050e 0x395a206c787050e 0x139623b8a25073e 0x11da3c3c4f10152))) (q (q (w 0x1c7c074851b1cb6 0x1d3c72587630f36 0xd3a52fc1db0efa 0xa4c1808a5f0a82) (w 0x1e1c001801d002e 0x1df41d987450e9e 0x115422b83c517d6 0x1d3472542938862)) (q (w 0x1c8c00e80170603 0x164c05480e90df6 0xa4c1f383ed08ee 0xa4e21884570cae) (w 0x201a3a6c7451ca1 0x1d343be83e707c6 0xa4c00280011c7e 0x115422b8beb078a)))) (q (q (q (w 0xa4e206839d0862 0x20e23a6c3c519dd 0xfb43f48c310c22 0x1f923a6c74d07c6) (w 0x201e3ef87878dce 0x1ade35b86011d09 0xe8c54d821303bd 0x99c35b8c310c7a)) (q (w 0x201c3f446b78efa 0xa4c3a685170d6e 0x115c1e2839d17d6 0x11da149c43108aa) (w 0x1ade1f383e31c4a 0x16c731803d08ed 0x1df43a283830e9b 0x3a2241cc0010d6e))) (q (q (w 0x33863f58a5f8966 0x10c422a8d478a82 0xe7414985110fd2 0x392608e83528527) (w 0x27c3a2874f09c9 0x1bec72e847689cb 0x1f7a728c01b0862 0x13947284e558db6)) (q (w 0x6c1ab88390efa 0x392466844e58862 0x392613384e508a6 0x1f2a72bc0c11cf9) (w 0x201a72dc35304ca 0x145c28a84311c92 0x10341ce87e91ce2 0x143c27248078526)))))))) (q (q (q (q (q (q (q (w 0x351c2294e498a16 0x1fa428884311c92 0x10341ce8293100e 0x201e2d885808527) (w 0x212442785670bca 0x388a308c6111086 0xfb43d0861104ce 0x2a72308ccef07ce)) (q (w 0x390c591484381ca 0x5c0ef825d04ce 0xecc3de84f1003a 0x210c28b88390efa) (w 0xd5430883331b0e 0xa3c6ba88428c23 0x2a741af84f0953b 0x76a6a3c4310f0a))) (q (q (w 0x33d4278801d002e 0xf145f586109aeb 0x1fa4218845508ae 0x392600983aa8c23) (w 0x398a72ecd631099 0x39c0d384770076 0x662731c73f0df2 0xf8c1d24e7d8be6)) (q (w 0xb4c0d384f09d0b 0x398619988431cc2 0x1bf43818e450699 0x1edc73080e705f2) (w 0x210c218801b1cc6 0x1d4a722cd870666 0x33e43db8e7f04ba 0x68417c8e570c26)))) (q (q (q (w 0xb4c43c828d034e 0xd3a730c333059e 0x58c1a74ea5823a 0x196c33f82010e6e) (w 0x99416487b90efe 0x39fc0ed825504ba 0x3a9468180130032 0x39142298e6105f2)) (q (w 0x145c19988431b0e 0xa4c73886110862 0x201a308c39d081a 0xa3432d47378ace) (w 0x201e34986108f73 0x332730c3810f41 0x1532757ccf51602 0x13c40af83b3077e))) (q (q (w 0x20e2759c01b19f2 0x10342188eb306ae 0x201c1ce850b0a1e 0xd5c3414eb588a2) (w 0x28c4218477065a 0xa4c2188eb501ca 0x201c28585110d26 0x1df469c4eb5873a)) (q (w 0x114c75bc5410996 0x142c28784311d6a 0xe743498293100e 0x3ad475b84549d6b) (w 0x143c34982930862 0x201e403839d0a16 0x139275ac2130305 0x103435b82931c8e))))) (q (q (q (q (w 0x159235bc431073a 0x28c23b865b073e 0x10342188e51013e 0xe7427284a70036) (w 0x38ba2b2c6b7081a 0xe7435b85651d5a 0x1d322b2c4310036 0x1c5c3ac874307ce)) (q (w 0x1400080cd0e26 0x39d46138cee8d6f 0x33e423b80a307ce 0x1c1472c474d9d5a) (w 0x392c3a4874f0ec6 0x1d3400180130032 0x97c6a9474d8d6e 0xb1c73f8d190d7e))) (q (q (w 0x2a7432d8cf9051a 0x1dfc0d381a10f7a 0x3aa438d8eaf0efa 0x39ac33b84db09ae) (w 0xe74250840d0862 0x2a766b187e28eff 0x3323dcc67b0f71 0xecc38d8a25013e)) (q (w 0x1d0c67d4c278036 0x33e438b8e3f1c66 0x1c5e2068431019a 0x1d0e6ba81a91a8d) (w 0x1d0a67dc0f505d9 0x10c4735877d1072 0xe7428b8515081a 0x1034272474389ae)))) (q (q (q (w 0x30f41ce850b0a1e 0x2c0c5a24d478862 0x1034060815f1d66 0x13341ce850b0a1e) (w 0x3aca5a2c431187a 0x69e42182d3034e 0xe7c0ef8eb50d3d 0x35443be87411646)) (q (w 0x38dc564850b0a1e 0x351c5a28d0308ee 0x10c42668c3d0036 0x39421cfc40d073a) (w 0x391c34f83c71072 0x10c406084db08a6 0x28925a2c40d073a 0x2d142b28717013e))) (q (q (w 0x159621884530036 0x1c5e23b83e719dd 0xe7c20684311a9e 0x30f626b839d0942) (w 0x32de0748cb70e3d 0x99c72783e708ee 0xc73f825504ba 0x128426b86b7187a)) (q (w 0x10341ce84310aca 0x7622b2cb45073e 0x3ad41a68c3d8596 0x1c0c23b873d1646) (w 0x146c64a83e70dea 0x1a6c34f879b0ca6 0x136c5648e631c8e 0xe7421880c1018e)))))) (q (q (q (q (q (w 0x1e6e2b2839f081a 0x391c34f83c719dd 0x340c23b83e7073e 0x1e6c20684530036) (w 0x351e1ce84310aca 0x10342188d030e2d 0x12843cd8565073e 0x38be6a384d7073a)) (q (w 0x19ec0b187391645 0xb241658b27069e 0x393c1f384770593 0x97413282670352) (w 0x38bc73f8b0104aa 0x10c43cd8d4709ae 0x15962b2839f073a 0x1d3435b8d4f1449))) (q (q (w 0xe7c5a2867712aa 0x1594218840d0a2a 0x99c72746b7873a 0x1adc73f825504ba) (w 0x103421884e508a6 0xe7428b8515073e 0x2d142b2867712aa 0x361c3bf8452873f)) (q (w 0x159428b839f1c8a 0xe7e206839d0862 0x139612a82650ecd 0x1ce42b2c05f02c5) (w 0x7640ee81830e8a 0x60c1198c568307 0x19ec272834d06a6 0x58c1a94183964e)))) (q (q (q (w 0x1cec1d4805f03ae 0x193c34c85df0f6a 0x60e0c185930b32 0x1da439c891f02c5) (w 0x9741a683530676 0x2a40c181fd03f6 0xfb423b8c310df6 0x20e467783e707c6)) (q (w 0x32d41ce8beb081a 0xe7c22a84d713a2 0x99c65b41838862 0x77c23b825504ba) (w 0xc00e80171cee 0x115c41c89d1196a 0xe7c5f5845509ae 0x7ee218839d081a))) (q (q (w 0x84c1a9856503bd 0x1cec729869904ba 0x60c28b86771cd6 0x274465a839d03f6) (w 0x60e218839f08aa 0x34e20fdc3310eb5 0x2234399805f02c6 0x20e44e88e630e06)) (q (w 0xf9c23b80e5081a 0x2fac22b874319de 0xe7c22a84d7196a 0x13960c18431073a) (w 0x76c12e82650591 0x139400e801703be 0xfb423b87a11862 0x1d0c67783e707c6))))) (q (q (q (q (w 0x274465a8beb08ae 0x60c218845509ae 0x3aca0c1c39d073e 0x114c1df80c11072) (w 0x57c267854d08aa 0x142c287840d0862 0xb260c18611073a 0x144471380a30d05)) (q (w 0x340c0d3832d08ee 0x115422982c90036 0xe74285850f0862 0x60c149840d0c22) (w 0x69e218845306ae 0x33dc4238d0f1cb9 0x2154420819f0352 0x35d21cfc77d0f7a))) (q (q (w 0xe7c75784571072 0x14fc2658b1d0e36 0x144428582c9034e 0x60c14986110a1e) (w 0x10341ce8431100e 0x77401b84768307 0x39cc4f881d8834f 0xb2666c81828527)) (q (w 0x298a1cfc03703b9 0x2b340ec82370466 0x158c72544e58cee 0x400980191b86) (w 0xa4c3ad4611819a 0x1a542ee865b0522 0x3812148c5630aea 0x1c5a149c1830862)))) (q (q (q (w 0x68c0d34683813e 0x1d643808b2307ce 0x33467c87130e32 0x69e1ae81828347) (w 0x158c1488afb0ae5 0xd341198dfe8523 0x128434146b783b2 0x1c543a586108d07)) (q (w 0x4c18087228c23 0xc0671f8cf901d2 0x2bec0b18755069d 0x7fc0ee88f504ca) (w 0x33e40d1803d006e 0x222c180801902e6 0x3aa41f383ed08ee 0x115c34186110e6a))) (q (q (w 0x2b6c2068431034e 0xb2425082930306 0x390c35b4293873a 0x13942ee85cf1a32) (w 0x145c3be87bd0af2 0x2bec47a43018942 0x11dc148830109cb 0x69c22b809f0146)) (q (w 0x145c3be8431000a 0xb24250818315b6 0x1a62051c39d0526 0xd9c37e8e3f0ae2) (w 0x1e04051861108ae 0x128414985170cee 0x10341ce84310592 0x10c465c818315b6))))))) (q (q (q (q (q (q (w 0x31bc67740a38306 0xf9c1ae8af30523 0x10c4072884308ee 0x13340c180a315b6) (w 0x3fa149c39d0942 0x2b6c1ce84310522 0x1d4a07fc1830146 0x58c39987291bca)) (q (w 0xf9c23b82cb069e 0x2c0412a826501fe 0x195c2b18cf91c56 0x133420685771c7e) (w 0xa4c26d839d0942 0x28c21881a708ae 0x60c2e785dd0d2a 0xa340d140ff8592))) (q (q (w 0x177407f801915f6 0xe742508adb081a 0x115c164829309b6 0x60c0518431034e) (w 0x28e0c181a711ea 0xd4a07fce5708ad 0x99c2ff8c310a86 0x1a141a387e50daa)) (q (w 0x14243f587d90db2 0xf6c11385f88347 0xc8c09b86d90d66 0x68c3f441a78d0a) (w 0x68e1ce85110146 0x142c0d18eb70591 0x243a0d1c39d0a1e 0x39c2148cd551476)))) (q (q (q (w 0x1fa2149c0a30346 0x38a41a640a38146 0x1f7c37387e504ce 0xa4c1ce81a30306) (w 0x8043ce40a38146 0x68e05187d48307 0x2b02149c2871929 0x173c6e88cef07c6)) (q (w 0xc061f38e848593 0x160a1cec29318f9 0x10362df81890bd2 0x1e9202cc0590751) (w 0x324c69a461186aa 0x1a565c785888d07 0xebe1d683af0a35 0xe7235bcdf90fc5))) (q (q (w 0x2c0c3ad439d8862 0x16fc34a47179592 0xd5447287e9031a 0x1c8e0d1843108a6) (w 0x17343298da10b11 0x16fc394c69f0d36 0x1c8c47287e90fae 0x10c422983550346)) (q (w 0x1c8e29e866b0de6 0x6ca3a1cadd18e9 0x210c67a8331184e 0x1c543a580cd000a) (w 0x6c285850f1aa2 0x1c401940cd82be 0xd4c117834e8e9b 0x1a7c40c47178e2e))))) (q (q (q (q (w 0x10c471b84528eab 0x1da632982a68ecf 0x68a3bfc69b0fd1 0x184446479b85e2) (w 0x1c0c385871702ba 0x27c68180e70dea 0x28c385c3e708ee 0x1e967238cee8e2f)) (q (w 0x10c4229801b0e2d 0x1c8c3ec87a5110a 0x10c422983570546 0x201e2da8c208e2f) (w 0x205238bc7170fd1 0xfb42c485930b6a 0x15c4677881307ce 0x194c32782a702de))) (q (q (w 0x1d542e6869b1c8e 0x1c8c05187f71006 0x10c438b845306aa 0xa9c2b88d348eab) (w 0xa4c143869f1926 0x10c422984550186 0x28c218870a902b 0x28c3aa88150f4a)) (q (w 0x1154229801b0e46 0xd32385c7670862 0x1d561538d35041a 0x29942b583050596) (w 0x33bc1f383ed08ee 0xa1c1d780a30862 0x163c0d943058f46 0xb3c1688331075f)))) (q (q (q (w 0x293c30a458f88e2 0xb2c1a9859902c6 0x34d43aa820d0426 0x1e145c18287054e) (w 0x163c23b8a650ad6 0xc141d884a70cb6 0x1bf438187350e9e 0xe7414982870f7e)) (q (w 0x206440480c90186 0x6c39180a30e16 0x10c438b845508a6 0x68c62e88e4860b) (w 0xc142188885017a 0x194c6ea869e860b 0xc14229877f0fae 0x16d43f1458f8862))) (q (q (w 0xfb40b785930b12 0x33bc2e682a707ce 0x1f84329864f0d3e 0xd54391877f0fae) (w 0x68c182843108a6 0x10c42298e370b1e 0xc14253877e860b 0x129e3b4869a860b)) (q (w 0x6dc007896710c1 0x226417380f501de 0x163e3fa8295068e 0x1902182c3050fd1) (w 0xa141e382cf0696 0x340c19182c1019a 0x24dc0af85430fa6 0x63418282a30146)))))) (q (q (q (q (q (w 0x2f40d18cd90fc2 0x1f6422984550036 0x17942c440cd8862 0x389c229470b8b7e) (w 0x28943f147178862 0x1f940668e708e47 0x63422983550e16 0x1a4c0d18cd90fc2)) (q (w 0xa42066c431060a 0x221405e84a512f2 0xa540d187eb0d0a 0xc1428480cd0f36) (w 0x39c1c18476819b 0x1f5c1ce8e5e8523 0x1f64229850f0a16 0x1f5a385c43108aa))) (q (q (w 0x39523b3c7d30192 0xc1406687eb0e16 0x1e961a48d008e17 0x41c0828e9d0411) (w 0x1f2a3fac1370262 0x56c0b2854d083a 0x82403e83ba883b 0x4dc09881070212)) (q (w 0x1e94311831d0a06 0x36240ab48098d0a 0x107440487e31922 0xd1c36c86d50fca) (w 0x2f434285090ece 0xc1472a8431110a 0x3363f5870b019a 0xd3a182c01314f9)))) (q (q (q (w 0x98c1f7841d865a 0x3a2419188ad04b6 0x1fa434287d90fa6 0x150429f84cf099a) (w 0x1c2e066850f163a 0x232400781bd05cd 0x22d44988d4b030a 0x20563e982950646)) (q (w 0x133c26681a30b1e 0x163e385879b019a 0x135c250830119dd 0x1f8a385c0cd08a2) (w 0x161c2da8561176a 0x1f842e6818d0b12 0x1f7c74382c90c76 0xfb4385845706aa))) (q (q (w 0x12842188cef07c6 0x1fa406684d70346 0x201a164c58f1d06 0x23245c6458f831a) (w 0x20e60b387668e17 0x242164c2c90fad 0x13343ef488d8106 0xc0c6bc48ad819a)) (q (w 0x115c00e86fd1086 0xa4c143839d0556 0x2f9a181c72f0862 0x1f2c36a87e50bfe) (w 0xd1c0b286850db2 0x1f6429f85090fd2 0x35442878b1d0606 0x33425084cf0996))))) (q (q (q (q (w 0x1adc687439d8592 0x1b543f285ff1012 0x1fa41a386850db2 0x14fc28480bd18fa) (w 0x143c58e83030fb2 0x128426784cb1aa2 0xe761ce82c9019a 0x96c15582891a25)) (q (w 0x18ec31f85710ada 0x1b642ff87e51a1e 0x1fa434283470daa 0x143c284843108ae) (w 0x15b41ce87668adb 0x354458e83030fb2 0x143c267853f0996 0xb2415180cd0942))) (q (q (w 0x1fd21cec8ad0fbe 0x41c104456d863a 0xc7409b813100ee 0x1fd61358cd08d6f) (w 0xf143d18c7d08ad 0x146e2508cef0a36 0x38f43cc83030f25 0x10c414984a10a36)) (q (w 0x19468d809a8607 0x82400783bb00fa 0x41408480810106 0x54c12987cb020e) (w 0xd1c711826b02ae 0x146e1ef85091d0e 0x146a3c9c73d0301 0x38c3e987d902ce)))) (q (q (q (w 0x128467783e718d2 0x135c0d1839d0a7a 0x146e1ce8e6f019a 0x146c26d8e6f0739) (w 0x1144180451b819a 0x1e6464484568f33 0x33bc1f383e308ee 0xe7429e84a10862)) (q (w 0x1e6616480cd09ae 0xc0a1d7c3af0cb5 0xe7429e80cd0f32 0xa1c4da82c90a36) (w 0x352a066c2c90a36 0xcf410442c9831a 0x158c63a43038686 0x33606687ea873b))) (q (q (w 0x114c239801b1d25 0x10c44328885013e 0x1e6c40a87d88a37 0x68c3eb87d90fd2) (w 0x33428d84cd099e 0xfc6cf88848a37 0x321c432843108e6 0x21942188473007e)) (q (w 0x115228dc0cd0a36 0x353a3ccc4311016 0xc162678451060a 0x3a341828e27119d) (w 0x1e6425f84cd0fd2 0x11cc43280e701ca 0xc1606684310a36 0xc1464384310f19)))))))))) (q (q (q (w 0x146c43280e708e6 0x1aca182c0cd0862 0x3a54239451b844e 0x38c45187d88f1b) (w 0x1f4a3ccc0cd10ca 0x6fc40247a3924a 0x21940718473112a 0x33421887991006)) (q (w 0x39e422b47998346 0x1f5c3cd87d89007 0x9ac3e547998f32 0x11546ac8858900b) (w 0xeaa405c43108e6 0x126c2af8815880e 0x59c2288d4f0026 0x12f429584db0fa6))) (q (w 0x135c26288030896 0x394335846d1016 0xc143ef886501ce 0x334218879908e6) (w 0x1e6618287df1c5a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1927051767851252924138447939215366),(15,515044718053547161499015979150),(44,43985162870791),(53,11275468937),(54,131953274978448),(70,113260906021007),(81,5839167529),(87,1121523314164293729),(88,1139534965237235890),(91,100067639189659),(102,567520079878217813),(112,116558702747783),(126,53332018634781),(127,28110661621870713897197574),(133,846777897163399315),(145,572010484829167686),(146,3691421732),(159,8228238735114278961292),(162,563012082338471968),(193,192968183365676),(205,68915560935102388437680260),(209,11275001941),(211,631425893006340754539971584148),(215,56630687752199),(241,833265998501306502),(242,6936791021115759992980),(243,6936791021115222950025),(244,8597029514596345782420),(253,1819488887966720044),(256,220455974060076),(275,8744747577974843482260),(282,30239925592079),(284,30240126828564),(300,30239724142609),(304,3020161041),(319,463926291520200745),(320,1026939476591943827),(321,55531042119757),(328,47834259185671),(329,391858251249393671),(336,1121499673590669476),(343,139102919516317),(356,1031427681043259561),(362,623994323909329235074650570885),(370,5172633490890096238072543470485671),(380,7583809577),(381,136351858475049),(384,6375989316),(385,12819292332),(386,9408406997671883759701),(391,7674638247921714266145),(393,138004615635100),(394,124258908332187),(398,139100905914525),(403,1135011022027194523),(404,9408969982265559056532),(415,77077802650513628523192454),(462,88859848225856477404135430),(463,216195324652478471),(471,5963330505628775702391204922843142),(473,224306412503116),(501,38387453479846891496267846),(503,224854020571180),(504,69826572378191),(518,1085493419445690537),(522,563003284902903825),(526,3959873568),(541,14757823148216879308818),(547,9334881264245931221140),(574,16106635305),(576,69822679752751),(594,846777347407683732),(595,68725651185700),(598,6509953053),(601,7583637536),(602,9371954918370892693659),(624,29017651170518961356374044),(626,37782658524139900925001765),(632,224851335888900),(641,139103053660317),(643,623994625845600194305648066696),(653,626473225859542497703018864788),(654,4649007398023202455628),(669,1017933926738911410),(690,10625756954563132489737),(694,76472675441732034132869254),(711,1040457421158785193),(721,8389361747),(752,37480832969667857997201452),(776,8449626689443103211589),(805,76171514145718916993065096),(832,3431477242715596824599),(833,309515236361275062287432040454),(839,62128917299232),(842,8560320682279046193244),(846,563017030409355309),(856,76473007717346079250292900),(859,76472675441732034132869265),(867,201766424133708),(868,846777896962129972),(890,213856219611140),(891,53332622876701),(892,216055242866692),(893,243207025469734916),(894,218254266122244),(895,8191210155471317213334),(896,213858904293420),(897,222652312633348),(898,3318039),(899,7748447747163028619411),(900,486444290798026772),(901,77075810226508335091646633),(903,3350793),(904,3318029),(906,3252501),(907,3394606281363481485330),(908,3318037),(909,3350805),(910,3186967),(912,3252503),(913,126449676337174),(914,3320765255823988736044),(915,3350807),(916,8560320682276428677173),(918,3318043),(919,3350811),(923,1085497268072390852),(924,3318049),(925,3350817),(927,3219749),(928,3252517),(929,88859848212345678522023959),(931,3350821),(933,3252519),(934,59243416400319521383055493),(936,3350823),(937,216057927548972),(938,30225433125349140077887494),(939,217707194990636),(940,213861052039244),(941,222105241501740),(942,1013430876867567764),(944,3350833),(945,216060075294796),(946,220458121805900),(947,98966516178965),(948,8254824484),(949,3350847),(950,8523251547150365327510),(952,3252549),(953,3318085),(956,3285319),(957,3318087),(958,222657145061452),(959,16912433244),(960,217709342736460),(961,224307217989731),(962,222108194734179),(963,16980385904),(964,33853465129440271045066768),(966,232759024658543927256024277013),(967,3219821),(969,14315123785353289572356),(971,3318109),(972,9408406997671212654644),(973,833266548524900437),(975,3318111),(976,495452588557656105),(977,99515802632220),(978,1148555359436914863),(979,486444289657053225),(980,55529901039657),(981,1955562061586669551620),(983,1955562061588078952454),(988,563003834994483255),(989,68915560935102388437680265),(992,8560329705973257527465),(993,3691421716),(994,9408668240540568223894),(995,972894627433177157),(996,68727060865041),(1018,37480869804611960045797393),(1026,9664602161),(1027,1040457421158686884),(1028,631425893412218686297471164564),(1034,14026309640),(1042,1121512863770214484),(1050,1035923583082487951),(1052,1013408883010084885),(1057,47832917008403),(1067,56631157776466),(1069,9335097462319832735908),(1070,828761848849604741),(1071,855785096552554646),(1072,6936804533563372576901),(1073,69827377741886),(1074,51682885672982),(1075,563009333223923780),(1076,563012082606972964),(1077,69825297276990),(1078,9408812373322977894598),(1079,463909248217432086),(1080,2576009637333004807194080471728132),(1081,1071984270166614182),(1082,572024230469492798),(1083,594282855571058041966338416809),(1084,572017629976780822),(1085,69825297047574),(1086,51682885394454),(1087,959353042293014660),(1088,33854018585810625662386222),(1089,34088551882774),(1090,50583374045204),(1091,6936791011218812985484),(1092,55531511914578),(1093,60480052568134),(1094,6494042131851214160008),(1095,77077913186856835860447374),(1096,192970331111500),(1097,140200551858348),(1098,1148519072331514006),(1099,454914145604108324),(1100,1148519072331612310),(1101,828760198038405174),(1102,1121520016703504534),(1103,572017632124526614),(1104,55529901023268),(1106,69827176415287),(1107,1040449722765156487),(1108,563012082606932016),(1109,837769048171552933),(1111,1148536666665304214),(1112,1148550412171165868),(1113,7932928714643804070023),(1115,959370087072440467),(1116,959366236432547972),(1117,9335025395928627650708),(1118,995415378712182941),(1119,121510330744989),(1120,105015844151461),(1121,8781695141206178586793),(1122,4685936918815998140457),(1123,7010591510958125162646),(1124,140200551833772),(1125,125352715100269),(1126,138544975421525),(1128,1148550411634647238),(1129,950360688727212182),(1130,486444291267928132),(1131,46733808001044),(1132,117110136283270),(1133,55528894308372),(1134,53198639728292136364343429),(1135,34088551882790),(1136,17114800240),(1137,8523849820),(1139,136901613240372),(1140,100615448477828),(1141,77078245444448225459585062),(1142,136901614182452),(1143,9664012297),(1144,69822679760934),(1145,178676679950412),(1146,68726725320772),(1147,55528894382121),(1148,62125158744100),(1149,828762948898046100),(1150,5570469908),(1151,2140029502323630850052),(1152,16712081532),(1153,572010484829143110),(1154,76171182117838041390874820),(1155,572019281593294880),(1156,83023128215684),(1157,68727664812061),(1158,563003285104230429),(1159,139100905971886),(1160,563012083076866084),(1161,13355319364),(1162,454892702644117542),(1163,828762948898160788),(1164,3320765255821304053764),(1165,62129655382057),(1166,906210496653181138927253831743),(1168,69822679785510),(1169,30240126844950),(1170,99516339626118),(1171,1126024165750956215),(1172,68727664812117),(1173,116556622151777),(1174,69827377766485),(1175,7010591510958058078358),(1176,9334881264245931221125),(1177,138546988720213),(1178,136905372631137),(1179,62128917282848),(1180,69827377856604),(1181,62128917299292),(1182,14966907031),(1183,91817744195637),(1184,140204578291884),(1185,62125158744072),(1186,62128917102600),(1187,68727664943149),(1188,4686036011753440526385),(1189,120411020517526),(1190,55531511914516),(1191,114905475416096),(1192,201764276387884),(1193,1026920776303419446),(1194,563017029469773901),(1195,1787980734951243780),(1196,81919790981188),(1197,846777897297813668),(1198,1040433780048076967),(1199,8449437548707872874653),(1200,1121496924677243028),(1201,8254824468),(1202,62128917102660),(1203,103915996954781),(1204,68725651447876),(1205,55531042111558),(1206,9224371956933029675165),(1207,1148538865957093533),(1208,436895897662758932),(1209,508962286787174438),(1210,1121499673590669445),(1211,92370050818182),(1212,828761849185280148),(1213,9224227824150620070045),(1214,1121500773102297238),(1215,9335097462319832473764),(1216,108307600261140),(1217,69825297104947),(1218,572008833883758630),(1219,436895898602676292),(1220,60151070112832410555760727),(1221,1148555359906676919),(1222,113263389155483),(1223,38387896282777701094899756),(1224,972894631594008597),(1225,8560320698775009263749),(1226,7859137233649826865285),(1227,454892702174330888),(1228,8117414157133615890579),(1229,62870525954606528277348488),(1230,62870636653085369849487502),(1231,8389361715),(1232,68725651185684),(1233,855785096552300595),(1234,72845455256526777146785932),(1235,8449599696438547423365),(1236,1126024165952250003),(1237,7748434238013413949587),(1238,117110270566547),(1239,959367336481177747),(1240,140203706269883),(1241,8117553784115428565140),(1242,46732801359901),(1243,563017031214735452),(1244,1013431976379195542),(1245,2751725585),(1246,76169374120719644240347284),(1247,69827377741879),(1248,572025878663061559),(1249,990910679572709445),(1250,68010194893611054185111712),(1251,17114800224),(1252,16711139424),(1253,1121523314164293758),(1254,972895731307806868),(1255,6789226077374068719749),(1256,562997787881611284),(1257,562997787881807901),(1258,1121523864994226360),(1259,60480052420678),(1260,495452589698629654),(1261,7674638264415596716168),(1262,572024230469492830),(1263,562996688168656916),(1264,1044962122512515238),(1265,1121523316177813670),(1266,66497856833787026402869393),(1267,77077544414117043620905126),(1268,8302007728900404797638),(1269,1013430327178879174),(1270,972895730301067411),(1271,55531041751060),(1273,68727664713757),(1274,69827377668125),(1275,896317493198864519),(1276,1144046262788087982),(1277,66497856833789775383339156),(1278,38387490413869084560539692),(1279,56631157776422),(1280,8781695141208258961583),(1281,69521019982603231002017926),(1282,572019281996062758),(1283,67627347927110),(1284,69827377872990),(1285,68727664943205),(1286,1040455769877504071),(1287,563012082606833700),(1288,4726373431238916359465472586301590),(1289,1121523316177961144),(1290,62126970511368),(1291,8781474434586324025489),(1292,8523251547150365376687),(1293,56631426015279),(1294,56631157776406),(1295,846777897163235461),(1296,8117414171977224265876),(1297,819750800968704151),(1298,56630687973398),(1299,1044962122310688903),(1300,572025879736934494),(1301,1022420481855627428),(1302,1022418282630906004),(1303,43985028849681),(1304,8523224525002509566087),(1305,60480052453414),(1306,8191210148874247389329),(1307,1135011021691650204),(1308,8449437547608159715461),(1309,1076461478293684399),(1310,828762948898250902),(1311,76473819184913246393303190),(1312,55617339886213690410459230),(1313,572019282331623472),(1314,1148555358832672879),(1315,131951059410985),(1316,1017928977191755954),(1317,828762948696850495),(1318,8191183131675536392342),(1319,62129655119889),(1320,56631627399206),(1321,56631627538470),(1322,1080961229026295973),(1323,6494006103054195196039),(1324,1121500773102297223),(1325,16107307089),(1326,9335065929974743187604),(1327,140204711419936),(1328,1071984270167023814),(1329,69827377872958),(1331,125355601207437),(1332,63777626210742464689619076),(1333,990909025942659141),(1334,563012082606710825),(1335,4361173682034490242070852326752391),(1336,131400163344446),(1337,9261305965378909757502),(1338,69825297080375),(1339,846777897163571333),(1340,5030602148861385268364493989322900),(1341,3136320334185749331972),(1342,62128917086216),(1343,1080994217999302821),(1344,46733808017428),(1345,31131979875570177766735876),(1346,131399223705648),(1347,91812442480676),(1348,495452590436704297),(1349,69825498669118),(1350,1139540462862303411),(1351,1130522268155822230),(1352,495452590638030889),(1353,1148517422460141725),(1354,15052957544796440379470),(1355,968371786755506323),(1356,118209647976595),(1357,37480722248671019093557292),(1358,1148550411499913318),(1359,53332421550148),(1360,572010485097168925),(1361,572010485097603104),(1362,1148540514956067020),(1363,45633893752854),(1364,1148555358362910831),(1365,1080995314088083621),(1366,1026918033095172228),(1367,887303695062114436),(1368,463924642386993193),(1369,8117540287063797440669),(1370,9335025395928627847325),(1371,8117540287063797440645),(1372,572019281996062790),(1373,247725470047715335),(1374,53199119357155448965939336),(1375,53199119357155448965890183),(1377,69827377897573),(1378,990910679573217301),(1379,564567156693471044646867304605),(1380,8389361723),(1381,14429642884),(1382,69827176046639),(1383,69825296998447),(1384,9150431836806961201300),(1385,572013782222954537),(1386,968374535333134468),(1387,118209782145156),(1388,30239858483222),(1389,68726255427661),(1390,56631425687559),(1391,56631426277455),(1392,1135029716073300092),(1393,59380540940356),(1394,55531578957860),(1395,200664764760108),(1396,69825297104955),(1397,8523595835),(1398,454917444139106381),(1399,56631627014151),(1400,990910129817288852),(1402,572024229395554336),(1403,68727664844845),(1404,8523309088),(1405,37782953708079925550268453),(1406,108312969494662),(1407,1769964133459124242),(1408,22542538678277),(1409,68725651120160),(1410,631425591586668718407550746814),(1411,8523251546600273789063),(1412,8117535783463230546077),(1413,75866884406893704238850142),(1414,968378385771675814),(1415,972895727079120967),(1416,68725181653069),(1417,14610325770565971460142),(1418,572024229395554366),(1419,69826370846779),(1420,8892262985418631422092),(1421,1085494518219399313),(1422,1837521980522930254),(1423,33853944789827131569438764),(1424,15053047628335000698926),(1425,222105241526313),(1426,8892375605650314944687),(1428,4648863265240792809516),(1429,1148548762098712766),(1430,999917329072046230),(1431,38386863166017186210103340),(1432,50583642480708),(1433,9335115471767049961629),(1434,56631627382820),(1435,67103352950408152362049574),(1436,999917878961037335),(1437,8412688192243149996164),(1438,594282856124500891624589729940),(1439,1085494517078286505),(1440,7969952822021809815560),(1441,486444289656987689),(1443,1824027674583752780),(1444,1783495277937418316),(1445,1121517267924459668),(1446,1148536114828992690),(1447,828762948696719399),(1448,9408965499558397796542),(1449,1080987069898653895),(1450,68725987065885),(1451,1130504673687797908),(1452,999917328870326343),(1453,999917328869679127),(1454,70126220933327874010955926),(1455,9297978721614351212598),(1456,72845455265533976401526924),(1457,8523395679932774531204),(1458,594274089198451683344251977864),(1459,66498484090639526938181777),(1460,8892267488468502978700),(1461,1040432681274720431),(1462,7859141737249454276765),(1463,6493974569610130817159),(1464,68916557090809215412502669),(1465,53331616104480),(1466,463926291117498400),(1467,68726255534157),(1468,130307430326404),(1469,56631627604047),(1470,463924644199129120),(1471,311990209856328229287444906016),(1472,2990405),(1473,56628540227631),(1474,463901001544548359),(1475,56631426162767),(1476,14462814868921438027822),(1477,7674638256168252850309),(1480,1148538315999994054),(1481,10773389459995748507652),(1482,75264413966151874183225470),(1483,9408961004756541432034),(1484,53332622442513),(1485,727939573918184966781059522583),(1486,828762947890700311),(1487,572019282331623504),(1488,15905726481),(1489,122601385640006),(1490,9335065929974743072916),(1491,55531042029576),(1492,68727060865116),(1493,130298906689604),(1494,7010591510958125006983),(1495,131404995559591),(1496,69521204589670402033369222),(1497,8486475169637499846790),(1498,62129319985231),(1499,572019281996005438),(1500,62870636653085369849487496),(1501,9335178527112722612397),(1502,8892375604550803300525),(1503,9187550532977523703905),(1504,1062977070912282788),(1505,1121526065091354820),(1506,6457112614906776092808),(1507,100615448576132),(1508,12282159236),(1509,972895731307823254),(1510,9187519006128649724039),(1511,69520245219352135872135336),(1512,855785096552300583),(1513,1121527164602982497),(1514,572024230469419087),(1515,37480832969667857997201445),(1516,222852783928990245327164710916),(1517,990910679573217349),(1518,55531914567716),(1519,1035925232349929606),(1520,8449437547608159789189),(1521,7969961830873688367239),(1522,828762948696850567),(1524,59380540940324),(1526,1126026915805282482),(1527,990910679573217413),(1528,544758000333941088814342766726),(1529,572010484829167645),(1530,8818543570815791923350),(1531,8191295734861366821014),(1532,1067452079008948356),(1533,9335178530960543547549),(1534,972895731106570390),(1535,1121518367436087446),(1536,972894631594926228),(1537,9408879927867479834831),(1538,131398552535110),(1539,34087612186641),(1540,69827176546359),(1541,999917878962176135),(1542,999917878962151559),(1543,1121518367436087431),(1544,1040453574143393927),(1545,9335137996365948010660),(1546,972895731106242695),(1547,69822679785494),(1548,9408970018003512787175),(1549,8191322758109539254407),(1550,990910679572709523),(1551,138554573168781),(1552,1044962122512498852),(1553,8523276336),(1554,8302034751047790600349),(1556,7584202769),(1557,1135039063399170237),(1558,999919528296767623),(1559,1121523315305283753),(1560,62129789599785),(1561,76473745600622576568541353),(1562,72845344589573134576918664),(1563,6510067741),(1564,69521425955105635693084806),(1565,8707908164913420738729),(1566,2324537477657939705879),(1567,999919528296767638),(1568,70126220762173494038659208),(1569,1148518522240155798),(1570,1564720),(1571,13503584177088541343783),(1572,126457663250599),(1573,22542404427784),(1574,9335065929974743187652),(1575,8523224525002509721750),(1576,1450046),(1577,12012920852),(1578,1139548160517439581),(1580,98967322140813),(1581,10256777048639016419346),(1582,1031424932129874068),(1583,70126147164367078200475797),(1584,9408924944619749482641),(1585,255032272667680624427061526532),(1586,1144046262788145329),(1587,8892371076208741654664),(1589,1837528577726980174),(1590,9408924972660920205478),(1591,38386715538020300621275180),(1592,71335183677961894102401192),(1593,584377824689863841435209760933),(1594,88859848212345678522023942),(1595,1040457421293019305),(1596,563012082607079492),(1597,563017031214538822),(1598,1842018980395655174),(1599,68725986992196),(1600,959366236768223379),(1601,76473782494107423842164917),(1602,309521885564075998830773026822),(1605,8449626711987856973988),(1606,16617114660564635238629881849370001412),(1607,68725651120165),(1608,131957436235919),(1609,563000534513369133),(1611,14832099453),(1612,828762948495523990),(1613,77078245444430635421286422),(1614,950360688592978068),(1615,8449563661043385147557),(1616,9335097462319832539309),(1617,6509953041),(1618,7584096273),(1619,59928753053766),(1620,62129789739056),(1621,130306356584580),(1622,130306356584585),(1623,77077802650529023699435670),(1624,1130525566757953686),(1625,572025879535558743),(1626,563003285574426644),(1629,53332488224785),(1630,38085295888482371839295534),(1631,131406002446470),(1632,70126220951341722831732870),(1633,574474002033391384641664237702),(1634,1148554810352263394),(1635,1121523865061089449),(1636,454892702778163205),(1637,1130524467044843668),(1638,990910679572062229),(1639,4685909891720273322016),(1640,37480869804611960045961244),(1641,1139534415213011092),(1642,972894631594336349),(1643,824258248953725061),(1645,1126026365982359730),(1646,14026326024),(1647,29319882602901320300142598),(1648,139096676966432),(1649,128106796458149),(1650,60480052543575),(1651,60480052568151),(1652,66498779058364432614293574),(1653,1148557008368713906),(1654,10846928735012546469897),(1655,4649011904371877331020),(1656,62129185644621),(1657,999919528229519510),(1658,47832447107091),(1661,855785096552431751),(1662,14315123789751604518916),(1663,1148549311787319474),(1666,9335178530961348853917),(1667,9408852905719624155286),(1668,62127776063527),(1669,572019281391935567),(1670,1139534415213011140),(1672,999917878961578119),(1674,69826371084375),(1675,8302034716959037333646),(1676,38386900045993434027507756),(1677,123709689569425),(1678,1022438075987951764),(1679,53332622811168),(1680,309514329703929954547395837996),(1681,1121522215793647785),(1682,119311306784854),(1683,30829305680793252013326340),(1684,191870819483724),(1685,56631425810439),(1686,136903760986196),(1687,71939646596753318401589398),(1688,1071983720276615337),(1689,5152328797761643523430703074508974),(1690,30225101070441715888963590),(1691,17531416839961858464342022),(1693,53332153065540),(1694,999917878961954963),(1695,454892702778335252),(1696,8560118009301034123397),(1697,71939646596761015184359593),(1698,69824827506767),(1700,55528894382125),(1701,846777347407683748),(1702,8560329705974398263431),(1703,1918587497101152796676),(1704,1783478785128718412),(1705,13503521126143398363185),(1706,9408965508355497320620),(1707,27203967239140392348729348),(1709,8117526774614708363397),(1710,4612194980716322660393),(1711,117661570228361),(1712,81917307691044),(1713,1148550411634647206),(1714,589329282504680839952236593287),(1715,463904850171043881),(1716,572025879736934462),(1717,309519165997544756920166334510),(1718,60480052453427),(1719,463901001410486280),(1720,56630687957060),(1721,563012083211083824),(1723,423386199232012307),(1725,9187491977934352736390),(1726,9335065929974877429893),(1727,67103352950426848959185046),(1728,67627347927127),(1729,4685981961960171429950),(1730,855785096552554662),(1731,572013783363805225),(1733,10773132750418941878293),(1734,33551012259561783922475052),(1735,572019281996030000),(1736,572013783833829438),(1737,31131795439656287464644612),(1738,463926292661051433),(1739,161082346160172),(1740,68726725238869),(1741,8191322751510926254246),(1742,1004372540053184550),(1743,3136189716049103593478),(1744,11073396786),(1745,279808000370424894123485380652),(1746,8523849836),(1747,572025879736934455),(1748,60480052510807),(1749,572019281593335895),(1750,56631157776435),(1751,34156176249234388490338350),(1752,126457663250575),(1753,55531042127892),(1754,88255311515560969450618884),(1755,3959857188),(1756,572024229798355023),(1757,68726255476821),(1758,69825901322327),(1759,2140043011473245519876),(1760,55528357437448),(1762,463926292795170823),(1763,454917444944371744),(1764,8523726907),(1765,1842033274382549031),(1766,855785096552529959),(1767,143617668984422448746939432964),(1768,68726725271643),(1769,8389492795),(1770,490947889351532594),(1771,14610393325660497461292),(1772,855784546662424726),(1773,117661570228375),(1774,563012082741321813),(1775,7583809581),(1776,508967236401504301),(1777,62129789599789),(1779,571991241496371226),(1780,436895898468458528),(1781,30829748429675369062522886),(1782,1564704),(1783,563017031214809165),(1784,1013431976379195575),(1785,222109872152620),(1786,4685909896117984157740),(1787,4685981961960171290686),(1789,116561924366483),(1790,391858252256043027),(1792,67627347927078),(1793,572019281996005414),(1795,463922444504588329),(1796,68725986926624),(1797,240189082819664412155060797484),(1798,27203708975712865108738092),(1799,14647106637931078631428),(1800,1783460090746355756),(1801,279253417023840293),(1802,25994192765705135744663556),(1803,116561924366473),(1804,7748456756011550802067),(1805,55529028624425),(1806,53330475032593),(1807,8191322758105713942663),(1808,14647097629632178044934),(1809,62128782958640),(1810,43985162919943),(1811,3320805793169309999122),(1814,17114603644),(1816,52232909922372),(1818,69521425837986203972141206),(1819,68725651382341),(1820,572025878461669447),(1821,37480242601799905253621788),(1823,391858250309730311),(1824,8389361755),(1827,8389353557),(1828,43985028685829),(1830,55531041890345),(1831,170159794680888893517279396277448190820380),(1835,3431477246561202905094),(1837,9664012320),(1840,495452589698506793),(1842,62129655382033),(1843,222105241460768),(1844,17531416866987303042596868),(1845,15053115190025522962517),(1846,55528894341140),(1847,15100526716),(1848,8456732768),(1853,8560329705973257527431),(1854,76473302878739515617616004),(1855,26391030702085),(1856,16980516960),(1859,15100526704),(1860,17114833008),(1861,16980385918),(1863,62129655373895),(1864,1783487578738401321),(1867,13429788191944442880044),(1868,29140078370836),(1869,15053115172981817532478),(1871,490917101146767368),(1872,572019281391763503),(1873,47833319546887),(1874,51131451678741),(1875,7305658333200229924999),(1876,1783494178157273166),(1877,360325356336767013),(1878,243207025671061508),(1880,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751003,get4 s2751003 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751003 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c41bd8e2701fd 0xc143ef40ff898e 0x115c1458e26860b 0x200e72384310552) (w 0x1c5a2fbc5f70d65 0x367c40147179c8e 0x39bc1824803807e 0x33443284731006)) (q (w 0x3a3a401c7990862 0x139474381810bae 0x1c5c15384511d52 0x1bf418282870146) (w 0xfc06586f50e7a 0x200c072843108e6 0x38b4066879910ca 0x200c14382a9060a))) (q (q (w 0x313a066c7eb0f32 0x96c1a84305852a 0x288410444e58662 0x8cc0d94717863a) (w 0x200e67a88430f33 0xeba405c1bd19f5 0xb3c16886b90672 0x216618b8208875f)) (q (w 0x228e4878303118d 0x13c454a48ad8642 0x22d606380c11cae 0x3342463c2370365) (w 0x184c22980ff04c6 0x1d4c3df8e6b06ca 0x1d243a887630df2 0x8dc14680410366)))) (q (q (q (w 0x21e416782d30b22 0xe9a07fc43108ee 0x233e1af84570026 0x38ea472c35f1aad) (w 0x114c1d288b50782 0x115c2088e48916b 0x1be43df83650c26 0x6cc3a487510ec6)) (q (w 0x19f41f48591046e 0x229407286c3130a 0x11cc01f80a30666 0xd9606688650862) (w 0x12944bc8bc91145 0x273c00748a399ae 0x1f6407a80ef0346 0x2e4a48fc7d90f36))) (q (q (w 0x158c2bb85730032 0x1c8a4e7c7e10fc6 0x247c3ec879b060a 0x1fa248fc4310346) (w 0x115a451c2951146 0x2bbc1ce49f191ca 0x1d441cec7e10fc6 0x11c406680a31cd6)) (q (w 0x247c071830518ba 0x228c0d187d90f36 0x247e0d187d90f36 0x145428880a301fd) (w 0x33419988430a2e 0x162c6a98c2281ff 0x273e3f089cf141e 0x19dc34c820f1845))))) (q (q (q (q (w 0x35a43068e4e9443 0x8ac4b382c094cb 0x1ee432d8d19050a 0x15ac0c68a650f0a) (w 0x6422987d3139e 0x28c218801b018e 0x1d1c53185110346 0xccc4218e6b09e2)) (q (w 0x1df43de80ff01ce 0x145c28a867712aa 0x27c4066891f1442 0x210c28b85150862) (w 0x3fc07380cd0666 0xf041d24785923e 0x10c447288b4939f 0x210c28b85150a22))) (q (q (w 0x33407384710666 0x27c448f80ff0f0a 0xccc42180ff01ce 0x145c28a8431123e) (w 0x6f45f24785819a 0x1f643d182950f36 0xb2245ac0bd13a2 0x31dc3f048ad915a)) (q (w 0xde4512835d0fc6 0x247e3ec843108ee 0x11c462788ad0739 0xa543cd891f01c6) (w 0x1d3c05187d90fd2 0x33428b85150efa 0x115c44283c5116a 0x23921cec431017a)))) (q (q (q (w 0xccc07f884301ce 0x1e1405e8457073a 0x145c28a81a30862 0x182435f40ff819a) (w 0x11dc01b83a6873b 0x1e6c18247858706 0x68c1c087d90fc6 0x2194218847301c6)) (q (w 0x158c576479b81fe 0x22d60c68c20915b 0x3fe07f83650f35 0x1e6e63b89f91a61) (w 0x1f9207fc0ff0fad 0xeac03086e70fea 0x135c1e0870d0fd2 0x32c3ef80070df2))) (q (q (w 0x1e1422b80c30192 0x144407f80a30862 0x15b23fac0cd0a2a 0x114a2b6c1bb0382) (w 0xa9a3fac4310fea 0x18d41a6491f8426 0x251c6f986bf13a3 0xd324f8c6770d32)) (q (w 0x822510c6bf1aa6 0x107a532c3030dfe 0x57435d83a90c7a 0x11dc08f834d006e) (w 0x40c109820d0422 0xa240c088e51c4e 0x10c44da82ad0516 0x114428880ff0146)))))) (q (q (q (q (q (w 0x1d9439587630f16 0x14541e283b30e8e 0xd741af80cd0a2e 0x2b341a641039c76) (w 0x14541e28102823f 0x40e06685110a2e 0xab42b882130bbd 0x3fc22889f10d32)) (q (w 0x19dc4aa877d0f66 0x1fd406685150a2e 0x107e304863c8423 0x19dc34982110efd) (w 0x40c3fa4211819a 0xdc66e41038422 0x389c24d84770abe 0x19ac218846d0896))) (q (q (w 0x180469887e28937 0xf1c3f0863b0bfe 0x146a395c363077e 0xbbc1a18303063a) (w 0x2fd228dc65d0cca 0x1f042d489f90686 0x145424d80068eff 0x13ec0b380c30fea)) (q (w 0x8443f482a30ece 0x144408188850fbe 0x1cac07f8509019a 0x8443ef87e90f0e) (w 0x1f643fa80cd0a22 0x1e3422b40078346 0x1c07f843110ca 0xab410986408207)))) (q (q (q (w 0x10c434084728347 0x40c07f800710ca 0x1c3c688648207 0x3fc081843108aa) (w 0x196c6a48782800f 0x8cc35c83370ea6 0xb4416787490ea2 0x10c42388381075e)) (q (w 0x273c1d94103850e 0x233c07284f111ca 0xa4c051810308ee 0x145407f80070862) (w 0x1b0a051c0cd0a2e 0xd92081c8df118e 0x2392051c0070146 0x114c06685150a2e))) (q (q (w 0x28c22a80c30526 0xd9407f80070862 0x33042d54007800e 0x27e42d440a38b76) (w 0x3fe2e08672819b 0x8462c48c1f0065 0x1f4a1b2c0070fcd 0x243c4de43af93ea)) (q (w 0xd1c3f5449b857a 0x1ae603d812c8d03 0x82413b8d5f03ed 0x1f0412689f907fa) (w 0x199417685bb10e6 0x1c0a395c2eb0536 0x6244bf47838022 0x1e3630e85a88f17))))) (q (q (q (q (w 0xe923fac1611975 0x18c55f48858786 0x233e1e98372918f 0x2e5a4aac0e511c9) (w 0x160a54ac5bb0c4a 0x2b062c28abf9956 0x2bb635f85ff0b51 0x2bce0dd826f03e1)) (q (w 0x1ba43f28ac30fd1 0x1f92593c7e106ca 0x1faa5a2c56318f2 0xd945938b8d8dbe) (w 0xd745a287e2964f 0x170c2dd87e10fd2 0x112c59384990ce6 0x2ae25a2c36508da))) (q (q (w 0x1b941b24b8f8702 0x1f9420b8d709727 0x30bc3f1835d0fbe 0x112c5c984990dc6) (w 0x1f845a2836508da 0x192c6568582968b 0x6342e08567116a 0xf5437485fa916b)) (q (w 0xb0c2c28583044a 0x2e4e0c685c1145a 0x16142c1802f1955 0x1f943008ce497cf) (w 0x158437487eb0fc6 0x170436f8b9317ce 0x1b9422588b5031a 0x2d142e086730932)))) (q (q (q (w 0x22d61b2846d0896 0x218a5a2c22b0411 0xa5c4554b93866a 0x259c455c2bd0586) (w 0x231e13a88c697d7 0x1f5a5fac5d51ad5 0x13e41dd48b5916a 0xbdc3f344f989d6)) (q (w 0x18f245ac007116a 0x262610c64107ca 0x1b520f5c1ed03d6 0xdcc48241ed8c52) (w 0x22d645a87d68c53 0x47a613c5610ae5 0x193c2b9411f866a 0x315e2e7835d1416))) (q (q (w 0x11ca20fc25b083d 0x1eac68c87250712 0xe261548289083e 0x16a2634c6e90fc9) (w 0x17fc2d64a85950a 0x32260df872a990f 0x1b5264ac6230731 0x1d52655c1571922)) (q (w 0xccc60b80e701ca 0x6fc0514cad850e 0x3d439185670147 0x32de21880e308da) (w 0x22d465b8c170fb1 0x1c8a65bc7eb01c6 0x10c417a846d1912 0x367c01e85988e47))))))) (q (q (q (q (q (q (w 0x32243f186010702 0xb1445a846d0fca 0x37cc35f4cb985ea 0x1df45268a650416) (w 0x1f8c30089dd0a2e 0x11b43f287d31912 0x22d433b89d305ea 0x32e44d084d7098a)) (q (w 0x153c3f58723116a 0x1ba436f8cc70aba 0x32b43ec47238b82 0x32b645a856b03a2) (w 0x1faa65cc01d1501 0x2c9c65b8723195a 0x1c8e3f483650dbe 0x21ca593c35d18fd))) (q (q (w 0x6fc62782ed0d9a 0x32de39187de995b 0x32dc65dcb270fc1 0x33664fb800e9983) (w 0x1fa266ec5bb1959 0xe42cb4cc19982 0x112c24c4cf7874e 0x33042e08cc708da)) (q (w 0x1a0a391c72306ca 0x30c143856b0522 0x32dc26687d91342 0x22d40e884310e46) (w 0x18fa341c7e91982 0x1c92391c40704a6 0x177a65bc4d7098a 0x144442b4ae795ce)))) (q (q (q (w 0x1bfe1a086fe9983 0x28a67cc34305dd 0x42409740a381ea 0x340e2668ba89a03) (w 0x3542687c4db0fa5 0x35040ce4d138e96 0x321e1bc8c869a73 0x1be43a483330205)) (q (w 0x351e6cb81808207 0x7ea6a9c73f0e19 0x1e3410441fb865a 0xc0c17786650536) (w 0x356637287de9aaf 0x1faa6b5c3650d06 0x35ac2888d718dae 0x32226bac68306ca))) (q (q (w 0x30bc3f14c8985ea 0xbd423684991982 0x1a0c37284310896 0x1fac3ec8d6b06ca) (w 0x35e61b286830dae 0x40a432cd7510c9 0x39c07284311982 0x35e46b58d7510ca)) (q (w 0x40e45a80cb03a2 0x1f82432c43108ae 0x21941aa835d100e 0x33043f1823902de) (w 0x35e46b588b50862 0x1a0c1b28d710206 0x1a0e0ba88708207 0x359a432c6270775))))) (q (q (q (q (w 0x106451748718666 0x35d632b85929ad7 0x260a6bcc24b05d9 0x8224c1c2851496) (w 0x39f42c24a4b810e 0x18942d44d898b02 0x33606685aa9b2f 0x1aca6cfc28516d5)) (q (w 0x25746cb45f98bf2 0x9cc4ed4d978412 0x25ee4bd82089b87 0x2f426f2c333069d) (w 0x160a5e8c1d90606 0x321a6fccc71042e 0xcbc4fe4dff833e 0x224a702c6c10d7a))) (q (q (w 0x2c9410443418682 0x55a449c65d0d12 0xb144734e278606 0x38ae37187e69c53) (w 0x9f2717c5b11781 0x90e04d80930486 0x25ea719c3030ed9 0x25ee35985f30606)) (q (w 0x17fc3008bd30fc5 0x1ebe19a87ae9c7b 0x337a721c683054d 0x337e2288ea31a76) (w 0x1f8a722c2871369 0x71467c4cc19982 0x36261b98d889c93 0x2512660ccc10fbd)))) (q (q (q (w 0x38f46544e4b80b6 0x10c46d982670fc2 0x38f63728d710fbe 0x38f43ef8cdf1b55) (w 0x1f543728d710fca 0x280266fce2b0fae 0x180c6d14dab8c4a 0x38f60b882a69b47)) (q (w 0x2e605c84b70891 0xc5e14d8927062e 0x262a25bc05b03b9 0xac5574e4f8bfe) (w 0x33ce2968cf2955f 0x35f24cac2951329 0xbc41824d7d8922 0x337617a8cdc860b))) (q (q (w 0x228a728c4db133d 0x198458548a385e2 0x200e00288029617 0x2de2729c3230215) (w 0x15fc5f88e558012 0x1984359866708d2 0x36c1618501057a 0x5944634bf18646)) (q (w 0x25ee18e897a918f 0xd425f2c1c917c9 0x2f943d14e5782be 0xbcc5f987d3088e) (w 0x64c1814bf3852a 0x39761f985a69cb3 0x19ca5f9cbf30fbd 0x112c5f985c50932)))))) (q (q (q (q (q (w 0x126450945c588da 0x33042e2846d0896 0xa8c47386e30862 0x24622e2c6e50fb2) (w 0x11f248cc41100ba 0x1b8c2e28bf38666 0x171666f8d710faa 0x1712660c2f50fb1)) (q (w 0x6fc3bf45c58206 0x337e33082ee8eff 0x376a1b2c5c506c9 0x28d453245c587fa) (w 0x24641d34a358606 0x254430b4919874a 0x397e084815292a3 0x12ca731c15f0fa5))) (q (q (w 0x39ce3f28e6b82be 0xd240f64e758fa6 0x380443a41ed8a72 0x39e633f83069cef) (w 0x39f6131825b07dd 0xe62455c90f1155 0x37fc3614e838c4e 0x37fe2888903130a)) (q (w 0xd92742c3cd06e5 0xccc6ff4365800e 0x3a3633282e89d0f 0x31ce2b38c731c5d) (w 0x17fc177832b0d85 0x38c2d585ad0cca 0x1444481847506f2 0x3a560718c4e9d27)))) (q (q (q (w 0x111e3e987a3088d 0x18746338d5f1a85 0x7f469a4c67840e 0x3a763b981fa9a87) (w 0x263a757c0e3182d 0x236c3f04eb39b82 0x26aa75ac7d70faa 0x5f43d549ab8882)) (q (w 0x6d275bce6d055a 0x13f41dd41b58072 0x18fa75dc4ed1d73 0x99c75ec4170bfe) (w 0x1f7c3f28bd31d7f 0x1f9c3ea86e50dc6 0x110445d4eb59d6a 0xb42354ec181a6))) (q (q (w 0x3b161b889931d87 0x268a763c5111615 0x5dc3f04ec98656 0x1acc10e82ad1c5e) (w 0xf945974ecb8bda 0xd4454586c304aa 0x1bc4765876d0656 0x15242a58d1f097a)) (q (w 0x19ac3f585111d8e 0x1f92763ce990a7a 0x297c7634ecb8966 0x25ec5bc4a5f8faa) (w 0x1274330846317f6 0x3c0e482eb11a6 0xc944d7813701b2 0x1f2c10180770a02))))) (q (q (q (q (w 0x57c0b08e330fa6 0x19ac2368a5f02b6 0x26be1b287db0a7a 0x10dc43583e91b19) (w 0x347c23a8479113e 0x1f54670851115d6 0xc746cf82a894bf 0x140403880d9026e)) (q (w 0x3bc3e987cb001e 0x56c0af816101ea 0x3a644d780e314be 0x1f543eb87db05fa) (w 0x8224d7c3650cd6 0x26bc3ec4a5f838a 0xcd41ce49af9d6a 0x1c406c8136873b))) (q (q (w 0x50468d809296f3 0x2140ab41418212 0x2626c6c52919c3 0xfd6042815707ea) (w 0x367e2f8836b0b0d 0xba2763c3550f09 0x17cc3598661188a 0xd32766c2671c66)) (q (w 0x3b2613382a91d92 0x1f543738ecf8fca 0x26bc3ef87d90fae 0x38c75a866b05fa) (w 0xe0c3d78e6e9d6b 0x1f941338477069a 0x1a4c15486590dce 0x1f5c4d787df1d32)))) (q (q (q (w 0x1caa3d7ceb50faa 0x1cae0df82f519ba 0x8224d7cc6503e5 0x14442a542418482) (w 0x330e0df8cc298cb 0x242737c4110c75 0x332a75ac07100ca 0x2cf409b86b30056)) (q (w 0x3b4627a816701b2 0x264a769c2631be5 0x262276ac567031e 0xcac2ff85ad10e6) (w 0x3a4c328886b0d7a 0xff44d749898a22 0x21cc15587c102de 0x26be0df82850cca))) (q (q (w 0x19944d78a271985 0xc0c0c38c40935f 0x3d4077800f05ba 0x1c40b381409d27) (w 0xd3c76983528283 0xd6420883ca9da7 0x19f42554ed78ba2 0x39ba255c515086e)) (q (w 0x39be68a83b30ba2 0x5f466483611141 0x3b6614580aa9143 0x13c43d586091cdd) (w 0xaa4156828b02f6 0x10dc67887809db7 0x14441f8847512ae 0x3b7e1e683749dbb)))))))) (q (q (q (q (q (q (q (w 0x3b861f888a11db5 0x26bc771c0f51c91 0x159c2da879b1986 0xe0c47e84768f37) (w 0x1ad43cd87e11dc2 0x3a2c3f287d908da 0x23f63d787d70dce 0xd642b885150711)) (q (w 0x196401f878508e6 0xfc415482ad1db6 0xe263f08e6d1142 0x1f9435a846d0f36) (w 0x1b9c3eb87af0fb2 0x232414d82ee8f37 0x23f43cd8e8a9143 0x1f846648edc8f37))) (q (q (w 0x16e42da887d0fca 0x23f60df89890a22 0x20244d7c0d9001d 0x310c64d850901ea) (w 0xaa4142865910fa 0x56c0af87d31d82 0xd1c34283650fb6 0x326e14482a89013)) (q (w 0x96c1e48edb8e4a 0x17fc654863b04c6 0x1424287850b1316 0x1274404854b0a9a) (w 0x1f7c335846d082e 0x1fac36c87e50d0a 0x1f7c3ec81bf11fa 0x16d41c487e49013)))) (q (q (q (w 0xe260df89890b72 0x1fac0df8c531885 0x1f7c40480e30712 0x1f5c3ec87af0f36) (w 0x16bc33282e68713 0x21ac1bc85ff0656 0x1e6e23a8479113e 0x3bc3e58065001d)) (q (w 0xb9c0b08e9301ea 0x1fac20b866518ca 0x1f9439587df0146 0x330437186e50dae) (w 0x6fc1c487e70b76 0xe2623687af0fb2 0xd4a3d7c0d31331 0x3a1a404c2ad041a))) (q (q (w 0x1444378886b0b72 0x246a47ec6b50666 0x1f0c1c44999882e 0x21ac6ff43898fae) (w 0x10423c4c538a22 0x2bb2660c0e705a2 0x1dfa576c65d0cea 0x159c63b8cc300a2)) (q (w 0xff41dd477f8b6a 0x25741b585ab0b52 0x197c344868708d2 0x18fa6ffc5b50ace) (w 0xdac1dd4e878822 0x26260df89889dbb 0x270c1d54ee18b72 0x34724e1c4070ab6))))) (q (q (q (q (w 0x29ac1d34ee586aa 0x34141ba8cca94d7 0x3b4459e813700fa 0x2cf60b3831d0e2e) (w 0x227c4ab83e91625 0x3a0c2d54b1388f2 0x199443980f51997 0x34160e28b6b149a)) (q (w 0x2240e480f500a9 0x3b74007806b072a 0x1ebc234807b00ee 0x1c5c32f8687026e) (w 0x3a035c97b063a 0xa7407a846906e2 0x1ac5b58a4d0cce 0x172c6828b3c80d7))) (q (q (w 0x3a035c16700d6 0x8ec435407b820a 0x226589889f08ea 0x1404343843f12d9) (w 0x5dc0b88c8c8e2f 0xd24128489f850e 0x18940dd826f0106 0x3b724b6c1650d6e)) (q (w 0x2dac35b4a4d8c46 0x29ac2394b1382ca 0x13c44ab80370706 0xeec1de83b30f02) (w 0x29ae28485290a42 0x341601580250125 0x1f5417e8bc91d99 0x11a468283750efe)))) (q (q (q (w 0x1f9427a865f0d4a 0x2143ef8421076a 0x341668283749d07 0x330c23b81eb1d29) (w 0x11a468e8667085e 0x13c401a83831a0a 0x1dfc3f08ed70766 0x1aca0f5c7e508da)) (q (w 0x3bc08985cd0616 0x1aec6c681550c7a 0x1f54133834d0656 0x10840428e8303d6) (w 0x46c23683b50772 0x47408b84ab14d6 0x1f5c1f880c5017e 0x2f43f584f50fca))) (q (q (w 0x1f4c0ae87cb0712 0xd943ed87df02b6 0x944cd82088617 0x7ac1ba80830056) (w 0x1e024cdc46d0efe 0xd3437e86bb1d0e 0x266c3ea82671d46 0x11a4088855b06aa)) (q (w 0x1a1c21f84bb14ba 0x13d453587e50776 0x330e1b287db0fd6 0xd2c35d8daf0c79) (w 0x1d6a682c335065e 0xd34131825b1bce 0x19643c24d1d822e 0x18f41098369054e)))))) (q (q (q (q (q (w 0xd2c35d8df31a0a 0x1e0427887711a3a 0x330c1de83b30efa 0x45c255811b0616) (w 0xfc406280bf023a 0x2f43f587e50fae 0x1f4c0ae87cb0712 0xc2e1b287df02b6)) (q (w 0x1e1615381710ead 0x3634071887d12ae 0x99c1a6832b066a 0x108404281eb0faa) (w 0xf2a0f5c7e50fd6 0x1e043ab84110bb2 0x3a8c1a686fd066a 0xd544cd87d504ce))) (q (q (w 0x297423481110ab6 0xeec343843f0976 0x13d453587e503d6 0x4461b287db0fd6) (w 0xe9c32c8d4906d1 0x255c1c1803708e6 0x13c468e8df30ee2 0xef41d9877d0f02)) (q (w 0x1f2c1858aeb0222 0x12ac08d815b02ba 0x31405f811d022e 0x1f943eb83f10fa6) (w 0x2f41b287eb0fbe 0x96c69341118712 0x308c49080e704ce 0x162c08887d9182e)))) (q (q (q (w 0x1f5c3e980c5017e 0x4461c487eb0fca 0x1660b1841b00b1 0x1c5437a87350706) (w 0x1aa08dc0cf0e26 0x942035c4f505fa 0xeec045862718a2 0xef473c8d1883d7)) (q (w 0x3524115834303d6 0x1dfc3f08b3d1a0a 0x145438b806b0ada 0x28404f84750a12) (w 0x2f423684390516 0xd943ed84f50712 0x1f5c3f587e507e2 0x3a423a41eb82b6))) (q (q (w 0x1d8c38e8515086e 0x10440b187330e62 0x6c00983ab142a 0xb140f5811b0002) (w 0xfc43ef838906ca 0x44408a87eb0fca 0xc2e00c82a683d7 0xa1c60b80e50236)) (q (w 0xd941c481eb0fb2 0x4543eb87eb0fca 0x18dc67441118222 0x1dfc3f0411b8d76) (w 0x46c68a8e6f14d6 0x1f543e583ef02d2 0x98c12d8383065e 0x1c0c1a7826704d6))))) (q (q (q (q (w 0x11b406280bf06a6 0x1f9476983f1017a 0x9ac037411b8fd6 0x3b5c2e88d490c82) (w 0x1df427187e10822 0x142428a806b0efe 0x10e4145809f08ea 0xfc405e846d019e)) (q (w 0x3b4c3cb87190e22 0x1f4c0b387eb0fca 0x13d434981110236 0xe243eb83650fb6) (w 0x10dc23a406b8fbe 0xeac208877d0a2a 0x400d801301d2 0xe24162806b0006))) (q (q (w 0x1f94769870507e2 0x1f62035c7eb0222 0x4443f5806b1bca 0x12040e981b280d7) (w 0x1be43a4834d054e 0x1be4908333050e 0x1ae3ef86e700d5 0x44637a8713019d)) (q (w 0x190431f85d91bad 0x46e3c08e910822 0x1bc20e9c30b0221 0x35da0f5c06b0a7a) (w 0x59435b430b8872 0x38c3e58e490797 0x10bc1aa84751ad6 0x140445d846b0cce)))) (q (q (q (w 0x240a255c3650fb6 0x1bec01f8ea30f8e 0x1f4c06280bf0112 0x1f6c05e858b0956) (w 0x1274162851106ca 0xa9a255c53d08da 0x12ac3ea44e38cb2 0x18c43eb83891dc2)) (q (w 0x74c062806e8957 0x330418583650b16 0x12ac3ec82870a22 0x1fac1c4806b03d6) (w 0x16ec4c4406b8fae 0x392a037c6e50fbe 0x10e423a41d38706 0x12b40f5c1111d5a))) (q (q (w 0x99c73f851103a6 0x1bc3ea87e506ca 0x1fac16286e50fbe 0x240a037c38900d6) (w 0x21ac361819f190e 0x16ec199851111e2 0xa1c37287df0fd6 0x395c08841d38fb2)) (q (w 0x305c73f80e7013e 0x74c3ea82670666 0xd9437287df0fd6 0xe2403787d90fca) (w 0x1ac371806b0fae 0xce40d088de80d7 0x74e36d806a80df 0x3b1a1c1c50112d9))))))) (q (q (q (q (q (q (w 0x119423584f1085e 0x142c25e84d30766 0x57c347854d0a1e 0xe0c3e980c5017e) (w 0x1f6c05e8ca50f96 0x1f2a255c41706ca 0xbf43338ca51626 0x1f6c05e85011176)) (q (w 0x11b424e84ab06ca 0x1f5c03581d30fbe 0x39ac3e944ad8712 0x127425587d5095a) (w 0x1f7c035838908da 0x1b643f287d703a6 0x134c39244ab80d6 0x143c285822f065a))) (q (q (w 0xd4c1a7854d041a 0xa1c0af82a70d1e 0x3b743f044ad882e 0x10fc3ea88f703da) (w 0x22ec1c1846b0796 0x1f2c25687d30a02 0x1f6c236849d194a 0xa1c3ef868506ca)) (q (w 0x74c0358389017a 0x1f943eb84ab0fb2 0xe0e61b87d283a7 0x1b5c03586d903a5) (w 0x101c48d41d380d6 0x99c13587cc8713 0x15620180548957 0x29cc2e583951db9)))) (q (q (q (w 0x16ba256c68715da 0x46a02ac39500aa 0x46e23a843712ae 0x2aea2b6c0810125) (w 0x333415645cb81ce 0xfbc59046378f52 0x1c461ba8c4c8d6f 0x31ca38ac083111d)) (q (w 0x12d40ab47178b62 0xfd604183f5029e 0x294a25ac43f0cd1 0x294a39ac2e7033e) (w 0x1b643f5477f8352 0x1f1e21b88568f2f 0x1c423e6cce70fc5 0x16ba388c4f517de))) (q (q (w 0x223e31381c7072a 0x77a45dc0ad01bd 0x21aa4abca4711de 0x27fc50e88570596) (w 0x1bec0ba82a692db 0x266e269854c9313 0x9541a84a15881e 0x2a843be8e6694d7)) (q (w 0x1d4c02e8dc09577 0x8dc30987b70df2 0x21ac36189851a8a 0x21ec199830b01ce) (w 0x312a43dcaeb0efe 0x39fc0f54b1380be 0x29ae19a8a6a9643 0x172c18583371c85))))) (q (q (q (q (w 0x2ba43414b3d850e 0xc2c59e82a70b96 0x7542714683850e 0x1522271c9ff10ae) (w 0x9cc1044ae98a22 0x6c71f86fa967b 0xab432c828b10fa 0x1a0c3d4817711ee)) (q (w 0x6a467a81108d07 0x1f0c58082870b96 0x194c5ea4b018352 0x2774328885697ab) (w 0x312e11d8b2893bb 0xd4c1a7826303f5 0x266e209899a989b 0x69e28080db034d))) (q (q (w 0x2dc65638b71026d 0x23da628cd2909cd 0xe1c4454c738512 0x152a660c603190f) (w 0x347c5758abb199e 0xe45904abb82be 0x5dc46d891503be 0x7643a881b48073)) (q (w 0x184c0b98dc10f7e 0x39a2309c8a5131e 0x196c0ec80a902f2 0x1a0c30985630b22) (w 0x11d4239803f0696 0x3aca0bcc335114a 0x263a309c8570742 0x15cc0b9864f0ac6)))) (q (q (q (w 0x1a0e1e48ae5078a 0x36ba572c32316e1 0x246c4b98d0918e6 0x31ce2e8891a96e3) (w 0x1faa522ca450c79 0x14443f54abb9576 0x1f5436c8abb1987 0x333621c84769577)) (q (w 0x333e3ea8abb1ce5 0xe43eb80db15c9 0x14040ad8b2310f6 0x1fac3e9854915d6) (w 0xd943498c510efa 0x1b643188ccf0faa 0x1b0457581788073 0x151c25187eb0d7a))) (q (q (w 0x1faa43dc4370a96 0x21ec21b84730c26 0x128c3ea86310db2 0x3452309c0390a92) (w 0x2bac33e8a8b02f2 0xe421b86130fd6 0xe636c86310faa 0xe40bcc4090a95)) (q (w 0x36c1918a788c27 0x182c643487b8a02 0x1f4c43d806b0fc6 0xe4309815b0fd6) (w 0xe636c8ccf0cd6 0x1f5c1e183bf0f4d 0x1f4c341887b0a8e 0xeb468f815b0fd6)))))) (q (q (q (q (q (w 0x333c3ea866b0072 0x1b6466186d90c62 0xb9a309c7e50073 0x2c841a38d3f050a) (w 0x386c6e2819f0fb2 0x1f5c17e87e312e6 0x56c3e981a703a6 0xd9430982670d1e)) (q (w 0xe437887d5199e 0x31ca309c53d0cd6 0x2d0a209c7e50826 0x314449b46838ba6) (w 0x333c01c850f0fca 0x1a4c1b286130a16 0x69e0d387d68f4f 0x56c2a187d316e2))) (q (q (w 0x1f5466787e50f4e 0x14f433580390de2 0x104c309850b0a1e 0xe63f087d50072) (w 0x21aa209c25d06a5 0x1722309c651123a 0x5bc2c385890ace 0x19040ef83550b9a)) (q (w 0x1e9e134805f145e 0xe042178bdb074d 0x1d0c23c487b90ae 0x1d0e42b83810caa) (w 0x130e28584c30a91 0x1e5a4b9cabb0fc9 0x1f523cbc7e50a22 0x16b24b9c9730966)))) (q (q (q (w 0x3142517c5b10392 0x152c1b286930812 0x28bc0074a799a3e 0x269c3f185ff0fb2) (w 0x215c68a88a51d82 0x127421b87eb0fa6 0x12f429e866b08da 0x10dc23983790946)) (q (w 0x1f9436c854914f2 0x25ce34789730072 0x25cc3ea84b30f2d 0x10e402d86f48f2f) (w 0x1e4423983a9002e 0x3144273837b1a76 0xfd613983f489cf 0x7f41098c3d0675))) (q (q (w 0x1efc3c7876b1d2e 0x11d442b86170f6e 0xd341d884370476 0x151c48d83c909ce) (w 0xd9434984171952 0xcee35a826702be 0xeec42b888f0fc5 0xdac2178663087e)) (q (w 0x3c1e5846b08ca 0xec67608501134e 0x1f5c3f184e310f5 0x12741d880db00d6) (w 0x1f2c29e866b08da 0x57c3e9850102c2 0xcec3f2406b8db2 0x19ac3ea806b0de2))))) (q (q (q (q (w 0x1e5c01c856b0a7a 0x1f5c58087e28073 0x2fec3ec832303a6 0x246c2ff85cd1316) (w 0x1a1436c87e51862 0x150c3ea87d30fd6 0x57c01c85090a22 0x339201cc3650f2e)) (q (w 0x6b432a8437197a 0x442035c9ff10ae 0x1024035433b8032 0x1d2c6dc878080d7) (w 0x215c3a18651086e 0x138e3be8c4c8763 0x11d2273c26307dd 0x394707474381c6))) (q (q (w 0x1d8c11b8b888ed7 0xda23c7cce714a6 0x1e461d483a5002e 0x33b23cbc32d0ea5) (w 0x18141d48dc71a26 0xe046738a530ac6 0x1dc46a8487b882e 0xe941e2888f8f22)) (q (w 0x1dac66649738a9a 0xd841ac8d510dfa 0x28be1c081af074a 0x1c3437c84391bf9) (w 0xe941d4801700c2 0x16ba00bc381035e 0x266c2714a798cba 0x2ad443b846a9577)))) (q (q (q (w 0x2b9624e80db0a02 0x347c2a5868f00d5 0xa8c0e987e30d6a 0xe0451789729603) (w 0x28bc20b8e88945f 0xa8c0e987e306ca 0x105c0354a2f9602 0xe40e88017081e)) (q (w 0x28bc3f181610d6a 0x5a035c2a303a6 0x5843f1806b0a86 0x74415181d3145e) (w 0x1a3c744406b8072 0x130e2618aba945f 0xc8c55dcae517f5 0x1b643f284c30fa6))) (q (q (w 0x11b43eb8a2f0a1e 0x1a1401c853d0cd6 0x1b6455d44c380d6 0x57c3eb87d30646) (w 0x11b4342806b0986 0x1ae01c853d0cd6 0x11cc2c888fd0fc5 0xccc4c2886b0d86)) (q (w 0x14f433587eb0a22 0x1faa035c06b0072 0x1f8c68f8a2f0762 0xe40e882a303a6) (w 0x1d0c53444c380d6 0x15a44d48ceb085e 0x1ac3ec86850072 0xc84385890e8b23))))))))) (q (q (q (q (q (q (q (q (w 0xb9a385c29505e2 0x16440c281bf1192 0xbc438582c91a96 0x1f6414a8039132a) (w 0x134c2a4459180d6 0x2fc43e981d10762 0x1ac3ec803905e2 0x130c3eb85910fd6)) (q (w 0xec477087e28763 0x1ac3ec80390fca 0x130c3eb85910fd6 0x6fc071879a8763) (w 0xec44ee87e3060a 0x1f5c17885910fd6 0x1ac3ec80390986 0xe0443d89728763))) (q (q (w 0xd940e987e3082e 0x1b643f2803903a2 0xec428887eb00d6 0x228c40588b88987) (w 0xd1c26182f1132a 0x1a4c1d885110fd6 0xec603587d90072 0xaa4153801903d5)) (q (w 0x21f423c838d03d7 0x195456e81ea871b 0x1f8c42b838d0cb2 0x1ac1b281d30fae) (w 0x2fc20f5c3b102be 0x94c75a438d85e2 0x3bc07a863f001e 0x1f9465585ff1922)))) (q (q (q (w 0x1a141a386d91316 0x142428885430fd6 0x1f2c1c681d303d6 0x56c0af81610fa6) (w 0x1ac01c87d90762 0x1ae181880a8073 0x16020f5c1d30fc5 0x10ac1c6c3d1079a)) (q (w 0xa5c43b86688763 0x130e3428d970636 0x1f7a269c15b069d 0x1c2e37385918072) (w 0x16423a1cb8f0fc1 0x1f943a1879b9d16 0xf0c3b147438e16 0x98c3a48a430c7e))) (q (q (w 0xcd41998d370362 0x193c01e8875065e 0x33944ec85991a2a 0x1ff440083f10c02) (w 0x4840b1480b8702 0x137c1a9809f014e 0x1cec3ca821501d2 0xecc3b28a9b0e4e)) (q (w 0x345461883c30356 0x290c61489d90b32 0x1f9413383f10c02 0xe0440587eb1b0e) (w 0x1b6c01c83650d26 0x164438587430ad6 0x10fc4b740398fc6 0x3a607a82ee814f))))) (q (q (q (q (w 0x2e12090caa71449 0x7ec3ab87030ed6 0x11c42c94215865a 0x18043e644718c9e) (w 0x1c2c3cd87e10fca 0x21d42388bb689bf 0x11c63008333182e 0x98c3b185d91485)) (q (w 0xf40d88d370e92 0xe041f889d90b32 0xcd419786011a2a 0x11c4672864f10ea) (w 0x164437387e50c02 0x6c63cd803903a2 0x3a2c19986011b05 0x1ac00744718fca))) (q (q (w 0xb2417880d50642 0x11c43ec8c5d132a 0x6c42c886e70fae 0x350a01cc4df0072) (w 0xe43f1406b8512 0xb3a0d8c1d30073 0xb02238c8f11736 0x392226fc6b314fe)) (q (w 0x99c61145d99792 0x1f543f28e8b0e77 0x34123a1c70b0b22 0x3c008811b0a2a) (w 0xcbc07180f501de 0x243c1a683531c92 0x2d9208dc267052a 0x299c4ab81df00ae)))) (q (q (q (w 0x157408d8ad102de 0x99c74583f10ab6 0x1f543f087d90fca 0x16440d880390cd6) (w 0xbba3b2c7430e16 0x72407a8795988a 0x99c39d87d9052a 0x1f363ea87e5001e)) (q (w 0x1d9406a80dd1d16 0x16440d880390e16 0x137c1ea86b28ecb 0x199c39d87d90236) (w 0xe452e8ba50cbe 0x1f843ea876509ea 0x1c2c74587e507e2 0x1f3208dc5910362))) (q (q (w 0xe4745811b01ba 0x6c43b282810b22 0x724074411b8e16 0x110455784688ecb) (w 0x1944e1800f012e 0xad40fb47cd80ae 0x18c3e6480b83e6 0x156c5578ba48f9b)) (q (w 0x20c3e680990122 0x94c135815b0f96 0xc8c4878c23069e 0x1f3619984f50642) (w 0x79c1e883db0135 0x2bb443984df0d66 0x11c6199847083cf 0x139a43bcde50f35)))))) (q (q (q (q (q (w 0x107c737863d162e 0x79c43981e489cf 0x1acc2e684e70bfe 0x1e0c3a741e595da) (w 0xb3c238800f01ce 0x210c2c582850532 0x173420f8e550666 0xe43338469151a)) (q (w 0x7440d8859109ea 0x1f2a0f3c79b0236 0x2bb40f286b31742 0x13d401c81e703d2) (w 0x1f943e683f10fc2 0x46c3cd83330e16 0x21dc0ad85910362 0xa140f082c083cb))) (q (q (w 0x67c0dd88f11156 0xe43f287cd03ca 0x1c2c08d81b10b22 0x10fc38841e58f36) (w 0x156c21284210776 0x2046118253061e 0x37940ae87cb00c6 0x37406d800f0fa6)) (q (w 0x6c42c881e501aa 0x1f620f2c79b0236 0x46c0d886931146 0x3d418241e783ca) (w 0x35406e87d9001e 0x6c401c81e503ce 0xbc46c2411b8236 0x27c08841e5837e)))) (q (q (q (w 0x1acc2bf82c083cf 0xc3e1b8858683d3 0x320c25686a10b0d 0x65c187441f8656) (w 0x1fdc14a85d888e3 0x139e771800e895b 0x159c3ec82951352 0x11c401c81b10236)) (q (w 0x159c48786ad0d4a 0x1d0c01c811b0362 0x26a4583800e8aff 0x824344833d1792) (w 0x159c3fb84ad052a 0x139a256c0390236 0x6d43a486f9013a 0x6d63ec858b0456))) (q (q (w 0x1acc2e6857b1509 0x67c0da82090d12 0x77c0ec805d00b6 0x1f943ec8267052a) (w 0x13d437380390ace 0x64c0cb84ad02de 0x2b440dac1b10236 0x6c433587430afe)) (q (w 0x28ec6b244ad8b22 0x243c3ec800f038a 0x46c2b382b3056e 0x6c406e80d50072) (w 0x3d420f82ee8567 0x6d400782950392 0x3542b3866b0fb2 0xacc3738e8b01ba))))) (q (q (q (q (w 0xe40d884ad0e86 0x6d62c8811b09ea 0x7ca159c0571029 0x289c439841f848a) (w 0x7a256c95d0412 0x94c041880b0566 0x56c0ae834d0f96 0x1fac3e98333069e)) (q (w 0x25742c783550646 0x159c2da878b0636 0x3a00fc90f0fb2 0xace14c8297095a) (w 0x31746ff801f03d1 0x160c2618d9f09ea 0x163c15985910dce 0x3b543c581b1031a))) (q (q (w 0x46c2b381b50b6a 0x1aa4334401f8072 0x1e2c0c682b30b06 0x7ca0f4c5670b6a) (w 0x57412987cb00c6 0x1f4c199834f069a 0x7042da818d0fd6 0x3c0f482c90fb2)) (q (w 0x7c06a80db08b6 0x1e2c76a86e70986 0x159c0c685830b1e 0x16440da81b10b6a) (w 0x277200fc0390236 0x7c3f340398a22 0x6c601c87e48237 0x1b5c0dac6e30fd6)))) (q (q (q (w 0x7a600f87df0fce 0x1f8a159c409165d 0xcbc39241e983d2 0x212c5c78852895b) (w 0x1b9c36d883f108a 0x7a600f81e90dca 0x1f52261c6e30235 0xf5426f44e79cea)) (q (w 0x11ac32f866717f6 0x2fc41918671156a 0x139c26fc50101b6 0x130c3ef81e903a6) (w 0x7a608d86e50236 0x39c693817d054d 0xa1c46f8843059e 0x130e1fe862a82fb))) (q (q (w 0xf3c2a884b10a09 0x12c604d8137025a 0x2f72273c2670c79 0x37451c455182ee) (w 0x10f424884868af7 0x164628486c28aff 0x17661768d7f0656 0xba2315c61b14c1)) (q (w 0x10bc24746a581f2 0x1c4621e849e8e17 0x373a3a1c01503b1 0x173434c41a18342) (w 0x3aa426481108e9f 0x157a088c6fd0f02 0x177a294c52917ee 0x19542394783878e))))))) (q (q (q (q (q (q (w 0x2ea23cdcb8707c6 0x27dc1cc47cd89aa 0x16ac175861b08fe 0x14c0e547f78b52) (w 0x1f6a405c5a90b4e 0x14c1774815803e 0x350403381f6907f 0x21de1ae8ae280cf)) (q (w 0x21ee2c1821f18e1 0x21f62b38a5f0b5d 0x121a45cc6630b5d 0xfcc1dd48fd8cc6) (w 0x144c30386c292df 0x29e27780a692e7 0x261631183910b4d 0x270e2eb85cf1a69))) (q (q (w 0x27de35986850de1 0x289e2b385b30b4d 0x28be46880531ac5 0x264a52fc6671801) (w 0xeca530c197145a 0x36c3ae4a678982 0xa7407980ba8ebb 0x2b641a840bb888a)) (q (w 0x2a16333848694ff 0x178a3d3c41b0f4d 0x16122f1c3ef0f6a 0x9346974a9b8b66) (w 0x1db610181c50eda 0x3102553c6dd104d 0xc0a55dc2f50b76 0x162256ccd4104ee)))) (q (q (q (w 0xaa40b786530e9e 0xf346994ae5855a 0x17f43264b01876a 0x154432a8db2960f) (w 0x2a962998aa48aa3 0x3092590c5e51c5d 0x12842394b43884a 0xf144e74b65886e)) (q (w 0x273e1e484e0878b 0x1472448c8910a31 0x12f434f4b718602 0x2e261aa857108d6) (w 0x2e1e5c3837d0749 0x161a5cdc01b1b25 0x182c4484ba18be2 0x30c0658e14974b))) (q (q (w 0xf9c3924bdb850e 0x1d7e3af826c97ef 0x55c1ff8403195d 0x30f60618e20984b) (w 0xe6a620c3850df9 0x2e744ec4c4587e6 0x2c5a5cec6011ad2 0x17544334b17866e)) (q (w 0x18444b44c7386ae 0x320e29289b88c23 0x278c2d486df13f1 0x173c47a4c878b66) (w 0x136c2d189de995f 0x32f607c8c4293bf 0x1d72661c4510d3d 0x2524611475d89ee))))) (q (q (q (q (w 0x28d24a4c6770666 0x135c6394ccd81f2 0x169c125862c98e7 0x124c233424b8b56) (w 0x339603b812c999f 0x33b64a3817b0ed1 0x89c2c3821d13f5 0x10dc6e8847293f7)) (q (w 0x344e28f8c0a9a0b 0xeea68ac65108ed 0x159c1c886690972 0x16142d88c2a9a3b) (w 0xdc40cb847115a2 0x161a693c56718ba 0xc52189c2b50626 0x12d2694cc810882))) (q (q (w 0x10c422944b58d16 0x388c3038a089a67 0x3a843ad4d3b9d52 0x67c4c14d3f9be6) (w 0x308c0ec82a70fb2 0x74415182fd02e2 0x22c04649838cd6 0x55c66682ef14ca)) (q (w 0xcac0ad852701f2 0x1f6414a834d06a6 0x260c3eb8c230416 0x1f4c6688aeb1a7e) (w 0x102c618408b8fbe 0x13643c089838c0e 0x1c3ee808b098e 0x1944444408b9a76)))) (q (q (q (w 0x32c0c044c78d2e 0x334614482a70552 0x3264da80c911ad 0x2dd62b18a1b16e9) (w 0x338e6008ce308cd 0x26ea4cfc99f11ed 0xe4431549bb82c2 0x34ee0d489228c57)) (q (w 0x2426a1c0311d85 0x16021fcc09b07f2 0x99c6544d458bce 0x35963298a0a9a97) (w 0x333a6bbc5cf17d1 0xb46674d83887a 0x121a016c43d0062 0x1232018c5a70802))) (q (q (w 0x27a2667c3fd0802 0x1d4463549e98722 0x83c1a94c7598ea 0x364e2eb869e9b0b) (w 0xc9e0978327026d 0x30fa1dfc3bf06d1 0x159c54d4c3f8a3e 0x36be2978edc9537)) (q (w 0x1d326e0c4ef08c9 0x354232474d86e2 0x8341564dc58882 0x159c5ca8a269b8f) (w 0x2e561aa87a8944f 0x2c462668b110a99 0x373e5358b470eb5 0x2da26e8c73302c5)))))) (q (q (q (q (q (w 0x27e46974b69884e 0x313a3b6c47f0eda 0x3c40074dd781f2 0x2b2e5658b629bcf) (w 0x2fa206fc00901bd 0x2d8e2e98a43041a 0x19026fec39717c5 0x3d465f425f84be)) (q (w 0x2bc17382ed10e6 0x383e083812c9bff 0x2e465c88c2d0735 0xe62616c0f9091d) (w 0x121a70ac8d1145e 0xee42828493087a 0x38861e7842b16a6 0x37da71fc7710f21))) (q (q (w 0x2b745c24df78c02 0x2e1632186b295bb 0x390e33382e3091d 0x18aa4c3c357130d) (w 0x2474360462b8b62 0x1af41f483a4923b 0xe3a72ac5130812 0x395e1d283ab0076)) (q (w 0x151a666c1651999 0x3532734c5130812 0x122a735c5670b6a 0x3cc1754e6f872e) (w 0x24245ff4e73853a 0x3dc7374909981e 0x13ce27983ba97ff 0x1522086c10d152d)))) (q (q (q (w 0x3406f4dcf9b9e 0x34062778d0081bf 0x43e14e810f152d 0x2bc254bc081012d) (w 0x36143924e7586e2 0x2fbc4848b4a9cf3 0x3552741c43d0926 0x3dc60d48b19162)) (q (w 0x3a1e27484f29837 0x18b2744c3331c39 0x16d43c54e8b849a 0xf5c1b9478b8ace) (w 0x173c3844e918056 0x102c392470986ba 0x1e6e1f0879a9d2b 0x90618482190481))) (q (q (w 0x3a864a386531c79 0x3aa63ea87a70fc9 0x1cdc759c5cd1b49 0x16aa75ac3a706aa) (w 0xde413281dd033e 0x16c437087eb1d6a 0x1f8475488ef0ace 0x7c3f487d50f96)) (q (w 0x125c24887dd0fce 0x1e0c5c083be9d53 0xefe00e82130ae2 0x319c1da83f3160d) (w 0x19945b68271167e 0xbdc2e189d5177e 0xe641fd8b50960f 0xdb403a83dc967f))))) (q (q (q (q (w 0xaf416f870680eb 0x9341774707852a 0x2e060e28a0116a3 0x342b38cbf0b55) (w 0xb6c15e4c67888a 0x2b0265fc2950612 0x159c18b885f056a 0x1114220865f0016)) (q (w 0x319c2d440b5816a 0x159c05980b5197e 0xff40798398816b 0x342d585a905de) (w 0xa5405a86690622 0xae45f343178ace 0x1c1c06a80ad10be 0xc541868311062e))) (q (q (w 0xa542b380b50cd2 0xb0406a8be6816b 0x8240c98583044a 0x2d414a8567038a) (w 0x160c2f48e8a862f 0x19a410482b90da2 0x2cc5c082ef05d6 0xff405a8295015a)) (q (w 0x159c18b85a90b56 0x160c11282c08167 0x3bc5c043178326 0x2d405983170412) (w 0x2922059c2950ace 0xee416082090892 0x160c1cc8be70bd2 0x160205ac009032e)))) (q (q (q (w 0x17944498b85119e 0xe545c0862d121e 0x7242d585a900a2 0x3c2b38ca1052a) (w 0x332c50043958166 0x2f9c160890f038a 0x159c1ca8009032e 0xc6c1044395852a)) (q (w 0xdbc18b82c10bf6 0x2d42c2858317ce 0x28040e4800f032e 0xa542b385a90b4e) (w 0x243c42c40b58166 0x1a1431288c90172 0x159c650839519d6 0x160a1cac0b5052a))) (q (q (w 0xedc2fd8905193e 0x159c4a086690892 0x18641ca80b3052a 0x2f9c18b4707816a) (w 0x216614a85670326 0xedc1b986430b01 0xbbc18886690892 0x7242d5805113f2)) (q (w 0x2d405982950ace 0x1c1c10480b3001e 0x190c2fd470790b2 0x65c2c2858306de) (w 0xe5405a85670e0e 0x376c2d5439590b2 0xe540e286271702 0x2d605a82950ace)))))))) (q (q (q (q (q (q (w 0x10fc76e8d450775 0x14417783110cd2 0x82414a85a50732 0x2d42b38b25177a) (w 0x65c00743958c36 0x3a449c1c90e0f 0x72444988cf9326 0x2cc1ca85ab1127)) (q (w 0x233a1cac0b50ace 0x16a2467c00f032e 0x2d405985671126 0xc5c22d85849127) (w 0x1b4446486690326 0x1445c082ef13f2 0x159c46781c90b56 0x224c05a80b3052a))) (q (q (w 0x233a05ac893072a 0x39ea18bc5670166 0x186c2fd4395872e 0xb042c183bb0636) (w 0x3c0178afd06de 0x1c1c2c2402f8ace 0x2164104853b005e 0xa542d585a7038a)) (q (w 0x2d41ca83170166 0x1aa42fd402f8ace 0x82433481c50f1a 0xb041dd853b0886) (w 0x16142c18be706de 0xa5442c800f032e 0x159c1ca83170166 0xbe05a802f0722)))) (q (q (q (w 0x17d42f888c90d21 0x161a059c3b70622 0x16c43f240b59cb2 0x110c0584317805e) (w 0xeec1b78ba08163 0x99c045445b832e 0x1fac37e87031662 0x1f5402e805b1232)) (q (w 0xe9c1d2840b082e 0x22e04e83550fce 0x1aa63ea87a70f95 0x33ac2f8808b0169) (w 0x3cc22283bb05de 0x159c058845b001e 0xde42da85b3052a 0xe441cb802f0b3e))) (q (q (w 0x35c019408b862e 0x173434c87e8816b 0x65c1b786750b0e 0x3cc241800f0cd2) (w 0x167c14a856705de 0x21660458397005e 0x224e42c85f50605 0x28060cb836f0b0d)) (q (w 0x39cc14a82dd1885 0x111433483110d22 0x159c4498a01001e 0xe5c017859f052a) (w 0x216642c808b076e 0x1baa449cc2b0b0d 0xeec22186690d16 0x16cc2d882950ace))))) (q (q (q (q (w 0x22c42c8391005e 0xd943ee408b8fb6 0x280600387dc90b3 0xc8c4494a498fce) (w 0x16cc5244893856a 0x22e3ed808b005e 0x2b0608485211a2d 0xc0c177805111d1)) (q (w 0x2e8614a81970326 0x11ac0aa81690939 0x349c44986b10226 0x1b4077800f06e2) (w 0xed41dc83ff04a2 0xad449e80510732 0xd0c17382ef056e 0x16cc14a8567040e))) (q (q (w 0x167c045859b0b6a 0x23a2036c02f0b62 0x1441cc83b51a4e 0xa5417382ef056e) (w 0x243c2cf808b0b66 0x1f52036c02f00da 0xcac1a6859b84ce 0xc5c01785b500da)) (q (w 0xbc2da859a80db 0x1fc121459b862e 0x255c23484f70aaa 0x15f40c98977093a) (w 0xb046718d2702de 0x236421783b507e6 0x38c02884770732 0x7c1bc85b3052a)))) (q (q (q (w 0x16c4045806d0faa 0xa543ca802f0b6a 0x1f9c2cd802f0b3e 0x1b63ee802f0b66) (w 0x11c425783d90775 0x2e842c3407f9cea 0xbbc68e836b0166 0x1fc00780f31902)) (q (w 0xe4421e88d90cd2 0x167c045806d072e 0x1b601782950ace 0x11a427e85370d21) (w 0x1fe25c843d06d6 0x12e403f85350775 0x3cc6408d29091e 0xa5421e866900da))) (q (q (w 0xf64615407f8ace 0x65c23882c10d4e 0x1b3c745408b9cea 0x123c2d782ef0802) (w 0x22a059c0fb0392 0x35403f408b81ba 0x19a4059808b001e 0x16c414a8567087a)) (q (w 0xb0203fc06d005e 0x2d42045c1930642 0xa54104887d038a 0x1a6c42640b380da) (w 0x155c2ac809b0d52 0x3aa2121c6f3097a 0x37142ad855d0136 0x88c03486f30486)))))) (q (q (q (q (q (w 0x64c04582c10432 0xa542b58d290166 0xbc2da85b30b62 0x19d406a800d0016) (w 0x21f210cc5671352 0x88e18682091476 0x279a10cc0ef0431 0xee431642438d1a)) (q (w 0x1a2c52644af8d22 0x3c0e485af095e 0xc7c112831308e2 0x80c10281930582) (w 0xbc2d882950ace 0x2f1a189c21900da 0x2cc34883b71a4e 0x159c14a86690432))) (q (q (w 0x2f1a2aac02f0b66 0xb041778557832e 0x90c2aa830d0622 0xa54334821900da) (w 0x1c1c16043118ace 0x16740e4887d061a 0x1b401783130622 0x159c14a86690432)) (q (w 0xeec27e8468861b 0x21f410486271dba 0xc3434386890116 0x159c14a866900da) (w 0x25e411182bc861b 0xa542b38669061a 0x367c1dd422380da 0xad621f82b50dd6)))) (q (q (q (w 0xb02186c4fd0d65 0x28ec31382b50aae 0x21f405982090c4a 0x16c42d982950ace) (w 0x88c10c806d005e 0x1f544a187e48447 0xcc02b82ef033e 0x11c42da819707b6)) (q (w 0x86414a8765001e 0xbc1b585670b62 0xc460c98c8a856b 0xc4e31688c90ec9) (w 0x16c414a81c90b5e 0x81c1da806d005e 0x159c1b583110446 0x1f5427387e48aab))) (q (q (w 0xad416f85af0bfe 0x11c451c85cd0606 0x16d414a8555001e 0x864036802f0b62) (w 0xad62b3836b0622 0xc4e14a82070625 0x16bc18980f50165 0xad406e800f0392)) (q (w 0x864036802f0b62 0x159c1b58311076a 0xc4e4648e8a856b 0x12d631184b50775) (w 0x1fa4531832b0ec9 0x1f9c3ee87eb003e 0x17fc03f802f0b66 0x1b40e485af096a))))) (q (q (q (q (w 0x1fe2b38295056a 0xb042f9831b0445 0x3740cb84711a4e 0x159c15a807f001e) (w 0x86401785b3052a 0x86607d8a3080ff 0xc5425c8d070d21 0x27b405d8669093e)) (q (w 0x1c14a87dd088a 0xbc2d9856701de 0x292205dc07f00da 0x88e01785b301f2) (w 0x1fa43e984db0c21 0xcac17781c512ce 0xa542b382c1069a 0xc4c17742b584ce))) (q (q (w 0x15c0cf80550b5e 0x64c0ef81d9001e 0xa542b3816f032e 0xad4036802f0b62) (w 0xc5c13380bb0446 0xcfc29286f280ab 0x2324177859d0392 0x16d42d982950166)) (q (w 0x1f52059c02f0b62 0x15401780bb8b6a 0x1e5202ac07f0fb6 0x1fa44ef87a30392) (w 0x1f6c13380bd052a 0xc4421789808447 0x188c36883bb0cd2 0x298c4008cf30166)))) (q (q (w 0x16bc17785ff0656 0x277c3f689250392 0x1fe43ff80070ff6 0x1b414a85670446) (w 0xbc2da831700fe 0x1e8a059c055017a 0x1f743f480fb13be 0x2cc3ed80bd000e)) (q (w 0x16cc3f3807f00aa 0x21643ed4055805e 0x15403f80f90167 0x123c2a7849e8447) (w 0x88c059844513da 0xbc2d9806d00fe 0x2b580aa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(11,3800421136335905292304),(15,139102516093015),(22,1121514519010779269),(23,1044962122512392373),(24,574474002033400409435856822470),(28,572019281996030039),(42,1135034115059802293),(44,87046828408798008286871559),(51,70124486732194071538958470),(53,3689614556259667820550),(54,1040457421360128181),(55,571987392802971689),(58,71334740884036637108084869),(61,86322065752196),(63,1040457422299652277),(68,38387527302855832113430532),(69,9335083925129450070164),(70,113260906021007),(81,75264155684703895750516887),(83,140202431127709),(87,1121523314164293729),(88,1139534965237276850),(89,16980295892),(90,59244043621148172366184581),(91,100067639189659),(92,117661972979867),(93,128108608659496),(100,46733808017437),(102,76775645027646455489609894),(111,98966516703367),(112,116558702747783),(116,855784546461073543),(126,53332018634781),(127,1121522215793655977),(129,11342110805),(133,846777897163399315),(134,968376736168444051),(135,986406528176259219),(136,309513120224685469469543284740),(141,139104865656919),(143,8523825199),(144,463918594536169494),(145,572010484829167686),(146,3691421732),(159,8228238735114278961292),(160,68007870329103000978653317),(162,563012082338471968),(188,53332622827552),(190,252570296601175567708568535080),(193,192968183365676),(205,68915560935102388437680260),(208,17531453724441157293981700),(209,4169324477768828035092),(211,77078356079871730688172084),(215,56630687752199),(216,1080933736470290519),(218,9372085537046287622231),(233,139103724535895),(241,833265998501306502),(242,1040435979809628329),(243,3099179117818564100100),(244,1139536064345866327),(245,139100301344855),(246,140204511453359),(253,222105577119788),(256,220455974060076),(264,5111761501465224958596606862622853),(266,2089303609785568735818189971275780),(268,8523364137141049639047),(273,1040457420286369943),(275,8744747577974843482260),(282,30239925592079),(284,30240126828564),(288,12819341489),(289,77078282306413384107917478),(293,76775645027646455489872070),(300,30239724142609),(303,508966136889843753),(304,3020161041),(319,463926291520200745),(320,1026939476591943827),(321,55531042119757),(328,47834259185671),(329,391858251249393671),(336,1121499673590669476),(343,139102919516317),(345,314466089898005498941044801580),(346,1040457420286369939),(356,1031427681043259561),(362,623994323909329235074650570885),(370,5172633490890096238072543470485671),(380,7583809577),(381,136351858475049),(384,6375989316),(385,12819292332),(386,1040432131384615062),(389,51682885427219),(390,9335178530960543686844),(391,8707894651364685676677),(392,8449626711987857039533),(398,139100905914525),(403,623988277361513036796581281932),(404,9408969982265559056532),(413,3099219652963989602310),(416,17114325164),(434,16979255381),(449,10469777470),(452,114906549289001),(454,1044961022799651021),(458,8560329705974398378119),(462,69827176570927),(463,216195324652478471),(471,85770430816341),(472,72544109497576526230200526),(473,224306412503116),(479,4132561611055247695909),(482,6241755206),(485,9335043388883103547537),(501,38387453479846891496267846),(503,224854020571180),(504,69826572378191),(506,42207877481547381159018757182532493448),(508,7637744768020833730696),(518,1085493419445690537),(521,3020234784),(522,563003284902903825),(526,3959873568),(527,72241877799447149084442760),(541,14757823148216879308818),(547,9334881264245931032604),(557,76473007717344430653874309),(574,16106635305),(576,69822679752751),(589,57732997103667068974366868),(594,846777347407683732),(595,68725651185700),(597,92368641335345),(598,38386715538020300621201452),(599,76776087835077566113726638),(600,343040685466027991641699281211697637982344),(601,7583637536),(603,26391030841351),(609,1080995317645107374),(611,563009333827960917),(617,1318974),(623,76473745650163271847026845),(624,29017651170518961356374044),(625,4169369527510876217376),(626,62126098341920),(632,224851335888900),(633,1013431426824708302),(636,123709890871453),(641,139103053660317),(643,623994625845600194305648066696),(653,5132011720999380514724550693535892),(654,4649007398023202455628),(660,68010194893606654997430422),(669,1017933926738911410),(680,454910295165706260),(690,10625756954563132489737),(694,7674566190327542120583),(701,8449568153646822473861),(703,1013431976379195590),(711,1040457421158785193),(712,122604070223934),(721,8389361747),(738,131406002446487),(741,391843407506776071),(748,534855083523314634201018392686),(752,37480832969667857997201452),(753,37480722248663321169739820),(763,9335178522163913654445),(764,626473226597592430477972045996),(777,110621398472192531379150926),(788,623994323909329235074583462020),(789,1085494519158989007),(795,66498890031566696659361828),(805,76171514145718916993065096),(832,12819292286),(833,508962287793840169),(839,62128917299232),(842,8560320682279046193244),(846,563017030409355309),(850,968378385838825650),(859,33854018585804027250196524),(860,56825896815999337094086789),(867,201766424133708),(868,846777896962129972),(890,213856219611140),(891,53332622876701),(892,216055242866692),(893,243207025469734916),(894,218254266122244),(895,9408839379524223475862),(896,213858904293420),(897,222652312633348),(898,3318039),(900,563012082606972948),(901,999917328065019987),(903,3350793),(904,1117015867454578899),(906,77077913186856835860447377),(907,72846488535441619373424808),(908,3318037),(909,3350805),(910,3186967),(912,3252503),(913,114910844297326),(914,3320765255823988736044),(915,3350807),(916,8560320682276428677173),(917,9187518997881305768086),(918,3318043),(919,3350811),(922,57430765657770606170251351),(923,1085497268072390852),(924,3318049),(925,69826572116009),(927,3219749),(928,3252517),(929,216195324652363781),(931,3350821),(933,3252519),(934,567040919343837847599174451333),(935,15905824890),(936,3350823),(937,216057927548972),(938,30225433125349140077887494),(939,217707194990636),(940,213861052039244),(941,222105241501740),(942,1013428127954018461),(943,119687788433222472697184272),(944,3350833),(945,216060075294796),(946,1040435979809603719),(947,98966516178965),(948,8254824484),(949,1787976884513071108),(950,42207857218949957066952125215829057702),(952,3252549),(953,3318085),(956,3285319),(957,3318087),(958,222657145061452),(959,463926292795285545),(960,217709342736460),(961,13429734148748914237484),(962,14610082544296766324777),(963,16980385904),(964,33853465129440271045066768),(965,1139537714687090857),(966,8892375605650314879142),(967,311994743623349231121865490508),(968,11953940565911384195142),(969,14315123785353289572356),(971,1769949291864244268),(972,10847144917140509089798),(973,56630687965263),(975,3318111),(976,495452588557656105),(977,99515802632220),(978,1148555359436914863),(979,74962256284679070644772881),(980,55529901039657),(981,1955562061586669551620),(983,8117526762517664342163),(988,563003834994483255),(989,68915560935102388437680265),(992,8560329705973257527465),(993,3691421716),(994,9408668240540568223894),(995,56631157809239),(996,68727060865041),(998,563012082607071261),(1018,6510313489),(1019,4888635188482085977067278801715366),(1025,10847144930335655264275),(1026,9664602161),(1027,1040457421158686884),(1028,29140078297108),(1029,71939646596776408078729384),(1034,139096341798996),(1042,1121512863770214484),(1050,1035923583082487951),(1052,1013408883010084885),(1055,7342659925882862485639),(1057,47832917008403),(1067,56631157776466),(1069,9335097462319832735908),(1070,828761848849604741),(1071,855785096552554646),(1072,6936804533563372576901),(1073,69827377741886),(1074,1076487319165960367),(1075,563009333223923780),(1076,563012082606972964),(1077,69825297276990),(1078,9408812373322977894598),(1079,463909248217432086),(1080,572013781216305193),(1081,1071984270166614182),(1082,572024230469492798),(1083,59380540940373),(1084,572017629976780822),(1085,71335183677961894102368397),(1087,959353042293014660),(1088,33854018585810625662386222),(1089,34088551882774),(1090,59928551669828),(1091,6936791011218812985484),(1092,55531511914578),(1093,60480052568134),(1094,6494042131851214160008),(1095,247617327813474943094565208134),(1096,3542202753600629358668),(1098,1148519072331514006),(1099,454914145604108324),(1100,1148519072331612310),(1101,828760198038405174),(1102,1121520016703504534),(1103,1764713253186938012756388855562244),(1104,9408681751339047633046),(1105,824258248953725052),(1106,69827176415287),(1107,1040449722765156487),(1108,563012082606932016),(1109,9334881263145949929620),(1110,463926292661289037),(1111,1148536666665304214),(1112,77078245457959033134047404),(1113,7932928714643804070023),(1114,92914571714612),(1115,959370087072440467),(1116,1071983719068778662),(1117,810733704968315012),(1118,995415378712182941),(1119,121510330744989),(1120,105015844151461),(1121,8781695141206178586793),(1122,4685936918815998140457),(1123,779215654804922503),(1124,140200551833772),(1125,125352715100269),(1126,138544975421525),(1127,70126147164364877029589126),(1128,1148550411634647238),(1129,950360688727212182),(1130,486444291267928132),(1131,46733808001044),(1132,117110136283270),(1133,55528894308372),(1134,53198639728292136364343429),(1135,34088551882790),(1136,17114800240),(1137,8523849820),(1138,3320796782121629925382),(1139,136901613240372),(1140,100615448477828),(1141,77078245444448225459585062),(1142,136901614182452),(1143,9664012297),(1144,69822679760934),(1145,178676679950412),(1146,68726725320772),(1147,55528894382121),(1148,62125158744100),(1149,828762948898046100),(1150,1022439175701061830),(1151,2140029502323630850052),(1152,16712081532),(1153,572010484829143110),(1154,76171182117838041390874820),(1155,572019281593294880),(1156,9187478466036428349572),(1157,68727664812061),(1158,563003285104230429),(1159,139100905971886),(1160,563012083076866084),(1161,13355319364),(1162,454892702644117542),(1163,828762948898160788),(1164,279801652587444636142385905670),(1165,62129655382057),(1166,110621398517234025747955790),(1167,59926940893229),(1168,69822679785510),(1169,30240126844950),(1170,99516339626118),(1171,1126024165750956215),(1172,68727664812117),(1173,116556622151777),(1174,69827377766485),(1175,7010591510958058078358),(1176,9334881264245931221125),(1177,138546988720213),(1178,136905372631137),(1179,62128917282848),(1180,69827377856604),(1181,62128917299292),(1183,91817744195637),(1184,140204578291884),(1185,62125158744072),(1186,62128917102600),(1187,68727664943149),(1188,69827377897527),(1189,120411020517526),(1190,55531511914516),(1191,114905475416096),(1192,38085258954455229361668140),(1193,1026920776303419446),(1194,222855504344242878904793227270),(1196,81919790981188),(1197,846777897297813668),(1198,1040433780048076967),(1199,8449437548707872874653),(1200,1121496924677243028),(1201,8254824468),(1202,62128917102660),(1203,103915996954781),(1204,68725651447876),(1205,55531042111558),(1206,572013783833829431),(1207,119860794851527),(1208,436895897662758932),(1209,572019281593229374),(1210,1121499673590669445),(1211,92370050818182),(1212,828761849185280148),(1213,76473782494107423305220253),(1214,1121500773102297238),(1215,9335097462319832473764),(1217,69826572312617),(1218,9408884439714182652111),(1219,53332018872397),(1220,16322454144871829971550214),(1221,1148555359906676919),(1222,113263389155483),(1223,38387896282777701094899756),(1224,972894631594008597),(1225,8560320698775009263749),(1226,959367338091946117),(1227,454892702174330888),(1228,62129655521321),(1229,508960089374457885),(1230,62870636653085369849487502),(1231,563005484932964393),(1232,68725651185684),(1233,855785096552300595),(1234,72845455256526777146785932),(1235,8449599696438547423365),(1236,1126024165952250003),(1237,7859114702455671259283),(1238,117110270566547),(1239,959353042293112966),(1240,140203706269883),(1241,8117553784115428565140),(1242,46732801359901),(1243,563017031214735452),(1244,1013431976379195542),(1245,6509895697),(1246,76169374120719644240347284),(1247,69827377741879),(1248,572025878663061559),(1249,309519165997378108338374590470),(1250,68010194893611054185111712),(1251,17114800224),(1252,16711139424),(1253,1121523314164293758),(1254,972895731307806868),(1255,32946770778245046251143196),(1256,62129856946238),(1257,562997787881807901),(1258,1121523864994226360),(1259,60480052420678),(1260,495452589698629654),(1261,7674638264415596716168),(1262,572019281996005463),(1263,68725181227028),(1264,1044962122512515238),(1265,1121523316177813670),(1266,66497856833787026402869393),(1267,77077544414117043620905126),(1268,8523409190731657134287),(1269,1013430327178879174),(1270,972895730301067411),(1271,55531041751060),(1272,222109872660593),(1273,68727664713757),(1274,69827377668125),(1275,76473708756679523212951740),(1276,1144046262788087982),(1277,567044850418962585529831628948),(1278,38387490413869084560539692),(1279,56631157776422),(1280,14362288213),(1281,69521019982603231002017926),(1282,572019281996062758),(1283,67627347927110),(1284,69827377872990),(1285,68727664943205),(1286,1040455769877504071),(1287,563012082606833700),(1288,4726373431238916359465472586301590),(1289,1121523316177961144),(1290,53331481591837),(1291,8781474434586324025489),(1292,8523251547150365376687),(1293,56631426015279),(1294,56631157776406),(1295,846777897163235461),(1296,110621398517234025747824702),(1297,819750800968704151),(1298,56630687973398),(1299,9187550532977523728510),(1300,572025879736934494),(1301,1022420481855627428),(1302,1022418282630906004),(1303,1148550411634647175),(1304,8523224525002509566087),(1305,60480052453414),(1306,67102135271650004267352209),(1307,1135011021691650204),(1310,828762948898250902),(1311,76473819184913246393303190),(1312,55617339886213690410459230),(1313,572019282331623472),(1314,77078245372373043128401968),(1315,131951059410985),(1317,102266125279367),(1319,62129655119889),(1320,56631627399206),(1321,56631627538470),(1322,1080961229026295973),(1323,6494006103054195196039),(1324,1121500773102297223),(1325,16107307089),(1326,9335065929974743187604),(1327,972894631259168916),(1328,70126147105802138955186309),(1329,69827377872958),(1330,67102135280663800793243798),(1331,15053106167432971141196),(1332,63777626210742464689619076),(1333,69822142816288),(1334,563012082606710825),(1335,4361173682034490242070852326752391),(1336,131400163344446),(1337,9261305965378909757502),(1338,69825297080375),(1339,846777897163571333),(1340,1130534363857469606),(1341,3136320334185749331972),(1342,62128917086216),(1343,279253416621113366),(1344,46733808017428),(1345,31131979875570177766735876),(1346,999917878962077875),(1347,91812442480676),(1348,495452590436704297),(1349,69825498669118),(1350,1139540462862303411),(1351,1130522268155822230),(1352,495452590638030889),(1353,1148517422460141725),(1354,9408961000907847622825),(1355,7674638256168252833927),(1356,118209647976595),(1357,1121523316177797284),(1358,1148550411499913318),(1359,53332421550148),(1360,572010485097168925),(1361,572010485097603104),(1362,140202699579596),(1363,1121528812594511956),(1364,1148555358362910831),(1365,1080995314088083621),(1366,1026918033095172228),(1367,108313439338637),(1368,463924642386993193),(1369,8117540287063797440669),(1370,9335025395928627847325),(1371,8117540287063797440645),(1372,572019281996062790),(1373,9187518980837935972488),(1374,53199119357155448965939336),(1375,70126147164364328347664516),(1376,8302021207809422663822),(1377,69827377897573),(1378,990910679573217301),(1379,564567156693471044646867304605),(1380,8389361723),(1381,1040453574210543748),(1382,69827176046639),(1383,69825296998447),(1384,9150431836806961201300),(1385,572013782222954537),(1386,968374535333134468),(1387,118209782145156),(1388,596757223680575940098652422277),(1389,68726255427661),(1390,463924641380319239),(1391,56631426277455),(1392,1135029716073300092),(1393,59380540940356),(1394,8560320682276428357652),(1395,33853944789819433645621292),(1396,572010485164728352),(1397,8523595835),(1398,9261310487120478986302),(1399,56631627014151),(1400,990910129817288852),(1401,70126220762169095992148113),(1402,572024229395554336),(1403,68727664844845),(1404,8523309088),(1405,37782953708079925550268453),(1406,108312969494662),(1407,1769964133459124242),(1408,5152328797761643523429053203087534),(1409,68725651120160),(1410,631425591586668718407550746814),(1411,2810232856300132929046584572942725096162959457),(1412,8117535783463230546077),(1413,9261094287949012394078),(1414,968378385771675814),(1415,972895727079120967),(1416,563003285440143392),(1417,2751758353),(1418,572024229395554366),(1419,69826370822199),(1420,8892262985418631422092),(1421,1085494518219399313),(1422,1837521980522930254),(1423,33853944789827131569438764),(1424,1139543212379906212),(1425,222105241526313),(1426,8892375605650314944687),(1427,68726255525973),(1428,4648863265240792809516),(1429,1148548762098712766),(1430,999917329072046230),(1431,38386863166017186210103340),(1432,50583642480708),(1433,9335115471767049961629),(1434,56631627382820),(1435,67103352950408152362049574),(1436,999917878961037335),(1437,8412688192243149996164),(1438,1085469776657350801),(1439,9408965495159814340742),(1440,7969952822021809815560),(1441,8302034751047588880529),(1442,12483657775),(1443,1824027674583752780),(1444,1783495277937418316),(1445,1121517267924459668),(1446,1148536114828992690),(1447,828762948696719399),(1449,1080987069898653895),(1450,68725987065885),(1451,1130504673687797908),(1452,999917328870326343),(1453,999917328869679127),(1454,70126220933327874010955926),(1455,9297978721614351212598),(1456,72845455265533976401526924),(1457,572019281996062765),(1458,51133398310982),(1459,66498484090639526938181777),(1460,8892253977669620867212),(1461,1040432681274720431),(1462,7859141737249454276765),(1463,6493974569610130817159),(1464,4649007398023202439236),(1465,53331616104480),(1466,56631627210784),(1467,68726255534157),(1468,66498779238544706290983045),(1469,56631627604047),(1470,463924644199129120),(1471,311990209856328229287444906016),(1472,70126220964835477874401430),(1473,56628540227631),(1474,9335178533711067709628),(1475,56631426146372),(1476,65289853238766846809251877),(1477,7674638256168252850309),(1478,16711950462),(1479,572019281996062807),(1480,77077507502626044578029774),(1481,69827377741871),(1482,108308673765417),(1483,9408961004756541432034),(1484,53332622442513),(1485,255036504018761268568699232277),(1486,3732416503301393357200823033716806),(1487,572019282331623504),(1489,122601385640006),(1490,314470321470442572765213671500),(1491,55531042029576),(1492,68727060865116),(1493,130298906689604),(1494,7010591510958125006983),(1495,131404995559591),(1496,69521204589670402033369222),(1497,8486475169637499846790),(1498,62129319985231),(1499,572019281996005438),(1500,62870636653085369849487496),(1501,9335178527112722612397),(1502,8892375604550803300525),(1503,9187550532977523703905),(1504,1062977070912282788),(1505,1121526065091354820),(1506,6457112614906776092808),(1507,100615448576132),(1508,12282159236),(1509,972895731307823254),(1510,9187519006128649724039),(1511,69520245219352135872135336),(1512,55617339985305522233745444),(1513,1121527164602982497),(1514,572019281391902771),(1515,37480832969667857997201445),(1516,222852783928990245327164710916),(1517,25995041347460474903633926),(1518,55531914567716),(1519,1035925232349929606),(1520,8449437547608159789189),(1521,7969961830873688367239),(1522,1040432681274720391),(1523,8560320698774942154901),(1524,59380540940324),(1525,6789217066326523355284),(1526,1126026915805282482),(1527,990910679573217413),(1528,1139527816062607517),(1529,131949918609449),(1530,37783101318059662709833774),(1531,28715308972093318854197292),(1532,1067452079008948356),(1533,9335178530960543547549),(1534,972895731106570390),(1535,1040450275608510599),(1536,972894631594926228),(1537,9408879927867479834831),(1538,131398552535110),(1539,34087612186641),(1540,69827176546359),(1541,999917878962176135),(1542,999917878962151559),(1543,1121518367436087431),(1544,1040453574143393927),(1545,9335137996365948010660),(1546,972895731106242695),(1547,69822679785494),(1548,9408970018003512787175),(1549,999917328870793351),(1550,990910679572709523),(1551,138554573168781),(1552,62129655373872),(1553,8523276336),(1554,77077212323189069018562710),(1555,124801818337348),(1556,7584202769),(1557,1135039063399170237),(1558,999917328870719671),(1559,1121523315305283753),(1560,62129789599785),(1561,76473745600622576568541353),(1562,72845344589573134576918664),(1563,6510067741),(1564,69521425955105635693084806),(1565,8707908164913420738729),(1566,1787975784867209222),(1567,1013430327178879126),(1568,1787985681679794180),(1569,1148518522240155798),(1570,126457864577158),(1571,13503584177088541343783),(1572,126457663250599),(1573,4649079440771954163756),(1574,222108932562976),(1575,8523224525002509721750),(1576,37480131907821365579317276),(1577,70126220505421030774784055),(1578,1139548160517439581),(1579,68727060865109),(1580,98967322140813),(1581,10256777048639016419346),(1582,1031424932129874068),(1583,70126147164367078200475797),(1584,9408924944619749482641),(1585,255032272667680624427061526532),(1586,572010484829126688),(1588,16711950448),(1589,1837528577726980174),(1590,9408924972660920205478),(1591,38386715538020300621275180),(1592,71335183677961894102401192),(1593,68727060734029),(1594,18112820773423618009964136053772451846),(1595,1040457421293019305),(1596,563012082607079492),(1597,563017031214538822),(1598,1842018980395655174),(1599,68725986992196),(1601,1148541614467752086),(1602,309521885564075998830773026822),(1603,616566683636723465278641782950),(1604,76775977064526833899610262),(1606,16617114660564635238629881849370001412),(1607,68725651120165),(1608,131957436235919),(1609,563000534513369133),(1610,9408915964910768808070),(1611,14832099453),(1612,828762948495523990),(1613,3959857172),(1614,950360688592978068),(1617,6509953041),(1618,7584096273),(1619,59928753053766),(1620,62129789739056),(1621,631424986754742959875395158166),(1622,77077581330115492394115222),(1623,68727060865092),(1624,1130525566757953686),(1625,572025879535558743),(1626,563003285574426644),(1627,37782363340203724858834988),(1628,382835107867820037),(1629,125352714969173),(1630,1148536114761842854),(1632,508963389520404559),(1633,563009332754030613),(1634,1148554810352263394),(1635,1121523865061089449),(1636,454892702778163205),(1638,8191322743263783526545),(1639,1076479072627450006),(1640,88255274563521079140515880),(1641,1139534415213011092),(1642,972894631594336349),(1643,824258248953725061),(1644,7342632904285098229892),(1645,1126026365982359730),(1646,9408961000904961892502),(1647,1130507972356915350),(1648,8191286718314249896081),(1650,56825896815999337094086801),(1651,60480052568151),(1652,66498779058364432614293574),(1654,563012082606710829),(1655,4649011904371877331020),(1656,62129185644621),(1658,47832447107091),(1659,463924642387099655),(1660,824256600089084054),(1661,855785096552431751),(1662,14315123789751604518916),(1663,1148549311787319474),(1664,8080633258976881049740),(1665,563012082607071317),(1666,563009333156831302),(1667,9408852905719624155286),(1668,62127776063527),(1669,572019281391935567),(1670,1139534415213011140),(1671,85770296336469),(1672,999917878961578119),(1673,8302021240249378291847),(1674,67625804152854),(1676,38386900045993434027507756),(1677,123709689569425),(1679,53332622811168),(1680,309514329703929954547395837996),(1681,1121522215793647785),(1682,119311306784854),(1685,56631425810439),(1686,136903760986196),(1687,71939646596753318401589398),(1688,1071983720276615337),(1689,50583374045252),(1690,30225101070441715888963590),(1691,17531416839961858464342022),(1692,4706083584322330994628697534021797),(1693,463901001746030614),(1694,999917878961954963),(1695,14905541230838709436460),(1696,8560118009301034123397),(1697,990910679572848773),(1699,30225285519868054475153412),(1700,55528894382125),(1701,62129789739049),(1702,8560329705974398263431),(1703,1918587497101152796676),(1704,1783478785128718412),(1705,2400521),(1706,9408965508355497320620),(1707,72846340961463739788607638),(1708,16980582496),(1709,8117526774614708363397),(1710,4612194980716322660393),(1711,117661570228361),(1712,81917307691044),(1713,1148550411634647206),(1714,68727060865075),(1715,463904850171043881),(1716,572025879736934462),(1717,53330877685777),(1718,60480052453427),(1719,463901001410486280),(1720,16980582526),(1721,563012083211083824),(1722,60480052314163),(1723,563012082741321764),(1724,8818399452329718177942),(1725,9187491977934352736390),(1726,1139534415213011077),(1727,67103352950426848959185046),(1728,67627347927127),(1729,1121514519011033236),(1730,7315234848),(1731,572013783363805225),(1732,5132024103121443089840328007811204),(1733,10773132750418941878293),(1734,8301967182756507205777),(1735,572019281996030000),(1736,572013783833829438),(1737,68727060791341),(1738,463926292661051433),(1739,77077581330138582339649705),(1740,68726725238869),(1741,8191322751510926254246),(1742,1004372540053184550),(1744,11073396786),(1745,34156250045217882449068076),(1746,8523849836),(1747,572025879736934455),(1748,60480052510807),(1749,9408884439714383716527),(1750,56631157776435),(1751,8449613206687674122437),(1752,126457663250575),(1753,55531042127892),(1754,88255311515560969450618884),(1755,3959857188),(1756,572024229798355023),(1757,68726255476821),(1758,69825901322327),(1759,2140043011473245519876),(1760,8080646798916378140820),(1761,8892267488468502978696),(1763,29140346839060),(1764,8523726907),(1765,1842033274382549031),(1766,855785096552529959),(1767,314466089824155459604892164128),(1768,1765463832702189584),(1769,8389492795),(1770,490947889351532594),(1771,8523364137141049639081),(1772,855784546662424726),(1774,563012082741321813),(1775,7583809581),(1776,508967236401504301),(1777,62129789599789),(1778,8523276320),(1779,118207634522244),(1780,436895898468458528),(1781,30829748429675369062522886),(1782,1564704),(1783,563017031214809165),(1784,1013431976379195575),(1785,222109872152620),(1786,4685909896117984157740),(1787,572019281995808830),(1788,71335183677961894102442152),(1789,116561924366483),(1790,8523368657785120546951),(1791,5050894465310856537539593092128865),(1792,67627347927078),(1793,572019281996005414),(1794,38387896242240906133602348),(1795,463922444504588329),(1796,68725986926624),(1797,240189082819664412155060797484),(1798,27203708975712865108738092),(1799,6936818032816577216652),(1800,1783460090746355756),(1801,279253417023840293),(1802,9408924972111030304974),(1803,116561924366473),(1804,7748456756011550802067),(1805,55529028624425),(1806,53330475032593),(1807,8191322758105713942663),(1808,623997044287548752973023338705),(1809,62128782958640),(1810,43985162919943),(1811,8191178622027588354190),(1812,136901614297140),(1813,16980516984),(1814,17114603644),(1815,1085497268072390820),(1816,52232909922372),(1817,1040432681274671254),(1818,69521425837986203972141206),(1819,68725651382341),(1820,572025878461669447),(1821,37480242601799905253621788),(1822,29140413947945),(1823,14647165200672978731078),(1824,8389361755),(1825,8191322751510859112615),(1826,46732935602205),(1827,8389353557),(1828,1040432131183337622),(1829,508960088904769543),(1830,55531041890345),(1831,1148555358832615535),(1832,68725181407261),(1833,1139511872942481555),(1834,572024229395554372),(1835,12027736550504988786756),(1837,9664012320),(1838,8781695141208057848015),(1839,8191340761509778399382),(1840,495452589698506793),(1841,10469777441),(1842,62129655382033),(1843,222105241460768),(1844,69825498677327),(1845,1040457422433755271),(1846,55528894341140),(1847,8523368657784918950023),(1848,8456732768),(1849,968375087236694163),(1850,8449599695888791535749),(1851,4685981961960171225126),(1852,32946549349754468999479328),(1854,224857711657009),(1855,26391030702085),(1856,16980516960),(1857,1121518367771648213),(1858,116562259910788),(1859,123709890928846),(1860,572010482681323537),(1861,1144046262788145343),(1862,1022421581367271574),(1863,62129655373895),(1864,14228693133),(1865,70126220793698691430146184),(1866,34155475182879897056297004),(1867,13429788191944442880044),(1868,29140078370836),(1869,15053115172981817532478),(1870,178674867822636),(1871,490917101146767368),(1872,563012079385419817),(1873,47833319546887),(1874,51131451678741),(1875,7305658333200229924999),(1877,360325356336767013),(1878,243207025671061508),(1879,83021651173429),(1880,382836208453361669),(1881,15905841277),(1883,454892702509727750),(1884,1139532216391082190),(1885,139103053717710),(1886,131399223615536),(1887,131399223615529),(1888,1139529467276009619),(1890,70126147164368727669645445),(1892,55617339886205989802024980),(1893,16106463264),(1895,72542338402938074335354900),(1897,222109872562208),(1898,8560329707623531487365),(1900,3025504733163744821267),(1901,27203708975707366946603028),(1902,1031444175731146949),(1903,125358352932996),(1906,1022438075987558469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751003 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7242d78e8b05dd 0x2cc058845b001e 0x16c4036807f0446 0x159c14a8055005e) (w 0x154c3594313856a 0xc542f98302862b 0x167431382ef121e 0x1234247865f052a)) (q (w 0x88c05983130a46 0xbc036807f00aa 0x23bc52381dc862f 0x21421080948637) (w 0xcfc18d87d4867f 0xb0413e80270042 0x3c18a81970be6 0x67c0e281c9121e))) (q (q (w 0x123432f83170b5e 0x88c0598523091e 0x16c42da806d00fe 0x159c14a8055005e) (w 0x16cc3788313056a 0xbba013c02f0b62 0x3c0e485af0da6 0x2cc058853308b6)) (q (w 0x154036807f0446 0x9c15a8567052a 0x123436d849e856b 0x88c0598027056a) (w 0x16cc036807f00aa 0x1b441774027805e 0x39444da402f8cd2 0x1b63da878280ab)))) (q (q (q (w 0x82203fcedd0b01 0x201c6d581891142 0x2fe45e142238b6a 0x153c36a42b59536) (w 0x1440e488948627 0xc5415a82fc862b 0x396c3ea42b5804e 0x1b3404a815702b6)) (q (w 0x16cc5cb86cb1bf2 0xf34013856705fa 0xad444a83d707aa 0x14402383bb0392) (w 0x37a026c00f009a 0x199c52f846309fe 0xc5676e8222856b 0xa6c2c181891b2d))) (q (q (w 0x159c111802f07aa 0xc542248d310b6a 0x7241cb8051009a 0x2f0a026c00f0776) (w 0x2512111c3db07ae 0x25218ac7e511de 0xc563ea83151556 0x220218bc35d11a9)) (q (w 0x8c431a83ed0942 0xf241a686c10d7e 0xcfe47186770d32 0x1c921edc29b1181) (w 0xd3c34f822f0786 0x116e5818ac906a6 0x1b1a238c65311e1 0x238c34c8a210792))))) (q (q (q (q (w 0x19dc34d84a10cee 0x12d6531886307da 0x3a25cc5b3144d 0xb0c0cb82bd0532) (w 0x155632c829089cf 0x155e5288c471115 0x347c2a48d210a95 0xb3c3cc82d08ab3)) (q (w 0x193c60286d48b03 0x1044448459b8cea 0x24e41ad88848b3b 0x27f43ad83c50e06) (w 0x83c34c435b8c1a 0x1634166459f869a 0xd6c237828d0f72 0x218c42181210a2a))) (q (q (w 0xd6a090c1af0702 0x1aec1858857086e 0xe040d78121066e 0x177c1b083a48243) (w 0xd6e3be83f107ca 0xf1449c83c3194d 0xf9471286fc88df 0x10dc21c872506b6)) (q (w 0x1ed4504847908e6 0x1d6c1f787571a32 0x16362da8ed486b7 0x4322dac5271be1) (w 0x5a46c6410d853e 0x184606e8a60853f 0x309231ac4431a25 0x3643a646898a72)))) (q (q (q (w 0xc61c880308d4f 0x28d2121c65d0485 0x159c64346a982ca 0x1aee1ea8b008d63) (w 0x29fa368c35d112d 0x7443d346d38662 0xd5422887288e0f 0x307c11383268e53)) (q (w 0x1e562e687368e9b 0x19342d4823f1015 0x250411f85a88f33 0x63455f47a78cba) (w 0x28da3dcc5670b1e 0x128434d47ed8406 0x103c6f447f98cf2 0x1f42f783dc8ff7))) (q (q (w 0x4dc10e80328bdf 0xf361e783cd064e 0x26da1e7c20d0ae9 0x149460547ff8cee) (w 0x201e0698c1c9003 0x65c0c68e850f31 0x16c439b8e2f0ace 0x202e17b8c2e8f33)) (q (w 0x38e242cc42916c1 0x474471487d87ce 0xf941f18a08910b 0x1036206820887cb) (w 0x1032449c0fb05dd 0x2fea206c6650536 0x8ec2cc4897863a 0x180454848a18466)))))) (q (q (q (q (q (w 0x255e1cc824a927b 0x12ea437c1a910dd 0x1fda275c10909d6 0x2e0c10a47f7837e) (w 0x26060ba84f0842b 0xc9a4dbc2f30ce5 0x2f0c2c18e910312 0x2392510c5670e9a)) (q (w 0x116422a8433086a 0x289e1f483a888ab 0x2c2251ac29505d5 0x17746d24a378a02) (w 0x28ee2888b929473 0x1652524cdcb0f7d 0x11aa526c605034a 0x9e459e4a5f86da))) (q (q (w 0x29fe65b869694c3 0x14161da83b90a09 0x2432548c4d10ef9 0x195c5584aab82be) (w 0x2c061998c36957f 0x31da036c3ef00d9 0x152259eccdd08fe 0x36146d24b518a16)) (q (w 0x269603b89a496c3 0x1b525c9c04311d1 0x2e8c36a4ba199be 0x249a5d1c65f085e) (w 0x1b52493c2091282 0x1bca2d2c48f0b4a 0x3af436a4bf98d0a 0x2e660b08b98980b)))) (q (q (q (w 0x153260ec79b0765 0x8c42cc445b88b6 0x307e4508351045a 0x165c2ff819f1741) (w 0xf0c34b4ba18b26 0x1c021e1c4d10a8e 0x175c12f46978662 0x36cc1bc870a84bf)) (q (w 0x2ce4169470b92d6 0x2ce619981a915a6 0x36c247fc0c111fd 0x11c435f4c2587fe) (w 0x2ef2238c3330352 0xc1a5dec5670b62 0xc1e33f828d066e 0xb0a19bc5550b95))) (q (q (w 0x38422aaca2b18be 0x1c6406788430662 0x640c087450e82 0x13be27789b28b97) (w 0x31ba33fce130249 0xf7238cc86b1a16 0x18fa1eec4270bd6 0x3a3a2c3a5141a)) (q (w 0xca43eb49b39cde 0x21fe06c887e8653 0x12e2322c6451bf1 0x5bc6b044b98c32) (w 0x13ae29084ea941b 0x208211ec4810479 0x1b52623c01f06ca 0x14d46164a7994f2))))) (q (q (q (q (w 0x11402182ec98bf 0x17f610185fc98cf 0x31be6d282130559 0x2c9417a840d0fed) (w 0x1faa206c5670b66 0x2c9669687f79966 0x16cc5df85ff0fed 0x12c23fbc567198a)) (q (w 0x160c38b887b12ee 0x14bc1dd44b18ace 0x12c42f485e7199a 0xe544dd87cb02ca) (w 0x186c3ea87d30fba 0x2f402a844b0c8a 0x1fdc3eb84cd1342 0x9c2ff8cc5164a))) (q (q (w 0x16cc2b38bbf081a 0x2f415644b18fd2 0x1f6c03f843f08ca 0x1f5c25384bd099a) (w 0x159c2c1816f004e 0x186c3f484b10c86 0x12c62d98567177e 0xb541b883d91785)) (q (w 0xb562d985671d8a 0x19162b389a9001e 0x1f942b38ebf177d 0x1c5e2d987d50962) (w 0x352c3ea47f79a46 0x2efc2ff87e510f7 0x28e051872a964b 0x225238bc5670e2e)))) (q (q (q (w 0x17ec638472b8ce2 0x1b3c057848e9903 0x18a41da862d005e 0xa742228b810cd2) (w 0x124c1ca8ad7001e 0x16cc2b38bbf0e2e 0xba2017c7f70962 0x199c23d80af8ce2)) (q (w 0x159c6d589271192 0xde418a46cf8b66 0x1b3c316824b049e 0xec411187f7177e) (w 0x159c2d9853d076a 0x8c5e185f50962 0xbc1b78a9b031e 0x12ac65187ca862b))) (q (q (w 0xbc1b78a9b031e 0x1ff44dd87d08e2f 0xdbc54d818f0e2e 0x2ba38bc02f0962) (w 0x1c5c04d80950276 0x249c4648a550cce 0xe642d5824b038a 0x17d40c78023062a)) (q (w 0xdbc1d88bc31536 0x16cc2b383b50446 0x243fb84b10a7a 0x110c2d240af805e) (w 0x1a2c09d84990e56 0x18b41a385310136 0x14f420183b10776 0x4ee2d98567177e))))))) (q (q (q (q (q (q (w 0x252111c3f70855 0x159c5df82230276 0x2c9209dc53d0b66 0x241457e80251576) (w 0x12c42d98567015e 0xbe01780090016 0x1db2057cdab124d 0x348c63b80a3167a)) (q (w 0x16cc2b382f5037e 0xc565d7876c8447 0x1a845f6847b1c65 0x2bf42c1897f0763) (w 0x14f45098499072a 0x88c0138d890016 0x11ee2b385b3005e 0x11ec5e185f30761))) (q (q (w 0x92c1da84011c86 0x284c24c83150b56 0x16cc2b38bbf0a7a 0x398a18ac223005e) (w 0x12ac1a9815b14ca 0x8c52a813b8276 0x2f0c54d85f318b2 0xbc11180271b12)) (q (w 0x4ea1d8c5670b66 0x94015897f04fa 0x362422283b115fa 0xed46678401091e) (w 0x16ac12581c505be 0x9c111802f177e 0x16cc2b38395062a 0xb64338894a8277)))) (q (q (q (w 0x31c42f883bb0162 0x4ec1c889f90406 0xbc2d98567177e 0x1b5c18a80270446) (w 0x333a09dc02f0166 0x4ec3f2427d85be 0x3b14007413b8fb2 0x31c435086ab1352)) (q (w 0x10f4018862d0406 0x9c1118493072a 0x1f72018c5670b66 0x9c01782d983a6) (w 0xc5436b8030862b 0x16cc2b38bbf0276 0xbc37187d9005e 0x11145f6402f8fb2))) (q (q (w 0x159c1ca8afd053a 0x103469140318b66 0xc562988e5e8277 0x6641da800912ad) (w 0x2f0c54d89050442 0x1f7a1d8c5b30ace 0x36943f5440d892a 0x11ee5e185cd0fd2)) (q (w 0x120e333848305dd 0x36ac49388c91396 0x159c6ac847b0d6a 0x2f0c54d82210b66) (w 0x1b2c16f848c88f7 0x169c2d586cf1426 0x284a255c5670b66 0x12ac125840d04fa))))) (q (q (q (q (w 0x88423d85ab0b4e 0x16cc2b38bc31536 0x2c461f86ee84fb 0xdbe1b783ba88f7) (w 0x31c41028d590d21 0xdcc22283d50cd2 0x11ec76e836f001e 0x9c1ca8a1305ae)) (q (w 0x2e5c2d480f904fa 0x159c2d985a70722 0x1b144fc447b881a 0x31c40188203151e) (w 0x9c2d985670b06 0xf544a583ba8063 0x11ec2068ccf0062 0x1f64017827d01f2))) (q (q (w 0x19a405c81588063 0xb6c20084030c8a 0x18b42578bcd05ae 0x80c10289f90d62) (w 0x159c3728c810173 0x9f601385b31426 0xb6e41481d30ddd 0x31c213ec3d504f9)) (q (w 0xb6c372827d0172 0x9c2d98a130ace 0x9f632986988173 0x278a05cc9c70171) (w 0x284c05c82df0b8a 0x112405783b08173 0x159c48282d5076e 0x8840cc800b0b66)))) (q (q (q (w 0x2be54d80271786 0x6660e986e51051 0x1914224800b0c51 0x320410286910cd2) (w 0xb5c1cc83b50772 0x16a42d38b970392 0x284c0cc80af0172 0x2be01385b30ace)) (q (w 0xb8c170855d02ad 0x112434886690173 0xdcc640800b040a 0xed41dc83ff07f6) (w 0x9c24b8d7b0762 0x16cc2d481c90b4e 0x66605786ef0ace 0x12bc22480b917d9))) (q (q (w 0x320431482050016 0xed41dc84010806 0x159c2d5824b038a 0x2e624b80270b66) (w 0x80c63883d51901 0x159c1d880b913f2 0x6643ef80270b66 0xbc01889c7015e)) (q (w 0x9c01882d90fb2 0x1ba43ef40318fb2 0xbe0178031015f 0x1f64017813b0445) (w 0x1f0423f80a2805f 0x1b3417380318cca 0x331c0df82f5195a 0xc417640a38b76)))))) (q (q (q (q (q (w 0x331c0df82f505ce 0x6fc6cd40318b76 0x9344fc8e8b0802 0x2e617a80a30062) (w 0x17e209dc2d90ddd 0x22ac15d845f042e 0x66624c86ef0276 0x8409883af0fd5)) (q (w 0x3bc0a18e93001e 0xbd43328c4f01ea 0x154c2ae80310482 0x16ec37287e9198e) (w 0x16ec66384970fb6 0xbd41208199040b 0x197474583b5198e 0x9344fc87c10cca))) (q (q (w 0x16ec01780a30062 0x2e4c0fb40b98172 0x313c0df80b91a82 0x9344fc87c10cca) (w 0xbd42dd80a30062 0x25e4102813a8147 0x3a4c1818cd90042 0x331c018847f01de)) (q (w 0x23a205cc5bb05ea 0x6fc17a80b91a82 0x21cc1a380510b76 0x28c46185a91a5e) (w 0x16ec17a81bf0062 0x2de43d7800e8147 0x28e05187d88173 0x394c1918861001d)))) (q (q (q (w 0x2d1c769413b85ee 0x81653687d68333 0x66c6a184bd1271 0xa5417985cf12c2) (w 0x236210bc6df0fd6 0xbcc14a821717ca 0x85e3ec80a3005e 0x1f5c110ca6d0fa9)) (q (w 0x88210bc0a3042e 0x5bc43442218146 0x88e3eb87db12c2 0x88411180bd0e11) (w 0x1f843ec82170fb6 0x136c5d44217805e 0x5bc4b042218fc2 0xd743848a0f017a))) (q (q (w 0x1f6c3f087d5040a 0x28c0178217092e 0x9f415442058fb2 0x88e37287e8842f) (w 0x5dc31b4205840a 0x92c25e899e8497 0x42c5f2800e8497 0xbcc5b5896712ea)) (q (w 0x8143f2424d852a 0x9f61a28a18840b 0x1bba15dcad71365 0xa7450842d5969a) (w 0x1fa216bcad70576 0x1f843ee8a6d03a6 0xbcc3eb87e5005e 0xb6605187d50fb2))))) (q (q (q (q (w 0x360a16dc5011695 0x393405e87db172a 0x360c1ae87da85bf 0x23dc3f042e186aa) (w 0x1f5c05187d5005e 0xb8e32b87d905e6 0x15da170c2e10fc1 0x2f40bb82e105c6)) (q (w 0x28c3ea802f0fc2 0x1f6417987d705b2 0xbc3ea87e111b6 0x1f6417987d70146) (w 0xb8607c8bfc85b3 0x234a171c0a30fa9 0xaee15d800f0392 0x25c2179cd030fc1))) (q (q (w 0x2f446c87db06ba 0x93447d8a310fa6 0xe6614a87e101f2 0x3ae216fc2df0aa1) (w 0x1f6c21e8bef17fa 0xb8c53687e905be 0xbc3f083990fae 0x3e44a587e505b2)) (q (w 0x111416b42df8fb2 0x12f436842bb8576 0xb7c15d42d78796 0xb643ec80f90ce6) (w 0x1d9c16b88ee8577 0x99c2a881df017a 0xbcc3f487d702ee 0x38cc10182bb1a5a)))) (q (q (q (w 0xbc1cc87e101f2 0x11b416c87e50fb2 0x7a43ee42bb85c6 0x29b43f441e98fb6) (w 0xbc05182bb03d2 0x7a601787e10fca 0x1f846ae80b30fd1 0x1f9415d81e90896)) (q (w 0x28e05187d5005e 0x398a0f4c9070fd5 0x1f5c3ee81e9049a 0x93617987e883d3) (w 0x1fcc16bc4171555 0xb8e3e687d285bf 0x9f43ed8b6d05be 0x1fa436b824d052a))) (q (q (w 0x28c3eb81e90dae 0x1f6401782d90576 0x173c48840a38fca 0x81405187de83d3) (w 0xc456c8bc88147 0x81605780a28063 0x2c1a126c967026d 0x36c5f582030c3a)) (q (w 0xaee2fe864c84fb 0xb664c7837b06b5 0x16b216fc8bf17dd 0x3a1ccc61b0722) (w 0x2efc1ca86471a82 0x39cc10280a30b6e 0x8121d7c7d905ea 0xeba1d8c6771252)))))))) (q (q (q (q (q (q (q (w 0x239a1d7cdd70cca 0x1f543ed89d50496 0x16dc01787e11a5a 0xec63ee83b10146) (w 0x1b742db80311911 0x1f640df82f50146 0x1f6417a81bf075e 0x240405140318762)) (q (w 0x222018c031075f 0x724071800f0022 0x162c6ff85ad1d1a 0x1f4c4d6846d0c62) (w 0x17fc5df88630656 0x14445aa87d91966 0x16dc1028031075e 0x1a7435b40898146))) (q (q (w 0x2fbc16f84bd07be 0x2243b28671001e 0x17fc5df86650cc6 0x32cc51d832b065e) (w 0x1f843e989ad10c6 0x16dc318802f0b16 0x14445aa87d90146 0xebc33b82050062)) (q (w 0xebc10286771256 0xbe05186dd0fd6 0x1fa2018c2671ae5 0x192a044c365196a) (w 0x1ee42c78c33004a 0xb02051c5b30ace 0x118a102c29901aa 0x34e21d7c43d0926)))) (q (q (q (w 0x80c0dd8af304de 0xed660c86d48763 0x297a1dbc2df1675 0xed21ffc3bb117e) (w 0x4d21dac6230a72 0x13fc03e81370272 0x4d60428abc80fb 0x2fac15e86651529)) (q (w 0x172a09cc2f701b6 0x98c1a5825b02fa 0x1c6c40180ce8803 0x175434f44038ea2) (w 0x100a224c4d1081b 0x1df41d98c4d02be 0x64287850b0892 0x100e14382a9054e))) (q (q (w 0x1d2224c4c10a8d 0x4140078065079a 0x1d34193812f118e 0xeea03ac4ff00f2) (w 0xd341958075076a 0x57c7318401014e 0x32943e5868f02b6 0x16ec0e8858b0806)) (q (w 0xa9c3ed86310d26 0xaa405e82a311c2 0x1d601787eb050e 0x1f343e989670271) (w 0x1d209cc58f0fc2 0x12f477240758d6a 0x1f4c06d869f18f2 0x1f842b085cf0f9a))))) (q (q (q (q (w 0xed62dd8bd3172e 0x1a7c3f085cd1875 0x2fac3e984d50f9a 0xed4312813908c2) (w 0x1f5c17b880b0b76 0xba03ac7db00ea 0x155209cc7eb1382 0x1d409c43b5831a)) (q (w 0x16ec4ea87dd00eb 0x1f6c61784970fbe 0x398c63287ea8273 0x4e43f484df0dae) (w 0x27543ee8631082e 0x30bc24b87df0b76 0x1f4a1e6c7db0ad6 0x1fa42888b5504fa))) (q (q (w 0x1f9436e86e30fd6 0x27543ee856b079a 0x30bc24b87df0b76 0x1ab4615427d8fb6) (w 0xed41b585830c86 0x159c5e9858f031a 0x1f7c2dd827d0fc2 0x9f63ed8c2f092e)) (q (w 0x1faa0bec22d02f9 0xf3647083b59382 0x9f40e987e90272 0x30bc3ee84970fbe) (w 0x1f6c2dd802f13aa 0x9f61e6802e8273 0x3c29788bd100d 0x2ffc1cc82df1596)))) (q (q (q (w 0x2484485819f0fa6 0x10f436e87eb0cee 0xbc13e87dd1a5a 0xbdc3eb87db0b76) (w 0x26ba13ec9010c62 0xe0c1e6c2db1d82 0xccc3ee843d17fe 0x34b436b87eb005e)) (q (w 0x2b2a0e9c7db03a6 0x1f4c16f84038a6e 0xb7e3ed843d1806 0x163423dcba90fc1) (w 0x1bbc16f84d50806 0x14f43ed87dd1a5a 0x9f43f281d30fd2 0x74c3f4807505ee))) (q (q (w 0x1d617b827d0fca 0xd347528401054d 0x162c4718287069e 0x74e3eb83330f86) (w 0x9f660084e90775 0x1f7421e89e91696 0x1fac3e180bd03a6 0x1b9436f87e50fd2)) (q (w 0x1d43ef84970dd2 0xbc17b87db0fae 0x64381407583a2 0xaa46a481fb01ce) (w 0x237c1688cf5054e 0x1d409c41d3850e 0x40e3ee810300eb 0xaac09cc03d17b5)))))) (q (q (q (q (q (w 0xa1c1998c171242 0xb7e17987e48557 0x133447187eb0dba 0x28c40584950fbe) (w 0xbce03a81030896 0x229c09d8e63126d 0x1b8c3f287f50f96 0x12543ef82f30fd2)) (q (w 0x2f72200c1031016 0x35342b08a2b02de 0x133c3e983230276 0x1f8417987e90802) (w 0xbdc24a80a30fbe 0x1d422585bb1016 0x10c73740a38206 0x6740f881f30ce2))) (q (q (w 0x1acc18e8325048a 0x198c2b085730b9a 0x7046a685ad0cba 0x15ac2dd8009072e) (w 0xccc2c884868277 0x19c41d88066833b 0xbc2d08245033a 0x19e0dd86630b76)) (q (w 0x16ec03389130b59 0x1fac19989d10376 0x197435986d7063a 0x173420b84bd005e) (w 0x6ec48985aa80cf 0x19d4604419d863a 0xd7425e819d0d66 0x19c5df85ff082e)))) (q (q (q (w 0x16ec2e686d70fd6 0xd7409d856b005e 0x13343f484cf0fa6 0x40c0518075097a) (w 0x17fc6138bbe80cf 0xd7403384170c76 0xeea033c0750b76 0x368442d413b855e)) (q (w 0xc7431382af0776 0x2bb4359419d8ace 0x6ec09d83330be2 0x4ee143819d0c5a) (w 0x4ec1c8893f13c5 0x1f9403387e117a6 0x1f4c36b87eb0dc6 0x16ec26684cf0fd2))) (q (q (w 0x28c3eb810300ea 0x2882033c4bd005e 0xbc19986e509a6 0x1f8209dc5bb0dd2) (w 0x1f0c05e813b1416 0x1d422586e90fca 0xbc33b87d7097a 0x1b943f489b50fa6)) (q (w 0xa1c03a80670fbe 0x2e3401780a30fae 0xb32033c0670fbe 0x4e614382cf0272) (w 0x17342e78bc10fc1 0xa1c153816f0d3e 0x238c3f586dd0fca 0x1f5c03385bb005e))))) (q (q (q (q (w 0x5bc155413b8146 0x16ec017885b033b 0x1d405187d708da 0x1b5c3f581030ace) (w 0x1d2122c13b0fd2 0x40c3eb846d033a 0x67601786d70fd6 0x2574104841f0b51)) (q (w 0x81c49f80cc85e7 0x37ec007802505e6 0x1fac122819d1536 0x159c735878b0dae) (w 0x1d4081844b0b76 0x1fa401780a30fae 0x1b5c3f4419d8276 0x25aa179c13b048b))) (q (q (w 0x67c5ae42f7882e 0x142460b892101c6 0x105c17b83790a8e 0x6743f082f30fd6) (w 0x28c3eb80750c62 0x1b943ef8067005e 0x16ec081813b0fd2 0x1d637187e480cf)) (q (w 0x19e09d87e900ce 0x1faa051c15b0965 0xbc36f81039846 0x1f7c03387d504ce) (w 0x1f9209dc7df18d2 0xcc44a8419d98ae 0x11445c42f38666 0xbde0bb86d0808b)))) (q (q (q (w 0x2f4c2ff806710f5 0x10fc6e043b18276 0x23d45c481e88803 0x173c4cc441f8b9e) (w 0x4ec1d884ab8fc2 0x1a7a1d8c0670faa 0x1b741da44af899a 0xed63f2802f0276)) (q (w 0x1f4a258c6dd0fd5 0xed43ee44d39216 0xccc33f43b58762 0xbc19984b089bf) (w 0x154e0fd82ce8aa3 0x4ea1d8c3b10fc9 0xaec511458d964e 0x108c5fe8c1503c6))) (q (q (w 0x10041dd861b0732 0x1f4c3e580db1802 0x1fac33b890b1c3a 0x1f6c36e8673087a) (w 0xb143ea858d1a5a 0x4ec349802f00ce 0x15442db83b508da 0x1f520f1c56b0762)) (q (w 0x15440f187d70cfe 0x78e01780670762 0x19dc3f08a7117a5 0x78c1d885510276) (w 0x1fac25c87e08277 0x4ee1d881e30276 0x10fc5f682b10d65 0x1faa0f1c68709da))))))) (q (q (q (q (q (q (w 0x1f5401786d70e76 0x1d409d87e900ce 0x552017c13b0fd2 0x3392033c0830692) (w 0x4140338a9312ce 0x1dc54940d181a2 0x327209dc067025a 0xac655b80dd1a86)) (q (w 0x263409780710859 0xec633e88908577 0x30241dac3ed1121 0x12e63038bf4885b) (w 0xaa22a8c91f0d31 0xa1c6f288e3023a 0x23d466182a88b1b 0x2a041aa8ae48b1f))) (q (q (w 0x168627b88068b23 0x163e2e78d650b1d 0x169e22280f10911 0x1a5a2d9c1a911f1) (w 0x29845c545b7865a 0x171676e84628b77 0x172e2e785d50f21 0x1f5a2fac7110919)) (q (w 0x14e467045f994ee 0x2440238c448bfb 0x186e6128077133a 0xeea313cb611be5) (w 0x1c4578836d1a02 0x21e2314c165117e 0x1d743eb462d8666 0x191606d87d68c6f)))) (q (q (q (w 0x191e2f28edd0e6d 0x5e2325c4c116a1 0x25f43eb46918a1e 0x1a7632f81ec8d2f) (w 0x1a861dc852d1721 0x3b6a14cc2990fad 0xd3c1a9822f1012 0x1ac626085488d57)) (q (w 0x242362c6590aa1 0x1f5a0aac1550482 0x2d0c4c646cb92ea 0x93214fc29f02a6) (w 0x2b3431f40db81b6 0x84c521424d8c12 0x1a6410687688d9f 0x1f5a384cd8506a6))) (q (q (w 0x6443eb431f863e 0x6160c287d68323 0x1f5a15fc2bf0fad 0x217c3eb471190ba) (w 0xaf615e87d68e2f 0x1f5a160c2c10fad 0x221c3eb42c38586 0x35e06b87d68e37)) (q (w 0x1f5a06ac0d50fad 0x3743eb42b7856e 0xae615c87d681bb 0x1f5a0c5c18b0fad) (w 0xa543eb42f185e2 0xa5e14b87d6852b 0x1f5a18cc3190fad 0x64c3eb418d831a))))) (q (q (q (q (w 0x65e0cb87d68327 0x1f5a17ec2a305f9 0xc843eb43238646 0x1cae4ad87d68643) (w 0x1f5a150c2a10fad 0x24c43eb473791f6 0x1d764b387d68ea3 0x2da3b4c9610fad)) (q (w 0x287c3eb40b78546 0x1e2e4bc87d68edb 0x1f5a3d7c9bd0fad 0x28f43eb47b9921e) (w 0x1f4651587d68f83 0x1f5a3f9ca2d0fad 0x2a643eb47f7956a 0x1eee3dd87d68ffb))) (q (q (w 0x1f5a403cb090fad 0x2b1c3eb480b95a2 0xa0614087d690bb 0x1f5a42fcb6d0fad) (w 0x29643eb486191b2 0x21e649287d690d3 0x1f5a43dc95f0fad 0x31743eb488797c2)) (q (w 0x22ae48b87d6914f 0x1f5a45ccc610fad 0x26543eb44a5894a 0x234e6ad87d6917b) (w 0x1f5a46ccdd90fad 0xa8c3b348e1947e 0x228e45187d68ecf 0x1f5a3d1c7a30fad)))) (q (q (q (w 0x2a4c3eb4305860a 0x126e24d87d691f3 0x1f5a085c10b0fad 0x2fc43eb42c98592) (w 0x241672987d691f7 0x1f5a223c4470fad 0xa8c0f541e583ca 0x184630887d683d7)) (q (w 0xc9a45dc2a31175 0x66c3eb43278546 0x22de45b87d68337 0x1f5a15ac2a30569) (w 0x233c3eb40b5816a 0xc4618887d6919f 0x20e2045c08b0fad 0xa8c06f48398546))) (q (q (w 0x139e27387d681bf 0x1f5a2bdc57b0fad 0xa8c3a64027804e 0x1d363cc87d68547) (w 0x1f5a3ccca350fad 0x28dc3eb490796ae 0x244664e87d6921f 0x1f5a489ccd70fad)) (q (w 0x15543eb4917936e 0x81610287d68aab 0x1f5a48fcbbd0fad 0x3443eb41e383c6) (w 0x4ee09d87d681a3 0x1f5a158c2b10fad 0x36c3eb49259566 0xd9c46b8cc881b7)))))) (q (q (q (q (q (w 0x208c017881e86cf 0x1afc1da88628faf 0x32e415643b58cee 0x19ac38348d78196) (w 0x21446e49318c62 0x24fe5fc86d491bb 0x197433182e50b59 0x14cc4c286231186)) (q (w 0x32bc3f242e58722 0xa5c33445338fc2 0x279447c468d8d1a 0xc6416048c38eba) (w 0x10f42e2494b852e 0x1fcc2c245c58922 0x2b4605800e92af 0x149421e8d7d14ba))) (q (q (w 0x1d72056c4911906 0x1c0a033c13b00ce 0x35da09dc1a1096e 0x5bc59a495b82f6) (w 0x2e924aec355040a 0x238c53188630992 0x257c26e88e292bf 0x258655f82cc92bf)) (q (w 0x36921e7c20f079d 0x259e0b881d9041e 0x3b724b8c3650fd1 0x12446868bfd187e) (w 0x6a44b04975887a 0x122c2a7848e92c3 0x153e0b88e9e8917 0x1a644bcc3c90bbd)))) (q (q (q (w 0x2d1c2ac497d8d36 0x26361338d8e92ff 0x1e4a220c4411675 0x265609287938b6e) (w 0x31fa4ccc0cb0272 0x1ca626689a10e52 0x30dc53584130959 0x8ec46f44ad82be)) (q (w 0x173c6a3499f846e 0x1a6c649869f0cf6 0x95c4cf863e935f 0x26ae14c89aa84af) (w 0xb4c01f828f01d5 0x1c840d4896111e2 0xfe19987570d6e 0x36dc6e9817712f1))) (q (q (w 0x29343d546b783fa 0xaa40b881750cae 0x14441f4721855a 0x17a40c9858880a3) (w 0x1a6c3198a06907f 0x275c23949798d3e 0x26ce2878603070e 0x26d63ae81911015)) (q (w 0xb62313c627069d 0xec27842d98cee 0x26f60c882c0936f 0x1c458c49cb863e) (w 0x143435849d19172 0x278e27f8b6693af 0x98c15382130c79 0x1060208d3693cb))))) (q (q (q (q (w 0x27e63928cb71c81 0x98c1a086751489 0x283e10589470bae 0x13ae345844309d5) (w 0x284603880d7026d 0x18ea509c20d0249 0x18d41cd4a198816 0x380231ac49513d6)) (q (w 0x27ae300824d1a12 0x2c7c57383ed1b91 0x2b341168e00943f 0xf8c6f08e22845b) (w 0x274e4e989709443 0xee601783b90c69 0x123a31acc2502ad 0x220a511c44501e6))) (q (q (w 0x2662515c8df007a 0x26664d082871926 0x177c2a3825b1c45 0x1c043ac87b50812) (w 0x1a7c0c0873d0e8e 0x19e433d84a7130e 0x32c2b589290ca2 0x194c64945479342)) (q (w 0x11522a3c9290a8e 0x37cc61b47b5987a 0x28b64ac82c0930f 0x1a7c63f8571094d) (w 0x2e640304571899a 0x1be43c0870d0602 0x2a0451ac0c3187a 0xe9401d85d1153e)))) (q (q (q (w 0x32c1b34a37882e 0xe9401d8a3486cf 0x105c54f8a7d0996 0x193c5d586b2946b) (w 0x193c72a4a3d8cea 0x15e62bc85770bc2 0x10cc22785a30bc1 0x196c25185e0947f)) (q (w 0xa9451f845315f6 0x2e9a152c2131502 0x36d40008015071e 0xecc3b187470eee) (w 0xe3e32a8bdd0866 0xf861d583e1174d 0x1f6a251c3011a15 0xfdc72e465b8ece))) (q (q (w 0x4ee09d875a87ef 0x1b94059811b0fb9 0x291600f80b2947f 0x1e5a526c6e50fcd) (w 0x160444187490662 0x161438005013e 0x85416584391449 0x160606c8628842b)) (q (w 0x3462314c8b315a9 0x28a46f78dc9066a 0x19dc4a386011ad2 0x22ce56187e08f2f) (w 0x1fac3cb87e3004e 0xf9443e8ce894ab 0x176c1978d19131e 0x238c6d284b5097a))))))))) (q (q (q (q (q (q (q (q (w 0x1c3ed858b0c8a 0x19dc01387e115ee 0xb6668c82d88bb7 0x369425a84dd065e) (w 0x162c2ed87d311c6 0x19dc01387e115ee 0x13822edc677023e 0x2bdc3058e050a22)) (q (w 0xe9a43ec67719ce 0x23bc0ef83a9077e 0x1f8445387d504ca 0x238c6d28b6510fa) (w 0x176c3f1838108de 0x298404c43bf8f96 0xeec08380850846 0x59427789e30262))) (q (q (w 0x17fc65987de8263 0x370c1398a170852 0x15c0cf81310eba 0xd6c10981df03b2) (w 0x594322834d065e 0x3812098c677023e 0x4c412e8273943e 0x21f43f088a70faa)) (q (w 0x369408f84bd16ca 0x45432283bf11c6 0x11bc22587e50cee 0x4c62ed87e30702) (w 0x1d841d481d704d9 0x287c635878914a2 0xe041078e050a2e 0x1e043c48e3e83af)))) (q (q (q (w 0x182c28b83ea877f 0x2bdc6f943eb87ca 0x5740eb83bf069a 0x13541f5877d0c4e) (w 0x238c6d2811f16ca 0xe0423781310fa6 0x176c3f186770896 0x1c3ed41318fd2)) (q (w 0x1fa452a813103af 0x4c62368a450fd6 0xbc418288bd0c51 0x8644304305852a) (w 0x66e01382950336 0x1acc5c286490b59 0xe5c22f832b14e6 0xadc0e48dfd1126))) (q (q (w 0xeea10cc29510c2 0x14bc3dc85ed061a 0x1f2c58d8e490606 0x123c53987df1c3a) (w 0x224c1cb84910656 0xa540e480fb1bfa 0xade18287d5087a 0x1fd41dd8b1b0f95)) (q (w 0xd5457884bd09fa 0x2a8450a816f0af2 0x1f4c73182c10416 0x26b408787b90412) (w 0x12443ef810d1c92 0x86400780f31676 0x10f434982950336 0xadc18280270fc2))))) (q (q (q (q (w 0x104c6e7410d8fca 0x398c25e82ff142a 0x243c57882090fa6 0x1ee41608afd0322) (w 0x35f43ef80f91c92 0xadc08688610016 0x1f9414a83050faa 0x19a43518af08017)) (q (w 0x3c3f0856912ba 0x1f8c21e81910116 0x1f4a086c8610582 0x2744d68703130e) (w 0x398c25e894e813b 0xa44878af1012a 0x17404e800f15fa 0x76c12e88ef00b6))) (q (q (w 0x73c5ef824903b2 0x4341818b0d033e 0x25dc3ea816f0016 0x1fac3f286e70fbe) (w 0xb0425281310fba 0xeca04ec29510c2 0x2a8450a8b4702f2 0xcbc12e875b07de)) (q (w 0x398c086c34f06a6 0x228c3ea810f8fa6 0x1ee41158cd30fbe 0x1a4c430809d0646) (w 0x2763f581310fba 0xc8c3dc822b021d 0x3ec0e18cf8821f 0x2bc42be85c68337)))) (q (q (q (w 0x109c2f584fd0c9a 0x94c477862f0776 0x7640ed85350a5e 0x2c34028819f091e) (w 0x5bc3ea80fb087a 0x19d46dc42198336 0x19a42bb83c70bc2 0x1f842b4856317d2)) (q (w 0xc0c545820b0116 0xb040b782190656 0x1a4c14a866b021e 0x2c3f187e5087a) (w 0x1f5466987df0fd6 0x27407d873705e2 0x1f7a005c1310fba 0x14419586e70706))) (q (q (w 0x43e322829517c6 0x104c28482b30a95 0x1443ea848f14d6 0x2a8450a8ded11b2) (w 0x43c24887df1cc6 0x3ec00586450fa6 0xa543f587e5013a 0x2e09887dd087a)) (q (w 0x398c2a5899b0331 0x1f4c24887df082e 0x1f8c1958df6813b 0x2f8c6fe837900a2) (w 0xa544308645013a 0x27466986f0813b 0x1fac335800b0c62 0xb02005c1310fba)))))) (q (q (q (q (q (w 0x764025816f0f46 0x59c293819f02ae 0xa5419580f9161a 0xc8c13382f90fa6) (w 0x180473b409d8fa6 0x86601089cc821f 0x135c26280070769 0xace19588e3099a)) (q (w 0x2c7a15bcdd314fd 0xadc47187f909ae 0x1b0435f860b0c1a 0x236c09842b78b3e) (w 0x574752895f04da 0x2c7c2a0876109c2 0x36941a683c918d6 0x182c47184a1069e))) (q (q (w 0x218c531860d0b3e 0xacc33b86b50656 0xcfa136c32b096a 0xcac1368a630c02) (w 0xace4c8869a84db 0x18f431d825b1d29 0xb243ea42ff9b46 0x2b242288c9a8593)) (q (w 0xe2c6ba82a6860b 0x1d040658c3d0302 0x9b61368680861b 0x5d43908a831a55) (w 0xab432b82890516 0x4c4db438b8552 0x1f4a1e3c3ab074a 0x1ca43ed4429899e)))) (q (q (q (w 0x82c46b899488bf 0x131607782ee894b 0x353a270c333067d 0x115c229803d1d4a) (w 0x3024329865111e2 0x203201ec3330c5a 0x13343eb44ef96be 0x15de2c5802f10a2)) (q (w 0x15e64138365105d 0x15f62d48c950b55 0x16ae4068007101d 0x1a5a2d6c36f0421) (w 0x39922e3c86911d2 0x274437945db8836 0x275c3be86268bc3 0x1f522f5c161082a))) (q (q (w 0x6343ea41f983f2 0x189e1cd8a84831b 0x23e2314c16f0da1 0x18b66e188b91772) (w 0x18be6c98ac911fd 0x1f52324c6610579 0x137467740ff81fe 0x145c1f28ce88cd3)) (q (w 0xace15987c287cb 0x2bea0fac1f50fa9 0x5f446f4681889e 0xcbc12e83ee82fb) (w 0x1c86535834f06a6 0x79a3b0c5d5173d 0x220c51581e78032 0x1fa44ef87a28f13))))) (q (q (q (q (w 0x8c5e247d7817a 0x1e2c00788f900e2 0xb9c3d180ef0ed2 0xa5471488690d2e) (w 0x1eec048480d868e 0x23e404181b7047e 0x3c388888700e2 0xb9c07a80ef0f46)) (q (w 0x1eee1a382951132 0x55c1018081039d 0x203e1a38537199a 0x8fc04b84270de5) (w 0x7c27f80db0106 0x203c3ee80070fb6 0xc542fe83bb00f2 0x1f9c1a3829505de))) (q (q (w 0x203e24e83fe812f 0x4fe29c88bf027d 0x7c05385e1101d 0x1e8c00780070fb6) (w 0x3e407a80ef0fba 0x1f9c3dd82f1012e 0x5843e58e63101a 0x25e0ad853d02be)) (q (w 0x289427b842f11a5 0x1f9c01280070fb6 0x14ac033880d0282 0x45407c87dd01c6) (w 0x3bc07a800f01ae 0xe9c1aa88d28bc3 0x23bc5128381085e 0x38c27b88bd0faa)))) (q (q (q (w 0x1f7407780f5001e 0x1b7c3f347bb81f2 0x17843dd87db000e 0x178607c87dd0fc6) (w 0xa542fc87ed179d 0x168c56f86688f77 0x289450e8655086e 0x3e43ee85e10fa6)) (q (w 0x1f8c35a815b01c6 0x25c3ef86db0fd2 0x236471a82ee8bc3 0xa5429583470bc2) (w 0x25e04b87df02b6 0xc22f0c0831069 0x5cc1a68dd31896 0x1f942e7826703d2))) (q (q (w 0x1ad416287e10fd2 0x1f5436d86e1004e 0x19a604b834703ca 0x26c411589b50411) (w 0x374c61085ff12a2 0x99c35a85cf0062 0x203a115ca0f0faa 0x1fa411587e513a2)) (q (w 0x1c400f80a7027e 0x58400387cb0fb6 0x1f7400787a30fbe 0x3bc0f287e70fc2) (w 0x56c14a83470eca 0x25c013858b005e 0x4fe08a866901f2 0x4fc0f2ce630fbd))))))) (q (q (q (q (q (q (w 0x19a40f2413f8cd2 0x20364de800e8457 0x29943ae8879020a 0x1d94724852b02a6) (w 0x2032407c295068e 0x5843e580770e36 0x56c08a87df0f46 0x1d94724875d11f2)) (q (w 0xa541158669068e 0x4c404bc097027e 0x4c43ee413f8fba 0x1db40a0812c8263) (w 0x23bc0ed412d80e2 0x5bc460821f14de 0x29a4007872b0faa 0x1d743888cd9185a))) (q (q (w 0x1f040cf8303067a 0x149c3fe87990e2e 0x56c14a813f01f2 0x87e0b087de827f) (w 0x3c53782790de1 0x1c4403b866b052a 0x3e43fe87170606 0x87c3e5809702b6)) (q (w 0x4fe04b8131027e 0x231c52b8aad0541 0x1e8c3ae887b00ee 0xbac3e0830301ae) (w 0xa543f386970e6e 0x1f2c09f811502b6 0x2f14173422b843e 0x1c4181875d0046)))) (q (q (q (w 0x3c3c582bd057e 0x3bc08a82950f46 0x87c3e5822b01ea 0x13e415d402382b6) (w 0x2e2c42c8421084a 0x3c04180d700e2 0xb9c07780f5047e 0x4b2115c2950686)) (q (w 0x8ac3ae8bc901ae 0x2a1a096c02302b6 0x5bc3ea82e704ca 0x1e2c3b489130606) (w 0x3d407787a3001e 0x45414a87e70f96 0x762096c12d027e 0xa843ea816f04ca))) (q (q (w 0x1e8c0cf875d037a 0x1f2c39b82eb0f82 0x4fc08a82950fce 0x42c007413f825a) (w 0xd0c181875d0e22 0x2ab4364410b8e2e 0x1d7443d88c7133a 0x346c38b83430606)) (q (w 0x42c00480811582 0xa54011812d027e 0x3843c5402382b6 0x25c14a81310b6a) (w 0x42e011830303ca 0x1fac3f18d690fc9 0x1f9c37286e90fd2 0x79404b832b0216))))) (q (q (q (q (w 0x8c07a82951462 0x1f82085c0f50e2e 0x2f40b7819313de 0x1fa43dc849b0e56) (w 0x1c5c3ed830304da 0x4c407c85b50f82 0x8c0f28097052a 0x1f8450287e4825b)) (q (w 0x280c69186e9033e 0x3e444e84950f32 0x1f6a09fc02f0fc6 0x1f0443081cf116a) (w 0xbc14a873705d6 0x1fa44fa87da8327 0x1eea115ca4d117a 0xa5443086e50f5e))) (q (q (w 0x840aa42a1805e 0x5340a1814b00e6 0x1eec3f683030936 0x17e411582a10166) (w 0x1f740c980ef001e 0x1f4c0ae87cb027e 0x25c0ad82950fd6 0x1f9c017810b03ca)) (q (w 0x55a010c023025a 0x8e07c82ef0bc2 0x10d420583a11231 0x2f46d9870b0866) (w 0x7640ee816f0582 0x1f94133835d096e 0x1f843ed85270dce 0x67c0e280270f72)))) (q (q (q (w 0x56c14a82ef0046 0x149c07c82f10faa 0x38a43f381310b6a 0x1f2c0f280970042) (w 0x11f2011c7d302ba 0x1f54011832b0dce 0x8e01081e505e2 0x1f6c01189f50fd1)) (q (w 0x1fac09887d30b6a 0x38a404b81e50fce 0x26f453240238042 0x9243d1800f0eba) (w 0x45429381570096 0x3e414a82ef0ffa 0x8a404780b48217 0x4dc0c883d907a6))) (q (q (w 0x1dc3d1800f0776 0x12c0428109063e 0x4540ab8153199a 0x3e414a82ef0ffa) (w 0x2d633b892a811f 0x36c2c0819b001d 0xeec03c8c97016a 0x1f2c047852f0a6a)) (q (w 0x9b4085821f0fbe 0x1ff43f5815b052a 0x8471487e70262 0x17da05ac023012e) (w 0x127c1048051151e 0x4cc0cd81070292 0xeec5088079001e 0x3e414a85350a06)))))) (q (q (q (q (q (w 0x36e15783230ffa 0x42e4fb82790451 0x86c3f283891339 0x51c08585cd0bda) (w 0x1f541e581330572 0x42e03b82030646 0x22c40586290fc1 0x140c04281510252)) (q (w 0x3334047810b097a 0xa5410f87cb01b6 0x4c407c82f102b6 0x2c3ed80230646) (w 0x1f9c04b80b50fd2 0x1f92005c0211c52 0x1fa400586e7013a 0x25c3f38131016a))) (q (q (w 0x8417887d51c52 0xf92005c023022a 0xddc1ee402186f6 0x31f475b8cd08047) (w 0x3a3c58e87250e8e 0x132c53e83a50076 0x98c31d8231097e 0x1152047c4170c82)) (q (w 0x1ac204bc1391456 0x275c597409d8ff2 0x14d460640b595ea 0x42e10f87ca81b7) (w 0xffa094c0ef1c31 0xbc582412d81b2 0x2e60b280b88263 0x24fa099c2310459)))) (q (q (q (w 0x182425c4137805e 0x47e33b811e827f 0x230a033c16500cd 0xe1c1f5414982ca) (w 0x5360ba889e8297 0x1f520aac5c30fa9 0x9dc3ea419384ea 0x61e0c387d48337)) (q (w 0x1f520c2c1850fa9 0x16fc3ea41c58b82 0x8b62dc87d48457 0x1f52118c2f50fa9) (w 0x9c43ea426384f6 0x9be13787d484e3 0x1f52032c0650fa9 0x62c3ea406380c6))) (q (q (w 0x9d617887d48317 0x1f520dbc1b70fa9 0x6ec3ea41b98372 0x7060e087d48377) (w 0x1f520dfc1bf0fa9 0x63c3ea41898312 0x7860f087d4831f 0x1f520dec1bd0fa9)) (q (w 0x7c43ea427791da 0x7be0f787d483e3 0x1f520fbc1f70fa9 0x7440e641f383e6) (w 0x72e0e881ca839b 0x17220e7c1d1039d 0x744034427b83a2 0x7460e882fc80d3))))) (q (q (q (q (w 0x3692150c6310e0d 0x6342c242b98a9e 0xbc612381ca8577 0xaea17ac05b1b7d) (w 0x1fe422d42fd8456 0x7ca19ec54d07c6 0x19404d43778312 0x3a1c3c0730326)) (q (w 0x35c4e54389837a 0x189409b43d38cc2 0xc7c35c43d98692 0x35c09e83410286) (w 0x241c0f688f8827b 0x1c9206bc0d70e22 0x1344289853f049a 0x9c410441438cee))) (q (q (w 0xbd448a424d8336 0x4e415442f5932e 0x2040e743dd850e 0xfae3018a1887cb) (w 0x2fd21ffc91108d1 0x10966d288e30992 0x60222ac8150fd1 0xa246db82a90032)) (q (w 0x7ba22dc73f0ea6 0x62459941ef830e 0x242224dc5f110b6 0xdac23544b981b2) (w 0x73c173454f89fe 0x195c47545b98fda 0x6a43d08ab10bfe 0x1f0c05e841e8b7f)))) (q (q (q (w 0x170e5d88bca8b83 0x159c2e4c18f1325 0xdc44e645e18176 0x14240cf8b368be3) (w 0x17663008a410bb2 0x37da2fbc6350919 0x3a304cbb7161e 0x1da2314ccd917c6)) (q (w 0x2ae2016c0dd005a 0x1762334cbcb06f2 0x10f42e145d981f2 0x86601282188b87) (w 0x39cc1748247039d 0x7da123c29d01e6 0x7de17682eb07b6 0xe221edc1b70411))) (q (q (w 0x1ac644c8895053a 0x4140838a4b001d 0x33ba35cc15302ae 0x9745e843c18782) (w 0x22aa383c20b02e2 0x5f43aa470b831a 0x28ac1a688431706 0x5f619882870cfe)) (q (w 0x8e2187c30f001d 0xeca00ec01d0036 0x2fd42ea8db71302 0x3a8c3b883688cff) (w 0x175433f87810002 0xb1c10a40018b9e 0x6a46b18832842b 0x2ec4f042c7833e)))))))) (q (q (q (q (q (q (q (w 0x18c5b7467f837e 0x7c238dc0770e2f 0x298a3a3c2e70482 0x2fda3aac3350c1a) (w 0x1afc4458a091436 0x1afe33b856313fa 0x15d62ee817b0ae9 0x12323b2cb9b11b5)) (q (w 0xe6e1cd8b2d093e 0x21dc59a8b8717ad 0xe5c121476d8ac6 0x13fc57841c7838e) (w 0x6ec3c642439dba 0x9c3a64771845a 0x6342c4478b8bca 0x200461c478d8456))) (q (q (w 0x179c3c647a18a4a 0x29242ab47af9dba 0x11923ddca511116 0x1f8a3eac86104fa) (w 0x20c1f2480b9cc2 0x6242f48e2e87cb 0x1dc0c98228901b 0x6242c148158312)) (q (w 0xe2241ac5f3105f 0x1caa0fbc1f7030e 0x62c15f4389830a 0x14dc1a38caa8e57) (w 0x31441bc83c490b3 0x21f607c885890ef 0x199c1fe80510735 0xd1c244898b091a)))) (q (q (q (w 0x127c34288938a6e 0x19ac37980f90cd6 0x19ac37980b30fb2 0x6f407d8798913f) (w 0xc841c440fb84ea 0x195c154432184ea 0x1c943ab8bb5061a 0x151c415430d9b46)) (q (w 0x206c00384cd0ae2 0x2cc3f481d70713 0x206e73e83b283af 0x138c5b984510f85) (w 0x105c347854d0942 0x114451a44e38ff6 0x30c22883c69147 0x229e2668998878f))) (q (q (w 0x10742f148ab8ae2 0xfb4510835d0c76 0x1534250851d16e6 0x1c3fd868f09ca) (w 0x2aa465444e5882e 0x22d6342832b0696 0x1f9245ec1930681 0xd2c60244e389c6)) (q (w 0x1a143e181390656 0x138c29b87e90fca 0x1f6c23688ab08da 0x75e3ef889f03ae) (w 0x138e44f86b509c9 0x1234655861b0681 0x62c16048c38a6e 0xb3c43c800f050a))))) (q (q (q (q (w 0x231e3fe80e301ee 0x231c65588bd1185 0x1a1445a83230a6e 0x79408587e90fba) (w 0x19ac24f84e302b6 0x1f94003889f03ae 0x138e34986f283af 0x222a0ebc66b03ae)) (q (w 0xf242f1872507ce 0x1b542ff863b1bc6 0x1424195832d0662 0x75c3ed43e78942) (w 0x1c4032809283af 0x3dc31f800f080e 0x1b5465585ff1922 0x14dc0ad832b0696))) (q (q (w 0x75e0eb87de8697 0x20642a385711025 0x1d043d8454789de 0xc541dd41818302) (w 0x1b640eb43158d12 0x14dc65888928e83 0x1fa23d8c66b01f2 0x1fa2445c0071156)) (q (w 0x222c2a387b10712 0x1d04003866b093e 0x151e00587d88713 0x19741a086430da9) (w 0x14dc15d878d107e 0xd5463f46438456 0x2e1c00c8bd88f1b 0x158c5ee894d0bba)))) (q (q (q (w 0xd7456d8dbb098e 0x1f8c3c686430fc2 0xe243ee87e9099a 0x75e0eb80070e82) (w 0x1e4c2ac8b7b0e49 0x1c24704809d065a 0x641438b83069e 0x7ea1c4c7c3024a)) (q (w 0x1df41a9834f079e 0x1f7c0eb87da879f 0xe9401d806083af 0x374c18286390756) (w 0x9ac22d830d0e1a 0x235c1a9870904b6 0xee639858f1c8e 0xc32263ce2d03ad))) (q (q (w 0xaa42eb86571436 0x15667238c9b042e 0x1a7c1f583850221 0xfae4a385d70b36) (w 0x1ac399838500b1 0x270a02cc30d08b6 0x228417f8657070a 0xfac02c81ff1436)) (q (w 0x391c02a85590186 0x116c6e8405998e6 0xd346ef826b04b6 0x1f6401d826d00b2) (w 0x67446b80550fca 0xf74195805880d7 0x1ac3f2803b1bba 0x1c29e852511ae)))))) (q (q (q (q (q (w 0x1c26387e30fba 0x1f5c385403b83ae 0x54202cc0fb04ea 0x21e4093808701ee) (w 0x3094683406b8eba 0x149465581570cbe 0x9ac38d87ca810f 0xcac1a0834d04a6)) (q (w 0x21e40b380f7010e 0x52440241278fca 0x6761958349069a 0x50603380650281) (w 0x175c11d86031c19 0x9ac2ed8c29069a 0x3dc0a0800e83ff 0x26720a0c7fd0a4a))) (q (q (w 0x51c0c984f90842 0x5040438341033a 0x14940b5812700ce 0x1f6472381ff0f96) (w 0x1a4c6ee87e100b2 0x49e3f287e318e6 0x193c5c18add0c5d 0x277c4f980c70ca6)) (q (w 0x49c3e9814189b6 0x37743f080590fb2 0x16634987e50fc6 0x75a093c0f7010d) (w 0x1f74263803b00b2 0xe8c22b403b800e 0xee01d87da80b3 0x1e6c677830b0221)))) (q (q (q (w 0x2d941e281ff002e 0x3a72088c019135e 0x106c2ed85cb0bae 0x6760cf8a32828f) (w 0xea0c0c18112f9 0x1fa201dc1d70dc2 0x2141dd41d78db2 0x54009823883ff)) (q (w 0x2162009c01d14fa 0x1f643e580f902ca 0x8e641c87c2803b 0x1ee211dc5f31029) (w 0x2b5c17385f9036e 0x9d419087c51192 0x19945164253852a 0xbfe2c4858306aa))) (q (q (w 0xc2e4b483550d29 0x23e51b808f062d 0x204c4a9836714fa 0x10aa186c8171022) (w 0x26c1fc822907a2 0x23c1d5422980ee 0x4e009841706ba 0x23e3f287df0fc2)) (q (w 0xeea186c0bb061a 0x14dc15787a50936 0x1fa43e985030d0a 0x26143ec845f1c8a) (w 0x23c01d830d0ace 0x1f72047c7df0fb2 0x2ec394830d92e2 0x20aa18bc08f0076))))) (q (q (q (q (w 0xc5c003882d0026 0x4e04787df0b56 0x1fa4342850312f5 0x261439480fd0fa6) (w 0x23e2b380bb1b56 0x25ac1bc80f9115d 0x127c3f287e1082e 0x1f7c01d866b011e)) (q (w 0x120c49340138026 0x36ac2b388351192 0x23e0df80bb13c2 0x34d2009c0131401) (w 0xc9c10584a51456 0x5bc15185891d22 0x1f0c09280bd0186 0x1f4c36d84f90472))) (q (q (w 0x4c3ec82871c8a 0x261401d80bb0ad6 0x8e601d85670176 0xc5e3f0858f1c59) (w 0xd9e47a868112d1 0xd7442687c3024a 0x205c41e82870db6 0x28040098239062e)) (q (w 0x3c2ad83868473 0x199c14e89270912 0x36ac29281bf05de 0xeae2b380bb072a) (w 0x1942af872303e5 0xeac56b847f031e 0x13e461487cb02d6 0x1f9402a826d0fa6)))) (q (q (q (w 0x278404785250fd2 0x2ec2d485ff05ca 0x8e401d8567037e 0xc5c3f240558026) (w 0x4e500801300aa 0x1fa43ef88a70fb1 0x15ac6b181bf0db2 0x15623680130076)) (q (w 0x20444a984ef12d1 0xd741b3418f8d26 0x4943e188ab1062 0x12141774239850e) (w 0x31b42d488731656 0x8e40c781bf04da 0x8b430c805503ae 0x156236803b0026))) (q (q (w 0x63e0df88731979 0x4c37080551401 0x1f6412987e88027 0x9b417340558026) (w 0x9d4172c1bf0473 0x4c01d87d9052a 0xd54433405580aa 0x6342c185850b9a)) (q (w 0xa5c36443178ace 0x5fc6a9806086cf 0xdfc1f485d31852 0x102c00a896b1d1e) (w 0x185a0bfc35d07c2 0x18ec747825b0d8e 0x132c4fb85cd0c82 0xe3a12dc66b097a))))))) (q (q (q (w 0x22243688cf102fe 0x398c272417f86ba 0x2a7c0bf825b0646 0x5fe20b835d12d6) (w 0x2ec3f0846d0b16 0x1fa43ef87e50d6a 0x1a341ec820884b7 0x216c1dd852d0886)) (q (w 0x159c0c68835130a 0x162c35a817e871f 0x1f7c3f087e508da 0x4c02a825b071e) (w 0x26a0bfc7e90076 0x26e0b280770326 0xb7c12dc0bb062d 0x5fc26680130076))) (w 0x19743d2417f8fbe 0x96c65d42df8ee2 0x5fc00981d7099a 0xbfc7df0076)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,170159961016915195970731495582821633040402),(2,30829637780736124196659219),(3,8120885333),(5,12281348129),(9,9408794307239032037416),(11,3800421136335905292304),(14,631424986754742956024888999952),(15,139102516093015),(16,66498779058382577106346063),(17,5132046385739697410853281790525572),(19,127008962437172),(22,9187446939737511731252),(23,2040039),(24,563012083211083817),(28,572019281996030039),(29,1148544363044741160),(30,38387453439304047811526660),(31,21103766337809831973864869245690937385),(32,21460573363691889757585447),(34,8781690626611434561671),(38,5172586446448372684998147017162884),(40,896320791733747847),(42,77076954055213952155435048),(44,382851053739212809),(49,79723788034088),(50,79723788017704),(51,77077212061951150754242612),(52,75325540171817),(53,67103315939831915343945780),(54,33853944789815585354924076),(55,571987392802971689),(58,16980582512),(61,86322065752196),(62,64382863919840119001161876),(63,71335183677961896652873934),(67,631421964071236519981839810710),(68,53332153114644),(69,9335083923479846879284),(70,113260906021007),(71,77078356093391329354506280),(75,27808467073966002502295605),(77,7674624743720103247912),(78,68725987041312),(81,10805452841),(83,140202431127709),(86,1148557008301646037),(87,16712081504),(88,1139534965237276850),(89,16980295892),(90,2576175541549400078886664677982240),(91,100067571884085),(92,8117526762517462917254),(93,128108608659496),(100,46733808017437),(102,76775645027646455489609894),(104,77077212075463598836686900),(106,117107988783156),(107,77076658781231627568717876),(109,118761685901447),(110,117107988668468),(111,85771907293237),(112,116558702747783),(116,855784546461073543),(125,968374534258720808),(126,53332018634781),(127,1121522215793655848),(129,17046102064),(133,15033565217),(134,4685909869177600213021),(135,572019281995743270),(136,772471299024201095109483796417755501310883865109997985798),(141,139104865656919),(143,8523849775),(144,38388006958739093010702380),(145,572010484829167686),(146,3691421732),(147,631421964071236519981839810695),(148,945856537599049875),(150,8043753310768690602117),(152,77078319285472674971369662),(153,69825900978223),(154,62568405198181712555810952),(155,77077876509571710413684926),(156,3173222820734921252885),(157,143617669058218433890434039812),(158,9408699751442496397364),(159,38388006967750691788636218),(160,4612194981815834304541),(161,2576175538829316989266697464004652),(162,563012082338471968),(163,37783101205458675902636049),(164,77077138351537698848776244),(165,572025879065714767),(166,215419098289421144135301373970),(170,136905372803112),(188,53332622827552),(190,47832447229999),(191,77077286110168108004712488),(192,309521886191364371580226674692),(193,192968183365676),(194,95118829191208),(195,95118829854760),(196,125905692565544),(197,90718635196456),(198,125905154768936),(199,77077802695573817206956072),(200,95118829854772),(201,97318390079528),(203,125905155432500),(204,4685981954812808888352),(205,132503030833192),(206,91816603738199),(208,17531453724441157293981700),(209,4169324477768828035092),(211,77078356079871730688172084),(215,56630687752199),(216,1080933736470290519),(218,9372085537046287622231),(219,100617059360808),(220,96218475716648),(221,127005338427432),(222,100616522227752),(223,127005875298344),(224,127004801294376),(226,136904835899432),(227,77078282306407335250460807),(229,819750800901324841),(230,1035927981531652137),(231,1035923583015108649),(232,136351857418281),(233,454911394811650086),(235,17114734716),(240,101716034101288),(241,626468995025186888999563993140),(242,15033663521),(243,3099219652964123844614),(244,68727060865060),(245,139095066730549),(246,140204511453359),(247,55617081735400891926749224),(248,8560118009300832780328),(249,8560081975006121230376),(250,8560118003803140194344),(251,4705974645296384122292125110960168),(252,8560118009300698333224),(253,222105577119788),(255,119860458823823),(256,220455974060076),(258,959370085729984564),(264,5111761501465224958596606862622853),(266,31133049872302542757879812),(267,68726724927508),(268,972895731307323525),(271,15032655889),(272,1026889442101207069),(273,16711950460),(275,8744747577974843482260),(276,39881383598817348051967330852317307016),(277,132506789388328),(278,132506789404712),(280,136901614297128),(282,30239925592079),(284,6789226075724599763065),(285,76473007546182902513541160),(286,38387453335714109019439118),(288,12819341489),(289,567042432382932494873013756052),(290,17114800252),(291,69521167556555819269013545),(293,7969952775289411379241),(294,132503634845736),(297,9408979006507377393704),(299,4169324478868675223593),(300,30239724142609),(303,563012081197359145),(304,3020161041),(305,132503030603816),(310,105015642398841),(311,97318524297256),(312,132503030849576),(313,21103969164388700815129027499050516524),(314,101717106917416),(315,136901613223976),(317,1117024664621465641),(318,68010231787098102293971092),(319,463926291520200745),(320,1026939476591665204),(321,55531042119757),(328,47834259185671),(329,391858251249393671),(330,12282388532),(331,12550823988),(332,12013690932),(335,557140121031258947366996328593),(336,1117018609252900881),(337,623994324093756107127457480757),(338,18611402973729130007254698126282760229),(341,4685860351023115575332),(343,139102919516317),(344,8117540287062052216884),(345,65289853517990025115394101),(346,65289853495511063467188277),(347,314474553411859560761043623998),(348,4686035973815725793288),(349,8560320698773867495464),(350,846777896961998900),(351,828760198978109492),(352,846774597487591476),(353,846777896022474804),(355,631422266265793366462084489255),(356,1031427681042202664),(362,76171182081801544971772082),(363,68727060832285),(364,21104030011617511733188256700440100908),(365,9335174015816043831444),(367,9408924972110560223272),(368,972895731106570423),(369,702630268930662497),(370,69822255308820556687548456),(376,860287595594170409),(377,33551454981412405790564396),(378,30527517006295259758608388),(379,454914145603985449),(380,7583809577),(381,136351858475049),(382,8892362092100639424552),(383,584377824689692690899568074804),(384,6375989316),(385,12819292332),(386,562996687296487477),(387,69822948237338),(389,8560320664684242632789),(390,14362312789),(391,71335072983979505063444614),(392,8449626711987856973876),(393,9408965508355698925758),(394,77076954019223093321638038),(396,103916399468596),(397,131951059345446),(398,139100905914525),(399,103915459944500),(400,1139511322648936488),(401,139100905775156),(403,623988277066311086771828523061),(404,9408969982263881269300),(411,47832447131655),(413,3099219652963989602310),(414,563003286111354912),(415,69827377807422),(416,17114325164),(421,2843685335061080749127256143917563533953663009),(429,2576175537620022149189554646925356),(434,16979255381),(435,846779546632224820),(439,1031444175261311109),(443,70126146939162904421793832),(449,10469777470),(451,7674624745369370665000),(452,37782732329115749859000352),(453,4169428060559989088276),(454,1044961022799651021),(458,8560329705974398378119),(460,8892375605649576943782),(461,614087780985317719877992235142),(462,69827176570927),(463,216195324652478471),(471,1121517267924459716),(472,38387933104204405648506956),(473,224306412503116),(474,38388006891177951707627582),(475,68916741670855888661094548),(476,136904298946775),(479,2271877492634384626566694634569744),(480,38084705520616069168504910),(481,563017030140936269),(482,6241755206),(483,15089855533794372001813),(485,9335043388883103547537),(486,76473745542069733964357766),(487,30528992912474686250999840),(489,1130498624762978356),(492,9408920468511067455663),(493,837770147548946472),(494,387356301359243317),(496,454910296910757896),(498,1035919733248090153),(499,42374213275088392064050430589853491255),(503,224854020571180),(504,69826572378191),(506,42207877481547381159018757182532493448),(507,1044962122311278799),(508,7637744768020833730696),(511,66498779274586697919266868),(512,986407079945412756),(513,1148544913069760644),(518,68727060791373),(521,3020234784),(522,563003284902903825),(526,3959873568),(527,7969952787935406202981),(530,38388006967732546423865373),(532,85768417288277),(534,314473645758187589614835433527),(541,14757823148216879308818),(544,8412688192238989238404),(547,9334881264242776244252),(548,563003286044237904),(554,68177841807444),(559,8560320691072521740341),(567,69827377602630),(568,572017632728244265),(573,125352715100252),(574,16106635305),(576,69822679752751),(581,1013428127752831126),(593,572019280653705284),(595,68725651185700),(597,1026889442101305385),(598,38386973846481628467372061),(599,68726725288021),(600,16712081534),(601,7583637536),(602,572025879669817406),(603,26391030841351),(604,9187478466036428415125),(609,1080995317645107374),(610,855784546461073555),(617,85770296574049),(623,69822679785513),(624,69827377807415),(625,136355549806717),(627,8449455563653923258420),(629,1148541614736203933),(632,224851335888900),(633,1013431426824708302),(641,139103053660317),(642,1135030266232471759),(643,623994625845600194305648066696),(653,5132011720999380514724550693535892),(654,4649007398023202455628),(660,68010194893606654997430422),(665,131956697178180),(669,1017933926738911410),(675,3624304673),(679,8449581680390233628820),(680,563017027187785773),(681,1819484489383247894),(682,574473397238435683150463270964),(683,110621361578704934185582662),(690,10625756954563132489737),(694,7674566190327542120583),(696,563005485268770869),(698,563005485335617581),(699,9298199461219823001693),(700,1144053407936053374),(701,8449568153646620778548),(702,77077581330138584218648710),(703,1013431976379195590),(704,7933059331675972051077),(710,572025875844210717),(712,8560320643241081217044),(717,9408839381171007447110),(718,34155696606866874814832718),(719,68727664525357),(720,1013428677709635731),(721,8389361747),(722,5172633488774476053746941877870742),(723,122060287959187),(726,41875550220003123672669302643074596997),(729,508963386433019940),(730,123709488275639),(731,213859239911468),(732,41875347291908033343314801680727457833),(733,72845455315073572302602373),(735,77078245372325211486478377),(736,65289853135177458309849141),(737,8486475169637701173382),(738,69219305198682468769243342),(739,1121500773101895732),(740,8560320698775009009704),(741,97927603583770077453484102),(748,65289927187904615815192679),(749,7584186385),(752,1040457422299242536),(753,37480722248663321169739820),(757,572025878662987793),(759,72845898136035275568423069),(760,8449581681490282053765),(762,74961665957369359648735382),(763,69521425955105634350530710),(764,846777896961876020),(766,9408771827179080302737),(772,65289927034751441219412030),(776,8560320691626237272116),(777,110621398472192531379150926),(781,69520577224711166858862737),(787,69521425955105635424428166),(788,534855084593230303423527796868),(789,1085494519158989007),(790,631422265490741918531276832820),(794,8486502182437828952214),(795,1013428127953821748),(801,77077913362518663212990504),(802,117108525670452),(803,76473450461726245939486926),(804,1130506872912248884),(805,563003285842878496),(813,116558701961237),(820,534855084593077150245509193829),(831,1040457421293019176),(833,508962287793840169),(836,9408807865323961450646),(838,1148542163887808564),(839,62128917299232),(840,53332153065504),(843,1121500773102043188),(846,140201894207663),(848,1148544363515281623),(850,968378385838825650),(851,69218862224589580804358277),(852,8191178622027387027601),(853,3320765255823653077012),(856,9408668240538688847912),(859,110016861775403971802210345),(860,67102393526067036201074820),(861,628946386297930151885222052014),(863,314474552710833739215743172652),(866,563017029201076269),(868,846777896962129972),(869,1121499673590276148),(871,4685981958108189401125),(872,55531511914532),(873,30239724142614),(890,213856219611140),(891,53332622876701),(892,216055242866692),(893,243207025469734916),(894,218254266122244),(895,9408839379524223475862),(896,213858904293420),(897,222652312633348),(898,3318039),(899,6789226060323853017129),(900,68723033874464),(901,8449437548705657290792),(903,3350793),(904,828757449729155124),(906,77077913186856835860447377),(907,6493974569610130808872),(908,314470925601283958557255327788),(910,3186967),(912,224858651041824),(914,3320765255823988736044),(915,3350807),(916,8560320643241886785589),(917,6789203541231573303336),(918,3318043),(919,3350811),(922,57430765657770606170251351),(923,828762946817654836),(924,3318049),(925,69826572116009),(927,3219749),(929,216195324652363781),(930,69823804758725817476350000),(931,574461306762619314506298589224),(933,3252519),(934,596759038729724023150413791284),(935,15905824890),(936,9334881264244320411700),(937,216057927548972),(938,69827377815599),(939,217707194990636),(940,213861052039244),(941,222105241501740),(942,103915527053364),(943,119687788433222472697184272),(944,4686036006804967260237),(945,216060075294796),(946,255046176015623007008549314599),(947,85767611654165),(948,1121496923536261172),(949,1787976884513071108),(950,307042983466207710022134759492),(952,1085494518957334568),(953,3318085),(956,3285319),(957,3318087),(958,222657145061452),(959,463926292795285545),(960,217709342736460),(961,13429734148748914237484),(962,14610082544296766324777),(963,16980385904),(964,25389729855899471700000789),(965,76473450493252543580897332),(966,108310284738645),(967,311994743623349231121865490508),(968,11953940565911384195142),(970,1085494519158833261),(971,572025879736934487),(972,828762947891413044),(973,56630687965263),(975,3318111),(976,77077507516135194125549774),(977,81922609283100),(978,1148555359436914863),(979,77078282337941882249027756),(980,55529901039657),(981,1955562061586669551620),(983,596756317982466026143079628840),(986,14647129172425581174790),(988,139100905914420),(989,311994743623349224523654709292),(992,828762948495392820),(993,3691421716),(995,56631157809239),(996,68727060865041),(998,563012082607071261),(1000,1022420481855488052),(1002,68010047306144916779876404),(1014,138551150108828),(1017,1022418281489924148),(1018,6510313489),(1019,9335025395928627650612),(1020,8389386331),(1021,53332018831392),(1022,118208037281844),(1023,572025879736918108),(1024,9408852906269715611783),(1025,10847144930335655264275),(1027,8117535783463230349364),(1028,29140078297108),(1029,1035888393273663529),(1030,1085494519158644776),(1031,631419243803485764905967206452),(1037,4169369527510876241969),(1042,1121512863770214484),(1047,8707908163813707718696),(1050,9335097462319832473640),(1052,1013398432549085205),(1055,8892375604548789968948),(1057,47832917008403),(1067,56631157776466),(1068,631424986754742956026634698902),(1069,9335097462319832735908),(1070,564567156693471044645457993780),(1071,7859141735599918260276),(1072,117107988676660),(1073,69827377741886),(1074,1076487319165960367),(1076,1121500773101920308),(1077,69825297276990),(1078,9408812373322977894598),(1079,463909248217456662),(1080,572013781216305193),(1081,1071984270166614182),(1082,572024230469492798),(1083,60148634737242330416922652),(1084,86321663098932),(1085,8449437548707335872564),(1086,77078245453459833499345056),(1087,117108525670534),(1088,33854018585810625662386222),(1089,34088551882774),(1090,572025874367619093),(1091,8449437545957482864692),(1092,55531511914578),(1094,6494042131851214160008),(1095,247617327813474943094565208134),(1096,3542202753600629358668),(1098,1148519072331514006),(1099,9335178530960543432861),(1100,1148519072331612310),(1101,828760198038405174),(1102,1121520016703504534),(1104,56629546967087),(1105,279803768761098829702734454788),(1106,69827176415287),(1108,563012082606932016),(1110,463926292661289037),(1112,77078245457959033134047404),(1113,125352849416305),(1115,959370087072161844),(1116,9408924942419383951412),(1117,702644564997996597),(1119,121510330744989),(1120,105015844151461),(1122,4685936918815998140457),(1124,140200551833772),(1125,125352715100269),(1126,138544975421525),(1127,70126147164364874680680500),(1128,1148550411634647238),(1130,486444291267928132),(1131,5704687621),(1134,62568405139633267327172741),(1136,76473819184913245789143092),(1137,8523849820),(1138,3320796782121629925382),(1139,136901613240372),(1144,69822679760934),(1145,178676679950412),(1147,55528894382121),(1148,1148513574035103796),(1149,1139527816062410804),(1150,1022439175701061830),(1152,16712081532),(1153,572010484829143110),(1154,1139511871331786804),(1155,1130504672546816052),(1156,9187478466036428349572),(1157,68727664812061),(1158,563003285104230429),(1159,9335020892328060756020),(1163,1121523865061089332),(1165,62129655382057),(1166,110621398517234025747955790),(1167,1085494519158644788),(1168,69822679785510),(1169,30240126844950),(1170,8117540287063797243956),(1171,9408857406568660320428),(1172,68727664812117),(1174,69827377766485),(1175,7010591510958058078358),(1176,1031390842704961553),(1177,138546988720213),(1178,136905372631137),(1179,62128917282848),(1180,69827377856604),(1181,62128917299292),(1182,4685981958111746252841),(1184,140204578291884),(1185,62125158744072),(1186,62128917102600),(1187,68727664943149),(1188,69827377897527),(1189,842263300809064500),(1190,55531511914516),(1194,222855504344242878904793227270),(1195,70126147029240944149037108),(1196,81919790981188),(1197,4612194981816908029997),(1199,38388006922706447633989661),(1200,463909248687333417),(1201,8254824468),(1202,62128917102660),(1203,4686035973815725793318),(1206,572013783833829431),(1207,119860794851527),(1208,8322211925),(1209,572019281593229374),(1210,9335083949321189236886),(1212,4612194981816304279622),(1213,76473782494107423305220253),(1214,13429792702691701194796),(1215,8214690364031415881901383115702304),(1217,69826572312617),(1218,9408884439714182652111),(1219,1819524074955964445),(1220,16322454144871829971550214),(1221,1148555359906676919),(1222,572019281996029993),(1229,508960089374457885),(1231,61026586763311),(1232,68725651185684),(1233,855785096552300595),(1234,72845455256526777952116878),(1235,8449599696438547423365),(1236,1126024165952250003),(1237,7859020123015071555636),(1238,117110270566547),(1240,140203706269883),(1241,508963389251969103),(1244,1013431976379195542),(1245,6509895697),(1247,69827377741879),(1248,572025878663061559),(1250,68010194893611054185111712),(1251,17114800224),(1252,16711139424),(1254,972895731307806868),(1255,32946770778245046251143196),(1256,631422265453848430383857705012),(1257,47834460495901),(1258,1121523864994226360),(1260,495452589698629654),(1261,7674638264415596716168),(1262,572019281996005463),(1263,68725181227028),(1266,508967234589573165),(1267,77077544414117043620905126),(1268,8523409190731657134287),(1269,572019281995890735),(1270,972895730301067411),(1272,222109872660593),(1274,69827377668125),(1276,37782068160772248602787884),(1277,567044850418962585529831628948),(1278,38387490413869084560539692),(1279,56631157776422),(1280,14362288213),(1283,67627347927110),(1284,69827377872990),(1285,68727664943205),(1286,90719708962869),(1288,66497856775238581174181940),(1289,30240126935085),(1290,53331481591837),(1294,56631157776406),(1295,2576143351179480430227712962314284),(1297,999917328065290387),(1298,56630687973398),(1299,61028264697864),(1300,572025879736934494),(1301,34088551882759),(1303,1148550411634647175),(1305,60480052453414),(1308,69827377799213),(1309,572025878663061551),(1310,9335043396577402855492),(1311,16980386006),(1313,572019282331623472),(1315,131951059410985),(1319,62129655119889),(1321,56631627538470),(1325,16107307089),(1328,132503634845841),(1329,69827377872958),(1330,67102135280663800793243798),(1331,15053106167432971141196),(1333,69822142816288),(1334,563012082606710825),(1338,69825297080375),(1340,77077802691065268636467366),(1341,3136320334185749331972),(1342,62128917086216),(1347,91812442480676),(1348,495452590436704297),(1349,69825498669118),(1350,1139540462862303411),(1352,14942425702990713929806),(1355,7674638256168252833927),(1358,1148550411499913318),(1359,53332421550148),(1360,572010485097168925),(1361,572010485097603104),(1362,140202699579596),(1363,1121528812594511956),(1365,68725986951197),(1367,108313439338637),(1368,463924642386993193),(1372,572019281996062790),(1377,69827377897573),(1378,990910679573217301),(1380,8389361723),(1381,1040453574210543748),(1382,69827176046639),(1383,69825296998447),(1385,572013782222954537),(1386,968374535333134468),(1387,118209782145156),(1389,68726255427661),(1391,56631426277455),(1392,1135029716073300092),(1393,59380540940356),(1395,33853944789819433645621292),(1396,572010485164728352),(1397,8523595835),(1399,56631627014151),(1400,990910129817288852),(1403,68727664844845),(1404,8523309088),(1405,37782953708079925550268453),(1407,1769964133459124242),(1408,69825498374173),(1409,68725651120160),(1413,9261094287949012394078),(1414,968378385771675814),(1416,563003285440143392),(1417,2751758353),(1418,572024229395554366),(1419,69826370822199),(1421,1085494518219399313),(1422,1837521980522930254),(1423,33853944789827131569438764),(1424,1139543212379906212),(1425,222105241526313),(1427,68726255525973),(1428,4648863265240792809516),(1429,1148548762098712766),(1431,38386863166017186210103340),(1432,50583642480708),(1433,9335115471767049961629),(1436,67103352950395507508174889),(1437,8412688192243149996164),(1439,9408965495159814340742),(1440,7969952822021809815560),(1442,12483657775),(1443,1824027674583752780),(1444,1783495277937418316),(1445,1121517267924459668),(1446,1148536114828992690),(1447,828762948696719399),(1449,1080987069898653895),(1450,68725987065885),(1452,999917328870326343),(1453,999917328869679127),(1457,572019281996062765),(1458,51133398310982),(1460,8892253977669620867212),(1464,4649007398023202439236),(1465,53331616104480),(1466,56631627210784),(1467,68726255534157),(1470,463924644199129120),(1471,311990209856328229287444906016),(1473,56628540227631),(1477,7674638256168252850309),(1478,16711950462),(1479,572019281996062807),(1484,6510329873),(1486,3732416503301393357200823033716806),(1487,572019282331623504),(1488,631416522429119541329473060934),(1489,9408911450314413629510),(1494,7010591510958125006983),(1497,8486475169637499846790),(1498,62129319985231),(1499,572019281996005438),(1501,9335178527112722612397),(1507,100615448576132),(1508,12282159236),(1514,572019281391902771),(1518,55531914567716),(1523,8560320698774942154901),(1524,59380540940324),(1526,1126026915805282482),(1527,990910679573217413),(1529,131949918609449),(1530,37783101318059662709833774),(1533,9335178530960543547549),(1534,972895731106570390),(1536,972894631594926228),(1539,34087612186641),(1540,69827176546359),(1541,999917878962176135),(1543,1121518367436087431),(1544,1040453574143393927),(1545,9335137996365948010660),(1547,69822679785494),(1549,999917328870793351),(1550,15053007084392475664460),(1551,56629546836000),(1552,62129655373872),(1553,8523276336),(1554,15436669071),(1556,7584202769),(1557,1135039063399170237),(1558,999917328870719671),(1560,62129789599785),(1562,72845344589573134576918664),(1563,6510067741),(1566,1787975784867209222),(1567,1013430327178879126),(1568,1787985681679794180),(1569,1148518522240155798),(1570,126457864577158),(1571,1139542655241158743),(1572,126457663250599),(1573,4649079440771954163756),(1574,222108932562976),(1576,37480131907821365579317276),(1577,70126220505421030774784055),(1578,1139548160517439581),(1579,68727060865109),(1581,10256777048639016419346),(1583,968389382498730167),(1585,255032272667680624427061526532),(1587,855785096552194183),(1589,1837528577726980174),(1590,9408924972660920205478),(1591,572025875709927444),(1594,18112820773423618009964136053772451846),(1596,563012082607079492),(1597,563017031214538822),(1598,1842018980395655174),(1599,68725986992196),(1601,1148541614467752086),(1602,309521885564075998830773026822),(1606,16617114660564635238629881849370001412),(1607,68725651120165),(1612,828762948495523990),(1613,3959857172),(1618,7584096273),(1620,62129789739056),(1632,508963389520404559),(1638,8191322743263783526545),(1641,1139534415213011092),(1642,972894631594336349),(1645,1126026365982359730),(1647,1130507972356915350),(1651,60480052568151),(1652,66498779058364432614293574),(1654,563012082606710829),(1655,4649011904371877331020),(1656,62129185644621),(1658,47832447107091),(1659,463924642387099655),(1661,855785096552431751),(1662,14315123789751604518916),(1663,1148549311787319474),(1665,563012082607071317),(1666,563009333156831302),(1668,62127776063527),(1671,85770296336469),(1672,999917878961578119),(1674,67625804152854),(1676,38386900045993434027507756),(1677,123709689569425),(1679,53332622811168),(1682,119311306784854),(1686,136903760986196),(1689,50583374045252),(1690,30225101070441715888963590),(1693,463901001746030614),(1694,999917878961954963),(1695,14905541230838709436460),(1704,1783478785128718412),(1706,9408965508355497320620),(1707,72846340961463739788607638),(1708,16980582496),(1711,117661570228361),(1713,1148550411634647206),(1715,463904850171043881),(1716,572025879736934462),(1717,53330877685777),(1718,60480052453427),(1719,463901001410486280),(1720,16980582526),(1724,8818399452329718177942),(1726,1139534415213011077),(1727,67103352950426848959185046),(1728,67627347927127),(1729,1121514519011033236),(1731,572013783363805225),(1733,10773132750418941878293),(1736,572013783833829438),(1737,68727060791341),(1738,463926292661051433),(1740,68726725238869),(1742,1004372540053184550),(1745,34156250045217882449068076),(1746,8523849836),(1747,572025879736934455),(1748,60480052510807),(1749,9408884439714383716527),(1750,56631157776435),(1751,8449613206687674122437),(1753,55531042127892),(1754,88255311515560969450618884),(1755,3959857188),(1756,572024229798355023),(1757,68726255476821),(1758,69825901322327),(1763,29140346839060),(1764,8523726907),(1766,855785096552529959),(1769,8389492795),(1770,490947889351532594),(1774,563012082741321813),(1775,7583809581),(1778,8523276320),(1779,118207634522244),(1781,30829748429675369062522886),(1785,222109872152620),(1786,4685909896117984157740),(1787,572019281995808830),(1792,67627347927078),(1793,572019281996005414),(1794,38387896242240906133602348),(1795,463922444504588329),(1796,68725986926624),(1797,240189082819664412155060797484),(1799,6936818032816577216652),(1802,9408924972111030304974),(1803,116561924366473),(1805,55529028624425),(1806,53330475032593),(1807,8191322758105713942663),(1808,623997044287548752973023338705),(1809,62128782958640),(1810,43985162919943),(1811,8191178622027588354190),(1812,136901614297140),(1813,16980516984),(1814,17114603644),(1816,52232909922372),(1817,1040432681274671254),(1819,68725651382341),(1821,37480242601799905253621788),(1822,29140413947945),(1825,8191322751510859112615),(1826,46732935602205),(1827,8389353557),(1829,508960088904769543),(1831,1148555358832615535),(1834,572024229395554372),(1835,12027736550504988786756),(1841,10469777441),(1843,222105241460768),(1844,69825498677327),(1846,55528894341140),(1848,8456732768),(1849,968375087236694163),(1850,8449599695888791535749),(1852,32946549349754468999479328),(1855,26391030702085),(1856,16980516960),(1857,1121518367771648213),(1858,116562259910788),(1859,123709890928846),(1860,572010482681323537),(1862,1022421581367271574),(1864,14228693133),(1867,13429788191944442880044),(1868,29140078370836),(1869,15053115172981817532478),(1872,563012079385419817),(1874,51131451678741),(1875,7305658333200229924999),(1877,360325356336767013),(1878,243207025671061508),(1879,83021651173429),(1880,382836208453361669),(1881,15905841277),(1885,139103053717710),(1892,55617339886205989802024980),(1893,16106463264),(1895,72542338402938074335354900),(1897,222109872562208),(1900,3025504733163744821267),(1902,1031444175731146949),(1903,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751003 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96e0df834705cd 0x38b40bfc17f1401 0xcac07185a4862f 0x199c0cf82cd05a2) (w 0xb040f982850cc2 0x86c1128373004a 0x16145f383d50bf6 0x159c05d818d0b06)) (q (w 0x315c3f0403b8076 0x15401d82258fca 0x4c29286db062e 0x1b8400387dd02fe) (w 0x4d2009c7db02fe 0x16dc389403b8326 0x15600c80cf0f12 0x200c37e40cf800a))) (q (q (w 0x18640c741358e96 0xa4c6f5417f845a 0x282c0e98dd30ca2 0xf2a0c7c5cf19da) (w 0x9420e9c8790a06 0x6ec1a4808304de 0xf5461542518c4a 0xd146bc8d548527)) (q (w 0x130c72142cd8406 0xb3417682e90daa 0x1b5419582f8859b 0x14dc18bcca90bfe) (w 0x2cc00982670d0a 0x19ac37987df0fca 0xd161c28e4a8167 0x232166c6610599)))) (q (q (q (w 0x1a240ab8cdf07ca 0x16fa046c0f910b2 0x1224246865f06f2 0xeae1a3808c871f) (w 0xcac0ad808d0fb1 0x4c29282f90966 0x1574043408d8166 0x34ec19580e3071e)) (q (w 0x2cc292808d1ace 0x38c1c740878026 0x21c3f2408d9a76 0x9240e740878fc6) (w 0x21e0438a008167 0xe3e15384511d55 0x262a1e8c67b1251 0x32a43ec85ff0a6e))) (q (q (w 0x1f621f2c01304ce 0x1a141f243eb81f2 0x16921f2c66b0de6 0x2d3420dc8950cce) (w 0x74429b80f9068e 0x4c043866b0d0a 0x19ac37983e51022 0x1acc1c8850287cb)) (q (w 0x17fc0e585cd0b5e 0x105c65480091236 0x1a14335849f0806 0x159c18e801304ce) (w 0x14dc3e987e10f4a 0x4c0438e451c36 0x1fa434283e5058a 0xf9633586f28397))))) (q (q (q (q (w 0x1f7c0e584038d26 0x198420d41cb8fca 0x1f6420dcb4d01f2 0x19ac0e882f90656) (w 0x72c04380130a4a 0x1c0c1cf8922810f 0x30c19681fb0342 0x99c3e182f911ae)) (q (w 0x4c04382871c7a 0xc5a043ca010fca 0x1f7c009868504ce 0x68620187e90a6e) (w 0x1f640e5c00b0965 0x1f4c0138220862f 0x2f9a110c7d90fd2 0x1d740a4839f8fa2))) (q (q (w 0x255c06b836e8843 0x4a22bc879001e 0x1f640d085250756 0x1f6407c880e88b7) (w 0x11fe04381a108b6 0x68422d86db0441 0x115a110c47f010e 0x1ff40b7832b024e)) (q (w 0x8942d982f909d6 0x1b6c04387e30fd2 0xb1417d827b0342 0x49e33580130442) (w 0x1f8c3e981411c59 0x49e09381a10442 0x2f4618805903bd 0x1b2415e85ff02de)))) (q (q (q (w 0x197c333842f0daa 0x21e4273405984ce 0x5bc54385ae8283 0x199c02c86c90d9a) (w 0x1dc049405984ce 0x13c021855b13ce 0x1a3424584870092 0x5041cb852500b2)) (q (w 0x65c00740438ace 0x1ac3d28907038e 0x10c3fe831f0eba 0x39c411282a10f96) (w 0x149429e80870d6a 0xb1417d81270342 0x10e33580130442 0x232a024c2970a75))) (q (q (w 0x13e1348a4f1262 0xcc406080c70275 0x2b2413382f913be 0x1f4c3f484db1b26) (w 0x68402186db0026 0x1f9400980a30442 0x10e3ed80070fba 0x166298810900cd)) (q (w 0x11d2033c04b0165 0x246c610869f0782 0x251c2eb86510cf2 0x1d0c0ee406b84ce) (w 0x28e165876b010f 0x1bd2059c1d70085 0x2ca43d68233096e 0xc1425781710f06)))))) (q (q (q (q (q (w 0x168c22984a70ae2 0x13344d080cb0186 0x4c02186310d6a 0x2a7a060c7df0166) (w 0x8cc28e81dd0746 0x2c442a48b2907c6 0x1f64005854d1606 0x133400986b51592)) (q (w 0x280405980c108da 0x38f403640c18fbe 0xa1c2b884af18fe 0x323c2db8cfc818f) (w 0x35bc0d481d9002a 0x31fc3c1869e802b 0x49e2db87ad099a 0x19d43f185370261))) (q (q (w 0x133419580150d36 0xcc405980c70d26 0x10c31880c1065a 0x560598b270026) (w 0x1c52093cb27024d 0x22e40ec88f9033e 0x57c3e782130fe2 0x82c58189bb0d3e)) (q (w 0x541958007024e 0xcc405980c7099a 0x10c31880c1065a 0x27c16840158026) (w 0x1b6441b40c7851e 0x2a2441941278086 0x193c36a81310bfe 0x135c57341418cea)))) (q (q (q (w 0x25f20d0c69b0d32 0x16dc3d680430c62 0xd742b283e0838f 0xd4c34d89f909b6) (w 0x16dc3988331065a 0x14dc0a081c715b6 0xcac00a81270d26 0x5441480c10026)) (q (w 0xb1c0ec41c7800e 0x2bdc34c88310426 0x1c41485370282 0x49c34980130086) (w 0xcac0608015038e 0x3063708042802b 0x206200ac34d002a 0x28bc1784127868e))) (q (q (w 0xa1c71e41419ac6 0x12bc0368c7e838f 0x97412a8b2707a2 0x4c0218631002a) (w 0x1f6c06087df0166 0x563c481248027 0x1f8c036c3e7069d 0x153434786850d26)) (q (w 0x2f41e540b3882e 0x29c1dd87c303da 0x2cc0f2810b0a02 0x3063f280130d0a) (w 0x1e2409781050695 0x1e43e18125017a 0x56c0af81e50216 0x13f422586850166))))) (q (q (q (q (w 0x2ce3f280130182 0x7b418e8c1b0171 0x2e62808685087a 0x2ce3ec80b30fbd) (w 0x1a4c347806d0a99 0x3b72036c4170d0a 0x69c48780a70172 0x1f2c036815b03ca)) (q (w 0x4c3f287e3194a 0x19ac37987d90166 0x1f0a036c7df0a6e 0x1940074015802a) (w 0xd545bf40b380c6 0x1dcc3c840b9900e 0x2b5c5ac83c48183 0x112c08a80d918a2))) (q (q (w 0x266c3554105887a 0x1f9405e81050fa6 0x1c3c6358ae2820b 0x4473a80610fc2) (w 0xde41c2848f15ae 0x2bc41aa8a7d074a 0x1a3c250843d020a 0x1f9420b854d097a)) (q (w 0x2bc406f839a80c3 0x2dcc1aa80f9003a 0x153425e806107be 0x1f8c34982c50cd6) (w 0x4c3f28ca5082e 0x21f200ec2530d0a 0x14dc342801d02b6 0x1f7c036866b0de6)))) (q (q (q (w 0x19403d812e803b 0x30d427f807900c6 0x2e2c007406184c6 0x108c04280f701e2) (w 0xcac03083bb062a 0x42c00a80a704c6 0x2f40ad815f03ca 0x1f8c3f487c30712)) (q (w 0x7436c844b0fb2 0xde43dd40158026 0x3dc260848f1592 0x2df400785dd079e) (w 0x158c1aa836d0ae6 0x1ebc27f87e1100e 0x1ad405387fd0776 0x1863188013087a))) (q (q (w 0x1b65aa84d50679 0x155c6da873f0f6d 0x201c3f083550ac6 0x4c32286b51cea) (w 0x1eec3f0407b8022 0x11745648b030c86 0xe4c007807b097a 0x1ad4244848f06f2)) (q (w 0x1b643f48631087a 0x1ee1ef87fd0026 0x19d404e8e790d31 0x1074007813d0daa) (w 0x1ec07180f70da6 0x1ff403083df0c3e 0x1fa4704806d0fa6 0x1e438b40618db2))))))) (q (q (q (q (q (q (w 0x1ee2c083bb001e 0x27442028393001d 0x1ec30f8423010a 0x42c06880a704c6) (w 0x1f8c030815b03ca 0x4c00e80150fb2 0x8ac0f940158fbe 0x59403d4061831a)) (q (w 0x1b5433a82b280f7 0x10f43ec88830656 0xff464180e30922 0x1b6c3f480130afe) (w 0x166c66a869a813b 0x2b5c3f187e904da 0x1244641843d013a 0x4c2bf86db06f2))) (q (q (w 0x4c248843d0f42 0x1f8c4bc83a4813b 0x119425e87e90fca 0x200443089cd06aa) (w 0x3c60098491087a 0x2b5c14a82750e55 0x1b6c04e80f0820b 0x4c00e857f06f2)) (q (w 0x27603288dc803b 0x3132078c2cd05d1 0x7945b98e570ef6 0x2f457883cb06aa) (w 0x1f7c20b846d0f86 0x14040f2854c825f 0x1f2c128812f097a 0x1f943ec8417194a)))) (q (q (q (w 0x74009858b0fbe 0x1b60af806c827b 0x161209ec13d07c9 0x2ec76e8af1141a) (w 0xcac0cf8a78834f 0x123c07188831246 0x4c21e86230722 0x12ec05b8bec83bf)) (q (w 0x4c21e81a70d16 0x17043f040b78ace 0x1fa43f28e87016e 0x10f424889e90db6) (w 0x1f64009813d003a 0xd540698af0816f 0xde41cb8965001e 0x160421e8ad7091e))) (q (q (w 0x1fa465287cb1d76 0x4c05b801d0fca 0xa146ea830081a7 0x18ec07c8c430a3a) (w 0x128419581370bfe 0x266c347854d186e 0x1f8406981e50fa6 0x6fc35a87e9011e)) (q (w 0x743f2841708da 0x2b5a047c0b70fbe 0xb740c980b303de 0x3554511848f0f96) (w 0x188c1c88ca5026e 0x100c3f4808f0d0a 0x6fc21e87df0fca 0x23e00980b7003a))))) (q (q (q (q (w 0x34e3f2847b0fd1 0x4c05b85b5011d 0xd542508b70811f 0x2bc4347854d1336) (w 0x74c43081e50fa6 0x32943e583d91822 0x3aec3ef87e5082e 0x7421e86b508da)) (q (w 0x2de1f28013011e 0x1ee443081850581 0x1bcc1ec8c1b0682 0xcac07182cf050a) (w 0x188c1c88137091e 0x10f433587d9016e 0x2de009808f003a 0x1e6400780dd0209))) (q (q (w 0x6fc13a80fb1ce6 0x20044f487d4820b 0x41405b843d0922 0x76009801d011e) (w 0x49403680cf0f85 0x112c0eb87d9011f 0x82410580130b16 0x7416f86191362)) (q (w 0x250205bc7df002a 0x18640988b2b0ee2 0x261403e83ba819f 0xb041e986650262) (w 0x1ff4053875d001e 0x3044430806d0fa6 0x8240c28013087a 0x8b416f86191362)))) (q (q (q (w 0x543f4801d0db2 0x1f7c00e86d9016e 0x337c2e48ad6802b 0x18840db88b11656) (w 0x39d205bc22b040e 0x15842c9410581b2 0x1b5414d85ff19fe 0x232405b89410412)) (q (w 0x2de009801d087a 0x4c60fe8b1f1ba5 0x8ac05b85e9105d 0x2e842b085631082) (w 0xd1c00e86d9108e 0x10f407c8c2d06f2 0x2e843f140b78026 0x374c00c81810ade))) (q (q (w 0x2ca46db8c9b0cf6 0xd4c1a7822f0e12 0x56c1a382c50d6a 0x55c1bc801d0c62) (w 0x4c21e8c2d184a 0x5405b80f9068e 0x2de00a801d02fe 0x1caa09bc8610e6d)) (q (w 0x4dc079800f01ba 0x2dc14a827501f6 0x743708013002a 0x34ec5ad85be802b) (w 0x1fa434287d90fc6 0x100c00a8013087a 0x1f2c1ec812e803b 0x77c75d858b194a)))))) (q (q (q (q (q (w 0x1f643f48013003a 0x7620187df0fca 0x1a1420b8e4f1861 0x3c205bc0150fd2) (w 0x2dc3f240f181f2 0x7620187df003a 0x6a454e40b783ae 0x1543f080c7033e)) (q (w 0x4943e1806d1c36 0x1f640e380130896 0x7605b801d002a 0x3e461681650c69) (w 0x1b44dd87d30f96 0x5405b843d04da 0x106a02ac013003a 0x19ac0e880b704da))) (q (q (w 0x7602a801d002a 0x1f4a02ac61b1859 0x743ef40b780da 0x23ec0f284b2803b) (w 0x743f487e505f6 0x75c33580150026 0x540e587e4818f 0x31e00e80c703ae)) (q (w 0x2e2097c66b09c6 0x15342a584bd0982 0x382400986b508da 0x5944e885808173) (w 0x3c07b8e1e826f 0x1f2c0b2862d026e 0x1ff421e84070832 0xeec0238c34827b)))) (q (q (q (w 0x3c07b8c1b091e 0x56c08588b9026e 0x1ff4053813d0172 0x4c21e806d0fa6) (w 0x1f7c09780c7003a 0x1f0c7438ac4803b 0x124421e87e313d2 0x1f640468013003a)) (q (w 0x54009801d0922 0x1f8c19485be811b 0x1f6431b866b05f6 0x30041dd837913d2) (w 0x2004430846509d2 0x23421e84910afe 0x560098015003a 0x52046ca6d0fc1))) (q (q (w 0x14dc00e80130b6a 0x760df8c6c802b 0x1a3c2a684cb0331 0x5420b87db0fd6) (w 0x10a43ed40b98fca 0x4be00a87ea818f 0x2a8c1d983c70d55 0x25a09bc54d0ff6)) (q (w 0xe1c00740978666 0xd43ec8ccd1a7a 0x1f2c3da809702ca 0x4dc20384190a7e) (w 0x2d24289850908da 0x14f4335849f0ff6 0x2b3c1a84137825e 0x4f63be8b2f1be6))))) (q (q (q (q (w 0x195c48e838519ed 0x114410682a70ca6 0x4f4404835318fa 0x1df43de83b30a92) (w 0x1fec551854b0812 0x2e43188137027b 0x7fc04c40b9825e 0x2e605c87da8133)) (q (w 0x2660b28c350131 0x2e407ec0fd0fa5 0x108c1dd40b98fb6 0x98c61a8099026f) (w 0x206c0d18d3e82ff 0xccc1ee41818efa 0xaa45ea81808333 0x15143f288d71146))) (q (q (w 0x150457584cb097e 0x3c1bc89ec8303 0x15c03180650752 0x6643ec818102fe) (w 0x42c236815b0a8a 0x14f449687e9055e 0x68e33586f08303 0x72e29e81a7802a)) (q (w 0x109c6ab83550bdd 0xeec11681bf074e 0x2ff45d983790a06 0x194007844513da) (w 0x72c0bf805700c6 0x39a404b87d907d6 0x42c3f482af0302 0x11b4335892d093e)))) (q (q (q (w 0x2e4097815b0a7a 0xce44cf86c28303 0x6060c087da83a7 0x398a0ebc9630d79) (w 0x1f8a05cc0b90302 0x312c17c4181931a 0xf1c74c41df9862 0x4ac5b483ba83df)) (q (w 0x20c666814f0a6a 0x3e418e83250686 0x389a041c2af02ca 0x108c04289a50a6a) (w 0x30b2095c16501f2 0x14241a181cf00a6 0x198458582e905d6 0x1c8458e40538cbe))) (q (q (w 0x2c720a7c5130a82 0x12fc30589fd03de 0xe3c70041ef8996 0x7bc35e81d70ca6) (w 0x53c09e8aeb0a8a 0x239407680aa83df 0x1c9411b8653096e 0x75c48e86131cae)) (q (w 0x2c8c3bb81011d32 0x1cbc39383c70f7a 0x12fc58e877d0ec6 0x4f42a28aeb0996) (w 0x40476c40ab829e 0x1c1439686fd01da 0x1d5c1af844d00b6 0x183c1d283a90eb6)))))))) (q (q (q (q (q (q (q (w 0x3b674c81d707d2 0x194c19a8c3d0f09 0xe9472a8e9b06fe 0x2ac0768451078e) (w 0x53c09e8aeb0a8a 0x281a055c4bf0996 0x3b66dc860b06fa 0x40602d81ab03b5)) (q (w 0x18c4055863103dd 0x140c35940ab822a 0x1794095808300a6 0x7443e587e90fc2) (w 0x3e4335892d1376 0x6540348c3483af 0xabc13c83bb072a 0x18ac2d88b2102ca))) (q (q (w 0x1f843e58e330ace 0x74407c81d70fd2 0xbdc335892d1376 0x2e409787d90156) (w 0x2ae07e81cb08da 0xcb406181710275 0x95c17c87c3024a 0x3ac4427841704ce)) (q (w 0x289a07ec01509be 0x75409e88810a8a 0x53c15581ef0d86 0x4bc03783331242) (w 0x2e423680fd0c62 0x1be26584bf0156 0x11b40978e69012d 0x2b9a037c0ab00de)))) (q (q (q (w 0x395204bce3d11ee 0x5d458f877306d2 0x1adc6db88f70f66 0x19dc0fe82891ba6) (w 0x1f9a055c4c109a2 0x8c43f340fd8dae 0x82c14d83da8277 0x1faa09ec2e905da)) (q (w 0x2b84078414f81fa 0x8c440c8855024e 0x53c42888190aee 0x18ea078c4cd0896) (w 0x82c2e687250c0e 0x6dc18e82090d66 0xba417686610536 0x49e19a832f0656))) (q (q (w 0x12fc4b9877d1da5 0x206c1a641758996 0x65626584bf12e6 0x2edc0e5c02f0fc5) (w 0x12f409381750a82 0x3e420b84cb097e 0x4ec16280f10fce 0xd0435c40f18fca)) (q (w 0x65203bc07100ee 0x1f640ba854114ea 0x49c19987d8824f 0x3c63f280f1029e) (w 0x3c2093c16502fd 0x4ac03d40f19c56 0x1f6a03dc9ad04c6 0x3dc33440f181e2))))) (q (q (q (q (w 0x1f8c249836b0fc2 0xccc361414f805e 0x7144ea82310fb2 0x1f8c300814f06ea) (w 0x35c40a7c509005e 0x124c5f783cd0fca 0x3c421e8e83075e 0x3c625e87e71c56)) (q (w 0x37c2e140c7818e 0x124c5a58bef1176 0xbc06380df887a 0x31e25e80f10fce) (w 0x1bba078c0bb0b05 0x12f4741853d0a6e 0x5d426687da82eb 0x31c3f480c70fce))) (q (q (w 0x5fe3f384b102eb 0x142411888a50fb1 0x19dc0aa8e8313aa 0xcac09e8df2832b) (w 0x5fc0ca87da827b 0x13340ba87e7097a 0x5fe181892e82eb 0x31e06381750fd1)) (q (w 0x36ba0baca290fc9 0x9fc3f081958a6a 0x3a0c1d783550fc6 0x13343f387db005e) (w 0x1f9a0eac0c7097a 0x2ae43f041d78396 0x37e01780de83b7 0x1f944c68d710fd1)))) (q (q (q (w 0x73611f81cc83df 0x1f9c0ea81ef018d 0x37c3ed40c783ae 0x1f9c48080c683df) (w 0x3abc30440c783aa 0xc9411d41d58666 0x7fe06387de83fb 0x3412342218dca)) (q (w 0x1546664225805e 0x1560b284430a5e 0xe32117c5370755 0x31244b78d7f0cde) (w 0x30fc2468663138a 0x157c01780f9113a 0x1f6211bc527092a 0xee468d8a471846))) (q (q (w 0x149c24a855f046e 0x20ec3008c30846f 0x29b43f2423b907a 0xbc11b823a848f) (w 0x149c24a855f080e 0x1b7c0b382470fd6 0x8843f484bd0dd2 0x2714624423783fe)) (q (w 0x8c407c8d7f091a 0x8ee24a8527005e 0x1f94123cda70fb1 0x1f8c0b3823b0dd2) (w 0x7fc11b8b8d005e 0x7fe25e82210fd2 0xbb441a81b702fd 0x88c3ef42219d1a)))))) (q (q (q (q (q (w 0x7543ec42379a1e 0x12f411b81ee8477 0x31e3f381ff018e 0x26c30d8a230165) (w 0x3a04dcccd0326 0x311404941ef80c6 0x9bc44641ff984a 0x94e46687da846f)) (q (w 0x171212bc5e1001d 0x1462134c51f0a46 0x343c3ed427b86fa 0x8d4684823c851f) (w 0xabc03d42358672 0x8f612183ba80f7 0x30b4333806705dd 0x149c6664067984a))) (q (q (w 0xa6e03381568487 0x8dc18e8e0f0411 0x64c0c382288557 0x1c411b82ab063a) (w 0x1f7c49b87e48453 0x124c3ed42ab83ca 0x3e411042b38fce 0x8860e283030462)) (q (w 0x7f411081990fb1 0x11b43f089370216 0xccc09c4199892a 0xd4114800e8273) (w 0x36e40948a7b0166 0x222424a8651085e 0x2f406581390fb2 0x24dc0ad810b129a)))) (q (q (q (w 0xd742b185730ba2 0xbc23687e30332 0x31c15987e5092a 0x1f9c24a87df0fce) (w 0x125406382ab0fd6 0x125437741298fce 0x602094c1290fce 0xd1461e4199805e)) (q (w 0x28a43b08b491342 0x88607c829a83fb 0x4ce0d2813303b9 0x12543ef81990fc9) (w 0x4a63f381290fd6 0x340c3f081c50e51 0x1f9469686d70fd2 0x1f7c09487e708da))) (q (q (w 0x34ea0d2c7e7092a 0x16c37c871f01d6 0x1f640d482299286 0x3b2c0ad85370756) (w 0x1fa44d080c30196 0x1b5c3f287e31a5a 0x4a40d2802f08da 0x8ea094c7e7018e)) (q (w 0x1fac09480ff0276 0x1f9c01787e30fca 0x3640a784628277 0xb6c1e685010972) (w 0x10f43f387e50252 0x3aec17087d8829f 0x10f40a780df03aa 0xbc3f287e30252))))) (q (q (q (q (w 0x8c42ec40df8fce 0x1f6c4a681390fb2 0x11b409d87e101be 0x1f8c3f287eb0252) (w 0x1bbc06387e7005e 0x4ee07e80df8a7a 0x303c25c85f1001d 0x14f40f285370b4e)) (q (w 0x2ff46078de6829f 0x119c6008edd154a 0x10f44d080bd0be2 0x71422f81a58fd2) (w 0x4a406f86a1018e 0x4ec3f487e7005e 0x1f9409d87e908f6 0x26343f540df818e))) (q (q (w 0x1f9401787e30dae 0x5d46fa8d688277 0x1fac3b08b9f0bae 0x1f9420b802f0fc6) (w 0x6920bac13b0fd2 0x4ec0ba802f0d42 0x1f9409d87e9011a 0x105c0fe87e2811b)) (q (w 0x30c065822882eb 0x1f8c23681a91342 0x56c11740c3805e 0x1fac06187d91d96) (w 0x1f6c09d87e902ea 0x31c06f87e5011a 0x23609487e7005e 0x91a061c7e71ab2)))) (q (q (q (w 0x1ffc3f080ff0462 0xbc06387e30fd6 0x1f9c06187e90252 0x2343f389c70fca) (w 0x37e11880fe8197 0x35f427a82691211 0x148c27982688277 0x69647187e882eb)) (q (w 0x1f7c0ba8e8309ea 0x1b943ff87e883cb 0x1fac1dc81e50fc2 0x23406387e50fbe) (w 0xcac2fb41e58fce 0x35a407c88390a4e 0x1f6406187e91342 0x1f7c3f587db10e2))) (q (q (w 0x31c0f287e30fca 0xbc065808d0252 0x2343ef40c38fce 0x2363f380c30dbe) (w 0x385a061c5a7001d 0x6240fc85890d76 0x32e101819b0bd2 0x4a63f586e30349)) (q (w 0x14bc02a82790d51 0x31c094808c80ab 0x2343f386dd0fce 0x18040ce8b9c811b) (w 0xa419340c78702 0xa8c1b8858713f6 0x3c2014c87f001e 0x2ec2d440f18ace))))))) (q (q (q (q (q (q (w 0xa2094c567037e 0x197459f4029935a 0x6262d4887300a2 0x19dc47189cf0d31) (w 0x6760df8d568337 0x18fc2e5860311e5 0xd0c1fa41a58c82 0xcc1b6842a83cb)) (q (w 0xe1c039818707f2 0x8dc10440338326 0x61e0f3812480e7 0x1f8a0fec3790cfd) (w 0x1f743f5802f0362 0x3f43ef87e7011a 0x6c604687dc81fb 0x57c20b890d0fd1))) (q (q (w 0x1f7c3e980fd0fca 0x8a6328869881fb 0x72a117c2230fcd 0x1f6a11bcb8d048e) (w 0x8dc117423b93a6 0x1faa11bc0fd0fce 0x125c06f86df03b6 0x75c11d81db8702)) (q (w 0x8ee04687dd0fce 0x3a6426e8d191451 0xcbc19a88851342 0x1f9c5c68d690966) (w 0x1f9c0e5808d0fba 0x3f411b822f0476 0x290a07ec7d30fca 0xcbc1f8851517ea)))) (q (q (q (w 0x99c4ee8d69066a 0x1c40198326845f 0xe46b8403381b2 0x1f7c3f387dd0396) (w 0x88c3f287e9011a 0x2f1c35842238fce 0x8dc0598032846f 0x1a4c07e8165135a)) (q (w 0xce3f382310446 0xe041118145111d 0x105c3f387dd0396 0x51604687df0896) (w 0x105c2068381111d 0x72c11181450a82 0x2343ee87df0896 0xcb43ec41458fce))) (q (q (w 0x206c3e58033069e 0x34c1a984bd04d6 0x1fac287850b0d26 0x31e41ac856b0a22) (w 0x1f740e585630446 0x51404687df0fce 0x173c2a0869e81a7 0x88c3ef814501a6)) (q (w 0x1dbc4d9875881a7 0x105c22483810f22 0xbc3f1893b09a2 0x1f7c3ee80d30896) (w 0x5163f38223011a 0x1e043be876b0aa5 0x1f646608361050e 0xcc2b18c7912b6))))) (q (q (q (q (w 0x1fac65287cb028a 0x12f420b84490072 0xbc3f1893b09a2 0x2343ef87dd01a6) (w 0x246a019c7e70446 0xe0420b888f0baa 0x105c0d240d394da 0x112449d84d10702)) (q (w 0x1f8c133841701a6 0x1f7422587e7005e 0xcc04687df0446 0x369c5c640338fca) (w 0x1f62069c02f0fc6 0x1f743f180d303b6 0x88c3f3802f011a 0xad417741458066))) (q (q (w 0x380c1dd8edd033e 0x14a414f85090a42 0x6960b384f701ea 0x6940edcc290f95) (w 0x1f843008d690656 0x269c0078b8d14da 0x168427b87d90fc2 0x72c0698a6d092e)) (q (w 0xcc3f38223028a 0x1f82019c7e501fa 0x34e3ec849901be 0x22463e8e251449) (w 0xd5c285850f0766 0x10c42668d3310ae 0xcc1c084170fb6 0x2343ee87df0446)))) (q (q (q (w 0x31a019c7e503ae 0x72c6d387d90462 0x2263f382230362 0x2243f38b8d0065) (w 0x88c11781d68113 0x2e3404687dd0112 0xce3f280330fce 0x7e40f281f702fd)) (q (w 0x240a044c0b304c6 0xcec09240c78cb2 0x25b206fc2870552 0x24043f340fd8a22) (w 0x3f43ee41458066 0x75c3f587d9011a 0x56c044810a82ff 0x36e4548813c8113))) (q (q (w 0x38c0448d9115d2 0xe0429e8dbd08f2 0x1f4c4d686770a22 0x8c43f5851116aa) (w 0xcc0aa814502fe 0x2343ee81d70fce 0x144450e40898fb6 0x27fa09ec08d0fba)) (q (w 0x240c21c89890356 0x1f741c088c50a22 0xe04063813d011a 0x2243f3802f0fc6) (w 0x223a044c08d0fba 0x2243f540c78a7e 0x1f9c36e80328113 0x3a044c089027b)))))) (q (q (q (q (q (w 0x1b743f341458882 0x142c287878e82ff 0x1f7c3748032834b 0x1faa044c0890fce) (w 0x2240eb83810246 0x2bc09e808d0fba 0x1faa019c0330fce 0x267c11a40898dc2)) (q (w 0x68c019408d850e 0x3e42fa8c2c8247 0xcc03787da827b 0x68e21b8cee80df) (w 0x1f74021801f07c9 0x10e0918033002a 0x2eda091c37b0f21 0xe7420584110762))) (q (q (w 0xab20d5c9eb066a 0x9ea0d8cdc70d9e 0xccc6048df70cfa 0x1042ca41d78c02) (w 0x1fe423a40418b26 0x64c1bb41e5886e 0x34026843f124e 0x15f46d586231abe)) (q (w 0x178405d81290cfe 0x33ea006c1bf0ace 0xabc68d404d8392 0x26e0b585270136) (w 0x27f439288a114c5 0x52c6de846f18de 0x16720b5cc9b0702 0x2340e98e230cfa)))) (q (q (q (w 0x2bfa046c481073a 0xd3c08b80a10952 0xc1c57587490f86 0x28ac0468deb0366) (w 0xa1c47883331bbe 0x216c43280cc811b 0x159c05d81290162 0xab4142816f037e)) (q (w 0x1fa401980150552 0x128c71d40a18fc6 0x33c421980c908b2 0x2843f08db306ba) (w 0x543f587e50a7a 0x10c2da87db0066 0x30a412187ca8143 0x2ec09488350bfe))) (q (q (w 0x10c3f187e50ace 0xf2c10182428163 0x9ac3a240c989f6 0x146c0648a5b0f96) (w 0x13ec3f2816701f2 0x2f405887e106ba 0x16d43ed80a10cb6 0x1fa404687d9037e)) (q (w 0x1f943f180430a7a 0xcc3ee80150fd6 0x55c41c8590811b 0x16d4066824f0fb6) (w 0x159c05d81290a4e 0x1f643f080f9037e 0xcfc2708ac30656 0x1f7400a87eb011a))))) (q (q (q (q (w 0xcc3f287e30086 0x17540fe835a811b 0xcbc4a387d90fc2 0x13845618da5023e) (w 0x1f943f1833f0cee 0x28604681eb0fd2 0x17ec10580051919 0x16142e683d51ba6)) (q (w 0x1f842b380bb01e2 0x5f40b78019031e 0x1f9414387c3024a 0x2c60f587e90fc6) (w 0x173c0b780f10fc1 0x33610b82ad0b9a 0x4a400685ff03b5 0x102c40d400d8fca))) (q (q (w 0xc4a08bc63b0c7a 0x19d433c81170bfe 0x282c20f83591ba6 0x343f085330b9e) (w 0x1f6413680cd017a 0x1f6c05087eb0162 0x11b40f580070fd2 0xcc02187e3011a)) (q (w 0x1e7c0eb400d8fca 0xccc4f2875b176e 0x372429e82871706 0x543f586010086) (w 0x343f280330fba 0x35f456b8974811b 0x195c1ce80408143 0x6c415486010ca6)))) (q (q (q (w 0x543f586011b92 0x1d9a058c7e50066 0x2843ed80b10136 0x162c3f0808d0fb2) (w 0x10c61487cb0fd2 0x1f7400a87eb0c02 0x23601987e5001a 0x19f43be88ad0fb5)) (q (w 0x30243ad84910ca2 0x37241438b8303aa 0x543f58b630c02 0x6ac020409b8066) (w 0x2d8c2b18bb50136 0x10c29e8dc9011a 0x1f7400a87eb0c02 0x10600687e50066))) (q (q (w 0x1f7400a8da70fd5 0x1baa046c7e50066 0x19ac020809b8d26 0x10601987dd002a) (w 0x1f94003879708a9 0x2860208033001a 0x1f0c5c181110249 0x10c29e8287035e)) (q (w 0x1f9400384550702 0x2840208033001a 0xaa46d18d6c8163 0xdc75640cd9936) (w 0xc041d489d90036 0xe04677840b0c06 0x36a43198ce88223 0x33405e81118222))))))))) (q (q (q (q (q (q (q (q (w 0x31ec34d84bd16ca 0x14ac2cd89470d32 0x14f405887d904da 0x11543ed83810086) (w 0xcc00687e5000e 0x3605087eb0082 0x99c01980150205 0x32020c7e5001a)) (q (w 0xc6a050c0f91d9e 0x3241138a8d169e 0x196c41c84fb064a 0x3e471980a1017a) (w 0xcc335800d03a2 0x1f6402185b50fb6 0x26c3f187e90082 0xcc33587dd002a))) (q (q (w 0x1ce421281628083 0xfc44f88335065e 0x1ce405f81628137 0xcb419881fb029a) (w 0xc3a050c1250f86 0xab42e680ef02de 0x11e2058c2171d92 0xe8475684770346)) (q (w 0x104411981dd096e 0x3a840ef8b290816 0x3261338e7f05f2 0x12f408e80290fa5) (w 0x13405880c91592 0xa8404d80a10fb2 0x56c19587e10ace 0x3b2c75082f914da)))) (q (q (q (w 0x1f9429e866b03a2 0x7ac3f487e3001a 0x10c02080070fb6 0x36542f140298066) (w 0x3e42da87070fb6 0x19ac0e8853d0356 0x21c43ec82671486 0x180461884111b92)) (q (w 0xa43ee80150fd6 0x1f94019800d0086 0x13600384548083 0x882020c0330082) (w 0x13c28487cb02d2 0x1f643f5826d1452 0x10c3ee808d002a 0xa42c5800d0fca))) (q (q (w 0x215a027c0410066 0x180c3278655190a 0x6a44058ab119ea 0x162c0068287066e) (w 0x13c1c087e50082 0x27c000408d8052 0x35a46d289d91142 0xfc46de816b0c02)) (q (w 0x61c08033000e 0x2f425e8b650221 0x31ec1c5869b0d32 0x14f4295859b128e) (w 0x1c3ed83810086 0x13c00087eb04da 0x1f9400680290082 0x604687d90066))))) (q (q (q (q (w 0x225c1dd807d19bd 0x80c07c82af064a 0x38541fd88d0801b 0x760c4801c8053) (w 0x2a845a381790ef9 0x2c843f44041942a 0x57c020404382de 0x19741ca800e8083)) (q (w 0x26b4006889701b2 0x2b343ad404f8406 0xaa41a980410ca6 0x17b402787d31cc6) (w 0x1fac03780f9033a 0x6fc1cc8033002a 0x2027c001045a 0x13c3ef407d8dce))) (q (q (w 0x2c32027cc9b00fa 0x9b4154808d850a 0x13c3f4409b8066 0x1f0c3ec81bf0136) (w 0x1f82027c7dd0fc6 0x39b41568c6f0086 0x1fac3f1804f0002 0x10e01987dd002a)) (q (w 0x145808a2b01bd 0x1fac3ef844b0666 0x2f43ee8cd3002a 0x261a002c0330086) (w 0x343e9804f8082 0x3e41cc819d0bda 0x1f7c00287d9037e 0x43f1822d19a6)))) (q (q (q (w 0x2f43ee80150fd6 0x3a02002c0330086 0x4002800d8172 0x10ea002c0330fba) (w 0x2bec504844f014a 0xa1443982a70bfe 0x8040df8ae7161a 0xcac19787d90792)) (q (w 0x138434c811f11c6 0x143f48677067e 0x43f1822d0c62 0x1f7400a87eb0086) (w 0x284c61140058066 0x8b407c819c8087 0x1410580430fb2 0x543f587e30002))) (q (q (w 0x95a002c0330fba 0x6743f080f501de 0x1f6c16c820b1472 0x1f6419783c9000e) (w 0xcfc4718da5023e 0x1f8c116863109c2 0x140f587e90002 0x1b843ef409b8066)) (q (w 0x1fa4000808f0143 0x4c225800503d6 0x23e019809b0fd6 0x8b40df826d0039) (w 0xa4067401d8c32 0x82c37087e10682 0x1f64092808f02f6 0x1fa404d87eb003a)))))) (q (q (q (q (q (w 0x1f8c002846d03d6 0x1eaa002c0010066 0x1c7c62d8003013e 0x305c1438b830ea6) (w 0x1fac00283331456 0xe01987dd002a 0x2c0400181871935 0x1fac1998a2b182e)) (q (w 0x112c01987dd002a 0x3400086e70fbe 0xe01987dd0002 0x143428988770279) (w 0x1f2c5cc87f50a12 0x1f7c02787d300f6 0x543f580010cd6 0x1b9c22587e90066))) (q (q (w 0x1f6400687e90002 0x1f7400087e90006 0x4e40f340038066 0x16343e181251456) (w 0x2be200ec333182e 0x130459787250a82 0x1f7a014c6771b72 0x2b7c152408f8b6a)) (q (w 0x287c2b1835d17ba 0x23c3ed8e471c0a 0xf2400e87d90052 0x1d5433b88e30d32) (w 0x1400086310006 0xcc3ee80150fd6 0x26e2b185748007 0x67c3c08c410b2d)))) (q (q (q (w 0x194c32b8b0d1b72 0x31410682a7050a 0xd4c50a8aa1017e 0x82c181815f1012) (w 0x1f2c0858260814b 0x1f7c05287d300f6 0x10c3ec80010dce 0x543f580050006)) (q (w 0x400687dd0066 0x3a42006c0330fba 0x162429a852f1dba 0x6dc0f0832714ca) (w 0x47458682e90fa6 0xd4c11580f902b6 0x83c05e87e1050a 0x154413684bd0b9a))) (q (q (w 0x238c6d28c6f1472 0x1f6400687e90cee 0x1fac001820b0086 0xcc00087dd002a) (w 0x1bf40ae875e8007 0x210c1a7834d01be 0x49400c8c63042a 0xa1c0d78b830f86)) (q (w 0x66a006c033000e 0x1df40148df31d4a 0x36f4471875502d6 0x1c1c0814b08de) (w 0xf1406340198066 0xe0450e8a250b46 0x36b2021c033000e 0x2684154807b818e))))) (q (q (q (q (w 0x29601980070702 0x79c69a807b094d 0x27c01980070702 0x2d0203dc043014a) (w 0x187c03d8ba3006e 0x2f42a784010776 0xde0218381014a 0x103c2688e370749)) (q (w 0x1f6c01b87e08087 0x1fac00687d904da 0x2dc00086310032 0x19ac29e849d00da) (w 0x1c22a804308da 0xcc00280030702 0xa9c19d82a8801b 0x287432c843915de))) (q (q (w 0x10c00681a510ae 0x115400c838100da 0x140018033000e 0x1fac05080010c62) (w 0x1c22a80010032 0x3601980050006 0x6633b86c51205 0x150c2a285a310ad)) (q (w 0x29c09380570752 0x2dc08580190fd6 0x1f6c1c080010a7a 0x1c22a800d0e12) (w 0xde0198003000a 0x36f40b588850335 0x22401980070296 0x3438480370fbe)))) (q (q (q (w 0x14001800708aa 0x1f82001c0010066 0x49470d816f1642 0x2eea002c0030002) (w 0x1fc10e84ed0d0e 0x17b42b385b11642 0xbac0cf82f4801b 0xa14144828b0036)) (q (w 0x5dc47b87a9055a 0x3e4719800d0fc2 0x143e587d91636 0x19ac0e880011376) (w 0x16019800300de 0x1f7a006c62b0c8d 0x1fa4002c07d000a 0x3e44d180968037))) (q (q (w 0xcac19787d90792 0x137c34c88e3023e 0x18c433581d1096a 0x6c33b80030002) (w 0xcc00a87eb0fc6 0x3c1a18bac8037 0x26b4280810512f6 0x173404186b2806f)) (q (w 0x5dc5898be90f96 0x140402980370fc2 0x1bc02787d301f2 0x21c43ec858b0002) (w 0xcc00a87eb0036 0x7440008e810006 0xcc001866b0fd2 0x2ac56440378fba))))))) (q (q (q (q (q (q (w 0x36547238272809f 0xf24014808f0fb6 0x7434c88e30fb2 0xc00086310eaa) (w 0x1fac01b86770036 0x6e01987dd002a 0x163f480050fb9 0xa9c195819f0119)) (q (w 0x9743ec834d03b2 0x1f7400a87eb10e2 0xc00d81710066 0x2c32002c0050fc6) (w 0x1f64142819f04da 0x140e38e3d12ce 0x1f7400a87eb0036 0xb62002c0330006))) (q (q (w 0x238c08f832f0792 0x26200dc4b51b4a 0x26c42dd8a6100d2 0x16c429c83f7010a) (w 0x1f8470a8a2f0ace 0x29c3e5824b02ca 0x14f405b89bb093a 0x11543ed846d0cd6)) (q (w 0x140198003000e 0x2843f180010c32 0xa146e6401d8002 0x154419587d912ce) (w 0x19dc25a84df0036 0x19ac0e8801d0fd6 0x1c22a80010c62 0x760198003000a)))) (q (q (q (w 0x1c51d804f0eb5 0x4cc39240298066 0x11bc1df813100be 0x5dc6db86be806f) (w 0x11bc3be8029006e 0xcc0038dbd0296 0x341460e40298702 0xcc0038ae70f22)) (q (w 0xde1f787750702 0x2c7c3d9879b0181 0x374c1e28b650d6e 0xe0401980071592) (w 0x6402f83be809f 0x11bc014809b0572 0xcc0038dbd0296 0x22841a640198702))) (q (q (w 0x18546c0402984aa 0xeb41e287bf0d36 0xe04027803707de 0x1d9447b40198032) (w 0x6600c827f14a6 0xa2c73f86fb1449 0x38f412e81010cb2 0x640b88e99038e)) (q (w 0x115400e83810052 0x18c40018005000e 0x2c32000c0330002 0x9bc4ed40038606) (w 0x660098578800b 0x2a2c09f81431271 0x209a00eca6310c6 0x134453340298026))))) (q (q (q (q (w 0x9b414e84c48067 0xd040674037837e 0x234470a880d07f6 0x339c6de89fc809f) (w 0x97404386f880a7 0x2a4075803f0e3e 0x23c41698385051a 0x182c0d48ad30c1a)) (q (w 0x2fea01fc33308e2 0x122037c0010646 0x3b7410480498002 0x247c315877105fa) (w 0x8f203dc0010ace 0x3e4013812b00aa 0x2c043e940558002 0x1f7c32e806f00fb))) (q (q (w 0x1b9c2f2822b1826 0x1f7400a87eb031a 0x1f72037c001003e 0x302a03fc01f034e) (w 0x13d4248886104d2 0x1f7421e807f19a6 0x1bc041c001003e 0x2184385406f8fd2)) (q (w 0x1f64043c27501f6 0x1fa400f87dd00de 0x18c030406f8002 0x18600082710372) (w 0x2c82043c001010d 0x42f2800d03c6 0x2abc04a816c801b 0x1a40e787fd047e)))) (q (q (q (w 0x19c0288c45001e 0xdc40ca8c2d0442 0xc18180f9087a 0x26a2028c001052a) (w 0x81c2b081130d46 0x30940e7859702b2 0x317c29a8c1b06f2 0x243c57884ed1d76)) (q (w 0xc0c001819f00a2 0x3e414a843d0116 0xfc3f140518002 0x1fac00f8631001a) (w 0x261a006c083002a 0x19143e980410826 0x543f5800b00a2 0x1f6401387e30a7a))) (q (q (w 0x1bc3f48001001a 0x1f7c3738082801b 0x152006c7e9001a 0x1f72020c0010c8a) (w 0x363f4801f001a 0x146000827701fd 0x11b400687e71a4a 0x19e249805080ab)) (q (w 0x334a037c0dd0be1 0x1fac0cc87df0276 0x1f9c37187e50dae 0x15602a87e9001a) (w 0x20fa006c00d0fcd 0x6d43ef408388c2 0xbc3f186e50dae 0x1543f4800d0fba)))))) (q (q (q (q (q (w 0x1a4c29e86ec801b 0x1f4a02ac6b5001a 0x1f7c3f1863712be 0x43ee800d00f6) (w 0x1ec4a487e480f7 0x156006833300aa 0x1f8c03dceb301e1 0x19dc531859f0242)) (q (w 0x4199800d031a 0x1804604405580aa 0x22e00089aa8113 0x23600081970d4d) (w 0xccc047cd870969 0x30442c0800e812b 0x1f8c3e587fd1636 0x242c01f8e1d0fa6))) (q (q (w 0x18c43ee843d0cee 0x419988630a12 0x124459c84b4812f 0x218c28480970fbe) (w 0x1f74199800d0c62 0x23a04cc33308fa 0x264199800d0c62 0x15602a833308fa)) (q (w 0x2ec07882930b09 0x40c6800d0d26 0x1edc0218762811f 0x142c4b083310c2a) (w 0x381c1c08a330a1e 0x1d3c32640438352 0xfcc59f86750f4e 0x234451781410c32)))) (q (q (q (w 0x42d8891f1c2a 0x26e1c0886e8133 0x17e02f82651add 0x31a04fcb531d4d) (w 0x87c3fa8b991c12 0x108c5c581ee8143 0x49c0b2808501a2 0x1f8c1c080a10f96)) (q (w 0x112c2b5804f049a 0x1f743ef800d0d26 0x19144a580a7002a 0x1bcc0008539031a) (w 0x1914053854f0776 0x34349806d0fa6 0x1fac00a87df093a 0x13e00087e700aa))) (q (q (w 0x28613581470699 0x3440a480b30009 0x5a4295864509ee 0x18cc11440058002) (w 0x13246778da908e6 0x102c00287d312f2 0x1f2c00b84070822 0x14f422583810142)) (q (w 0x1f943f580150fba 0x70403181f2800b 0x176c10d88cf0f96 0x17341ea85fb040a) (w 0x2ec078808f0576 0x1f9400287e30ace 0x1fac0c686930dc2 0x1540278001001a))))) (q (q (q (q (w 0x2643f1404f8fce 0x1f7416286310086 0x1f7c27187eb002a 0x15400687e7009e) (w 0x251c0518756811f 0x18143278267065a 0x26c4058ab112c2 0x543ee858b0702)) (q (w 0x17543b981228133 0x30c448d81fb05e6 0x251a050c32d04be 0x2963c087570cf2) (w 0x28c03581e50e49 0x284208840b014a 0x99c17c8331065a 0x1f7404c853d0896))) (q (q (w 0x1f943f387eb002a 0x1fac027808f0dc2 0x13e02a800d0ad6 0x15614c80d5057d) (w 0x152035c00100dd 0x30fc0ba40558002 0x1f62037c4911372 0x6f44304087810e)) (q (w 0x9d4385826d05da 0x23e000800d0fb2 0x168c1f68c750d31 0xd44ec8d150caa) (w 0x218450e8381144a 0x9d438580e30fc6 0x343ec808f004e 0xd600080870fba)))) (q (q (q (w 0x17ac3e980410f95 0x2634076806d0fca 0x343f187eb0fbe 0x9c3ee8035002a) (w 0x1ba020c0010fb2 0x124403587d915ae 0x10602787dd0082 0x177a037c04f0fb1)) (q (w 0x1c943d98dd30966 0x104c60f864b0efa 0xeec2a383df1c12 0x15ac322854f0802) (w 0xd43f18381001a 0x127405b8001004e 0x13c037846d0fbe 0x1c92043c00d0082))) (q (q (w 0x52c6de846f15f2 0x3b2a047c381183e 0x104c04787eb0dc2 0x9c3f180010016) (w 0x3403780870002 0xd6020804f006a 0x7c40fa824118cd 0x10600081bd04ea)) (q (w 0x414a81c301d1 0xd601a87e6809f 0x1424037cc0f0185 0x2754473833310c6) (w 0x1ac00685bd0002 0x2243f24087806a 0x21c044c7d90fc6 0xd4017800d0cee)))))))) (q (q (q (q (w 0x1f940a784b2810f 0x12c403387eb0fbe 0x1ba033c035010e 0x1ac03383b902ea) (w 0xd42258d2d0fba 0x1ae028803480cf 0x1fcc1b58c2b0b05 0x4006869312ae)) (q (w 0x1f2c030875c80df 0x30dc5cc87e50fa6 0x3c19980390a22 0x6342aa861100aa) (w 0xbc3f18277038a 0x401a84970fbe 0x191455587d280c3 0x1b743f2806f082e))) (q (q (w 0x1f643ef80610fd6 0x6342aa8067001a 0x1ac24b8277038a 0x1f8a030c001006a) (w 0x19c057802f118a 0x222035c03500c2 0x3433b8035005e 0x12c401a406b80d6)) (q (w 0x24c0e6809e80df 0x14e4017807707f2 0x3c042c08502ca 0x25140458057011a) (w 0xeec3f287eb0f96 0x14f4322854f0802 0x26c071805f0702 0xd4030806b00de)))) (q (q (q (w 0x1f4a043c00100ce 0x3404387e505ae 0xd44e4806b00de 0xd401787e300d6) (w 0xd403584b080df 0xef404283ba810f 0x3c019893b1aa2 0x13c432280a70116)) (q (w 0x180c3e9808d0ed6 0x32a4555805700ba 0x1f941338417128a 0x38c07380e5010e) (w 0xe0402f809b0f96 0x125c3f187eb0fbe 0xbc033800d00de 0x40358061006a))) (q (q (w 0x104007400d8fb2 0x15ec0c682c900aa 0x401a8e29052a 0x3a019c035038a) (w 0xd1c44c80ef10d2 0x1560008e29052a 0x1a5c39b80830605 0x15ec2de89171792)) (w 0x3401a8e29052a 0x5d8002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,968374537145385126),(2,4868335442274028359873104062111784),(3,8120885333),(5,12281348129),(6,15369674934),(9,17114497145),(10,17114521721),(11,3800421136335905292304),(12,1139528367697019001),(13,4686036006255144394796),(14,38388006967742992052863020),(15,139102516093015),(16,66498779058382577106346063),(17,5132046385739697410853281790525572),(19,127008962437172),(20,116556689252436),(22,9187446939737511731252),(23,2040039),(24,563012083211083817),(25,125908377067560),(26,16644874453),(27,8523220001608115888168),(28,572019281996030039),(29,62568294459168825069862952),(30,38387453439304047811526660),(31,4685977454511112249385),(32,8560140531147125874728),(33,311998672964313383041000464425),(34,8781690626611434561671),(36,124259512541371),(38,8322490455),(39,104465886994567),(40,136904567357480),(41,38387195256955056685531180),(42,140204444147844),(44,9408825852231861542964),(46,16175112405),(49,79723788034088),(50,79723788017704),(52,75325540171817),(54,8389402653),(57,56221397012697277078241320),(58,16980582512),(59,77077212075463599038013581),(61,8523427176536958017576),(62,85770430586935),(63,1139542662154199161),(71,4686036001306335084576),(74,4686036006254137499689),(75,596751478921483769512664162345),(77,463918594066292758),(78,62568405139633267327148072),(83,140202431127709),(86,1148557008301646037),(89,80274080735272),(90,2576175541549400078886664677982240),(91,10470006881),(93,128108608659496),(101,5152328796552643912338376981061672),(105,75263897376242563205742632),(107,77076658781231627568717876),(109,118761685901447),(110,117107988668468),(112,116558702747783),(118,69825901371471),(125,968374534258720808),(126,572013784035156023),(133,15033565217),(134,4685909869177600213021),(135,572019281995743270),(139,4169459615997037740090),(141,139104865656919),(143,8523849775),(147,8892312514568165326888),(150,8043753310768690602117),(151,14429438073),(154,119989651124386389173518340),(155,1085487370991141009),(158,9150593988936689303735),(162,8412688192238989131908),(164,77077138351537698848776244),(170,136905372803112),(191,17114734712),(192,1035897740867674153),(193,192968183365676),(194,95118829191208),(197,90718635196456),(198,125905154768936),(200,95118829854772),(203,125905155432500),(205,38388006891177951573426204),(208,309521886191364394121423077420),(210,311994743623349234970693132364),(213,4685981958111410962479),(219,100617059360808),(221,127005338427432),(222,100616522227752),(223,127005875298344),(226,136904835899432),(229,2039910),(231,1035923583015108649),(235,866596415063967041108595884087),(244,68727060865060),(246,140204511453359),(252,8560118009300698333224),(255,69520577152638178315796614),(264,5111761501465224958596606862622853),(268,972895731307323525),(274,9187446923794593243177),(277,132506789388328),(278,132506789404712),(284,6789226075724599763065),(290,17114800252),(296,1148544910317723688),(297,138552692973661),(300,30239724142609),(301,9408879910273146044456),(304,3020161041),(305,132503030603816),(310,105015642398841),(311,97318524297256),(314,101717106917416),(315,136901613223976),(318,68010231787098102293971092),(320,1026939476591665204),(321,55531042119757),(327,116558702551133),(328,47834259185671),(330,12282388532),(331,12550823988),(343,139102919516317),(344,8117540287062052216884),(347,314474553411859560761043623998),(349,8560320698773867495464),(350,846777896961998900),(351,828760198978109492),(352,846774597487591476),(353,846777896022474804),(356,1031427681042202664),(362,76171182081801544971772082),(364,21104030011617511733188256700440100908),(369,702630268930662497),(370,69822255308820556687548456),(377,33551454981412405790564396),(381,136351858475049),(383,584377824689692690899568074804),(385,12819292332),(387,69822948237338),(389,8560320664684242632789),(390,14362312789),(392,8449626711987856973876),(395,62126031274025),(396,103916399468596),(400,1139511322648936488),(401,139100905775156),(404,9408969982263881269300),(416,17114325164),(434,16979255381),(435,846779546632224820),(439,1031444175261311109),(449,10469777470),(454,1044961022799651021),(463,574473397053855650222317936692),(474,38388006891177951707627582),(475,68916741670855888661094548),(481,563017030140936269),(511,66498779274586697919266868),(512,986407079945412756),(521,3020234784),(522,563003284902903825),(526,3959873568),(528,347126566516451552226332029501004892479540),(534,314473645758187589614835433527),(547,9334881264242776244252),(554,68177841807444),(597,1026889442101305385),(598,38386973846481628467372061),(600,16712081534),(601,7583637536),(602,572025879669817406),(617,85770296574049),(641,139103053660317),(642,1135030266232471759),(643,623994625845600194305648066696),(665,131956697178180),(694,7674566190327542120583),(701,8449568153646620778548),(704,7933059331675972051077),(719,68727664525357),(726,41875550220003123672669302643074596997),(730,123709488275639),(732,41875347291908033343314801680727457833),(739,1121500773101895732),(757,572025878662987793),(763,69521425955105634350530710),(764,846777896961876020),(766,9408771827179080302737),(787,69521425955105635424428166),(788,534855084593230303423527796868),(789,1085494519158989007),(790,631422265490741918531276832820),(795,1013428127953821748),(802,117108525670452),(804,1130506872912248884),(820,534855084593077150245509193829),(833,508962287793840169),(839,62128917299232),(840,53332153065504),(843,1121500773102043188),(846,140201894207663),(848,1148544363515281623),(850,968378385838825650),(863,314474552710833739215743172652),(869,1121499673590276148),(872,55531511914532),(891,53332622876701),(895,9408839379524223475862),(896,213858904293420),(901,8449437548705657290792),(904,828757449729155124),(908,314470925601283958557255327788),(910,3186967),(914,3320765255823988736044),(922,57430765657770606170251351),(923,828762946817654836),(925,69826572116009),(931,574461306762619314506298589224),(934,596759038729724023150413791284),(936,9334881264244320411700),(941,222105241501740),(942,103915527053364),(948,1121496923536261172),(950,307042983466207710022134759492),(956,3285319),(958,222657145061452),(959,463926292795285545),(960,217709342736460),(963,16980385904),(965,76473450493252543580897332),(966,108310284738645),(967,311994743623349231121865490508),(970,1085494519158833261),(972,828762947891413044),(977,81922609283100),(988,139100905914420),(992,828762948495392820),(995,56631157809239),(996,68727060865041),(998,563012082607071261),(1014,138551150108828),(1017,1022418281489924148),(1018,6510313489),(1019,9335025395928627650612),(1021,53332018831392),(1022,118208037281844),(1027,8117535783463230349364),(1037,4169369527510876241969),(1042,1121512863770214484),(1067,56631157776466),(1069,9335097462319832735908),(1070,564567156693471044645457993780),(1071,7859141735599918260276),(1072,117107988676660),(1073,69827377741886),(1076,1121500773101920308),(1077,69825297276990),(1078,9408812373322977894598),(1082,572024230469492798),(1084,86321663098932),(1085,8449437548707335872564),(1088,33854018585810625662386222),(1091,8449437545957482864692),(1092,55531511914578),(1096,3542202753600629358668),(1101,828760198038405174),(1106,69827176415287),(1108,563012082606932016),(1113,125352849416305),(1115,959370087072161844),(1116,9408924942419383951412),(1119,121510330744989),(1120,105015844151461),(1122,4685936918815998140457),(1130,486444291267928132),(1136,76473819184913245789143092),(1137,8523849820),(1139,136901613240372),(1144,69822679760934),(1148,1148513574035103796),(1149,1139527816062410804),(1150,1022439175701061830),(1154,1139511871331786804),(1155,1130504672546816052),(1157,68727664812061),(1167,1085494519158644788),(1170,8117540287063797243956),(1177,138546988720213),(1178,136905372631137),(1179,62128917282848),(1180,69827377856604),(1182,4685981958111746252841),(1185,62125158744072),(1186,62128917102600),(1194,222855504344242878904793227270),(1196,81919790981188),(1199,38388006922706447633989661),(1208,8322211925),(1215,8214690364031415881901383115702304),(1217,69826572312617),(1222,572019281996029993),(1236,1126024165952250003),(1238,117110270566547),(1245,6509895697),(1247,69827377741879),(1248,572025878663061559),(1252,16711139424),(1256,631422265453848430383857705012),(1268,8523409190731657134287),(1274,69827377668125),(1280,14362288213),(1285,68727664943205),(1288,66497856775238581174181940),(1290,53331481591837),(1308,69827377799213),(1309,572025878663061551),(1310,9335043396577402855492),(1311,16980386006),(1329,69827377872958),(1333,69822142816288),(1349,69825498669118),(1355,7674638256168252833927),(1360,572010485097168925),(1361,572010485097603104),(1363,1121528812594511956),(1377,69827377897573),(1381,1040453574210543748),(1386,968374535333134468),(1387,118209782145156),(1389,68726255427661),(1397,8523595835),(1403,68727664844845),(1404,8523309088),(1408,69825498374173),(1409,68725651120160),(1414,968378385771675814),(1418,572024229395554366),(1419,69826370822199),(1421,1085494518219399313),(1427,68726255525973),(1432,50583642480708),(1433,9335115471767049961629),(1436,67103352950395507508174889),(1437,8412688192243149996164),(1442,12483657775),(1445,1121517267924459668),(1450,68725987065885),(1457,572019281996062765),(1465,53331616104480),(1466,56631627210784),(1467,68726255534157),(1470,463924644199129120),(1479,572019281996062807),(1499,572019281996005438),(1507,100615448576132),(1523,8560320698774942154901),(1527,990910679573217413),(1529,131949918609449),(1539,34087612186641),(1540,69827176546359),(1541,999917878962176135),(1544,1040453574143393927),(1545,9335137996365948010660),(1552,62129655373872),(1562,72845344589573134576918664),(1571,1139542655241158743),(1577,70126220505421030774784055),(1578,1139548160517439581),(1581,10256777048639016419346),(1596,563012082607079492),(1612,828762948495523990),(1620,62129789739056),(1645,1126026365982359730),(1661,855785096552431751),(1665,563012082607071317),(1672,999917878961578119),(1676,38386900045993434027507756),(1679,53332622811168),(1686,136903760986196),(1689,50583374045252),(1717,53330877685777),(1719,463901001410486280),(1720,16980582526),(1729,1121514519011033236),(1733,10773132750418941878293),(1736,572013783833829438),(1740,68726725238869),(1742,1004372540053184550),(1746,8523849836),(1747,572025879736934455),(1753,55531042127892),(1757,68726255476821),(1764,8523726907),(1766,855785096552529959),(1769,8389492795),(1774,563012082741321813),(1775,7583809581),(1778,8523276320),(1787,572019281995808830),(1796,68725986926624),(1797,240189082819664412155060797484),(1808,623997044287548752973023338705),(1812,136901614297140),(1816,52232909922372),(1821,37480242601799905253621788),(1835,12027736550504988786756),(1841,10469777441),(1843,222105241460768),(1849,968375087236694163),(1856,16980516960),(1858,116562259910788),(1860,572010482681323537),(1867,13429788191944442880044),(1874,51131451678741),(1885,139103053717710),(1903,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751003 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2c1a8832b0b8d 0x15ec3f282670002 0xd402e8e29052a 0x36000800d0066) (w 0xce0008c5505fd 0x197401983230705 0xce00085e51826 0xcc3f482530615)) (q (w 0x1f6c00987eb0666 0x63400687e70fb2 0x1bc2019c0010456 0xcc00687e70026) (w 0x367459c40338a7a 0x12b201ac3330352 0x1760af8a151542 0x1e3426687951271))) (q (q (w 0x1874599405f8fd2 0x17c28185e50f16 0xd43f1862b123e 0x4c3f5807d093e) (w 0x1f9c3ec87db0fba 0x4019853d001a 0x4c3f5803317e6 0xce3f387d9001a)) (q (w 0x1f643f589c10099 0xce019800d0026 0x143c285805b12a9 0x215c6b7809b1a66) (w 0xd64b884cd0862 0x18b2019c0330fcd 0x1f6a02dc00102ca 0x1d43f4405f801a)))) (q (q (q (w 0x238a033c03300c3 0x19c349800d04a6 0x19e3f280330962 0x1ae000831906cd) (w 0x4006839f0585 0xd54267895880df 0x160c2c487d30fe6 0x71403786ad0646)) (q (w 0x43f4818d04ee 0x17c033802f0302 0xcc3f48d710066 0x133449b80668107) (w 0x1ba042c05f0106 0x40c68277038a 0x1ff405981f880df 0x19cc3ae849904de))) (q (q (w 0x63413b81c500de 0x15b2037c001001a 0x1dc1dd8663071a 0x14dc07b80db1816) (w 0x21b434e8148810f 0x1c41b781ff0a0a 0x21e400781970422 0x1a843fe800d010e)) (q (w 0x23f42c240878002 0x25140cb802506f2 0x21c02b8d1100d2 0x429b86310a7a) (w 0x21e0d48942804b 0x56c01786710049 0x398c085806f0d26 0x19bc29e803300ce))))) (q (q (q (q (w 0x388421040258066 0x24404983491182 0x20437f807702ae 0x429b800d01ee) (w 0x65c06b85ac8113 0x22443c800f00b2 0xd0202cc0010ffa 0x198c0498e850622)) (q (w 0x20403b85f70776 0x2407b80db1816 0xbc3508537001a 0x35c31340778002) (w 0x1dc0078197110e 0x429b87fd005e 0x15c01280590cda 0x26343ee87eb010e))) (q (q (w 0x42c0378267006a 0x20c34987e31cc6 0xbc29e808502b6 0x17c03386310066) (w 0xce74080258fb2 0xafa01ac0010321 0x438840578002 0x19e00082bc80b3)) (q (w 0xb0a037c0010581 0x432240778002 0x21600080dc8107 0xa5a043c0010529) (w 0x419140898002 0x23600086968117 0x239a048c0010e6d 0x43a840938002)))) (q (q (q (w 0x26e000875c8133 0x1b2a04fc0010ed1 0x43dc40a18002 0x29600087c08147) (w 0x1ff2054c0010fed 0x419440ab8002 0x2c60008806815f 0xa0205cc00110b9)) (q (w 0x442f40bd8002 0x3060008868817f 0x21ea061c0010bf1 0x444340c58002) (w 0x32600088b8818f 0x1e8a066c00111c1 0x447c40cf8002 0x356000890481a3))) (q (q (w 0x18da06bc001088d 0x445b40d98002 0x37e000886081bb 0x1d32013c001004d) (w 0x43cc40e38002 0x39e000890681cb 0x2492074c001123d 0x447d40eb8002)) (q (w 0x3fe0008e2881e3 0x21e2080c0010561 0x44e841038002 0x4460008a10820b) (w 0xaea089c0010291 0x413b411d8002 0x48e000818c8243 0x192201ec0010079)))))) (q (q (q (q (q (w 0x40c541258002 0x2e000800a8253 0x612095c00104e9 0x416441318002) (w 0x4e6000870a8267 0xffa09dc0010641 0x46c5413f8002 0x3ee00080fa8283)) (q (w 0xc5a016c0010059 0xcc3f240018002 0x15ac15b40338fd2 0x3400987eb0cee) (w 0x1f9c00987eb0666 0x3401287df0dd2 0x1f9a019c05f0066 0xcc3f241438dd2))) (q (q (w 0x1260248b448067 0x1fa20a3c0250fbd 0x12439241498dce 0x36646e983bb09ae) (w 0x17342f383ed1272 0x17fc071859f137e 0x159c006833314c6 0x1f74315867701d2)) (q (w 0x1f9c37080070fd6 0x17c0a487e3005e 0xce3f281470066 0x12633e84a10d81) (w 0x1f62071c49500a1 0x126402840338066 0x3a5c2294051801a 0x10441ab87ad0c76)))) (q (q (q (w 0xdf40d687250e02 0x37dc08786510cfa 0x2c5c1998ddf10ea 0x17c019856b0c02) (w 0xa1403740e98fc6 0x67c0dd88f10146 0x4401e85ff0b52 0x2f9c42d835506e6)) (q (w 0x3a42b380bb023a 0x17c3f48123001a 0x446d387e28023 0x48c008807b0066) (w 0x4439d80328023 0xa601488228023 0x34019c0130fd5 0x272201ec7e70022))) (q (q (w 0x46008803d004a 0x1f62012c0330fcd 0x8ac3f240118022 0x1fa405181b70e8e) (w 0x4cc0958123010e 0x3e404640338022 0xf606582090612 0x1f9c03dc26d0d49)) (q (w 0x2ee008812b010e 0x1fb405d86dd0079 0x1f94067822b022a 0x4cc013800d01f6) (w 0x1a4c008812b0272 0x1ba406940338066 0xcc50087e70fca 0xb14006856b00be))))) (q (q (q (q (w 0x29405140338022 0x6dc05182d4807b 0xf2065c1c50e8e 0x4cc09587e901f2) (w 0x32c01ec0bb0022 0x4ac0998123010e 0xce00880330c62 0xce01980e30079)) (q (w 0x280201ec05f061a 0x2ee3f3805f0066 0xce05d803300a1 0x4e406789f50fd5) (w 0x4cc020803d00be 0x71401986df0246 0xce008812b0176 0x4401ec00b0965))) (q (q (w 0x2c1a740418066 0xcbc73340518022 0x3b43fd877d00a2 0x4400587df1546) (w 0x9c3f1805f0066 0x3401240518022 0x5243f2405180a2 0x682020c04100a2)) (q (w 0x15ac57c8a6b0826 0xcc008805f0016 0x4416280010cee 0x10400680250066) (w 0x38406283028003 0x2940e78011001a 0x106046809101ca 0x3fc019802701f2)))) (q (q (q (w 0x2082028c0110002 0x102046c00d154e 0x4407f8033004e 0x14602887dc8083) (w 0x25c428884cd0a91 0x31c5aa87ee8177 0x3bc40e800f0a22 0x10441286e901ea)) (q (w 0x21c0068821011a 0x4400080ff00a2 0x1ba405d87de801b 0x3400880010016) (w 0x2020c7e500a2 0x16e2046c0410962 0x24050c0a1018e 0x2344278055068e))) (q (q (w 0x3fc00683650082 0x9c04380510002 0x1662006c0330022 0xd441c0832b1b9a) (w 0x9c04387e30c02 0x407f803304ce 0x440058051001a 0xd1c07a80a0801b)) (q (w 0xb143f5889b00aa 0x3fc0198027010e 0x17c1b280110002 0x49a000c00d00a2) (w 0x20403181510212 0x1602006c16501ee 0x594006800f013a 0x14242f587cb04c6))))))) (q (q (q (q (q (q (w 0x1f4c05589bf162a 0x19dc199890b0fca 0x3792008c2fb0fd2 0x140404580b902b6) (w 0x421e801100fa 0x9e078807c8023 0x194038806b00e5 0x34007812900b2)) (q (w 0x144c2f587cb02ca 0x2ac43180970a12 0x1fa433b890b0fa6 0xccc00887e5004e) (w 0x363ee87db0fb2 0x46704897f0eb5 0x404585010171 0x3600687de804f))) (q (q (w 0x4ac07d80df0121 0x5946b587ca8067 0x1404058802706aa 0x4343e94027887a) (w 0x9e0058a6b004e 0x19dc57b8af90021 0xcc53580270fd2 0x407c800b0fc2)) (q (w 0x15a013c7db0023 0x32019c0850252 0x363ef87dd004e 0x173c6ef8dd30039) (w 0x7403f87e8803b 0x18c43ec87e10666 0x1f6c3f3800d0002 0x443ef400d8fbe)))) (q (q (q (w 0x363ee87db001a 0x379408580b3024d 0x1f4c0558933055e 0x1f6400687e51602) (w 0xfc19984b48023 0x1e40888022803b 0x59458d83bb0a06 0x1f2c3f1808b055e)) (q (w 0x743f487e500fa 0x342258e89007e 0x463ec80010022 0x36cc328842d10d5) (w 0xccc26c80491d4a 0x316c38e873c803b 0x196421a82130282 0x114c22c88d50da2))) (q (q (w 0x2b6c1da402386ba 0x1de472b40279b76 0x146471d879d0506 0x28f44528c0907da) (w 0xd7419984bd0092 0x4600887de807f 0x1ad400886310de1 0x35c03d87e88023)) (q (w 0x10607d812b010e 0x1fa4174813b0605 0x21c020806d01f2 0x1bdc3e940418256) (w 0x1db444086bc8093 0xd743478b73147a 0x133412987e10116 0x112c2a48d1f097a))))) (q (q (q (q (w 0x146000800b1546 0x10bc1d2853f1111 0x4f4244835d06f2 0x14428487e1093e) (w 0x2c53580f90896 0x1743e940518002 0x10402880490a26 0x3a006c011001a)) (q (w 0x1f7a008c0d50132 0x363ee87e7001a 0x37c007812900ed 0xf5c54b404181ba) (w 0x400483751dbe 0xd8c2e888d48013 0x1f8459387e88093 0x55409086731a5a))) (q (q (w 0x4a456a40518002 0x3ec081809f0122 0x14400640558242 0x1fa433b84d280a3) (w 0x1ad402886ee80af 0x43f040518fbe 0x2d2c07b80de80b3 0x3aec06d804080bb)) (q (w 0x1f94334805d0d5e 0x124c371802f0fc6 0x16400687dd0242 0x19d443a404180a2) (w 0x2a2c40d405d8d66 0x140c1ef8ca91b92 0x15cc2e685d100ba 0x1f641ae86010666)))) (q (q (q (w 0x158c04587db0fca 0x1f74371805500b2 0x1f8c020800d00a2 0x24da02ac00d005e) (w 0x398c3ed87d3099e 0x14402086e30fca 0x1063ef8055001a 0x10f424980831675)) (q (w 0x301c3e540518002 0x1f6428383330216 0x86401580410fca 0x1446c183b7005a) (w 0x10f404180a901d6 0xae000800d0926 0x124c043802d0c51 0xac03a8056805b))) (q (q (w 0x24d43f2402b801a 0x73a015c02b001a 0x39404880a501c2 0xac3ef405181f2) (w 0x1f8449e87e28057 0x10402ac02f0002 0x43a02bc02b001a 0x304072832b033e)) (q (w 0x1fa404c801115ae 0x89401687db1a06 0x24c3f087e30fb2 0x104006802f00ae) (w 0x142008c0010056 0xbc3ec8225005a 0xac02a80930022 0x1f743ef800d0082)))))) (q (q (q (q (q (w 0x32008c0fd001b 0x8b4629402b9382 0x46c006881f0666 0x344b887e90022) (w 0x44623884a8023 0x344e0800d0fd2 0xb602687e68023 0xf0c0294041801a)) (q (w 0x1444431832f1472 0x43f080518cee 0x21c095823880a7 0x14c3f187d9037e) (w 0x156195886280a7 0x3402080530fcd 0x6dc64c40118022 0x6f467d40538256))) (q (q (w 0x18400840578256 0x1cd2015c02b00bb 0x1f8c3ec808700aa 0x48401785110fc2) (w 0x174008800d0002 0x104c05a40118056 0x144433b83c31476 0x14457b82d88057)) (q (w 0xac00588131b4a 0x270451d8aeb0786 0x433b800d0a22 0x3642015c0410022) (w 0x1f6404387350656 0x1f843f188c50126 0xbc008800d0a22 0x162008c0010056)))) (q (q (q (w 0xae02080111586 0x1f8c00880390019 0x363ef802b005e 0x2fc4d68bc700a5) (w 0x1f72008c0870066 0x14f44af87d301b2 0x1fa425a8333001a 0xae00683330f0e)) (q (w 0x1f643ee85b50019 0x1e1c006402b8056 0xa3c47140398fd2 0x14f419980268083) (w 0xe402c87db001a 0xd403740278056 0x82404d8103001e 0x55c08382490096))) (q (q (w 0x59c0558153161a 0x21c13680f90a4e 0x1f7402080270fb2 0x9e006802b0072) (w 0x3401381430fc9 0x3340df8cda804f 0x3c22280f31ce6 0x4ac07d813b0186)) (q (w 0x28a015c001010e 0x4ec0158003036e 0x9f45f74003810e 0x304456589e901be) (w 0xae248843d0a4e 0x1c29e81150335 0xc1a01ac04d001a 0x12d435f80398232))))) (q (q (q (q (w 0x1f4c47184dd069e 0x145c28a859f006a 0x1f64199805910c6 0x9c02686770256) (w 0x26fc28a819a806b 0x4427b87d90042 0x1f6c29e81150106 0x46026800d000e)) (q (w 0x26fc1a780391a31 0x8608f84dd0666 0x3c35f80370fc5 0x9b40198af900ae) (w 0x843ec80870016 0x1f4c47184dd0992 0x1f6c33b8af70022 0x16401a8007009a))) (q (q (w 0x9a008c7e7004e 0x2540134021809a 0x2bdc047801a806b 0x9c02c800b0cee) (w 0x6c01a87d88037 0x463f380110042 0x1f9400886e90019 0x224401f80488023)) (q (w 0x229443a86071c62 0x1f6c1ae8a3d1812 0x1f4c06c808b09f6 0x14f41998a3f0fc2) (w 0x43f48011001a 0x60c0eb401b8fb2 0x2edc5b181ab1b92 0xccc006853d0c02)))) (q (q (q (w 0x260c44840218022 0x8c59886830e32 0xd7400e804908a6 0x843f1802b0fb6) (w 0x14f41998a3f0fc2 0x6c3f48011001a 0x4445987d90002 0x12cc001400d8002)) (q (w 0x3400580110fba 0xc45987e88007 0x134001c0010022 0x2c56180108017) (w 0x2e3c008400b80b2 0x1f9a001c0590006 0xc0e5400b8016 0x4bc3ee40038016))) (q (q (w 0x363f3800b8006 0x9843924011805a 0x2c0c705401b8982 0x2df420a801b0a92) (w 0x5842b1841d16ea 0x1e3c0d287c6803b 0x7400b8409082e 0x5e001856316ee)) (q (w 0x1f7c3f586e10009 0x1c0148011002e 0x1f640018059001a 0x7c00c40058fce) (w 0xc3f4800b08da 0x3c05789a8802f 0x6dc0de80bf01be 0xcc13687eb05ce)))))))) (q (q (q (q (q (w 0x6600180870256 0x2c00c80070051 0x142c58569002e 0x163f380030002) (w 0x1f72003c0030fd5 0x96400d401d802a 0x1fd420a8691083a 0x6e29e87cb0216)) (q (w 0x44c068803b117d 0x6c12880b302ca 0x5429e849d017a 0x143f1801f0fd2) (w 0x8600080130106 0x1f243e582510225 0x1f7c27b86e10fca 0x1f843e980830042))) (q (q (w 0x7c3f480050fc6 0x400380130016 0xfb423940218fb2 0x45c09a878106f6) (w 0x374c32886790522 0x173c505835906c2 0x1f8437087e50a66 0x84002806d0fbe)) (q (w 0x4c005801f0fd2 0x1f9c3ec8001000e 0x212400c80128043 0xb9400080030ad2) (w 0x140958087002e 0x96c42240138042 0x21c095801310a6 0x1600180050042)))) (q (q (q (w 0x7b445f40138dae 0x2241048469002f 0x1dc03381310cce 0x4fa00cc121024a) (w 0x7a200bc0e7002e 0x6404d801702de 0x1f3463c87d306aa 0x1f8401787e30ac6)) (q (w 0x1f6c3ef80130fd2 0x48400386dd0fca 0xb8a00bc001000a 0x1fa43ef80170106) (w 0x1b743f287db0026 0x43f08005000e 0x4e00380050dbe 0x4c6ee82450009))) (q (q (w 0x1b743f187e10fca 0x4002802f000e 0x11ac004800e800b 0x2600080bd0202) (w 0x512007c9bb0009 0x22fc0968113009e 0x40418401068e 0x16c61a81368027)) (q (w 0x5e05381650192 0x51459d80470089 0x6c3f440198002 0x6200dc01f0fbe) (w 0x2430c88bf020a 0x5c17d849d0fc6 0x20c00d81650192 0x1f4c00280150cd6))))) (q (q (q (w 0x7c3f4806d0086 0x1400387df003a 0x1c0bf87d90006 0x17f407a80688013) (w 0x59400b8013020a 0x1274136800f0f96 0x1f7c00a86d90fd2 0x1152007c0050cd6)) (q (w 0x1f7c007800b016e 0x1f6c003800902fe 0x1b8400340098fca 0xbca004c7e50012) (w 0x2e0f4834d02e6 0x1fa400386d70021 0x99c4548058801f 0x1f7c0028009082e))) (q (q (w 0x12ac002400f801e 0x2b400340018002 0x2a008c7e9147e 0x173c6108dd30efe) (w 0x14008803104ce 0x2400680590fb2 0x2e0018029001e 0x2c004803d0009)) (q (w 0x3c36f8006800b 0xc012844b000a 0x1600386dd0007 0x1f7c3f280010489) (w 0x1b7c00280070006 0x3000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h100 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4033,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1998 101),Z2811⟩,⟨(R u79 Z331 79),(R Z1233 u96 96),Z2207,(R u57 Z3124 57)⟩,⟨(R (R Z642 u5 5) u15 15),(R u21 Z1458 21),Z2374,Z3323⟩,⟨(R Z906 u17 17),(R u36 Z1773 36),(R Z2588 u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4120,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),Z2046,Z2841⟩,⟨(R u1 Z411 1),(R Z1282 u81 81),(R u37 Z2278 37),(R u128 Z3186 128)⟩,⟨(R (R Z696 u30 30) u142 142),Z1544,(R u79 Z2412 79),Z3425⟩,⟨Z941,(R u36 Z1825 36),Z2632,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4146,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),(R u121 Z2100 121),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z466,(R Z1339 u122 122),Z2332,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z761 79),(R u79 Z1595 79),Z2439,Z3491⟩,⟨Z972,(R u37 Z1907 37),Z2688,Z3854⟩⟩,⟨⟨(R Z162 u12 12),(R u32 Z1196 32),Z2158,(R u121 Z2941 121)⟩,⟨(R Z507 u76 76),Z1378,Z2351,(R u128 Z3298 128)⟩,⟨(R u32 Z797 32),(R u36 Z1728 36),Z2488,Z3551⟩,⟨Z1017,(R u37 Z1959 37),(R Z2777 u53 53),(R (R Z3932 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4048,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2016 36),Z2815⟩,⟨(R u79 Z344 79),(R u57 Z1242 57),(R Z2219 u123 123),(R u121 Z3138 121)⟩,⟨(R u79 Z648 79),(R u85 Z1475 85),Z2382,Z3328⟩,⟨Z922,Z1783,(R Z2593 u122 122),Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4124,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,Z2057,Z2852⟩,⟨(R u1 Z420 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2291 37),Z3193⟩,⟨Z704,(R Z1550 u96 96),(R u79 Z2417 79),Z3443⟩,⟨Z945,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z2642 u123 123),Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4153,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1167 85),(R Z2112 u97 97),(R u128 Z2896 128)⟩,⟨Z478,Z1355,Z2339,(R u128 Z3241 128)⟩,⟨(R u79 Z766 79),(R u79 Z1599 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3500⟩,⟨Z982,(R u37 Z1913 37),(R Z2698 u100 100),Z3872⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1201,(R Z2168 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1390 u123 123),Z2356,(R u128 Z3307 128)⟩,⟨(R u79 Z812 79),(R Z1737 u33 33),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3611⟩,⟨Z1030,(R u37 Z1970 37),Z2792,(R (R Z3938 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4056,Z35,Z35⟩,(R u21 Z1082 21),(R u36 Z2023 36),(R Z2827 u53 53)⟩,⟨Z400,(R u57 Z1254 57),Z2250,(R Z3155 u117 117)⟩,⟨(R u79 Z660 79),(R u85 Z1488 85),Z2388,Z3378⟩,⟨Z926,Z1808,Z2613,Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),(R u57 Z2067 57),Z2859⟩,⟨(R u65 Z440 65),Z1319,(R u101 Z2311 101),Z3204⟩,⟨Z720,(R u32 Z1558 32),(R u79 Z2424 79),Z3469⟩,⟨(R Z957 u17 17),(R u37 Z1879 37),Z2674,Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4165,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,Z2135,(R u57 Z2924 57)⟩,⟨Z491,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2343,Z3252⟩,⟨(R u79 Z772 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2472,Z3506⟩,⟨Z989,(R u101 Z1934 101),Z2765,Z3914⟩⟩,⟨⟨Z284,Z1215,Z2188,(R u128 Z3097 128)⟩,⟨(R u79 Z551 79),Z1422,Z2365,(R u128 (R Z3315 u96 96) 128)⟩,⟨Z894,Z1758,Z2560,Z3635⟩,⟨Z1037,(R Z1983 u167 167),Z2796,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4063,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),(R u36 Z2029 36),Z2837⟩,⟨Z404,(R u121 Z1271 121),(R (R Z2271 u76 76) u100 100),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z675,Z1532,(R Z2404 u15 15),Z3418⟩,⟨(R Z930 u81 81),(R (R Z1813 u97 97) u100 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1143 21),(R u57 Z2080 57),Z2875⟩,⟨(R u65 Z450 65),Z1328,(R u101 Z2322 101),Z3227⟩,⟨(R u79 Z753 79),Z1571,(R u79 Z2428 79),Z3473⟩,⟨Z968,(R u101 Z1895 101),Z2680,Z3821⟩⟩,⟨⟨(R u36 Z148 36),(R u32 Z1190 32),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z503,Z1370,Z2347,(R u128 Z3292 128)⟩,⟨(R u79 Z776 79),(R u36 Z1724 36),(R u128 Z2477 128),Z3522⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1939 101),Z2769,(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨Z288,Z1224,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨(R u79 Z557 79),(R (R Z1441 u76 76) u96 96),Z2370,Z3319⟩,⟨Z899,Z1765,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3647⟩,⟨Z1041,(R u101 Z1988 101),(R Z2802 u117 117),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4034,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R u101 Z2000 101),Z2812⟩,⟨(R u79 Z334 79),(R Z1234 u96 96),Z2211,(R Z3129 u53 53)⟩,⟨(R (R Z644 u5 5) u15 15),(R u21 Z1461 21),Z2375,Z3325⟩,⟨(R Z908 u17 17),(R u36 Z1774 36),(R Z2589 u122 122),Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4121,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),Z2047,Z2849⟩,⟨(R u1 Z414 1),Z1288,(R u37 Z2284 37),(R u128 Z3187 128)⟩,⟨Z698,Z1545,Z2413,Z3427⟩,⟨Z942,(R u36 Z1831 36),Z2636,Z3757⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4147,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1158 85),(R u121 Z2102 121),(R u128 Z2887 128)⟩,⟨Z469,(R Z1340 u122 122),Z2333,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z762 79),(R u79 Z1596 79),Z2444,Z3493⟩,⟨Z979,(R u37 Z1908 37),Z2691,Z3866⟩⟩,⟨⟨Z173,(R u32 Z1197 32),(R Z2164 u122 122),(R u121 Z2942 121)⟩,⟨Z512,Z1381,Z2352,(R u128 Z3301 128)⟩,⟨(R (R Z799 u12 12) u15 15),Z1729,(R u57 Z2490 57),Z3557⟩,⟨Z1020,(R u37 Z1960 37),(R Z2778 u53 53),(R (R Z3933 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4049,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u36 Z2017 36),Z2823⟩,⟨(R u79 Z346 79),(R u57 Z1245 57),(R Z2220 u123 123),(R u121 Z3143 121)⟩,⟨Z651,(R u85 Z1481 85),Z2383,Z3351⟩,⟨Z923,Z1784,Z2594,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4125,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R Z2058 u100 100),(R Z2855 u117 117)⟩,⟨(R Z429 u137 137),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2299 u173 173),(R u128 Z3198 128)⟩,⟨Z705,Z1553,(R u79 Z2418 79),Z3446⟩,⟨Z946,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z2644 u123 123),Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4162,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),Z2117,(R u128 Z2900 128)⟩,⟨Z479,Z1358,Z2340,(R u128 Z3245 128)⟩,⟨(R u79 Z767 79),(R u32 Z1614 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3501⟩,⟨(R Z983 u81 81),(R Z1931 u166 166),(R Z2699 u100 100),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u32 Z1202 32),(R Z2169 u122 122),Z3052⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1391 u123 123),Z2359,(R u128 (R Z3312 u96 96) 128)⟩,⟨Z818,Z1755,Z2541,Z3612⟩,⟨Z1033,(R u37 Z1971 37),Z2793,(R (R Z3939 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4057,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),Z2025,(R Z2829 u53 53)⟩,⟨Z401,(R Z1256 u17 17),Z2252,Z3158⟩,⟨(R Z669 u69 69),(R u85 Z1490 85),Z2390,Z3412⟩,⟨Z927,Z1809,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3745⟩⟩,⟨⟨⟨Z87,Z4134,Z87,Z87⟩,(R u21 Z1140 21),(R u57 Z2070 57),Z2862⟩,⟨(R u65 Z441 65),Z1320,(R u101 Z2316 101),(R Z3209 u122 122)⟩,⟨Z721,(R u32 Z1560 32),Z2425,Z3470⟩,⟨(R Z959 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2675,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4166,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨Z492,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2344,Z3257⟩,⟨(R u79 Z773 79),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R u128 Z2473 128),Z3517⟩,⟨Z990,(R u101 Z1936 101),Z2766,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨Z285,Z1218,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3102 u122 122) u123 123)⟩,⟨Z554,Z1424,Z2366,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z896,(R (R Z1760 u97 97) u100 100),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3639⟩,⟨Z1038,(R u101 Z1985 101),Z2797,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1106 85),(R u36 Z2030 36),Z2838⟩,⟨Z405,(R u121 Z1274 121),(R (R Z2273 u76 76) u100 100),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z682,Z1533,(R Z2406 u15 15),Z3420⟩,⟨(R Z932 u81 81),(R (R Z1814 u97 97) u100 100),Z2626,Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4141,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),(R Z2086 u33 33),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z455,(R Z1336 u122 122),Z2325,Z3231⟩,⟨(R u79 Z755 79),(R Z1579 u15 15),Z2429,Z3475⟩,⟨Z969,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2682,Z3823⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1191 32),Z2152,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z504,Z1372,Z2348,(R u128 Z3293 128)⟩,⟨Z777,(R u36 Z1725 36),(R u128 Z2478 128),Z3524⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1941 101),Z2770,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨Z290,Z1227,Z2200,(R u57 Z3112 57)⟩,⟨Z558,(R (R Z1445 u76 76) u96 96),Z2371,Z3320⟩,⟨Z901,(R u36 Z1770 36),Z2580,Z3649⟩,⟨(R u21 Z1044 21),(R u101 Z1995 101),(R Z2803 u117 117),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4043,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),Z2009,Z2813⟩,⟨(R u79 Z335 79),Z1235,Z2214,(R u121 Z3132 121)⟩,⟨(R u79 Z645 79),(R u21 Z1462 21),Z2376,Z3326⟩,⟨Z920,(R u36 Z1775 36),(R Z2591 u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4122,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),Z2052,Z2850⟩,⟨(R u1 Z415 1),Z1296,(R u37 Z2287 37),(R u128 Z3188 128)⟩,⟨Z701,Z1546,Z2414,Z3428⟩,⟨Z943,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2639,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R u121 Z2106 121),Z2889⟩,⟨Z476,Z1341,Z2335,(R u128 Z3239 128)⟩,⟨(R u79 Z763 79),Z1597,Z2450,Z3495⟩,⟨Z980,(R u37 Z1910 37),(R Z2696 u100 100),Z3868⟩⟩,⟨⟨Z179,(R u32 Z1199 32),(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨Z528,Z1384,Z2353,(R u128 Z3302 128)⟩,⟨(R u79 Z805 79),Z1730,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3560⟩,⟨Z1026,(R u37 Z1961 37),Z2790,(R (R Z3936 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),Z2019,Z2824⟩,⟨(R Z349 u69 69),(R u57 Z1248 57),(R Z2221 u123 123),(R u121 Z3144 121)⟩,⟨(R u79 Z656 79),(R u85 Z1482 85),Z2385,Z3352⟩,⟨Z924,Z1785,Z2607,Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4129,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R Z2060 u100 100),(R Z2856 u117 117)⟩,⟨(R u65 Z434 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u101 Z2304 101),(R u128 Z3199 128)⟩,⟨Z718,(R u32 Z1554 32),Z2420,Z3447⟩,⟨Z954,(R u37 Z1873 37),(R Z2645 u123 123),Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4163,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),Z2122,Z2908⟩,⟨(R Z480 u12 12),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2341,(R u128 Z3246 128)⟩,⟨(R u79 Z769 79),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3503⟩,⟨(R Z984 u81 81),(R u101 Z1932 101),Z2753,Z3900⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1205,Z2170,(R u128 Z3095 128)⟩,⟨(R (R Z537 u12 12) u15 15),(R Z1392 u123 123),Z2361,(R u128 (R Z3313 u96 96) 128)⟩,⟨(R (R Z829 u76 76) u96 96),Z1756,Z2547,Z3613⟩,⟨Z1035,(R u37 Z1972 37),Z2794,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4058,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1086 21),Z2026,(R Z2830 u53 53)⟩,⟨Z402,(R u121 Z1265 121),Z2255,Z3166⟩,⟨Z671,(R u85 Z1493 85),Z2394,Z3415⟩,⟨Z928,Z1810,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨Z88,Z4137,Z88,Z88⟩,(R u21 Z1141 21),(R u57 Z2074 57),Z2863⟩,⟨(R u65 Z447 65),Z1325,(R u101 Z2317 101),Z3211⟩,⟨Z722,(R u32 Z1562 32),(R u79 Z2426 79),Z3471⟩,⟨(R Z962 u17 17),(R u101 Z1889 101),Z2677,Z3817⟩⟩,⟨⟨⟨Z139,Z4167,Z139,Z139⟩,(R u32 Z1187 32),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨Z495,(R (R Z1367 u59 59) u155 155),Z2345,(R Z3263 u123 123)⟩,⟨(R u79 Z774 79),Z1712,Z2474,Z3519⟩,⟨Z992,(R u101 Z1937 101),Z2767,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨Z286,Z1220,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩,⟨(R u79 Z555 79),Z1429,Z2367,Z3317⟩,⟨Z897,(R (R Z1761 u97 97) u100 100),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3641⟩,⟨Z1039,(R u101 Z1986 101),Z2798,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),Z2031,Z2839⟩,⟨Z406,(R u121 Z1277 121),(R (R Z2274 u76 76) u100 100),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z684,Z1536,(R Z2408 u15 15),Z3422⟩,⟨(R Z934 u81 81),(R u36 Z1819 36),Z2627,Z3754⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4144,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u151 151),(R u121 Z2093 121),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z459,(R Z1337 u122 122),Z2329,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z756 79),(R u79 Z1591 79),Z2435,Z3488⟩,⟨Z970,Z1905,Z2684,Z3824⟩⟩,⟨⟨(R u36 Z157 36),(R u32 Z1193 32),Z2154,(R u121 Z2939 121)⟩,⟨Z505,Z1373,Z2349,(R u128 Z3295 128)⟩,⟨(R u32 Z791 32),(R u36 Z1726 36),(R u128 Z2480 128),Z3525⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1957,Z2771,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨Z293,(R Z1230 u96 96),Z2201,(R u57 Z3117 57)⟩,⟨Z618,(R (R Z1446 u76 76) u96 96),Z2372,Z3321⟩,⟨Z903,(R u36 Z1771 36),Z2583,Z3661⟩,⟨(R u21 Z1046 21),(R u101 Z1996 101),(R Z2804 u117 117),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4046,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1066 85),Z2011,Z2814⟩,⟨(R u79 Z343 79),(R u57 Z1239 57),(R Z2217 u123 123),(R u121 Z3137 121)⟩,⟨(R u79 Z647 79),(R (R Z1470 u30 30) u157 157),Z2379,Z3327⟩,⟨Z921,Z1782,(R Z2592 u122 122),Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4123,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1112 85),Z2053,Z2851⟩,⟨(R u1 Z417 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2290 37),Z3192⟩,⟨Z703,(R Z1548 u96 96),(R u79 Z2415 79),Z3430⟩,⟨Z944,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2641 u123 123),Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R u128 Z2894 128)⟩,⟨Z477,Z1352,Z2336,(R u128 Z3240 128)⟩,⟨(R u79 Z764 79),(R u79 Z1598 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3496⟩,⟨Z981,(R u37 Z1911 37),(R Z2697 u100 100),Z3871⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u32 Z1200 32),(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨Z532,(R Z1389 u123 123),Z2354,(R u128 Z3304 128)⟩,⟨(R u79 Z807 79),Z1732,(R u121 Z2516 121),Z3610⟩,⟨Z1029,(R u37 Z1969 37),Z2791,(R (R Z3937 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4055,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1080 21),(R u36 Z2022 36),Z2826⟩,⟨Z385,(R u57 Z1251 57),(R Z2222 u123 123),(R u121 Z3150 121)⟩,⟨(R u79 Z657 79),(R u85 Z1484 85),Z2387,Z3359⟩,⟨Z925,(R Z1791 u33 33),Z2610,Z3703⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4132,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),Z2064,(R Z2858 u117 117)⟩,⟨(R u65 Z437 65),Z1317,(R u101 Z2310 101),(R u128 Z3200 128)⟩,⟨Z719,(R u32 Z1557 32),(R u79 Z2421 79),Z3449⟩,⟨Z956,(R u37 Z1875 37),(R Z2646 u123 123),Z3811⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4164,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1171 85),Z2124,(R u57 Z2923 57)⟩,⟨(R Z481 u12 12),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2342,Z3251⟩,⟨(R u79 Z771 79),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R u128 Z2467 128),Z3505⟩,⟨(R Z985 u81 81),(R u101 Z1933 101),Z2764,Z3908⟩⟩,⟨⟨(R Z268 u5 5),Z1214,Z2183,(R u128 Z3096 128)⟩,⟨(R u79 Z550 79),(R Z1393 u123 123),Z2362,(R u128 (R Z3314 u96 96) 128)⟩,⟨Z883,Z1757,Z2548,Z3632⟩,⟨Z1036,(R u37 Z1974 37),Z2795,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4061,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u36 Z2028 36),(R Z2832 u53 53)⟩,⟨Z403,(R u121 Z1268 121),Z2261,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z672,Z1496,Z2399,Z3417⟩,⟨Z929,Z1811,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3747⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4139,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),(R u57 Z2076 57),Z2869⟩,⟨(R u65 Z449 65),Z1326,(R u101 Z2320 101),Z3225⟩,⟨Z723,Z1566,(R u79 Z2427 79),Z3472⟩,⟨Z967,(R u101 Z1891 101),Z2678,Z3820⟩⟩,⟨⟨Z141,Z1189,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨Z502,Z1369,Z2346,(R u128 Z3291 128)⟩,⟨(R u79 Z775 79),(R u36 Z1723 36),(R u128 Z2475 128),Z3521⟩,⟨Z995,(R u101 Z1938 101),Z2768,(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨Z287,Z1221,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨(R u79 Z556 79),Z1435,Z2368,Z3318⟩,⟨Z898,(R (R Z1762 u97 97) u100 100),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3644⟩,⟨Z1040,(R u101 Z1987 101),Z2799,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4117,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),Z2035,Z2840⟩,⟨(R u1 Z408 1),(R u121 Z1280 121),(R (R Z2275 u76 76) u100 100),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z692 u30 30) u142 142),Z1543,Z2409,Z3424⟩,⟨Z936,(R u36 Z1822 36),Z2630,Z3755⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4145,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),(R u121 Z2096 121),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z465,(R Z1338 u122 122),Z2330,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z757 79),Z1592,Z2437,Z3489⟩,⟨Z971,(R u37 Z1906 37),Z2686,Z3825⟩⟩,⟨⟨(R u36 Z160 36),Z1195,Z2156,(R u121 Z2940 121)⟩,⟨(R Z506 u76 76),Z1375,Z2350,(R u128 Z3296 128)⟩,⟨(R u32 Z793 32),(R u36 Z1727 36),Z2483,Z3547⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1958,(R Z2776 u53 53),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1232 u96 96),Z2205,(R u57 Z3118 57)⟩,⟨(R (R Z640 u5 5) u15 15),Z1447,Z2373,Z3322⟩,⟨(R Z904 u17 17),(R u36 Z1772 36),Z2586,Z3663⟩,⟨(R u21 Z1050 21),(R u101 Z1997 101),Z2806,Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
