import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659958689846) (lf 57349) (lf 57349)) (lf 3288702989) (lf 1540282755446259734) (lf 3522821)) (node (lf 86321394720901) (lf 846777897163456660) (lf 69825364418639) (lf 3506487)) (node (lf 14429642887) (lf 175926021685296) (lf 16712016103) (lf 3514795)) (node (lf 99517413531813) (lf 14832771277) (lf 2089143) (lf 98966515908636))) (node (node (node (lf 4630585349) (lf 17047249022) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 14832853147) (lf 3473689)) (node (lf 10035389090457605750796) (lf 136351858475188) (lf 17114587351) (lf 3547567)) (node (lf 14698373275) (lf 55531042021381) (lf 68726792429613) (lf 3539303)) (node (lf 30239724199943) (lf 16040730831) (lf 2072701) (lf 12080930868))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 3288703017) (lf 68725718556749) (lf 3309863)) (node (lf 46732801122323) (lf 68723570860061) (lf 9445746397716005126304) (lf 3244363)) (node (lf 8117414157133615939732) (lf 12027736550504854511622) (lf 13503584176538449985582) (lf 3449251)) (node (lf 26940786663433) (lf 15101206733) (lf 69827243532351) (lf 2031779))) (node (node (node (lf 73735) (lf 15772467302) (lf 73735) (lf 73735)) (lf 92484965266054652776169490) (lf 139103322218701) (lf 3211569)) (node (lf 117110136348821) (lf 139100905906333) (lf 129757943210148) (lf 3473751)) (node (lf 811043) (lf 1679555) (lf 1153052362329948336) (lf 3506559)) (node (lf 483375) (lf 1531274456545656852) (lf 17249018081) (lf 138549740404776)))) (node (node (node (node (lf 1335429) (lf 12214689846) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 136904298930391) (lf 3293453)) (node (lf 112711552868493) (lf 34638307581975) (lf 123710025195735) (lf 3440955)) (node (lf 18790662164) (lf 21475344432) (lf 136904835899561) (lf 3342691)) (node (lf 99517413499013) (lf 13758931085) (lf 17249018089) (lf 117658213859356))) (node (node (node (lf 4630814725) (lf 126458065109076) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 53332555817045) (lf 3244315)) (node (lf 7674638256168252850316) (lf 4094124083) (lf 53332690051153) (lf 3342661)) (node (lf 10478164980977407000588) (lf 125908377182341) (lf 16980484325) (lf 3342701)) (node (lf 88859811084653856798556166) (lf 8781650092566125265038) (lf 1711436586065690684) (lf 14227767331))) (node (node (node (lf 2617434119) (lf 15033262176) (lf 2617434119) (lf 2617434119)) (lf 11879702697) (lf 105180088500219139439820828) (lf 3424553)) (node (lf 3556941829) (lf 4094009373) (lf 13060772241828668530722) (lf 3178833)) (node (lf 999887088542466190) (lf 5436399685) (lf 17114718415) (lf 3375485)) (node (lf 1333091880732508168) (lf 1008921229322190992) (lf 1720444884831944766) (lf 17046986878))) (node (node (node (lf 2751537157) (lf 2031723) (lf 2751537157) (lf 2751537157)) (lf 33538661720085) (lf 121510330736797) (lf 3227955)) (node (lf 1237015) (lf 4228341815) (lf 1892455) (lf 3178845)) (node (lf 29140078370853) (lf 1794243) (lf 1007699) (lf 98965710602256)) (node (lf 1417379) (lf 121510330671253) (lf 3195139) (lf 116560312827956)))) (node (node (node (node (lf 1597575) (lf 139650191573046) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 136354476007638) (lf 3457297)) (node (lf 96216999387271) (lf 1396149973036613654) (lf 140202833862871) (lf 3309885)) (node (lf 1270046982634954770) (lf 1613893) (lf 893035) (lf 3457381)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 16711884985) (lf 10469859356))) (node (node (node (lf 11074084997) (lf 138552693194836) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 51133398294557) (lf 3490077)) (node (lf 1812127763) (lf 12819341499) (lf 1585320401457348688) (lf 3375433)) (node (lf 121506840682651) (lf 1630279) (lf 16980484269) (lf 3309935)) (node (lf 127005338443943) (lf 6510223437) (lf 141304224522429) (lf 15033172003))) (node (node (node (lf 11208302727) (lf 139653010145376) (lf 11208302727) (lf 11208302727)) (lf 11879686289) (lf 139103322218715) (lf 3162411)) (node (lf 46732801187861) (lf 68723570810909) (lf 1603340847750594596) (lf 3391829)) (node (lf 999903581216882830) (lf 1477224662940811272) (lf 17248936145) (lf 3473789)) (node (lf 6789194545579406164104) (lf 6107619411) (lf 17249067261) (lf 116559507521576))) (node (node (node (lf 335881) (lf 17046683755) (lf 335881) (lf 335881)) (lf 1387141674136010772) (lf 9298167940976811278492) (lf 3424565)) (node (lf 5838659591) (lf 8523341871) (lf 1612349146651181126) (lf 3277151)) (node (lf 55528894308389) (lf 6241787981) (lf 679987) (lf 117657408552976)) (node (lf 1532079) (lf 120960574849172) (lf 3293443) (lf 126455917625396)))) (node (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 6376087635) (lf 3277079)) (node (lf 13892968591) (lf 136901614297269) (lf 17114603743) (lf 3440961)) (node (lf 12550643867) (lf 6778691653) (lf 1941739) (lf 3408231)) (node (lf 56628003282983) (lf 7449731143) (lf 8389615675) (lf 139648446742556))) (node (node (node (lf 11074183301) (lf 126458199326806) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 53332555767837) (lf 3309861)) (node (lf 1220629) (lf 4094124085) (lf 141302345474257) (lf 3490121)) (node (lf 103914654638229) (lf 5839052807) (lf 69826438291535) (lf 3391859)) (node (lf 8486322024707295297670) (lf 12396644407632502292496) (lf 140754468700348) (lf 15435874339))) (node (node (node (lf 7305658333200028598407) (lf 16644866148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3959857203) (lf 139103053766813) (lf 3309867)) (node (lf 117108525670547) (lf 139100906021021) (lf 130307766132933) (lf 3539285)) (node (lf 123705863938193) (lf 745549) (lf 17248690353) (lf 3383707)) (node (lf 8560118009301034123400) (lf 51132995510293) (lf 17249067233) (lf 126455112319016))) (node (node (node (lf 1155085) (lf 139654889193596) (lf 1155085) (lf 1155085)) (lf 103366442524836) (lf 53332690001999) (lf 3359031)) (node (lf 10256777044238822162438) (lf 17114325179) (lf 13208364209366475784230) (lf 3408225)) (node (lf 88253503491431971867082756) (lf 7315497029) (lf 2040023) (lf 16644177936)) (node (lf 1053944579064430754) (lf 52232641372183) (lf 3449251) (lf 138550545711156))))) (node (node (node (node (node (lf 1161947396767268868) (lf 123157516910646) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 7315267629) (lf 999917878962077846) (lf 3547567)) (node (lf 112709673787525) (lf 1499191) (lf 12913153249393756520526) (lf 3522871)) (node (lf 14429905047) (lf 175926021685296) (lf 15638257833) (lf 3539297)) (node (lf 99517145063557) (lf 15906513101) (lf 1892567) (lf 100066027552796))) (node (node (node (lf 2483134469) (lf 117661971955796) (lf 2483134469) (lf 2483134469)) (lf 7449485359) (lf 14967070875) (lf 3490073)) (node (lf 10035389090457605750792) (lf 136351858475176) (lf 17114587343) (lf 3178821)) (node (lf 1286173) (lf 11953940565911115702276) (lf 68726792233005) (lf 3178861)) (node (lf 56628540203047) (lf 14027448463) (lf 68727732019293) (lf 12214255651))) (node (node (node (lf 1543577607) (lf 139652339056726) (lf 1543577607) (lf 1543577607)) (lf 3288702993) (lf 51132995575837) (lf 3326247)) (node (lf 1946329093) (lf 4094074925) (lf 9445746397715736690848) (lf 3260747)) (node (lf 8117414157133615890572) (lf 1035945575865442498) (lf 17114718439) (lf 3187075)) (node (lf 26940786647049) (lf 123709085556881) (lf 69826438225983) (lf 16912449571))) (node (node (node (lf 2751537159) (lf 16644882534) (lf 2751537159) (lf 2751537159)) (lf 1482805) (lf 123709890863261) (lf 3244337)) (node (lf 117110136283269) (lf 1135011022429913260) (lf 127558718357668) (lf 3490135)) (node (lf 1351843) (lf 1794253) (lf 1153052362061512880) (lf 3539327)) (node (lf 876603) (lf 121510599237829) (lf 1157564759124410592) (lf 139649252048936)))) (node (node (node (node (lf 1597573) (lf 15772074038) (lf 1597573) (lf 1597573)) (lf 7315234829) (lf 136904298930389) (lf 3326221)) (node (lf 918828892453707908) (lf 1396149973036711974) (lf 140202833862875) (lf 3522875)) (node (lf 153933104447496) (lf 21475328048) (lf 16712016041) (lf 3375461)) (node (lf 125906229502117) (lf 15906480269) (lf 17249018073) (lf 123155772080156))) (node (node (node (lf 78582687194285503361908741) (lf 14227955796) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228243471) (lf 68725987057755) (lf 3293467)) (node (lf 7674638256168252850312) (lf 8254890043) (lf 1585320401457348688) (lf 3211591)) (node (lf 10478164998020038606868) (lf 954875284410613892) (lf 15906676941) (lf 3211631)) (node (lf 88859811120685952352403462) (lf 1712209) (lf 1711436586065559612) (lf 14228414548))) (node (node (node (lf 4764917767) (lf 15772418144) (lf 4764917767) (lf 4764917767)) (lf 11879702673) (lf 105181121531399715726917660) (lf 3457321)) (node (lf 5704425477) (lf 8389107757) (lf 1876069) (lf 3211601)) (node (lf 999903581619568790) (lf 4765294601) (lf 17114718383) (lf 3391869)) (node (lf 1333091880732491784) (lf 5839167571) (lf 1720444884026638398) (lf 98967321215016))) (node (node (node (lf 2751602697) (lf 2031851) (lf 2751602697) (lf 2751602697)) (lf 1387141674136125476) (lf 139103053717661) (lf 3277107)) (node (lf 3691175955) (lf 8523341883) (lf 61029808365639) (lf 3277149)) (node (lf 24741763391493) (lf 1053962173398220994) (lf 1007667) (lf 100065222246416)) (node (lf 1532077) (lf 120960776315076) (lf 3227907) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 136354476007636) (lf 3522833)) (node (lf 11745239183) (lf 11437260579116744491030) (lf 15101321431) (lf 3350935)) (node (lf 1270064574820999186) (lf 5704884293) (lf 909419) (lf 3506533)) (node (lf 8412526040113556504708) (lf 6376005711) (lf 1153058409375531192) (lf 15771861020))) (node (node (node (lf 13221568645) (lf 139652204838996) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 68725718605853) (lf 3522845)) (node (lf 3422740499) (lf 12685107355) (lf 193520556818512) (lf 3408201)) (node (lf 103914386186381) (lf 5839118407) (lf 139104127590605) (lf 3342703)) (node (lf 100616656707719) (lf 5436448785) (lf 139104127525053) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 126459138850916) (lf 13355786375) (lf 13355786375)) (lf 11879653521) (lf 123709890977949) (lf 3195179)) (node (lf 46732801122309) (lf 95509714816837451367415836) (lf 1603336999258325028) (lf 3424597)) (node (lf 10805813393) (lf 180324605132808) (lf 17248919761) (lf 3506557)) (node (lf 8560118009301034123428) (lf 5839151123) (lf 141304359002337) (lf 117659019165736))) (node (node (node (lf 92918464454791) (lf 17047576702) (lf 92918464454791) (lf 92918464454791)) (lf 103916265447589) (lf 1826911) (lf 3473717)) (node (lf 5838921751) (lf 69823216705591) (lf 1612349146651181094) (lf 3293535)) (node (lf 55528088969221) (lf 7315529805) (lf 1666398938913718322) (lf 123154966773776)) (node (lf 1925295) (lf 990910679573102740) (lf 3326211) (lf 12080472116)))) (node (node (node (node (lf 872488965) (lf 15436636262) (lf 872488965) (lf 872488965)) (lf 15906218125) (lf 8255168603) (lf 3375385)) (node (lf 1187857) (lf 136901614297257) (lf 14967070935) (lf 3473729)) (node (lf 14698127515) (lf 5704818693) (lf 1958123) (lf 3424615)) (node (lf 30239321546759) (lf 7449862223) (lf 8523833435) (lf 11274616867))) (node (node (node (lf 13221666949) (lf 14362173526) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 68725987057741) (lf 3326245)) (node (lf 1946329107) (lf 4094124061) (lf 9445746397716005191888) (lf 3539273)) (node (lf 121508719730829) (lf 6912794631) (lf 69826438291503) (lf 3506547)) (node (lf 1384489) (lf 15101206735) (lf 139104060407996) (lf 15436374118))) (node (node (node (lf 1122313) (lf 138553766936676) (lf 1122313) (lf 1122313)) (lf 3557187603) (lf 123709890928845) (lf 3326251)) (node (lf 117110136283283) (lf 103915996946589) (lf 128108474179749) (lf 3359063)) (node (lf 303139) (lf 745551) (lf 1153052362330144976) (lf 3408255)) (node (lf 8560118009301034107016) (lf 1531274456545771588) (lf 17249050873) (lf 11275165736))) (node (node (lf 42333143965709) (lf 103366442524820) (lf 69825498701911) (lf 3408183)) (node (lf 12282159251) (lf 12819292335) (lf 1071984270166769830) (lf 3440993)) (node (lf 88255274414894044227608610) (lf 7315628109) (lf 2039991) (lf 139647641436176)) (node (lf 1417261) (lf 1540282755446358086) (lf 3457285) (lf 139650057355316))))) (node (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 123709622509781) (lf 3383707)) (node (lf 95118293082253) (lf 34638307680295) (lf 12913288357932669026382) (lf 3359035)) (node (lf 963870385950048390) (lf 21475344444) (lf 16712016101) (lf 3228003)) (node (lf 125906229469349) (lf 14832738501) (lf 1892535) (lf 13087506460))) (node (node (node (lf 2483200005) (lf 123159530176596) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 122060556427418) (lf 3522841)) (node (lf 10035389090457605734408) (lf 1531963) (lf 9371954918371161194702) (lf 3227973)) (node (lf 51131384569877) (lf 125908377247941) (lf 13429720636300764741676) (lf 3244397)) (node (lf 56628540137479) (lf 16040845519) (lf 68726792364093) (lf 12215148598))) (node (node (node (lf 2617319431) (lf 125359358771296) (lf 2617319431) (lf 2617319431)) (lf 3288670225) (lf 68725718556701) (lf 3375401)) (node (lf 3557007381) (lf 4094074909) (lf 9445746396616225063072) (lf 3293515)) (node (lf 10805797015) (lf 963883583311200390) (lf 16040911055) (lf 3219847)) (node (lf 1333091880732508196) (lf 14027432081) (lf 1720444884832075870) (lf 16912769148))) (node (node (node (lf 2751537157) (lf 138553901154406) (lf 2751537157) (lf 2751537157)) (lf 33538661834789) (lf 139103322218653) (lf 3309873)) (node (lf 810733704834072708) (lf 1135011022429847708) (lf 129757741613220) (lf 3539287)) (node (lf 1368227) (lf 1695939) (lf 1153051262549885104) (lf 10939924496)) (node (lf 10994736881380318609442) (lf 121510599237781) (lf 3162371) (lf 100067638165556)))) (node (node (node (node (lf 1204359) (lf 16644489270) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 123159866687700) (lf 3211535)) (node (lf 1216014783430647814) (lf 1396149973036711958) (lf 15101321435) (lf 3244349)) (node (lf 18790662152) (lf 1614019) (lf 1117020816129425576) (lf 3391845)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 17249018041) (lf 125354795368476))) (node (node (node (lf 9463472261) (lf 15772319828) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 53332555816989) (lf 3326235)) (node (lf 7674638256168252833928) (lf 4228341811) (lf 1585320401457348688) (lf 3227975)) (node (lf 10478164998020038557708) (lf 1026932878448541828) (lf 15906676909) (lf 3244399)) (node (lf 100617059377319) (lf 6510223439) (lf 14020088513050138345532) (lf 14362001443))) (node (node (node (lf 4765048839) (lf 16644833376) (lf 4765048839) (lf 4765048839)) (lf 97318390276241) (lf 105181121517887267174711324) (lf 3506473)) (node (lf 5704687637) (lf 8389107741) (lf 55531981545509) (lf 3342673)) (node (lf 999903581619568782) (lf 5436399625) (lf 16040714415) (lf 3416479)) (node (lf 101716705222821) (lf 6107603027) (lf 1153061708313116862) (lf 100066832859176))) (node (node (node (lf 139273) (lf 16912449643) (lf 139273) (lf 139273)) (lf 1387141674136125460) (lf 139103053652125) (lf 3375413)) (node (lf 5838659603) (lf 4228309039) (lf 61029808365607) (lf 3342685)) (node (lf 55528357437477) (lf 1679437) (lf 811091) (lf 13087408144)) (node (lf 1925293) (lf 120960776315028) (lf 3252619) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 1794139) (lf 3277077)) (node (lf 13892722831) (lf 855785096552431766) (lf 140202833862863) (lf 3375425)) (node (lf 1270064576834265106) (lf 6778626117) (lf 876643) (lf 3539301)) (node (lf 1368103) (lf 7449747535) (lf 8523849851) (lf 16644276252))) (node (node (node (lf 11074117765) (lf 123159664394326) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 53332555767885) (lf 3178789)) (node (lf 10403094675) (lf 104466222637210) (lf 193520556802128) (lf 3424585)) (node (lf 121506572230797) (lf 6912860231) (lf 9298226494919463764140) (lf 3482023)) (node (lf 127005875314855) (lf 53331750395921) (lf 140754468831452) (lf 15301640227))) (node (node (node (lf 13355835527) (lf 15301697636) (lf 13355835527) (lf 13355835527)) (lf 797232803100295312) (lf 139103053766869) (lf 3244331)) (node (lf 83418980840616371454885892) (lf 103916399665309) (lf 13134568224772871192612) (lf 3473749)) (node (lf 15100813469) (lf 180325276237832) (lf 17248919729) (lf 3539325)) (node (lf 8560081976655523119240) (lf 1744981) (lf 17249067257) (lf 123156577386536))) (node (node (node (lf 92918464454789) (lf 16913465468) (lf 92918464454789) (lf 92918464454789)) (lf 103916265447573) (lf 53332690034775) (lf 3506485)) (node (lf 47832446984211) (lf 69823216672815) (lf 1612345298024710182) (lf 3318163)) (node (lf 55528894341157) (lf 5436448781) (lf 2089209) (lf 126453501706256)) (node (lf 1532067) (lf 1761367) (lf 3350935) (lf 15772057652)))) (node (node (node (node (lf 1409359877) (lf 2031811) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 104576584825608357357961242) (lf 3408153)) (node (lf 44533509398537) (lf 136901614280873) (lf 17114587355) (lf 3506497)) (node (lf 120409073885339) (lf 6778560517) (lf 1941613) (lf 3457383)) (node (lf 56628540153895) (lf 7449731087) (lf 8523833403) (lf 11275624488))) (node (node (node (lf 13221798021) (lf 15772336214) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 53332555702301) (lf 3211559)) (node (lf 3556941843) (lf 8389107771) (lf 8302034753247350751392) (lf 3162443)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 69826438094895) (lf 3539315)) (node (lf 26940786663461) (lf 123709085573265) (lf 1153060608667254972) (lf 1925283))) (node (node (node (lf 1140924423) (lf 139653278580836) (lf 1140924423) (lf 1140924423)) (lf 3959873587) (lf 139103322218709) (lf 3457327)) (node (lf 99516339626117) (lf 139100905971885) (lf 130307497435301) (lf 3408215)) (node (lf 319523) (lf 1486246157188972620) (lf 1153052362330144944) (lf 3441023)) (node (lf 385069) (lf 1531274456545771540) (lf 141304224751841) (lf 15771959336))) (node (node (lf 9887797121270329483268) (lf 101167217803412) (lf 69825498701903) (lf 3424567)) (node (lf 14429642899) (lf 17114325175) (lf 15638257893) (lf 3473761)) (node (lf 88255274378863047984037892) (lf 7315496973) (lf 2089191) (lf 10940022812)) (node (lf 3288703013) (lf 1540282755446358038) (lf 3490053) (lf 13087719478))))) (node (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (lf 3020201997) (lf 136903762043093) (lf 3244301)) (node (lf 112710479126669) (lf 30239992635415) (lf 12913288357382577635406) (lf 3391803)) (node (lf 1543675913) (lf 175926021685296) (lf 15638241449) (lf 3309923)) (node (lf 125905424130181) (lf 15906480325) (lf 1761463) (lf 116558702215196))) (node (node (node (lf 4630683653) (lf 125358553464916) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 1810525) (lf 3162395)) (node (lf 114909770817679) (lf 4228358203) (lf 1843297) (lf 3293509)) (node (lf 10478020865789331144716) (lf 117111747289221) (lf 13429788191944845393964) (lf 3309933)) (node (lf 88858040197222780681601030) (lf 14966972559) (lf 1711436586065690716) (lf 1597603))) (node (node (node (lf 4764803079) (lf 126458870415456) (lf 4764803079) (lf 4764803079)) (lf 11215841098488869093392) (lf 68725718491165) (lf 3408169)) (node (lf 5704491029) (lf 8389107765) (lf 6913040483) (lf 3342667)) (node (lf 855771900466610318) (lf 1035945575395639430) (lf 16040911023) (lf 3309947)) (node (lf 1333088032240467976) (lf 15101206673) (lf 1720444884832075838) (lf 17046683683))) (node (node (node (lf 73733) (lf 139653412798566) (lf 73733) (lf 73733)) (lf 29140480991253) (lf 139103053717709) (lf 3326257)) (node (lf 954848892909928580) (lf 1564735) (lf 1062977070777794724) (lf 3391835)) (node (lf 1351717) (lf 1794255) (lf 1007715) (lf 92368640737296)) (node (lf 1433773) (lf 119311307415701) (lf 3187075) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 136354006221012) (lf 3293455)) (node (lf 9731956871) (lf 1396146124410372118) (lf 123710025162959) (lf 3277117)) (node (lf 18790645768) (lf 1630403) (lf 1925227) (lf 3424613)) (node (lf 6641602578041397330052) (lf 1695823) (lf 16712016089) (lf 126454307012636))) (node (node (node (lf 10000343173) (lf 16644735060) (lf 10000343173) (lf 10000343173)) (lf 91277957943850287122137102) (lf 68725718605909) (lf 3391773)) (node (lf 1543675923) (lf 94905178124558541550665754) (lf 193520556818524) (lf 3342663)) (node (lf 88521223397525) (lf 1026937276495052932) (lf 16980484301) (lf 3285391)) (node (lf 96218610196615) (lf 5436465169) (lf 1711436585126035516) (lf 14362632278))) (node (node (node (lf 10134560903) (lf 138553498501216) (lf 10134560903) (lf 10134560903)) (lf 11879686313) (lf 123709890978005) (lf 3522857)) (node (lf 29139004465157) (lf 68723570810925) (lf 1603340847750594628) (lf 3375445)) (node (lf 999903581619536014) (lf 180325276237892) (lf 9372022478413690945710) (lf 3441021)) (node (lf 101716168319113) (lf 5704933395) (lf 141304359002361) (lf 13087604776))) (node (node (node (lf 2751602697) (lf 16913358972) (lf 2751602697) (lf 2751602697)) (lf 1387137825643986964) (lf 9298167940976811344076) (lf 3391797)) (node (lf 3691175943) (lf 8523341879) (lf 61029808136231) (lf 3211615)) (node (lf 29139809902597) (lf 5436448837) (lf 811059) (lf 116557896908816)) (node (lf 1433763) (lf 118761551593620) (lf 3260675) (lf 125356405981236)))) (node (node (node (node (lf 873787397950718084) (lf 15033983072) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992653) (lf 6376104027) (lf 3293461)) (node (lf 11745222791) (lf 101717107974313) (lf 15101321423) (lf 3408193)) (node (lf 10537361555) (lf 5167947781) (lf 1007723) (lf 3359079)) (node (lf 30239724216359) (lf 6375989319) (lf 8389615707) (lf 138548935098396))) (node (node (node (lf 13221601413) (lf 125358687682646) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 68725987057749) (lf 3227941)) (node (lf 84672462880915) (lf 1548349) (lf 123710025113761) (lf 3457353)) (node (lf 121508719730843) (lf 6912925767) (lf 1957999) (lf 3359091)) (node (lf 100617059360903) (lf 6510223377) (lf 140754468831420) (lf 15302156388))) (node (node (node (lf 13355901063) (lf 15772450916) (lf 13355901063) (lf 13355901063)) (lf 3691421747) (lf 121510733455517) (lf 3260715)) (node (lf 99516339626131) (lf 139100906021045) (lf 1603340847750348836) (lf 3490133)) (node (lf 15100813457) (lf 180325276221448) (lf 17248886993) (lf 3359103)) (node (lf 8560118005452542083208) (lf 51132995624981) (lf 141304358969569) (lf 125355600674856))) (node (node (node (lf 92368171745412) (lf 17047683198) (lf 92368171745412) (lf 92368171745412)) (lf 103915996881045) (lf 69825498701915) (lf 3522869)) (node (lf 47832446984199) (lf 12819325111) (lf 1612349146650951718) (lf 3375457)) (node (lf 55528894275589) (lf 6241755205) (lf 2040039) (lf 15771762704)) (node (lf 1925307) (lf 52232641470535) (lf 3416479) (lf 16644472884)))) (node (node (node (node (lf 2483101701) (lf 16913031292) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 14967087323) (lf 3424537)) (node (lf 10035244958226898321416) (lf 101717040857256) (lf 14967038159) (lf 3522881)) (node (lf 12550627475) (lf 55531042086981) (lf 68726792429645) (lf 3506535)) (node (lf 56627600613383) (lf 14966989007) (lf 114248139091603012690067514) (lf 12080021539))) (node (node (node (lf 7231862348606289805445) (lf 16644751446) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719401) (lf 68725987057693) (lf 3227943)) (node (lf 5704425491) (lf 68723570860085) (lf 9445746397716005191840) (lf 3195211)) (node (lf 8117288054694580748428) (lf 56630687883271) (lf 13503516619794991923246) (lf 3252619)) (node (lf 22542605918217) (lf 14027448465) (lf 2089087) (lf 2031651))) (node (node (node (lf 2751537159) (lf 15435915366) (lf 2751537159) (lf 2751537159)) (lf 3691405331) (lf 123709890928797) (lf 3178801)) (node (lf 117108525670533) (lf 139100905971869) (lf 129757943210180) (lf 3424599)) (node (lf 417827) (lf 1695949) (lf 1071986469257216176) (lf 3473791)) (node (lf 483373) (lf 1531270608053633044) (lf 17249050849) (lf 16644374568))) (node (node (lf 9887797121271134814221) (lf 103366241058964) (lf 69825364451415) (lf 3473719)) (node (lf 12282159239) (lf 17114325167) (lf 128108608659625) (lf 3490145)) (node (lf 88255274414894044026257412) (lf 14027432133) (lf 2089175) (lf 92369446043676)) (node (lf 4094042157) (lf 1540278906820018198) (lf 3514795) (lf 116560447045686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfea2cfc5170b3d 0x11e41fd487b866e 0x11ac3ca487d867a 0xadc16285bb10ff) (w 0x220e3a086fa9103 0x221e25788858c3e 0x3740c482db0501 0x22262ca85c88313)) (q (w 0x1722445c3cb07f9 0x1d34386488d8ad2 0x181436d8400911f 0x224e08688918c36) (w 0x95c44ac0cd04d9 0x22663ac86da912f 0x1d6433c489b8d62 0xa3444fc61b113b))) (q (q (w 0x334450c2570212 0x22963a6874a9147 0x12bc2d388a78df2 0xa454c51f0876) (w 0x422455c05f00ca 0xec19648ad81e6 0x16d41f583ed0a52 0x22c644c861a915f)) (q (w 0x1b408688b387fa 0x17242b5828c916b 0x17fc3ae8681116f 0x22e636f86e30bf2) (w 0x22ee24b848d06d5 0xa3245ec57107f9 0xf2c1ee48bf84ae 0x230e3ac87569183)))) (q (q (q (w 0x31413648c58e92 0x16d2463c571058a 0x1fdc3fc87fb0b9e 0x1fe429487ee9193) (w 0x233626384f09197 0x1b3a317c74d0c5d 0x234636d88cf8eb2 0x16d2469c74d0d2d)) (q (w 0x1d1435f48d58a52 0x23663ac86f691af 0x237625988db8eae 0x15ca46fc8d107bd) (w 0x19c239bc6050e6e 0x1cd437048e18e82 0x227433648e38e3a 0x239e2b684d291cb))) (q (q (w 0x1be4474c74d0da1 0x236646c86da91d7 0x1a74476c7010dfd 0x23c6469866e91df) (w 0x1d0436948f38602 0x23de2b485c491eb 0x6040c2885703f1 0xbbc2e448f982c6)) (q (w 0x23f63ac869491f7 0xa2c47fc89d0d29 0x89c14549018612 0x19e414542278456) (w 0x241612b826e9207 0x15d4483c5791085 0x242e29485bc9213 0x1b12318c5ff0c61))))) (q (q (q (q (w 0x7941ae86590dea 0x243e06d827a921b 0x196a488c2b70b71 0xfea32dc1e50bea) (w 0x15bc2694913911a 0x245e16f85b8922b 0x19ba48cc46b07d9 0x207400b491b8e9a)) (q (w 0x14bc2de481d8f82 0x19d248fc46d123b 0x248e36b89218e02 0x1b52492c3df04de) (w 0xf7c493c7110e6a 0xb7c13d492989a6 0x6b414a492b81c2 0x23f647e8756925b))) (q (q (w 0x16f2497c7010dad 0x1d6438b49318a3a 0x24d62cd85c89267 0xf7a49bc4610975) (w 0x19640f249398ae2 0x24ee23289168cb3 0xc1249ec88d07f9 0x19e4147493f91fe)) (q (w 0x23843a749418c0a 0x250e3a0874e91c3 0xa2a4a2c8e10b55 0x1a54182494785de) (w 0xbbc49f828a9293 0x234e469874a9297 0x1d0434c494d860a 0x108c252494f8c92)))) (q (q (q (w 0x25462b8826c8847 0x14fc1ae88d70e55 0x244a4aac2f112a7 0x17e42ff875d0dc6) (w 0x11ec145867d0d02 0x1d0436f491385de 0xfec4abc75d0dbf 0x15ac2b888fb12b3)) (q (w 0x1ad2489c47b1226 0x256e37d86b58e82 0x257e259895d86aa 0x19f63ae87410cf9) (w 0x17aa4b0c5c90516 0xc32a89638e7e 0x259e16e81f892cb 0x259a4b4c7410c91))) (q (q (w 0x258c360496785ae 0x16aa4b1c35d0006 0x25b625a896b914e 0xb1c4b7c25704d5) (w 0x25ce23d83fa92e3 0x25d6368874d0d65 0x2402481c6051205 0x1164212490185de)) (q (w 0xbbc18449778236 0x25ee2b7828a92f3 0x7e24bec2570515 0x134a4bfc2d905c2) (w 0x236c2e4498182e2 0x17ce2fa85f29307 0xf6c2fac56d099d 0x1c362fb86d10e1a)))))) (q (q (q (q (q (w 0x26163b088ed0955 0x1b8a4c3c8990e91 0x262e34089898e02 0x1b6c30286f7095d) (w 0xf2c4c7c3fb131b 0xbbc4be4991886e 0x229e45384b49327 0x12bc4cac8ef0609)) (q (w 0x2666163826c932f 0x16aa4cdc3cb07f5 0x23c4182499d929a 0x12ba4cfc26d11e3) (w 0x83c2ad496b92d6 0x83e2ad85350ac6 0xc2c4d0c8d30b51 0x262c14749a3858e))) (q (q (w 0x3cc12b8401134b 0x1ae638086b8934f 0x180c31249a98c9a 0x26ae03883548c4b) (w 0x1e024d6c31907b5 0x23d43a749af818e 0xc442d383e11363 0x26ce27084e30a3a)) (q (w 0x26d62d5856907b9 0x17e42ff874f0dae 0xa2ffc6710cea 0xf72338c5ed0bd6) (w 0x1d3c2b885f90da6 0x17e62ff85ab04da 0x25ca369c61d021d 0x1b5e1e583dd11a2)))) (q (q (q (w 0x17e2443c887021d 0xeac2ad49b7858e 0x158c1c185349373 0x1c408743838aba) (w 0x26f608c814a9377 0xd4a4c8c47b1321 0xc643f749bf80e2 0x26de06689b69383)) (q (w 0x20124e1c65b0e65 0xde42d349c58632 0x19264418648938f 0x220e1db81c9096a) (w 0x1a0a327c6030c9d 0x6c40fc46838c06 0x241606689049393 0x792301c6030ced))) (q (q (w 0x1acc1a7467792ca 0x272e28e85a692cb 0x12d24e6c29904f9 0xc4427149cf92b6) (w 0x17fe2ff826c93a3 0xb1c06689d38ad6 0x275621b89b7936e 0xf7232ac65503c9)) (q (w 0x159c26749d79362 0x1b06360835c93b3 0x276e16d82d503f1 0x16aa4eec3b70ef5) (w 0x1d2c1ed89df8ad2 0x21e24f0c5f70da2 0x10924f1c5d50bb6 0x279e24e89e58236))))) (q (q (q (q (w 0x13824f4c05b021d 0x1d3430e49eb8a52 0x223c35949ed8cde 0x27c649c826e93df) (w 0x1da4f9c88f0c8d 0x84413d49f58062 0x27e6066826e93ef 0x188435bc7350d6d)) (q (w 0x26be06689ae93f7 0xf7a4fec9fb021d 0x15ac47d49ff92ea 0x181433c8757128e) (w 0x280625986f70cf3 0xad2501c6990611 0x1b43b34a058232 0x17ac4554a0780e2))) (q (q (w 0x15ac2e44a098bda 0xa4444f810c9417 0x283e474861c941b 0x17940014a1187be) (w 0x186c08645e58bce 0x181636d86050bcf 0x192a509c8990cd9 0x285e3108a158e6a)) (q (w 0x22b450cc8b107fd 0x12ba50dc3cb01e6 0x26941ff4a1d8872 0x27e630189f8943f) (w 0x28861ee8a0f0211 0x432511c2cd0609 0x22ac0018a2581de 0x187a2f5c5ed0bd6)))) (q (q (q (w 0x187e34c85ed8e82 0x289e18488ab8212 0x25ca514c0b90211 0x25ca4c6c47b131a) (w 0xc3c1a24a2b8796 0x14fc17589c2868b 0x270e2e285c9045a 0x28b608789ed04dd)) (q (w 0x12ba517c067021d 0x109c1f64a31824a 0x15c41474a338172 0xca42714a3587fe) (w 0x28e6038810c946f 0x28ee185861f0219 0x28f62ca82ef1339 0x43a51fc2c70b51))) (q (q (w 0x5c40e34a418192 0x291649f897c9487 0x16aa523c1170281 0x292e1368a498ad6) (w 0x17de2fb866f0e96 0x189a337c6970609 0xb1c52246278e86 0x188c490826c8e97)) (q (w 0x236425949218212 0x27ec0864a458802 0x293e12880a8949b 0x53a528c32907e5) (w 0x290a098c1510262 0x11ec3f14a5380e2 0x45c05b4a558fa6 0x292a52cc0d914af))))))) (q (q (q (q (q (q (w 0x1912525c7530cea 0x176c2b14a5b8eb2 0x297e08d814094bb 0x17fe16880d10bfd) (w 0x12d2478c8f104d5 0x1a7438083b70dfe 0x1bba530c2450616 0x121c46bc35d11ae)) (q (w 0xace15982e2890f 0x1bfc380869d0615 0x91418542e3896a 0x298e4c583fe8dff) (w 0x8441724a658526 0x29a62ca88fa94cf 0x23fc1484a6b88f6 0x188408748ff8612))) (q (q (w 0x1382325c64b0e6a 0xfca536c4e3070e 0x31c50d4a6f8622 0x16bc4d883da94e3) (w 0x22ac1854a738632 0x29d6166830a9157 0x1c2a2ffc4450bfd 0x15bc2684a778eb2)) (q (w 0x26c42d54a7984de 0x3442228a7b9182 0x1c40e44a7d85a2 0xffc2b684f094ff) (w 0x2a0e06387829503 0x2aa542c45d07d5 0x11141ee4a878126 0x2a2e3a0875c9513)))) (q (q (q (w 0x1c3a546c97506ad 0x296c36d49439286 0x11144eb85aa951f 0x7ac0c8827893af) (w 0x2a463a6871883d7 0x50a549c9ef06a5 0x14ec4864a958426 0x15b427a4a978a72)) (q (w 0x2a6e44d83529533 0xcdc46088d107fd 0x1c7c27a4a9d8796 0x2994371856f0e02) (w 0x1d0438746e387fe 0x2a7e38087128e1f 0x16da550c927099d 0x2a2c38d4aa38a3a))) (q (q (w 0x1d5e46787569517 0x22ee3f387f51175 0x1b4238ec7350e39 0x27041ef46d19522) (w 0xeec26148cf8796 0xeec24784c29523 0x1c5e52d8716954b 0x16b626b89430b59)) (q (w 0x299a388c7350e21 0x250e13e827b0562 0x16da52dc0930475 0xf2c41c4a678a52) (w 0x29dc36d4aa79052 0xcdc18c83ff09a6 0x17cc00146db898e 0x29de03783568be7))))) (q (q (q (q (w 0xf2c554c3370dc5 0x2ab6049814e9557 0x9f2557c1f105c9 0x23f42e54ab1831a) (w 0x2ad626384f29567 0xd4a4fbc9f704f9 0x1a8434f4ab793fe 0x2ae61e380ac8d3f)) (q (w 0x13d255dc0350285 0x16aa55ec337098e 0x2541d44abf8b2a 0x2a7e54f86229583) (w 0xfb238dc7410e35 0x226c1aa474188ba 0x2b162ca85c69587 0x2b1e43282cd0f1d))) (q (q (w 0x58c01a82130321 0x153e28d854e806b 0xcaa1a1c30f0685 0xc34196432b861a) (w 0xcbe186832e865b 0xd1a0dcc1650371 0x146429a430f861e 0x6460b18190868f)) (q (w 0x64a0c7c163031d 0x1444293419382c6 0x149628885248a4f 0x6aa0d3c15d034d) (w 0x5740d441ab82ba 0x9860af82608353 0x15020bcc15b02f1 0x144c29f45358a26)))) (q (q (q (w 0x132628a84c88a7f 0x5fa0bec15b02f9 0x56c0bd417f82b6 0x7ae0fa81ea82f7) (w 0x2a5a2a0c369115d 0x17c400148af8a26 0x17a62f480028be3 0xaa001c5ef0005)) (q (w 0x17ec01545ef8bfa 0xae300802a8bf7 0x7922fec65103c9 0x195c0f246018ca6) (w 0x8be32e822e83cb 0x982328c66904c1 0x1a1415742618cd6 0x195e34382ae8ca7))) (q (q (w 0xaba32ec689055d 0x1af41ae42af8d16 0x19ae35f835c8cd3 0xd72342c6c306b9) (w 0x1b1c1ae46878d8a 0x1076373841c86bb 0x1322344c7050991 0x1c1c264468b8e12)) (q (w 0x1af639c85728993 0x15ca35fc73d0ae5 0x1d1c2cf45738e76 0x194e3ac86528b3f) (w 0x107232bc74d0cad 0x1d3435e441d8e9a 0x184639a86108d7b 0x8ba2fdc7350bf5)))))) (q (q (q (q (q (w 0x1c04311422f8e6a 0x17be38085ee8c47 0x184a319c6a10c65 0x1a8401546138d42) (w 0xabe35082ae8057 0x19a22fec7430bf9 0x1d142f446698e86 0x18063a286008bd3)) (q (w 0x18da335c7450cd5 0x1cfc31f46378e7e 0x1a8639f86a48c7f 0x1942352c73f0d59) (w 0x1cfc34446518e7e 0xe39780028d13 0x1a120f2c72f03c9 0x1bd430446858e5e))) (q (q (w 0x183e37a860e8c13 0x18aa30bc6f50c2d 0x1bd4353462b8dea 0x1ab637a86f28d4f) (w 0x1a1a2f8c6f50be1 0x1a4c31d46878dea 0x18b6349862c8c77 0x182a321c6930c85)) (q (w 0x1a4c333460b8d26 0xd961b280168ccf 0x5a186c30d002d 0xda400b436186c2) (w 0x1a4e3e7801686d3 0x5a361c819002d 0x207c00b46c59026 0x1b9e41080168d8f)))) (q (q (q (w 0x5a379c815002d 0x206c00b46f58ffa 0x1c1640b80168e03 0x5a383c7e7002d) (w 0x1e1400b47098eda 0x5600a836a802f 0xdaa397c7a706d5 0x441b5400b8016)) (q (w 0xdae3de872e8023 0x1322345c1610d15 0x58434444c982c2 0x1a4e3ce86928d13) (w 0x1b12361c7b70d85 0x1f1436346c58f56 0x1b9e3e486e68d8f 0x1bd2379c7af0de5))) (q (q (w 0x1eec38046f58f4a 0x1c163d987048e03 0x1c22383c7a10e0d 0x1df400b47098eca) (w 0x15061b18540802f 0x9aa397c17114f1 0x19da39ac171122a 0x1cd239cc25b04b2)) (q (w 0x207239ac91b111e 0x21ac0058011002a 0x1cf6341828c8e77 0xde4486473f8ec6) (w 0x134426985110406 0x1d1619b87f08e87 0x10041e983390ce1 0x60c13e474787fa))))) (q (q (q (q (w 0xb1c16687808e9b 0x1d961dd84ba8eb3 0x16f23b6c8b91115 0x109c257478588d6) (w 0x1ece18883f08f4f 0xc2a3dbc59d11f5 0xe413c47bd856e 0x258a0f5c1eb0f8b)) (q (w 0xf823e7c3cf079a 0x283c1f047e7818e 0x31c409c10f0ffb 0x273c1ab48158872) (w 0x894153890c902f 0xc2c18483cd02da 0x1a641ee81cb0392 0x18842f688e9142a))) (q (q (w 0x134a40cc10f0c3a 0x2e42b6828102ce 0x223c40dc3e107b6 0x24e4136481f91d2) (w 0x17e2410c91b11d2 0x67c33b45f993a6 0x7ac13d49cf8332 0x274e075867083d7)) (q (w 0x44a49ac4771269 0x30c08740b18162 0x2a5e0ce8ab494f3 0x3e6001861901f1) (w 0x186608682890391 0x19da564c0eb12c5 0xa2c0b98acb84ba 0x56c0e24acd838e)))) (q (q (q (w 0x126c4bb4acf82ba 0x45c07e80b692ef 0x189430c4ad181ae 0x3bc2f946198c9e) (w 0x43406580bf15a7 0x2fc0844ad5821e 0x17c2f94ad781d6 0x2b5c56a8ad980ca)) (q (w 0x2b5e46d84ae95ab 0x2b6e2148477126a 0x17cc12e80eb0519 0x5b40cd81970cb6) (w 0x2b760e581c902e6 0x3ac56fc25f0519 0x2b8456c8adc95c3 0x2b7623b84ae95b3))) (q (q (w 0x133435e4ae38852 0x4340e581c9050e 0x230c44683dc899b 0x12bc37c86f711d2) (w 0x2b9e2b8828c95cb 0x2e4574c16704fd 0x2bb6038861895d7 0x79616981e50d1d)) (q (w 0x1a3e0878aeb0395 0x2bae0a1803504fd 0x1852577c46b01c2 0x3540778af18006) (w 0x4340e58ae1004a 0x18943418619021e 0x10b456e4af38c9e 0x3ac05d810895bb)))))))) (q (q (q (q (q (q (q (w 0x1864504865495eb 0xb2418482e905da 0x193c567869f0616 0x13d230cc62515ea) (w 0x2b641ae4a09833a 0x1a0c3278ad895ef 0x2bee07083ec95f3 0x126c39d4afd88d6)) (q (w 0x2ec2f8449b893e 0x2c063af85c495ff 0xd5a581c56b0515 0x1ed2582c0710632) (w 0x1ed60ad816109a2 0x2b4a4e9c0ef13a5 0x43c57a810d0186 0x2c1e461861a95a7))) (q (q (w 0x1a0c45bc8c3116d 0x12d2584c7030dee 0x16a44364b0b886e 0xcb2586c5110a2e) (w 0x50c1f88389006e 0x145c2d3403781c2 0x16ac2cb84868713 0x2c462cc85aa961f)) (q (w 0xb343ca42c18582 0x3f4080881c9627 0x88411185c681fb 0x2c5e05c810e962b) (w 0x17c0868049038d 0x149a58cc64f0c4a 0xdcc58dc6690e46 0x2c6a58ec5110406)))) (q (q (q (w 0x2c7e1018b1b8a22 0x88410f8b031629 0x2c8601384d69607 0x149a364c6690d91) (w 0xbec52d4b238406 0x4340e0828e94b7 0x43a0e0c6250d06 0x194432a4b25804e)) (q (w 0x199c1ae42ad855a 0x88410f82908ca3 0x2c9e0b981c68ccf 0x71a1c4c5110711) (w 0x16ba594c15d02b6 0xc7c3864b2b83fe 0xaf4588470d8a3e 0xdbc4ec85a69623))) (q (q (w 0x2bc406a4b2d8a3e 0x2cbe02584f495e3 0x2cc6111821f1569 0x2cce03280cb021d) (w 0xf741f0831f0f9d 0x2cde1cd84f0966b 0x2bc44dd4b39872e 0x2c960328b249677)) (q (w 0x43c08680af0be5 0x2cba0e1c1c302e6 0x19c43314b2f8092 0x2cf61b98b228cc7) (w 0x2c8259fc4c7099d 0xeb43604b2182e6 0xddc1bd84d69683 0x2fc05d844c9687))))) (q (q (q (q (w 0x1b0434286710dd6 0x2c9456481c0968b 0x134426b856f0a2a 0x2c645a18b1f0f6a) (w 0x196c39441c18c4a 0x17123dac5111646 0x1722564c5170a26 0x133a58cc2eb0b3a)) (q (w 0xdec2674b1f8ade 0x2d1e15b83049687 0x11f425983950b89 0x2d2e17583049693) (w 0x2bc24ecc9d90b51 0xf41864b4d815e 0x2d462d284d6969f 0x2d4e14485a50609))) (q (q (w 0x2bba5aac3b706ad 0xda577c2df02a6 0x28925abc2df02a6 0x940e34a2580be) (w 0x2d5e2358b5696b3 0x72a595c2031655 0x2d325adc17300ca 0x724086810f0092)) (q (w 0x188c0844acf959e 0x43c50b81ca96bb 0x2d862b38b4896bf 0x2d3a5b1c0e107e1) (w 0x2d6c5674b4f82c6 0x1894327868e96cb 0x2d9e0b384d68d1f 0x17225b4c72d0a7d)))) (q (q (q (w 0x14542674b6b88fa 0x16742e34b6d8a22 0xb7429885b696df 0x92c0f581f896e3) (w 0x4d405441eb84a2 0x4424f83bf0292 0x2a209ac101011e 0x16e224fc095077e)) (q (w 0x1c9c2924b738ba2 0x1ccc29f4b758d0e 0x2d2e15e8b4a96ef 0x2de611f82410cb1) (w 0x1bca5b8c5d116e1 0x20f400a800b0022 0x12cc4ad835696f7 0x17b44b48b6492b7))) (q (q (w 0x2d2a5b2c30b0d32 0x230c2e44b7d8d3e 0x2bc06a4b7f8d2a 0x205c086810f164a) (w 0x98c0918071160a 0x1bec35a87030c4a 0x22945888b790c2e 0x1efc43484b50df2)) (q (w 0x20342c3883e8c2f 0x2c444698b4a9703 0xc244a781c89707 0x2c845a981c6970b) (w 0x4340878b4d02e6 0x1894327888f144a 0xd5c35d86b30d3e 0x1e545b1831100e2)))))) (q (q (q (q (q (w 0x10dc21f84a9105e 0x2d4e3df8263084e 0x17c408a80c30255 0x16ac5bc85970c56) (w 0x22945128af51622 0x1c0c37c86250c66 0x185c3ca8af5859a 0x185e43487bf096a)) (q (w 0xa2432a8b270ce1 0x289408682e901d6 0x1a7c312864f060a 0x2b2593c5ab0eaa) (w 0x11a409a803513ea 0x54c0708aeb04fe 0x2fc30e85ea806b 0x204c09ac81f0196))) (q (q (w 0x1e5401a882f0632 0xadc15e82cd0caa 0x121c20a8597164e 0x185c1d583930762) (w 0x8fc120877900e2 0x21a43df823d048a 0x6ec14182a310d6 0x216441f8b8116a6)) (q (w 0x22945968b0e93eb 0xe4c1858697111e 0x193c30c8ace961f 0x1c0c18e83190c4a) (w 0x186603884b5102e 0x2b3e0cb82ed1709 0x206201ac1eb0069 0xd44178319026a)))) (q (q (q (w 0x2b3c32a8487082a 0xaf416682cb0f2a 0xedc5878779056e 0x18641d583930762) (w 0x98c5a989f500e2 0x21ac43487bf0f82 0xa0c1518859107e 0x44a01ac1bb1702)) (q (w 0x194c2f6810d01d6 0x97418286950d32 0x44e15e859905d2 0x2b3c5b282cb0cb1) (w 0xd74316811316f2 0x1c44ad83ad0d0e 0x1e5407083f10622 0x10fc21d842b105e))) (q (q (w 0x1efc1318427086e 0x239c20e413590d2 0x19c40888173164a 0x43434380eb0b2e) (w 0x2cb43158071075a 0x185c5bc8af50caa 0x21a43df823f0482 0x1c0c3128a25111e)) (q (w 0x12bc37c88a51622 0x2bb41844111826a 0x12bc381869f0222 0x2e0442c8035026a) (w 0x44c5bc8af8806b 0xd741ab862d0d76 0xbbc23e84a90d0e 0x1c4215843b087e))))) (q (q (q (q (w 0x1a1c5a58b788223 0x1d8c1d6869f15e6 0x444089c8fb12b6 0x3841f8831100e2) (w 0x10ec215882f0f2a 0x98c2138437087e 0x4d62ca88690f7e 0x5cc0328b210bf5)) (q (w 0x12d4338836f06ea 0x1c3c4768ae1144a 0x1d443a986830c4a 0x147c2d387550e9e) (w 0x8fc1208655121a 0x2b6428f835c83d7 0x227445289690b4e 0xc2434a86970d32))) (q (q (w 0x165423e847703d6 0x23ea0f5cb8305de 0x4d420ec1eb15ae 0x1efc5c080350b2a) (w 0xc1201ac85910d2 0x1ef434741358d3e 0x257425a44878d3e 0x185e0cf84f48bf7)) (q (w 0xbac17882c90cb1 0x203230cc3090616 0x2dfc18246538b0e 0x1134387c2bb0d1f) (w 0x243437482eb0b3a 0x2d5c3ca47518cd2 0x189458b83f08f7b 0x12cc4ad87030622)))) (q (q (q (w 0x25763b185c89033 0x2d6c0e480491689 0x17b44b4810d021e 0x1ba422686190d32) (w 0x186603886690d0e 0xf6a4facb191219 0x1a641824aed879a 0x2b4c15d8af58bda)) (q (w 0x10f41ae890d15a7 0x2c1405c89fc961f 0x2d5c0a9882f15d6 0x1de4587879505be) (w 0x6ec122823f0482 0x1c442c88690f7e 0xddc30c49fd884e 0x121c35d8b0506ae))) (q (q (w 0x21a43df84a913fa 0xbbc038885910ea 0x17aa4fec47708fa 0x1a0c31286c115c2) (w 0x205c381831d062a 0x2b522f5c071096a 0x20bc18c881f0c3a 0x2b4c3ca82df16ae)) (q (w 0x8fc1208779121a 0x1c442c87bf048a 0x2b62569c86906ba 0x1a5434c889d12d2) (w 0xec41ae8ad30612 0x11f423b89fd0bd6 0x216443a88690f7e 0xbbc0dd82830546))))))) (q (q (q (q (q (q (w 0x206418c882e93fb 0x189456a4ad392b6 0x27d41ae87510ec6 0x20ba3a8c241047e) (w 0x1d44214842d0f7a 0x21a43df82450ef2 0x1ef62bf887710ea 0x2b6644e896915ed)) (q (w 0x1d8c34a8699126a 0xeb43de84870612 0x1efc2138ad306e2 0xbbc038885910d2) (w 0x1ef62bf887713fa 0x7945bc80c30be1 0x8fc12088fb0b3a 0xc145708a25021e))) (q (q (w 0x1a0c31284871186 0x12bc38186f70d3e 0x21dc17789fd0f7a 0x98c0388b810afe) (w 0xd441f88690f7e 0x4a61ba8128806b 0x172a1bac61f021d 0x2acc18444879186)) (q (w 0x22de44e88b68f7b 0x7224fec3090d2a 0x1adc1ab4ab38e2e 0xc741a94ad38c42) (w 0x134c4f981c695ef 0xd02587c4c7033a 0x24cc54b86a5144a 0x1bdc2e186c10c4a)))) (q (q (q (w 0x12d42f583150e06 0x11f403885fb102e 0x6740e345eb88ee 0x2a5c1cc84f4962f) (w 0x100a58cc19d098e 0xcb2590c0e90662 0x2c961f683ef070a 0x2afa003c00701b6)) (q (w 0x2b5c444494d929a 0x2cb61c984ae95af 0x2b545a2c89f15c1 0x2b56360835d0ce2) (w 0x16b25a9c3750611 0x16b60b682cb0a42 0xd2473c8e707b5 0x16544b54b578af2))) (q (q (w 0x2dfe005832c96cb 0x26725c0c6830e41 0xc124cec43f059a 0x11dc34349a19342) (w 0x4440f54b8388fa 0x28940e181c68223 0x70e312864f15f2 0x1b020f5c23f159d)) (q (w 0x1332567c47d08ee 0x974312864f16f2 0x25843b1875b0ae2 0xeb4360859b126a) (w 0x274c2f88acf1402 0x3bc075831d062a 0x2b32266c2ef141a 0x2bcc341864f0482))))) (q (q (q (q (w 0x17ac1ab843d0d76 0x3bc07581eb0762 0x2e1e26682ef141a 0x1aec1a98b0f0681) (w 0x1a944e981c302e6 0x11dc5c38acf06ba 0xbbc50680ef08fa 0x5b456641c3899a)) (q (w 0x1a0c327888f09a6 0x25843b1875b0ade 0x7fc4864acd8b92 0x16742cd894b1202) (w 0xeb41d88acd0ad6 0x3bc26681c31402 0x7ac1778a0d01d6 0x19c45a2810c8387))) (q (q (w 0x28c459d4acd93a6 0x23b41828ae1021e 0x1d8434f86830c4a 0xeb44af4a318ec6) (w 0x24d42e586c10732 0xc545668acf1462 0x2de2518c2ef063a 0x1ac457c88c316de)) (q (w 0x14fc1a089bf0d76 0x2b3c1ae87310d4a 0x11dc23e82ef1706 0x223c0de81c08d4b) (w 0x10f435d86b315e6 0x1a941d885eb06ae 0x6740f5847d08ee 0x7060e1819b1462)))) (q (q (q (w 0x23b44868add03c9 0x172c0fc8761054a 0x158c29885370a8e 0xc240ff823d0aca) (w 0x31c57245eb860a 0x165c2d64af38872 0x17c42f9865906ba 0xeb41d880bf0196)) (q (w 0xc6421b88171026 0xaf42cc8b268b5b 0x2be60f584370b5a 0x1adc2678b3d1609) (w 0xa2c33d867f111e 0x2b34392865504ba 0xc642638b0f02e6 0x1912593ca0d01de))) (q (q (w 0x19540e4825d1206 0x5cc566816d164e 0x28340778319161e 0x7244a78300964f) (w 0x2c9c0f0823f05a6 0x5cc0b68acd0d1a 0x28340778319161e 0x2ca44f984d28d1b)) (q (w 0x2be24f9c15b02c2 0xc644f985ad03be 0x256c1d6875083bf 0xc644f984350d4a) (w 0x32c56a45ad83be 0x205c40983ad0762 0xeb456c475195b6 0xc244ad86950d32)))))) (q (q (q (q (q (w 0x1d4421a85ad0d4a 0x16b618c89f315b6 0x1b3a243c4870ded 0x1d8c2e546a58e6e) (w 0x27ce4478b6c8ea3 0x13d2477c8ef095d 0x2ace263819d1566 0x72450bca170219)) (q (w 0x16b40ce868c959b 0xbbc18c881503be 0x3bc0cd8a0c83bf 0x9d42dc41df83be) (w 0x1a3621b84ae8b5b 0x2b5621a83b50969 0x256a56cc43f095d 0x58c13c4af9876e))) (q (q (w 0x43c44284b29677 0x2cf621b880e910b 0x278640f82b713c1 0x2d1607080e3002d) (w 0x2a220ec5950839 0x22741464b878496 0xc142b58b898d2a 0x234e469830a9717)) (q (w 0x2d125c6c7030969 0xbbc45b4b4581b6 0x280e2f68a02916f 0x27f25c7c6950611) (w 0x6745c249fd85de 0x23ae47583dc9723 0x1f1413d4b93895e 0x2a8e15b8aa28f8b)))) (q (q (q (w 0x236e25788db0b89 0x16d25cac5950b89 0xd25cbc52f08ce 0x24c0544b998aea) (w 0x276c13d4b9b8496 0x15ec01a4b9d81c2 0x1c40888112973f 0x10dc2ca82ef133a)) (q (w 0x44620e842b0876 0x444266819b1461 0x2e7c400841d086e 0x1c441d87ad04c6) (w 0x2d5c5cc8843106e 0x12bc12086188227 0x230c476893513ea 0xec42f586950d3a))) (q (q (w 0x28c44ad83ab075a 0x70c0ce819b1072 0x1eb43d7883d0382 0x1c40f588411076) (w 0xbbc0ef82ef106e 0x176c2bd880103d6 0xd413181131082 0x20dc038883b0f5a)) (q (w 0x44e5ab8b991086 0xd40e0c57b1001 0x2c9c0e141df96ae 0xbbc0ce84cd0222) (w 0x140441c81df03d6 0x1eb401a82630226 0x210c41b80711076 0xd0201acb571732))))) (q (q (q (q (w 0x1b45aa41118d5e 0x70e0638a888227 0xc220efc34d0219 0x147c26741eb9662) (w 0xe1c196441d862a 0x17ae59c84b2899b 0x1866389892f07b5 0xa2a357cb2d0969)) (q (w 0xa3a518c2ed0346 0x17c44e98b27834a 0x13c2596c6590caa 0x17ac5aac3950722) (w 0x2d5e39585348bd7 0x2e66055802d0151 0xf825cfc2430615 0x12ca5d0c3210196))) (q (q (w 0xb40454ba3876e 0xc12016c0a90156 0x177c2da408b85de 0x2e9e22e83f2974b) (w 0x257a5d4c51d09cd 0x15a41fe4bab866e 0x12bc46c83fc975b 0x2ebe44c887a91b3)) (q (w 0x2ec64b5856911b1 0x2b2453c8a70b5d 0x2a6443d4bb3810a 0x14b40c584e09533) (w 0x1f9e18c87e6976b 0x17ca4c1c983095d 0xd743a380ed01e2 0x238c2784bb78d82)))) (q (q (q (w 0x238c27a4bb98802 0x2ef618883ea9777 0x2efe26383191251 0x2a025e0c40507d9) (w 0x16f2540c8991266 0x1ad43ae4bc388ba 0x2a2c2e34bc586ae 0x2f1e55083de9517)) (q (w 0x13425e4c0dd1561 0xf4446c4bcb898e 0x2f3e2158475179b 0xb2c595cb2b0615) (w 0x2b840d18aca97a3 0xffa565c291051a 0x95c1364bd381e6 0x2d765ae867497ab))) (q (q (w 0x2f5e1f5803b07d9 0x10e45ecc7fd0211 0x111451e4bdb818e 0x4225efc2cd17bb) (w 0x10e41f04be18c4a 0xbbc45c4be3818e 0x11ec50e4be588f6 0x152e2a585cc943b)) (q (w 0x13025f3c1570979 0x2fae2ef8be9878e 0x17325f6c099029d 0x9b25f7c549092a) (w 0xedc40b4bf181a2 0x2fd619483f097e7 0x17325f6c49717d9 0x128c2e64bf78932))))))))) (q (q (q (q (q (q (q (q (w 0x11ac2dd4bf98a92 0x2ff629785b497f7 0x4225ffc5dd1275 0x191c0e54c019162) (w 0x1a5c4748be29807 0x1d025f1c2ef060a 0xe141f74c058816 0x1c442694c0787da)) (q (w 0x2e241824c098ce6 0xc22606c2c71817 0x1d845344c0f848a 0x1adc1a94c119312) (w 0x1c7c35c89be9827 0x305e17785c6982b 0x12f260cc69f0611 0xfca60dc3ab084e))) (q (q (w 0x55c2614c1d88b6 0x226e44d8bd2983f 0x55425f4c2186a6 0x3096177828c9847) (w 0x125c25d4c2784ae 0x30ae079828e9853 0x30b6294852f0659 0x251a617c06d0219)) (q (w 0x244a618c7210d06 0x95c35e4c33833a 0x30de2448424986b 0x173261cc48b0849) (w 0x19ea61dc39f0742 0xdfc1f54c3d8d7a 0x118c0aa84bc987f 0x310e0798c269883)))) (q (q (q (w 0x9aa60fc499183d 0x1a0c3a84c45858e 0x311e46e85ca8ea3 0x21ea624c59104f5) (w 0x21c0564c4b88f6 0xb7c4854c4d878a 0x314616f8a66989f 0x1432629c54d0ab9)) (q (w 0x15242b1450d8376 0x242e2ef890a8a93 0x315629485d10b69 0x9f2133c2670d79) (w 0x138a62bc297030a 0xb1c18243e787ce 0x316e06688ac98b3 0x4400580150d89))) (q (q (w 0xbe45024c5d905a 0x92c0fc89db18bf 0x61413c4c6184a2 0x151c124855c98c7) (w 0xd4a632c5bd12fe 0x319e55e8337037e 0x31a61bd841706b9 0x31ae17982f51219)) (q (w 0x844636c03d031d 0x31c62708c6f89be 0x69a639c5db11a9 0x31d627884f50452) (w 0x31de21b859511b5 0x2da63cc97f0b75 0x114461b40b781b6 0x3cc45e828c986f))))) (q (q (q (q (w 0x74263dc899113a 0x9b2017c039005e 0x11ec49e40398e72 0xcdc489473985de) (w 0x15dc3e387b91227 0x2f4a63ec15d0aea 0x1a043d489890796 0x1ec44a383370816)) (q (w 0x15dc63e87c70f72 0x31fe0af815d0aea 0x3112640c31909a5 0x1b6a622c15b02be) (w 0x285459446db8796 0x10fc166896a9653 0x2bd657a81089907 0x2d4a642c31109cd))) (q (q (w 0x1b725a9c06b048a 0xcdc27a4c8793c2 0x1d320b0c16102ba 0x15ec3df4c8981c6) (w 0x323617d82949917 0x1ee2647c51d09a1 0x23dc1fe4c9182c2 0x324e035810e91ef)) (q (w 0x15e42c98c7f0f59 0x32562bc87ac98ff 0x2ca60388b290cfd 0x2e3a64bc1bb0545) (w 0x15dc3dc4b8f913a 0x326e1c3832a9933 0x30ae0af815d1855 0x15e43d68c8b0f46)))) (q (q (q (w 0x32462808c90993b 0x1c7464885e118fd 0x322c3d18c9d0cfe 0xa3a63fc5790f5a) (w 0xa743cd80f31652 0x1e8c0af815d18fe 0x57e2bc87ad1916 0x1e6e2ca847b0b89)) (q (w 0x1eb40af8c7d0f61 0x57e64587a30af2 0x1efa3d6c5250b51 0xedc25a415f82be) (w 0x1e7c48d8c449653 0x58464c4c4582be 0x5863df8c450e32 0x56c48288e51855))) (q (q (w 0x24c2472c15f0f3e 0x15ec3d14c2b856e 0x16e2472c7bf11ca 0x22744c94c4588ca) (w 0xadc05c82710cda 0x16e41f687a30f8e 0x102c22e857b0aea 0x1e7c0ad815d0bba)) (q (w 0x1f0c47287a902be 0xcdc4d3415b82c2 0x1f1c3dc816188f6 0x15ec2ba85770f46) (w 0x1ec40af879f02ba 0x2e4537415b82b6 0x57e1cf84c482bb 0x1efa3cfc3710899)))))) (q (q (q (q (q (w 0x15a44b9415b82b6 0xf723d1cb490722 0x56c64a47a99246 0xf4195415b8f7e) (w 0x14bc1e085648f63 0x1d0620287408f73 0x1d323dfc5290b75 0xe0461f47c3852e)) (q (w 0x23962e88c508f8f 0x15024d3c51118d1 0x1104386454188aa 0x29be2818c648e1b) (w 0x30fe214843506b9 0x2bfa4c0c4c71301 0x313a57fc15b0186 0x11ac2dc4c4f88ca))) (q (q (w 0x99c1ef4c5185be 0x2bc597867698cb 0x9bc1358221054e 0x180c4be828f038a) (w 0x67412b86830c9e 0x7fc135467782b6 0x193c3018677038a 0x9ba0e2c19d04ae)) (q (w 0x95c30181c5003a 0x1c541a584d2838b 0x71c54b8513038a 0x716263819d09ea) (w 0x9ba33bc68b0e6d 0x2a341ed468b82ee 0x31a61e58319151b 0x31f60cf805f038d)))) (q (q (q (w 0x9c25f4c5d917d1 0x109c15b83dd1246 0x245a63fc5b50b6e 0x1b4455e4c8b88b2) (w 0x1c4463384d28da3 0x1b3c36a89330d6e 0x324626383cb135a 0x2f4a64ac3870b79)) (q (w 0x1c419b810b1162 0xe143d84c9981e6 0x14a463984df09c2 0xf4c07683fe8f63) (w 0x9ba64fc337193b 0x103c25f4c099812 0x22c6458888a9943 0x3cc54e4ca38212))) (q (q (w 0x16ac4d88a88994b 0x91a653c56b0ae2 0xa2a331c15b0cc6 0x13ca654c2a70552) (w 0x136c196497b92f6 0xcdc27844db807a 0x42a656c4c71957 0xb742de4caf81e6)) (q (w 0x3b41fe45318a62 0x3b419e89629963 0x258e0ad888b07f6 0x1bbe33586ef0909) (w 0xa3a659c33707fd 0xf6a65acabd1702 0x22944748441138e 0x5fe0fe817e996f))))) (q (q (q (q (w 0x16265cc32d07e1 0x16611c854d0686 0x13020afc15f097d 0x2a1211cc3c108c6) (w 0xb2c2d54343880a 0x95c5c48302950b 0x11fc2e24b8985de 0x12044864cbb8b36)) (q (w 0x225265ec15b08fe 0xdc42574cbf84b2 0x56c4e14cc18966 0x22be0ad88ae9387) (w 0x1d0a4e7c15b139d 0x56c2f2474382b6 0xe0ad80028bcb 0x1f3a2f4c15b0bd1))) (q (q (w 0x56c2f947cf82b6 0x19c60ad86708be7 0x19622f8c15b0be1 0x56c32d465982b6) (w 0x19560ad86548cb7 0x18022fec15b0bf9 0x56c3a3460182b6 0x2cd60ad8b348e8f)) (q (w 0x27d207cc15b01f1 0x56c48649f582b6 0xab60ad82ac921b 0x7925bcc15b16f1) (w 0x56c57841e582b6 0x2d360ad8b4c95e3 0x274a3dac15b0f69 0x56c59649d382b6)))) (q (q (q (w 0x2b2e0ad8aca965b 0x31aa5dbc15b176d 0x56c01c4c6b82b6 0x56e1d6890c8073) (w 0x330e2bd8577100d 0x33162f886410351 0x1e7c663c6850dd5 0x33262f886588f3f)) (q (w 0xce429f86710e59 0x1cb643d89730732 0x1f4a665c0cd133d 0x157a666c83702e2) (w 0x4d43b14ccf8a9e 0x13441bc8526826b 0x33460b884c71302 0x334e0be85f10c71))) (q (q (w 0x204266ac57b101d 0x33662bd8cd78aea 0x336e23a84291725 0x33762ba857710cd) (w 0x31c66fc0f31945 0x2c008870499c3 0xd72671c84b002a 0xba45bc4ce58be6)) (q (w 0xd3a673c3050616 0x3252674c3ad0666 0xc40e94c95870a 0x8640a1403183b2) (w 0x5944e442198436 0x2a4e54984ce9393 0x33ae33486e90891 0x9ac136802519a5))))))) (q (q (q (q (q (q (w 0x33be14b827899db 0x33c623c84750d81 0x2fc2679c2230a7d 0xc4c6724bf1858a) (w 0x33de07183f099eb 0x33e612b80f30519 0x42a67dc19d12f9 0x15bc6554cfd8c4a)) (q (w 0x324618c8c9099ff 0x2432680c04d0ce1 0x2fec3c94d03882e 0x31b426f479390de) (w 0xf1c2ad4c6d89c2 0x27f2682c84b0bc2 0x10024fec47b01e6 0x1302683c47b17ca))) (q (q (w 0x23e42704d0988be 0x14640fb81f310ae 0x23e62bb886a83ef 0x2f5a685cae717a5) (w 0xb1c3c94d0d88ba 0x1e4e28c82b7058a 0x228a012c02502f1 0x15d44354d0f81e6)) (q (w 0x344e2bd886a9a23 0xc641a785e11371 0x1adc67c87f503ee 0x2f4c37286e10d06) (w 0xcdc689880b05de 0x1024416883d0796 0x21ac28c851b0816 0x23e44308d1110e6)))) (q (q (q (w 0x21ac2bc840c83ef 0xb0c32d4d1383ee 0x223443d4d158572 0x202a68bc8991186) (w 0x20f44fe8d198af6 0x7dc4258d13080e 0x3444439886b047a 0x344e2f0884a83ef)) (q (w 0x164c2bc883d13fa 0x2cb268ec23d1a37 0x227448d8d1f8d16 0xae416180eb0346) (w 0x228c48086950d2e 0x8f428783091996 0x33412b88f910c2 0xa7427087f510ae))) (q (q (w 0x73628c8d1d039a 0x3cc287c5791079 0x8f43fa87931712 0xa7468d47939016) (w 0xbbc0e6882d0f26 0x7dc11e857b1016 0x7364358d1110e6 0x2a242228ca70d49)) (q (w 0x244c41e41f7859a 0x164c2f085791096 0x2802352c8f910c2 0xeac1e3884b08f6) (w 0x15e42c6883d0ab6 0x95428c851b0d4a 0x21840ce81f303da 0x273a352c7dd11f2))))) (q (q (q (q (w 0x34623c9c25904b6 0x2b3a352c1cd0d4a 0x11ec5d547f58ce2 0x1c447c88610a1e) (w 0xeac2c5855a905b 0x1f7428c851b105a 0x146c68281cd0d4a 0x7b40e682550a32)) (q (w 0xb2c48641cd83e6 0x14ec32a41ed857a 0x7360e6886a83e7 0x21ca12ac3371531) (w 0x169a0e6c1cd1a22 0x2fda352c597085e 0x1c4559482d85ce 0x1f7411e857b1016))) (q (q (w 0x73419b850510ae 0x142c28788f910c2 0x72a0e6c86b039a 0x103c261450f80e2) (w 0x2264499825491f3 0x24060798aaa84ab 0x1572134c2690615 0x244e28c851b039a)) (q (w 0x29c249fc93f19f1 0x1cfc2e54a01866e 0x3cc1778be5117a 0x176c4894a9988f6) (w 0x2e262ea89129557 0x2fde63a85f10c81 0x341c45e84ef12c1 0xbbc54c847b17ca)))) (q (q (q (w 0x20f4689896181e6 0x15ec2bc88611016 0x2e2443985950aee 0x202e555886f1226) (w 0x32aa437c16704e1 0x1b7c38d887b0ada 0x1e6e23d879b0eba 0x2082489c3cb07b5)) (q (w 0x27bc1a74aab819a 0x142c3ee49ef899e 0x1ad44d547dd9016 0x11ec25987dd0df6) (w 0x15841d5857510e6 0xcdc0e685190a36 0x202c2808861107a 0x9145598d1890e7))) (q (q (w 0x212c1e3877700de 0x1f7441e833710e6 0x141442b850110c2 0x146428d85611016) (w 0x202c2c48579039a 0x1406477830a839b 0x1cfa28cc3750615 0x146e53488b9117a)) (q (w 0x1cfe177858981e6 0x169c3bbc9b11359 0x202e38d8caa8fbb 0x2e4241ec17104d5) (w 0x253c0e5484b85de 0xc641ef48578616 0x21ce05e8b2c90c3 0x24d2477c0eb0211)))))) (q (q (q (q (q (w 0x9741454ab385ce 0x11f429c85c49713 0x33418c88209723 0x124c20284bc9957) (w 0x10bc5764d0588be 0x11fc1fd4aed8632 0x1c8a688c33707a2 0x273c27a4d138bfa)) (q (w 0x346e2f88b789a33 0x5b60b682410395 0x2962364c6c90771 0xc842694a5981f6) (w 0xddc25a4d1d82e6 0x12d2690c3b106ae 0x348e1d883151686 0x19c03085e90cc1))) (q (q (w 0x7344354d25848e 0x21ae22085a6839b 0x349e08780650be1 0x19c2694c07106ad) (w 0x2f4a695c6550336 0x3c42f94d2d866e 0xce43384d2f81da 0x34ce21a84b49a63)) (q (w 0x3cc02380451469 0x28d60bc84d6808b 0x34d60d486010c79 0x34de17882eb0cb1) (w 0x294269cc3cb196d 0x8a465e4a5181be 0x159c2794d3b8b8e 0x34fe1b985ae9a7b)))) (q (q (q (w 0x12d20adc42b02b5 0x350e21d8d418762 0x3dc3384d45921a 0xc0c0de897c9a8f) (w 0x89411684f29a93 0x352e58e84ce844b 0x5226a6c0330655 0x3c4085405580aa)) (q (w 0x35c3614d4f80be 0xcfc1ff4d5181ba 0x24ea6a9cd2f0be6 0x2d0c1ed4d558bbe) (w 0x98439b4b43863e 0x2cda0f1c51703c6 0x2e52130c963067a 0x258e24083fb0732))) (q (q (w 0x19c40f182610d81 0x24cc44c83cb0006 0x1a14375844a8007 0x9861e5886083c7) (w 0x1732375c49917d1 0x17c0864b378bb2 0xb7c2328aea9aaf 0x14842d44aeb82aa)) (q (w 0x356e18f83da9ab3 0x6aa6aec8e910c1 0x6ae0e381cb043e 0x313a6afcd2f187d) (w 0x16643d64c4f8bbe 0x16642d447ad8e46 0x167e2cf87369ac3 0x5fe0e3817f0391))))) (q (q (q (q (w 0xf7c1ff834b0215 0x126465041c78796 0x1604433434b8bb2 0x359631289ba9ac7) (w 0xd726b3c1551941 0x11fc24085951a72 0x35ae54285249ad3 0x35b6161817504e1)) (q (w 0xf2c6b7c0cd10c1 0x35ce0b68d369ae3 0x32826acc2cb1ab1 0x5541a54d758bb2) (w 0x35de14387368697 0x33926b0c2bd1ac1 0x2d9a6bcc31b0666 0x2d9e2de827f0a3a))) (q (q (w 0x9c25acc01d16b1 0xd726bdc1690586 0x172c2e483990b36 0x167415385c89afb) (w 0x36061c884b29aff 0x360e402858110b9 0x112c37483330cd1 0x1a1c264444b86ee)) (q (w 0x167a264c333066e 0x132619984c90d0e 0x167e220842f0d81 0x2e92046c22b0119) (w 0xce46bc422b8a52 0x99439b46e98626 0x6742e0867684cb 0xd4a2e0c28f051a)))) (q (q (q (w 0x137a031c33900c6 0x3d456f467789fa 0x1fec2be87f095bf 0x36161c9834e9af3) (w 0x19da092c1250609 0x361e3f787f11196 0xe0a0fcc1cd03f1 0x7344bf4383839a)) (q (w 0x276e0e689da92ff 0x259a107c1cd041d 0x7340054967839a 0x460e680108017) (w 0x2dfa00ac1cd0029 0x7345ce4b7f839a 0x29be0e68a6e973b 0x31e2630c1cd18c1))) (q (q (w 0x7344e44c79839a 0x1c1e0058706839b 0x19624e4c0ff0529 0x23a44d64d8985da) (w 0x363618c8b6c9b17 0x363e00580150de9 0x2c00a80110e01 0x364e19883fe9b23)) (q (w 0x32ca6c2c3971b09 0x443834d9591a2 0x2ce43774707802a 0x1a4a20dc5670836) (w 0x152a349c00b002a 0x365e4b3854b85fe 0x31d26ccc2ff03f1 0x20401f4d9b965e)))))))) (q (q (q (q (q (q (q (w 0x11e02383fe807f 0xc0a6cec56b04d5 0x33b61358ced03fa 0x367e15c82c30cb1) (w 0x1fb26d0c2cd0efd 0x36742d54da3819a 0x369629484e69b3b 0x369e07b833907fd)) (q (w 0x299a6d4c4c709a5 0x5542604dab9b2e 0x36be4bf85b89b5b 0x2dce2e88d9716e5) (w 0x7e26cbc1551ae9 0x7e26d8c249049e 0x50c0a080850232 0x6146774db392fe))) (q (q (w 0xbec17b81f89b6b 0x36e62638c749b6f 0xc1a6ddc18119dd 0x12646b343079662) (w 0xb0c0ba826a9663 0x1a4e00886929acf 0xd725d7cbaf0e15 0x2b8c6608d2f0722)) (q (w 0x36f623d80cb0966 0x24b215ac2b503f1 0x37064b38dbf9b6e 0x8a40d44dc385ba) (w 0x33d618d8cf49b8b 0x17ca6e3c337108d 0xf7a6e4c0bf0196 0x37366e48dcb99ea)))) (q (q (q (w 0x34ba6e7c0f119e9 0x3746217835d0196 0x223c47484c71685 0x37561dd84c09ba7) (w 0x26f40fc4dd78bbe 0x2c541814dd99b6e 0x3776338859e9bb7 0xf7c1ed80c101a6)) (q (w 0x816102817c8183 0x33d26efc26f04da 0x230c60b4de18902 0x1e844e687c09bc7) (w 0x3ec40e49cd82c6 0x238c55e4de581fe 0x15ec3fb4de79966 0x37ae06387949bd3))) (q (q (w 0x21326f6c0c70f15 0x160443b4def8af6 0x23344718cb29be3 0x1e626f9c7f10e8a) (w 0x36fc4ed4df5818e 0x1d346f2827b13ee 0x37ac05c874d939a 0xfea4e6cde90af6)) (q (w 0x2624476888b1b7a 0x276c6dd4dbd8796 0x379414a82fb1b6e 0x35c06e881d0366) (w 0x23aa3a6c7c10e9a 0x23ae1e58a1d0872 0x37020fbc59503ed 0x7dc43a827b13ee))))) (q (q (q (q (w 0x37942c28863098e 0x1f0c62b88590f82 0x275a0fbc7950796 0xba3e1c595059a) (w 0x259c16b81ad1b62 0x21d43e08de50f8a 0xad2017c3cb0f86 0x60405a8db7125a)) (q (w 0x370c3e28cef01ce 0x21d43e083d5005e 0x7dc1e587950f86 0x15ec6f889cd0e9a) (w 0x924018402f9bd2 0x177462240e78a16 0xad62ba87fa83ef 0xa5e14d82970fed))) (q (q (w 0x109c643402f805e 0x155c43184bd1966 0x155e18c83cb0a06 0x2afa3a6c06d0ef1) (w 0x24b616684450eee 0xf7c4e6cda71b91 0x1a044748d691312 0x32f24ebc3cb0cf6)) (q (w 0x30444454a1d84ba 0x2e44944c1188f6 0x311613c827b02ce 0xeec643c4530e75) (w 0x33be26184bf0472 0x151c44c8d9309f5 0x1b6c26988630e16 0x33bc2ab81d302ce)))) (q (q (q (w 0x276c12483190796 0x15bc0ca8c450f82 0x11cc4eb828d0522 0xc6420780f30e7e) (w 0xbbc1e583f507aa 0x30422abc80d02aa 0x155c4268c1181e6 0x1e522abc02f101a)) (q (w 0x155e1e58557125a 0x103c496c5d919dd 0xfd41ea81550932 0x7e26ddc8771b27) (w 0x155c6dd4c5f98be 0x122c231873a9b77 0xf1c49684c5092a 0x22b26dfc1590bb2))) (q (q (w 0xf2c1ef8dc1941e 0x2f4c0ef84b49b87 0x1b740efc6f901e6 0xf2c18c89e10c3a) (w 0x37a64268437101a 0x37a25ddcbbb17a5 0x266a6ddc02f1b76 0x15f443183370836)) (q (w 0x1b7438c87530b56 0x29cc4f0892f0a3e 0x129c1e58319135a 0x3704544441b90ee) (w 0x2a263ca83cb1bd6 0x1e5416684450835 0x218a20dcdbb0aae 0x24342be82ed060e)))))) (q (q (q (q (q (w 0x33a456c82c108ea 0x1acc37c87190ea6 0x24bc290851f0d2e 0xc644d68a7313c2) (w 0x213416684450796 0x155c43b87950836 0xb06017880d1b76 0xc1e2ef83c70989)) (q (w 0x21d220dc4970e75 0x278642685579aaa 0xa42539c4971bad 0x22741778adf1a02) (w 0xc8430d86ef0d82 0x33846e18109072e 0x110c2188deb14e2 0x203407989e10f2a))) (q (q (w 0x9242a6856093c3 0x28822d9c9670b66 0x3cc2ab8d019bd6 0x20341e5884d13c2) (w 0x36ee24e873a93c3 0x370623d8be51115 0x109c21c89170f29 0x317c239854a9bd3)) (q (w 0x37a468088d905be 0x1f041e585d116e2 0x37de18c8dc29bd3 0x3cc6e08de910ed) (w 0x278643a880d13c2 0xadc16f8deb15e9 0xf2c6ca89ac9bf3 0xbc16089e09b2b)))) (q (q (q (w 0x21dc24c8b368583 0x8d44318aa905de 0x74c0ca81cd046e 0x276c16a82db0492) (w 0x6142838c630f82 0x8d64c481c6839b 0x19ec34088e90c46 0xf2c0e68a8893c3)) (q (w 0x3cc4268859101a 0x2e413e41cd901a 0x6141e58a21166f 0x20340e680f3086e) (w 0x7361608859005e 0x1382631c2df04f1 0x9e26fdc5290a0e 0xbbc2424df99bf2))) (q (q (w 0x10c434286f11bf2 0x340467083970886 0x318c3ca83cb14e2 0x21640c2880d094e) (w 0x10e4680448590ea 0x370443b88e50f2a 0x213443a88590796 0x734079880d090a)) (q (w 0x736017880d0582 0x218a160c2ef15e9 0x1bc619b84858afa 0x164a3bbc7770b55) (w 0x317a631c50b0bc2 0x22646964c5f93b6 0xf2c19b834f0d62 0x37e63388cf099c3))))) (q (q (q (q (w 0xa3230cc61909a5 0x238c6564b1f963e 0xd3c29b89b891c7 0x14fa4dcc337195a) (w 0x1cc42e389db043a 0x10bc3438c6b0f1e 0x2f4c3bb8333088a 0x201c66e87bb0b2a)) (q (w 0x1474290851f1372 0xadc2bb83cb13b2 0x34b443249b98632 0x1c443a989b9101e) (w 0x226449988c30d6e 0xf7c36786d5125e 0x17842bb83cb0632 0x9f405c82790a16))) (q (q (w 0x2b2a4dcc1cd005e 0x10417783030406 0xf7c2d48d510636 0x1a0c47488a50f1a) (w 0x1b9436e84450d3e 0x16540798cb3194a 0x201442d885d10a6 0x2b2e05c82b70796)) (q (w 0x20444018c4b1985 0x34b669688469897 0x304421b8ca519b9 0x219419b8a2a9823) (w 0x312c6968c1110f2 0xc641ef86cf1132 0x26e42bb85750796 0x9e413e80b91596)))) (q (q (q (w 0x73401785750aee 0x2b2e6e4835c9373 0x1cf636c856f0e79 0x369c19c80611535) (w 0x9ec4ed821d198a 0x3cc1e589d70522 0x312e67e86e49823 0x1c2c220842f0005)) (q (w 0x186407880af0196 0x131c36d8bbf09a6 0xe18c83cb100e 0x1e3c1778c110e7d) (w 0x2e406380bf0196 0x171c6e28292815f 0x147c1ae8c6b0c86 0x135c199847f0a42))) (q (q (w 0x1c446d38bd31116 0x15bc34188991186 0x24a436c86cf0daa 0x33742ca80af07be) (w 0xf2c00180f30db6 0xc642bb816702c6 0x219407986da8007 0x15dc0b38003101e)) (q (w 0x7344dc802f0376 0x35a40d28dcc8007 0x2b84148848108fe 0x23a43b082ef11f6) (w 0x1b9436e89890d06 0x214c07985951966 0xc402885b10ba 0xbc1e585750aee))))))) (q (q (q (q (q (q (w 0x15d442e4003839a 0x76c31289e8815f 0xf7c6d881670db2 0x311454182d7177e) (w 0xc641e5850b17fe 0x15dc40384c70f4a 0x142c2ed85928527 0xa4c47dc40d0c33)) (q (w 0x370a149c3f507aa 0x2ffc3c789b9818e 0xf7a4f4c3190aee 0x1b740b388e9166e) (w 0xcdc0798bd30db6 0xc640e683cb13d2 0xfd41ea829311f6 0xa4e00181cd005e))) (q (q (w 0x288419e84310ddd 0x3cc1e58cdf1436 0x31c5ff878c93d3 0x16e415b82c0966f) (w 0x1e32160c0f30bba 0xddc1608bff13d2 0x129c65283df084e 0x214c65986dd11d2)) (q (w 0x2cdc1e580f30aee 0xc149880511f6 0x73401783f507aa 0x138401d8c9a8007) (w 0xa4e13e803b89c6 0xc160c509030a 0x1b8a001c1cd07aa 0x22220e6c33f034a)))) (q (q (q (w 0x11408648fb85e2 0x2cde21b8a2093d3 0x2f1a5dfc0f31b81 0xa425e3c31f06f6) (w 0x3cc177873f13ae 0x31162908cbc9823 0x1fc43a28a9b1965 0x326e2bb87f098d7)) (q (w 0x23a4312889903bd 0x35a20efc6d90d9e 0x73403386dd0be6 0xf2c3f88c6b1966) (w 0x1cfc4eb8adf01e6 0x1f9467ec57705de 0x1fdc2ba87fb005e 0x1a0c5704d2d8006))) (q (q (w 0x32cc0e686e519ea 0x326c6a8c0f30796 0x120423f8d2d1b8b 0x1f943fc82ef0e7e) (w 0x1fdc2ba87fb005e 0x2a841ed4d2d8006 0x16c28581d69543 0x379c6358167032a)) (q (w 0xf2c3f789c10db6 0x13024e0c7f10fee 0x16d40ac85331176 0x109c4d783ab0ed2) (w 0xf6c1ef834f00da 0x3cc3fb85dd18d6 0x1b8435b86dd11d2 0x14ce1e5874517a6))))) (q (q (q (q (w 0x132c18888cb09bd 0x3cc4e085090a66 0x168401787e50aee 0x14ce00187f71a5a) (w 0x15d43fd8bbf0fc9 0xc3fb85330fda 0x306c6704003805e 0xf5420783191b2a)) (q (w 0x2a240aa80f307ea 0xbbc079876d08e6 0x26e42ab87948a67 0x203429985578632) (w 0x14ce001829d005e 0x46c1a2805700a9 0x15441e0873b09f6 0x34ea02ac1550776))) (q (q (w 0x1b3c165851f1186 0x109c4d687771542 0x15bc12e8055097a 0x30444eb8195051a) (w 0x33bc2ef88750b2a 0xc644dc879502aa 0xf2c1fa83d5081e 0x3cc177876d08e6)) (q (w 0xb2c2d28a3480af 0x218c2818056868b 0xa74017880d0a66 0xa7442688590006) (w 0x364c42640578006 0x155c14e8a8910ee 0x15c14e884d10b2 0xc14e802f101a)))) (q (q (q (w 0x26b44688da680af 0x1cf426945338796 0x14cc338455187b6 0x2cdc06580bf19e2) (w 0x3cc1e5843711b2 0x159c3a985a68aaf 0xc7c1ed8aa1125e 0x155c406473d8a3e)) (q (w 0x15c21b873d005e 0xf2c001829d10b2 0x369c03086048aaf 0x155c6f488748c0b) (w 0x3cc02b8dc110ee 0xbc001829d101a 0x73402a886280af 0x5543388ca1097a))) (q (q (w 0x1204608859f032a 0x109c54480f30796 0xf6406580bf08e6 0x7361ea83f5081e) (w 0xf540e68d9710ed 0x11cc2138a8907ea 0x36120e6c29d0a0e 0x1bbc2abc3331136)) (q (w 0xa740e6884c8e7b 0x139c6a681d4839b 0x12f42a985590782 0x156620785071942) (w 0x226e6e186e91435 0xf2c39e48bb885e 0x278457088ba8e7b 0xa7440680f3039a)))))) (q (q (q (q (q (w 0x4241ec8556839b 0xe5c5e986e50c4a 0xf2c0e682ef0dde 0x110414e880d01e6) (w 0x22d43bc41cd885e 0x22ee1fa840f1b7e 0x1cfc43b83f50695 0x2a241ea8427039a)) (q (w 0x73614e884d101a 0x6542a98c851821 0x32842ac84bd10ee 0xf541fa840f1aea) (w 0x4ec13f434b8a0e 0x4ee12980950152 0x186c6b488991399 0x1de4036810d0c3a))) (q (q (w 0xf2c07980b90276 0x118c2ca873b1366 0xd2c43b84b908a6 0x141c0aa892d19de) (w 0xfd42078a89030a 0x43209dc47307aa 0x4ec426434b9406 0x73414e880d053a)) (q (w 0x1cfc45d88768277 0x3cc1e583d50276 0xa74426880d1512 0xf6c3028cf48277) (w 0xf2c46c847903be 0x2cdc0e6c0bf01e6 0xf2c09d8437179e 0x4ee14e880d01e6)))) (q (q (q (w 0x226a0efcd551bd5 0x105c07989e115c2 0x213443a81df19be 0x13fc01d827e8973) (w 0x340454e82df10c6 0x61407983cb07aa 0x213443a84b903be 0x1e54500886283bf)) (q (w 0x21dc2e9893b0afa 0x213443a81df05de 0x236423a81cc83bf 0x286a0e6c0f30796) (w 0xb7c13f80b90de2 0x12e60c284390f2a 0x2f6431283491719 0x12e40e681091436))) (q (q (w 0x77c0798dc110ee 0x203402b813b10ea 0xe001802f053a 0x15e6d383391535) (w 0x37241ae83331841 0xc1202bc3cb00ae 0x31ec34a870b068a 0x17c41ae86390aae)) (q (w 0xf2c02b80611b92 0x32c05f842f0882 0xbc3f281bb07b2 0x19c6ee413b8006) (w 0x2b840858da70aae 0x1a0c312889918f6 0xc6446786d90d9e 0x4ec3f780f30796))))) (q (q (q (q (w 0xc3f7802f0fca 0x6a40ee81788277 0x18e432082910aa2 0x1b542f886830e22) (w 0x36544d685330db2 0x32c0d4c3cb0632 0x7360dd80f3017e 0x77e001802f0fca)) (q (w 0x2b8408580670351 0xf7436c86830c4a 0x3cc1e5813b03be 0x1fbc01787e50376) (w 0x2b4c086413b8006 0x77e0ac8bea8353 0xd160d4806d0ed2 0x105c2ab81e306e2))) (q (q (w 0x1f9407983cb08e6 0x109c3f687f9005e 0xf6400180c7135e 0x1a0c28e8b1e8973) (w 0x31ec37288c90e16 0x14ce079888b0eda 0xbc3f283d90972 0x109c001813b0fde)) (q (w 0xa342b78bc68973 0x105c2ab868303c6 0x233c4dc85330db2 0x1fbc07983cb0632) (w 0xbc3f284b9084e 0x288209dc0030276 0x3cc1e5813b039a 0xc3f7802f0fca)))) (q (q (q (w 0xf2c2a18df28277 0x175c24c85cd0a6e 0x4ec17382ef0ff6 0xbc3f280f30fde) (w 0x4ee00187ed0fee 0xc1433381ff048d 0x1b9434a86830612 0xccc2ab8bd318f6)) (q (w 0x37242f8835d0cca 0xf6402b806d00c2 0x3cc1e580bf0196 0x1cf202bc42f0882) (w 0x35e20e6c7f719fa 0x18467a84811672 0x1b84312871d0216 0x7343748bd30dca))) (q (q (w 0x15bc66f80f30796 0x15c4f08ae1051a 0x15e217844101e6 0x1bbc1ec83331435) (w 0x1da403688b50352 0x55426083ab0dd6 0xbbc3fd85d70932 0x1114217878100ae)) (q (w 0x1fb407983cb0882 0xd1202bc4270fee 0xdc40e6c9af01e6 0x11cc20b855703c6) (w 0x1fe421387ed0796 0x31c01787e500ae 0xd161ec81bb0006 0xd1425cc76d0569)))))))))) (q (q (q (q (q (w 0xbc3f287f701e6 0x2b8437443458006 0xc4c0f189e114e2 0x15c07984811b86) (w 0x12e43fb82b5082e 0xbc3f280f3068a 0x15e00187f70376 0x15c1a2c2ef0569)) (q (w 0xc3fb802f0fca 0x371467e87f680af 0x1db423f84810fee 0xc01787e501e6) (w 0x14ce35b83548973 0x33d45e980611585 0x13041d581cd0dd2 0x26bc05f846502aa))) (q (q (w 0x11cc23f84810796 0xbc3f280f30eda 0x1fb425c87f90bba 0x361a0e6c0030fee) (w 0x4ec26583111aa2 0x3cc3b6847f0902 0xc25c802f0fca 0x1f9407981cd17b2)) (q (w 0x15e02b8003005e 0xc02b82b50fed 0x4ee2328c2280af 0xbc3f2834500ad) (w 0xad202bc0030fee 0x1f9407980571b82 0xe00187f7005e 0xea017c3bb0b65)))) (q (q (q (w 0x15e19b886309fe 0x1cea0e6c463190d 0x36ea1a2c48b092a 0xa7416044b98946) (w 0x1c7467f828c8583 0x32cc37286e10d06 0x1b744748c648a87 0xc641e58cb30db6)) (q (w 0x15425e4551898e 0x15636e888b08e6 0x23a44c48da70181 0x1db433d86810902) (w 0x154e12b82ef051a 0xccc53489571335 0xf2c2a945578902 0x103c65580548aa7))) (q (q (w 0x140c2a9880d036a 0xf542a8886302aa 0x29f43ca831907ea 0x16541638777084e) (w 0x1561e585d910ee 0xe42a8c2f11bb5 0x180c1388d6d02ee 0xf7c34b875b0db2)) (q (w 0x33407885599956 0xb1c1e5831900aa 0xc2ec88770b2a 0x42a02ac87510b2) (w 0x156430e80f100c2 0x16ce1e583191956 0x33400145cd8b2a 0x181629b84fa8ba7))))) (q (w 0xf7c49482650d9d 0x120419e8bb884cb 0x1562f080548db7 0x2ea2378c2ef1a1d) (w 0x22945558a3f0622 0x1b74301886f058e 0x1cf606682c70dca 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,761166616981053492),(3,1026939476591943827),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,10773132750418941878293),(21,130868728892618215167950853),(22,515044718053547161499015979150),(23,5192923324204937777502104847720610),(24,8560118009301034123397),(26,1026920227353051177),(27,68916889244796382031904925),(28,6247244619348885847475056300572676),(29,1044961021859758229),(31,59243416400319521383055493),(34,12618969110134265028615),(35,12617964804666367746055),(42,636377350932049883379717038165),(43,614087478310902239630046453831),(44,591804859909034297331337461895),(49,1477228511097069575),(69,175930383761463),(70,1216014784571498502),(87,136904499511396),(88,1270064574820999191),(91,959366236768223379),(96,6896328782291059824829048933490694),(115,9187307307257403064453),(124,3173083187703512612868),(126,136353871487108),(136,15053002578593220976646),(137,180326417072145),(146,1441203012210237461),(148,85837127758382136922685460),(152,8191349768708831756430),(154,25703202876),(157,9445872500154973225117),(173,2535563673064669888497507639869484),(174,990910679572062229),(175,9445746396616225054880),(176,38387195238940656766722086),(182,1333121018059104264),(188,10773132750418941878276),(189,10773348927599370633253),(190,10773348923201055662084),(191,732948758531360015135107252228),(196,828761848849604741),(199,810742502202318980),(200,1026915284316102788),(201,1026919682631049348),(211,10846928735012546469894),(212,43985028694024),(213,732949363068065805943653335046),(220,1035927981531652230),(224,136903559659574),(225,1531292598487629853),(226,886454532439467932373360123940),(227,103375702624076647056457748),(230,1117016417478754461),(239,9335065933273747398801),(241,307041169819187842248950251548),(242,307041168527758110209454997532),(245,13209309965288424849455),(246,37782842978067640652111918),(249,119688342114800850189107244),(251,1139547610023428253),(252,102266259734690),(258,10773348932546904498180),(263,77380550686333686760734924),(268,8744747577974843482260),(274,1612345298024652847),(275,1396146124410445839),(277,139103590686940),(279,128452426897000134244352014),(282,129669839200694831606317076),(284,9445746397714998100125),(298,1860043277261791270),(304,1531279404482338836),(306,2474704065155258334920596617863188),(307,126035018141776923609833493),(308,1441181021038223381),(329,8560320691076481851556),(331,101717107875892),(342,262462330902642123870004674578),(343,130870721258093759498174490),(345,1135011022027194523),(346,136901278285876),(352,1121522215525195945),(369,436899746759016496),(387,9335065932173967360145),(390,887298196832829572),(391,126458200121478),(405,116561924366468),(406,125358017388676),(407,125358554259588),(417,1139534415213011140),(418,1148554259522642124),(419,1135037413527748780),(421,34088081866760),(430,1837526928123871308),(432,923326993851793540),(434,932334193106534532),(436,986377388634980484),(437,119860593524899),(442,21542109192),(449,77380550686333686760472748),(452,208915598762076),(499,8560320693827206938773),(525,1117016417613070540),(526,1603350193599430733),(529,9371954918370892693659),(549,2515281263158786803708347927797788),(578,17114792038),(579,1589840494832894014),(589,136354408882380),(591,932341890627543180),(604,140204377366732),(612,4605275406414685949412106369298170022514343986),(614,130307430326404),(621,128106796458149),(640,436900847075950640),(646,1117020816129425449),(647,162730942472228),(652,32988570222600),(653,38388006882169101574660118),(658,1639370194458083372),(659,1639378441399271468),(664,1153060607593193645),(665,233651590184968),(666,1648386740299874350),(671,1648378493358686254),(672,1153060607526371541),(673,33249260460539738191224854),(676,9445881511201579065520),(677,140754602934447),(679,1144045712428351662),(680,14094753694022032130095),(681,2576175536713327825009879699333142),(683,4686035992510108131383),(684,172883715272957966974168034503667682017286),(697,1927607717301207090),(708,4686035996358532907063),(719,14610384314611744284750),(726,9445872497403710840981),(729,2576168109073608630578839611154452),(736,562214267069036816479660004715971211501590),(742,2576175536713844342860489005899796),(745,761166616981053461),(754,213856219611140),(755,27649032200),(756,216055242866692),(757,13209454080476299665487),(758,3449113),(759,129659803073003585993244677),(760,222652312633348),(761,224851335888900),(762,1603340847750471748),(763,15385147558008749203476),(764,4612100396326377136148),(765,436899746759098376),(766,1751958533056086060),(767,562996686222671901),(768,1769972931565568044),(769,3547445),(770,1044962120431878255),(772,3318029),(773,3350797),(775,3318031),(776,3481873),(777,3547409),(779,13208332681418425835527),(780,1139547609419415721),(783,2629913),(785,3514649),(786,3547417),(787,3186971),(789,3318043),(790,3350811),(791,3416349),(792,3514653),(793,3547421),(795,3252517),(797,3350821),(799,3252519),(801,3350823),(804,2892073),(805,19931496456),(807,3547433),(808,1373656166504710220),(809,16644759606),(810,1783483730447679532),(811,126035017979635242799349786),(812,1819512527466643500),(813,1842030525603495980),(814,126941712344346214680379418),(817,121332028120386467543837097988),(819,1396146124343336982),(820,1751958535203831884),(821,1769972933713313868),(823,27917795388),(824,218254266122244),(827,129757876101316),(828,1860056471401062438),(830,3137847),(833,3547447),(834,1806001730732277836),(835,1824016129241759820),(836,218259904036963),(837,11363649242107861958661),(838,1585335794821480533),(839,572024229194088508),(841,981897982156013608),(847,3547457),(848,3252549),(850,1711436585126027349),(851,3318085),(854,3318111),(855,193520556802127),(858,3449161),(859,3481929),(860,3514697),(862,1878068121400131634),(863,1945622115810689074),(864,1783483732595425356),(865,1026900988382969956),(866,954843394345042004),(867,1134987379439861884),(868,32040076400018327283007504),(872,1535784104560877606),(873,27917451272),(875,38386973855493776128655380),(877,38387453520385335926317078),(879,3449175),(881,255041945254946268964603609110),(883,1143994578694602878),(884,32039855025580842439712786),(885,1148541614802862225),(887,38085074460002242498510924),(888,572004987136565301),(889,963850593599782998),(890,819735405523927094),(895,175925887311889),(896,1035908187637710950),(898,1008886589873487968),(899,981897982156111924),(900,657604719426961424),(902,1878069770868924493),(903,4686022485557973049373),(904,3481957),(907,2941225),(909,3449191),(910,3481959),(918,56827072960676825969641413021031088132),(919,107605761626495690282967060),(922,15385039458423552778281),(923,1860053722890649650),(924,115465033918153988346667030),(925,136354073264332),(926,103673949352597695295561781),(927,572025878461734967),(928,1139534415213011092),(929,7220787912409933663545093641322532),(930,1035926876180766772),(931,14648255077280829849604),(933,562984041973194790),(934,16644177929),(936,1400689310483333182),(939,3137877),(940,98966516506685),(946,9445746397716005191887),(950,38386863152510234679238678),(962,9445872506201682968733),(969,262474420123940274566078980100),(973,4686036005155699957847),(975,2515281262251981731508037960171548),(977,945892588104301574292467490895),(979,193528878342238),(980,1391662868097286164),(982,960756323050454903268911308844),(984,1139547610493526228),(985,120960574455877),(986,37480722140567033904218156),(987,1720444882952609847),(988,9445872504003465158832),(990,572017632124321840),(991,139103590645948),(993,4686035991410394767380),(994,103366442524805),(995,118761551700173),(999,32039670540121858879045636),(1006,37783433354955438108090450),(1011,1531279404817883165),(1018,314468810091802611544410341380),(1022,1265562078530797588),(1029,1896075923175522391),(1033,414377899525832712),(1034,436895897662758920),(1035,436899746759081992),(1036,8117526712485455462408),(1037,7221379674953011468425913254453316),(1038,136349240836228),(1039,1032498819066746063026261762116),(1040,15384967400829514850324),(1046,1153061708313141311),(1054,11363649245956354228265),(1061,4685936895723636596744),(1067,270242368673054728),(1072,1531279404348096532),(1077,14020088513050138288205),(1081,421967749342139651675265246215633931247620),(1085,1540287703718486098),(1086,12618036870511105556559),(1087,1139547059999383580),(1088,9335169523761287766069),(1089,29319845542759644696551432),(1090,436900846270316552),(1091,436900847075622920),(1092,1720444885033271358),(1093,1540282755446382614),(1094,1720444882952806462),(1095,3416421),(1096,1265563178176659478),(1097,423386198426435592),(1098,1387155418501259314),(1099,1387155418501275701),(1100,3383639),(1102,3383607),(1103,2547993),(1104,279253417023684628),(1105,382840056878374934),(1106,3416445),(1107,4612172460519632535612),(1108,4612235513113774637133),(1109,32988570238996),(1110,153937466810388),(1111,38387490413869084560539692),(1112,1265563178176782358),(1113,1265563178176757782),(1115,1860056471401062422),(1116,12655038443398636167190),(1118,1540282755446104086),(1119,1396149973036736534),(1120,1531274456680013844),(1121,3383679),(1122,3137917),(1123,169330361147421),(1126,1612349146651205702),(1129,25568968752),(1130,140754468774108),(1131,1580821749363753036),(1132,3579091739247999860758),(1133,4686022494356415168604),(1134,210562987049040),(1135,1544781406935744532),(1136,3121461),(1137,1544795152240648279),(1138,1148557008569802909),(1139,107606942186586264648056868),(1140,3416405),(1141,4685909891720541347860),(1142,3514721),(1143,153935319040019),(1144,279256165802983460),(1145,169878707732528),(1146,3449173),(1147,115465033918161135642271766),(1148,633900261816965557705730818208),(1149,1720444885033271343),(1150,3137857),(1151,279253416688271382),(1152,3800421139085154246694),(1153,1860020734655873062),(1154,1387155418165714980),(1155,139654687866966),(1156,16711139414),(1157,1139536614907412668),(1158,32039854985043497118449708),(1159,959370087072440467),(1160,140754468700221),(1161,1531274456680013892),(1162,1603336997244919844),(1163,1153060607593193629),(1164,1139529467276009620),(1165,3416373),(1166,1153060607593390268),(1167,1153060606586618013),(1168,270245118055989268),(1169,2793781),(1170,25692699239112873404039188),(1171,2924885),(1172,30528992889958886600376340),(1173,1139527816062607517),(1175,3514709),(1176,1153060607593250925),(1177,3383655),(1178,1720444883154198590),(1179,77380587521269540660576461),(1180,1531270607113969684),(1182,115465033918152339079282710),(1183,391847256468676661),(1184,1860016886029533206),(1185,9298019301845659517076),(1186,1391681012522254396),(1187,1396185707164614694),(1188,27649359932),(1189,571990141716283430),(1190,572025878327312444),(1191,2629929),(1192,1387154318989631508),(1193,33551602663466231273193518),(1194,314470321581150056055650746431),(1196,1724930340168548422),(1197,436900846270709768),(1198,1945624866200469566),(1199,436900846270726152),(1200,4686022490508124414007),(1201,115465033918169381509677135),(1202,228703787860036),(1203,1139514621721690274),(1204,3449129),(1205,4612235510914550038588),(1206,4612235510914415722556),(1207,1387141674270367780),(1208,1387177408398270500),(1209,12618144956902162448454),(1210,2793801),(1211,139102919516317),(1212,175930383720496),(1213,108210298332287599078989862),(1214,1396149973036736550),(1215,1139514621251829917),(1216,13134545706772720951337),(1217,4686022487209388245054),(1218,1724931989905834064),(1219,3121495),(1220,3514711),(1221,2810167),(1222,4685909894469455069254),(1223,3579091739247999860806),(1224,4686035998007800537158),(1225,1396185707164639270),(1226,23689936956),(1227,436900847075967036),(1228,1387177408264028180),(1230,563017030140674077),(1231,279256165802983444),(1232,563017030878871612),(1233,563017030878797872),(1234,1544764912113598486),(1235,1837528577726980174),(1236,2695465),(1237,180325276237865),(1238,1531279404817883218),(1239,98966516178965),(1240,3121493),(1242,114860497212360430753120276),(1243,68725651447861),(1245,18790817812),(1246,8191210155471317213334),(1247,180324605132841),(1249,945824577910286286126261583916),(1250,1026920776303419446),(1251,14020088513049064480837),(1252,855785096552431751),(1253,1711498158918287452),(1255,262474420308376188456381071364),(1256,127558718095429),(1257,218256749289476),(1258,68725986992181),(1260,114861087508179586625601596),(1261,851279847053607069),(1262,1143993478645817425),(1263,1711436584052219964),(1264,1400667318572466196),(1265,141303955308668),(1266,122060556427421),(1267,140202498285725),(1268,103374595819432222470094855),(1269,139103792046244),(1270,2531609),(1271,3984951637365066612804),(1272,102770058244436240212721684),(1273,229255355867204),(1274,7748194937404919201578057411706924),(1275,101167217877140),(1276,1950105371452784676),(1277,2695449),(1278,572010484828921904),(1279,1481731012152557588),(1282,104466222637213),(1283,11275468809),(1284,13208332681418425950249),(1285,1720444882952634419),(1286,279253416017051656),(1287,2793753),(1288,1265558230038773780),(1289,2810165),(1290,3481897),(1291,19931512840),(1292,1265559329550417942),(1293,391859901523484692),(1294,2576128491667288936079659561762860),(1295,26297162157928486757777430),(1296,414377900465373204),(1297,175930249560093),(1298,153935319212039),(1299,34088081866772),(1300,18791702550),(1301,12618144956902162473030),(1302,238718270457413640),(1303,18790645765),(1304,1396172513025081391),(1305,118761550749717),(1307,1044961021926867077),(1308,18790817814),(1309,32988570238984),(1310,572025878327296055),(1311,1711436586065690677),(1312,153935184723973),(1313,10920927384338228887560),(1314,3579091736498750930966),(1315,8117414157133615890579),(1316,1711436584052031539),(1317,15790975927630359339028),(1318,22078996488),(1319,7674624745369370738828),(1320,8449599696438547423365),(1321,1333121018595975206),(1322,9371909852130196578344),(1323,86321730322579),(1324,117110270566547),(1325,8781474434586324025489),(1326,9335174028461703037104),(1327,8117553784115428565140),(1328,436899745416683537),(1329,1400667318371532822),(1330,215426352397781691466688806934),(1331,140754468774076),(1332,1720444885033271351),(1333,14093884498192760496183),(1334,127558718431396),(1335,633901773380108981306104496285),(1336,391859901523484701),(1337,1139534415548506272),(1338,175930249445405),(1339,1477224662806372369),(1340,153933574111237),(1341,37783433282890147018801172),(1343,162730942472230),(1344,15237506057473788264470),(1345,819740899793092629),(1346,1711436586065559597),(1347,7674638264415596716168),(1349,1616862093402554430),(1350,3394583760616229994504),(1351,2810153),(1352,9445746397715736682656),(1353,3984951637364395507720),(1354,66497856833789775383339156),(1355,13208364209366676987945),(1356,572017632325853239),(1359,2924825),(1360,32644723813301223768604740),(1361,140754467790909),(1362,9445746394417134690464),(1363,1035945576267300947),(1364,31133049957874784706805782),(1365,1878047778421571637),(1366,8191210148874247389329),(1367,1135011021691650204),(1368,1031425481885515909),(1369,1720480069539602523),(1370,1612349146651205670),(1371,3136315826187538694152),(1372,8301827554674377588872),(1373,66497856797758229383905413),(1374,1612345298226176038),(1375,1711437685778513980),(1376,8781650092566125265041),(1378,1720444885033402430),(1379,1135033560404377661),(1380,210015244607582),(1381,32039855016569795229425670),(1382,216195324652470280),(1383,14610393321811267543116),(1384,118209647976595),(1386,1585320400853245969),(1387,4686035998008270356542),(1388,1585335794821480477),(1389,572010485097603134),(1390,1585336894333083677),(1391,1396163717401862163),(1392,170428463505427),(1393,1585336894333083733),(1394,38386973864503724162400276),(1395,1396161518378606614),(1396,103366240927781),(1397,76472970819332340091953300),(1398,1531292599561445461),(1399,76472970765289144563507345),(1400,25389360799403214108672004),(1401,4685909895568832315421),(1402,34088887173140),(1403,1477236207812411397),(1404,436900845464985608),(1405,990910679572979869),(1406,1139529467276206237),(1407,222653050953734),(1408,1909596069181636702),(1409,14094708658021262041135),(1410,1477236208819634217),(1411,3137817),(1412,13023973324872827199510),(1413,1585335794821406800),(1414,208924121587772),(1415,31133566403654604560826376),(1416,208915598639163),(1417,136349911851069),(1418,1720444884831576111),(1419,10920936392636995239944),(1420,13208332683068297371689),(1421,4575283472122610548780),(1422,4575283472122811891761),(1424,999917878961037335),(1425,1639378441399271473),(1426,1026939476591673476),(1427,11437445226701466550279),(1428,193520556802065),(1429,14020966716625669029933),(1430,51509735027116656698627264127892078596),(1431,1612345298024325127),(1432,633902378285713624794977173661),(1433,153937332477957),(1434,6896281739058667973788143892611076),(1437,103366442524835),(1438,9297978721614351212598),(1439,1603340847884836932),(1440,14610298741270820560972),(1441,107606942186589563183054925),(1442,959366236432547868),(1443,21476384830),(1444,14094897809210108289103),(1445,175930384293947),(1446,25389360799404313821626372),(1447,108312969494662),(1448,107599010086635118155767844),(1449,34087612088337),(1450,1612345298024800335),(1451,1765480330611507246),(1452,1333088032240345093),(1453,1333121018260430853),(1454,20736819220),(1455,216195324518236168),(1456,14094897809208564785231),(1457,990909029164687517),(1458,4686035998008270356540),(1459,7221171720672784290419942993207364),(1460,1783486482179801134),(1461,14093884496543492988990),(1462,195720251220036),(1463,1720444884026376251),(1464,140204712566957),(1465,9408979010358152175778),(1466,32947139744651717431099436),(1467,1837529677708247086),(1468,1819512527466668073),(1469,981902380337037398),(1470,238052791263291),(1471,1026940575633998021),(1472,2941239),(1473,14942434715138039472204),(1474,279249567927812104),(1475,7674633752568625479820),(1476,1396149973305188390),(1477,553976843054014486),(1479,20871364656),(1480,14093884496543895789647),(1481,3579091739247865643028),(1482,1720444885033402462),(1483,140754468643021),(1484,7674638256168252850309),(1485,936844940499099788),(1486,7859141737249185743005),(1487,175925887344657),(1488,1531279404817883141),(1489,193520556818449),(1490,139104060448988),(1491,9335065929974743072916),(1493,3800466180030908203016),(1494,1540298698834763798),(1495,1607841698129043538),(1496,37782510954696409709248534),(1497,62870636653085369849487496),(1498,127558718234797),(1499,846783026873813153361980653572),(1501,31133455808773400576843814),(1502,120960776314949),(1503,572010484829167671),(1504,1013430876867567764),(1505,9445872506202488479932),(1506,210561845985288),(1508,1031425481885589637),(1509,1603340847884836900),(1510,3579091739248268337174),(1511,563003285842878486),(1512,1711543788650594349),(1513,1540278906820018231),(1514,1387141674270367764),(1515,120960776315013),(1517,436895897662758934),(1518,4686035991408918585373),(1519,572025877857493021),(1520,29058318356),(1521,38386973823958131698753565),(1522,12655038445049581330454),(1523,8302034753247350751377),(1524,9408852909568585629841),(1525,9335065933273747423377),(1526,8301967182757513920662),(1527,1153061707440578750),(1528,1387155418031472669),(1529,436899745953357832),(1530,1031445275242299525),(1531,7261357683376656168054850616082436),(1532,140754602811582),(1533,1139540462392541341),(1534,140754468700365),(1535,1139547610023370909),(1536,23018520596),(1537,1873523836016951304),(1538,1139547610023633044),(1539,118761551667348),(1540,30528992813381748808515604),(1541,279256165937201174),(1542,4611965271844411818006),(1543,175926021529617),(1545,233650919079944),(1546,197367035363369),(1547,1720444884832075831),(1548,29058646064),(1550,8302007727800557535380),(1551,9445881507353825247377),(1552,3210102802482377187336),(1553,9445746397716005191837),(1554,1396185707164614678),(1555,1396185707164639254),(1556,9445746396616225063119),(1557,1153060607592603709),(1558,139104127328388),(1559,18790662161),(1560,1616862088905768998),(1561,38387195238940657773371433),(1562,15385134050509878386741),(1563,1139534415481462938),(1564,1148541614803345562),(1565,1153061706366836926),(1566,1400686560898859058),(1567,15053020599040051159118),(1568,8302034751047790600349),(1569,1396185709312139317),(1570,21104030004188964766253810777286197294),(1571,4685968444013859700798),(1572,1121515616844816532),(1573,188567720722440),(1574,7563957791726800871560),(1575,1139536614907093149),(1576,1153060607123431581),(1577,9445795942808591663279),(1578,140204712960220),(1579,1031424932129874068),(1580,175930249560117),(1581,1261055730124251189),(1582,981901280825409620),(1583,9408654724793481052317),(1584,9408654726442077364369),(1585,1121520016770400425),(1587,886464203846024866999950450725),(1588,3726656681889508229128),(1590,8707908163810620702888),(1591,71335183677941553137254565),(1592,8707908163811224748200),(1593,139104932896988),(1594,886453927976544622506294968326),(1595,4686036005155297280085),(1596,9335115471767049879709),(1597,1860038328989499447),(1598,1333122117302255623),(1599,633901773379451379886420426772),(1600,1603336999258464292),(1601,563017030140936221),(1604,959367887847760005),(1605,1153060607526084765),(1606,828762948495523990),(1607,1603411766250586148),(1608,3800484193329906098217),(1609,153934379515921),(1610,1153060606586691772),(1611,136351858475049),(1612,3800421137435416928276),(1613,136901278089268),(1614,188022327394323),(1615,188023401275411),(1616,633900261816965561004399952032),(1617,423386199433068564),(1618,3800443658184346230804),(1619,37782326446705681365180436),(1620,1396149423549374502),(1621,1878056575655444533),(1622,1612349146651205719),(1623,1261055728110698504),(1624,1540282755446358035),(1625,1540287703248683030),(1626,31133566489222998084861974),(1627,15385147574503101579341),(1628,8412706206641256824964),(1629,1720444884026613847),(1630,314468810017979606455237853228),(1631,1387155418501308469),(1632,193520556818509),(1633,16710942774),(1634,30829305680793252013326340),(1635,1571814550109012044),(1636,32038674249289996760563716),(1637,382840057213919282),(1638,8412679160296561352741),(1639,628944875140655635248625090734),(1640,901327947572958998693593579561),(1641,30224768984008543076139012),(1642,138555176222774),(1643,136901412503606),(1644,16711139382),(1645,3579078225700204462100),(1646,16711139430),(1647,423386199433338900),(1649,1008926177124515936),(1650,32039854985043494433767428),(1651,14906410421716219519017),(1652,1477234009930588228),(1653,262472305979671137239970709532),(1654,53175367061161308051770947012514693126),(1655,77380403053828803564667037),(1656,14610298741271156154444),(1657,1648378493358686257),(1658,32039855016569794759639046),(1659,990909029164687493),(1660,1396163717401862197),(1661,11437445230550093045801),(1665,262472003748162185987759652908),(1666,8302003224201131196573),(1667,4685909891719534927894),(1668,77379554490085665703985309),(1669,103374594950228149008785430),(1670,1139534415280119941),(1671,391859900986613813),(1672,1540300898462031959),(1673,1643872141999194156),(1674,1842030525804879918),(1675,15237582618667923464254),(1676,59485103001838241747684602689913765892),(1677,32038674262799146375233540),(1678,13134536697925339521029),(1679,28320028682343657189750817072887858129274576994322),(1680,1585447395251560456),(1681,13135667103081949831245),(1682,14811038588914363713847305),(1683,14943123730141731241990),(1684,180325276221481),(1685,2150079035656061487387155575750660),(1687,224855966539780),(1688,1787976885586771972),(1689,1585320400853270605),(1690,262474118076930293647676858374),(1691,1819524075560099884),(1692,15385147574503235821645),(1694,1612356293946564646),(1695,14020088496555651866684),(1696,193520556802125),(1697,193522435891277),(1698,7139717697535322627802981325979692),(1699,14647106637931078631428),(1700,792375319181330021054232731685),(1701,7220844858558730357709732093394993),(1703,1261055727171174407),(1705,123625283092460846325055492),(1706,139103321890973),(1707,153934379532295),(1708,1711436586065633325),(1709,12544240884268099321933),(1710,1878056575655624724),(1711,262472608211112530648137654276),(1712,208915598770235),(1713,126456119148646),(1714,29058474004),(1715,1387164214124494893),(1717,940944446718709457690255130700),(1718,1387164214124453908),(1719,1531279404348096565),(1720,1531279404482338869),(1721,1000345016939189176489713410056),(1723,124826092322162294569361431),(1725,1387137825308483604),(1726,1010274529158593929368744550462),(1727,1720444882952626235),(1728,1585320401457242183),(1729,125352782102582),(1732,14905446627756328017964),(1733,1878056576125411410),(1734,195720251220053),(1735,8043708269823003770934),(1736,1035947774888738918),(1738,3800484193329906098198),(1740,1148522920823586978),(1741,886453927976544622506294968343),(1742,114859316620739711664037924),(1743,1819512527668027438),(1744,756690507694317608),(1745,1008905279020638229),(1746,1139538264443093156),(1748,1603338098971279396),(1749,77380661434350473758285986),(1750,9445746397716005126301),(1751,9445872497402972487837),(1752,102266461036706),(1753,626464157218677832465591206033),(1754,1031427681043259561),(1755,105015642783906),(1756,886453927976558133305177079814),(1758,1062190941012775684812911058965),(1760,4685909891720541560854),(1761,391859901389266964),(1763,1035951066040688711),(1764,224855832305670),(1765,6896281735733863701920082846433286),(1767,262470492369558265114417881106),(1768,2535563671855522725969493179424789),(1769,15385048483766427336781),(1770,9445746397716005118112),(1771,9335065933273747808416),(1772,549700692219197857197966205078),(1775,762659319474213650280250245124),(1776,2576128491667399666100191602294790),(1777,1860056473280561207),(1778,136351724003460),(1779,3800484190580791099414),(1781,136349911523349),(1782,1008892084881104917),(1783,15033884768),(1784,16644497534),(1786,1144000075715485717),(1787,454911396824932372),(1788,262472608284899501991146864644),(1789,139103590228132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33d41d58aab12c9 0x3c42398481097a 0xcdc6598c9f07f6 0x161443147778796) (w 0x1cf40aa877710df 0x15443b85950a0e 0x1e542178427058e 0x21d400189b7088a)) (q (w 0x17641ea83f5081e 0x226e45e826c8eef 0x26243608cb30d11 0xc4c240847f0d7a) (w 0x154c3b6867b0d02 0x165412b83cb051a 0x1a26079855385de 0xffc44583330ddd))) (q (q (w 0x1104217866d1132 0x3cc1e585f904da 0x95c2538689019a 0x1a2600184cb058e) (w 0x1af634f860319d9 0x30455f842f19e9 0x155c35e86d90eaa 0xbbc2a980f701ea)) (q (w 0x30612b82c70796 0x71a07bc6891019 0x19d444c8623125e 0x154e44b81c78cda) (w 0x15443a877701ed 0xf7c4d88a3e80ab 0x138c27083110a3a 0x1a26405875c81ef)))) (q (q (q (w 0x154a35ec92f1b95 0x1bbe066855381e6 0x213202ac5e100a9 0x154001887513aa) (w 0xb1c2e688508eef 0x1ddc2ea800300aa 0x202e5458ab48b9b 0x98c6d185cd1089)) (q (w 0xc4ea800300aa 0x22d6471887a8b9b 0x2fc245dc0d111d5 0x15ec3bb48c99246) (w 0x246c6b6890c8eef 0xddc1cb82e905da 0x337c4518a210c3a 0x3cc62d8dc31436))) (q (q (w 0x336c42d8777101e 0x213c00183cb019a 0x71a1cbc0550b9a 0x95c6d1826d01e6) (w 0xb1c02a82631006 0xc4ea87770006 0xba421a84c88b9b 0x37044518a210c36)) (q (w 0x3cc62d8a1b19b6 0x1ddc4078257019a 0xe5c26585cd109e 0x15602a80030796) (w 0xe5e220842f1219 0x26f2264cd130a49 0xeec39d45cd85f2 0x12341e0873a8eef))))) (q (q (q (q (w 0x103c26284bf02be 0x109c222879502aa 0xfd41ea884d136e 0x2754001887500aa) (w 0x131202ac8750006 0x1cec0e688cb8782 0x233e677848d092e 0x152468c3750609)) (q (w 0x120435e48e38af6 0x9c41fd80f10cea 0x59c19b8c9f1966 0x1cf42bb80f7100e) (w 0x16cc21780c1100a 0x6ec1e582c7136e 0x15406685950a16 0x154a060c8e30006))) (q (q (w 0x204407bc0cd058e 0x30600188e30182 0x306060857500a9 0xbb418983331a05) (w 0x370c50d8cdf1442 0x1bbc16182b91146 0x203c07980cd0796 0x15400180c10af6)) (q (w 0x30624c8c2280ab 0x37da2a9c11b027d 0xcf467245b3819a 0xcc430246bd867e) (w 0xf7422583fe8c0b 0x23a44c48bf107be 0xa3433d86811236 0x1562225c2570796)))) (q (q (q (w 0x9962b7856b04ca 0x187436e80470215 0x32cc437404781e2 0x1542ef884c8ab3) (w 0xf741908d5e8e7b 0x1872471c3cb07be 0x174443b48eb9aba 0x15439e847b1247)) (q (w 0x24ee18c8264925b 0x1be43458d5f095d 0x238c36c88e90c06 0x35c400148e3819a) (w 0x1be46c08a2a92af 0x255c36788e91132 0x1744651887711c6 0x33439e892d00aa))) (q (q (w 0x328c078893b0006 0x1541e585d110ee 0x24ee00180cd125a 0x43c515834d0965) (w 0x23a431288990df2 0x137a4abc6d90d9e 0x21dc4ab83df0622 0xf2c2e885070a52)) (q (w 0x1cf449d8859019a 0x1cf602a8003125a 0x24b622884610e75 0x33221d0c3a10e75) (w 0x21ba49dc2e905da 0x22644abc3fb066e 0xc641ef86cf12cb 0xba46c4499b8796)))))) (q (q (q (q (q (w 0x11fc177844a9363 0x3443d48bf08897 0x1ea621384650f2a 0xb644bf8db118a5) (w 0xb66283852914ce 0xf54239840f0275 0x103c46749b387ea 0x1cf41fa83d502aa)) (q (w 0x103c26248cf909a 0x29cc246873b0782 0xeec47c49b99942 0x1144230873b092e) (w 0x23e61fa83d51372 0xc64555806d0da5 0x55c3bc82c5019a 0x213439e805511f2))) (q (q (w 0x1b4e46787950006 0x1b5447186b719d1 0xf2c18c83df04ca 0x33423d8ca301e2) (w 0x37c4369800304cb 0x22642ac46d3901a 0x3341e581090c36 0x238e11588588ab3)) (q (w 0x23e6369884d00aa 0x6c08a86710c51 0x18cc087812d0256 0xf7412c86d90c4a) (w 0x3c447c84270f52 0xf2c23f855901da 0x1e5400182c5019a 0x1542c08877119e)))) (q (q (q (w 0x213200dc80d109a 0x81c669412b91c6 0x43c138812d003e 0x1b6431286030c66) (w 0x3c4095842707ba 0xf2c00d8ca301da 0x1b4c06680550376 0x233c3ca8003058a)) (q (w 0x4ae23d8df08037 0x2e4a103c8d510b1 0xf2c0958207084e 0x2034369801b019a) (w 0x6e001873d00aa 0x337a103c9b31099 0x27b462d4559819a 0x1562369c25717e2))) (q (q (w 0x81e3698795040e 0x246c32d82c3112d 0x187461f82e905da 0x42423c88a31442) (w 0x3cc2ac8207119f 0x1cf402a83cb0036 0x15200dc003019a 0x112a103c01b0bb6)) (q (w 0x15ec403473d81e6 0x2714213822a91c7 0x23e647483df07ba 0x11442a2808f1b1d) (w 0x2fac52e80ab0f72 0x1b43b5815704a6 0xd3c1a983ab00b6 0x42407683f919ea))))) (q (q (q (q (w 0x23e430e86b3008e 0x142c471857b1006 0x81c02a801b0796 0x11fc24084730ba6) (w 0xf2c6008cb2808f 0x15bc2638dde87f3 0x17c431c864118ea 0x24cc35b835300ce)) (q (w 0x1b6436786d50c06 0x3b40788cf507be 0xf2c023833707f2 0x12042e980030376) (w 0x1684001873d08fe 0x330a023c0550ba6 0x23e440143f98ab2 0xcdc1fd86dd0af6))) (q (q (w 0xf2c023855907f2 0x174c00d80550006 0x37ec0b38c7e808f 0x15ec13288050a52) (w 0x174c10380030796 0x156402380550036 0x11e023847b0006 0x1bba132c01b19b2)) (q (w 0x1b4c3cc84651222 0x3341e588ce87f3 0x21422e9c0f30ab2 0x9942ba85d307f2) (w 0x6c02a8003008e 0x58c6fd4047840e 0x81e49981c480ab 0x2492132c9a507f9)))) (q (q (q (w 0x72a1fcc1710632 0xedc53b45d38c92 0x1c2c32782068c93 0x131c0b884d10e2a) (w 0xfe42b78928840f 0x18940df810a87f3 0x71c13286e5120a 0xf2c07982571116)) (q (w 0x312c4454265819a 0x42c2e0861a8da7 0x24140b481bf0cb6 0x71c17982f5051e) (w 0x3cc12b8d0f13c2 0xfe20dfc0cd0796 0x9920e3c1710632 0x3cc6f341bf837e))) (q (q (w 0x9963f887e5033a 0xfe61388c2b0e5d 0x7e22e0c47f06b9 0x10e43ca473d812e) (w 0x285438e81c4919f 0x225a471c1710cfe 0x23e631a8905040a 0x2352482c9ed04e1)) (q (w 0x94c2b249a5884e 0x26e629785649367 0x2a1a4dec2f903f1 0x8c42ae49c18496) (w 0x27360668b928463 0x35f2471c8e319f5 0x17c432788c31ae6 0x2fc0788d2f020e))))))) (q (q (q (q (q (q (w 0xc8418f87030dee 0x12bc5c988d9131a 0x16e428e84271542 0x275e23d83cb0b6e) (w 0x8c24f0c54d0ab5 0x23f45054231846e 0xbbc4a583051403 0x282e6388a669407)) (q (w 0x28ae28285db0a52 0x22ba302c1950c09 0x17262e485c505d6 0x30ca51ac2f91b31) (w 0x3340e34a77866e 0x3c46f041c78796 0x1ba41e583ff07f6 0x15d40df885c94fb))) (q (q (w 0x15ec0e38855100a 0x15ec2bb8264837f 0x6fe1e581bf0fde 0x6fa132c5db14cd) (w 0x16cc3e641bf9456 0x1f5a2d9c7cb0af6 0x6fe0df85b31456 0x16ce29484fd1415)) (q (w 0x282e0e38a6710b1 0x4ac46a8427131d 0x218c19b884d0796 0x1f7c0e388590b66) (w 0x20322d9c1bf0fee 0x282c15b85b30dde 0x16ce0df87f70fbe 0xf4195846d0b75)))) (q (q (q (w 0x31b426f84e105c2 0xf629483d509fa 0x11ec1e584271399 0x10d421489f485c3) (w 0x1b5e23d86d71af6 0x216429482e10b75 0x21dc3fb87df038e 0x6fc42685b30ba2)) (q (w 0x9b42b58b9085c3 0x25fc10e80cd0dae 0x180c3b082e1056e 0xcdc43d86e51312) (w 0x22ec3ca803d10c6 0x16cc2e8887708f6 0x1f0443483cb109a 0x1fdc3ef81c710b2))) (q (q (w 0x119446a403d837e 0xf42ef81c710b2 0xb860df87f70fbe 0x34622d9c4fd09c1) (w 0x24cc2d98863066e 0x1b3c0b3816902de 0x15bc12d825918fe 0xf2c21387a907ba)) (q (w 0x71c42c852910d2 0x71c42c88d50bbe 0x1fdc3ca80d10bbe 0x6fc3ef803d05c2) (w 0x6fe0aa84c4807b 0x367a0e3c06b16bd 0x87448642e18be2 0x1bbe03888848daf))))) (q (q (q (q (w 0xb1428cc0710a31 0x22ee12b8bf08f53 0x267a4e6c16904d5 0x10146864a019402) (w 0x1ee62ef87b89417 0x3412375c1570dd5 0x80c3da4a2b82aa 0x2a1e2228ca68f6b)) (q (w 0x1623d8c5050f61 0x177c01740598a8e 0x7160b881c4805f 0xcb24e1cac91385) (w 0xe1c2c984d917ae 0x11742da840b07d6 0x8dc02c44d98bba 0x8de0798a2080b3))) (q (q (w 0x2042544c071195d 0xf2c43387e31932 0x2a6e1e58b929517 0x1b461e586d110c1) (w 0x15dc2bd85751515 0x2a762bd88029517 0xcdc3d889c5156d 0xf542bd8577100e)) (q (w 0x217a550c0710796 0xf7c3748ab58aee 0x227444c8adf17a6 0x187430d847f11d2) (w 0x3cc5448c990da6 0xf2c0388aa105de 0x1ba62bd87cc8da7 0x1f6419b8a1b0da6)))) (q (q (q (w 0x1b4e54586d30aee 0x1afa50dc7f30005 0x112c34185170a2a 0xf2c12b855919f2) (w 0x112e0798dc105de 0x15662ba8871008d 0x1b543888b6d008d 0x1afe1e5831910c2)) (q (w 0x1b4a545c855008d 0x1b408745598ab2 0x26ce1e389b29543 0x2ade023857b1011) (w 0x168455b844b1435 0x2a2a225c6d30ab2 0x112c1ea82c10d7e 0x28540e2444b8da6))) (q (q (w 0x123420d41c59266 0x15662a58dae8837 0x112c434801b0079 0x43c4b2861a8d7f) (w 0x11ec40683cb00e2 0x112c43b884d0896 0xb7c467898c8da7 0x61462b8db500ae)) (q (w 0xf2c1ea899b10b2 0x1afc225887708f6 0x203442686d30fbe 0x26ec3ef40578896) (w 0x233e434801a8da7 0x1b6431286d30896 0x259622583cb10c2 0xd4a4c6c3cb12ad)))))) (q (q (q (q (q (w 0x1c419b8c9f14fa 0x1adc4c6847f10de 0x1b4c30d86211132 0x203443b88690fbe) (w 0xbc49646d38896 0x1b4c3e08db50456 0x203435f896510b2 0x3762017c0570896)) (q (w 0x1db202bcdb7155a 0xbc43b80f305de 0x29f46e146d38896 0x186c44e889915c2) (w 0x21a4369847f115a 0x112c43b802f05de 0x156c2a38966805f 0x63419583c1192a))) (q (q (w 0x177c27e85b309be 0x2e0427a46d38a52 0x259624c8b728edb 0x21641ee842718a9) (w 0x1b8438e8abd11d2 0x218c0ce887b0dba 0x160440683cb0afa 0x21624cdc44b005e)) (q (w 0x218c0ce86d11b56 0x1f044cd84730afa 0xbc2c0880d0ba2 0x1f7a017c44b0d7e) (w 0xbe225802f119e 0xc12225c9410c35 0x131c4eb46bf9402 0x20243e68805100e)))) (q (q (q (w 0x2d9a368c0f31022 0x2364389842707b2 0x2024402847b1b7a 0xf6605c83cb1022) (w 0x31c3c18bbf0f31 0x1af423f83fc919f 0x19ec3408dd31312 0x1af60ce86e30522)) (q (w 0x3cc5dd856f143d 0xd2e035834a8dc7 0x219c4a0c19d1bcd 0xf646e087e310ba) (w 0x176c13285770da2 0x15ec46782df0796 0x21144a0884687b3 0x3cc1e582650aee))) (q (q (w 0x37b43ea880305be 0xbc01e857b07b2 0x1b462138c6887b3 0x8fc1208d7f03c9) (w 0x30fa467c309060a 0x12cc2578d2f075a 0x226431286f7021a 0x2034038898d0dca)) (q (w 0x1a743b088cf05de 0x32c06680c71b7a 0x1f7c434802f0b42 0xf64426887708f6) (w 0x1df6063877c87b3 0x1f12467c57507b1 0x2dc42c081910546 0xf46f582df04fe))))) (q (q (q (q (w 0x233c1ec802f0172 0xf40178deb11ca 0x2a0a151c8cf07b2 0xf457583d98af6) (w 0x233e01780b90546 0x1e3a472c0c70efd 0x3cc3c8878d0d7a 0xf2c06580c7017e)) (q (w 0x37d417788e50aee 0xbc05c8aeb119e 0xf6235ec03d0546 0x19f414843d9989e) (w 0xef61de84c08f1b 0x1e3a3c8c19d1551 0x31c07987910da6 0xbbc3be83cb07aa))) (q (q (w 0xf646278df511ca 0x1af401e82a3005e 0x106c260403d8aea 0x245c3fb43d982aa) (w 0xbc6f580cd08ca 0xa8c2ef803d0546 0x22642f689e8807b 0xa8e34a8699113a)) (q (w 0xbbc29d87511461 0x33450d803c8d7b 0x31c3c7402f805e 0xc644f987188da7) (w 0x144c42f8855195a 0xf541608577008e 0xf2017c03d005e 0x6e01788690036)))) (q (q (q (w 0x29ba017cc6f0b65 0x177c02a852908ca 0x1d464b385b8807b 0x1cbc69082b90f69) (w 0x223c35b870304e2 0x1884312823f1236 0x5c40878b5f0c3a 0x2d244aa472f80e2)) (q (w 0x3304564888d0b8a 0x1df62b487030ec6 0x1e4603881711459 0x5c448d888f07f1) (w 0x16142bb880c87f3 0x22ce45981088f6b 0x3b4467cb5d04dd 0x3b445948e584b6))) (q (q (w 0x224408448b387a6 0x9c40bb80389123 0x34dc18240399ada 0x14a4017890a922f) (w 0x119c349402f89fa 0x15dc3fb490b88aa 0x255606c89189283 0x53a3d3c7030f4d)) (q (w 0x266e24b898d812a 0x2540a7839f0155 0xc410a819293af 0xf443be403183a6) (w 0x1cea0c9c47b07fa 0x7e210ac45508ce 0x22640c942338466 0xdd20c9c61b0c4a)))))))) (q (q (q (q (q (q (q (w 0x14cc310437580b6 0x117423287868a67 0xaec164865893d3 0x245618e891493e7) (w 0x291a500c25904d9 0x22b43da4a1b81b2 0x186c44e8c26945b 0x1ed63da80f3145a)) (q (w 0x1ed4516c57d10ed 0x9c40fe830a8f6b 0x15dc3da4a478586 0x2576341895c8f6b) (w 0x2faa3dac7b51281 0x1614406494182ae 0x9a613481ca94fb 0xdac00880150619))) (q (q (w 0xfc21b5c329064a 0xc2545cbfd16fe 0x10441f640318492 0x1d1c1cc8b689553) (w 0x224a1ccc40111ee 0x6aa3a3c0610672 0xbc43964aad82e2 0x2edc1e88cbb126a)) (q (w 0x355a396c47b075a 0x3c43a34ab781e2 0xff4116888c8e8f 0x2792116c39911ee) (w 0x6c4018439988d6 0x177c01e8daf14de 0x3cc39c40318a06 0x1dde3bb83d8807b)))) (q (q (q (w 0x21640b8891104d5 0x177c01887df005e 0x26243b1803d109a 0x19ec34086831236) (w 0x20bc3ca846b184e 0x6c12b80c50f82 0x1ed415087f701e6 0x72a017ca7d0506)) (q (w 0x1cb42594031942e 0x2b2435c88ed1a42 0x15dc01742a188f6 0x1ed633e893c805f) (w 0x11ec1778c2717ca 0x2264461822c911b 0xbac5bc422d8bce 0x21da47bc30b060a))) (q (q (w 0x9a2017c57d005e 0xba134c69f0c9e 0x15d4419402f8aee 0x11fc1e883fc927b) (w 0x29be0a98db287fb 0x33042598add1681 0x1cd405c87b29587 0x5741384ad387f2)) (q (w 0x196c5bb415d8e6a 0x23ce479883c8e6b 0xadc162887f0b71 0x2c7e22a83ea90ff) (w 0x2cde08489ed17a9 0x186c48d88991135 0x53a44dc1090c3a 0x24c4eb81470846))))) (q (q (q (q (w 0x7e417c8bf88847 0x12e45b9854b042a 0xbe63e08b9716e2 0x16d45eb84cd07d5) (w 0x20f42b8897293af 0x1c5438586031132 0x14ce299810e9673 0x95c1038aa31079)) (q (w 0x2af438b8a42840f 0x2416482810e9547 0x32d25a0c2c5018a 0x2d76408825701e6) (w 0x586402816110b9 0x14a463983e309bd 0x359c174887296bf 0x18943018cf90212))) (q (q (w 0x224c37280670d06 0xcdc07982570802 0x275e2c889d690e7 0x1db2526ca4d06a9) (w 0x15c450f828f0ada 0x117456946e38dc6 0x16d23b6c45d1222 0x67455e4b6788ba)) (q (w 0x2db6251854a96d3 0x1d0a5bbc5ad0529 0xc042b7825d037a 0x1a74146848108fe) (w 0x188c447889d18f6 0x434506861d0c36 0x2dfe17780f300e2 0x134e0b9831d09a5)))) (q (q (q (w 0x1f046db8de516ed 0x2cde0798b3696ef 0x2e3622a846719c5 0x2e92545c5411515) (w 0x3145504b938a5e 0xc3e18783a89753 0x674371c0f30dc5 0x67419b86e2976f)) (q (w 0x2eee0b88b409773 0x2f1e26c845d13ad 0x2a2c5ecc3bb1851 0x11742d64a8b88ba) (w 0x2fae22e88d48b5b 0x342a5fec45d0b71 0x13ec44e88990662 0x283408681950c36))) (q (q (w 0x94c0ec44fb81e6 0x2fe45b689bc9803 0x79c125802c937b 0x339c10e89f296db) (w 0x109c21686870ea2 0x12cc2578cc1075a 0x30464f98ce697f3 0x306e1d8843d0969)) (q (w 0xbb4614c23f0611 0x72a608cc111857 0x1a426b8357163a 0xc5403185f102e6) (w 0x22cc69340698d0e 0xbc461444d795fe 0x2a410b802c963b 0x30a619b89be805b)))))) (q (q (q (q (q (w 0x30a2619c24b03f1 0x2cec3d04c4f8622 0x314e663844c9677 0x29e262bc0651a5d) (w 0x1945204a7980ca 0x22643d184b298b7 0x24c5b647a39186 0x31961d684b296db)) (q (w 0x31a616482410615 0x1a8a635c0810659 0x2ef41a946a38bca 0xec41ae4bbd866e) (w 0x31be07a8d4698db 0x31c62898cad10bd 0x2af4335822916ad 0xc8a55ecc71195a))) (q (q (w 0x2d5e1aa834f0042 0x31c606480bd0be5 0x13c22acc5d10ab1 0x201a1fbc56d07ee) (w 0x55c26044f19ac6 0x20b629b882c98eb 0x32ca63fcaff13e5 0x31bc5934ae795ce)) (q (w 0xba44d886550be2 0x170e2e18cac964f 0x32c257bc06715ed 0x327c5fb4c6f87a6) (w 0x11741154bf7866e 0x2a0414484f6990b 0x12346c84a819266 0x2bfc51785f0990f)))) (q (q (q (w 0x7d40f88750945f 0x75413981d8992b 0x3266517865884e7 0x2da43908603040d) (w 0x21643ef88630fee 0x218c53b8922840f 0x2ce2491c84d0fbe 0x1f2a43fc33710fe)) (q (w 0x1f52650c7f11772 0x81a653c8471772 0x1af443942078aea 0x1f6c3eb8a550fc6) (w 0x21ce12b83f50fb2 0x67453b8b5d02c1 0x3cc44641618506 0x21cc0b08867111b))) (q (q (w 0x81e1038161994e 0x81c49185cf02c1 0x24cc5fb41619942 0x19c37b82079132) (w 0xcdc4af84b300c2 0x21ce2c0880c8b9f 0x197a491c1610aea 0x1f7a52ac2470bfa)) (q (w 0x11ac2da4a778dd2 0x21fc5e587950a3a 0x216443b81711776 0x193c0b6487f80e2) (w 0x2ce44b98cd10dca 0x1c943608d9f07a2 0x19c42f883ad0762 0x3240cf819912be))))) (q (q (q (q (w 0x1cbc551847b017a 0xcdc40288091022 0x4cc2dc472580e2 0xbec0498b9b028e) (w 0x2ce623581531b5e 0x168443f857b0e49 0x2ab456986468e4b 0x8742f886411b3e)) (q (w 0x8b42358daf01e2 0x2d0405e80c90f1e 0x5c4397847b00e2 0x217c3dd885310ce) (w 0x8b62d08a770e4a 0x8b4320cdef1005 0x1e52116c1611246 0x1cbc5a080b91232))) (q (q (w 0x1f7c208817100e2 0xfd42d085db10b2 0x176c4264725845a 0x263a116c22d0e4a) (w 0x34bc1ae83d1085a 0x2b7445747258186 0x1c0c65682eb02da 0x18944998d17142a)) (q (w 0x1c94087861b0c42 0x1da459c87810e5f 0xeb41d883b701d2 0x11ec4af88930756) (w 0x1fdc2ed85750ff6 0x1f2c03887a10fe6 0x1fbc3f687450fca 0x5860b0822d0fe2)))) (q (q (q (w 0x1db4122806f1805 0x177c42c877902e2 0x177c5e387de845b 0x21fe2ef8bc68ed3) (w 0x36bc11e853714b5 0x1e540ca81cb195a 0x2a8c11686470e32 0x20340b8876d1776)) (q (w 0x2ee443f87c110b2 0x11742ef876900e2 0x21fc431422d82c2 0x2ef2116c161045a) (w 0x43c323c6210d6e 0x102c0388c050172 0x8b43fb87f10f96 0x1cb20b0c16108ba))) (q (q (w 0x223c44c88c309a6 0x1c94087861d0c36 0xeb41d8889301da 0x1604095887712be) (w 0x131c0388bb7101a 0x21a442c87df0f2a 0x5846288337109a 0x8b62ba87e28257)) (q (w 0x8b437480f31a0d 0x2042396c3370faa 0x2edc66c47698af6 0x1cbc3c1476d866e) (w 0xeb44498bb71012 0xcdc23d895f0762 0x31443b6857b00e2 0xcdc5db8a9d02c2))))))) (q (q (q (q (q (q (w 0x2012397c12b0e5a 0x2edc397876d8af6 0x4ae19b812b0e5a 0x15c41fb8b810519) (w 0x18943d3864687ef 0x2bbc3ca8725021e 0xeb41d883b70ef2 0x1044038889312be)) (q (w 0x21a43ef887708f6 0xfd42ed85d1109a 0x4ae095833702c2 0x186c5f288c30e71) (w 0x3cc2ba810d10ce 0xeb44fa464790c6 0x211c3238cc28e4b 0x4ac3ec886300e2))) (q (q (w 0x25845f28bac8257 0x2432323c47b01e6 0x135c6b9472d85d6 0x1ac4312864f1a2e) (w 0xcdc44980f10d76 0x6dc40e44d780e2 0xfc467b8b7701b6 0x21a426b8c290622)) (q (w 0x1e543e087510a62 0x135e2c0887718a2 0x1a7c49985c30611 0x28ea298c6bb0d62) (w 0x1a1c1ae89f31a5e 0x14c46148315063a 0x11fc4a08779048a 0x21dc26b84730902)))) (q (q (q (w 0x1c45dc880d0b02 0x4ac22e8751043a 0x31443ca87c110d2 0x218c3ef885902c2) (w 0x13642d68a8a89af 0x4ac0b084d70816 0x12ca095c12b0bbe 0x4aa0b0c06f0ba6)) (q (w 0x244418244d7805e 0x14c617787030d3e 0x25cc4fa834d02d9 0xeb444c88c312d2) (w 0x1a5434c869f0efa 0x2fe456e84b31982 0x11ec3a8821d0a62 0x304449a80688a63))) (q (q (w 0x223c46186b501ea 0x1bec584869f0c9e 0xe3c38186f90dee 0x14c42138215095e) (w 0x1f0443485a105de 0x1a623d8c510f2a 0x29f207ac1930219 0x13a417c887700d2)) (q (w 0x4ac26b87df10b2 0xedc0b04069909a 0x166c4fa4161848a 0x96447841939386) (w 0x8561208b791a6e 0x4ac26bc263005d 0x1de457481608a63 0x38416f803702a6))))) (q (q (q (q (w 0x58623d87df08d6 0x1a7c4618b1d0325 0x1bdc18a83330327 0x12cc4ad895f0e06) (w 0x64c37b45ad88f6 0x27cc18241938e06 0x8fc39245c3963a 0x5b460d84b315ba)) (q (w 0x230c4b488ed0396 0x174e34a86990d3a 0x2b743438d370b85 0x16b41d683b10326) (w 0xa820c9cc6908f6 0x174c44c88c302e6 0x1c423d86950d3a 0x1c407a80ed0326))) (q (q (w 0x4ac27481610f2a 0x21dc3ef885910d2 0x1a42e885310fee 0x1a60958577109a) (w 0x3d63f182ef0f99 0x20320b0c5770255 0x1f7c42c858516fe 0x11743e08751043a)) (q (w 0x244401782f910ee 0x1a422e81610256 0x1302034c0690bbe 0x161c41d412b82b2) (w 0x15c449441619012 0x64e0b883191812 0xf72150c0e31561 0x65c69542f992a2)))) (q (q (q (w 0x16b62f0884e8a63 0x149203ec37d00f9 0x15b41fd437986f2 0xa3a1becb550726) (w 0x2f4064853113a6 0x68c40545c384ae 0x24bc11a45d385ea 0x150441742358c46)) (q (w 0x131c28e89ee8e4b 0x21642da88630632 0x100c11585830662 0x6c41f8c37028a) (w 0x12fc25d83ab0e4a 0x2a7c550414588a2 0x20dc0638319167e 0x15e43c487711072))) (q (q (w 0x16d428e85770456 0x1504411472588a2 0x1ffa392c7250af2 0xcdc2bd8a4d01e6) (w 0x15dc3b7806d1052 0x1c9400d83ab0a82 0x55c0aa84bb028a 0x1faa0a2c451097e)) (q (w 0x2cfa392c7e90036 0x14742fa472f8632 0x23a444785bd07be 0x2dec00d8c5c8beb) (w 0x1df624481448e73 0x32c087802107c1 0x1be447487030c4a 0x202e22b89e68f4f)))))) (q (q (q (q (q (w 0x76086801d0211 0x24460d2833f0dc5 0x215e12082cb10ad 0x248e16582bd1979) (w 0x17b4570801d0be5 0x24a634a8699113a 0x42408780431669 0x2ebc39749519742)) (q (w 0xb3c4e649738796 0x27360c68a369387 0xd7208fc11f05c9 0x843e749e78856) (w 0x43c1f083dd0086 0x3845e040438212 0x200400d87fe93df 0x296e1db895e946f))) (q (q (w 0x107465984191579 0xe4c44788991266 0x434526861d0c36 0xcdc26384e91126) (w 0x14dc2398b948833 0x1c7c35c8af694ef 0x318a54fcd9b1517 0xdfc6674aa38812)) (q (w 0x231c6594aad86be 0x187430d891b1132 0x2182558c0c50212 0x16ca569c1930ada) (w 0xf0c6204ae98a52 0x2bde1bd8cea95df 0x138246bc8d70905 0xcd41a74b3982c6)))) (q (q (q (w 0x17445334b5596aa 0x58c29484e496bb 0x2dfe29c88d696ef 0x9fa536c16314d9) (w 0x2dba5a2c7a1168a 0x3345694b6f85e6 0x19b40e2867295a7 0x2e065c7828c838b)) (q (w 0xb92509ca1317a5 0x7a459d827d01c2 0x1e863d081f502c6 0xadc16382cd1689) (w 0x12fa0b1c163001e 0x2d162448b3b889e 0x133a4f7c45f13dd 0x40c02b49319262))) (q (q (w 0x2eb612b8c0c971f 0x2ebe05f80cb0be1 0x4f25dbc40507d5 0x117c1f5413d810a) (w 0x3062eb80c0977b 0x23ae1e588eb1511 0x86427282111529 0x86622f83f08423)) (q (w 0xc2254ac56907fd 0x17a25e0cb791362 0x33e457845e9817a 0x8940f54adf95be) (w 0x284c44b41eb898e 0x2ee440842258796 0x15ec4848cdd1427 0x301c26d83ee95e3))))) (q (q (q (q (w 0x2f2e4528d9c89b7 0x246c4528a491079 0x2f2e48d8bca9493 0x239e474888f11cd) (w 0x223c38185eb0e85 0x187431282ed05d2 0x4241668af51156 0x20440798bcf098e)) (q (w 0x1c825fbc9090af6 0x17844288bf717c2 0x24242bd881101e6 0x2fde223890c97c3) (w 0x219c0b38be113c5 0x142c2c94be18aee 0x2e4070879917c2 0x21740c1829d164a))) (q (q (w 0x24cc55e4be1830a 0xeb41d8861b08ea 0x13a4526810d1126 0x142c6004bf9866e) (w 0x2fe402d806d0ef6 0xa7407986e3032a 0x217420588510ff6 0x20cc2038843066e)) (q (w 0x19c0308206880f 0x33742038768840f 0x1fec419818517c2 0x25a4287440790ee) (w 0x2bc43f1450f8d32 0x224a578c8770ed3 0x219a5f0c4790666 0x2ee466e4c019772)))) (q (q (q (w 0x1da2603c8771807 0x2422203c877080e 0x15ec43b47699806 0x25bc4f6810c981b) (w 0xb1c4784c3781e6 0x310605c88ce91e3 0x95c0b3858f09b6 0x24242bd881101e6)) (q (w 0x16ac21d8cf089b7 0x1d543388a950802 0x19b430180611132 0x21e4163896f186e) (w 0x21c41f884dd0b6a 0x169a26ec0f302ce 0x180c44c8755152a 0x21e428e89710cda))) (q (q (w 0x109c1f1846b09be 0x1376079816709ba 0x1b40ec82530ef5 0x32d45fc819500b6) (w 0x3243cc84dd10ba 0x233c05c80bd018a 0x136c2c9840b10a2 0x95c66e8167066e)) (q (w 0x24242bd881101e6 0x7405e8b2683b3 0x18743aa8bd10212 0xbb430186970cf6) (w 0xb1c478896f1796 0x59c438891910f2 0xfb421380f304ae 0x136c558879889b7))))))))) (q (q (q (q (q (q (q (q (w 0x7642c88c4101e6 0x3374408825701e6 0x7660b3857b1212 0x136e23c83ad1489) (w 0x1840d2844b0219 0x1c7411184f889bb 0x299433f8b810ada 0x3cc0d18a3105da)) (q (w 0x28fc2b48cb289f3 0x3314593820313c6 0x43400e80bd008a 0x95c079828f0212) (w 0x188c3368899113a 0x88430187550cea 0x246c34b83050616 0x59c483887112de))) (q (q (w 0x15ec40881d90376 0x21dc419840715e2 0x2f406482e0808b 0xcdc26e88cf09f2) (w 0xbc43380f304ae 0xb1c43c85791086 0x21c42bd8811008a 0x101c131887702ce)) (q (w 0x7660388b16808b 0x12603080490219 0xb860388a171485 0x101e23484570015) (w 0x30422c7c45b1195 0xacc0a1467f95fe 0xdbc19142b3827e 0x178428285929197)))) (q (q (q (w 0xadc2b68930919f 0x23a44478aab07be 0x24664d283dc87bf 0x267a498c45707d9) (w 0xb341778257018a 0x2696249884092e3 0x11c250bcd6b0b4d 0x2d92532c35f06ce)) (q (w 0xe043834a9588f6 0x307220fc41f073e 0x2e2c4d04aab864a 0x2c5e00187e895e3) (w 0x1fc25b2c8ed0e25 0x15d43fd802f0c8e 0xbe2bd87e50ff2 0x26e25c0c49f0a9d))) (q (q (w 0x1407249b9878a 0x1a0c38d897a9717 0x2fe62bc87ea92f7 0x305427a402f805e) (w 0xf0438344f5898e 0x275c26c4c118776 0x15e45e38724983b 0x1fb43fc85dd0996)) (q (w 0x2fac3924bc7805e 0xbc3f687f90bba 0xbe2bc8bc70fde 0xd5a392c33b06a5) (w 0x10dc54d47ef80ce 0x3bc0cd844a9537 0x1f3a225c571144a 0x25ec3ae4b199632))))) (q (q (q (q (w 0x16224bdc5c70ec6 0x283c460458988f6 0x14ac33b48c19512 0x184338467786d6) (w 0x26bc53d4a8980ce 0x113c22987e90eb2 0xbc2ca84271822 0xad43fb8bf90fee)) (q (w 0x1fda15ac7f70fda 0x15e43fb49af8aea 0x2afc22b875894f7 0x11ec213888b0fd2) (w 0x54405383c88fd3 0xb9c3f480e90296 0x229444c88c31112 0x11ec25886f90dee))) (q (q (w 0x109c1d58a7b0fd6 0xad42538381083e 0x26bc3fd842106ce 0x2b7a1b3c7f7005e) (w 0x7461d806105ce 0x3cc3fd8109021a 0x1a0c2388123007a 0x230c44c87030c4a)) (q (w 0xeac21384b50dee 0xf5438385790fd6 0xad4253836708de 0x1fdc01785a10702) (w 0xd9c2bd87e486cf 0xde42d343678fee 0x159c2638727150a 0x18403382070be2)))) (q (q (q (w 0x1be445285fb069e 0x226464f86fb0d6a 0x1fc43a284b50dee 0xd3e43e890c840f) (w 0x4c61d1813114c9 0x10840a880a70295 0xb9c09887070792 0x17543fd847b1112)) (q (w 0xe0420f8a3901d2 0x18941b384a70b42 0x12d437b88c30e06 0xbc15a83ab084e) (w 0x15dc10340a78fee 0xad421383ab014e 0x29aa053c7f7005e 0x17543fd847b130a))) (q (q (w 0xbc15a84270756 0x29e05383670fee 0x29e0538a7b0fd5 0x2e3a098c6a116ad) (w 0xeb4255420782a6 0x29c25f42b588fa 0x13345d240a78986 0xde622b89e486cf)) (q (w 0x1b02006c00d1715 0x115c2a9438193a6 0xf265678ac28747 0x137a054c08f0151) (w 0x17445cb441f86d6 0x11be54486c08843 0x11c644788a513b1 0xdf2255c0c90bd1)))))) (q (q (q (q (q (w 0x11ec3d1437d8722 0xac410682328963 0x8ce0628788841b 0xe32158c4e91579) (w 0x3022041c3270106 0x189451444cd8ada 0x1f4400d87d289d3 0x17fc0688a868aa7)) (q (w 0x20bc00d883e8bd3 0x1a861228a748bff 0x2432383c91b1079 0xc142d7822106e6) (w 0x1d165e88b110616 0x1e8e53c8ab70ce1 0x2fa2095c3c70255 0x56c25947e982b2))) (q (q (w 0x16a20adccc1095e 0x20f616583030406 0x113e227845b0e75 0xf2c0798a630521) (w 0x222e22e8b8c90fb 0x266a03ec20b00f9 0x11940ef420b82ae 0x26162ee8bfc83bf)) (q (w 0xb624cdc40b1779 0xb442f4405580aa 0x17a6289873485b3 0x15a36dc5390db5) (w 0x16344eb405782a6 0x1cd61c38aac8b1b 0x239a26dc33309b5 0x9140e348e78632)))) (q (q (q (w 0xd2e122834a838f 0x1e7a472c0bd11c9 0x3bc26e479f86e2 0xf7e06683de89bb) (w 0x36b23a2c3890e89 0x1eb24d7c453091a 0x144c33488af1246 0xb2c5cf47ad8a76)) (q (w 0x27661dd83a893af 0x16aa4f2c1e7155d 0x209a514c597082e 0x3722531c8370036) (w 0x2996087810d01de 0x23ba535c3b11a65 0x19c03085f31b92 0x7f42684a6594ca))) (q (q (w 0xaa4153828c83fb 0x20d45dc8846854f 0x117c20580c08553 0x7160e2896e8183) (w 0x2f0a53dc2ef12f5 0x4d460b4a858bbe 0x32c085413585de 0x20f42984a8780ca)) (q (w 0x97c12e856b050a 0x2ab61e38b8684bf 0x20e40efc49303bd 0x102c1834aaf8036) (w 0x564557882910c6 0x321c25f4aaf88ca 0x1774205846502be 0x20e400d882910c6))))) (q (q (q (q (w 0x5141dd8d9082bf 0x17743e3815f096e 0x6c41488630816 0x11942ee81bf1072) (w 0x6c41488630816 0x4ec24981459072 0x375c6c8413b8bbe 0x18720afc4650782)) (q (w 0x2a8418c81bf87be 0x1fc411580cd10a6 0x177c260815f1916 0x4ec0a284051052) (w 0x124c2328aaf0eea 0xa4209dc14502aa 0x516177828d04be 0x57e1aa88cb06a5))) (q (q (w 0x269212fc48d1675 0x11cc3da44b79886 0x3cc17786811312 0x1c9225bc7f9096e) (w 0x2d5436087cf1512 0x32ca392c3cd079e 0x11a3dac3cb11be 0x20c43f088cb90da)) (q (w 0xfdc2a148df9082 0x102c63143f785de 0x1f8455187e111be 0x1e5c22f8c228a87) (w 0x21e443284b71562 0x20c420585750aee 0x2104079829d0ff2 0x150c14d880f0af2)))) (q (q (q (w 0x11c3f084a70b5a 0x21b43f085791082 0x1c463d85e6808f 0x219214dc2ef01e6) (w 0x11c5dc84b78aee 0x150e67a8352808f 0x21022d6c57510f1 0x30a2023c579008e)) (q (w 0x27e22f3c3cb13fe 0x2b4c0c986d90ade 0x57a0c9c0cd02e2 0x11c66a46a38d46) (w 0x46c2298424808f 0x1a0c34f8d488f2f 0x189438184b08ff3 0x28c4593486d8c36))) (q (q (w 0x12de25b887491bf 0x335425b8bb90fc1 0x33d225bc8cb10ea 0xf841ee83cd079e) (w 0x26962358b629197 0xf8443083710e49 0x24cc35c892f160a 0xc64263870b0e26)) (q (w 0x21841bd87ce93f3 0x204a4ffc31907c2 0x167c55f4aa3888a 0x2cc13c8671056e) (w 0x189439b87530216 0x1f3c36c86cf125e 0x1654263883b13fe 0xcd460a88cc8167))))))) (q (q (q (q (q (q (w 0x107405947378a72 0x1c441d89f90e5e 0x1cdc26381930fd6 0x2c6c26740b38632) (w 0x2c144df856d0722 0x285435b886102da 0x110c21888e9111e 0x43c409861d0c42)) (q (w 0xc6455180710632 0x15d4421473780e2 0x34740b380b3119b 0x131c1ea840f1b52) (w 0x2ce18c89bf0676 0x71c100860b00fd 0x11041ae864f16b6 0x5cc1f08aed0056))) (q (q (w 0x1c5438989f9125e 0x2c144df83910166 0x20e409180710632 0xf54207883b0aee) (w 0x2cbc58c80f88057 0x42c4308d1d079e 0x23a4447870d1266 0x1aec35986b10c4a)) (q (w 0x15dc41c84c70056 0xf5420780711076 0xac5ff88408057 0x10340c987eb081e) (w 0x1cdc3c4402b87aa 0x34743e7402b8056 0x15b422583910167 0x1adc4308b05137e)))) (q (q (q (w 0x188422188e9111e 0xc6408788130c3a 0x1644015444b80e2 0x1b22015c3d5081e) (w 0x29fa305c42f0882 0x2a32298cb790a62 0xd6421783cd0772 0x91408680b106b6)) (q (w 0x1b3406386250632 0x2fc33886291b92 0xabc18180710196 0x26c4298859904ba) (w 0x64c3f580351076 0x193c0b6869f0996 0x2ebc06580bf00e2 0x20042bd883e855f))) (q (q (w 0x18a2157c2af0c53 0x2ebc15782bd0a62 0x1c4327816d1076 0x2002157c0cb017e) (w 0xabc41f857b144a 0x1894038810f0c4a 0x31c5758788855f 0xabc4208d650172)) (q (w 0x1fac01a88350376 0x20d2157c4cb0326 0x1fac3c4803515d6 0x6ec05c80cd018e) (w 0xecc0f145318996 0x2c144df83cd0722 0x188447486b710c2 0xc6408788130c3a))))) (q (q (q (q (w 0x14c441d84a700e2 0xc1a0f1c8410246 0x11940f1877102b2 0xae42085310056) (w 0xac3c4844b0c51 0x21042988035106a 0x64c3f584cb1076 0x169402588aa8057)) (q (w 0x347426785f3048a 0x15b41e7835d0c16 0xf84576839106e2 0x1c5458289bf10c2) (w 0x20ec15786bb0db2 0x132c01a802b0632 0x2ca0f1c1930fd6 0x26b2059c56d083a))) (q (q (w 0x12c05986710b3e 0x1c5458289bf0722 0x32c15786bb0db2 0xac18c883b017e) (w 0xcec20e8aca8097 0x372408840b3898e 0x11042b689ac8223 0x9145664307883a)) (q (w 0xc1c33586cb0772 0xe440598111009a 0x1c5458289bf15da 0xabc01a86bb0db2) (w 0x1fac01581e30096 0x132c41d80710326 0x1c4443402b8632 0x42462b810e8097)))) (q (q (q (w 0x86c1c58346809b 0x44623d88fa8167 0x78e28f84410fb9 0x86e3f28bb91935) (w 0x302a157c47b0e7d 0xa8a183c2bd04ba 0x226468542a381e6 0xc9c1f94347913a)) (q (w 0x24a4223835c864f 0x1d641828a3d0546 0x11fc05381550f02 0xbbc39f84730902) (w 0x15d43f287fb01e6 0xbc3f9840b0af6 0x29e3f98b170bc2 0x86a1b8c2511865))) (q (q (w 0x2fe405387cb0af6 0x86e5d78658814f 0x27d44868b7d0ec5 0x9044698d588717) (w 0x23f458e43cd8596 0x2c7447e811087e7 0x1a7447684b08223 0x5ac42b444b8d2a)) (q (w 0xb3421f82e282d7 0x12c621b891285c7 0xd72267c6f914d5 0xccc4af453194ca) (w 0xe2e1c58629875a 0x263a267c70d099d 0x29321e8c47507a2 0x17cc54487470952)))))) (q (q (q (q (q (w 0x16544b046cb9a5e 0x1f943fd87f10fd6 0x15ec2ba85770af2 0xbe05387ed005e) (w 0x1eb2053c085149d 0x1654444883d08fe 0x1d1425a47378a72 0x13da3acc43f059a)) (q (w 0x34a227bc21f0446 0x1fda3c0c3b10626 0x1440dc402f805e 0x125624a8dd48373) (w 0x1eb6228846116f5 0x208a3e5c377138d 0x13f45da47dd8056 0x1fae2028b448fcb))) (q (q (w 0x167412e82f30cad 0xf9e1f3828085e7 0x54c0a681331735 0x177c49b41338126) (w 0x11ec45e8c0a8caf 0x21c65c47ed97ca 0x1fce22b8a5e8fe3 0x171c51f839b16e9)) (q (w 0x180c46187551112 0x1fe44b747f78cda 0x2ee442947f98c06 0x9fe13f802e8ff7) (w 0x20c2309c6130d75 0x2cd2443c841096e 0x10dc1ee48ab9742 0x234e05e89ce917b)))) (q (q (q (w 0x17a2489c9d3159d 0x11ec54d4929915e 0x242400d8832926f 0x14dc1c149618aea) (w 0x23642b489828707 0x12343cb48d988f6 0x68c581822e8f2f 0x89e17a82270a76)) (q (w 0x51a117c6af12a1 0xa5217ac14b074e 0x8ea1d3c051009e 0x314a048c1b70122) (w 0x25d41f041b79982 0x25be15c8cbe8d5f 0x23de58e8d9f11ed 0x213a4bac56b147d))) (q (q (w 0x34c436549c7808e 0x1e8a365c0c9017a 0x11942de49cf98de 0x192413486ba93f3) (w 0x109c2fa426980de 0x17d608788130c3a 0x196a14fc263053d 0x25d413646498596)) (q (w 0x1e1c00d878892eb 0x20dc0c9882293ff 0x246c0ae4a4f8aa6 0x109c524415d82e2) (w 0x10ac1c5415d82ba 0x165454a81111152 0x1b2c026411188f6 0x10ac1d686c106ba))))) (q (q (q (q (w 0x37e425784b31982 0x1be455b8d211482 0x1c40ae861d0d66 0xba0aec17111ca) (w 0x320c3c14035806a 0x1b2e03688848717 0x56e0ad8d211705 0x22a662c88fd1111)) (q (w 0x2662472c3391595 0x101c19348fd84ae 0x1a7459543278016 0xb2c30e8623114a) (w 0xc1e1748306880f 0x77411f88f30a49 0xe6c34389530e4e 0x29a42e3841706f6))) (q (q (w 0x1d8c55f8b0d0b52 0x95c2ca87f90eaa 0x206c01741dd858e 0x77617781dc9037) (w 0x23c612b817111e1 0x1f420eec5a103b9 0x11ac3c448f38632 0x24c17f814c9333)) (q (w 0x317c4ed813c829b 0x4f606b8117029a 0x5120a6c3470d29 0x1d2430d8683150e) (w 0x2f4c1a386e50d2a 0x5161e582ef01e6 0x1f8217fc2ef11b1 0xb343c448d99b42)))) (q (q (q (w 0xbfe07982fe9493 0x167c4d68a0f0219 0x308419983390ce2 0x20da199c0cb017e) (w 0xe6c46b47dd8fba 0x31c22288c0941f 0x28945998cc894bf 0x18945a58b1d15c2)) (q (w 0x2a1e177869f0d06 0xcce038833311d5 0x1a74546cb1512f1 0x299430d86231186) (w 0xaf423e890d06ba 0x2b6c4a689830596 0x2a6e21b8595099e 0x2a8e23a842d1799))) (q (q (w 0x2abe30d81250211 0x8ba243c487095d 0x27b4345422f8872 0x249255ec0671482) (w 0x14f462344cd899a 0x32455e4925875a 0x3bc0cd82e0957b 0x2b2e15c899e8337)) (q (w 0x2b3641a89d51045 0x2f5c21280b50619 0x8943e940b587d6 0x215c49d44258fa2) (w 0x5c4478819b017a 0x95c55e80710f22 0x1a5c3aa883c8337 0x10bc48d86030fee)))))))) (q (q (q (q (q (q (q (w 0x165416388970882 0xbbc4d0479185de 0x23845ea47f78b2a 0x31416888e18b52) (w 0x2f542e1865485a3 0xba2e1c2571386 0x16544d148f1853a 0xa7406d827c9277)) (q (w 0x268e1778bac853b 0x270e12b82ef133d 0x23e255ec3711731 0x23cc18d86750bfa) (w 0x287c3da82350346 0x12dc06682bf059e 0x1f442a984250796 0xcdc07982570fb6))) (q (q (w 0xdac1f542358fa6 0x1096341897c859f 0x5de19081771811 0x26323e2c7c5005d) (w 0x69410d48f98946 0x2bec017421b8346 0x1d16514874492fb 0xba4c6c58701e9)) (q (w 0x38401749ef93de 0x21424f869281c3 0x317c63089af0472 0xf1c0ac84990a96) (w 0x30bc0e187670efe 0x1b9436e862511d2 0x8d40798bd3005e 0x15dc3ec83370f3a)))) (q (q (q (w 0x70e3e987d10796 0x11ba11ac3c10cad 0x10ac1e8446f993e 0x964110834e87a3) (w 0x10ac62c830b0ae2 0x226434e826d148e 0x186c311891b0bee 0x53a110c2c70c3a)) (q (w 0x17da097c151025e 0xd3e30e82210876 0x43a32bc57f0fc5 0x10ac4b542218442) (w 0x345c4a4479d8b2e 0x1f64323822c9293 0x15e437487d30aee 0x5360a68304943f))) (q (q (w 0x25fa514c0c5148d 0x317448f80871736 0xf1c2ef8a73135e 0x48c4f481570f56) (w 0x1b643aa89b48f57 0x247c319812c923f 0xb6c017491f888a 0x6060c0802e85b7)) (q (w 0xba13cc279005d 0x624017427d84fa 0x9ee13d802e8313 0xba14cc299005d) (w 0x98c07242818502 0x37606e802e81cb 0xba06bc0d7005d 0x9d401740db81b6))))) (q (q (q (q (w 0x38e071802e84eb 0xba0c1c183005d 0xb5c01742d585aa 0x6160c2802e85af) (w 0xba0c5c18b005d 0x98c0c7418d831a 0x9de13b802e831f 0xba16fc2df005d)) (q (w 0x276c01742dd85ba 0x276e4fb802e936b 0xba4a1c943005d 0x2bf4017496792ce) (w 0x2b46568802e93ef 0xba40fc81f005d 0xdc0174ad396e2 0x1e003802e806f))) (q (q (w 0xba575cb9d005d 0x32240174afb9792 0x2de05b802e95fb 0xba586cc49005d) (w 0x31440174b1798c2 0x2c6e67b802e9633 0xba593cd55005d 0x317c0174b2b96e6)) (q (w 0x2d166da802e9677 0xba149c293005d 0x24ac01742c18582 0x25964b2802e9257) (w 0xba139c273005d 0x1d440174b57992a 0x27364e6802e8ea3 0xba159c2630565)))) (q (q (q (w 0x2ed4017490f921e 0x36131800c96c7 0xba131c2a1005d 0xf9c01742a1934a) (w 0x1f963f2802e87cf 0xba09ec13d005d 0x24e4345402f853a 0x7c4f8429d8642)) (q (w 0x15dc414401f8042 0x283c4444021905e 0x139a2e3c5950b8e 0x20a6295856506fe) (w 0x109c39789270fcd 0x249e2db85b90a3a 0x20e22c6c58d0b25 0x9fa49cc0210036))) (q (q (w 0x101416749a585aa 0x192615e8648859f 0x122e24584530fd1 0x1a6444c85ed139d) (w 0x31a469b47e98d2a 0x1a1c36087e9060a 0x273e21e842d08f6 0x2adc3388aff1165)) (q (w 0x29e41758d370caa 0x21b41828c69163a 0x273e23d89cf0896 0x1c0c56e8cc113e9) (w 0x186c312886d1186 0x22ca436cb1d18d2 0x315403449f58176 0x109c1fa85ff0376)))))) (q (q (q (q (q (w 0x21dc56c8875095e 0x1e8c312886d0e06 0x1fa64fa88690fd2 0x25d2436c5691905) (w 0x235a4bac91b114a 0x2dfa46bc447082e 0x55411c4a0f8866 0xa2c2b78a088473)) (q (w 0x80c0fe428b9266 0x10ec2158b7483fb 0x16542d585a91722 0x282c61683429413) (w 0x6c25b4a79950a 0x2a1605c827c896f 0xbe648d88e905f1 0xc644478b5111cd))) (q (q (w 0x302c2b5813491cf 0x4a425a4ad985de 0x2434315843d022a 0x199c570847d13e6) (w 0x186c317889d116e 0x42416482bb0c3a 0x1c0c05c883b15ea 0x1e242748763126a)) (q (w 0xbbc05c8a2705de 0x15c445e81e48253 0x22741468667054e 0x7fc30e861b11d2) (w 0x208c57a8109144e 0x48c41d80b901c2 0xb144cc884083cb 0x26a40af42a7858e)))) (q (q (q (w 0x1a9c2f8833b18fa 0x854287415f80e2 0x32405e815f11ee 0x28220afc071120a) (w 0x1a5434b88c3114a 0x28fc1bd8524842b 0x56a274c2c70b56 0x1d3c3a986b511da)) (q (w 0x2d2c32d872909d2 0x5a410a8b1d11ee 0xb1c2ca807102be 0x1e244fc884082b7) (w 0x57e15b82c5058e 0x25ec2b58c311a79 0x143e0ce8a7a842b 0xc1458e8c690e59))) (q (q (w 0x1cb61948b1a8d4f 0x21923a9c7cf1add 0x27844b349998c8e 0x2ec02645b18b62) (w 0xfea026c5ed0f46 0x8c13840bb918e 0x8e317891b024e 0x9fa093c5d917dd)) (q (w 0x2cb469a49a98316 0x27e62bc87de93c3 0x2a82116c22d0fbd 0xc4405c835113f6) (w 0x281c19b83eb07da 0x12ec0ab83ab0ece 0x1f4c2bb87d9097e 0x1f7c2f0840b13f2))))) (q (q (q (q (w 0x15ec51e87cc86a3 0x12fe3ef8351084e 0x12fc46c845f06a1 0xd42116c22d0b42) (w 0x1f7c116804708ba 0x8b450f87d4845b 0x287c3ef422d8fbe 0xe7c1d2855a86a3)) (q (w 0x141429488d51216 0x1a43ef85db045a 0x1f8a1cfc9f90fa6 0x1f3411684730e7e) (w 0xe7c3f089f90fa6 0x287c3ea822d0932 0x8b63ef857b0fbe 0x15e43e983cb10f5))) (q (q (w 0x8b43e886df0fbe 0x1f7c2bd80f4873f 0x1f443e984b71112 0x31d207ac5bf045a) (w 0x16fc4c643a5878e 0x1d7407a87e11112 0x225416f40f5873e 0x17142dd856b056e)) (q (w 0x3d463987de873f 0x8b42bf855281eb 0x154e07a8656897f 0x1f322ddc0cd1541) (w 0x70e2eb85810386 0x12fc3f085530fbe 0x3d43f183510faa 0x2e6c63c40f5845a)))) (q (q (q (w 0x1f642bb87de897f 0x59c4f840f581ea 0x33426f84e10622 0x2fc42b889188aa7) (w 0x87c69e40d181a2 0x70c25b45d7962a 0x287c3ea87d10fa6 0x70e11689f90fbe)) (q (w 0x1d2465b87610e6d 0xd1c36e89890d2a 0xf2c19b83f71966 0x3cc25b859505de) (w 0x15dc3ec822d0fa2 0x70c3f187df0996 0x1ba407a89f90fa6 0x29c437440f58fbe))) (q (q (w 0x1f442bc87d3066e 0x15dc3ec877f045a 0xfde16289c28387 0x1a920e1c1c30fbd) (w 0xc4c67a85971ad6 0x1c9c47488a507b6 0x2f4c05f8baf0dba 0x244419b83cb194a)) (q (w 0x1f6c3e9857b0f9a 0x114c349838f0996 0x1f7c2bb87d908c6 0x109c0e184650fc2) (w 0x15e411687d101ea 0xd443ea40f58fbe 0xdbc02140f581ea 0xb1c3a2404387c2))))))) (q (q (q (q (q (w 0x34c14e41c38726 0x2fc544859e81a7 0x9841ed835316aa 0x1b8447486b70e3a) (w 0x131c1e584b70dba 0x2a7c6a9429d866e 0x12040f1835d0c86 0x16043f1859508fe)) (q (w 0xfec6598c9d0f9a 0x23cc19b829d17a6 0x131c1e584b70fb6 0x1f443ef85770fb2) (w 0x1f5c4fc87d3045a 0x31c11b40f581ea 0x8b625b84450796 0xef211bc4611239))) (q (q (w 0x15dc6c8429d892e 0x363442a43518e76 0x22b463f830486df 0x30bc3b787ab0f0e) (w 0x3cc1a386950c36 0x24f21c9c01b1056 0x24440d1839305de 0xe4e00d83370dc6)) (q (w 0x27fa1dec2ef1211 0x15dc49c81f7124e 0x136449c83931046 0x1364531857711e2) (w 0x2ff42ff41f791e2 0x17fa0fbc5df03ee 0x23c426c4453927a 0x1f044b2887688c7)))) (q (q (q (w 0xbbc229845d08c6 0x11744b24597860a 0x120429f46438f82 0xbbc45b8ad915ce) (w 0x259c10e864310ee 0x3cc15b84630f82 0x2b9a321c899113a 0x190c010845305de)) (q (w 0x17b44568aff0e62 0x1a64151889d1132 0x3cc15b85970d2a 0x118c4ff42a38036) (w 0x7dc16f82a30f2a 0x19c22187248547 0x24bc08787e710c2 0x1c4c31289330d72))) (q (q (w 0xc6426387150e16 0x8c40e94453818e 0x14740b38db10a16 0x131c229872f1902) (w 0x23c423188391046 0x1ebc41d85770bba 0x20dc3c48967107e 0xb7c16b82a30f5e)) (q (w 0x3cc44841f783ee 0xa8e2ee8c1c8463 0x177c21083450a95 0x1de423983a488a7) (w 0x186c4c48c2f0802 0xbbc62183470d02 0x177c6d7845310ee 0x3cc55883370f2a))))) (q (q (q (w 0x21fc3e084d710c6 0xa8c41f445388ba 0xa8e0fb845d08a6 0x26e4539848d16f5) (w 0x1dc46d88157074a 0x2b8459685bb054a 0xf7c33d861d1462 0x131c0bb87af1076)) (q (w 0x95c18c84cd02ea 0x23243c44175819a 0x5d4213846507c2 0x208c18c80cd077a) (w 0x177449c850b0726 0xa8c53185ff0aee 0x32ca0bac1f704ae 0x5de46f828907a6))) (w 0x16d41c38bd916f5 0xa7c13a8541174e 0x177426c840b17fa 0x7de22e8069107e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,761166616981053492),(3,1026939476591665204),(5,119860593524869),(6,85771907293237),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,16979255381),(14,18790662149),(15,102770058244427991660699653),(16,14227914836),(17,126032730542820661523546117),(18,10773132750418941878293),(21,963825851366547497),(22,515044718533180521813973803150),(23,9187437908347726225460),(24,216195324518252552),(26,1026874047126208553),(27,68916889244796380622594100),(28,762603104460526585018107199494),(29,1044961021859758229),(30,14094852773212156780599),(31,59243416400319521383055493),(33,841883855432555732500457570324),(34,139649050722388),(35,138555177050236),(36,18790801415),(37,436900847075794964),(38,15534000700569933914141),(42,9445872502352989462685),(43,67102135271651103778979985),(44,8818507533770757832839),(49,1477228511097069575),(52,1139536064345866327),(62,1207024624592855044),(65,71334740884036637108084869),(69,175930383761463),(70,1216014784571498502),(72,71938096854073946101915783),(83,7674624745370176069774),(84,7674638256168252833927),(87,136904499511396),(88,1270064574820999191),(89,138554371768461),(90,549711876443434445572976844934),(91,959351393092788276),(93,103374521194786397947863069),(96,1148554809278374045),(104,841892323448041415722658078749),(105,12545173134338767101957),(107,86321663205428),(109,117107988783156),(110,86321663090740),(112,117108525670452),(113,117107988668468),(114,702643465285042229),(115,9187307307257403064453),(122,1376296),(123,562997787881824309),(124,3173083187703512612868),(126,136353871487108),(136,21104029996759813225657014609173094408),(137,180326417072145),(143,9298010288047657279635),(146,1441203012210237461),(147,140202833731774),(148,529885490418809472644846903318),(149,9445746397716004708497),(151,8191210138977971642510),(152,119997989111270446650196038),(153,67103057689934427164221585),(154,572024230267813943),(157,1139537164662710374),(158,631416521395998294261552521268),(162,314474552821451150514035548201),(166,3210048754888265359382),(173,2576175536713918188390177680302121),(174,35893476348955356456447147675971133481),(175,77379960331966627763953717),(176,7181353014),(177,117108928127037),(181,562974695184465925),(182,1333121018059104264),(186,9335079445721494396983),(187,465557787682870943439602452862224835076100),(188,10773132750418941878276),(189,10773348927599370633253),(190,10773348923201055662084),(191,732948758531360015135107252228),(192,95119098552372),(193,92919806599220),(194,125905424130100),(196,828757449729155124),(197,125905692565556),(198,125905155432500),(199,774711505958502453),(200,1026915284316102788),(201,55531041890345),(205,4612163455516917801001),(211,10846928735012546469894),(212,43985028694024),(213,732949363068065805943653335046),(219,58488547095799759462933123253997781020),(220,1035927981531652233),(223,695799682665882399506585649205),(224,136903559659574),(225,114859759342599132108431413),(226,31133566367625808347209764),(227,22542404452369),(230,1117016417478754461),(236,1333122118241820708),(238,4686036000754431860777),(239,1139534415212552337),(241,4612235513112969232461),(242,4340824413389858916469923016769558),(245,1612464595372122159),(246,37782842978067640652111918),(249,119688342114800850189107244),(251,76472970819350485053915304),(252,102266259734690),(254,1603336999258169389),(258,10773348932546904498180),(259,67103315912816914985099409),(261,1013423728363749521),(262,105016045478050),(263,77380550686333686760734924),(264,69219120623130597913763988),(266,4685968447310246895654),(268,1013427027301343380),(269,262474421304563426528397156373),(272,2535563674878206218893638506807304),(274,3210116313280722427957),(275,1052364497245899770231578312751),(277,139103590686940),(278,47834460512285),(279,7140250064340820585500926894383124),(280,423386198426705940),(281,963856087936049173),(282,1139534415682797773),(283,1153060607928934588),(284,1153045214564819101),(298,1860043277261791270),(303,9445746396066469290144),(304,1531279404482338836),(305,1031441425005322292),(306,139104932896956),(307,126035018141776923609833493),(308,29318960121565953266982929),(313,70124671199634808634409012),(314,103916265185332),(315,103914923008052),(316,103366442385460),(317,103366442254388),(318,101166076821556),(319,103365100077108),(320,846777896022474804),(325,1022632168001088806074351689766),(329,8560320691076481712180),(331,101717107875892),(332,136901614297140),(333,572008835561480233),(334,9445746396615620690065),(335,101717040758837),(336,1139527816867717172),(339,8154424768003639320629),(340,8486511197877111808041),(342,262462330902642123870004674578),(343,572025878663061559),(344,886403153092134329877170602060),(345,623988277066311086771828523061),(346,1585336894333091919),(352,1121522215525097524),(359,69219305198682468769243342),(360,4612235516959246426141),(362,103916399468596),(363,139100906020916),(364,68725181423645),(365,103915459944500),(366,139100905906228),(367,139100905775156),(368,454892702174330902),(369,563003285104361501),(377,15385156547615750807578),(378,932349587209011350),(380,15384998935372755279892),(383,572010485164728375),(387,68723436609558),(390,887298196832829572),(391,589328980125787105439928926342),(403,65894427121817113412665477),(405,116561924366468),(406,125358017388676),(407,125358554259588),(409,20771337619647482799726182526844477462),(417,1139534415213011140),(418,1148554259522642124),(419,15237402456538739040278),(421,34087612104721),(423,5699666615676275420161756327485460),(424,119860593524838),(430,1837526928123871308),(432,923326993851793540),(434,932334193106534532),(435,9335079445721897279620),(436,986377388634980484),(437,1031444175731146949),(439,195728371441749),(440,102266460979345),(442,21543067668),(444,122060489269405),(446,13209409044479287631951),(448,32039854985043496916934660),(449,77380550659309886483300463),(452,208915598762076),(453,55011880739633654970171446),(459,309517049787042102961060036652),(460,1139532766214004893),(463,63476884407356652264681572502118056021),(464,1117024113858846924),(465,8080633258976881049740),(467,855785096552194183),(484,119696643221691613122756637),(486,563017030408970281),(488,563003285842878534),(492,77380403053827703516528797),(499,574473397238435683150463270964),(505,210564999929897),(507,571987392802824212),(508,1032519373351505834276999733268),(510,1540300897656692758),(515,154489773064237),(524,38085775467805539186163720),(525,136354543165644),(526,1603350193599430733),(527,8707908163813171175630),(528,140204712829133),(529,42207532655818064223487422742362464392),(530,1950092727203307558),(549,1445725305884565583),(551,1117016417478811854),(567,846783027205854546688752582665),(568,15385147566807593812028),(578,17114792038),(579,4685968444013859799102),(581,1148541614735728785),(586,9445881507354093674656),(589,136354408882380),(591,932341890627543180),(597,216057591799814),(600,12544348973408069525572),(603,8322211925),(604,140204377366732),(607,5132034003921009970758785845829772),(612,32947139744644019507281964),(615,563005485268770893),(617,1603336999258103813),(619,139103723774005),(620,1139547610023633080),(621,53332153065494),(622,56628540227591),(628,114861382656092462492590124),(632,126452293746742),(634,3800484181234002763814),(635,1612345296145489967),(636,3800421130838347235375),(637,71939646596699983966560264),(640,436900847075950640),(646,1117020816129425449),(647,4686022494356817502249),(652,32988570394644),(653,38388006882169101574660118),(658,1639370194458083372),(659,1639378441399271468),(664,84628718488138369597014071),(665,43985162895368),(666,1648386740299874350),(671,1648378493358686254),(672,1153060607526371541),(673,6652892820490043638813919140708358),(676,9445881511201579065520),(677,140754602934447),(679,1144045712428351662),(680,14094753694022032130095),(681,102770058924569955710705717),(683,4686035992510108131383),(684,9408979010358152020125),(697,1927607717301207090),(708,4686035998007800348727),(710,633901773859728835223649714389),(711,9445746394417000456352),(719,14610384314611744284750),(726,138555176239228),(728,5132034007548267252140013348208692),(729,129757876101284),(733,153937332576273),(736,123315119551120691188842572),(737,51513832128340463358948483600830808105),(739,7748194943147759593633510526124094),(740,945824577910272770929064509484),(742,9408839379524223475862),(743,255045270354460631542750691368),(745,38387896273771052065546287),(747,115465624213971494951591983),(754,213856219611140),(755,3800421139085556785172),(756,4095636594410358423596),(757,13209454080476299665487),(758,3449113),(759,129659803073003585993244677),(760,222652312633348),(761,224851335888900),(762,633901771608636008054615343112),(763,15385147558008749203476),(764,4612100396326377136148),(765,436899746759098376),(766,1751958533056086060),(767,139104865665236),(768,1769972931565568044),(769,3547445),(770,1044962114592628775),(772,3318029),(773,309517049897758600050170773520),(775,3318031),(776,3481873),(777,2695441),(779,13208332681418425835527),(780,1139547609419415721),(783,2629913),(785,3514649),(786,3547417),(787,3186971),(788,436900846740561928),(789,3318043),(790,3350811),(791,3416349),(792,3514653),(793,3547421),(795,3252517),(797,3350821),(799,3252519),(800,15033172022),(803,572013784035156023),(804,1842040974185308206),(805,19931496456),(807,3547433),(808,1373656166504710220),(809,16644759606),(810,1783483730447679532),(812,1819512527466643500),(813,1842030525603495980),(814,126941712344346214680379418),(817,121332028120386467543837097988),(819,1396146124343336982),(820,1751958535203831884),(821,1769972933713313868),(823,27917795388),(824,218254266122244),(827,8523427206229543993549),(828,1860056471401062438),(830,3137847),(831,96717976526634481841512454),(833,3547447),(834,1806001730732277836),(835,1824016129241759820),(836,1724939137335443543),(837,11363649242107861958661),(838,1585335794821480533),(839,572024229194088508),(847,3547457),(848,1441220602986995729),(849,812118892016068092316455321604),(850,1711436585126027349),(851,6490685541978368007296442041704477),(854,3318111),(855,1481734860644581396),(858,3449161),(859,3481929),(860,3514697),(862,4685936917164583174191),(863,4685896367176086364180),(864,1783483732595425356),(865,1026900988382969956),(866,954843394345042004),(867,1134987379439861884),(868,32040076400018327283007504),(869,436900846270316561),(872,8153915791976446951432),(873,1035913683047981077),(875,52894415723250505335914540),(877,4685936919365754150934),(879,3449175),(881,463918595073040422),(883,1143994578694602878),(885,140202833838225),(887,436900846270488596),(888,572004987136565301),(889,963850593599782998),(890,819735405523927094),(895,175925887311889),(896,1035908187637710950),(898,1008886589873487968),(899,15385039454025036480553),(900,657604719426961424),(902,1878069770868924493),(903,4686022485557973049373),(904,3481957),(907,2941225),(909,3449191),(910,3481959),(918,1031445275242176564),(919,1603340847884836949),(922,76775349870719781284741294),(924,9335034403677772824780),(925,136354073264332),(926,837764099563708551),(927,572025878461734967),(928,1139534415213011092),(929,7220787912409933663545093641322532),(931,6308945927),(933,562984041973194790),(934,16644177929),(936,9445872497402972487732),(937,6896281739058409687844817270259716),(939,3137877),(940,940940827135494306750597283869),(946,9445746397716005191887),(948,136897653825577),(950,136904499298358),(955,77380403053827704187617437),(958,9445872500154771898583),(960,1477234009796354089),(962,9445872506201682968733),(966,1724912745834659862),(968,314474552821509701708244508725),(969,262474420123940274566078980100),(971,15101288605),(973,4686036005155699957847),(974,563003286044237884),(975,307041169708493863709477290012),(976,1135024216435089460),(977,14647975850252555231250),(979,194069977014277),(980,238717171281403924),(982,9335065932723589333078),(984,139104932896980),(985,120960574455877),(986,3800421139085556629524),(987,1720444882952609847),(988,1139538264174731440),(990,572017632124321840),(991,139103590645948),(993,4686035991410394767380),(994,103366442131508),(995,118761551700173),(997,1711436586065436741),(999,32039670540121858879045636),(1006,1026938377012428841),(1010,127008962355252),(1011,1531279404817883165),(1012,119995037618713352267440157),(1013,9445746396066402181280),(1014,38386973832962032418611222),(1015,180325276221445),(1016,564567156693232331873968038020),(1017,8080633274370245238932),(1018,314468810091802611544410341380),(1019,572025879401037879),(1020,15975159623998408925225),(1021,8486529149602854527017),(1022,1265562078530797588),(1029,140202431127709),(1033,414377899525832712),(1034,436895897662758920),(1035,436899746759081992),(1036,8117526712485455462408),(1037,7221379674953011108132994792587316),(1038,136349240836228),(1039,1032498819066385770107799896116),(1040,15384967400829514850324),(1044,9445777926760680521892),(1046,1153061707439792191),(1054,14020966716627682312237),(1061,4685936895723636596744),(1067,562974695184695304),(1072,1531279404348096532),(1077,14020088513050138288205),(1078,563003286044172317),(1079,16644497510),(1081,17114791990),(1085,1540287703718486098),(1086,3210116313280856645670),(1088,9335169523761287766069),(1089,29319845542759644696551432),(1090,436900846270316552),(1091,138552828133500),(1092,1720444885033271358),(1093,1139532216055480416),(1094,572010484828921909),(1095,3416421),(1096,423386198426435604),(1097,423386198426435592),(1099,1387155418501275701),(1100,3383639),(1101,3468379732013882720276),(1102,3383607),(1103,2547993),(1104,279253417023684628),(1105,382840056878374934),(1106,3416445),(1107,4612172460519632535612),(1108,572025878461530165),(1109,841831266974935055394060533766),(1110,153937466810388),(1111,38387490413869084560539692),(1112,1265563178176782358),(1113,51682885140499),(1114,4058747622509366665298),(1115,1860056471401062422),(1116,12655038443398636167190),(1117,1387155418165714973),(1118,12544348973407935283220),(1119,1396149973036736534),(1120,3394592769463074234388),(1121,3383679),(1122,3137917),(1123,169330361147421),(1125,102762605791365006471888902),(1126,136903559987286),(1127,1121522216397897912),(1128,34088887156744),(1129,2150190451166549790739900311707652),(1130,140754468774108),(1131,309517049897767611647807569949),(1133,4686022494356415168604),(1134,210562987049040),(1136,37783433354932895636430868),(1137,3800484176835083935785),(1138,262470492369558265114888036373),(1139,15385147562958229315620),(1140,3416405),(1141,3726634162789846163476),(1142,3514721),(1143,153935319040019),(1144,136901614182452),(1146,3449173),(1147,14906410433264178602025),(1148,9408771827179080302737),(1149,1720444885033271343),(1150,1387177408398270484),(1151,279253416688271382),(1152,3800421139085154246694),(1153,1860020734655873062),(1154,270245117116448776),(1155,139654687866966),(1156,16711139414),(1158,32039854985043497118449708),(1159,959370087072161844),(1160,56630687752199),(1161,314468810091802611546893508612),(1162,1603336996103946245),(1163,14906410433264178659372),(1165,3416373),(1167,4612068857383009550348),(1168,270245118055989268),(1169,314474552821487180410968842286),(1170,4685909895568429662255),(1172,314470320990746151607964385324),(1173,1139527816062410804),(1174,1139547060267884750),(1175,3514709),(1176,986407079945412756),(1177,3383655),(1178,1720444883154198590),(1179,4686035998007800537108),(1180,1139537163924963430),(1181,572025879400980528),(1182,136903425769556),(1183,391847256468676661),(1184,1139534415682830481),(1185,9298019301843981729844),(1186,1391681012522254396),(1187,1396185707164614694),(1188,4685936917166730756156),(1189,571990141716283430),(1190,572025878327312444),(1191,2629929),(1192,841883855432596268745663037460),(1193,33551602663466231273193518),(1194,1139529467276009619),(1195,12618689939736544075858),(1196,1724930340168548422),(1197,436900846270709768),(1198,1400689311288639550),(1199,436900846270726152),(1200,139104932757630),(1201,115465033918169381509677135),(1203,1139514621251829812),(1204,3449129),(1205,4612235510914550038588),(1206,4612235510914415722556),(1207,169330495414325),(1208,572025875844210717),(1209,3984960646214528458837),(1210,15385147566804842225684),(1211,139102919516317),(1212,175930383720496),(1213,38387896273771049448300582),(1214,990910679572783156),(1215,1139514621251829917),(1216,13134545706772720951337),(1217,4686022487209388245054),(1218,1139547610023633084),(1219,3121495),(1220,3514711),(1221,2810167),(1223,3579091739247999860806),(1224,4686035998007800537158),(1225,1396185707164639270),(1226,23689936956),(1227,436900847075967036),(1228,76170812710020873307480119),(1229,1121520016569172125),(1230,563017030140674077),(1231,279256165802983444),(1232,563017030878871612),(1233,572025875844210710),(1234,842263300809064500),(1235,1837528577726980174),(1236,1031427680371900468),(1237,180325276237865),(1238,1531279404817883218),(1239,1153045214363517085),(1240,1819512527802261548),(1241,9445795942809799565457),(1242,851275997957562420),(1243,68725651447861),(1244,9445872504002122743953),(1245,18790817812),(1246,1153061706232332450),(1247,180324605132841),(1248,936844940499099784),(1249,571990141716307988),(1250,1026920776303419446),(1251,138555176222816),(1252,855785096552431751),(1253,1711498158918287452),(1254,1044961021926613044),(1255,314468810091793610395288412189),(1256,127558718095429),(1257,218256749289476),(1258,68725986992181),(1259,175930249420817),(1260,8781663611061588770958),(1261,101166680801332),(1262,1143993478645817425),(1263,1711436584052219964),(1264,3456759795133839690623293922477205027643506692),(1265,141303955308668),(1266,138551150108828),(1267,123315045764145496264917068),(1268,1139534415614607388),(1269,139103792046244),(1270,2531609),(1271,1013428127953821748),(1273,1819512527667970077),(1274,51682885214227),(1275,1139529467276009524),(1278,572010484828921904),(1280,1387141674538803220),(1281,572008833749540902),(1282,104466222637213),(1285,1139534415213011077),(1286,279253416017051656),(1287,172884213834880819176954398069029784354845),(1288,1265558230038773780),(1289,9371765713852779126825),(1290,3481897),(1291,114861382656092462492909644),(1292,1265559329550417942),(1293,8117526762517664342163),(1294,2576128491667288936079659561762860),(1296,414377900465373204),(1297,175930249560093),(1298,153935319212039),(1300,1441321209106374685),(1301,1013428127954239645),(1302,16644890750),(1303,1824111782659244038),(1304,1396172513025081391),(1305,118761550749717),(1306,140200551743650),(1307,1139528367697477686),(1308,18790817814),(1309,32988570238984),(1310,572025878327296055),(1312,153935184723973),(1313,10920927384338228887560),(1314,3579091736498750930966),(1315,1441321209106374676),(1316,963856090553565245),(1317,15790975927630359339028),(1318,43985162911752),(1319,76472970769809786620526645),(1320,8449599696438547423365),(1321,1333121018595975206),(1322,32038674262801896899411984),(1323,86321730322579),(1324,117110270566547),(1325,436900845599203336),(1326,9335174028461703037104),(1327,4612077878327904641053),(1328,436899745416683537),(1329,1139536064413335652),(1330,224868919058487),(1331,140754468774076),(1332,1720444885033271351),(1333,193520556744781),(1334,127558718431395),(1335,76472675441733133644497041),(1338,175930249445405),(1339,1720506464261365885),(1340,1139534415213011132),(1342,16644890678),(1343,162730942472230),(1344,124825649622825273462874167),(1345,819740899793092629),(1346,101166076035093),(1347,1072094462028075529259763204137),(1348,26642366473),(1349,197369115754501),(1350,14094753694022032089135),(1351,2810153),(1352,9445746397715736682656),(1353,3984951637364395507720),(1354,4686035998008136097852),(1355,13208364209366676987945),(1356,572017632325853239),(1357,314474552821514207506895192119),(1358,136904230830134),(1360,18790645777),(1361,436899197472710678),(1362,9445746394417134690464),(1363,1035945576267300947),(1364,9150593987837110689940),(1365,8449622214436684669076),(1366,8301823051074750234764),(1367,15201558319748880769046),(1368,463918593931976726),(1369,1720480069539602523),(1370,16710983782),(1371,153937466695687),(1372,8301827554674377588872),(1373,66497856797758229383905413),(1374,62871005538427247334113413),(1375,1711437685778513980),(1376,8781650092566125265041),(1377,119696643221691613122904093),(1378,1720444885033402430),(1379,1135033560404377661),(1380,210015244607582),(1381,279255616047169556),(1382,8265105231898758266933),(1383,14610393321811267543116),(1384,118208037281844),(1385,140204712501300),(1386,1585320400853245969),(1387,4686035998008270356542),(1389,572010485097603134),(1390,1585336894333083677),(1391,6287762404088583343477207077011460),(1392,170428463505427),(1393,1585336894333083733),(1394,38386973864503724162400276),(1396,139103724937380),(1397,7859141733400089698356),(1398,1531292599561445461),(1399,8302034751047588880529),(1400,4612172441276031361046),(1401,4685909895568832315421),(1402,34088887173140),(1403,269902968640626434002379194396),(1404,436900845464985608),(1405,1031425480274780212),(1406,959367887042158644),(1407,222653050953734),(1408,1909596069181636702),(1409,14094708658021262041135),(1410,1477236208819634217),(1411,3137817),(1412,13023973324872827199510),(1413,1585335794821406800),(1414,1121515616844546100),(1415,31133566403654604560826376),(1416,208915598639163),(1417,136349911851069),(1418,1720444884831576111),(1419,9408636703796895031348),(1420,1153060607123234868),(1422,175930383654953),(1423,1139531116745236676),(1424,999917878961037335),(1425,1639378441399271473),(1426,1026939476591673476),(1427,139103321694260),(1428,193520556802065),(1429,9408979010358152020020),(1430,51509735027116656698627264127892078596),(1431,1612345298024325127),(1432,633902378285713624794977173661),(1433,153937332477957),(1434,6896281739058667973788143892611076),(1435,391846156621488148),(1436,129757943210147),(1437,9408623198495906701364),(1438,9297978721614351212598),(1439,1603340847884836932),(1440,29139474292744),(1441,107606942186589563183054925),(1442,1031427681043161140),(1443,21476384830),(1444,14094897809210108289103),(1445,175930384293947),(1446,25389360799404313821626372),(1447,108312969494662),(1449,34087612088337),(1450,13209345994085242626116),(1451,1153060607593242676),(1452,1333088032240345093),(1453,1333121018260430853),(1454,140204712960188),(1455,9335174025162966900949),(1456,14094897809208564785231),(1457,127558718169140),(1458,2924897),(1459,1153060608667295957),(1460,13208332683068834242601),(1461,14093884496543492988990),(1462,7674764365205163180177),(1463,1720444884026351671),(1466,32947139744651717431099436),(1467,139103590449315),(1468,1819512527466668073),(1469,981902380337037398),(1472,628945781760990156851004973196),(1473,14942434715138039472204),(1474,279249567927812104),(1476,1396149973305188390),(1480,14093884496543895789647),(1481,139103322210509),(1482,1720444885033402462),(1484,7674638256168252850309),(1485,936844940499099788),(1488,1531279404817883141),(1489,193520556818449),(1492,153935184896017),(1493,3800466180030908203016),(1494,562984041973194774),(1495,222656809050118),(1496,37782510954696409709248534),(1497,62870636653085369849487496),(1499,1013430876867567812),(1500,56630687752233),(1501,454892702174257160),(1503,572010484829167671),(1504,122113314174698170788184105),(1506,210561845985288),(1509,15385147558008749203492),(1511,563003285842878486),(1512,1711543788650594349),(1514,1387141674270367764),(1515,120960776315013),(1516,1153045214430691535),(1517,436895897662758934),(1518,4686035991408918585373),(1519,572025877857493021),(1520,436896997912526856),(1521,38386973823958131698753565),(1523,8302034753247350751377),(1526,8301967182757513920662),(1528,1387155418031472669),(1529,436899745953357832),(1530,1031445275242299525),(1531,2535563671855633374897740915769373),(1533,1139540462392541341),(1536,9371981886633818906665),(1537,1121465582286725161),(1538,1139547610023633044),(1539,1143983580423577641),(1541,279256165937201174),(1542,17047150718),(1543,175926021529617),(1545,233650919079944),(1547,1720444884832075831),(1548,29058646064),(1549,193520556679197),(1551,9445881507353825247377),(1554,1396185707164614678),(1555,1396185707164639254),(1556,1477237308465381417),(1557,175925551816745),(1559,18790662161),(1562,15385134050509878386741),(1564,1148541614803345562),(1566,1400686560898859058),(1567,15053020599040051159118),(1569,1396185709312139317),(1570,21104030004188964766253810777286197294),(1571,4685968444013859700798),(1573,188567720722440),(1574,7563957791726800871560),(1575,1477288986585784361),(1577,307041169708493863709275947036),(1578,140204712960220),(1581,153935184994309),(1586,193520556818511),(1587,886464203846024866999950450725),(1588,175924880678941),(1589,8412634140247971733645),(1590,15053020599039849799758),(1591,188022797295635),(1592,224853684822022),(1593,139104932896988),(1595,4686036005155297280085),(1598,1333122117302255623),(1599,3910984488494408310790),(1601,563017030140936221),(1602,139103590686933),(1606,828762948495523990),(1607,1603411766250586148),(1608,3800484193329906098217),(1609,153934379515921),(1611,136351858475049),(1612,693278460674062243941008424966),(1615,188023401275411),(1617,423386199433068564),(1620,1396149423549374502),(1621,1878056575655444533),(1622,1612349146651205719),(1625,1540287703248683030),(1628,8412706206641256824964),(1630,314468810017979606455237853228),(1632,193520556818509),(1633,16710942774),(1637,382840057213919282),(1638,8412679160296561352741),(1642,138555176222774),(1643,136901412503606),(1646,16711139430),(1652,1477234009930588228),(1656,14610298741271156154444),(1657,1648378493358686257),(1658,32039855016569794759639046),(1668,77379554490085665703985309),(1672,1540300898462031959),(1674,1842030525804879918),(1675,15237582618667923464254),(1677,32038674262799146375233540),(1679,28320028682343657189750817072887858129274576994322),(1680,1585447395251560456),(1681,13135667103081949831245),(1682,14811038588914363713847305),(1684,180325276221481),(1687,224855966539780),(1691,1819524075560099884),(1692,15385147574503235821645),(1695,14020088496555651866684),(1696,193520556802125),(1697,193522435891277),(1698,7139717697535322627802981325979692),(1701,7220844858558730357709732093394993),(1703,1261055727171174407),(1705,123625283092460846325055492),(1708,1711436586065633325),(1709,12544240884268099321933),(1712,208915598770235),(1715,1387164214124494893),(1723,124826092322162294569361431),(1725,1387137825308483604),(1729,125352782102582),(1733,1878056576125411410),(1738,3800484193329906098198),(1743,1819512527668027438),(1746,1139538264443093156),(1748,1603338098971279396),(1751,9445872497402972487837),(1752,102266461036706),(1755,105015642783906),(1756,886453927976558133305177079814),(1758,1062190941012775684812911058965),(1763,1035951066040688711),(1764,224855832305670),(1767,262470492369558265114417881106),(1768,2535563671855522725969493179424789),(1771,9335065933273747808416),(1772,549700692219197857197966205078),(1777,1860056473280561207),(1778,136351724003460),(1781,136349911523349),(1784,16644497534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f742bb8bb91271 0x3d414181f70bfe 0x14bc2b041f782ea 0x316c2f888f68513) (w 0x1d4039881c8547 0x1b2409842a581ea 0x28cc2d541318d82 0xe965a280f48727)) (q (w 0xef607580ef0bc9 0x28821e9cb3d0ffd 0x1ec453143df8ae2 0x14140fb43e191c6) (w 0xeec2d88a6688a7 0x31cc22e87ad07c2 0x1ebc17781f70a52 0x15dc41c84530bb6))) (q (q (w 0x26cc3b843e19212 0x225c33a86230b76 0x321441182c102be 0xf8407a81750a52) (w 0x57e0e085db08a6 0x3e463e8717165d 0x15dc41c84c70506 0x241405e80c9106e)) (q (w 0xd40dd8ccd00e2 0x20040af88350a0a 0xd40dd8ccd038a 0x141441b815f106a) (w 0x1c1a0bac5771072 0x28e4120861d0f26 0x3240ba82e10062 0x15dc41c883b120a)))) (q (q (q (w 0x141401a8ccd106e 0x57c41a80710376 0x5d64698a428063 0x1894327810f18b6) (w 0x16f428e84d10e2a 0xc415b82b90586 0x1c45dd878908d6 0xd42638a4f199a)) (q (w 0x20e441d8505106e 0x57c41a85db0aee 0x5d408740318376 0x134438a86250c9e) (w 0x1f7403887850a3a 0x131c26585db1076 0x5d60b885771072 0xb062c9857b053d))) (q (q (w 0xb0c16281750f11 0x208a0bac2b70572 0x23a41fc80d3054e 0x32462d861d1236) (w 0xadc132883702ea 0x19448240d38bb6 0x1c448240658192 0x31f4151417581a6)) (q (w 0xb8634f86250c9e 0xb8438a87b31301 0x71440085811086 0x11ac6398837199a) (w 0x33405e82331046 0x15dc41c883b0172 0x34e0ba80d30376 0x31cc27383e30819))))) (q (q (q (q (w 0x34c0b38ccd0a52 0x6ec0af85db0582 0x27ac01a40d38062 0xc4069815f106a) (w 0x1c432581d88063 0x11ac33f878882eb 0x188c34d8a250f62 0x7640ba864d142a)) (q (w 0x31cc400803102ce 0x20ec06980350af6 0x57c41a85771072 0x348c1c082908063) (w 0x11f444e888f11da 0x1a5434b869d08ee 0x9ec15b808b1406 0x34e17780b90186))) (q (q (w 0x306c03389d30791 0x188c476810f0212 0x32a429c8742838b 0x22c4bc893509e6) (w 0x1d84389871f03d6 0x34c0e2869d0d02 0x16e2069c4c705de 0x4320eccb0d07ca)) (q (w 0x306c2f580c30702 0x23b40e2805b126a 0x9cc49988c30bda 0x92434a86990d3a) (w 0x76415b89670116 0xbbc26380d3032a 0x164c48488370f12 0x20ec47881851632)))) (q (q (q (w 0x57c41a85db0f5e 0x20042bb88390a16 0x59c01880f50af6 0xadc15385b881a7) (w 0x323a0ecc0d30bb6 0x9ac33985b50e22 0x15dc41c8837098e 0x15ec40082570bb6)) (q (w 0x23540b380d303b2 0x22c42141eb8bb6 0x9ae48d86970aea 0x7ac235823304e2) (w 0x20040b380d303b2 0x9ac40040d38af6 0x8cc4cf41d98af6 0x23c41778257054e))) (q (q (w 0x20042ba86191086 0xc407a846b0af6 0x8cc0ec826c83d7 0x15ec4008257054e) (w 0x23c413e41d988d6 0x3d40f583e503b2 0x1bca0ecc0d30062 0x36c457e81d3035e)) (q (w 0x23c40178b570ea2 0xbe28585db0f5e 0x65465c80e712fd 0x270c4a580b90466) (w 0x16d42dc852f056e 0x176c3d78c731212 0x34c0ec802f04ae 0xc407a857b1002)))))) (q (q (q (q (q (w 0x34e46a858c805f 0x76428585db0b22 0xbe017803101ea 0x347a073c5db0b71) (w 0x1a0c30188c3044e 0x95c36c86cf0daa 0x228c07780eb1156 0xe3c2ba884305de)) (q (w 0x1e24236845916f6 0x33416282b90586 0x20042bb88391076 0x109c01788230af6) (w 0x13520ecc2b701ce 0x1b545678711063e 0x3bc23e8b3513a6 0x1b5438884d483d7))) (q (q (w 0x4a2113cba10642 0x147411381eb03ca 0xbbc57285b702ce 0x9ec4b082790172) (w 0x20ec26381d911e2 0x3d42bd88010bb6 0x208c2bb88390062 0x109c0af8835005e)) (q (w 0x20da094c2b701ce 0x4a615b812904ca 0x14a4285838509bd 0x137c1888be283b3) (w 0x79641188351212 0x1e2402a845916f5 0x14a446a81d903ca 0x2004285815f0bb6)))) (q (q (q (w 0xbc01880f50af6 0x24bc4a840558252 0x225c17c86750c3a 0x10342c941d9819a) (w 0x2dec1c781d911e2 0x176c41d846d08b2 0x3d42bd88010a16 0x57c01788230062)) (q (w 0x109c02a88370252 0xc7c19089128063 0x2f8c57281d995ea 0x79646680c705de) (w 0x20ec21380310f12 0x57c41a857b1002 0x208c02a88370252 0x10e40f24031805e))) (q (q (w 0x208c2bd88011076 0x4a40af8835005e 0x242202ac055106e 0x1e2416f80cd1386) (w 0x4a401880e700aa 0x15ec400802f1046 0xc60668920805f 0x3d202ac02f107d)) (q (w 0x59c13c40e783b6 0x57e0c280f48253 0x12da0c2c19711fd 0x2ecc59d41db8962) (w 0x2f520f2c9c1162e 0x7ae48d88a50726 0x196a0ebc1d701e9 0xc1418582eb0482))))) (q (q (q (q (w 0x22fa113cb1d1a2a 0x15dc41c423392ba 0x9ae46185c684cb 0x120a139c02b106d) (w 0x31bc33842a786b2 0x2ab4043841a8583 0x51a099c1330126 0x177c11b42e1811e)) (q (w 0x1eec2bb881c846f 0x1bcc18680f51772 0xe162bc881c86b3 0x156a1c7c57b0f49) (w 0x17842a783590a16 0xe1418681ef0aee 0xdfc1af86f5103a 0x1f021bfc5bf070e))) (q (q (w 0xdfe186837f0af6 0x1f021c3c6b31851 0xdfc1c9c7c90aea 0x23c21bfc32d061a) (w 0x165405c835911c2 0x14741f686f502c6 0x27ac59c857b0d8e 0xe145a788cf0a0a)) (q (w 0xb421acc37f061a 0x5c172827f0b2a 0xfa4363851d0dea 0x27ac59c857b08be) (w 0x1f04282840b06b2 0xc340fa81e9169e 0x15d440e401786fe 0x5e18680170f92)))) (q (q (q (w 0x1f042828a6d0655 0x5c197830d002e 0x7a62bc87c0802f 0x1e820fac30d0de6) (w 0x1e9444789810532 0x1c046148bb90d66 0x1b0c18683110aee 0x1a440e81f5065e)) (q (w 0x1a60fa832f0376 0x754129806d0e11 0x142c0b28b4f00b6 0xc343e0806901ea) (w 0xb462ba87c882cb 0x2e8a172c3930619 0x94c35b87090dfa 0xcb419b873506a6))) (q (q (w 0x3d428581ef0622 0x1f042bb870100d2 0x11ec2df8165061a 0xb940fa80170e0a) (w 0x14743fb82d0802f 0x1b1c186816309c2 0x2d3c00b850513d6 0x1bca034c30d071e)) (q (w 0x1a419541638af2 0x5c186850514da 0x7dc3824017903a 0x1bd42ba86e70c8e) (w 0x1f042bb857b0e02 0x5c5bb81e90de6 0x191c37340698d8e 0x1c142bd85750dea))))))) (q (q (q (q (q (q (w 0x1cec1a8840b02cb 0x1a41b0836506d2 0x7be2ba86e683d3 0x109c44586f505fe) (w 0x5c0f483eb0af6 0xda41b086c70e76 0x7ba0f4c06906ca 0xe1437941ef8c8e)) (q (w 0x15e439c41e983d2 0xd941b086c706d2 0x12da034c1e900d2 0x176424a41e99322) (w 0xb4649b84b683eb 0x19da172c0df064d 0x55c14e430d86be 0xc9e34684b6853b))) (q (q (w 0x2af2197cd39096d 0x144426443598012 0xd9629d85d286c3 0x2dd21b4c51312a5) (w 0xbbc3f6437f8a22 0xe4e23c8628871f 0x4f21f0c557096d 0x88c2eb413d8026)) (q (w 0xf96163897487c7 0x36f2011c0cf0045 0x10dc30540cf88f6 0xfae2ca855087d3) (w 0x2dd21fcca5f096d 0x32c00f440d8406 0x9a61228268803f 0x365439785a304cd)))) (q (q (q (w 0x319c07a8003098e 0xdbc370871d0d6e 0x223c6d487b50996 0x12dc1e58cb30dba) (w 0x142c07a40038632 0x93612680f484cf 0x3d2127c24f01e9 0x142407a41818302)) (q (w 0x114e28380f486df 0x3d222cc4ff01e9 0x94c07a44638a06 0x92612480f484a7) (w 0x3d203ac07501e9 0x60c07a407380e6 0xa5e14b80f48307 0x3d20d6c1ad01e9))) (q (q (w 0x6c407a41af835e 0x6d60da80f48363 0x3d20c3c18701e9 0x6cc07a41cf839e) (w 0x11b647880f48367 0x3d20e9c1d301e9 0x75407a41d183a2 0x6460dd819081eb)) (q (w 0x1da0c7c1bb031d 0x6ec14f40778376 0x756063822e8377 0x2072117c2c7069d) (w 0x57c271406980d2 0xb1c51e429f88a6 0x5c07283ee869f 0x39640e80171336))))) (q (q (q (q (w 0x137a1f7c9d7122d 0x102c40e448388a6 0x15ec37a40e581ca 0x1c040728164892b) (w 0x3961c286f30aee 0xec421d8523114d 0x17c41ae89b102cb 0x2f426e84db0be6)) (q (w 0x39440e44b18192 0x1c0419b822481cb 0xb1c1c286f30aee 0x125403480e50d8a) (w 0x2ee424a4069903a 0xa072c5770e02 0x1b0c37a822581e6 0x5c072829f0af6))) (q (q (w 0x5e2bb870100d2 0x3962bb81ef0e01 0x2ee4133846d0b25 0x394382840b0bc2) (w 0x1b142bb870100d2 0x58c40e8495002e 0x2c5452a4017903a 0x94c0ac8ab881cb)) (q (w 0x3d20f7c08102c7 0x157a0dac1b508c6 0x2ad4434438588a6 0x12cc23e8c3e892b) (w 0x9240fc44c9896a 0x15fc43b44cd849e 0x14ac19284e689ab 0x10cc1be813089bf)))) (q (q (q (w 0x1adc166812d06aa 0x21d431788991266 0x8dc30e861b0c42 0xdb405c8277021e) (w 0x1c419b8869094e 0x132c1ea818f07e2 0xc945db883f10c6 0x1e54272840b08b6)) (q (w 0xe3403c80870112 0x102c22d83250106 0x1a8a041c3c30136 0x29fc0e5819f0052) (w 0xcdc36f8969193e 0xa635a8c2900e2 0x862041c52b0105 0x1a84163879501c2))) (q (q (w 0x1bfc15b823710ea 0x1de412280290d32 0x218c26583d50106 0x116c1928bb7107e) (w 0x114c20f40838816 0x20c1b1835f0a56 0x9ba041c363061a 0x5a044c0bd04b6)) (q (w 0x53c08b81190e7a 0x57c13e409b8296 0x63e15f8a00829f 0x2e220bbc28502ed) (w 0x72e1208b791362 0x16a210cc37b06c1 0x14ec56242378ace 0x327c544426f85e2)))))) (q (q (q (q (q (w 0xcfc50c8d4e84ef 0x604073428581e2 0x1460d7805103f2 0xafe1b5846907e1) (w 0x2c0088015002d 0x4623084510017 0x27aa00ac48f0ec9 0x203a186c45302be)) (q (w 0x74a192c8651772 0xeec005405180a2 0xd8e2c7800a867f 0xe362028aa50fd6) (w 0xf0e12f84970015 0xa5c16e818104f1 0x107e68a835c85bb 0x13a2228c57f1069))) (q (q (w 0x5f60be863b0e52 0x152222dc0950015 0x57c414800b0776 0x342230c5d908a6) (w 0x197c12340d191d2 0x22944ef88bc892f 0x2b2271c43711d2 0x9360a98085049a)) (q (w 0x139606e8abb04fd 0x5fa273c2db1351 0x2d641de81070c6a 0x17c45d788ee820f) (w 0xd8411b85ea877b 0xb1c2e14237921a 0xbb417486030d06 0x13fe16387f889d3)))) (q (q (q (w 0x32281c06d1a49 0x1154005412f825e 0x4fc08b806888ab 0x11a4043807300ea) (w 0x3d2034c253189a 0x5a09fc15f08a6 0x260098009001e 0xfc2007c4e909fd)) (q (w 0x814044401386d6 0x2b3c3a986371512 0x7e030801f08fa 0x54c626845b0155) (w 0x144c60b81608113 0xefc00541618a2e 0x8161298c4d0112 0x116e23e8227187d))) (q (q (w 0x11dc1d8822706b9 0x13a608c82f4844f 0x13da12cc2591595 0x189438d810f069a) (w 0xeb43b1875d121a 0x22bc62387bd0b96 0xd3612c86bf0586 0x2040428a350135)) (q (w 0x227c51844f78012 0x2e0c61f8d9f14ca 0x3341a689c308fa 0xbbc12b84350852) (w 0x1a7c3018a4689ff 0x8160a982048a0f 0x2a24442450980b6 0x243432a8b83075a))))) (q (q (q (q (w 0x304a285c2c31b3e 0x1aac54486210682 0x19ac3608cf514ca 0xd0621a8429187e) (w 0x142c1a0847d1249 0x332c21a842909fe 0x3ac066825904ae 0xd0617788a301de)) (q (w 0x1ef43b1821f0849 0xbbc23e853d0b96 0x21a41fa8340884b 0x15e440684d50af2) (w 0x43c28487788683 0x114c6d244ff9542 0x9c442c831102ce 0x246c0668cab1042))) (q (q (w 0x196c1d684c88a13 0x1a743818a47121a 0x187431186251236 0x21a4175897709fe) (w 0x142434b44c9819a 0x91c60c450b860a 0x2214259806d0e06 0x18045c183ad0cc2)) (q (w 0x142c1618d9f121a 0x33443484c904b2 0x1adc00f835484b3 0x1884198891b11d2) (w 0x40c27f84030c3a 0x21a421a84730952 0xd34437401f819a 0xbc428580cd003e)))) (q (q (q (w 0xd042c0887704b2 0x10a421a857910d2 0xf54253841312ee 0x14e4623401f8af2) (w 0x17aa081c47d075a 0x1c0c390876316c2 0x25fc3df885884b3 0x32433143418012)) (q (w 0xc245d184ff0586 0x1a7c31288ed060a 0x8cc3b1876101d6 0x11dc2cd89350d7a) (w 0x95c26e82ef082a 0x359c2818d208467 0x23b41848a3115c2 0x1a7c34186030d72))) (q (q (w 0x95c59f87150e26 0x1a7c4408304869b 0xefc3bc81130d76 0x25dc39d854d070a) (w 0x216429483410492 0xdb41bb837b069a 0x218c081823318a6 0xbbc43481230b42)) (q (w 0x7c417857f10ee 0x34544ca401f884e 0xeb421286ed0966 0xbbc629844d08fa) (w 0x7e2c1801e8467 0x1de43a683b71031 0xdee11185e8869b 0x194a201c58310c5)))))))) (q (q (q (q (q (q (q (w 0x1a7200fc579003e 0x194c209c08b038a 0x21dc1628869018a 0x7c20ac7950afe) (w 0x27b427f401f8af2 0x3241c0442591fa 0xbbc4e189a30206 0x21a44318653058e)) (q (w 0x22a406489128703 0xb1c17789c31346 0x13542c18380889b 0x7c43a842b0876) (w 0xe0622c84e0803f 0x215a00fc579003d 0x1c843aa823702d2 0x3c17682e90e06))) (q (q (w 0x160c431819d0e96 0xb1c2c3880d0336 0x2162007c86900e2 0x12400b8a5317ea) (w 0x2e405e80f90082 0x17b462d8a39021e 0x12603883f512d2 0x10ec2158579001d)) (q (w 0x12437d400f803e 0x20341d68a590966 0xf54434823318a6 0x3c2bf88770f2a) (w 0xa8a119c427003e 0x12fa11bc69f0c4a 0x54c043852f078a 0x109c239834d0936)))) (q (q (q (w 0x243ca800f10ea 0xea4029807685d3 0x2641df854d0112 0x29bc0098bf50496) (w 0x2aca009c00912ee 0x186c047812f1186 0x36408780fd002e 0x2032029c0b901be)) (q (w 0x21641038171161e 0x29bc009831103ce 0x8ca009c00907e2 0x2e402986ef0762) (w 0x21d4213834d0026 0x15fc43b80710f2a 0x7c007840305d2 0x9a4009877880a7))) (q (q (w 0x1aec312810f0172 0x11f462983771a52 0x21dc02984770952 0x109c03882e90afe) (w 0x3c43a8869003e 0x4e201879507aa 0x2eec0b38ae910b1 0x3141628071120a)) (q (w 0x21dc12c86a680a7 0x188c312857f0d3a 0x218c4348071021e 0x10b416280c500a6) (w 0x21d400f8013087a 0x14a42a94013801e 0x216448d88e909fa 0x3344dd81930c3a))))) (q (q (q (q (w 0x21d4009882f10c6 0xe7a029c01f001e 0x35ec43b88af08b6 0x1a7462a852912de) (w 0x188c42c891b1186 0x26ec0c9861d0c36 0x10d42148869084e 0x7c21c8795019a)) (q (w 0x4c417800f10ea 0x211a007c57900a6 0x61c07a40138276 0x14e30f86fe803f) (w 0x14c64940d98b76 0x2e6c2a7855a80a7 0x54c1e280870a56 0x37e18d817c810f))) (q (q (w 0xc1207ac57f10a1 0xf5c47e40fd86ea 0x1d8c3ad8603186a 0x177c09c838c825f) (w 0x1cea09cc74114f2 0x28ac1e083bb06f2 0x3c426882f0926 0x375c005413b8af2)) (q (w 0x177c24981550472 0x16ec0ef877882e3 0x216418c81bf02fb 0x4ec0c3c5df11aa) (w 0x15e4213800f109a 0x131c09785c6837f 0x1104217879105de 0x218c2c3880d0b2a)))) (q (q (q (w 0x21d4007886907ea 0x160c2bc813b037e 0x176411c800a825f 0x1e5c09dc15503ea) (w 0x3c4268491084e 0x4be2bc812f10ee 0x6fe3ca89710ca5 0x3420efc579025e)) (q (w 0x187442c85df1236 0x11144dd819310ea 0x3c4268405105e 0x15e40978795018a) (w 0x1df400a800a81a3 0x135200ac5df046a 0x77e00a887503be 0x3c426849301a2))) (q (q (w 0x77a068c4270af2 0x15e4007884d0926 0x25043bc41df884e 0x21d4284861d0b76) (w 0x77c202882f088a 0x124c3ca82c501a2 0x15e4007884d025e 0xedc365400f884e)) (q (w 0xeb446e8b9081a3 0x2a244e9810c825f 0x1de43a68a5a83bf 0x122424782ce83eb) (w 0x8ce18d87ee840f 0x8d618d80671029 0x2a134c94517a9 0x2132167c46908ae)))))) (q (q (q (q (q (w 0xec420f42e9882a 0x25e425a82b5043e 0x1c0c4c98935060a 0x189444e88c30d3a) (w 0x87e177861b0c46 0x1a7456788ed1a81 0x302c182899713a6 0x1b5c537437585de)) (q (w 0xad43bc84770762 0x21a459484af096a 0x3bc4f043778012 0x25e461389931606) (w 0x1bdc34f86831186 0xb0c15c83770e06 0x2e406480bd06ea 0x21d4235897709fe))) (q (q (w 0x21a4007821f069e 0x70c25a438d84ae 0x229434e8703095e 0x70e30e86230c4a) (w 0xe36426838d09a9 0x3c10f897709fd 0x275443a80cd10d2 0x21341c6882f09aa)) (q (w 0x21da1c6c2e90ca6 0x15fc1cfc3ad044e 0x189434e8703096a 0x1c4025810f0c46) (w 0xe344268869001e 0x1a7447683768753 0x289415182c30572 0x21a412b821f06ea)))) (q (q (q (w 0x12d415a8226843f 0x12434c86fb095e 0x21dc10f880d14b2 0x21a4007857f08d6) (w 0xeb434f82268093 0x2afc4b6896b0eaa 0x2a10fc2c70b2a 0x66c24f8859057e)) (q (w 0x13dc2e6880d06e2 0x21dc40584a10b0e 0x3a43bc8153043e 0x70c1638a3914c2) (w 0x21a4007804910ea 0x2e406480bd0012 0xe3442682e90752 0x12d45ae839e8093))) (q (q (w 0xbe434e8703056e 0x1874311862510b2 0x21a44dd81930096 0x3c4ea8875019a) (w 0xe344268049105e 0xc6c35782328093 0x66e00481f88327 0x26d20e1c00912fd)) (q (w 0x244b341f98012 0x89e0048aea843f 0x2caa119c009162d 0x246db42a38012) (w 0xafe0048b3a8573 0x36ba161c0091bb1 0x2402b42e98012 0xdd6004875080af))))) (q (q (q (q (w 0x8321bbc0091469 0x241b8420d8012 0x2d600480b486e3 0x7921c6c0090ab1) (w 0x244de41e58012 0x26e004809a873f 0x1421d4c0090999 0x1e4c0e440098012)) (q (w 0xf164db882e80a3 0x101422e82070029 0x15941298778840f 0x24b430e83bb0b76) (w 0x81c41788d50a12 0x114c02485df0a52 0x21d40df84d487af 0x1e5416283d7037f))) (q (q (w 0xd0c22e836687af 0xd0e024882f1416 0x181c431807d167d 0x96c0b38a89036a) (w 0x9c40968253101a 0x19c03688bb17e2 0x18cc388805b0e9a 0x1b6436a88130c06)) (q (w 0xb1406287e70632 0x1f41a181be80fb 0x3c3ca83d710b2 0x59e232822a80fb) (w 0x21dc406859504d1 0xfb42bf85870172 0x124007840508be 0x59c43a83c5058e)))) (q (q (q (w 0x6d603e8049001e 0x33418c87fd02f9 0x1240078139105e 0x161c1a7880c82fb) (w 0x21d4007857f10ee 0x6d442c817d0457 0xbe430e407d80fa 0x520bec82f1376)) (q (w 0x124202845d0926 0x314162817d037e 0x3e03e800f0f2a 0x119409c8187105d) (w 0x3e115800f0092 0x1260cc83e30391 0x12b41e7833b0fe9 0x1adc38183dd1356))) (q (q (w 0x1874310862511d2 0x1c4409810f0626 0x15b430b407d8326 0x23a449983dd1196) (w 0xd2430e861b075a 0x1c4409810f00fa 0x74c0dc80e680fb 0x4e636c88ca81cf)) (q (w 0x1e3a007c579001d 0x4e42980131776 0x5f640381dd10c9 0x2f9a08cc1190335) (w 0x20c55541878836 0xd74638889a8107 0x8820c9c74709b6 0x33c41ae8a8918e2))))))) (q (q (q (q (q (q (w 0x66619b83d108f2 0x207417a80910231 0x2540538b991bca 0xeec1ec4091877e) (w 0x1f1c1d0411986be 0x6d62a0855d0aca 0x246c44c88c710f5 0x345a0dcc61d0c36)) (q (w 0x1c0c37b85071a6e 0x43c5178a891586 0x3c4062847b0372 0x37c40dccab101da) (w 0x2ac4079880d10d2 0x27aa0dfc00f107e 0x8ec14a8059039e 0x5c17d81ad012e))) (q (q (w 0x114c52883411bca 0x17fc23589550996 0x31346358b1e80b3 0xeac1528089015a) (w 0x131c0fa85cf02a6 0x20fc19b805910b2 0x16640685ff12aa 0xea40e182f71409)) (q (w 0x11ec40680590492 0xe3202cc83f0c8e 0x16443b84210972 0x16643a85ff08d6) (w 0x31c4033822f1481 0x10ec1ae81931a5e 0x11ec54a812f0e8e 0x2eb2044c2c70b2a)))) (q (q (q (w 0x95c21280f30962 0x22443b880b058e 0x3c41f833707a2 0x1e544ea882f10d2) (w 0x1d3204bc863037e 0x8120e1c05b040a 0x37c440641cf854a 0x1641e88089012e)) (q (w 0x104443481bf0f2a 0x20fc4318337109a 0xabc53e4059801e 0x3c41f84d710ea) (w 0x2ec421d8192812f 0x20fc434880d01e6 0x64e00782c70f3a 0x213402c80971459))) (q (q (w 0xd74638804a80b3 0x1b92025c3b10f3e 0x3b40258d11046e 0x11ec3a3889312be) (w 0x1c41c98337096e 0x20340df8df10097 0x21d426b88631772 0x2134007883f10d2)) (q (w 0x2ee4439409780b2 0x20bc0ae815b10ee 0x2134163886913aa 0x25c007883f0822) (w 0x28b202cc86300b2 0x213441f805908f6 0x16140c9415b801e 0x213404b805902b6))))) (q (q (q (q (w 0x17c408a802280b3 0x34dc23f82eb0c56 0x1a742c08a2910ee 0x1874311880d1236) (w 0x234407980f101da 0xb140628ab11752 0x20fc26b886310d2 0x11cc4a087790e9a)) (q (w 0x16400785ff08ba 0xe6411c87768047 0x17fc22e80230f2a 0x11cc02c85df001e) (w 0x226405d402390ea 0x25e30e861b1236 0x27042a782890835 0xf1c14e82531282))) (q (q (w 0x43c3bc805b02ae 0x20342c080971752 0x1e540628ab101e6 0x1642ef85ff08ba) (w 0x21d426b8863066e 0x2ee011800f107e 0x2e4c20d83990e75 0x117405d81158232)) (q (w 0x21d402c85df0bfe 0x25c08740bb801e 0x3c41f8795018a 0x177c22e81148233) (w 0x8c05d80710232 0x135c2ff8863066e 0x164007883f10ea 0xfac5148bf68047)))) (q (q (q (w 0xb1c23f8481157e 0x1a7430d88c3114a 0x246c062818f0c46 0x21a46f880bb8c3a) (w 0x1e540628b37101a 0x8c163800f107e 0x292c318812c822b 0x11fc24086c1088e)) (q (w 0x2b403c8df1058e 0x55c1e382531512 0x43c3bc80ed00b6 0x21a408a8ba90212) (w 0x31459b880d00b2 0xb1c007883f0f2a 0x202c09d41158046 0x20bc43b811988be))) (q (q (w 0x95c07980311346 0x164007883f101a 0x196a018c023058e 0x4b618589a70406) (w 0x268209dc2fb17d9 0x7ec69b894d134e 0xde439d813b0586 0x20bc2f8835d06da)) (q (w 0x2f407480f11a5e 0x43c0868a41019a 0x1640aa82c710d2 0x8c2ca84730062) (w 0x3c41f848108fe 0x2d2c1f5812c8277 0x230c34e8abf0b52 0x187430d8623114a)))))) (q (q (q (q (q (w 0x21a42ca84810276 0x8c163800f107e 0x27046f282c2825b 0x1d340f783c7049a) (w 0x160443b812d00b6 0x4540aa84730062 0xde40e7411580b2 0x4ee066882f14b2)) (q (w 0x307c0adcd09081d 0x5761e381550bb2 0x43a0adc15b0985 0x21a43ca80c50176) (w 0x1c4011800f107e 0x2bdc2d440bb822a 0x2ea0c7c595157e 0x2ee08a8071025a))) (q (q (w 0x1e540628b3710e5 0x8c163800f107e 0xc208ac0bb10ee 0x21dc08a80318b02) (w 0x255a05dc4730176 0x186c48d8899118e 0x2cdc087880d0c3a 0x3c41f8795018a)) (q (w 0x45605d8023058e 0x1a7452380390431 0x188c48d85f707ca 0xe6163810f0c3a) (w 0x27c05283950119 0x1a6c4618611172a 0x19641f782430d2a 0x165434782eb05e2)))) (q (q (q (w 0x4ec034841a813f 0xacc03c809f0ef2 0x183422f865903f6 0x2f4255882f0be2) (w 0xe405c80cd0192 0x1d1c34782f105d6 0x55416385a110d2 0x20342ca8059022a)) (q (w 0x20fc01180bb0e7e 0xa940f74069801e 0x37a03cc0fb1bca 0x208465582710412) (w 0xb1c48d88a507ca 0xc624c8030813f 0x45402c806910ee 0x5bc1758d1a80d3))) (q (q (w 0x27d43a3868f0f52 0x21a43ca80c51682 0x20fc03480bb058e 0x37e0118595001e) (w 0x2e54614835b0a7d 0x1ad41918bcb0892 0xf340b485231186 0x24ec34a86970d32)) (q (w 0x1bb45bc88f71a6e 0x31c42f8872b0d52 0x33406480bd0956 0x1a3c17882eb0072) (w 0xe62ca82c70e8e 0x20fc43480df0246 0x8c02c84a7001e 0x162034c0690176))))) (q (q (q (q (w 0x45403488770062 0x216429b83848063 0x16a46ac8b950a3a 0x34dc28387550ec6) (w 0x3144fa868f0be2 0x2ec16388690f2a 0x1641e3806700c2 0xc4038874d04a6)) (q (w 0x8c2ca800f107e 0x1e4246805680c3 0x20340308205049a 0x8c007883f0e7e) (w 0xf1c038805b0176 0x18602c80310e9a 0xbf447c844f081d 0x3a40ab86eb183e))) (q (q (w 0x31459b889b101a 0xb1c007883f0f2a 0x1d341e380bb0046 0x18443b85d90062) (w 0xd140ad402380b2 0x17640118159189a 0xf1c129806110ee 0xc402d874d00e2)) (q (w 0x1712011c00f00b2 0x17a446d403192b2 0x1bc1db8baa80b3 0x7e229801e80c3) (w 0x19e21f886d131d 0x24344d885991339 0x45c00b40698d0e 0x2ee22e85fe80f3)))) (q (q (q (w 0xfdc40481b9100d 0x5bc03240df818a 0xbe017884080cb 0x5a07dc1b7095d) (w 0x31c463640ff81fe 0x8c426e84db148a 0x195208ac25701e6 0x2f4338819902ca)) (q (w 0x137427c83070192 0xb1c12b80f3166e 0x10ec1d885fa822f 0x4ee07989a2825b) (w 0xd3a014c0290d31 0x4ba0adc44d0876 0x56c0e0412f88fa 0x8c007883b005e))) (q (q (w 0xbbc0f5866e82b7 0x20d4205857b1002 0xbc163859502b6 0x242400788230046) (w 0x29dc2b1415b8046 0x1dc41e382530256 0x109c30e875b0b76 0xb644db809f0f12)) (q (w 0x178413380cd0b2a 0x3c01783d5159a 0x8c484815b0046 0x1234043800a82cb) (w 0x109c3b8812b053a 0xb644db80d90f12 0x178416385770b7e 0x1f74282802f159a))))))))) (q (q (q (q (q (q (q (q (w 0x56c1ea800f02ca 0x14413640878046 0x18840b4891b142a 0x16ec0e380650c3a) (w 0x14603880cd048a 0x3c01180871199 0x21e07988a080cb 0xc3a06cc06d14b5)) (q (w 0x24c039854d077e 0xe6417482050016 0x271c23582531372 0x4ec3c5877308e6) (w 0xcdc5588c2f0802 0x188c0798267001e 0x1d8c01e8577108e 0x310c34089890d06))) (q (q (w 0xf4412802300ca 0x1a0434189890ec6 0x8a01ec0651886 0x1a2c42e415b99ba) (w 0x291c14788d502ee 0x246c44e88990d3a 0x21c30e861b0c46 0x21c43cc810908d6)) (q (w 0x56c558825710f2 0x19b2043c06501e6 0x235442e8d671502 0x367c29a893f1362) (w 0x136c63885f10e66 0x1e6423584f909ba 0x95c43c887110a2 0x1940798ab1066e)))) (q (q (q (w 0x15d404380bd0192 0x8c01e815b127a 0x45c5e78114810f 0x219c4388851066e) (w 0x1942ba811581e6 0xf404380230aee 0x43c5238502807b 0x1a5430d866d0612)) (q (w 0x1e2043c47b1a2e 0x108c0a3807500e6 0x54c049808705ce 0x34445980e90ed6) (w 0x11ec2df800f1122 0x201c0dc8783066e 0x202440180230aee 0x1e6124821d00ca))) (q (q (w 0x1a5438581fd0615 0x2012043c4c704aa 0x252469b808711aa 0x17c431e8d9f034e) (w 0x1e406480bd0956 0x1e0c23582e9043a 0x15dc40387470372 0x200c23d80231012)) (q (w 0x1ffc4078cd700ca 0x22203cc03d0046 0x201c032847b0f3a 0xb1c01188090aee) (w 0x200c03c802319ae 0x2ac44f4403d807a 0x14a45b3893911aa 0x8c2bb800f03ee))))) (q (q (q (q (w 0x19ea007c06501e6 0xb1c621859503d6 0xfb405c8b3680f3 0x3374558879908be) (w 0x8c205857500f2 0x1e6163806501e6 0x271c03c813b1279 0xf42538023001e)) (q (w 0x1174069400f80ca 0x1e601182670816 0x5543cb8bd906c5 0x25c550408788be) (w 0x12ec0ab84730ed6 0x326204bc0c5098a 0xbc4175861d0a0e 0x2afc4a685f70eaa))) (q (q (w 0x2d205ec0c5058e 0x341e0800b091a 0x109c1f68bd9012e 0x2ac407680f1017a) (w 0x21c3c18809066e 0x271c2bb8807001b 0x204403284a700f2 0x1ffc011840b0aea)) (q (w 0x8c2bd803d001e 0x43c4b1846e801f 0x27c30e86dd0eb6 0x11042ca80cd0796) (w 0x202425b89b7085e 0x8c2bb86f1100e 0x12da01ec00f00ca 0x1940078cd701ee)))) (q (q (q (w 0x8c2bd8023007a 0x203c44689c6801f 0x15dc09d8806807b 0x19400785db007a) (w 0xf4404440798046 0x20244018087866e 0x176c2f0803d0276 0x1e40118065001e)) (q (w 0x278c08a8810807b 0x17842ea8577007a 0x15ec0328023001e 0x2a44005400f8046) (w 0x102c2c7825f0786 0x2024043804a807b 0x12e06f888d100e 0x5f400984d90f61))) (q (q (w 0x12c03881bb108e 0x8c2bb8065001e 0x271c26c87fe8027 0x3203cc803096e) (w 0x1e440185e10816 0x15dc02580131772 0x8c032800f0376 0xe424083e8801b)) (q (w 0x1f0c02885f90a66 0x343ff83cb019a 0xb1c404833700e2 0x12c0098bb900f2) (w 0x19400781bb0aee 0x4e0ad800d8046 0x8c0098bb919ad 0x360078065001a)))))) (q (q (q (q (q (w 0x32007c1550079 0x2b22006c0230af6 0x4e28985150d12 0x14b40428b810ab9) (w 0xf2011c1e704a2 0xcf4018403982ae 0x3a018c4810a72 0x2d7c2c9400f8bc2)) (q (w 0x14602a88408097 0x5c2032c25303a5 0x3d441a408792ee 0x654032877a8113) (w 0x101422e801480cb 0x27e1e0833e812f 0x2b745c18c650d0d 0x119c22a40b59836))) (q (q (w 0x31621d89e6817b 0x305a064c4990231 0x10bc2e340cd89de 0x25400840d18882) (w 0xae4274819a8023 0x29e04a83bf014e 0x20415c82e1002d 0x296408d83a3010a)) (q (w 0xdac108805681a7 0x15e16780d3094a 0x1a9a069c75b1589 0x2fea06fc0b513e6) (w 0xc3207ac00d05be 0x1cc09f40f7801a 0x4560068249035e 0x21d208bc00d13ed)))) (q (q (q (w 0x4ee07b81198af2 0x9ea0a3c2071099 0x4a40ba415b801a 0x4a6006815b0172) (w 0x104c045894f020d 0x24ac3ca8129056e 0x6741778c97141a 0x1c443484cb0506)) (q (w 0x160c431857f10ee 0x194c006813b0232 0x2b7460d80de8253 0x1a7438182590092) (w 0x189449988c3142a 0x12630d86210c46 0x15e408c8129028d 0x924004881c81bf))) (q (q (w 0x98c10f82d701b6 0xa5c1d2814f08a6 0x340af8647101a 0x46457488628233) (w 0x213208cc00d02be 0x20fc08c8129990a 0xea208cc87501be 0x17445ae81b505ae)) (q (w 0x1044006852908a6 0x21dc43a80df094e 0x117462a41478232 0x46443b8147109a) (w 0x1674347411990ea 0x28bc32a8c7f1a6e 0x18946348b1d021e 0x27d456187030d3e))))) (q (q (q (q (w 0x21a423d87470fd2 0x2ee4242414780e2 0x21dc2c0880d02cb 0x14a407a8795028e) (w 0x46443a80df107e 0x16b207ac8750252 0x271c2bb88650c8e 0x37c017857b101e)) (q (w 0x176c025411981ea 0x12e006836f08da 0x301426c82751309 0x12c07a4129801a) (w 0xb5c53341698232 0xdc42b2416f801a 0x1845d5876b0756 0x201a030c0711772))) (q (q (w 0x18623d80610536 0x1844238bb91005 0x176c282857b02de 0x5a409485770a52) (w 0x46407a80df005e 0x15ec509886680c3 0x1842bb804b0aea 0x37c07a802f0232)) (q (w 0x1864d2819a8097 0xfa06fc89d0515 0x45400b832900ea 0x26940a980230336) (w 0x114c0af80e115a2 0x36c13e4023801a 0x3d629c88d6807f 0x2d2c41e826f0cb1)))) (q (q (q (w 0x1a7c45288c30d0e 0x1aec35986b10876 0x256c089881708ee 0xedc5508b4d004e) (w 0x3bc01187790e9a 0xbbc2df886907aa 0x160c4318595025e 0x9e00687950096)) (q (w 0x9c08680230e99 0x8e3ca85bf0b06 0x24d45a5883d1a89 0x230c34e870304de) (w 0x186c3118625114a 0xbbc43480230c3a 0x160c4318595025e 0x350c0f640238096))) (q (q (w 0x1c0c1378935060a 0x188c31288c30d3a 0x9e2ca812f0c36 0xbbc2f1899d0045) (w 0x12c2ca85bf0b42 0x94c09f4023909a 0x456006805b0e9a 0x16ba011c02309a9)) (q (w 0x12c270851d11ae 0x14e434b88a5094e 0xbbc09a83050d1e 0x57c22988690b2a) (w 0x27bc3ca804b059a 0x20fc2c188630046 0x8e41f84d5001a 0x24344be8427080d))))))) (q (q (q (q (q (q (w 0xd1c38182ed1a86 0x70c086861b0c4a 0x21a43ca80e11262 0x2f3c18383f50822) (w 0x3442680f309b6 0x4b4203890c8233 0x6540d18115021a 0x2f3c18388690dc6)) (q (w 0x10fc19b80f309b6 0x15f443183370232 0x8c02582af10ee 0x3401f413f909a) (w 0xadc3f981c2807f 0x1a5430d8305021a 0x3cc177834702aa 0x21da0b4c00d01c2))) (q (q (w 0x66a0b4c1690192 0x1cec61c812116c6 0xd14093854b089e 0xb9c17788770bb2) (w 0x2c4c0a6416f801a 0x12c19b80f302d2 0x57c26f816f0046 0x5a6006813f08a6)) (q (w 0xb343ca80e104fd 0x340798af1056e 0x5a443183810a3a 0x12c22984df02de) (w 0x3409f802302be 0x2b7c4c582768047 0x43400e81090caa 0xd1c0a6861b0596)))) (q (q (q (w 0x7619b80f3060e 0x2e0a09fc37306fd 0x19e447681cb1a86 0x41c322864d113a) (w 0x212c0138a0d021e 0x341778071033a 0x12c2658403020f 0x8c4f7884d10d2)) (q (w 0x5a63ca84d5001a 0x111c20b840d1341 0x28f45018b850736 0x67416682ef0a1e) (w 0x1c4434816f8b2a 0x8c02584cb09aa 0x20fc201883f02d2 0x186c29b8de282d3))) (q (q (w 0xbbc079810d09f6 0x13f4038804b0b2a 0x8c0b48bb910c6 0x5a45dc8863145a) (w 0x8341d340238046 0x6cc14b81d303ae 0x98c40e8453001a 0x57c14b83a5007e)) (q (w 0x5a60068023101a 0x5c641f80230ca5 0xae4053824b0121 0x3842738a5700ae) (w 0x14dc3ca80e902a6 0x1e6c0a3889303ea 0x129c1fa85bf08f6 0x161443183370096))))) (q (q (q (q (w 0x1c40b88023101a 0x21ca02bc00d02d2 0x15e02b88770046 0x55422f872d0135) (w 0x1cb46f24091801a 0x20c15c841b0122 0x203407084e708be 0x3402b884d0046)) (q (w 0x26e090873a8123 0xa612280290d41 0x55c0a5820b0135 0x111c69f409b8836) (w 0x120423f86c9114a 0x4344498a4d0c3a 0xae404d819a814f 0x113c5fa80768137))) (q (q (w 0x85c0478095015a 0x62c128827f005a 0x20340418b6d0136 0x340ab83c70046) (w 0x4c418b8c28805b 0x1adc2f88d1106fa 0xbac5bc88991266 0x1464299861b0c42)) (q (w 0xb405c810f11a2 0x29c07480ed01e2 0x1e5416680290ef2 0x12c1ea84cb0122) (w 0xcdc0b4807110d2 0x20342c2886302e2 0x37c402b884d0046 0x143a011c023101a)))) (q (q (q (w 0xb62ca81070a26 0x39a02bc5790045 0x138407089e50aaa 0xdbc13c859304fa) (w 0x12c2d0815f08da 0x1de00680230aee 0xb441a845f12f9 0x210c038816f0f12)) (q (w 0x20ec02584cb0aea 0x3401185771072 0x20e02b880100ee 0x2b3c5448a8511a1) (w 0x22744768ae11a86 0x1a3c18286950d3a 0x15d4421859505de 0x8c236804b1076))) (q (q (w 0xf9c15b800d02be 0x20040af846d06de 0x8c041840b106a 0x2422048c00d00ae) (w 0x102c41a8091005a 0x15c40088390106 0x8c2bb804b0996 0xe3c6e3814c80af)) (q (w 0x22041c0f305de 0x340fc82d50492 0x94c4ee82e28123 0x1e644f280e7047a) (w 0x16842ba88510122 0x102c1f385770096 0x57c01f801700ee 0x8c236836f139a)))))) (q (q (q (q (q (w 0x15dc041809b801a 0xf9c20582b700ae 0x11b41b7807702be 0x1e0a041c00d0046) (w 0xcdc23d80670122 0x20c40388030136 0xf9c4e6840b002e 0x11b41b78077007e)) (q (w 0x15dc02b804b02be 0x211a01fc00d0046 0x16242bb8bb9001e 0x15c0258023007e) (w 0x9041bd407785de 0x28ec28d83070736 0x2ee45638071026a 0x15c2d080f300ee))) (q (q (w 0x12c2ca803f0aee 0x8a03bc02305de 0x15c03b803f1806 0x1a3c0b58d3680ef) (w 0x1a1c1ae8d2f0c92 0xf4409688930a76 0x1c423d879b025e 0x1daa041c595066e)) (q (w 0xf43c181570052 0x20c40185e1001e 0x15dc403880907aa 0x15c02584cb19ae) (w 0xa60118077007e 0x4e23d80130105 0x8e014857b0045 0xa603782451105)))) (q (q (q (w 0xc1434a856b1205 0x2d8a01fc2cd133a 0x2d24679404b801a 0x72c1558b6f033a) (w 0x5844bc830516f2 0x1efa02bc73105de 0x11dc09f406f85be 0x1de5a484af096a)) (q (w 0x21d2048cae30a61 0x20bc21b809b93d6 0x34229815f0046 0x22944e584e0814f) (w 0x3941da8928815b 0x25e45858c171606 0x1a5c33d86f90eb6 0x2b5c56d847d015a))) (q (q (w 0x28f417782bd0596 0x20bc006859502be 0x29c22988690046 0x340a981e481cf) (w 0x54c09e82a481d3 0x11cc594877901d2 0x20bc58584af0756 0x39c43b80a70046)) (q (w 0x27441ed40e7801a 0x1be447480ad0ad2 0x29c229815f01ce 0x26c0068023105e) (w 0x26e006815f08a6 0x109c21b806f10e9 0x1be0068023105e 0x1d543b180770b4d))))) (q (q (q (q (w 0x28f41658a870e06 0x2f445e040778b2a 0x229451283bd1622 0x1be43d3869f0c4a) (w 0x13dc05440a78e06 0x5a027c153009e 0x54c09e804f15f6 0x2ca43bc823301d2)) (q (w 0x2c2c25783ab08e6 0x132c03b8877014e 0x1bc4348023105e 0x34406809b192e) (w 0x230c34e8056809f 0x2e0c30d8623113a 0x12bc15a8a6b0122 0x1edc3c08ace80af))) (q (q (w 0x28941de8b790ce2 0x230c35a897915c2 0x1e9c34f86830c4a 0x15c38186f70df6) (w 0x20fc2bf887705de 0x20bc037804f096e 0x203404d88690046 0x274c1ef8c24809f)) (q (w 0xaec4bc8b030caa 0x1a7434087610592 0x21a411a81c50826 0x15e011882f0872) (w 0x12dc037c57f107d 0x140a04dc023105e 0xbb410080eb1376 0xc1453a8109021e)))) (q (q (q (w 0x138c48f86970c3a 0x15c43b809b059a 0x1e546f58023105e 0x2034011882f009e) (w 0x8c3d88830809f 0x3416a827880af 0x12dc2bc802e814f 0x58202bc04f00ae)) (q (w 0x2efc03b8389118a 0xab42b94077886e 0x33c16584eb05e2 0x7a456b8c77017e) (w 0x165423d82d1152a 0xa4a054c00d0796 0x33e282815f08da 0x1da2073c00d0046))) (q (q (w 0x132c01080e7005a 0x1dc3b4402d8046 0x15c265802d01ce 0x33c027402d809e) (w 0x9a03bc00d0046 0x2ebc51c84071a6e 0x2fc065801301f2 0x634030402780fa)) (q (w 0x1dac0a980811736 0x5c2fd80290756 0x9c020833b033e 0x2e45418ad10096) (w 0x1414009807d1002 0x201c03885a107a6 0x8c3ff804f0aee 0x1dc66b800d1012)))))))) (q (q (q (q (q (w 0x4e0278057005a 0x17b44768a6b0121 0xba013c6990d3a 0x3416d4029896e) (w 0x1060068278805b 0x622027c00d04f9 0x3413f4057801a 0x1de006828080c3)) (q (w 0x36a03ec00d01c1 0x340714081801a 0x33e00680d48123 0x5e206ac00d05a5) (w 0x3416b40db801a 0x38e006817a81c3 0x7e2074c00d05bd 0x344ed40eb801a))) (q (q (w 0x41e006894281f3 0x2b42090c00d043d 0x3440d412d801a 0x4c6006881e825f) (w 0xda09ec00d15a5 0x340034037801a 0x4fe0068b4c800f 0x89a01ac00d0069)) (q (w 0x343e24147801a 0x2de00680b68297 0x5fa0b0c00d1631 0x345934169801a) (w 0x5be00682a282d7 0xdd20b8c00d057d 0x344f74175801a 0x5e6006890e82ef)))) (q (q (q (w 0x1f920bdc00d0541 0x34495417d801a 0x35e00680d682ff 0x3720c4c00d0531) (w 0x344d240dd801a 0x636006846c8317 0x60a0afc00d02bd 0x3414b4183801a)) (q (w 0x60600681808327 0x53a0ccc00d08c1 0x3416e414f801a 0x260068008834f) (w 0x920d7c00d053d 0x342724025801a 0x19ec4528b10801b 0x37a0dac1cb16f2))) (q (q (w 0x72c18140df833a 0x171c3b1869f0d06 0x14e4343835d0c92 0x10bc177819d0a76) (w 0x15e442641b78882 0x65448041b98026 0x21441d482ef03a6 0x57c0c68575014e)) (q (w 0x211c2828023104a 0x8b43c58bb90aee 0x4c4128577108e 0x21340dc88350046) (w 0x3dc41840a78026 0x229441e40f78046 0x171c123875b0373 0x198432483ef0606))))) (q (q (q (q (w 0x14e4335868706ba 0x6ee2ca82ef0a76 0x149405886270e45 0xaf46b082f3037f) (w 0x38c2f741cb914a 0x2a8431b831b00fe 0x86c32a8b2d0c12 0x2b8414381cb0cb2)) (q (w 0x86a03fc1a305de 0x1fc146810b04ba 0xbbc2658195022a 0x25ec011882f10d2) (w 0x1a0c31288a5107a 0x2b143b1875b0ec2 0x4c220842f0376 0x20bc09188690b2a))) (q (q (w 0xfd409d82ef0046 0x1654056407f8af2 0x1d246bb8c2e815b 0x147436686a50772) (w 0x33d424185f30f9e 0xd54188831b0626 0x13bc276811506a6 0x21a40098195034a)) (q (w 0xa9a071c023105e 0x169c32c83610d5a 0x2d1c030410b907a 0x1d3c47a88cb0172) (w 0x251c077825d0216 0x2b1429c80e30522 0x4c2658a6904de 0x1acc30e88690b2a)))) (q (q (q (w 0x20bc056867b15c2 0x4ec2bc802307ea 0x1d6c177815f08a6 0x114c09d807f015a) (w 0x344056407f82be 0x1fc34a86971186 0x8c41782ef0026 0x57c229813b10d2)) (q (w 0x1e5203fc57907ea 0x20bc03f80ad97be 0x1fe09d85790046 0x358414681bf0cb9) (w 0x1352068c25d057a 0x15e4201857900fe 0x10c422188ae80ff 0x974465824109e6))) (q (q (w 0x251c19a81c90ade 0x24cc06f8a1501de 0x188450688e9113a 0x26ec038861d0c36) (w 0x21d40b387951bd6 0x8c0ce882f10d2 0x5a06fc2ef0af2 0x37c20140dd81ba)) (w 0xdf8af2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,463926292795531286),(3,125358822826131),(4,70124560555203011552534568),(5,14631420108),(6,990895282853224581),(7,136904298897565),(8,1139534415615107215),(9,15369420897),(10,9335065933273747882199),(11,9798992004),(13,16979255381),(14,20771337624599242919884136339044794374),(15,8449401510561984847912),(16,14227914836),(17,1876181),(18,1315075283132653589),(19,97020982974503606016393271),(20,136903559970901),(21,963825851366547497),(22,12684992669),(23,136903559970902),(24,4686022490507453284431),(26,125350835830825),(27,8412706206640183181469),(28,1153058408905744529),(29,1044961021859758229),(30,1153058408905744544),(31,4612122901679794602013),(32,12617973924),(33,841883855432555732500457570324),(34,139649050722388),(35,138555177050236),(36,695760689384330146686714486792),(37,15571132589),(38,15534000700569933914141),(39,12349374612),(40,14362312790),(41,32988100460561),(42,16980295766),(43,101166680875141),(44,21103969139626272919885149391475294252),(48,12617810068),(49,1477228511097069575),(50,628943664443651306876809043984),(51,4612122919274128392221),(52,20771337609744868921526405522405031965),(55,17114792022),(57,79723788034088),(58,79723788017704),(59,103366442385556),(60,75262421492553099585970230),(62,14295474325),(63,1031442524382093352),(64,14295408787),(65,38388006936221095545200681),(67,1139534415548571805),(68,123153758814294),(69,175930383761463),(70,1216014784571498502),(72,14295408773),(75,1139534415682789589),(77,140204377415804),(79,15101280465),(83,125909115256887),(84,2576175536713918174876630220709942),(86,9150287691929185067063),(87,136904499511396),(88,1270064574820999191),(89,138554371768461),(90,14943448036599673921565),(91,117108324352147),(93,1139547060267884758),(94,139103053717710),(96,1148554809278374045),(98,15053106172381042024526),(100,140202833780893),(102,115457101795687592563761191),(103,10182981046450943836164),(104,38368655543494829065343039507368861115884773933084),(105,1873567272363999294),(106,11658900734477227884572),(107,10537312403),(108,53332622753809),(109,1315075283132653572),(110,86321663197318),(111,69219305176114436745125929),(112,16980091067),(114,7748194942241065057763209997778960),(115,16711983144),(116,16980091037),(117,12685000861),(122,21104030009140724997186816170535862301),(123,125902403567656),(124,12349448340),(125,7139715221655244075063428852072476),(126,75320707743764),(127,100615448576132),(129,572013784035090494),(131,1135012121807126676),(136,21104029996759813225657014609173094408),(137,180326417072145),(139,139102718173341),(140,5030592243223126087851158247112732),(143,9298010288047657279635),(144,16980091054),(146,1441203012210237461),(147,140202833731774),(148,139104932864213),(149,9445746397716004708497),(150,14429692051),(151,881516073602662488785765965892),(152,126037453499314669202612292),(153,5030594717594445920247897218326673),(154,572024230267813943),(156,130567899642501477490130950),(158,17114833069),(159,3099179117818564100100),(162,314474552821451150514035548201),(163,117110337814685),(165,12617973893),(166,3210048754888265359382),(167,125906430623784),(173,12617973908),(174,77078171598925146136748177),(175,15369281576),(176,140754468642973),(177,8301741978034784763944),(178,1148554250260242473),(180,89471284000404110582022148),(181,16980385949),(182,1333121018059104264),(183,140204712902876),(184,140199410892957),(186,140754468700334),(187,123709488275613),(188,117110606332051),(189,139102516707485),(190,15504023725),(191,139102516609181),(192,11611185192),(193,11074052136),(194,2287643989510923296790),(195,74961702841850857367634065),(196,16711622839),(197,102815344337044),(198,16711622696),(199,63140905975320217622819765365561065500),(200,1026915284114505769),(201,12416639016),(204,9408870925616228466728),(205,12483674284),(211,139100503253032),(212,43985028694024),(213,732949363068065805943653335046),(214,100617059360808),(215,15369535528),(216,127005338427432),(217,100616522227752),(218,1000293334585574324312203403302),(219,172884213834880819176954389057982171635753),(220,15386025778082189131821),(224,136903559659574),(225,1117012564891729929),(226,129661980104098591719792660),(227,22542404452369),(230,1117016417478754461),(231,9150566931600166232104),(232,6789194543930004275240),(234,871612556682229075378531115037),(236,172881056715544448626274825733326475026452),(237,1531277205459083332),(239,1788082987385110532),(241,4612235513112969232461),(247,8301741978034516303912),(249,119688342114800850189107244),(251,1139536065151549495),(258,981871040161447976),(263,77380550686333686760734924),(266,4685968447310246895654),(274,463926292795531319),(278,47834460512285),(284,1153045214564819101),(292,11879702568),(295,11879686184),(297,11879456808),(304,1531279404482338836),(306,136903559790678),(307,16712015912),(309,8376949640860961376775875315990590),(311,1720444885033345071),(313,1026938368556703785),(322,3800421137434477232135),(333,572008835561480233),(338,1116972981668618280),(340,8486511197877111808041),(343,572025878663061559),(344,886403153092134329877170602060),(348,12819292332),(352,14648255077280829718532),(370,8043753310768690602117),(377,15385156547615750807578),(383,572010485164728375),(387,68723436609558),(402,9298194941127789568041),(403,1585320401457307733),(405,116561924366468),(406,125358017388676),(407,1878068120661958733),(409,20771337619647482799726182526844477462),(419,15237402456538739040278),(421,34087612104721),(422,9150575969585611939934),(424,119860593524838),(428,7674683292164526555269),(430,1837526928123871308),(434,4686022490508392587311),(436,4095636601008770613294),(443,17114325164),(449,77380550659309886483300463),(451,1873554075673985065),(453,55011880739633654970171446),(455,4685909891718863839254),(457,53332153065480),(459,309517049787042102961060036652),(463,140754602811564),(468,12483698728),(484,119696643221691613122756637),(486,563017030408970281),(488,563003285842878534),(489,9298113876332685008950),(496,572004987136761911),(503,122113314269310600025178129),(505,210564999929897),(508,391859900516737053),(510,1540300897656692758),(513,16644759654),(524,38085775467805539186163720),(526,1603350193599430733),(528,140204712829133),(549,1445725305884565583),(551,1117016417478811854),(552,140202765713494),(553,15638241320),(561,15638257704),(568,15385147566807593812028),(578,17114792038),(579,4685968444013859799102),(581,1148541614735728785),(586,876646),(587,14314894102872073764880),(603,8322211925),(615,563005485268770893),(617,1603336999258103813),(618,16644759678),(620,1139547610023633080),(632,126452293746742),(634,3800484181234002763814),(640,436900847075950640),(641,1807988108998335414281),(646,1117020816129425449),(647,4686022494356817502249),(659,1639378441399271468),(671,1648378493358686254),(673,6652892820490043638813919140708358),(677,140754602934447),(719,14610384314611744284750),(729,129757876101284),(736,123315119551120691188842572),(739,7748194943147759593633510526124094),(740,945824577910272770929064509484),(743,255045270354460631542750691368),(755,3800421139085556785172),(758,3449113),(760,222652312633348),(761,224851335888900),(762,633901771608636008054615343112),(766,1751958533056086060),(767,139104865665236),(770,1044962114592628775),(775,3318031),(776,3481873),(777,2695441),(785,3514649),(786,3547417),(790,3350811),(797,3350821),(799,3252519),(800,15033172022),(803,572013784035156023),(804,1842040974185308206),(808,1373656166504710220),(809,16644759606),(810,1783483730447679532),(812,1819512527466643500),(813,1842030525603495980),(819,1396146124343336982),(820,1751958535203831884),(824,218254266122244),(830,3137847),(833,3547447),(834,1806001730732277836),(835,1824016129241759820),(839,572024229194088508),(847,3547457),(848,1441220602986995729),(858,3449161),(859,3481929),(864,1783483732595425356),(868,32040076400018327283007504),(872,8153915791976446951432),(873,1035913683047981077),(877,4685936919365754150934),(879,3449175),(881,463918595073040422),(885,140202833838225),(895,175925887311889),(902,1878069770868924493),(903,4686022485557973049373),(909,3449191),(910,3481959),(919,1603340847884836949),(927,572025878461734967),(931,6308945927),(934,16644177929),(939,3137877),(940,940940827135494306750597283869),(950,136904499298358),(966,1724912745834659862),(971,15101288605),(973,4686036005155699957847),(977,14647975850252555231250),(979,194069977014277),(988,1139538264174731440),(990,572017632124321840),(993,4686035991410394767380),(997,1711436586065436741),(1012,119995037618713352267440157),(1016,564567156693232331873968038020),(1021,8486529149602854527017),(1033,414377899525832712),(1035,436899746759081992),(1046,1153061707439792191),(1054,14020966716627682312237),(1072,1531279404348096532),(1077,14020088513050138288205),(1079,16644497510),(1086,3210116313280856645670),(1091,138552828133500),(1092,1720444885033271358),(1095,3416421),(1100,3383639),(1102,3383607),(1106,3416445),(1110,153937466810388),(1111,38387490413869084560539692),(1112,1265563178176782358),(1114,4058747622509366665298),(1115,1860056471401062422),(1116,12655038443398636167190),(1120,3394592769463074234388),(1121,3383679),(1138,262470492369558265114888036373),(1139,15385147562958229315620),(1140,3416405),(1141,3726634162789846163476),(1142,3514721),(1149,1720444885033271343),(1155,139654687866966),(1156,16711139414),(1158,32039854985043497118449708),(1160,56630687752199),(1161,314468810091802611546893508612),(1162,1603336996103946245),(1169,314474552821487180410968842286),(1176,986407079945412756),(1177,3383655),(1178,1720444883154198590),(1184,1139534415682830481),(1187,1396185707164614694),(1190,572025878327312444),(1191,2629929),(1201,115465033918169381509677135),(1204,3449129),(1209,3984960646214528458837),(1211,139102919516317),(1212,175930383720496),(1217,4686022487209388245054),(1219,3121495),(1220,3514711),(1227,436900847075967036),(1228,76170812710020873307480119),(1230,563017030140674077),(1232,563017030878871612),(1235,1837528577726980174),(1238,1531279404817883218),(1239,1153045214363517085),(1245,18790817812),(1247,180324605132841),(1250,1026920776303419446),(1251,138555176222816),(1252,855785096552431751),(1255,314468810091793610395288412189),(1257,218256749289476),(1260,8781663611061588770958),(1273,1819512527667970077),(1274,51682885214227),(1278,572010484828921904),(1281,572008833749540902),(1286,279253416017051656),(1287,172884213834880819176954398069029784354845),(1288,1265558230038773780),(1290,3481897),(1291,114861382656092462492909644),(1293,8117526762517664342163),(1294,2576128491667288936079659561762860),(1296,414377900465373204),(1297,175930249560093),(1303,1824111782659244038),(1307,1139528367697477686),(1308,18790817814),(1310,572025878327296055),(1316,963856090553565245),(1324,117110270566547),(1326,9335174028461703037104),(1329,1139536064413335652),(1330,224868919058487),(1332,1720444885033271351),(1343,162730942472230),(1347,1072094462028075529259763204137),(1348,26642366473),(1349,197369115754501),(1350,14094753694022032089135),(1351,2810153),(1353,3984951637364395507720),(1354,4686035998008136097852),(1355,13208364209366676987945),(1356,572017632325853239),(1357,314474552821514207506895192119),(1358,136904230830134),(1360,18790645777),(1361,436899197472710678),(1363,1035945576267300947),(1364,9150593987837110689940),(1367,15201558319748880769046),(1371,153937466695687),(1375,1711437685778513980),(1376,8781650092566125265041),(1378,1720444885033402430),(1386,1585320400853245969),(1389,572010485097603134),(1392,170428463505427),(1398,1531292599561445461),(1399,8302034751047588880529),(1401,4685909895568832315421),(1404,436900845464985608),(1407,222653050953734),(1408,1909596069181636702),(1409,14094708658021262041135),(1410,1477236208819634217),(1411,3137817),(1412,13023973324872827199510),(1418,1720444884831576111),(1422,175930383654953),(1424,999917878961037335),(1425,1639378441399271473),(1426,1026939476591673476),(1432,633902378285713624794977173661),(1433,153937332477957),(1441,107606942186589563183054925),(1445,175930384293947),(1449,34087612088337),(1450,13209345994085242626116),(1453,1333121018260430853),(1458,2924897),(1460,13208332683068834242601),(1461,14093884496543492988990),(1462,7674764365205163180177),(1463,1720444884026351671),(1473,14942434715138039472204),(1474,279249567927812104),(1485,936844940499099788),(1495,222656809050118),(1500,56630687752233),(1506,210561845985288),(1511,563003285842878486),(1515,120960776315013),(1517,436895897662758934),(1518,4686035991408918585373),(1520,436896997912526856),(1521,38386973823958131698753565),(1529,436899745953357832),(1536,9371981886633818906665),(1539,1143983580423577641),(1542,17047150718),(1543,175926021529617),(1547,1720444884832075831),(1549,193520556679197),(1554,1396185707164614678),(1556,1477237308465381417),(1557,175925551816745),(1559,18790662161),(1566,1400686560898859058),(1567,15053020599040051159118),(1570,21104030004188964766253810777286197294),(1573,188567720722440),(1574,7563957791726800871560),(1575,1477288986585784361),(1577,307041169708493863709275947036),(1588,175924880678941),(1599,3910984488494408310790),(1601,563017030140936221),(1606,828762948495523990),(1608,3800484193329906098217),(1611,136351858475049),(1615,188023401275411),(1617,423386199433068564),(1622,1612349146651205719),(1625,1540287703248683030),(1630,314468810017979606455237853228),(1632,193520556818509),(1633,16710942774),(1642,138555176222774),(1643,136901412503606),(1652,1477234009930588228),(1672,1540300898462031959),(1680,1585447395251560456),(1684,180325276221481),(1687,224855966539780),(1691,1819524075560099884),(1697,193522435891277),(1701,7220844858558730357709732093394993),(1705,123625283092460846325055492),(1708,1711436586065633325),(1709,12544240884268099321933),(1729,125352782102582),(1733,1878056576125411410),(1748,1603338098971279396),(1756,886453927976558133305177079814),(1764,224855832305670),(1767,262470492369558265114417881106),(1768,2535563671855522725969493179424789),(1778,136351724003460),(1781,136349911523349),(1784,16644497534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x15e406f809b10ed 0x2a1c5d781388137 0x283412081b501de 0x6dc03882ef170a) (w 0x67406fc50f0a72 0x21a42ca83f50026 0x1fc04d8023105e 0x2a1a03fc0a70af2)) (q (w 0x1d8c3ad869f0372 0x11042ca82ef0b8e 0x1fc201409b885e 0x1fe2bc84d50af2) (w 0x6c07b8bb90041 0x6e011888700aa 0xcbc41e80d11979 0x68c34a87490d06))) (q (q (w 0xd1c37286dd0dbe 0xbbc19b8cb310fa 0x8b41e580f30b2a 0x7a068c73f08fe) (w 0xea40cd80330362 0xec295818b0656 0x218c0be85b3035e 0x21a441f80ad01a2)) (q (w 0x57c22980e7105e 0x1fc00d80230996 0x7342a28ac0803f 0x11cc1e38aef030e) (w 0x1cfc19888630ef2 0x5140798bb90696 0x21a441f840f015a 0x208a019c2ef105e)))) (q (q (q (w 0x20ec06f40ad9772 0x2b40ce85950026 0x34a009cbb90046 0x27641ae8537065e) (w 0xd4446080951b92 0x4ac11c89af084e 0x1dd4239847f078e 0xce41a5873f0f1e)) (q (w 0x3cc1f083f90662 0x125441c8021028a 0xcc2bb85e10026 0x8c1778595003e) (w 0x4e053807f0036 0x66200dc54b02e1 0x30bc3bc82530916 0x1e5465986e50c4a))) (q (q (w 0xf2c2be822d10c6 0x20bc41f887701e6 0x2cc200fc02301ce 0x17641738127039a) (w 0x20fc0b28876812b 0x1264025801a81a7 0x2ee401083f90f1e 0x14142f089091802)) (q (w 0x4c00f80d30aee 0x4e053802300fe 0x203200dc07503dd 0x5a200fc0130af2) (w 0x12e31d85f3033e 0x1ca41ae842f142d 0x32c05f804a80eb 0x34bc6258c9e8097))))) (q (q (q (q (w 0x261c688407f8be6 0xc4c03f835d00ea 0xc414285e70636 0x1fe03883cb0b2a) (w 0x29e19787cb070d 0xf2c0258a8f1aa5 0x1d2025c0bf0196 0x373c6144075814e)) (q (w 0x226435a83ff1a22 0x12c03a87490e9e 0xcdc038807f017e 0x16541e588090062) (w 0x20340738577100e 0x7c51b8801101e 0x4c01187ff0996 0x29e2ba880c803f))) (q (q (w 0x4e009801f1022 0xbcc31680b11849 0x24341ae825d057a 0x2c64e38874803f) (w 0x34e44380290bfd 0x4a06fc265107d 0x114c01d40e38b0e 0x64c0a7815f0046)) (q (w 0x10c25a403b8026 0x10e30d86cf0dee 0x20fa073cdc91375 0x38e009857b01c6) (w 0x20ba07bc7c30f29 0x37ac07b40238046 0x2adc688854281ef 0x1d3c31288990d6a)))) (q (q (q (w 0x12c03a87550e92 0x1c419b807f017e 0xf2c018803b0996 0x161443184b70b2a) (w 0x8c07188690026 0x4c2bd80131be2 0x52408d82048027 0x54c080808f00e6)) (q (w 0x1b418a88168047 0x260c1238b83076e 0x17f432c80c50cbe 0x165408183650cb6) (w 0xc145a581ff0806 0xbbc42c886912f2 0x2454067403b8026 0x8a40878947004a))) (q (q (w 0x7c30a86351512 0x350c34286690d82 0x24d45628b6b1ab2 0x22942f688ed15c2) (w 0x1a7444e88c3111e 0xec34a86970d32 0xbbc42c899d10d2 0x4fa01dc0130b2a)) (q (w 0xdb4087832d0032 0x1aec62980ef0c4a 0x11dc23e88170352 0x1de41a683b70226) (w 0xdc0e1831102a6 0x48c235897702f6 0x66009887510d2 0x28bc086800113a5)))))) (q (q (q (q (q (w 0x2c0c4f985030caa 0x7fc341862515c2 0xbbc18282bb12f2 0x71401284d08003) (w 0x2c5458185670d02 0x18e439389f30a4e 0x1c0c38a80b51836 0xc144bc81ff0002)) (q (w 0x244c333400185de 0x30c09289f3095e 0x23b40e280b51836 0x43b187610d06) (w 0x216443480190f2a 0xc1415b89790076 0x62000c01305de 0xf2200cc87501d2))) (q (q (w 0x71460d80c303be 0x643ca402591da 0x22742f68ae1004a 0x434a86990d3a) (w 0x203443482ef0076 0x20fc4178013006a 0x52c00b4001909a 0x24400b401982f2)) (q (w 0x60c02740378102 0x2025c0910077 0x48400c40018b0e 0xae414a81ad0366) (w 0x20fa00cc193034e 0x2b8401240018002 0x1a6434e889d0bda 0x1c342e340258d2a)))) (q (q (q (w 0x232039c8e915da 0x17605280a100ba 0x12bc37c85691b15 0x27408640759306) (w 0x1a5430d84b30612 0x1fe17788b71612 0x1de2040c31915f1 0x70c040808d839e)) (q (w 0x4c42c812d12ee 0x2dbc397853e8103 0x35444788c303c2 0x2c8c0ff861d0c36) (w 0x1cc4184830514ca 0x9c61f86910e4e 0x21d4040847d1706 0x21644348437086a))) (q (q (w 0x206009812305de 0x24345328b071629 0x16542678b4b06ba 0x9c182830903fe) (w 0x2fcc046402785de 0x9c43a89770386 0x20403a847d025a 0x20341778adb10d2)) (q (w 0x213400988590632 0x17c43d38ad4804f 0x10e415d89f3121a 0x2bcc0ec8be280eb) (w 0xc7c5ed408185de 0xaec03a890d01de 0x23b40ea40758592 0x1a6434e88e90bda))))) (q (q (q (q (w 0x1d424b408d8d2e 0x2341848b030bfa 0x2b8404082bb0592 0x11f4021889d1186) (w 0x1e546f5843915e6 0xbbc01a8adb004e 0x20344348859109a 0x20fc2c380130002)) (q (w 0x2440c180768003 0x372013c179002e 0x2d946a1404381ae 0x15e40004075883a) (w 0x148444e801e80ef 0xc144d086950d2e 0x1d41b2835d0c92 0x1a3c15b815a8103))) (q (q (w 0xbbc0178595031a 0x11dc23e8080811b 0x20ec091807d011a 0x37c263802f0b2a) (w 0x20600982ef106e 0xbbc0408a9b1045 0x441b802f1076 0x403b81c10026)) (q (w 0x1a7c04581c08103 0x292421f8abf0eaa 0x20403b802f0f12 0x230c039402f8002) (w 0x35645aa801e80e7 0x1a0c45286b50e36 0x171c3b1875b0eba 0xc64263842f0882)))) (q (q (q (w 0x2062ca836505de 0x3940ef80cb1541 0x18743ad897915c2 0x4c432a86970cf6) (w 0x28f415b82bd0596 0x20417783190b2a 0x42bc88348103 0x1f45924001805e)) (q (w 0x280c28f8a0e805f 0xb344d08a3d042a 0x22e0ce82ef0b2a 0x403b80351069) (w 0xe5432840018026 0x12cc1238cc107fa 0x7fc1118b091172 0x2a64177838f00fe))) (q (q (w 0x3cc23d886913fa 0x6b464640778002 0x6cc4e4407f8326 0x642ff408d8326) (w 0x12c6f2800107ea 0x41fa85ff0326 0x23e03b8875101a 0xadc54a84271551)) (q (w 0x41fa807d02b6 0x2a443740918326 0x1e54048882f086e 0x1654434880d1906) (w 0x423d8077011e 0x217c0128aae80ef 0xbfc17788b70f1e 0x3cc2bb847b0c8e))))))) (q (q (q (q (q (q (w 0x44cc817f0002 0x9603b818d0aee 0xa401286470041 0x9600083f500ee) (w 0x22d438e85691601 0x94c52e8537195a 0x173c06c83ab0ed6 0x330c40284c7066e)) (q (w 0x11ec1338cd50af6 0x1dc01280130002 0x23e2bd87fe804b 0xbe009804b005d) (w 0x24601282af0001 0x162c12483830f35 0x330c017814701f2 0x1f413385a1031a))) (q (q (w 0x15ec1c5402f8026 0x42ca847b005e 0xbe048802500ee 0x1ffc40383d30151) (w 0x2762bd85a11012 0x24401780010aee 0x1b02012c077004a 0x330425b80fb0f46)) (q (w 0xb244e78500805f 0x7ca03bc47b0482 0x2464cb84870576 0x28617882eb0ca9) (w 0x22bc32a823f0f79 0x10f44e7842d0576 0x1dc23d809108f6 0x2962ce870e8123)))) (q (q (q (w 0x17b44768935005d 0x1a6434e844b1186 0x29432a8b1d0d2a 0x28403b847b13ea) (w 0x21a423d87e900ee 0x1e542088116805f 0x41fa8875005e 0x425b882f004a)) (q (w 0x2861f988fa805f 0xaf432480c500b1 0x1c404181110726 0x21a442c83cd0142) (w 0x4c000859508f6 0x642017c02f004a 0x11ec14d405981f2 0x34dc04840a58002))) (q (q (w 0x1dc0248a2f0f46 0x1e0c038874713ea 0x15ec23d8809100e 0x33542bb85db02c2) (w 0xbc0128001014a 0x202404188068093 0x94000857b055e 0x126024802f0aee)) (q (w 0x842bd8bb90ffd 0x27203bc3f50052 0x1dc2bb8001055e 0x12401780250002) (w 0xbe0098858804b 0x186c0d18c7f1159 0xd1c371814d1222 0xbbc024c0f3066e))))) (q (q (q (q (w 0x1e2c2bb88471092 0x442685db02c2 0x213454e8025109e 0x3341484077804a) (w 0x3cc44e88c3068e 0x56a041c2ef0002 0xc1408482b70172 0x634177800101e6)) (q (w 0x211c041861b0d2a 0x1dc2ca80250aee 0x15dc42380011772 0x944268a9d004a) (w 0x2462238c4480ef 0x21241cb8d5b1979 0x209400083cb096e 0x4c012884500ee))) (q (q (w 0xf2c61e8c24813b 0x1dc41284b70b2a 0x296000802501e6 0x27413781a30f19) (w 0x1b3c41e80a504ba 0xbbc01886950e92 0x211c26380830e7e 0xf2c079884d0aee)) (q (w 0x209425b8595108a 0x4c000802500ee 0x2162000c0250c82 0x9600988370af2) (w 0x6240c68bb91009 0x298c2bb84d910a6 0x216c01283f5005e 0x1fa03bc0130002)))) (q (q (q (w 0x12c0a38a5901fe 0x63413385928107 0x17842058bb9013b 0x4c2bb88530002) (w 0x2940688826814b 0x21642bb885310aa 0x1db40098077004a 0x21a012c01310b2)) (q (w 0x8c00b407788ca 0x44055401b8036 0xf1c12981571282 0x124c2bc805b0e9a) (w 0x15b41c88d4a8023 0xc04430835706a6 0x23a444786b70d3a 0x188431182b70862))) (q (q (w 0x43c2fa88130c3a 0x20bc06383190022 0x124c03b80970f2a 0x129c05885df0af2) (w 0x8e2bc882e8023 0xc041c882450d91 0x10c42218353160a 0x204c35b869d056e)) (q (w 0xc6431086230bea 0x1e546f589bb00e2 0x2c8427a405b90d2 0x204c369819d141a) (w 0x5421380710632 0x8c02d85770812 0x440b58493012e 0x2c42ef802505de)))))) (q (q (q (q (q (w 0x194a008c001094e 0x15400880158af2 0x4600084a70162 0x66c005811d0281) (w 0x157c2a3854501d6 0x58c62680b3010a 0x56412983c708c6 0x9ac30d40238026)) (q (w 0x204c087842f0882 0x1561778001094e 0x167c2e383af1789 0x4253842f0882) (w 0x2c0c4bc405b85de 0x1d6c34b82bd0cb2 0xb2c06d88e70cf6 0x274c31c805b147a))) (q (q (w 0x1d3402a80cb175e 0x20bc18c88690ef2 0x124c00d405581de 0x1cc30d401b825a) (w 0x1de402a8c2f0c3a 0x129c0bb882f0036 0x6e17788690002 0x4d434780f510c5)) (q (w 0x1e541668583147a 0x165400084a70036 0xbbc008802510d2 0x1c5415b812e8037) (w 0x26c5438a3d0db2 0x165400084a7079a 0x325c434882f0632 0x22c43140558506)))) (q (q (q (w 0x1540bb85830f2a 0x21a400084a70036 0x542bc80250022 0x6e28f886a802b) (w 0x20ec253818d0101 0x2004012859506ca 0x208c01580010af6 0x440128123001e)) (q (w 0x400a883f01be 0x29245ee88228057 0x20042f0809d0816 0x1563c480010af6) (w 0x15400084a70115 0x94008802b0f12 0x15ec40080df1076 0x2032008c015107e))) (q (q (w 0x56009819303ee 0x28f44d080910d1d 0x443ca82cd060e 0x942ca82ef10d2) (w 0x63c20e89228057 0x11fc1a387490e16 0x48c39f86db066e 0x129c26383650056)) (q (w 0x4407988690002 0xf54012859505de 0x286c152802280ab 0x63c61782b70ef2) (w 0x21a425387490c36 0x55409183d510ea 0x8e000807d08be 0xd1c14886051589))))) (q (q (q (q (w 0x1e5202dc89d1186 0x16c34a80231446 0x118c39f848108fe 0xbbc079805510c6) (w 0xfd400a88750047 0x64c40680010022 0xa442778ac480ab 0x1ce44e88c3068e)) (q (w 0xc0c33283ef048d 0x35645a189230d0e 0x1a543a486cf0e16 0x94263836500e6) (w 0xf2c2ca82ef01e6 0x4439f847f0902 0x2b14546836880ef 0x1a5439f847f0902))) (q (q (w 0x118c02d87490036 0xbbc434807710c6 0x20bc0c9880d01e6 0x5443a859500aa) (w 0x94000801107ea 0x6846e482608103 0x1d6c3418291003e 0x6c1ae80810ec6)) (q (w 0x16c3a486cf1ab2 0x11fc03b886308c6 0x20bc116873f0902 0xbbc079886900aa) (w 0x5443a80250b2a 0x2034000801107ea 0x379400c40158326 0x17fc0fb880d0096)))) (q (q (q (w 0xfd400084a70162 0x168401140198026 0x7e00880150032 0xb340ad807d0f29) (w 0x47c05b4023856e 0x9c01b801701f2 0x3f40e840178096 0x41c0c0824f0172)) (q (w 0x6cc04682e70572 0x8c0418de5002e 0x168400f880d0096 0x5e00880150032) (w 0x7e58a867d0ccd 0x165418183ef048e 0x1994177801101e6 0x248c00f89788047))) (q (q (w 0x6c6ac86870046 0x118c02d86950e92 0x120423f807710c6 0x9407982ef0e7e) (w 0x5400c859510d2 0x6e0088017105e 0x7e046804302b5 0x3ac03f803b1bc9)) (q (w 0x7e046801f0086 0xae40c0802d0081 0x3dc00d880d003e 0x6400b882f0796) (w 0x64200ac011002a 0x50c00680610426 0x7da006c01300fa 0x8fc0c240178026)))))))) (q (q (q (q (q (q (q (w 0x1fc200cc2ef0056 0x7c40498b9b06b2 0xd2c3bc83c7028e 0x4c0aa845f00fa) (w 0x5c43a80190066 0xfd400082ef192e 0x4440680f3002a 0x4c02c804e802f)) (q (w 0xe541ce80a28033 0x111c1ae8cbd0b8a 0x229430885ab0866 0x1a5434b869b1186) (w 0x165403582450d42 0x1b0200dc65b059a 0x147c34c89a7009a 0x2534182848108fe))) (q (q (w 0x1654008868f1342 0xfc200fc2cd004a 0x1ad42c28863189e 0x303c5a986990172) (w 0x1ee42c2850c8047 0xf1c0ab824b16da 0x71a013c01302d6 0x34dc3388aff02e6)) (q (w 0x31a2015c2eb0caa 0xaa016c16d129e 0x9400889f50e8e 0x34a4309805c8057) (w 0x32f41d9831500f6 0x34dc307802b0902 0x91401182eb005a 0x8743ca80270ef2)))) (q (q (q (w 0x177c05d817502d6 0x4434801107ea 0x540388025002e 0x30bc55b813e8047) (w 0x1a644b485ed16b6 0x9e12286ff00a6 0x9c3bc83c70265 0x3415b80eb05f6)) (q (w 0xf543ca815508be 0x28546d481aa801b 0x18840b9831d111e 0x1d1c3d186710c3a) (w 0x9e31f807113ea 0x187408680ed0f45 0x32f428f831508e2 0xbc41758655004e))) (q (q (w 0xf3400682cd003e 0x1c401188750b2a 0x21a400a8011004a 0x3600b80010506) (w 0xcbc44489630b81 0x1a5c2f988991186 0x32c05f80f10d2a 0x9145a9834b0612)) (q (w 0x5e25b85950796 0x19545998ab70581 0x1d7415e86250dbe 0x284444868f0ec6) (w 0x432011c4b70b2a 0x284459940279162 0x3b45d785f10642 0x2eba015c3cb01e2))))) (q (q (q (q (w 0x9e0138ca300be 0x288430e8ab7175d 0x120465e8397065e 0xbac69b802b004e) (w 0x16541e683cb05e2 0x9e0128011096e 0x78c25e86c90da1 0x11fc20783c700e2)) (q (w 0x8c3bc84730902 0xf340aa8027002e 0x12dc1e5859501ee 0x54434800d105e) (w 0xfd40128001094e 0x7dc023400d8022 0x6341fa84a700f2 0x1ffa00ac0130af6))) (q (q (w 0x5e2bd8cc30006 0x23a43b08aed0b91 0xfec29086dd1312 0xcdc4b983cb03c6) (w 0x9439f8cc30ffe 0x8e2ca857b0022 0xd9420e89230609 0x131c03986950e16)) (q (w 0x8441580f305de 0x4401285950ffe 0x26b43ab8c16804f 0x130410784270a6e) (w 0x5543cb8239013e 0x3cc11680030f1e 0x42f08577004a 0xae00980110796)))) (q (q (q (w 0x18fc6978a8b1b71 0xcdc360835d01e2 0xac6618809002e 0x11fc01383cb03c6) (w 0x102c01184730902 0x1784133857b013a 0x3400a85950b42 0x5601280010022)) (q (w 0x5e00981f7146d 0x251c20e8a1d14d1 0x223c452875f107a 0x1c6438e869f0d06) (w 0x2da40ce83650e42 0x44010882b098e 0x8e17780250b2a 0x2ee41a580390ee9))) (q (q (w 0x17842bb80f305de 0xbac00d40278002 0x1e0c3b5801f05e2 0xf3401e800f02ae) (w 0x11c2ca80271012 0x178400880250252 0x3e00a8001001a 0x239200bc017008d)) (q (w 0x23ac23f814503c6 0xf8439f8495154e 0x15dc0128bb90046 0x3c00b8595002a) (w 0x400883f5001a 0x78c0188dd08037 0xf2c0018c910bce 0x1ffc4048807138a)))))) (q (q (q (q (q (w 0x3c00b85950036 0x441fa80250002 0x4c00a800d0aee 0x42bd800c8003) (w 0x2c24e816e8003 0x174409e839f017a 0x1bc43b400b8842 0x2c2ff400d8002)) (q (w 0x21dc43a800d07ea 0xcf4033400f8002 0x23b43ac401188f2 0x1c6438f869f114a) (w 0x11d403a82b10e42 0xcdc26380670022 0x12400e40118002 0x68c48880f30006))) (q (q (w 0x106200ac3370dc6 0x46200bc00100da 0x48c0078337094e 0x3cc0178003105e) (w 0x213200dc00d101a 0x20bc43b801b0192 0x3440680f30006 0x113a00dc001005e)) (q (w 0x443b86eb024e 0x6c3ca8011109a 0x20bc434801505ce 0x3cc00b87790006) (w 0xbc007800d101a 0x21dc24280011be2 0x92400440038002 0x10401b812101c2)))) (q (q (q (w 0x21e40c68267009e 0x192004c0010006 0x3cc19b86e3002e 0x63413385791086) (w 0x2174001857710ce 0x20cc02280091022 0xc2ba80130002 0x400980ae8013)) (q (w 0x15e41128842801b 0x15d4000857710ce 0x240008cd7001a 0xe001857b0006) (w 0xc1768197007d 0x3661580028013 0x20444288c070069 0x3e00980030002))) (q (q (w 0x3e00780011819 0xa00ac5d102c1 0x4dc0a840178032 0xddc0b8815b0132) (w 0xb9402b81050946 0x24c400b800517ae 0x325c009800700fa 0x2432002c0030822)) (q (w 0x1c0c0b68d21001a 0x189450a86b70d3a 0x125442986210c46 0x28e45f08307179e) (w 0xd403880f31772 0x134a003c0130006 0xac43388719111e 0xf4407680f10d82))))) (q (q (q (q (w 0xcdc20c839300ea 0x20244028807098e 0x142bb8325000e 0x54038803507ea) (w 0x1600980010006 0x15dc4238bb908a1 0x3c0028803109a 0x1c0c6a140058006)) (q (w 0xe4c51c80690c4a 0x3cc01680091546 0x216440688750f2a 0xc01a807110d2) (w 0x4440340098026 0xc9400388050f06 0x4c01a80090aee 0x15e415440078006))) (q (q (w 0x1c401884d0aee 0xc00780050016 0x142c0800e800b 0xc5dc8034800b) (w 0x209404780210026 0x241a002c005105e 0x204443b85771802 0x460680010006)) (q (w 0x2a5c4168300800f 0x191450a89330d36 0x55c3b8824514fe 0x674060803d1492) (w 0x200406f883700a2 0xc2bf85d9107e 0x15d424240098026 0x2405380031772)))) (q (q (q (w 0x1ffc2bf80ac8013 0x1400380090042 0x160400340058006 0xd40444005800a) (w 0x1e00180130002 0x21da004c3d50009 0x39c1ae400b8002 0x33a4031832708ea)) (q (w 0x23a431286b70df2 0x76c26786d90daa 0xc644348007096e 0xc002884d10b2) (w 0x15fc00540078026 0x12640ae8778801b 0x1c04a80f30696 0x2c406800d107e))) (q (q (w 0x2c2c080030012 0x11146488484800f 0x20fc06980070f2a 0x140058859001a) (w 0x1e00980090006 0xc13980098af2 0x1fea005c013000a 0x4c00580070aee)) (q (w 0x894002400d8006 0xcca007c00b001a 0x241e580290632 0x3c0798495001a) (w 0x14001800b000e 0x40098d83001b 0xc2c0de8da8801f 0x1acc2d2869f111e))))))) (q (q (w 0x26fc27a8a930d76 0x324419b831900e2 0x131c00380090052 0x14001800b001e) (w 0x1c2bb800d09e2 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h12 h16 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4055,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1079 21),(R (R Z2195 u44 44) u59 59),Z3338⟩,⟨Z284,(R Z1340 u122 122),Z2399,Z3578⟩,⟨(R u79 Z556 79),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u120 Z2678 120),Z3763⟩,⟨Z920,(R u101 Z1933 101),(R u123 (R u121 Z3038 121) 123),Z3944⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4102,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),(R u101 Z2311 101),Z3436⟩,⟨(R Z377 u16 16),(R (R Z1443 u76 76) u96 96),(R u79 Z2427 79),Z3620⟩,⟨(R u79 Z660 79),Z1732,Z2771,Z3792⟩,⟨Z953,(R u101 Z1987 101),Z3158,Z3984⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,(R u32 Z1193 32),Z2346,Z3505⟩,⟨Z469,Z1510,Z2485,Z3665⟩,⟨Z720,(R Z1791 u33 33),(R Z2830 u56 56),Z3861⟩,⟨Z995,(R u120 Z2051 120),Z3227,(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4149,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1256,Z2369,Z3546⟩,⟨Z504,Z1546,(R (R Z2589 u113 113) u122 122),Z3721⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),(R u120 Z2909 120),Z3885⟩,⟨(R u21 Z1050 21),(R (R Z2143 u44 44) u58 58),(R u120 Z3307 120),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),Z2255,Z3378⟩,⟨Z289,Z1358,Z2409,Z3593⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2688,Z3774⟩,⟨Z926,(R u101 Z1938 101),(R u123 Z3083 123),Z3951⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4117,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),Z2330,Z3445⟩,⟨Z403,(R u21 Z1452 21),Z2437,Z3641⟩,⟨(R Z693 u16 16),Z1758,(R u120 Z2790 120),Z3817⟩,⟨Z959,Z2009,(R (R Z3180 u58 58) u64 64),Z3995⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4135,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1215 120),Z2351,Z3510⟩,⟨(R u12 Z473 12),(R u32 Z1514 32),(R Z2511 u33 33),Z3689⟩,⟨(R u79 Z772 79),(R u36 Z1819 36),(R u120 Z2840 120),Z3873⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2059 u100 100),(R (R Z3234 u59 59) u64 64),Z4016⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4156 u60 60),(R u36 Z157 36),(R u36 Z157 36)⟩,Z1305,Z2373,Z3557⟩,⟨Z512,(R u32 Z1554 32),Z2594,Z3742⟩,⟨Z894,(R u101 Z1898 101),(R u57 Z2924 57),Z3901⟩,⟨(R u85 Z1061 85),Z2161,Z3319,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4064,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R (R Z2274 u76 76) u100 100),Z3395⟩,⟨Z332,(R (R Z1366 u28 28) u59 59),Z2414,Z3603⟩,⟨(R (R Z639 u5 5) u15 15),Z1712,(R u37 (R u21 Z2710 21) 37),Z3780⟩,⟨Z932,(R u37 Z1959 37),(R u123 Z3088 123),Z3955⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4122,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),Z2336,Z3456⟩,⟨(R u1 Z417 1),(R u85 Z1475 85),(R (R Z2459 u16 16) u64 64),Z3652⟩,⟨Z701,Z1765,(R u120 Z2794 120),Z3824⟩,⟨Z969,(R u36 Z2022 36),Z3200,Z3999⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4140,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1224 120),Z2358,Z3517⟩,⟨Z478,Z1519,(R (R Z2563 u52 52) u58 58),Z3708⟩,⟨(R u79 Z776 79),(R (R u36 Z1840 36) u44 44),(R u120 Z2893 120),Z3877⟩,⟨Z1036,(R u57 Z2076 57),(R u120 Z3292 120),Z4023⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4160,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R (R Z1314 u28 28) u58 58),Z2379,Z3566⟩,⟨(R u12 Z521 12),(R u32 Z1562 32),(R (R Z2615 u52 52) u59 59),Z3754⟩,⟨Z898,(R u37 Z1907 37),(R u57 Z2928 57),Z3908⟩,⟨(R u85 Z1066 85),(R (R Z2168 u105 105) u122 122),Z3325,Z4043⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,(R u85 Z1111 85),(R u37 Z2287 37),Z3427⟩,⟨(R u79 Z346 79),Z1424,(R u79 Z2418 79),Z3616⟩,⟨(R u79 Z647 79),(R u36 Z1726 36),(R u101 (R u85 Z2736 85) 101),Z3786⟩,⟨Z943,(R u37 Z1970 37),(R u57 Z3112 57),Z3960⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4126,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),Z2342,Z3495⟩,⟨Z459,(R u32 Z1501 32),Z2475,Z3658⟩,⟨Z709,(R u36 Z1774 36),Z2823,Z3835⟩,⟨Z988,(R Z2035 u56 56),(R (R Z3207 u122 122) u125 125),Z4003⟩⟩,⟨⟨⟨Z139,(R Z4145 u60 60),Z139,Z139⟩,(R u57 Z1242 57),Z2365,Z3524⟩,⟨Z492,Z1536,Z2579,Z3715⟩,⟨Z818,(R u37 Z1875 37),(R u120 Z2905 120),Z3881⟩,⟨Z1040,Z2135,(R u120 Z3298 120),Z4027⟩⟩,⟨⟨⟨Z247,Z4167,Z247,Z247⟩,(R (R Z1336 u89 89) u122 122),Z2387,Z3572⟩,⟨(R Z538 u15 15),(R u79 Z1595 79),(R Z2620 u59 59),Z3759⟩,⟨Z904,(R u37 Z1911 37),(R u123 (R u121 Z3028 121) 123),(R Z3915 u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2188,Z3333,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4056,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u21 Z1080 21),(R Z2218 u105 105),Z3339⟩,⟨Z286,Z1341,(R Z2404 u15 15),Z3579⟩,⟨(R u79 Z557 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u120 Z2680 120),Z3764⟩,⟨Z923,(R u101 Z1934 101),(R u123 (R u121 Z3039 121) 123),Z3945⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4114,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1133 21),(R u101 Z2317 101),Z3437⟩,⟨(R Z378 u16 16),(R (R Z1445 u76 76) u96 96),(R u79 Z2428 79),Z3632⟩,⟨Z671,(R Z1737 u33 33),Z2773,Z3810⟩,⟨Z954,(R u101 Z1988 101),Z3166,Z3985⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1196 32),Z2347,Z3506⟩,⟨(R u12 Z470 12),(R u32 Z1511 32),Z2486,Z3666⟩,⟨Z723,(R Z1812 u100 100),(R u120 Z2837 120),Z3866⟩,⟨Z1001,Z2052,Z3231,Z4013⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4151 u60 60),(R u36 Z151 36),(R u36 Z151 36)⟩,Z1288,Z2370,Z3547⟩,⟨Z505,(R Z1548 u96 96),(R (R Z2591 u113 113) u122 122),Z3722⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),(R u120 Z2910 120),Z3886⟩,⟨(R u21 Z1057 21),Z2154,(R Z3313 u96 96),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1086 21),Z2261,Z3380⟩,⟨(R Z298 u69 69),(R (R Z1363 u28 28) u59 59),Z2411,Z3596⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u120 Z2691 120),Z3775⟩,⟨Z927,(R u101 Z1941 101),(R u123 Z3084 123),Z3952⟩⟩,⟨⟨⟨Z61,Z4118,Z61,Z61⟩,(R u21 Z1143 21),Z2332,Z3447⟩,⟨Z404,(R u21 Z1456 21),(R (R Z2456 u44 44) u64 64),Z3644⟩,⟨(R Z694 u16 16),(R Z1760 u100 100),(R u120 Z2791 120),Z3820⟩,⟨Z962,Z2011,(R (R Z3181 u58 58) u64 64),Z3996⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4136,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1218 120),Z2353,Z3512⟩,⟨(R u12 Z474 12),(R u32 Z1515 32),Z2541,Z3690⟩,⟨(R u79 Z773 79),(R u36 Z1822 36),(R u120 Z2841 120),Z3874⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2067 57),(R (R Z3236 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4157 u60 60),(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1310 u28 28) u58 58),Z2374,Z3559⟩,⟨(R u12 Z515 12),(R u32 Z1557 32),Z2606,Z3746⟩,⟨Z895,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),Z3902⟩,⟨(R u85 Z1062 85),(R (R Z2164 u105 105) u122 122),Z3321,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),(R (R Z2275 u76 76) u100 100),Z3399⟩,⟨(R u79 Z334 79),(R Z1367 u59 59),(R u79 Z2415 79),Z3613⟩,⟨(R (R Z640 u5 5) u15 15),(R u36 Z1723 36),(R u37 (R u21 Z2716 21) 37),Z3782⟩,⟨Z934,(R u37 Z1960 37),(R Z3104 u122 122),Z3956⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4123,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),Z2339,Z3458⟩,⟨(R u1 Z420 1),(R u85 Z1481 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3653⟩,⟨Z705,(R u36 Z1770 36),Z2796,Z3825⟩,⟨Z970,(R u36 Z2024 36),Z3204,Z4000⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4141,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1227 120),Z2359,Z3519⟩,⟨Z479,Z1525,(R (R Z2565 u52 52) u58 58),Z3710⟩,⟨(R u79 Z805 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 Z2899 120),Z3878⟩,⟨Z1037,(R u57 Z2080 57),Z3293,Z4024⟩⟩,⟨⟨⟨Z173,Z4161,Z173,Z173⟩,Z1325,Z2382,Z3568⟩,⟨(R u12 Z522 12),Z1566,(R (R Z2616 u52 52) u59 59),Z3755⟩,⟨Z899,(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3909⟩,⟨(R u85 Z1068 85),(R Z2169 u122 122),Z3327,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4090,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1112 85),(R u37 Z2290 37),Z3432⟩,⟨Z353,Z1429,(R u79 Z2421 79),Z3617⟩,⟨(R u79 Z648 79),(R u36 Z1727 36),(R u101 (R u85 Z2742 85) 101),Z3787⟩,⟨Z944,(R u37 Z1972 37),(R u57 Z3117 57),Z3981⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4127,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,Z2343,Z3496⟩,⟨(R u12 Z460 12),(R u32 Z1503 32),Z2482,Z3660⟩,⟨Z717,(R u36 Z1775 36),Z2824,Z3840⟩,⟨Z989,(R u120 Z2045 120),(R (R Z3209 u122 122) u125 125),Z4004⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,(R u57 Z1245 57),Z2366,Z3525⟩,⟨Z495,Z1543,Z2583,Z3716⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1879 37),(R u120 Z2906 120),Z3882⟩,⟨Z1041,(R (R Z2138 u44 44) u58 58),(R u120 Z3301 120),Z4028⟩⟩,⟨⟨Z262,(R (R Z1337 u89 89) u122 122),Z2388,Z3574⟩,⟨(R u79 Z550 79),(R u79 Z1596 79),(R Z2643 u113 113),Z3760⟩,⟨Z905,(R u37 Z1913 37),(R u123 (R u121 Z3029 121) 123),Z3917⟩,⟨Z1076,(R (R Z2191 u44 44) u59 59),Z3334,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),Z2250,Z3341⟩,⟨Z287,Z1352,(R Z2406 u15 15),Z3589⟩,⟨(R Z562 u76 76),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u120 Z2684 120),Z3769⟩,⟨Z924,(R u101 Z1936 101),(R u123 (R u121 Z3040 121) 123),Z3948⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4115,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R (R Z2325 u105 105) u125 125),Z3439⟩,⟨(R Z379 u16 16),Z1447,Z2429,Z3635⟩,⟨Z690,Z1755,(R Z2776 u56 56),Z3813⟩,⟨Z956,(R u101 Z1998 101),Z3178,Z3986⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4133,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1199 32),Z2348,Z3508⟩,⟨(R u12 Z471 12),(R u32 Z1512 32),Z2487,Z3668⟩,⟨(R u79 Z751 79),(R Z1813 u100 100),(R u120 Z2838 120),Z3868⟩,⟨(R (R Z1011 u28 28) u52 52),(R u120 Z2053 120),(R (R Z3232 u59 59) u64 64),Z4014⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4152,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1293,Z2371,Z3550⟩,⟨(R Z506 u76 76),(R Z1550 u96 96),(R (R Z2592 u113 113) u122 122),Z3724⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R u120 Z2911 120),Z3899⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2156,Z3317,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4062 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R (R Z2271 u76 76) u100 100),Z3384⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1364 u28 28) u59 59),(R u79 Z2412 79),Z3601⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R Z2697 u100 100),Z3776⟩,⟨Z929,Z1957,(R u123 Z3085 123),Z3953⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4119,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),Z2333,Z3449⟩,⟨Z405,(R u21 Z1458 21),(R (R Z2457 u16 16) u44 44),Z3645⟩,⟨(R Z697 u16 16),(R Z1761 u100 100),(R u120 Z2792 120),Z3821⟩,⟨Z967,(R u36 Z2016 36),(R Z3183 u58 58),Z3997⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4138 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1220,Z2354,Z3514⟩,⟨(R u12 Z475 12),(R u32 Z1516 32),Z2551,Z3696⟩,⟨(R u79 Z774 79),(R u36 Z1825 36),(R u120 Z2842 120),Z3875⟩,⟨Z1026,(R u57 Z2070 57),(R Z3261 u125 125),Z4018⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4158,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R (R Z1311 u28 28) u58 58),Z2375,Z3563⟩,⟨(R u12 Z516 12),(R u32 Z1558 32),Z2607,Z3749⟩,⟨Z896,Z1905,(R u57 Z2926 57),Z3905⟩,⟨(R u85 Z1064 85),(R (R Z2166 u105 105) u122 122),Z3322,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),Z2276,Z3417⟩,⟨(R u79 Z335 79),(R Z1388 u89 89),Z2416,Z3614⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z1724 36),(R u37 (R u21 Z2719 21) 37),Z3783⟩,⟨Z936,(R u37 Z1961 37),(R u57 Z3106 57),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4124,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),Z2340,Z3488⟩,⟨(R u65 Z437 65),(R (R Z1496 u89 89) u125 125),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3654⟩,⟨Z706,(R u36 Z1771 36),Z2804,Z3830⟩,⟨Z971,Z2026,(R (R Z3205 u122 122) u125 125),Z4001⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1229 u96 96),Z2361,Z3521⟩,⟨Z484,Z1532,(R Z2566 u58 58),Z3712⟩,⟨(R u79 Z807 79),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 Z2900 120),Z3879⟩,⟨Z1038,Z2117,(R u120 Z3295 120),Z4025⟩⟩,⟨⟨⟨Z179,(R Z4165 u60 60),Z179,Z179⟩,Z1326,Z2383,Z3569⟩,⟨Z528,Z1571,(R (R Z2618 u52 52) u59 59),Z3756⟩,⟨Z901,(R u37 Z1909 37),(R u123 (R u121 Z3026 121) 123),Z3911⟩,⟨(R u85 Z1069 85),Z2170,Z3328,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4098 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,Z2299,Z3433⟩,⟨Z372,Z1435,(R u79 Z2424 79),Z3618⟩,⟨Z654,(R u36 Z1728 36),Z2753,Z3789⟩,⟨Z945,(R u37 Z1974 37),(R u57 Z3118 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4128,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2344,Z3500⟩,⟨(R u12 Z462 12),(R u32 Z1504 32),Z2483,Z3661⟩,⟨Z718,Z1782,Z2826,Z3841⟩,⟨Z990,Z2046,(R Z3210 u122 122),Z4008⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4147,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u57 Z1248 57),Z2367,Z3540⟩,⟨Z502,Z1544,Z2586,Z3718⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2907 120),Z3883⟩,⟨(R u21 Z1044 21),(R (R Z2140 u44 44) u58 58),Z3302,Z4029⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1338 u89 89) u122 122),Z2390,Z3575⟩,⟨(R u79 Z551 79),(R u79 Z1598 79),(R u120 Z2674 120),Z3761⟩,⟨Z906,(R u37 Z1915 37),(R u123 (R u121 Z3036 121) 123),Z3942⟩,⟨(R u21 Z1077 21),(R (R Z2193 u44 44) u59 59),Z3336,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1082 21),Z2252,Z3375⟩,⟨Z288,Z1355,(R Z2408 u15 15),Z3591⟩,⟨(R u12 Z567 12),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u120 Z2686 120),Z3773⟩,⟨Z925,(R u101 Z1937 101),(R u123 (R u121 Z3041 121) 123),Z3950⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4116,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1141 21),Z2329,Z3441⟩,⟨Z388,(R u21 Z1449 21),Z2435,Z3639⟩,⟨(R Z692 u16 16),Z1756,(R Z2777 u56 56),Z3816⟩,⟨Z957,(R u101 Z1999 101),(R (R Z3179 u58 58) u64 64),Z3992⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4134,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1205 u56 56),Z2349,Z3509⟩,⟨(R u12 Z472 12),(R u32 Z1513 32),(R u57 Z2490 57),Z3670⟩,⟨(R u79 Z771 79),(R Z1815 u100 100),(R u120 Z2839 120),Z3871⟩,⟨(R (R Z1013 u28 28) u52 52),(R u120 Z2057 120),(R (R Z3233 u59 59) u64 64),Z4015⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4153,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1296,Z2372,Z3551⟩,⟨(R Z507 u76 76),Z1553,(R Z2593 u122 122),Z3735⟩,⟨Z883,(R u101 Z1895 101),(R u57 Z2923 57),Z3900⟩,⟨(R u85 Z1060 85),Z2158,Z3318,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),(R (R Z2273 u76 76) u100 100),Z3388⟩,⟨(R u79 Z331 79),(R (R Z1365 u28 28) u59 59),Z2413,Z3602⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z2700,Z3778⟩,⟨Z930,Z1958,(R u123 Z3086 123),Z3954⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4121 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1154,Z2335,Z3452⟩,⟨(R u1 Z408 1),Z1470,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3651⟩,⟨Z698,(R Z1762 u100 100),(R u120 Z2793 120),Z3823⟩,⟨Z968,(R u36 Z2018 36),(R (R Z3184 u58 58) u64 64),Z3998⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4139,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1221 120),Z2356,Z3515⟩,⟨Z476,Z1518,(R (R Z2562 u52 52) u58 58),Z3707⟩,⟨(R u79 Z775 79),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2858,Z3876⟩,⟨Z1029,(R u57 Z2074 57),Z3291,Z4021⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4159,(R u36 Z160 36),(R u36 Z160 36)⟩,(R (R Z1312 u28 28) u58 58),Z2376,Z3564⟩,⟨(R u12 Z520 12),(R u32 Z1560 32),Z2613,Z3752⟩,⟨Z897,(R u37 Z1906 37),(R u57 Z2927 57),Z3907⟩,⟨(R u85 Z1065 85),(R (R Z2167 u105 105) u122 122),Z3323,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4086,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1110 85),(R u37 Z2278 37),Z3418⟩,⟨(R u79 Z343 79),Z1422,(R u79 Z2417 79),Z3615⟩,⟨(R u79 Z645 79),(R u36 Z1725 36),(R u37 (R u21 Z2720 21) 37),Z3784⟩,⟨Z941,(R u37 Z1969 37),(R u57 Z3111 57),Z3959⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4125,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),Z2341,Z3491⟩,⟨(R (R Z455 u89 89) u105 105),Z1500,Z2470,Z3656⟩,⟨Z707,(R u36 Z1773 36),Z2806,Z3833⟩,⟨Z979,(R u36 Z2029 36),(R (R Z3206 u122 122) u125 125),Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4143,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1239 57),Z2362,Z3522⟩,⟨Z491,Z1533,(R (R Z2567 u52 52) u58 58),Z3713⟩,⟨(R u79 Z812 79),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u120 Z2902 120),Z3880⟩,⟨Z1039,Z2124,Z3296,Z4026⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4166 u60 60),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1331,Z2385,Z3570⟩,⟨Z532,(R u79 Z1591 79),(R (R Z2619 u52 52) u59 59),Z3758⟩,⟨Z903,(R u37 Z1910 37),(R u123 (R u121 Z3027 121) 123),Z3913⟩,⟨(R u85 Z1073 85),Z2181,Z3331,(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4100,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),(R u101 Z2304 101),Z3434⟩,⟨(R Z374 u16 16),(R (R Z1441 u76 76) u96 96),(R u79 Z2426 79),Z3619⟩,⟨(R u79 Z656 79),Z1729,Z2770,Z3791⟩,⟨Z946,(R u101 Z1986 101),Z3129,Z3983⟩⟩,⟨⟨⟨Z87,(R Z4130 u60 60),Z87,Z87⟩,(R u32 Z1187 32),Z2345,Z3501⟩,⟨(R u12 Z463 12),Z1507,Z2484,Z3663⟩,⟨Z719,Z1785,(R Z2829 u56 56),Z3854⟩,⟨Z992,(R u120 Z2047 120),Z3211,(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4148,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1251 57),Z2368,Z3545⟩,⟨Z503,Z1545,(R (R Z2588 u113 113) u122 122),Z3719⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),(R u120 Z2908 120),Z3884⟩,⟨(R u21 Z1046 21),(R (R Z2141 u44 44) u58 58),(R u120 Z3304 120),(R Z4031 u60 60)⟩⟩,⟨⟨(R Z271 u5 5),(R (R Z1339 u89 89) u122 122),Z2394,Z3577⟩,⟨(R u79 Z555 79),(R u79 Z1599 79),Z2677,Z3762⟩,⟨Z908,(R u101 Z1932 101),(R u123 (R u121 Z3037 121) 123),Z3943⟩,⟨(R u21 Z1078 21),(R (R Z2194 u44 44) u59 59),Z3337,Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
