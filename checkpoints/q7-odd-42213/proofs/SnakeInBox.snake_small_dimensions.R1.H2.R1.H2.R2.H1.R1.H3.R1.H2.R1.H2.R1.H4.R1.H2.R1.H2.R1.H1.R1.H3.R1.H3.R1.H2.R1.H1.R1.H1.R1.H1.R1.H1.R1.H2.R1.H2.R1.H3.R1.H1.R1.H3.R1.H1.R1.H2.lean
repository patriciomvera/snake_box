import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 1564735) (lf 17114587351) (lf 3211569)) (node (lf 4093911067) (lf 127008023060679) (lf 136904835915977) (lf 12080930868)) (node (lf 1044931881915957412) (lf 16040845519) (lf 2023603) (lf 13422362691)) (node (lf 1466419) (lf 8255168603) (lf 9445872510601273245884) (lf 1466419))) (node (node (lf 1171591) (lf 17114325179) (lf 140752589668572) (lf 3342663)) (node (lf 319523) (lf 15638012101) (lf 2056427) (lf 1925155)) (node (lf 4094042157) (lf 123709085573265) (lf 2007221) (lf 16913031292)) (node (lf 4026966066) (lf 6241869909) (lf 9445881518900173848766) (lf 4026966066))) (node (node (lf 13691617421) (lf 565315) (lf 61029808365639) (lf 3342691)) (node (lf 810742502202319010) (lf 1679437) (lf 69826438291535) (lf 123156577386536)) (node (lf 3288719399) (lf 14698586323) (lf 136905708437736) (lf 15772319828)) (node (lf 135252682399922) (lf 9298167940976811344076) (lf 3219847) (lf 135252682399922))) (node (node (lf 12013756563) (lf 14295834821) (lf 9076870068535266164902) (lf 92368640737296)) (node (lf 127004935774343) (lf 5436465223) (lf 59380607877168) (lf 15772057652)) (node (lf 16040583343) (lf 51682885648454) (lf 9372081034554964132026) (lf 139653010145376)) (node (lf 1548349) (lf 12913288357932669026382) (lf 3227941) (lf 1548349)))) (node (node (node (lf 1204359) (lf 1432213954964701230) (lf 53332690051153) (lf 3211583)) (node (lf 32987496529932) (lf 127008023044231) (lf 16712016041) (lf 1335363)) (node (lf 10994736881380318609442) (lf 53331750412361) (lf 1859795) (lf 14362001475)) (node (lf 3959873587) (lf 14832853203) (lf 69826438225983) (lf 3959873587))) (node (node (lf 13355835527) (lf 17114325167) (lf 1859683) (lf 3260747)) (node (lf 1368227) (lf 745551) (lf 7315497005) (lf 16644333688)) (node (lf 7315234853) (lf 123709085524113) (lf 16712130775) (lf 117661166649416)) (node (lf 1098981675319574692) (lf 68725987057741) (lf 17249067261) (lf 1098981675319574692))) (node (node (lf 113811198713999) (lf 1614019) (lf 495453140528414790) (lf 3211631)) (node (lf 30239321546759) (lf 6241755205) (lf 140203773452463) (lf 136350717116456)) (node (lf 3154436111) (lf 8043744303020015894674) (lf 8523849851) (lf 123159664394326)) (node (lf 1531963) (lf 1135028616763703500) (lf 3293443) (lf 1531963))) (node (node (lf 1745077) (lf 47834058006599) (lf 7047274569) (lf 109960827043856)) (node (lf 6715398561535624495238) (lf 7449731143) (lf 811091) (lf 12214362166)) (node (lf 3288719401) (lf 135804653068487) (lf 68727664902236) (lf 138553901154406)) (node (lf 4094074925) (lf 15101321435) (lf 3211559) (lf 4094074925)))) (node (node (node (lf 1597587) (lf 12819292335) (lf 53332622934096) (lf 3350935)) (node (lf 14899724442) (lf 44535120453701) (lf 1925227) (lf 14227767331)) (node (lf 1925293) (lf 5436448841) (lf 16980582645) (lf 15435874371)) (node (lf 12550840499) (lf 14698569883) (lf 69826371108926) (lf 12550840499))) (node (node (lf 1646727) (lf 17248526513) (lf 15906709669) (lf 3211601)) (node (lf 29140078370853) (lf 1794253) (lf 15906480301) (lf 17046986878)) (node (lf 12685025453) (lf 1728595) (lf 17114783927) (lf 15772221512)) (node (lf 34638307581975) (lf 8389369941) (lf 141304224751841) (lf 34638307581975))) (node (node (lf 14027202705) (lf 1613893) (lf 495452590436827174) (lf 3252619)) (node (lf 56628540137479) (lf 14027432133) (lf 1076488969238724782) (lf 12080144436)) (node (lf 4058562945784431820814) (lf 5704925252) (lf 8523833403) (lf 136353804124246)) (node (lf 8254906427) (lf 69825498701915) (lf 3178765) (lf 8254906427))) (node (node (lf 1252030384766599174) (lf 56629748359175) (lf 57731273269289) (lf 126453501706256)) (node (lf 468400752277372964) (lf 4058707078566841466894) (lf 2023669) (lf 117659958689846)) (node (lf 3288670225) (lf 135254360342726) (lf 141304224719037) (lf 16912449643)) (node (lf 11658900734477227950124) (lf 140202833862863) (lf 3326247) (lf 11658900734477227950124)))) (node (node (node (lf 1105927) (lf 17114325167) (lf 123710025212113) (lf 3342661)) (node (lf 6509830161) (lf 57179973951556) (lf 1007723) (lf 15033172003)) (node (lf 1532067) (lf 5436416017) (lf 2072821) (lf 1925315)) (node (lf 12550824083) (lf 53332555817045) (lf 9445881521099734106334) (lf 12550824083))) (node (node (lf 1646761) (lf 140750240579760) (lf 1099005867595432100) (lf 3162467)) (node (lf 10773132750418740527108) (lf 1925327) (lf 7449927759) (lf 13087604776)) (node (lf 15906218149) (lf 6107619411) (lf 2039929) (lf 117661971955796)) (node (lf 34088551759894) (lf 123709890928845) (lf 1157564759124410592) (lf 34088551759894))) (node (node (lf 3422740499) (lf 11953832472922519257092) (lf 9076870068535266394310) (lf 3277179)) (node (lf 100617059377319) (lf 15906480325) (lf 60480388137040) (lf 117659824472116)) (node (lf 16040468655) (lf 52232641470535) (lf 16980598971) (lf 15033262176)) (node (lf 12819325083) (lf 69825364451415) (lf 3326231) (lf 12819325083))) (node (node (lf 1270064576834265106) (lf 98531217785703672605851654) (lf 66527500509225) (lf 139647641436176)) (node (lf 97318121824421) (lf 14027448463) (lf 2007219) (lf 15772074038)) (node (lf 11879686313) (lf 6376104027) (lf 9445872513900345131196) (lf 138555109113976)) (node (lf 16980091061) (lf 14967070935) (lf 3260715) (lf 16980091061))))) (node (node (node (node (lf 155653) (lf 69823216705591) (lf 17114587343) (lf 3326257)) (node (lf 6241624091) (lf 118210990497927) (lf 136904835915945) (lf 12214255651)) (node (lf 385069) (lf 14966972559) (lf 2056419) (lf 13423370312)) (node (lf 3691421747) (lf 8255135771) (lf 2089087) (lf 3691421747))) (node (node (lf 1368199) (lf 12819292335) (lf 1153045214564942032) (lf 3162443)) (node (lf 417827) (lf 1044949476249747652) (lf 1941613) (lf 1335403)) (node (lf 3288702989) (lf 123709085556937) (lf 16443416757) (lf 17046683715)) (node (lf 3557179428) (lf 53332555767885) (lf 9408965512754617893054) (lf 3557179428))) (node (node (lf 9731956871) (lf 581699) (lf 61029808365607) (lf 3195245)) (node (lf 1368103) (lf 5436448837) (lf 69826438291503) (lf 126455112319016)) (node (lf 4228259887) (lf 14295916691) (lf 140754200477928) (lf 136353669906516)) (node (lf 135252212596902) (lf 1008927827197329612) (lf 3227907) (lf 135252212596902))) (node (node (lf 14161240211) (lf 14295867589) (lf 9076870067985174806694) (lf 98965710602256)) (node (lf 127005875364007) (lf 6376005711) (lf 1007715) (lf 136351522422836)) (node (lf 16040452239) (lf 51682885648406) (lf 2072701) (lf 15435915366)) (node (lf 4094124085) (lf 12913288357382577635406) (lf 3309861) (lf 4094124085)))) (node (node (node (lf 1335431) (lf 12819325111) (lf 53332690051105) (lf 3277119)) (node (lf 50581561622540) (lf 7896134315035445444742) (lf 15638012073) (lf 1597603)) (node (lf 1433773) (lf 5436465225) (lf 1859763) (lf 14362894422)) (node (lf 3691405331) (lf 16846135515) (lf 69827176546398) (lf 3691405331))) (node (node (lf 13356032135) (lf 12819341489) (lf 13060772241828601151522) (lf 3293515)) (node (lf 1466531) (lf 12175328519692063703106) (lf 13429788191944845393964) (lf 16912449571)) (node (lf 7315365933) (lf 1008921229322191048) (lf 16712130743) (lf 123158724870216)) (node (lf 1499191) (lf 6510321741) (lf 141304358969569) (lf 1499191))) (node (node (lf 13892706439) (lf 1630403) (lf 495453140528414758) (lf 3285391)) (node (lf 56628540153895) (lf 7315497029) (lf 131407143362735) (lf 138549740404776)) (node (lf 7449468967) (lf 1744981) (lf 8389615707) (lf 126458199326806)) (node (lf 4228358203) (lf 1135030266232471756) (lf 3318163) (lf 4228358203))) (node (node (lf 14228553874) (lf 56630151028807) (lf 7047274537) (lf 116557896908816)) (node (lf 8486285992611741450374) (lf 5302181903) (lf 811059) (lf 13087719478)) (node (lf 3288719377) (lf 1108007568553951430) (lf 68727664902204) (lf 139653412798566)) (node (lf 68723570810925) (lf 123710025162959) (lf 3227943) (lf 68723570810925)))) (node (node (node (lf 106663500726406) (lf 1564855) (lf 53332622934048) (lf 3178821)) (node (lf 122058542629006) (lf 468418346611163204) (lf 893035) (lf 14228414548)) (node (lf 1433763) (lf 6510223437) (lf 2040053) (lf 15436636262)) (node (lf 12148170899) (lf 16846119067) (lf 141304358985967) (lf 12148170899))) (node (node (lf 1384593) (lf 12752224432) (lf 1099008067021586628) (lf 3277139)) (node (lf 29139809902597) (lf 1925325) (lf 1135037413930401964) (lf 98967321215016)) (node (lf 15906250925) (lf 5839167571) (lf 16577781975) (lf 136352864600136)) (node (lf 34088551858214) (lf 123709890978005) (lf 17249050873) (lf 34088551858214))) (node (node (lf 936845489248256140) (lf 46734412161093) (lf 131407277777063) (lf 3162491)) (node (lf 88858040197222780681601030) (lf 14832771277) (lf 1144045712696787118) (lf 13087703092)) (node (lf 11879702695) (lf 6174711876) (lf 114248139091603012690067514) (lf 138552827412566)) (node (lf 8254873627) (lf 53332690001999) (lf 3211543) (lf 8254873627))) (node (node (lf 1252047976952643590) (lf 56630687948871) (lf 8121032777) (lf 15771762704)) (node (lf 57177356419108) (lf 14027448519) (lf 2056437) (lf 123157516910646)) (node (lf 11215841098488869093392) (lf 135254830145734) (lf 141304224653501) (lf 16913358972)) (node (lf 12685107381) (lf 15101321423) (lf 3162411) (lf 12685107381)))) (node (node (node (lf 2617434119) (lf 2089151) (lf 141302345474257) (lf 3211591)) (node (lf 158336117121040) (lf 114912455614661) (lf 1941739) (lf 15033720928)) (node (lf 1925307) (lf 6510223377) (lf 16980549845) (lf 16643981379)) (node (lf 6863008549520194945170) (lf 68725987057755) (lf 9445881521099734106302) (lf 6863008549520194945170))) (node (node (lf 109962438246534) (lf 17181425840) (lf 1099008066618687652) (lf 3195235)) (node (lf 11611218085) (lf 1794243) (lf 7449927727) (lf 109962437656616)) (node (lf 12684992653) (lf 5839151123) (lf 1153058410315284712) (lf 123159530176596)) (node (lf 279253416822489110) (lf 139103322218709) (lf 3162371) (lf 279253416822489110))) (node (node (lf 369322658980085779) (lf 11953868503918561476612) (lf 9076870068535266394278) (lf 3309947)) (node (lf 127005338443943) (lf 15906611405) (lf 60480388137008) (lf 123157382692916)) (node (lf 12819226791) (lf 52232641470487) (lf 17114816731) (lf 15772418144)) (node (lf 12550824091) (lf 69825364418639) (lf 3277083) (lf 12550824091))) (node (node (lf 12550627475) (lf 98531217821735768159698950) (lf 16712016103) (lf 11274616867)) (node (lf 128104984289447) (lf 14966972615) (lf 2056439) (lf 136351656640566)) (node (lf 11879686289) (lf 6241869907) (lf 9445872513900345000124) (lf 139654620758136)) (node (lf 16980091053) (lf 17114587355) (lf 3309867) (lf 16980091053))))) (node (node (node (node (lf 155655) (lf 69823216672815) (lf 9371954918371161194702) (lf 3309875)) (node (lf 4093911053) (lf 127007083520135) (lf 128108608430249) (lf 12215148598)) (node (lf 483373) (lf 16040714383) (lf 2056403) (lf 14227767363)) (node (lf 3959857203) (lf 4501428942933745877018) (lf 69827243663455) (lf 3959857203))) (node (node (lf 1630343) (lf 140200551833775) (lf 140752589668560) (lf 3195211)) (node (lf 811043) (lf 647245) (lf 8389501005) (lf 1925283)) (node (lf 7315267629) (lf 114912724066449) (lf 17114800375) (lf 17047249022)) (node (lf 32988906012708) (lf 68725987057749) (lf 141304359002361) (lf 32988906012708))) (node (node (lf 11745239183) (lf 680003) (lf 56631493189671) (lf 3309933)) (node (lf 30239724216359) (lf 6241787981) (lf 110621361574202983892762670) (lf 11275165736)) (node (lf 7449485359) (lf 14698602707) (lf 140754200461544) (lf 138552693194836)) (node (lf 135252682399910) (lf 1135030266232520916) (lf 3252619) (lf 135252682399910))) (node (node (lf 1482899) (lf 954875284611965122) (lf 1908841) (lf 100065222246416)) (node (lf 127005338427527) (lf 7449747535) (lf 1007699) (lf 138550545711156)) (node (lf 8781505959783715618958) (lf 47834259308566) (lf 68727731888189) (lf 15772467302)) (node (lf 68723570860085) (lf 123710025195735) (lf 3326245) (lf 68723570860085)))) (node (node (node (lf 1597575) (lf 1564859) (lf 53332689952801) (lf 3309887)) (node (lf 12751945870) (lf 8486430125394151096454) (lf 136904835670185) (lf 13422362659)) (node (lf 1417379) (lf 6510223439) (lf 1728691) (lf 15033172035)) (node (lf 92484965266054652776169490) (lf 14832853147) (lf 69827176546366) (lf 92484965266054652776169490))) (node (node (lf 1187975) (lf 17248542909) (lf 1892579) (lf 3342667)) (node (lf 1859747) (lf 1695949) (lf 16980484301) (lf 16912769148)) (node (lf 7315234829) (lf 941365585509941392) (lf 17114783975) (lf 126457259802696)) (node (lf 34638307680279) (lf 8389402717) (lf 17249067257) (lf 34638307680279))) (node (node (lf 927837190414786694) (lf 1728707) (lf 468430992672604198) (lf 3309935)) (node (lf 56627600613383) (lf 7315628109) (lf 140203773255855) (lf 139649252048936)) (node (lf 4228243471) (lf 50583239802948) (lf 8389615675) (lf 14362173526)) (node (lf 4094124083) (lf 1826911) (lf 3326211) (lf 4094124083))) (node (node (lf 47832446984211) (lf 56630687899719) (lf 66527500755017) (lf 117657408552976)) (node (lf 1384489) (lf 7449862223) (lf 679987) (lf 109963377180726)) (node (lf 26941055115281) (lf 122060220809414) (lf 68727664771132) (lf 16643981419)) (node (lf 8389107765) (lf 140202833862871) (lf 3260711) (lf 8389107765)))) (node (node (node (lf 4630618117) (lf 17114325175) (lf 53332622835744) (lf 3227973)) (node (lf 14899724430) (lf 57179504164932) (lf 909419) (lf 14362001443)) (node (lf 1532079) (lf 6510223433) (lf 16712114389) (lf 1925187)) (node (lf 12550856883) (lf 9224371956933029675162) (lf 141304358953199) (lf 12550856883))) (node (node (lf 1646737) (lf 140750240579760) (lf 1099008067021586596) (lf 3211615)) (node (lf 29140078338053) (lf 1695939) (lf 1957999) (lf 100066832859176)) (node (lf 12684992677) (lf 6107603027) (lf 16577781943) (lf 138551887888456)) (node (lf 34088551858198) (lf 139103322218715) (lf 17249050849) (lf 34088551858198))) (node (node (lf 1204243) (lf 42336097181701) (lf 128108608413863) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 7449976913) (lf 109963242962996)) (node (lf 12819243183) (lf 1098999269653364932) (lf 17114833147) (lf 139652339056726)) (node (lf 12819341499) (lf 69825498701911) (lf 3277079) (lf 12819341499))) (node (node (lf 1269787) (lf 56630687883271) (lf 8121032745) (lf 136349106503696)) (node (lf 57177826205734) (lf 14966989007) (lf 2007267) (lf 126456051843126)) (node (lf 11879702697) (lf 1108007568553951430) (lf 139104127525053) (lf 17046683755)) (node (lf 16980091067) (lf 17114603743) (lf 3195179) (lf 16980091067)))) (node (node (node (lf 4764917767) (lf 12819325111) (lf 1153045214564942032) (lf 3227975)) (node (lf 1335331) (lf 128107132035271) (lf 1958123) (lf 15435874339)) (node (lf 1053944579064430754) (lf 101553310987325458780586000) (lf 16980549813) (lf 16644595832)) (node (lf 1482805) (lf 6510321755) (lf 9445881521099733975230) (lf 1482805))) (node (node (lf 9887797121270329483268) (lf 17181409456) (lf 1099008067021340836) (lf 3228003)) (node (lf 12148088997) (lf 1925339) (lf 8523735119) (lf 116559507521576)) (node (lf 15906349229) (lf 102157552558725185994768402) (lf 1153058410315284712) (lf 126458065109076)) (node (lf 104465887019174) (lf 139103322218701) (lf 3187075) (lf 104465887019174))) (node (node (lf 1269907) (lf 117111747322053) (lf 8781695141208057757862) (lf 9663963152)) (node (lf 100616656707719) (lf 8707854109071898083468) (lf 495455339618631728) (lf 126455917625396)) (node (lf 11745419407) (lf 47834326425623) (lf 17114816699) (lf 136354475212896)) (node (lf 16845856923) (lf 105785658228184424664186958) (lf 3211553) (lf 16845856923))) (node (node (lf 14698373275) (lf 118211393167559) (lf 15638257865) (lf 11275624488)) (node (lf 128104984289445) (lf 16040714439) (lf 2023651) (lf 138550679928886)) (node (lf 11879653521) (lf 8255152219) (lf 9445872513899808129212) (lf 139654889193596)) (node (lf 139100905971885) (lf 140202699579599) (lf 3326251) (lf 139100905971885))))) (node (node (node (node (lf 9518817198302440767492) (lf 1432179320012849198) (lf 1843297) (lf 3277117)) (node (lf 6241624097) (lf 127008023109831) (lf 16712016073) (lf 1597475)) (node (lf 483375) (lf 1712209) (lf 2056371) (lf 14228676692)) (node (lf 3557187603) (lf 14967087323) (lf 69827243532351) (lf 3557187603))) (node (node (lf 11208351879) (lf 17114325175) (lf 140752589652176) (lf 3244363)) (node (lf 1351843) (lf 745549) (lf 8389500973) (lf 16643981347)) (node (lf 4094009381) (lf 123709085556881) (lf 16712130791) (lf 116561655005256)) (node (lf 4026966052) (lf 6510321749) (lf 141304359002337) (lf 4026966052))) (node (node (lf 13892722831) (lf 811075) (lf 61029808136231) (lf 3342701)) (node (lf 56628003282983) (lf 7315529805) (lf 140203773452495) (lf 15771959336)) (node (lf 4228243495) (lf 14430134419) (lf 2056315) (lf 139652204838996)) (node (lf 1107989974220161190) (lf 1135030266232520908) (lf 3260675) (lf 1107989974220161190))) (node (node (lf 1745043) (lf 1630279) (lf 8121032807) (lf 13087408144)) (node (lf 127005875298439) (lf 6375989319) (lf 1007667) (lf 139650057355316)) (node (lf 1450033) (lf 51682885550102) (lf 68726792364093) (lf 136354877866086)) (node (lf 8389107771) (lf 140202833862875) (lf 3162407) (lf 8389107771)))) (node (node (node (lf 1335443) (lf 17114325179) (lf 53332555735073) (lf 3326271)) (node (lf 14899429518) (lf 1646665) (lf 1117020816129196200) (lf 13423108168)) (node (lf 1532077) (lf 53331750395977) (lf 9224480056518695862450) (lf 15033983072)) (node (lf 12282405043) (lf 14967070875) (lf 69827176415294) (lf 12282405043))) (node (node (lf 1384583) (lf 17248542897) (lf 15906709701) (lf 3178833)) (node (lf 1351717) (lf 1679555) (lf 16980484269) (lf 17046683683)) (node (lf 11879686309) (lf 1008921229322190992) (lf 17114783959) (lf 13422649416)) (node (lf 30239992635415) (lf 68725718556749) (lf 17249067233) (lf 30239992635415))) (node (node (lf 14026940559) (lf 1859779) (lf 495453140528185382) (lf 3342703)) (node (lf 56628540203047) (lf 3984911095072614285324) (lf 1144045712696983758) (lf 100067638165556)) (node (lf 7449600047) (lf 6174711890) (lf 8523833435) (lf 15772336214)) (node (lf 4228341811) (lf 53332690034775) (lf 3350935) (lf 4228341811))) (node (node (lf 47832446984199) (lf 47833655336967) (lf 66527500754985) (lf 123154966773776)) (node (lf 26940786663461) (lf 7449731087) (lf 67076786634802) (lf 116560447045686)) (node (lf 3288703017) (lf 135254830145746) (lf 68726725247036) (lf 16644923512)) (node (lf 8389107757) (lf 15101321431) (lf 3309863) (lf 8389107757)))) (node (node (node (lf 4630814725) (lf 1564847) (lf 53332488618016) (lf 3293509)) (node (lf 122058542629006) (lf 57179973951558) (lf 876643) (lf 14362632278)) (node (lf 1925295) (lf 53331750363153) (lf 16712114357) (lf 1597547)) (node (lf 12282388627) (lf 1810525) (lf 141304358887615) (lf 12282388627))) (node (node (lf 13490266257) (lf 17181425852) (lf 1062977070576468132) (lf 3318163)) (node (lf 10773096719422698307588) (lf 1794255) (lf 8523735143) (lf 11274838056)) (node (lf 11611185293) (lf 5704933395) (lf 16577650871) (lf 139651399532616)) (node (lf 30239925518358) (lf 139103053766869) (lf 17249018081) (lf 30239925518358))) (node (node (lf 1812127763) (lf 46734143692805) (lf 131407143297191) (lf 3219847)) (node (lf 88859811120685952352403462) (lf 14832738501) (lf 7449976881) (lf 116560312827956)) (node (lf 11879702671) (lf 1761367) (lf 16980599003) (lf 126458870415456)) (node (lf 12685107355) (lf 69825498701903) (lf 3293463) (lf 12685107355))) (node (node (lf 3959644179) (lf 98530627489893313900199942) (lf 7047028777) (lf 138548129792016)) (node (lf 57177826205732) (lf 16040730831) (lf 2007251) (lf 12214689846)) (node (lf 11879702673) (lf 1794139) (lf 9445872513900345131228) (lf 17047576702)) (node (lf 12685058221) (lf 140202699612375) (lf 3244331) (lf 12685058221)))) (node (node (node (lf 4765048839) (lf 140200551866551) (lf 123709958095056) (lf 3293511)) (node (lf 303139) (lf 15638012103) (lf 1925347) (lf 15436374118)) (node (lf 3288703013) (lf 123709085573321) (lf 2007253) (lf 16912449603)) (node (lf 32988906012708) (lf 68725718605909) (lf 9445881521099197104318) (lf 32988906012708))) (node (node (lf 11543904397) (lf 1597507) (lf 1892455) (lf 3309923)) (node (lf 12148121765) (lf 1053962173398220994) (lf 8523735087) (lf 117659019165736)) (node (lf 1433647) (lf 14430150867) (lf 140754200477940) (lf 14227955796)) (node (lf 1107989974220161190) (lf 139103053717709) (lf 3195139) (lf 1107989974220161190))) (node (node (lf 1728659) (lf 13758963909) (lf 9076843046387410583718) (lf 10939924496)) (node (lf 127005875314855) (lf 1695823) (lf 60480119504944) (lf 12080472116)) (node (lf 16040452263) (lf 52232641372183) (lf 16846119099) (lf 138553498501216)) (node (lf 9224227824150620029082) (lf 12913153249393756520526) (lf 3178789) (lf 9224227824150620029082))) (node (node (lf 119859250946194) (lf 127007486189767) (lf 15638257833) (lf 12080021539)) (node (lf 15637815465) (lf 13893165199) (lf 2023635) (lf 139650191573046)) (node (lf 797232803100295312) (lf 6376087635) (lf 9335178535360133824700) (lf 797232803100295312)) (node (lf 1135011022429913260) (lf 14967038159) (lf 3178801) (lf 1135011022429913260))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd822a9c4990aa5 0xf4c1b0477f84da 0x14040e2478184e6 0x63c0e041bd837a) (w 0x1e0e2a4858e838b 0xd323c2c33306c5 0x4723c3c56909ca 0x163a107c20f0432)) (q (w 0x16bc213478989ca 0x1604279857c8f17 0x14bc1fe836a8afb 0x1e3613683668b03) (w 0x10de21b84f50879 0x42410280c50365 0x17142ef85f7016e 0x1c2dd85c30b7a))) (q (q (w 0x1404285845a887b 0x1e4625b858c8f1f 0x1e4e27f85050b31 0x1e561f983e9057d) (w 0x6d23cbc4ed06c5 0x15542bb47998306 0xccc1a7479b8a36 0x1e7e297836e8f3b)) (q (w 0xdb61b684ff06e5 0x1fa1b9c3eb04fa 0x17b23d0c197032a 0x16dc3af45ed8c96) (w 0x13ec2bb47a38b66 0x83410b811c8f4b 0x15542d4857a8f4f 0x123428885448f53)))) (q (q (q (w 0xccc1b047ab8b62 0x16b42d9877c8f5b 0x151427885428f5f 0x151632b86248a87) (w 0x15ea3d8c21b0119 0x14743d447b38aaa 0x16bc21047b583f2 0x15ea3dcc3f50f6f)) (q (w 0x1eee2d3855503fa 0xcfc3dec4010f3d 0x1f0623384de8f7f 0x1ebc3bc85a90ef5) (w 0x1f0e11381c08f5f 0x37c22f47c58a62 0x117a3e3c2810a66 0x74c03c47c98502))) (q (q (w 0x14dc0e041d38706 0x1f2e14083708707 0xdba3e6c5110a7d 0x13942c547cf87de) (w 0xd523e9c3610fa3 0x15542bc47d584ba 0x1f66141836c8faf 0x1c23edc5a70f65)) (q (w 0x174c03947dd8ba6 0x1f860bc811c8fbf 0x5260a681490365 0x1aca0a6c1830345) (w 0x1f9635e87e380d2 0x1f9e39380690da9 0x1fa637180690e85 0x1d0a2e5c5cb0bad))))) (q (q (q (q (w 0x1d1a2ebc5110a36 0x18aa3f5c6e700d2 0x42415585fb0c6e 0x1fbe294853e8fdb) (w 0x1f4a3f8c52b0a7d 0x1502175c2eb05de 0x7e42bd42ef891a 0x1fce10d823a8fa7)) (q (w 0x17f608485cf0bf9 0x6f23fac5310381 0x2523fbc21301ba 0x65c0e047f98436) (w 0x1ff62ac811c8ff7 0x4722ecc5cf0bb1 0x1c7400947ff825e 0xa0c1b8471d8d52))) (q (q (w 0x200e1ea84149003 0xdc210fc21f0239 0xccc1a848058a1a 0x20261f7836c900f) (w 0x70a405c54f0b1d 0xe52406c4ff0a1a 0x174046480f8aae 0x204e29881c29023)) (q (w 0x14fa2fdc5fb0211 0xfd421248158a4a 0x1fe61fa87f8902f 0x1a1440cc5370385) (w 0x15b240dc0a90156 0x207e1d6881d83da 0x10ca410c5490ad9 0x144c2a0482385aa)))) (q (q (q (w 0x209e2d68746904b 0x1012414c183033d 0x25404682fb071e 0x20b613084389057) (w 0x15b2417c1ed033d 0x13b40d0483189ce 0x20d61ea83609067 0xa4a41bc3150829)) (q (w 0x60c0d9483984a2 0x20f62aa85989077 0x17dc41fc6510b85 0x4e42594841800e) (w 0xa4a421c4330872 0x20fc313484584ce 0x3ca41fc2ab000e 0x17043ee4847802e))) (q (q (w 0x168a2e0c0070b7e 0x8040d948498a0e 0x21361d684169097 0x6da04bc07f012d) (w 0x128c219484f8186 0x214e128834c90a3 0x10d242ac4ad0865 0x15642874857895a)) (q (w 0x2fc0d441998332 0x17362e785cc90b3 0x157c2e7c1950a1d 0x84c0e0455f868a) (w 0x16f4309825890b7 0x217615586230b7b 0x217e10085470b1d 0x15a2430c1950239)))))) (q (q (q (q (q (w 0xc5420848638a92 0xd82433c3cd10cb 0x2bc21c4869879a 0x21b62ab850e90d7) (w 0x15a2437c3a7069d 0x6ca428c54910a2 0x144c29d487189ce 0x21d618a841690e7)) (q (w 0x47243bc5150a75 0xc5414b48798aba 0x6da43ec47710f7 0xc6c20a487f8306) (w 0x17142e180069103 0x1716276834e8b87 0xb2c2b448838346 0x38c43081c0910b))) (q (q (w 0x63c0d448878152 0x222e06d811c9113 0x8cc446c2010b19 0x21064208108911f) (w 0x682448c0bf1111 0xe9420b48938306 0x225e18a8292912b 0x15a22fbc5f70211)) (q (w 0xaaa44cc34f09ca 0x7cc08e46278c4e 0x2276272856c9137 0x66244fc4b10869) (w 0xe9c20b4199868e 0x186030819a9143 0x228e18a831b0cd1 0x10d2452c4af0afd)))) (q (q (q (w 0x139c2c748a7895e 0x22ae1d1834c9153 0x16ee00385bd0b75 0x59c2dec1e10465) (w 0x22be1d3879c915b 0x166a458c3a70825 0x128443c48b3842a 0x22d6304820690f3)) (q (w 0x22de15586250cae 0x1b5245cc5550b35 0x13b41b248bb862a 0x22fe11385a2917b) (w 0x68240fc549103d 0x7b40d048c19062 0x231613083549187 0x231e35f83d50d99))) (q (q (w 0x23261a181970a1d 0x2092465c2210b45 0x1502466c4550a4e 0x14442a048cf8a2a) (w 0x106020805291a3 0xdba469c05d011d 0x76c28748d5867e 0x7ac2b541dd83ba)) (q (w 0x151431a48d7894e 0xf8e1f185458556 0x132465c55d1195 0xc6c20848d982ba) (w 0x237628b854091b7 0x226a46fc31b082d 0x12fc2c5489b83ee 0x10e405781a691c3))))) (q (q (q (q (w 0x23961f7841e91c7 0x239e21c82d90869 0x15b2474c31909c1 0x1e72475c1ed0762) (w 0x121c2a148ed8762 0xd94274844891df 0x8dc0bb889a91e3 0x10c40d448f38476)) (q (w 0x14fc27d85010af2 0x83a47ac5170a86 0x7e42bc8237095e 0x5ec10748f78aaa) (w 0x6a247cc237047a 0x4cc2bc8507025e 0x23f61d8834e91f7 0x14fa47fc4b70b15))) (q (q (w 0x10b422f49018a2a 0x472481c52708f6 0x4c40bf49058992 0x241e11d823702b2) (w 0x24261a283e506d5 0x242e29b834706e1 0x14dc10a83ed0b39 0x15b42a4877a921b)) (q (w 0x7e43b9889a921f 0x14f623d853c9223 0x10ea489c3f50b39 0xc64331491584a2) (w 0x246601581c2922f 0x1fb248dc2fd09a5 0x113248ec4c10986 0x10b422d491f89d2)))) (q (q (q (w 0x248e0ad80ea9243 0x12dc492c0cb089d 0x70448c8922924f 0x209248cc3710386) (w 0x138c22449238a56 0x24ae1f4807e9253 0xef4496c323084d 0x24c62a4858a925f)) (q (w 0x1e5636986e10f29 0x2462499c3ef0849 0x99c23149199036 0x1e0a49bc4b5126b) (w 0x11ec41249398402 0xc6414c493b8a4e 0x24fe0a9823a927b 0x25060fb889b0f4e))) (q (q (w 0x8dc11e817b0f4d 0x5dc02281649287 0x7dc44d89410f4e 0x38c0df41659286) (w 0x251648f83649283 0x4724a3c3b11041 0x16bc48649498416 0x11e4237872c921b)) (q (w 0x2536251843a9297 0x1ffa4a7c4b70e79 0x9422f47ff82aa 0x254e25b893092a3) (w 0x6a24aac463091d 0x117a4abc4f50a16 0x255c21a49598a5a 0x2576128829892b7))))))) (q (q (q (q (q (q (w 0x8ea4afc53308c5 0xb54213496182b2 0x17362e6800692c7 0xdb24b2c3e506d9) (w 0x4cc21d496787da 0x84449f81be92d3 0x13cc27888b292d7 0x25b60b886789167)) (q (w 0x113a4b7c26d06c9 0x11404a497184da 0x87e112821e92e7 0x25d618c84b709bd) (w 0x7124a0c5351281 0x8040de49778a6a 0x136a4bdc0c312f3 0x12d42d1497d896e))) (q (q (w 0x26060ae809492ff 0x6f24c1c223037a 0x14c40e2415382a6 0x12dc4b84985842a) (w 0x262643c859a930f 0x19aa4c5c1710ced 0x1e9c11d498d82e2 0x206e0d5881a931f)) (q (w 0x4724c8c15910f1 0x15e24c9c1fb03ea 0x4540ff49958a32 0x56445c49978216) (w 0x141c2cd49999326 0x8440a9823a9337 0x267610981bc82a7 0x16324cfc42f0aed)))) (q (q (q (w 0x144c3f749a18a92 0x2696252885c9347 0x269e2bb85030875 0x21e408e82210b39) (w 0x167c27d85a09353 0x168601388d88b3f 0x15820cdc0ab0335 0x127426745618942)) (q (w 0x134624e84d0899f 0xa2a146c24b0519 0x9341a4428b8496 0x99612482648693) (w 0x3aa074c0a901d1 0x127426940eb8152 0x12ce24d84b289a7 0x21da060c0a70181))) (q (q (w 0x76c03048778a52 0x76e29488ce80c3 0x246a3ffc0a70ffd 0x124c25548d9893a) (w 0x34e05080d28957 0x35206bc0a101ad 0x28c0c640d58142 0xcf6122833c831b)) (q (w 0x96212dc24104b5 0x90c13b42598482 0x9ee121827a84ef 0x131213cc24304f1) (w 0x125c21544c5892a 0x2de04f80b68857 0x1eea05cc09f0171 0x146442b47bb8a3a))))) (q (q (q (q (w 0x20b628f882c90af 0x702453c519114d 0x14644d3491b8a56 0x7f60fe88fa934f) (w 0xbaa443c535110d 0x8c44cc42eb87b6 0x23ee24989a48463 0x24724ccc469130d)) (q (w 0x146447b491d892a 0x25d6234897491ef 0x249a48cc1ab1231 0x27c21e492788d6) (w 0x17262e48006887b 0x1a2dfc5bf000d 0x17cc08440078b8e 0x17ce2fa81088b8f))) (q (q (w 0x632084c5f90211 0x188c155418d8c0a 0x17e631282aa8beb 0xaaa302c6290555) (w 0x18b415546238c56 0xcf6319833c8557 0x10aa312c63d0855 0x18ec21546298c82)) (q (w 0x18b631f842a8c57 0x154a215c6390855 0x196c2a946338cb2 0x154e32985528c73) (w 0x171a2f3c6550bcd 0x19542fa45c78caa 0x10ae32a842a8beb 0x190a2a9c6550aa5)))) (q (q (q (w 0x195c2df463b8cae 0x17ce32b85f28b7f 0x18aa2fcc6570bf1 0x19442f0462b8cae) (w 0x17ae32885ea8bc3 0x187230ac6510c29 0x1944312461d8ca2 0x1e32580068c4b)) (q (w 0x1812084c64b0211 0x18dc30b46058c96 0x187e31b861e8c2f 0x188a2e4c6370b91) (w 0x184430746238c6e 0x179630885e48c1f 0x180a2f8c6110be1 0x1c6400946038c22))) (q (q (w 0xad615a80128c23 0x4a126c24d0025 0x1a1c00942498492 0x18f638b80128c6f) (w 0x4a11fc23f0025 0x93c009424b8496 0xabe1578012849f 0x4a15dc2bb0025)) (q (w 0x1c0c009463f8d72 0x190e38380128c83 0x4a325c7210025 0x1c2c00946518e4a) (w 0x195637580128ca7 0x4a32bc7130025 0x1b4c00946598e1e 0x4e33380128cb7)))))) (q (q (q (q (q (w 0xafa008c011057d 0x3415f46678d16 0xafe3528666801b 0x182308c6a50c21) (w 0x27431b40618156 0x18f6351863c8c6f 0x93a11fc689047d 0x294314424f815a)) (q (w 0x18b6052862c8c53 0x18aa215c0a50855 0x294312462b814a 0x18fe33e863e8c4b) (w 0x190a320c68f0c81 0x1ab432546438d26 0x194635886508c97 0x1952329c6970ca5))) (q (q (w 0x1a7c32b46558d0a 0x196634d86588caf 0x4a32dc6810cb5 0x14740fe40138cbe) (w 0x197e44381bc83fb 0x8c2333c4771279 0x90447d42318456 0x1a2e2d488f68d0f)) (q (w 0x210235cc5371231 0x6840598187030a 0x4438e46d3834e 0x117a375c76f001a) (w 0x1c1e06f87038a6a 0x1c2e1f383f10019 0x1fd2387c13d0af5 0x19c31f4713843e)))) (q (q (q (w 0x1b5413686dc8e2f 0x1c8625b86dc8e33 0x2642392c47311d1 0x23a62cf88878262) (w 0x264c11882190475 0x5dc0bd89488463 0x8ea47bc23d046e 0x264c0bb88fb8422)) (q (w 0x8c411b48f791ee 0xcdc19a883e8463 0x246618a8298907f 0x15f42bd81330ff9) (w 0x31c06688408ffb 0x25262aa859c9083 0x264605780c301e1 0x26960bd81770239))) (q (q (w 0x202a4d5c2010465 0xc4c15549ad87a2 0x141c2bf49af861a 0x124c24a84da9363) (w 0x28404f80f09367 0x1dbc4d28674936b 0xa0423149b78d52 0x188c32284aa9373)) (q (w 0x26ee0c581b48c8b 0x14dc4dec18f10b5 0x27061e88412937f 0x1bfa4e1c52f1291) (w 0x6d24e2c2130436 0x10c12449c789da 0x100410d89c29393 0xe744e049c38b52))))) (q (q (q (q (w 0x272e065844c9383 0x27361ff83f90dd5 0x19424e7c0c9036d 0x25224e8c777001a) (w 0xe5c1a749d38b52 0x275e10d823893ab 0x183e3078551040d 0x13624ecc313082d)) (q (w 0x13624edc493092a 0x15ac3b849dd896e 0x182a4efc4930932 0x27860e582090212) (w 0x15a24f1c2010471 0x62427749e58932 0x27a61ff836c93cf 0x27ae0f3854d0ad9))) (q (q (w 0x16324f6c52f0b45 0xd324f7c143028a 0x1f5a4f8c2450482 0x21c44f749f38b52) (w 0xdaa438c1430282 0x25224fac5330502 0x124c4f249f7844e 0x28404f80f293cb)) (q (w 0x27ee00e844c93f3 0xb9c4fec2ed0891 0x27ee00d89fa93ff 0x2222500c3090c4d) (w 0xa5a501c51d03f2 0x12542c54a0584f6 0x15442c74a078932 0x1dc43da87749413)))) (q (q (q (w 0x283614084589417 0x162a507c4a30aed 0x28461eb841505ca 0x712509c309052d) (w 0x1ab448841c58a6e 0x8042c7491183f2 0x285e1e6836c942b 0x15442c64a1984ce)) (q (w 0x2876008824a9437 0x194a50fc54b0ad9 0x28863a78011001a 0xd32511c53706dd) (w 0x27341b64a25866a 0x28a610d859e944f 0xf1a4fac33f13e9 0xd1c1ba4a2b856e))) (q (q (w 0xf5c1e88622945b 0xf5c1e88626945f 0x1ddc00889d09463 0x28ce200874693a3) (w 0x226a51ac4c509b5 0x250c0b288f302c2 0x12842cc877682cb 0x2ac05381a8946f)) (q (w 0x28de24e8a369473 0x13ba51dc3a50df9 0xa0c50e4a3d835a 0xa041b6428384fa) (w 0x2ac43682be943b 0x3a251fc24f0496 0x290622f845902be 0x1342521c3cd0829)))))))) (q (q (q (q (q (q (q (w 0xd1c1264a4582c2 0x27f613589fc948f 0x168a524c9f10e09 0x27fc20a4a4b8802) (w 0x293600f827693ff 0x6da527c0cf0365 0xb842244a5181a2 0x27fe4ff8a5385ca)) (q (w 0x90c12082930e01 0x295e06c81be94ab 0x116a52cc3f706d5 0x1494466c459119a) (w 0xf2c15883c494b7 0xf2e18f8424878b 0x16c43e64a5d87e6 0x16ae2d588148f9b))) (q (q (w 0x297e03280310c7d 0xea530c52b0f99 0x5fa531c06b0012 0x14c41184a658266) (w 0x29942be4231842a 0x75c03f4a65847a 0x29a6012828c94cf 0x29ae1b7837107d6)) (q (w 0x25424d1c5b71345 0x144c2d549518046 0x20562d6881494db 0x22e2118c5a90461) (w 0x16cc29f4a6f8b52 0x20341b84a718a22 0x29d6289881494e7 0x104253bc31b09c1)))) (q (q (q (w 0x121c4124a79879a 0x2536128894c94f7 0xdc41b782fb0519 0x112253ec529068e) (w 0x1642135c4b904d6 0xf343ec4a7f896e 0x1aec23686c28fb3 0x57429a80ea9503)) (q (w 0x13c427e84389507 0x12fc2a887ec950b 0xd842c8858f05d2 0x2a260bd8232950f) (w 0x232a545c91f0efd 0x10b421a48cb896a 0x2a3e19f8370951b 0x38c264899b1025))) (q (q (w 0x2a4618a84e09337 0x2332549c16709b5 0x2a56293847b085a 0x8d254bc4bd0b15) (w 0xbac1784a998266 0xbc625e826905d7 0xd5254dc5e10c4d 0x7dc42c4a9d867e)) (q (w 0x2a7e4d2823290b3 0x23aa550c5ad0b39 0xdfc1a74aa38a92 0x28c0d94aa586f2) (w 0x152438f4aa78142 0x2aa62d785b50e46 0x16dc2104aab8842 0x2abe06581b6955b))))) (q (q (q (q (w 0x1c12558c3a513e1 0x17411f4ab386a2 0x2ade5588704956b 0x91455cc18309dd) (w 0x20d43914abb848e 0x2afe25a8a94957b 0x252560c5b10841 0x1082561c59f02c6)) (q (w 0x225a562c38d071e 0x2b1e120824308e6 0x29261a583a71491 0x2b2612282431069) (w 0x2832565c307083d 0x14642bb4acd8a66 0x2b4607c845a959f 0x2b4e382839713e1))) (q (q (w 0x109417cc2f90129 0x90c23c829495ab 0x14cc1b84ad78482 0x4e609c80c095b3) (w 0x2b6e120824506a1 0x272a3e5c5330f95 0x2aaa56ec2470486 0x11f45204aab87da)) (q (w 0x2b861fa859e95bf 0x15e2571c4030b3d 0x12bc28c855503f6 0x2b9e2f080b695cb) (w 0xdc2574c4890a85 0x15f2575c36f05f6 0x2b243864aed895a 0x2bc6558870c95df)))) (q (q (q (w 0x8ea579c5b70a85 0x1ada57ac1670402 0xe5c20f4af795ba 0x2bde2448af695f3) (w 0x11ec38886e908ca 0x2bf629488d495f7 0x150257fc4b708a1 0x2c06294836f09ee)) (q (w 0x16b4581c9530e45 0xf3429485130a76 0x234438f4b019602 0x234657d85291602) (w 0x1164072830109a5 0x117a580c36d08be 0x1c44144842d0046 0x14a455a8afb11a2))) (q (q (w 0x2c16004807e91a3 0x14f629385130a79 0x2c1e122824306c1 0x2bde388846915ed) (w 0x75c03f838f1581 0x2bdc29d84fb0af6 0xeec28885b70012 0xf3456041d78e1a)) (q (w 0x1c1438682430f5a 0x2520ebc1d715a6 0x1fc1f9804b03b2 0x27c438283b9001a) (w 0x2438a8397071a 0xfd458149f18e1a 0x1c7c4f88421079a 0x1c4438685b703ae)))))) (q (q (q (q (q (w 0x29142ce41d78e12 0x2bfa4f8c5250b32 0x291606582470486 0x1ada560caf30e19) (w 0x1c04560848d148a 0x234449d871103ae 0x27c2522c6e9156a 0x121c29d84f314ba)) (q (w 0x2914391852507ea 0x1c340eb87010b6e 0x24ec37488d1156a 0x90c234889683af) (w 0x144c177453b8482 0x14ec3808abd0a4a 0x2b7229dc2450486 0x75c29d86b708d6))) (q (q (w 0x2344384893b0e22 0x1e9c11941d78dd2 0x90c43484208a77 0x3844ac4869848a) (w 0x15f2468c285085a 0x16d4210495992c6 0xbc56b86b692c7 0x29160c188c293e3)) (q (w 0x27c64f880310e01 0x268255ec323083d 0x27c438d4ac1896e 0x10e20ebcab503ae) (w 0xfcc20f49f1885a 0x1f4e2da87d2956b 0x2b4e12082430529 0x90412280691565)))) (q (q (q (w 0x2b7656d87049567 0x2bde17a82f70b3d 0x21a64348aab0e11 0x15ec555c1e10341) (w 0x1c8c2a4871f0a36 0x2aec2a3818310d2 0x1b4455d8add1552 0x1c7a434c6e91566)) (q (w 0x2b7443483bb1186 0x2acc36886e90306 0xd54282857690d3 0x2aa628d82d105aa) (w 0x12ca559c31909bd 0xd141b74add827a 0x2c0e033823e95ff 0x229a584c4830a81))) (q (q (w 0x2bec2a14b0b825e 0x2bbe4348aee95f7 0x21a438688cf156d 0x2bec2d2871f090e) (w 0x2ade57787230a4a 0x209252ac46514a9 0x1c0418a8a550a4a 0x1c8c55b88690e1a)) (q (w 0x14a44124ab795de 0x295455bcab70e12 0x2bbe4348af094ab 0x295455bc487156d) (w 0xc5455b870094ab 0x2956434870d14aa 0x2c0a55bc3470f95 0x1c3456387010062))))) (q (q (q (q (w 0x2bc652a871b10d2 0xf3457dc21b0121 0x2c36017823e9607 0xe5c578834d0e09) (w 0x1c12578c241048a 0x2bbe38f8aef00d2 0x1c6c4348ac70e19 0x200411f4b0f94aa)) (q (w 0xcfc587870100ce 0x1c3438f8ab10e0a 0x13c4462480190d2 0x1c14578833f1002) (w 0x21a4386871f1562 0xd82400cb0f0e02 0x1524558c7231606 0x1b4440087091576))) (q (q (w 0x914121871f15de 0x2ac2374c6e903ae 0x75c1228243106a 0x1c320ebc8690e1a) (w 0x200638288691492 0x2004524c2611539 0x21a43868ac70e02 0x1ba428c8a550e36)) (q (w 0x75e57881d70e12 0x1ba61a283f906dd 0x65c1a387cb0d71 0x200628f83548d73) (w 0x10ca434c1970385 0x142421c81398272 0x2b5c3804a5589ee 0x2c3411f86b70062)))) (q (q (q (w 0x9141a8870500ce 0x248c38d4a9d8482 0x1c8a491c1d7153a 0x30c25b81bd042a) (w 0x91c121844d0892 0x11f4232871103ae 0x119456947119246 0x1c0638889230e02)) (q (w 0x71a211c3070845 0x14c445f47118a6e 0x14442d2853e917f 0x2a762d688d89247) (w 0x702558c2150379 0x146c1aa4abb8a1a 0x169c3cd4ac78776 0x37c0e14ad38776))) (q (q (w 0x8c0128a7295af 0x14dc46a4a738a6e 0x2a6654c87d691ab 0x1142577c1370181) (w 0x1ec0ef44518186 0x77e424881280f7 0x1d0400680110c85 0x2bc603286429093)) (q (w 0xdb41b78289148d 0x5642694b038a66 0x2f40c881a8961b 0x1f860ba87e08323) (w 0x1162587c535037d 0xde41554b118a5a 0x14d42e74b13859a 0x80c10287ec8b9f))))))) (q (q (q (q (q (q (w 0x11340a580d2962b 0x10b438340d38892 0x9ae234826a962f 0x320ecc1d900fd) (w 0x47258cc31f0646 0x15ec2bb813d03aa 0x7562d081bc827b 0x29622d0c51f1491)) (q (w 0x23a524c52f068a 0xc0c1ba41d983b2 0x170252cc04d050e 0x69c0c18187002e) (w 0x11fc58b45c18342 0x1f561dc87d49637 0x178403789cf016d 0x2c762fd85f70b92))) (q (q (w 0x2c7e0b1830509a1 0xd92590c50712d5 0x2c8e03781b7003e 0x1132592c2e104f1) (w 0x84452b4b2784da 0x2940508b2694af 0x2ca625b844a964f 0x11ec34e80a50142)) (q (w 0x14ac46e84651657 0x23fa596c9850d5e 0x2ca434e4b2f87aa 0x19401786369653) (w 0x18de03286369663 0x19ea490c0e31241 0x2cb43538b3108ea 0x14d459486ae965b)))) (q (q (q (w 0x28405289bd0a62 0x1f441b140a1965a 0x1f46016817e814b 0x18dc0fe8155005e) (w 0x7e42da823d046e 0x1f8406d81009653 0x1a7405e8191023a 0x12bc23a84670cf6)) (q (w 0x7e428e86a1013a 0x2fc453409d88ca 0x8040fc823681b7 0x1a860508683154e) (w 0x256a596c201154d 0x1a824adc0bd0916 0x10b45064b338b52 0x2cd61658292941b))) (q (q (w 0x220259bc3970821 0x5f432e8b398132 0x7e459486990466 0x2cf60b382329677) (w 0x162459d867b136a 0x1abc0fc8aa70402 0x2a9e05086831666 0x5f426f831b0cb9)) (q (w 0x26d433d465d82ce 0x1a0a32ec1670cba 0x197411980a1165a 0x2ca434c81f9154e) (w 0x1a3404e895a8143 0x1a9c23a84730cf6 0x1a8428e81f90b66 0x145c3f7409d8142))))) (q (q (q (q (w 0x14a424485408143 0x1a0e16c82648cbb 0x1a862d1850506e9 0x1aba4adc5ad0141) (w 0x1504232895b1656 0x23fa4adc5290a2e 0x2c9c34649b5879a 0x119423d84870d3a)) (q (w 0x256c34a8af3154f 0x256c5538694964f 0x2ca62a48b2e954f 0x162c47f8abf0d39) (w 0x15241ea858a957f 0x1aac2a48abe9657 0x256c34a83d5013a 0x23724adcb270d32))) (q (q (w 0x2a9c4ad86af0a4a 0x256e18b884c8d5f 0x1aac03488ed0d21 0x14b42ce4aa7813a) (w 0x18de1448636957f 0x1a44593c3a510c9 0xf34034809d0d56 0x1a64299863706d6)) (q (w 0x1a3231bc5330f9e 0x1aaa31bc6370f96 0xcfc348809d11fa 0x1a5204ec6370662) (w 0x64204ec09d154e 0x104231bc52103e6 0x1a4618a868d875a 0x2cc433d846f13f1)))) (q (q (q (w 0x1abc353809d0d3a 0x19ee19a84ee813b 0x68a34ac4b509b1 0x27433f809f0146) (w 0x27e2448af2813b 0x109a051c3a313b1 0x139441a467f85ea 0x248234cca1105c2)) (q (w 0x854537469d8a6a 0x14a453846a78a62 0x1abe21687c68d57 0x18b23e3c3bd12b1) (w 0x91c312462d848e 0x18a612386288c4b 0x18aa215c2470855 0x16a4572462b848e))) (q (q (w 0x25660348af09243 0x2332491c5251245 0x147c46248cd8a4e 0x27e61698aa893b3) (w 0x2a3a508c5251541 0x14743e94a8f8a6e 0x2a862498b128fa7 0x1aba0c8c5210321)) (q (w 0x2453e46af88fe 0x1916249864494fb 0x23da4cdc5351335 0x14cc52c48f78b6a) (w 0x28ae1568a2a94b3 0x1182178c3db05e1 0x266a22ec45d09fa 0xc2c1784461844a)))))) (q (q (q (q (q (w 0xe641d182aa85e3 0x252e4a58a809337 0x16ea540c62909dd 0x14c44fb45bb813a) (w 0x72c0e681b293ef 0x2a9e1368448839b 0x2aa62aa85a9157d 0x2afe2aa85310a1d)) (q (w 0x1df2572c4e9069d 0x2bc637286fd130a 0xf82589c00900d5 0x1dd4596c5f90c6a) (w 0xe7c1a647238e46 0x2742e685bb0556 0x1b40c581b6965f 0xebc442834c9663))) (q (q (w 0x2cce0a584c4910b 0x20da59dc11f0171 0xeb44104b3f8132 0x16542c9850e9683) (w 0x165626485a28b27 0x14b4231849d1209 0x1cc44d28668920b 0x4a5a1c3150636)) (q (w 0x2d16339800d0022 0x20f233fc67f0841 0x95c41f4b478b4a 0x159c252834f06a6) (w 0x52c26f4b49813a 0x139454b4b4b8282 0x244e10d8912969b 0x136426f81250c89)))) (q (q (q (w 0xcf61bf833c969f 0x6d40d9801b00e5 0x2d46012836c80e7 0x242629982811211) (w 0x2d4e2a783d90b15 0x2741ec83db0fd9 0x2d5e2d389f696ab 0x2d6620a82c50825)) (q (w 0x1b4a48ec09d1239 0x27442046d3813a 0x1e04e80069083 0x20fa2dfc09d0b7d) (w 0x2742e6483f813a 0x170e04e85c28b9b 0x17ea2e4c09d0b91 0x2742fe45fb813a))) (q (q (w 0x17de04e85f68bfb 0x17ca2e3c09d0b8d 0x27408445f3813a 0x1fb604e87ec8213) (w 0x2a1a4f0c09d13c1 0x27458a4a87813a 0x170604e85c0962b 0x35204ec09d1639)) (q (w 0x283258ec5c90bde 0x11fc22d4a0d88fa 0x2d7621680df16b7 0x2d7e39a83170ced) (w 0x2d8605b85c90bc5 0x16425a3c525168d 0xc5426f4b6387b6 0x44006865896cb))))) (q (q (q (q (w 0x17341554b678eb6 0x6dc275844a96d3 0x2db61a38a2296d7 0x155445c84f10aed) (w 0x1404242845a96df 0x2a44454b718a16 0x18c1c8807e9117 0x143427f81c080c7)) (q (w 0x2c0c146836c8723 0x162c17184d896e7 0x9a41b04b75897a 0x16fc3ee4b7787b6) (w 0x384144845e8fbb 0x3644304b798a66 0x2302389c1bd0e26 0x87c2d148618762))) (q (q (w 0xb6c16a841e843f 0x2df61298b6896f7 0x1be256bc53515ad 0x37c2314b7f8426) (w 0xca44ea84269703 0x13c422d4329845e 0x94421b843301f2 0xccc194817f06a2)) (q (w 0x44423e8acd0e9e 0x127c24d8117093a 0x126c25089948653 0x1e741f68a20932b) (w 0xe5c1e687830eee 0xcb45c1c427084a 0x2e1615e82b90566 0x2e125c3c2650865)))) (q (q (q (w 0x26543b983290402 0x2e1a194c22f0456 0x2e1624f849b0566 0x1dcc19480511705) (w 0xaf415c82b3132a 0x146115822f0402 0x20841e881e50fd9 0xbb438a8491097e)) (q (w 0x1ddc2968a368653 0x129c20883cd0652 0x116a194c3a5094a 0x26543b94a378186) (w 0x2d0c5b284e10652 0x8bc08d86a502ce 0xae45b387310456 0x1cc423982bd0566))) (q (q (w 0x2d72194c93b0ede 0xe941a74b438a6a 0xe942be87729707 0x1d3a5c4c49b072e) (w 0x2e2423e8acd0f3a 0x12740288b670652 0x127c15e82b90566 0x1e0a028c22b045e)) (q (w 0x80410d877707aa 0x128428d85788653 0x941454acd8936 0x84c52286f89713) (w 0x1443a08acd0ee6 0x2112028c22f0456 0x3f4568484584a2 0x1162566c49f093a))))))))) (q (q (q (q (q (q (q (q (w 0x1274568c45b0056 0x1a43704b8b893e 0x6a25c7c051171b 0x1b1c07880af0a42) (w 0x1b840b380c301f6 0x14842874b9188ca 0x2e4423182890692 0x127425080091716)) (q (w 0x2e46370849f057a 0x1284287805f0c21 0x8ac5c88521093e 0x17e5c780510dc2) (w 0x2e46313861d04f1 0x15e43a788ed0ee5 0x128402f84f10a66 0x1d04115822f0936))) (q (q (w 0x1894313405f971e 0xf6427788851727 0x10fc38a84910666 0x1e0c2a4858d05da) (w 0x28841448374972b 0xacc3c183cd172a 0x2e5610082bd0572 0x2e545cbc21b0eed)) (q (w 0x14340c08b8f0e82 0x8ac27c85790ee6 0x140424d822f0942 0x17c0c9861100be) (w 0x15e2028c0510dc2 0x17e24d84a10a3a 0x64e03488ed0e81 0x6ca221c4430365)))) (q (q (q (w 0x64c3b94b8f8196 0x2e56115822f00be 0x6a430880fd0fa1 0x150c29f850100ca) (w 0x8ac08b81110a2e 0x32c07a40fd845e 0x1be4363894b0fa3 0x18445398031005e)) (q (w 0x1dbc5ca8a2100ca 0xae4159816701fa 0x3f60288765057a 0x2dfc4a5c183171d) (w 0x2654522877296ff 0xe44ba8730932b 0x1be410a877712eb 0x59c0be8b45132a))) (q (q (w 0x8bc15e82b90566 0x1b8402887650456 0x2dfc363422b81fa 0x1443b282010456) (w 0x10ca028c0fd0dc2 0x127c24d82610a3e 0x8ae04c88a081fb 0x105a117c0af1229)) (q (w 0x11ac07a48a18132 0x6f437c49158d8e 0x245406180cb132b 0x2456363805102ce) (w 0x2e125bfc52914f5 0x123a5c2c51303b6 0x126c21a843b04c2 0x1fb25c7c51f093e))))) (q (q (q (q (w 0x14942cd4b95894e 0x19c3084b998b5a 0x2e7627884349737 0x1be45cfc1e11125) (w 0x29bc27885310af2 0x1274028849b0b52 0x16a402f4ba18942 0x2e8e08b87731222)) (q (w 0x10ec245806904c9 0x126c15980bd086a 0x122c07e4ba5893e 0x2e9e555823681fb) (w 0x2e943708ba98306 0x166c27885310df2 0x1b825d2c4a1093a 0x1fb403481890342))) (q (q (w 0xe941cd85670e82 0x2d9c38a84910822 0x159e15e82b30572 0x24404a8b050099) (w 0xaf415c811b022e 0x12ec25c8567079a 0x13843e084a5094e 0x128424e8b990ede)) (q (w 0x2e942d78b670636 0xacc15e82b9168a 0x292e2978a4a8acf 0x1ec4582c7a10381) (w 0x159c37c853103aa 0x5f40b382bd0572 0x2e643b78467122a 0x159e250849d00a2)))) (q (q (q (w 0x1dcc5d18ba10dc1 0x16cc57445678ace 0x2e165bf8b848f63 0xaf415c89751689) (w 0x5f40b387770566 0x2b322b3c567122a 0x126c21b843309e2 0x244402f4915893e)) (q (w 0x10d202fc773022e 0x126c08889758182 0x2b3622d84f1093e 0x11d439880390d8d) (w 0x23343b78ba188e6 0x127424f85670eca 0x116407c8b9c974b 0xc64149826708ba))) (q (q (w 0x245412880390e62 0x1d9424f849b093a 0xae40be8b450ace 0x24565d282b3057a) (w 0x13e45c581c101d1 0x3c4057843509e2 0x1b1c24d81170186 0x2e9448a8acd093e)) (q (w 0x14424f849d02ce 0x24560ce85670eca 0x13ba566c46501e9 0x1d40484b8b8b0e) (w 0xcec1b1805b079a 0x94c14a4b9d80da 0xdfc19e827b0c4e 0x163c25e84ef06b6)))))) (q (q (q (q (q (w 0x80c50d8551036a 0x1c21e862d0c42 0xcf62e185c90b9a 0x1541bfc02d0c21) (w 0x2cc23e8731067a 0x2b3406480f70162 0x1d9438a849102ce 0x5fc0c184650ace)) (q (w 0x45c08889150d8e 0x11f443e8730867b 0x24142d7826716ce 0xcf43bb852d0b36) (w 0x1a9424e84a10222 0xaf415c82b30236 0x159c3b28051093e 0x1444ca86c7122a))) (q (q (w 0x18863fd8610867b 0x2b323fdc1ed0ee5 0x59c363833d0186 0x1b41b1433d922a) (w 0x2b362968a6e932b 0x1d9448a847f0679 0x25dc370433d8ace 0x159c3b28051067a)) (q (w 0x2456032861080a3 0x1a9635280650495 0x1b825d2c33f0f9d 0x1a9601286a5067a) (w 0x24425c6c33d1719 0x1dca4a3c1e1128e 0xd3c47683970afe 0x1ddc3a78333128e)))) (q (q (q (w 0x1284278852d0a66 0x15fa5d5c49b022e 0x17c2da851d0786 0xaf415984a10ee6) (w 0x8c0744bad8936 0x2eac231845901f6 0x127419e80510dc2 0x159c3b2849f022e)) (q (w 0x1465c687410d4a 0x126c250851b0aed 0x159e19f8ac6867b 0x2e02352c80d06dd) (w 0x2e0624f849d0a6a 0x16625c6c33906c1 0x63c0e14bab87ea 0x13e40df4baf8a56))) (q (q (w 0xcfc29b87ce9763 0x1f7e2df87de9767 0x2512545c26d1515 0x2a2a13ac27500de) (w 0xe7c2b449458196 0x14c40df4bb58a96 0x13c428081a8976f 0x2eee015828c9773)) (q (w 0x1fb25dec0af033d 0x14945d54bbf8976 0x15aa5d5c49d0942 0x2cac3b94bc18a92) (w 0x23343b284b70b66 0x127c24e85b70eb6 0x2f0e2a185ad0eee 0x2e165e18b850e9d))))) (q (q (q (q (w 0x1cc44c3c0cb130d 0x119424484870d8e 0x1ddc37c874f170a 0x29c4292852b0a52) (w 0xdfa5e1c93b0eca 0x2e5c5cc437f80ca 0x2e6624e84a10eee 0x46c08881ff0469)) (q (w 0x2ca45cc423580a2 0x1dcc5c2847b0eca 0x1fbc3a74b299786 0x1dda594c5131652) (w 0x32c4cc4b999756 0x3ac00483489333 0x12840c78baf0a1e 0x122424f82bd022e))) (q (q (w 0xd262898b8508f6 0x1be41a482130469 0x1fbc3a78b991332 0x2f0c594875b1202) (w 0x1d9424486c70a26 0x2e14243873108f6 0xd260658970846b 0x1ddc37c89870e9d)) (q (w 0x8d4292852b0a52 0x1d9424486c708ca 0x2e14243873108f6 0x1dfc2748aa6846b) (w 0x26661e68930930f 0x29f43088b2996a2 0x1d6c25b8b2b0e9e 0x8d42d687770b6e)))) (q (q (q (w 0x1dcc23d8765090e 0x104211acb851786 0x2e6618a8b8587aa 0xa325d5c3c706a9) (w 0x2bc21d4baf8052 0x2f164df874e9787 0x67a5a0c1e11681 0x13042c54bc7830a)) (q (w 0xe7c5124bc987ae 0xa641648416944b 0x2d341b04bcb861e 0x62c2774bcd85c2) (w 0x2f460a380f4979f 0x2f4e2fb80c90b85 0x15fa506c5331419 0xde42b44bd58a32))) (q (q (w 0x7942b54bd78a96 0x2e025ecc7ed0a9a 0xcf25c0c76504ce 0x12fc2fb433d8776) (w 0xe5c0f0857c97b7 0x1fb25eec34f0342 0x37c0de4bdf8242 0x2f8e09284d897c3)) (q (w 0x292c3bb4be589be 0x2f9e109823a9497 0x105a5f4c9111759 0x2fb61898beb8756) (w 0x12942b482c509b1 0xb8c173829297df 0x12dc494879097e3 0x1dcc2da805e9253))))))) (q (q (q (q (q (q (w 0x2fce03f808e80bf 0x17a442c3331109 0x2d44308405f8326 0x17c3a7806507de) (w 0x2fd618c8b4a80bf 0x1d025fbc4f70f9d 0x1846308806710c2 0x2f9e2da805117cd)) (q (w 0x60c24d833317b9 0x2fe644986e097bb 0x13c45fb4bfb80be 0x1d3c5fd81e10af2) (w 0x1d045f386f917ba 0x126c25085b5067a 0x184219ec05f0dc2 0x8cc0f081bd0046))) (q (q (w 0xcf43b980510426 0x1be2308c05f0dc2 0x1dcc0f6861117f6 0x1d6c02f86e1067a) (w 0xcf6017891480bf 0x6f4308c0c3089d 0x2f762d787f28eb7 0x1443c18b411355)) (q (w 0x2fa402f83d500be 0x26ae3bb811700d2 0x23fc5f3c4e30895 0x30c3b28be9896e) (w 0x17c1ea81bd17c2 0x29fc5c0883497c3 0xf545f082010f12 0x14d45824b8180be)))) (q (q (q (w 0x2440de802701d6 0xaf408b8213012a 0x2e74059809c960b 0x60c38a8491029a) (w 0x7a410282030402 0x224c3bb89ab0dc2 0x15fa248c9ab0dc2 0x12845cc8397173e)) (q (w 0x1cc45cec05f0936 0x117423184f108fa 0x30c41a876504ce 0x20ec3c4894b0ee6) (w 0x2c1437c84910f06 0x101c202849f093a 0xf541ab82bd0572 0x26ac370805f0eee))) (q (q (w 0x15c45ce44918d8e 0x144119823b0b72 0x2e0437c80390e62 0x1ddc4d586e10922) (w 0x15c611a805f080e 0x99c5f0c4f108c5 0x30c41a8765173a 0x20ec3c48a7f0ee6)) (q (w 0x12742b882010652 0x1be401c8731093e 0x26ac37084911702 0xca602f877707aa) (w 0x1b840c08aab0465 0x14410a89850f8a 0x64c5d144918652 0x170a0c9c3290dc2))))) (q (q (q (q (w 0x5a407a457180de 0x2e064f081a09357 0x12445cec8930df1 0x1443f944918326) (w 0x1dcc0f684909747 0x64c1948ba30b52 0xca657385f68327 0x112a13ac0d104e9)) (q (w 0x682248c147029e 0x1c2ea4ae78302 0x2b9c3704ba380e6 0x1d3c29b81c50382) (w 0x2d045254bf78326 0x127425082331222 0x1d3c02f8051022e 0x1be45fc8a4b8326))) (q (q (w 0x22c25a0c20117ee 0x19cc03487410132 0x15b21bfc05f06fe 0x21ec3984673874a) (w 0x14cc23182670502 0x20ec4a580c30eca 0x1d3c02f849f093a 0x22a40d048b18326)) (q (w 0x1be45fb82150eee 0x1b843638b411162 0x37431048b186fe 0x2e741098537037a) (w 0xdfc37081930e9e 0x14cc4dc437f9162 0x127406180cb0eca 0x1e0c5cb449f893e)))) (q (q (q (w 0xdfc0f08069175a 0x1dca310ca4b0402 0x12841e181ed17aa 0x101c24d82bd0566) (w 0xd2c159c1e100be 0x1dce1bf86210dc2 0x2e3a458c12b09c1 0x1f2c11a81110182)) (q (w 0x1d3c3b98741067e 0x2192088c6210326 0x128428d857f072e 0x1cc43fd805f0936) (w 0xdfc0f081110937 0x1dcc3a086210dc2 0x1fee1d384108223 0x1dcc3a080390935))) (q (q (w 0x1884370837f03c2 0x11343b241118222 0x6cc133828109d6 0x64c3a7849f06da) (w 0xdd21bfc111079a 0x64c5e2449b8a1a 0x127425089ec893f 0x4441e681930e9e)) (q (w 0x1ddc4a38232893b 0x1460288117093a 0x13b419b82571745 0x64c38a834f06a6) (w 0x245400c805f074e 0x144100837f0e62 0x146363849f0df2 0x68208bc3cd1609)))))) (q (q (q (q (q (w 0x1be4159c1830566 0xd2c02886e1022e 0xa404740518222 0xdb40338b9b00fe) (w 0xaf408d80510e82 0x4441e681930e9e 0x45e05b814c80a3 0xa3208dc33d00a1)) (q (w 0x6f41ba80df0072 0x14dc43783310426 0xf340c9874f0572 0x17e028805f0222) (w 0x46c370834b0565 0x1be43fb805e8237 0xa3202fc0510236 0x14cc01782b901fa))) (q (q (w 0x1d0419f836d06de 0x64c3a7805100be 0x1dbc5d08111079a 0xb8c26f4051846a) (w 0xfd45ab405f85da 0x44600b80f681fb 0x13ba08dc06f0b99 0xba4498419386fa)) (q (w 0x1dac4bb86fe846b 0x14740fc89c50f52 0xae60e7818c8567 0x35a15ec5351379) (w 0xcf607980f70282 0x3ca1bfc3db0565 0x86c554449d803e 0x2e4082818c893f)))) (q (q (q (w 0x15fc2a3858a8943 0x3d408180d68c43 0x2e619e8b3b0172 0x163206bc1670471) (w 0x13ba363c551088e 0x178c05c46398c72 0x1b862df85c90bd2 0x32c3e88b3b01e5)) (q (w 0x1c5609084e08df3 0x1cc637e87b50dfd 0x1d060798b3b01e9 0x1daa34ac6950b3d) (w 0x1d3e0e185350a62 0x1b9436d80fd0dcd 0x111c19e40fd8d9e 0x281c17487ec8ecb))) (q (q (w 0x1d923b7c2431262 0x90c1558b4f0be2 0x53c3b7476581e6 0x22da3b7c9310f06) (w 0xc43254773829e 0x177c2f580b88eef 0x1d0245bc5f50c4e 0x2e248ac4ef035e)) (q (w 0x10ac31485df0be2 0x13bc1be88b68857 0x10ae37080590856 0x18a42f1837d1229) (w 0x13bc30f862c8bbf 0xaa6154837d04f2 0x9b406588470b75 0x95c1348b688c53))))) (q (q (q (q (w 0x179422287408dc3 0x1641be861909de 0xb242dd885d04b2 0x5c418e48b7803a) (w 0x1d9607b8765063b 0x111c5a985f50c5e 0xb2445b801701e6 0x9cc1368785003a)) (q (w 0x2e2317c33306c2 0x184c30c85e70bca 0x12ac26c45e784b2 0x9e459282e902de) (w 0x17a42f7863b0c3e 0x179c00b80f7067a 0x95c134842a8bcf 0x7416483330bce))) (q (q (w 0x1e1419983610c5e 0x2e441748b628857 0x3cc0d881af0552 0x1b431485bb002e) (w 0x177a154c2c9003a 0x95c37085cd0b92 0x7403686290666 0x5bc54345df8592)) (q (w 0x10ac2ef82a88bcf 0xaa63c2833306c2 0x1d843be84fb0fa5 0x1cc40c789850386) (w 0x1b9c55886ce8857 0x9b4159442b8856 0x185c12c8af101fa 0x3cc00b8b3b0bc6)))) (q (q (q (w 0xe5c21580c301ea 0x16d411e42b38592 0x2f743be461983f2 0x1ed43b046298c32) (w 0x18a6314875f0c5f 0x1b9437383f512c5 0x3dc0b386290db6 0x1b42ef85bb002e)) (q (w 0xe5c38082a90566 0xccc1b0801d0592 0xd3c1a888ed0f0a 0x15643ff42a98666) (w 0x16d430c81a9046e 0x1dc4159c1f90fa6 0x13bc290818111fa 0x126424b87590dbe))) (q (q (w 0xccc1a783970552 0x31c3f642a980a2 0xc03845df84e6 0x1c044cd885d0bb2) (w 0xaa231dc3990592 0xaa6199834f074e 0x1cc65f4897b14fd 0x8da3e9c0e708bd)) (q (w 0x70242fc57b10be 0x22de27d8547142a 0x82c10880a90239 0x245602881c10386) (w 0x26e624c849709dd 0x1f72482c42d1209 0x1e141998361003a 0x4840d349bd8e02)))))))) (q (q (q (q (q (q (q (w 0x153c1554a158162 0x292e2c8858f05d2 0x9cc25b8b5310b9 0x80c4054a8784da) (w 0x2c42dd843d0dc2 0x740c1806d029a 0xd44164878506c2 0xcf2405c333069e)) (q (w 0x5042fb85eb11fe 0x3cc27381850242 0x2aa60d181a701ee 0x534405c0b31015) (w 0x2c961098236960b 0x163c31281cb0bed 0x15ec2a384ef11c2 0x2c40f08a870a32))) (q (q (w 0x26f40c381a30342 0xe5c2da83610e02 0xccc1a783510592 0x2cc5544b3b940e) (w 0xd8400e8a071676 0x202a554c3330f0a 0x2aa40c1814d1372 0x2822405c7010666)) (q (w 0x2c421e4aa98406 0x202c1544b3b8306 0x197c257843a9017 0x84c5438757085a) (w 0xd8438080af0166 0xd3c1a882c904a2 0x1d6428c86f30666 0x25ec4544a8780a2)))) (q (q (q (w 0x1bcc54381a301e6 0x202c3ac8701160a 0x7943b7480b8552 0x30c07a476f873e) (w 0x84c11981bd02ce 0x6840f0876f0dfa 0xd441648361030e 0x1dc23b7c333069e)) (q (w 0x177a454c4951262 0x17dc2f5833d0742 0x3dc0c28141142a 0x2cc4bdc1a301e6) (w 0xb243c28361003a 0x2856199834f06a2 0x61c0d180b10edd 0x22a43808a15137a))) (q (q (w 0x202c15488a9160a 0x72c2c7476f8e02 0x22bc3b7480b8aa2 0x3d40a584dc8edf) (w 0x6142fb84dd82d2 0xdf41cf84ef0956 0x9b437082910c5a 0x170c2e485bb0c8e)) (q (w 0xccc05980b10b9a 0x1c044bd82c90e02 0x741a783510592 0xdf63c2833306c2) (w 0x22a6134826d1725 0x9a445486230c71 0x25ee31684ee8c73 0x184c30b82730aa6))))) (q (q (q (q (w 0x78c31c825910ba 0x61c0d088fd0742 0xb24380837d0006 0xccc1b0834f06a2) (w 0x14c40c087c286fb 0xdf437b87751372 0xdf63b783330552 0x154e29882151171)) (q (w 0x18e60b781690bed 0x2f1a3b7c5190f65 0xc7426c47b383ca 0x1b843168192863b) (w 0x26e41a783510592 0x64e13683330306 0xd3c1a882c90b75 0x14642ba843a937b))) (q (q (w 0x2a1e059814c942b 0x172419981931379 0x1bc0368701150e 0x2d062968912960b) (w 0x1d8436d87b50ebd 0x282e50586de96af 0x15a25a0c5af1681 0x2c141544b8f89ce)) (q (w 0xccc1be878506c2 0x94c13786e08553 0x1b864fb86f286fb 0x12741b2801b01e5) (w 0x2c160ea8094893b 0x1d825cbc2cb09c1 0x2bbc21d46e18dc2 0x26bc5cb82aa95df)))) (q (q (q (w 0x14c410a89d2972f 0x614420844a9737 0x2cc05884eb030e 0x12d40d381a10dea) (w 0x167c0f085310a5a 0x2c123b7c76f13a6 0x1bfc39182df11ee 0x1b844e2876f0d62)) (q (w 0x1b8602883cd0e02 0x244c391c5070f85 0x1df437e875f0a62 0x1b8616483970dc2) (w 0x1dd43b882310ded 0x1d823b7c0510d46 0x1d7a3e1c5a90b6a 0x1b843e1877d0b5e))) (q (q (w 0xccc1a78351154a 0x2a40df46e18ede 0x1c8c2d141bf8156 0xccc43786e08e47) (w 0x2a44c946e18552 0x84c11b8153037a 0x108c26c476f80a2 0x108e24984950eb2)) (q (w 0xf343b789630de5 0x7a40d3476f87aa 0x12bc4d84b058162 0x264c29a865f0382) (w 0x254013815d01d6 0x1a6c28c8213037a 0xe5c3b785b50de6 0xf541e68333069e)))))) (q (q (q (q (q (w 0x1b8602886e10552 0x8ca211c5b50845 0x262c07a41338266 0x7040cb864a8edf) (w 0x9c0ae80eb0a6a 0x1bf410981bd012a 0x1b8615483cd0dc2 0x18b202dc06d00b5)) (q (w 0x31427782ed089e 0x27431981930556 0x17244de85cd1676 0x78c041805b000e) (w 0x2a9459189b9150e 0xd4416481830342 0x5340588333069e 0x64e28c8438800f))) (q (q (w 0x32c4a58589089d 0x26c62c38a808c67 0x2a060db81b50196 0x1b841548701000d) (w 0x14c410a859c800f 0xccc47e80068dc3 0x1644b780b8800f 0xd925cec2590b9a)) (q (w 0x174c03883e10d8e 0x17bc19e85f90c6a 0x1b1e07987010c46 0x10241b28447169d) (w 0x3cc19e86c70c76 0x5c12b818d0572 0x17bc3098b9d0006 0x188c2fa82ab0bc6)))) (q (q (q (w 0xd441648aa50e02 0xcf20c6c333069e 0x1f742ea80170bda 0xd94224805900e2) (w 0x1c040c682e705da 0x166199835109d6 0xa5a0c6c5e30941 0x188c12c82e705c6)) (q (w 0x424e818d0c2e 0x2a941648059000a 0x1c04199834f06a2 0x1d62002c0070552) (w 0xd3c1cb83a70846 0xaa43b883cd0666 0x12dc4bd4005800a 0x185c2f140598b0a))) (q (q (w 0x6c14b874104b2 0x417382e306ca 0x1d0400d8364831b 0x188c42e85e304de) (w 0x2220c6c001031a 0x81c08281cb007a 0x31c02b84e30b1a 0x1d041b284490136)) (q (w 0x2d3c14883190172 0x178c2e6885d00b2 0x1774311860d0bde 0x18d41f085f50ba2) (w 0xb240c682ab0bf2 0x2a941a787011372 0xd9201ec33306a2 0x5c12b80710eca))))) (q (q (q (q (w 0x18c42e9803d0006 0x26e4164818d0bf2 0xd44552834f0e02 0x9c541403d8666) (w 0x1c002803c80af 0x30c21540058552 0x3f4578837f089e 0x1417382ed07b6)) (q (w 0xaa4199834f072e 0x10ca002c8af000e 0x2e6c367403d8a06 0x258c36d40b98dce) (w 0xccc1a78397079a 0xa4603689ba81fb 0xae61e689630c5d 0xdfe0c58b8b0521))) (q (q (w 0x3cc13c81af06c9 0x13bc2e6801704ae 0xf6c199862d06fe 0x2cc442385cc835f) (w 0x5c0b780f687c3 0xdfc2a885cd16aa 0x314065862d035e 0x17e4155861b07c2)) (q (w 0x1c04199818d0c46 0x604159442387b6 0xae421189b90eb2 0xe5c55280fd0a3a) (w 0xccc1a783510592 0x55c48840fd80a2 0x18a410d87f9046e 0xace3af877d0b5e)))) (q (q (q (w 0x4840b6809b0111 0x2d5400b801501ee 0xdfc2a881d30b9a 0x314065862d035e) (w 0x177430d85db07c2 0x188c2fc86050556 0x1b940c682b307b6 0xe5c16480fd0ee2)) (q (w 0xccc1a78351154a 0x12bc06040158e02 0x13ac425859e8113 0x32c492844d096a) (w 0x10dc216848e8137 0x14410740fd8876 0x476028811c82db 0x197a0d7c0510f4d))) (q (q (w 0x14442141d380a2 0xace028889a841f 0x1ffa15cc0510d15 0x1444a1437f80a2) (w 0x10ae028898e8847 0x26a2223c0511325 0x144479449d80a2 0x161602888f88943)) (q (w 0x26922e8c0510ff9 0x14400645dd80a2 0x460288010801b 0x5922f1c0510e15) (w 0x144118416580a2 0xa0e02882828463 0x23da2f6c051153d 0x14409e460d80a2))))))) (q (q (q (q (q (q (w 0x18a602887e0827b 0x14ea317c0511631 0x14410f453b80a2 0x18ee028888a843f) (w 0xaa2028c0510e25 0x158c0028007002a 0x127c36e465f81da 0x158c5a7449f8dce)) (q (w 0x19341f080cb1666 0x282c311818d1336 0xd441cb84090746 0x1c040038333069e) (w 0xf541e98563000a 0x3b4154865f079e 0x1a2e4f287708cbf 0x1b1e26c84dd0989))) (q (q (w 0x252385c54d13cd 0x1d962cf8713963e 0x19340658b33169d 0x266c0c6862307c2) (w 0xd3c1a884090746 0x1dc400a83d3079e 0xaa419988ed000a 0x197c0768701000e)) (q (w 0x70402b8094831b 0x15e0c78213037a 0xf5447680150009 0x3b400382a9031a) (w 0x1e1d889e4800b 0x2cb200ac8130ca9 0x2e4372418d962a 0xaa600886548173)))) (q (q (q (w 0x18bc32fc0110c95 0x195a317c323063e 0xa8a3d3c011001a 0xacc11b47e1890a) (w 0x8dc0f986288ff3 0x1ff610d85af0476 0x5b23ffc1831645 0x8ec11e884383ee)) (q (w 0xacc0b68236908f 0x211e423817502f2 0x2176008800d0cb5 0x8dc11e817902d9) (w 0x226e10b823a9117 0x2ac00580a90029 0x89c0284015801e 0x23ce0fa862880a3))) (q (q (w 0x1a04445c7f31116 0x4431f48f78b52 0x222e2d4888a91f3 0x250e30c86370c51) (w 0x8f411b820b0c51 0x111c31488fa92f7 0x25247dc97b03ea 0x34a025c04b03b2)) (q (w 0x139c0cf40d393f6 0x263e23f89f083b3 0x35232fc00d0cbd 0x7642b64993888a) (w 0x2696137836483b3 0x47429682210ec9 0x8a4561449d893a 0x14b411485948ecb))))) (q (q (q (q (w 0x12763b2849c8453 0x22222cac06f1349 0x1eec24e4889817a 0x1eee33e86cb0b4e) (w 0x1eec4d2c02f0c95 0x1eee0328005079a 0x1eec2d3c5a70841 0xe5c1e683b116ae)) (q (w 0x263a3ddc8af0f3a 0x1ff24d4c521017a 0x1b6a4ddc7b50d5a 0x1eec4f3c79d074e) (w 0x23b42d386e493e3 0x27c43ce8397079a 0x14643ed45a78f76 0x1f6e48b82988f77))) (q (q (w 0x1d7a118c0150461 0x22bc360869b1116 0x21e248bc00511da 0x1b8411d899702f2) (w 0x25ee2d7821512f6 0x27c6342888b0df9 0x2a0e3658b9b0d69 0x27c45cd86ad12f5)) (q (w 0x6741e680051506 0x1e741d885a7122e 0x264e4c984ee92f7 0x20c0f4805b16c1) (w 0x5340d08351002e 0x6ac3ff818303ae 0x1419985a712f6 0x148444445a78f3a)))) (q (q (q (w 0x88c10e811c9113 0x88e58d876a843b 0x1d824bdc0390e6d 0x23b43be88af12c6) (w 0xf343ce83970b4e 0x26f600b89bc8b4f 0x1fe254fc2a504b1 0x16bc1fa821b0eca)) (q (w 0x1433e86c10d66 0xe5c1d889ba8ecb 0x1fe41d8875e8ff3 0x1d943ce83970f6a) (w 0x23b437247f9915e 0x1d943fc88f71377 0x152c1c24765915e 0xccc1be83508ff3))) (q (q (w 0x26f40d14ac38742 0x65c56b49bd86a2 0x8540bc823a95e3 0x8c43654b198b5e) (w 0x2c640284b2d8d6a 0x1459689f1002a 0x5c0938b60802b 0x1b40a681a106a2)) (q (w 0x540c187ff0f0a 0x169c002833311da 0x5638089170eca 0x1cd23b2c00d11f1) (w 0x3415448f98072 0x3ec07c84388553 0x99c136822281f3 0x144bd86cc81f7)))))) (q (q (q (q (q (w 0x26a43b54917802a 0xd84128891704da 0x1b342d3833306a2 0x2c5a58cc005002a) (w 0x64c3be4b17890a 0x10b40a688ed015e 0x3ec3b586ff08fe 0xd44128891704da)) (q (w 0x1b3458c86e706c2 0x1419985a7002a 0x1452f86b2802b 0x169e0a380d481f7) (w 0x13ba48bcb310522 0x245a52fc39f1152 0x16542e6806d12de 0xaac02b85ef0d6a))) (q (q (w 0x1adc1e683d90c46 0x9b415e86c280af 0x1ad40368ac2922f 0x15c3c28361122e) (w 0xd441a782c904ae 0x1acc07d86bb16ee 0x5400283330d6e 0x3ee06f8b0e80af)) (q (w 0x245e0538a030d59 0x264a561c05d0121 0x6d40db8587040a 0x13bc220862c9327) (w 0x18b62a4858b039e 0xdf427784411721 0xba412087728883 0x1dce19983610b16)))) (q (q (q (w 0x1dcc03681ad0881 0x7417486230c5a 0xd441b0858b0482 0x1e743c283af073e) (w 0x5419985490f06 0x11062da88fa835b 0xf543b9c02f0cb1 0x269258cc065002a)) (q (w 0x2c6403288ed1286 0x244428e8a389633 0x23b458c81130d5a 0x5e40d7491180ae) (w 0x10aa58cc237047a 0x2c640fd81f50c52 0x26ec5b0c5b5165b 0xf5448886810db6))) (q (q (w 0x1dca488c057002a 0x28e44a14773915e 0x1dcc4d289bb8a3a 0x1dcc0fc89a48ee7) (w 0x244402b8065035a 0x1b945b089e70ee7 0x24443b98681035a 0x95c1a8405780ae)) (q (w 0x1dce12b8b7c835b 0x1632488c5f101a9 0x138c3c849e7897e 0x152452f4791954e) (w 0x1bb252fc2430666 0x23645ae4b778072 0x11025aec5351636 0x26725bec7690d3e))))) (q (q (q (q (w 0x2df2220c4410152 0x2df6133826d1636 0x1aa220c44111f1 0x6741a582131586) (w 0x297a47cc3cd00ae 0xdf6120837d030e 0x297e37e868516c1 0x541ea86f311da)) (q (w 0x12fc26d48f991f2 0x2e2e22382369587 0x19f44c182130b6a 0x1b0447686cb0d6a) (w 0x141e683d511f2 0x18b410348f9802a 0xe7c2fc86230c12 0xba40a78549110a))) (q (q (w 0xccc56d83611262 0x541998783069e 0x2df4220460991f2 0x182447c833306c2) (w 0x183e0a3860e8883 0x195a316c5f31169 0x1f7402a802f1636 0x201c120825704da)) (q (w 0xccc1b0801d04ce 0x1d5a3eec8f90f0a 0x1cc4437872b162e 0xccc1b082670fba) (w 0x110622088f9002a 0x1bca304c60914be 0x11062208609074e 0xba426f8af50b21)))) (q (q (q (w 0x11043ce460985c2 0xd441cf837c8883 0xdf61998549110a 0x16d40a9844714c9) (w 0x541be86cb0c1a 0xd8435a867d00ae 0x23e400284410666 0x18245c8437d872e)) (q (w 0xe8436585b50e62 0xdf41a882c911fa 0x7435a86b7002a 0x11043c2833306c2) (w 0xccc1a788f9000a 0xe8643786c086fb 0x14220833306fa 0x6d42f889b086fb))) (q (q (w 0xccc1af826d1326 0xb1414944418306 0x17343b982ab058b 0x11041b281ad00da) (w 0x75c19987ff000a 0xf6402b837d0356 0x9e20d6c01507b6 0x161c30f84ef088a)) (q (w 0x264c0db81b50bde 0x2da213cc3db06be 0xd440d182c9002e 0x6b413c836500da) (w 0x60c00283d907b6 0x6ac0eb83330ffe 0x6b61be8057002a 0x170c2fb82051495)))))))))) (q (q (q (q (q (w 0x202c00b81270b9a 0xd4416485c10346 0x6b43d6878500da 0x75c19987ff0306) (w 0xdf402b80150356 0x3ea00ac333069e 0x2a9c2c687630402 0x15e24b84950932)) (q (w 0x277c0f08b3d1365 0xf5410087591286 0x1264351858b0b1a 0x1400a86c5092a) (w 0x1d8a07dc0150dbe 0x125406180df0896 0x275450541ad892e 0x5407d8333000e))) (q (q (w 0x15c553874e800f 0x1bdc0d68181092a 0xccc24c84ef0306 0x143628007092e) (w 0xe43624007802a 0x54003872f000a 0x1e46c845a800b 0x2dc40de816111b1)) (q (w 0x5606f8b1715ae 0x229a02bc3cd12fd 0xbc38e40fb8176 0x9e61fd86ea835b) (w 0xa4a1bec9111335 0xbc3284441858e 0x17065868458888b 0x10d22f8c5271611)))) (q (q (q (w 0x2b72304c4390d06 0x2ee421c843504be 0x123428b82ef09fa 0x33c22542ef817a) (w 0x12945ca461f8976 0xbbe3d582ee8d07 0x16323a7c1350479 0x2d2c58e47ab8296)) (q (w 0x9e620182788f5b 0x18223eec3870785 0xef442e460992ae 0x12bc0d747ff876a) (w 0x168a442c579046e 0x6f245ac095163e 0x165e06f8b430b2e 0x23e61d7839f0fd9))) (q (q (w 0x21ca412c4891049 0x5840de48738912 0x244606f8b4316ba 0x23fa4abc8af0eb9) (w 0x264e1ec897f8a9e 0x472468c48b11a1 0xef437549b1808a 0xed437549d5876a)) (q (w 0x1ccc497842114ba 0x1d7449787329417 0x29741f486ea9497 0x282e505875c94bf) (w 0x1ccc5058a4b14bd 0xf42bb4a0b8eba 0xf628c84ad04be 0x2a52525c01d06c1))))) (q (q (q (q (w 0x100c1544a5f91b2 0x1a3c5964a6587f6 0x2a9e0d78236952b 0x2cea56bc69b1659) (w 0x23bc35d4af58166 0x18ce31983609613 0x1f3258bc1550ba1 0xa414547cd8a4e)) (q (w 0xc5e18b82989637 0x167459dc92102d9 0x5660ac87f296d3 0x15542cd83011291) (w 0x8dc0fe81ae96e3 0x7ec0e94b7d8c32 0x6fe0df8b8a972b 0x6f23b9c2410ee5))) (q (q (w 0x2c143694b8b82be 0x2e860af84d0973b 0x23d60fc85b311e9 0x16cc00284650a85) (w 0x2eb609a80c09747 0x8dc11e8b0b0439 0x8744b0869c978b 0x10b45e281fb088e)) (q (w 0x255e2da895692c3 0x22621980890871 0x2225e2cb2d0d91 0x16d450540898a32) (w 0x282e5d188af0eba 0x2e8c35484771789 0x145058ba312ae 0x13c427a85c092af)))) (q (w 0x8042a3857b0472 0xb7c1748b630b16 0xe5c1d183991722 0x1e14133801d0f3a) (w 0x160c19983d5106a 0x155c1da857a8b83 0x1b044978a5d0eca 0x3c2c51908ea)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6980034645),(3,628947897455209185316324098214),(6,119860593524871),(8,119860593524883),(9,80274013601808),(10,1144041312435495081),(30,9445872504003129614537),(32,7674764365755724210318),(37,999918977936408711),(40,1148518521837527202),(43,9408965512751395758175),(44,14905541229739265114162),(45,3210102794234831781907),(47,57180980633648),(48,100067639189659),(49,14161494171),(57,10256777048639016419346),(61,9224227824150620029075),(68,9335097460668551823528),(75,8191336257911895769230),(77,633902377325937933076073472041),(78,144294180267714720978730915843553859092484),(79,16711950505),(80,140754200223925),(81,53332018831392),(82,572017632124526614),(91,1315075283132653572),(92,8191165085937522098228),(96,98967590600869),(105,727940178971584252433408524311),(106,10847144907794660253702),(107,140750240579633),(109,1139538264241643693),(116,819750800968704134),(117,1035923583082487942),(124,9003029029250066096295),(125,1139538264241578153),(126,74962403890174455469899940),(132,1806001728584532012),(136,468412297619251205),(139,10773146266165894774788),(141,123615875086332472095555588),(142,102266259734690),(153,130304880115885),(156,73753035303663860895252645),(158,633901773896676362166604251298),(164,30239925592079),(166,3691421732),(169,17181368495),(172,140754603073711),(178,140749636386961),(182,140200551743650),(198,17614218290707897049534109230584750124),(200,103366643851433),(201,1139538264241766564),(204,76473634987712128721838227),(205,837769598330101906),(214,136350784438392),(215,12819202210),(222,12752183462),(223,9445872511697697562798),(226,118210252169397),(230,33539064520742),(233,127006345191596),(234,927845989125062799),(235,1491011),(236,563000534983155748),(237,136904768676053),(238,9076897086833086128283),(239,77078097870495644843958438),(254,1153060604975915181),(263,9298258019017209512132),(270,105015642783906),(271,631424986976139917556459077794),(273,9371837802787327950950),(276,1148555359436914863),(277,53332018855953),(279,1099008066617647141),(280,140204712583222),(282,572025878461669447),(287,9798991939),(292,108312768168070),(293,109412279795846),(294,116009349562502),(295,15234908294),(300,1459208065542299652),(301,1459212463857246212),(306,116561924391109),(309,56631426146377),(314,468430991934283783),(315,12027664488512367419398),(316,1148554259388268664),(317,12027736550504854511622),(321,8043748802220925706402),(325,963883583378350214),(326,1035941177416278150),(328,47832917008403),(340,981897982156128310),(341,15053020595190753755202),(343,112710814679174),(345,103915996954786),(346,113810326306950),(348,140204712566946),(349,120407396073606),(350,15503646901),(351,119860593524899),(354,3837341644433029382212),(373,38387453479846891496267846),(375,1121520015763742889),(376,69824827482185),(380,122059818131646),(395,468427692459982865),(398,55829807155449352444784835175612031017),(404,32038674249289998237212676),(414,88859885123839427485138950),(420,33249297426088229165522985),(438,14899929286),(441,123709488226505),(446,144296673199048180279921125094338419023878),(447,105015844151461),(449,118210252169394),(456,14161526967),(464,1008898681212649512),(482,138553499295956),(485,1153045214564835529),(496,8295763045718387087059775989792774),(497,311992929939422362203222278210),(529,140750106149009),(533,140749300924578),(539,129757942939812),(542,172881056005563541084852520398541734068228),(544,4021858624766025973828),(545,4095641109555126394930),(546,139649319321726),(547,139100905914530),(552,752161617823416390),(558,1071984270166769830),(560,1153061707843035311),(584,468430992672546863),(589,1108007568553853107),(590,1153061707238965410),(591,9335052399378812420148),(592,1153025970359517329),(597,1639378441399271468),(601,138554371571884),(610,13503584176538181550126),(615,139654017630414),(616,131407076245678),(617,139654017433774),(622,486445939729752105),(669,103365905580194),(670,17181909223),(673,17181909224),(674,12950091770787864870978),(681,1153061709319880887),(687,74357940935341591244529847),(688,1144052860663316666),(691,1139534415213011140),(696,119989097627488584571437060),(702,1153060608667254972),(704,1148536116574019782),(706,1153061704957182097),(713,77682892848727232232439986),(714,391858252457369607),(715,1157565307470405801),(719,1153061708313116862),(720,120960709206217),(723,10847144917140509089798),(725,140204444647649),(733,22972247214609227875139588),(734,12752126013),(735,1769950938648330244),(736,23386847557382482589503019428454070225387735547970),(737,1787965337157812228),(738,6174711859),(739,1751958533056086060),(740,1823994134176776196),(741,3318039),(742,1842008532686258180),(743,75566866777478066511241399),(744,633901773675207329297907171490),(747,139104663568468),(748,3350807),(750,102266460979345),(751,144296839210555928168030771995941166981159),(752,3252517),(753,1148541615004549255),(754,3350821),(755,172881056573550247822200849275543070580777),(757,3252519),(758,855787295776981137),(760,136905574113449),(761,1769972931565568044),(762,14352044320389790793794),(763,1783483730447679532),(764,14499618272979467206722),(765,1819512527466643500),(766,1842030525603495980),(769,3350833),(770,14794766178158820032578),(772,73753035240615665672298660),(774,1139534413065109649),(775,15090008677071282683943),(776,752161617890566214),(778,3252549),(779,3318085),(780,139103321890992),(782,3252551),(783,468430992672481327),(784,626471413061253009550160543838),(785,14942340130748496445506),(786,26643054691),(787,14610298737421724516418),(788,102266461036706),(789,26374619235),(790,3910993502292410744876),(791,9298172442926567202940),(793,2576123542324983460817662684602409),(795,12550840489),(796,1783483730447704105),(797,1040433780048076967),(798,9798991979),(799,92368775725096),(800,109960961769544),(801,116558031536212),(802,37480722203628425615786028),(805,138548264091772),(808,139647775719550),(809,117657543163990),(810,100065357119542),(811,126453636186214),(812,123155101302880),(813,98965845491764),(814,136905573982377),(815,1135026966690889852),(819,40136738152465),(825,563017030140862524),(829,549493036716564530),(831,140752589652175),(833,309517956961044677848063229998),(835,37782953658532082641051652),(837,16912310364),(838,68725987065936),(840,68725987065929),(842,77380661294717437182017616),(844,4685909891720273322016),(846,1071984270166646959),(848,77078097870495646521802942),(850,1108007568553730214),(851,140204713033911),(853,16980582615),(855,1040449724912951465),(860,968384433085546643),(867,906210193905181372408134221865),(873,262463237818372264577114382342),(880,1153061709118423223),(884,16510574807),(885,1117012568181407864),(892,88255422218536263019208708),(896,67),(897,8560329705973257527462),(899,8560329705973257527465),(901,563003834994483255),(903,77380587633871627382128813),(904,968378385771675814),(905,131407076376766),(906,486445939729866797),(907,117109263745064),(908,8486403092793753395252),(910,136349240836216),(912,1035926878865449012),(913,9408947493956987895991),(914,544994933439070225),(920,824228557777330270),(928,10773366941997678772228),(935,140749300932773),(941,7010586967221558108230),(946,981897982156013608),(951,9297807599672655945766),(953,262470492295739760873408970758),(955,138551955177596),(959,463922444504809545),(960,463924093772251215),(961,69827377741886),(962,633901772088643212771934937184),(963,563009333223923780),(964,69825297276990),(965,140202833838288),(966,463922444504735766),(967,1071984270166614182),(968,38387453524891684332707902),(969,1153061708313116883),(970,1013432525396541492),(971,51682885394454),(972,34088551882774),(973,9445881522748330311893),(974,6174728277),(975,140202632470738),(976,119859049816219),(977,141303955292256),(978,9445872512251077689564),(979,1035947774888738918),(980,1148557009576755388),(981,572024227046481959),(982,2109623162728739484342333489594372),(983,141295700902008),(984,16980582569),(985,68723436593188),(986,140204712886453),(987,140202833854684),(988,17114603740),(989,1148557008301686972),(990,17114521810),(991,17114521813),(992,544996034964226096),(993,141304223744096),(994,17114259634),(995,1153060607928934588),(996,74357498236005668642955430),(997,127008023134409),(998,139104932913377),(999,135255031472338),(1000,468430989786742825),(1001,74357498236005667501957255),(1002,9003024534998502449353),(1003,9445881522748867313852),(1004,118210989973599),(1005,6641476442061284081716),(1006,1008928926910283980),(1007,3173137230899041058820),(1008,8523332621290513662121),(1009,117109263073320),(1010,92364614303784),(1011,109956800512052),(1012,136347495596084),(1013,139646433132596),(1014,262470492037476332793191841836),(1015,140754200461527),(1016,140754200461495),(1017,17181958320),(1018,140200484724914),(1019,12282306695),(1020,4612109407376003186714),(1021,53332622876752),(1022,1148541612185690274),(1023,9335065932723052249140),(1024,120960574963908),(1025,572010484829126688),(1026,135254360244403),(1027,5839167556),(1028,15101255878),(1029,69825297096763),(1030,14161469606),(1031,9335052421375286984858),(1032,12751888526),(1033,140200014921894),(1034,17114800372),(1035,140754602959056),(1036,118209782366374),(1037,14429905059),(1038,68727664771125),(1039,69827377766453),(1040,69827377725500),(1041,9003056067342652514500),(1042,16712122537),(1043,1157562007659987028),(1044,32989040255012),(1045,9371954913422083604622),(1046,1044959372659728548),(1047,68723033915428),(1048,68725651243059),(1049,5570527285),(1050,572010484829143110),(1051,53332622778400),(1052,887266306565939270),(1053,34088551882790),(1054,9445881522749001547998),(1055,262468981064678267941168398340),(1056,2150190453584585897409895756611588),(1057,1148522921024987298),(1058,896324634722041929),(1059,1153061704487477410),(1060,981901280825409620),(1061,105007051849766),(1062,68725986951200),(1063,91812912316438),(1064,73753035303663857338130524),(1065,108308070047826),(1066,9335151507164628623556),(1067,1139538264241840292),(1068,134152566751405),(1069,16510279858),(1070,981897982156111924),(1071,77380587606836832189276254),(1072,68725181481013),(1073,69827377856604),(1074,53332622934089),(1075,122602056810569),(1076,135252212498579),(1077,1099005867595431973),(1078,76473634987712128990462130),(1079,6510256210),(1080,69822679752751),(1081,140754200477865),(1082,53332488560672),(1083,1153058409375523029),(1084,1148555905367113890),(1085,57181114802246),(1086,53331213467689),(1087,30240126844950),(1088,53332622442513),(1089,50583239565348),(1090,9445872513900344737954),(1091,9408970012502665863330),(1092,103366375415977),(1093,140204712468642),(1094,105011884277870),(1095,846773495492722798),(1096,1098981675453817005),(1097,4026982453),(1098,563003285440167968),(1099,468427692459999300),(1100,68726725247061),(1101,17181311151),(1102,68725651431484),(1103,9003056067342383816868),(1104,53332488618001),(1105,109960827248721),(1106,9335178535359059820717),(1107,1139538264241578148),(1108,262473212563341868572330221634),(1109,436895898602676292),(1110,12751183921),(1111,6510272597),(1112,468418345805676589),(1113,1153061708783009975),(1114,9408965512754081022142),(1115,1130504123730354270),(1116,9445881522749001547966),(1117,900818888030822452),(1118,47833453846550),(1119,1148555359906676919),(1120,68725651243061),(1121,8389042226),(1122,1098999269653364937),(1123,9371909852130196578344),(1124,75566940623001156706558099),(1125,1148553159809392751),(1126,1121527164670107874),(1127,136905708339413),(1128,1148544912062750855),(1129,14899372174),(1130,122060220833975),(1131,68727664451629),(1132,139654017376430),(1133,53332622934033),(1134,136905708339381),(1135,53332488224785),(1136,69827176415279),(1137,9003056067341778911285),(1138,123709823836368),(1139,1099005867595505828),(1140,633902378396380561943999946914),(1141,68727664713781),(1142,8389320789),(1143,17181909193),(1144,4058752127208035762198),(1145,1139514621453213858),(1146,16980582581),(1147,1148557005281370164),(1148,2535563671855448907461402672087084),(1149,1153060605110067362),(1150,8389304402),(1151,69827176489054),(1152,140754200477909),(1153,136904701427878),(1154,77077544288009656045191330),(1155,1153052908998426768),(1156,1040455223679312073),(1157,118210789040275),(1158,1148555359034204343),(1159,9372062950879570657340),(1160,139653480374441),(1161,1153061709118619873),(1162,135252212596908),(1163,100617461981308),(1164,57181114802244),(1165,136901949841586),(1166,314470321470415540720478142508),(1167,468430991665971238),(1168,17114833069),(1169,17114833145),(1170,4058752127206894788649),(1171,572013782222954537),(1172,572014334193483838),(1173,1013432524188377234),(1174,1153045214430601417),(1175,1153060607928934601),(1176,69827377872990),(1177,140752589611216),(1178,9076870067985174544455),(1179,9076838540034976899143),(1180,105011884302430),(1181,2040039),(1182,57179504148497),(1183,140750240473255),(1184,1040435979809603759),(1185,1139534412930949282),(1186,31435871762645741338026025),(1187,851279847053320277),(1188,9445881522749001416894),(1189,463904850171043881),(1190,1099002564899086405),(1191,1035944471051493460),(1192,1108013067185963143),(1193,69827377815646),(1194,5030646720144626139966433471561894),(1195,139096274690133),(1196,12147802196),(1197,563003284634468369),(1198,108308875313225),(1199,8781690634858913120422),(1200,9445872504003867631778),(1201,139103322226908),(1202,123709756727494),(1203,140202833797318),(1204,9003029029250066129060),(1205,1153056756819443887),(1206,1143993478645424169),(1207,463918595878494230),(1208,4058752127208035786790),(1209,122058542801041),(1210,73753182904654541010337960),(1211,127006345191605),(1212,12282282047),(1213,139649319157832),(1214,572016533284118576),(1215,69825901346907),(1216,122058542801063),(1217,14899667119),(1218,17114259637),(1219,4058752127208505663561),(1220,633902378211985178799935684770),(1221,1134986279256465449),(1222,954842291477291049),(1223,1099005315826131108),(1224,752191854459879465),(1225,69825901322327),(1226,423386199232012307),(1227,138551150149807),(1228,122604070346862),(1229,123314344747336099095494722),(1230,1499302),(1231,77380587633871627113693381),(1232,69827377872958),(1233,16711950551),(1234,138549807693948),(1235,9445872506202152796324),(1236,127006747828393),(1237,57177759096870),(1238,69825498669118),(1239,15053020599039849799746),(1240,837764099563724943),(1241,7181500464),(1242,122604070322279),(1243,1116994974048518160),(1244,7181320242),(1245,1139534413400809641),(1246,210474592314445159960928206854),(1247,14429905077),(1248,69825498669088),(1249,17114833111),(1250,12818825270),(1251,45633893752854),(1252,887298196832919695),(1253,3837386691973973729321),(1254,1117015317564457080),(1255,247725470047715335),(1256,1144034165945630846),(1257,1148557009710989502),(1258,9335169517714511872120),(1259,140754602655920),(1260,120960574963913),(1261,7181500496),(1262,572016533284118608),(1263,16912310332),(1264,4649056922774018572332),(1265,140750106263615),(1266,8389484636),(1267,69827176153135),(1268,14430101702),(1269,8389361723),(1270,9408965508355497582782),(1271,69827176046639),(1272,1148517971880017974),(1273,1148557009576886460),(1274,1040453574143418569),(1275,1153061709319749815),(1276,1153060607123661005),(1277,468430992672219143),(1278,3837386691975651647561),(1279,3837386691975785865248),(1280,980480551227314684194674253890),(1281,139100503318692),(1282,807168341448901064183173947398),(1283,8523702366),(1284,69825297104955),(1286,130857387614409),(1287,9445872513900345000045),(1288,1148555360644874430),(1289,468427692862677062),(1290,9335070436322008604836),(1291,14430027871),(1292,14429184071),(1293,69826370846779),(1294,127008492937417),(1295,68725651497020),(1296,981902380337037398),(1297,122060220809399),(1298,68725584339012),(1299,1117010918779699320),(1300,140754603065566),(1301,138553499295951),(1302,1108007568553853075),(1303,122408425186410819356295234),(1304,119688342092277903713206338),(1305,1004420928631717972),(1306,906210193905181372407999758382),(1307,9076870068535266394151),(1308,134153036538019),(1309,9297978721614351212598),(1310,4501446951832817950743),(1311,5132058769975424581210929393451142),(1312,609136625549358428175966994566),(1313,122602056712224),(1314,8389058613),(1315,118211661283462),(1316,140202431144134),(1317,423386199231750151),(1318,12027664488512367419431),(1319,463904850171019311),(1320,463901001544548359),(1321,468430992672694351),(1322,1044951125181497512),(1323,1107986125593895081),(1324,69823399128548118870745222),(1325,9408961004756541432034),(1326,140752589545673),(1327,1144051210053542062),(1328,139104932864183),(1329,954873084246294672),(1330,1148540514217672758),(1331,119859452272786),(1332,126457663258823),(1333,9076834035888882860232),(1334,17114800353),(1335,1148557009711120574),(1336,16980582646),(1337,14429905031),(1338,2089209),(1339,486445940870610961),(1340,122602056810576),(1341,16712122569),(1342,1121522765482492051),(1343,69825901346878),(1344,1010197458956893768208167018518),(1345,9408839369076446249000),(1346,135805256892580),(1347,30240126869509),(1348,104466222522513),(1349,3837386689776091471910),(1350,1099008067021627556),(1351,118211795796151),(1352,486445940870815792),(1353,97314161918056),(1354,1153060606250917960),(1355,69827176415311),(1356,77380661434358717948068013),(1357,10810269458237556883522),(1358,1157562009472524462),(1359,1459209714809741316),(1360,15053034108739421585474),(1361,69827377668149),(1362,6376087637),(1363,140750106230946),(1364,69825297080375),(1365,12684009522),(1366,136904298971356),(1367,463901001544704022),(1368,17114259622),(1369,495453138514739217),(1370,123709823779023),(1371,127008023060627),(1372,549493036112338997),(1373,135254091743415),(1374,1013431976714674377),(1375,77078356151936474907336882),(1376,69827377815614),(1377,572016533283668015),(1378,140752589643931),(1379,1139534415078768836),(1380,69825498636355),(1381,123709958094929),(1382,1148557009174192318),(1383,1153060609606910172),(1384,9076870068535266394247),(1385,1148557009039925461),(1386,1153045214564835518),(1387,1153060607861530720),(1388,127008023134406),(1389,696387),(1390,138554371571901),(1391,609136323133323493790893539462),(1392,1153061708313141438),(1393,1153061708312993982),(1394,6644531285),(1395,12012978229),(1396,17181909161),(1397,135254360342735),(1398,1153060607593390268),(1399,73753182877616450571665549),(1400,127005875314835),(1401,16712007905),(1402,21103644531929143198848045331077283846),(1403,1153061706366836926),(1404,123709957996637),(1405,17114579098),(1406,136904097587413),(1407,135254830178519),(1408,628947897455209185317398036615),(1409,127008492937378),(1410,3557138473),(1411,6308945987),(1412,1153058405079384104),(1413,1139538264241610925),(1414,139654017433777),(1415,1040435979809603750),(1416,9408911461862038323398),(1417,14228553863),(1418,2576128490155799620174094440783916),(1419,633901773675207330947912835234),(1420,140750106206370),(1421,963883583378350223),(1422,252559716987521837668862312452),(1423,16040902799),(1424,1153059509826412719),(1425,391858251249369095),(1426,17181409463),(1427,563003286044188745),(1428,968348145443381358),(1429,572025879535558743),(1430,140754468282530),(1431,170158797455621243920695779439963656994820),(1432,47832447107091),(1433,13503584176538181550119),(1434,4021858626415561875526),(1435,121502545199184),(1436,6510329873),(1437,140204712648866),(1438,12752224305),(1439,53332622778385),(1440,140204511650017),(1441,130857387352233),(1442,981897982155816976),(1443,1148557009912447198),(1444,2535571103424693533494445712318470),(1445,57179973738535),(1446,69825297277007),(1447,307042379040141845761037533250),(1448,14899929223),(1449,69826371084375),(1450,2576128491667288936085707345477676),(1451,8265132206217455468596),(1452,53332622811168),(1453,9076870067985174569126),(1454,1144041311227461801),(1455,9298059812248247607377),(1456,139103321792674),(1458,495453140125556784),(1459,1008926177124515936),(1460,77380661434362020241326242),(1461,4058752127205888016406),(1462,122060220588179),(1463,77380661434355422500454590),(1464,9445881522749001294014),(1465,8191322755910046335110),(1466,572024230133956687),(1467,100066900115510),(1468,8560329705974398263431),(1469,130307229204685),(1470,9445872500152691237026),(1471,16711868617),(1472,38085074311360362366484524),(1473,68725986992210),(1474,572010485164728400),(1475,73753182904654543158083784),(1476,117661570236615),(1477,131404391702703),(1478,51683154124870),(1479,68726725247027),(1480,2150187984958800258232302042628102),(1481,32040297801484556246286402),(1482,1139537712069976247),(1483,8275485593013860417286267382284336),(1484,572010485164728393),(1485,140204712902839),(1486,32038969460250520578236422),(1487,12684025909),(1488,131407076245671),(1489,139104931733589),(1490,135255031472341),(1491,140750239473714),(1492,140750239490101),(1493,623995532539951397781544468676),(1494,103915929796773),(1495,1035941177416278159),(1496,1108020211259728038),(1497,123709488275639),(1498,68726725238869),(1499,1148522370866495654),(1500,135802303979684),(1501,1035941177416278183),(1502,90713736257586),(1503,2251609940426824538008949281472556),(1504,69827377856572),(1505,1099008066618687525),(1508,572024229798355023),(1509,468427692728459296),(1510,572008835561693263),(1511,549493036112338963),(1512,468408999084417065),(1513,17613609726801645310645872814238875652),(1515,68726725271643),(1516,20771378196846996932004104412875571244),(1517,14610393324560650289196),(1519,2150158270771006118243477641109550),(1520,9039976579837755703462),(1521,495453138984509485),(1522,60480119504941),(1523,554003234286264358),(1524,572014334193680422),(1525,53331683287072),(1526,6510190624),(1527,563017031013433421),(1528,468426593351049284),(1529,999918976527122574),(1530,468414496575381521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e12505c4750d75 0x282c23287010b82 0x238a2e0c00512ae 0x17040f0880704a2) (w 0x142328519085a 0x1e1601c8a948b83 0x11d436145c18b82 0x2a5634f8b2d11c7)) (q (w 0x17064ab80050b82 0x19f25b1c4750d99 0x9240444bc588ea 0x2dc41c3800d0022) (w 0xb6c5e28b3b1292 0x2d8c29687a90fae 0x25262328519085a 0x2cec22384c91599))) (q (q (w 0x25245b18bc5159b 0x2f1e01c868e9293 0x2a540ce87851291 0x17064ab80050b82) (w 0x2a9a4a4c4750d65 0x28e4232842d01b6 0x255c00285191292 0x7e44a440db8b82)) (q (w 0x17044ab800501b6 0x18a431d810081b7 0x10b431b80bd01f6 0x36e3c280da8b83) (w 0x1cb423a80390d85 0x36e4ab800501b6 0x36a3c2c21d03a5 0x36e4ab800508e6)))) (q (q (q (w 0x16d423a88af0d81 0x2a5606d8957000a 0x26f40d0808300b5 0x2c8c0c18333069e) (w 0x1bca041c3330306 0x16d404188af0f0a 0x20e232842d01f6 0x20c4dec0390da9)) (q (w 0x2f1c06d87010b82 0x20e0028465152a 0x2a5404180390e59 0x20e002895708e6) (w 0x1a8c23a8b2d0d89 0x20c5d1876d000a 0x1dd41ea8a0681b7 0x36c2da85a90eb2))) (q (q (w 0x11d436240838106 0x2a560658be881b7 0x1bea591c4670009 0x2f1c33e4ba39126) (w 0x20c591895697ab 0x255e23480048107 0x1f5a003c00708bd 0x138c47f4bdd895a)) (q (w 0x44006864097ef 0x2fe609f8b9c8c83 0x182256ac3f315a9 0x97c42a4609817a) (w 0x2fee26888b890ab 0x2ff618f83f30839 0xfee1fd84030c81 0x2ffe2bb850312e9))))) (q (q (q (q (w 0x682600c46b12f9 0x2bd40cf4c03830e 0x301e1638644980b 0x2fea604c2011295) (w 0x11dc5b24bfb96e2 0x12e625c8bbe9817 0x1c4e1138713117d 0x244a5dfc0b1033d)) (q (w 0x91441f49138b5e 0x20fe233897c848b 0x1f422ddc2410b75 0x14c410f497d88de) (w 0x1a9629b86a4843f 0x8c202dc18b00b5 0xec4418418b8356 0x20c61f78b028463))) (q (q (w 0x22a25c8c2431721 0x240254247848e 0x1a0e24986828097 0x18222e0c47f0b81) (w 0x125425c46098a42 0x22a628388b68973 0x2f32121c2430bbd 0x146444245df85c6)) (q (w 0x9061208b96910b 0x150a122c245165d 0x15dc27f8355085e 0x144448084fb0776) (w 0xcec02d442f8b62 0x16c60fc89ba80b7 0x91a430c1ed10c1 0xadc0254247892e)))) (q (q (q (w 0x9064d982408097 0x21d245bc4931691 0x4ac26d49bb874e 0x229c150843a965f) (w 0xdfc25785790a06 0x8f411b820b043a 0x142c4b5420b8a32 0x131c52d42a189fa)) (q (w 0x21721bfc42d08f6 0x11d436048a78806 0x282e2398a0a92d7 0x296e1da83e90841) (w 0x70255ac31f1569 0xe525a4c4fd0a16 0x8042c8439580fa 0x117428584b5038e))) (q (q (w 0x14d441a826708be 0x119c36e483587aa 0x2f36233872c972f 0x15da3cac9f90f29) (w 0x9840444c0d8aae 0x1d92607c42d08fa 0x2dc2608c3b7077e 0xf5424f4c13842a)) (q (w 0x2b343d4449f879a 0x8e40bb85d0982b 0x1554387879a982f 0x2fe4223470f8a36) (w 0x2a40e14bf983c2 0x1a6420a4c198156 0x38c0c081c69837 0x7ec22381a1043a)))))) (q (q (q (q (q (w 0x1e1260ec53503c2 0x2523c2c5351832 0xef44244c1f808e 0x11f44164c21876a) (w 0x98c21d4c23885a 0x2fe2612c51b095a 0x2fe637b868503ae 0x2c5e11b8b170479)) (q (w 0x309e1db83bf0dd5 0x71a614c4ad0f35 0x162c10084b50f1e 0xf5441a84e50f12) (w 0x92c383478f8a6a 0x153c1c24707849e 0x17ea1c2c3d90672 0x29922a7c1e303d2))) (q (q (w 0x14b460a89d3077e 0x146c34286ff138a 0x29960c281a0906b 0x1e2425a893506c1) (w 0x86c5b849358b22 0x6dc00f83669857 0xbdc231401f80de 0x30be23984d8985b)) (q (w 0x137a618c50d038d 0x441244c338622 0x30d613182bf001a 0x75c0c180b10139) (w 0xefc42e409d8356 0xc6414b4c37876e 0x30ee19c83629873 0x12a45ed4c3d87b2)))) (q (q (q (w 0x18e418884e109be 0xcec4ca46398c4e 0x10544e08a00932b 0x31441d4a0196b2) (w 0x217a61fc20517b7 0xf340a98c19088e 0x310632889630b6a 0x146c2da8c1d162d)) (q (w 0x14d4620800b0776 0x307628d83bb00ce 0x39c620c0670cb1 0x1f6a60ecc1d133a) (w 0x20345638251005a 0x196c07386e308e6 0x5460747db80ce 0x307436d87db0daa))) (q (q (w 0x7841e6885e802b 0x194444985b512c6 0x16d458b47db8caa 0x303e44981e1101b) (w 0x303c35a8bf91019 0x1f6c00c800b005e 0x19c1dd80150a36 0x2fe633f8c348fb7)) (q (w 0x16d44b18795084d 0x17f23cac7db0776 0xa444ca8a81028e 0x2bd419d806d1662) (w 0x53444981270306 0x1f6c01786c08fb7 0x3104449801903c6 0x273a540c7590e02))))) (q (q (q (q (w 0x60c3ed89cf80de 0xd6c2e480588fb7 0x202c0da82910192 0x1f6c10181cd1436) (w 0x1f6e0c1814d0166 0x6d42c7835b00b1 0x172410185511436 0x1660c189cf15ea)) (q (w 0x1b6c3b08a810de5 0x2b1a00ac0150f2a 0x4415f824d0492 0x542938a708f2b) (w 0x7842da8b24802b 0x2cb43ed86bc9017 0x1cfc380880b0dde 0x20c2da86d70d26))) (q (q (w 0x20c3498b609017 0x1c944a686669503 0x10b44b0847d0e4e 0x26340d380af0a32) (w 0x16d4349860d0cd6 0x224c37746678e76 0x2a0435e880b0cce 0x1d1c04186d70e76)) (q (w 0x1f3404180150e86 0x199e04180150e76 0xd523e6c5311825 0x146c1db880b8682) (w 0x9e46138c28929b 0x7a44f042798806 0x234181840492c3 0x13fc61844058122)))) (q (q (q (w 0x303e27483609503 0x2b415f83410a1d 0x89c0cd4c138156 0x213c22f42218442) (w 0x30762828354909f 0x2d9a614c0c10875 0x261a618c3b7077e 0x2e6c2a983cd096a)) (q (w 0x30543ab88930de6 0x146c3d481e10d36 0x310e130894c930f 0x12b45b389870e56) (w 0x158c6188b570f36 0x100c24e49878ec2 0x12d45714b578d36 0x25ac5ab8986988b))) (q (q (w 0x2b5c4c3c7611242 0xf9c2f1879495af 0x2b4c25683bb12c6 0x1e561dd867e8bc7) (w 0x1072569c4731799 0xb41244b57863e 0xcb4375894d00ce 0xeec33f842713f2)) (q (w 0x267c4a64bcd8d52 0x1cb24cfc51b0aae 0x1b0a623c47708d6 0x311e62386bb08d2) (w 0x9b423c891f0c65 0xa404a46338196 0x1dfc0d887888053 0x2faa48fca8b0f1a))))))) (q (q (q (q (q (q (w 0x80c6024beb861e 0x30160c189cf132a 0x67c4e78a0915e9 0x281c0c18995180a) (w 0x14c09d8040939f 0x8642668ae28277 0x177402480408433 0x26418386610093)) (q (w 0x86446384130822 0x30440fa81fb088e 0xefc1cb83570cfa 0x5b4266859e8433) (w 0x111a266c1fb088e 0x1260fd81f50092 0x154c504c8930d69 0x47e08f81a695c7))) (q (q (w 0x2b8c25a84db02e6 0xe7418d89af0c06 0x1b1435b8413082a 0x180e3cd84a3027e) (w 0x180c1e688931505 0x1acc36184670432 0x1b3422381f9159a 0x180e0f085630cfa)) (q (w 0x2a0e45c84ff06a9 0x1a14376816d04c2 0x136c25a85531126 0x1c3c41b81e10a36) (w 0x154e23a879b0946 0x1994571c0350dd9 0x154c0b387f2980b 0x2a0e28d8a828aa7)))) (q (q (q (w 0x17745418b1f0275 0x7d41308b3b159a 0x154c36a86810cc6 0x105418d8307106e) (w 0x154e0fc879b095a 0x1cdc03380310ca1 0x154e41b85531507 0x11d426c84b51451)) (q (w 0x2c7c2ee813a9893 0x1a1433281f50b3e 0xc6c44989c5106a 0x1b840f08c49060e) (w 0x2daa41ac3cd0aaa 0x167c25a892506be 0x127c05c8b3b0196 0x11d42b188350d02))) (q (q (w 0x128c25681f9079a 0x54c37f40b98f36 0x7e422386e71126 0x154c0f080b90d62) (w 0x133415440b98c06 0x217224fcb9b0d0a 0x154e0fc8681099a 0x104c1e6849f173e)) (q (w 0x274402486788c07 0xc1c18d86030d62 0xe5c1db83bf082e 0x62c50440b98172) (w 0x78436681f90d66 0x1e5c52586d28c07 0x2c1424a814509da 0x103c26c84e10342))))) (q (q (q (q (w 0x62c602440f960e 0x2642078411062a 0x1b4e0f0879b0946 0xf3420689c50d29) (w 0x2e7c3cd84a30da6 0x984405469588ea 0x10457b832b10ba 0x2cec22385dd008a)) (q (w 0x7d40fc86810cc6 0x1e6c256870f0a36 0x10aa34ac6950132 0x26433c86d38bba) (w 0x1a5435881f503f6 0x441278a148d2b 0xefc1db800d186a 0x1a3c130843a8e1f))) (q (q (w 0xc5420184cd015a 0x1e6e38785750a36 0x4c10d80470125 0x1334007800b00fe) (w 0x1c3c3cd8411079a 0x60c0cf8099015e 0x7d41db839703c2 0x1044060879a8127)) (q (w 0xedc1cb849f079a 0x67404981fb077e 0x7e445385528127 0x24e1df83b70126) (w 0x12410b82f50129 0x111c04c8679008a 0xefc04986b113a2 0x180c05c8695076e)))) (q (q (q (w 0x12d454982388093 0x311426d40938b3e 0x1b0c23389d702ce 0x128c6088b710a5a) (w 0x1b3459d87d70f52 0x24a05cc51b0cfa 0x104c1e680938436 0xd45a2419f88ea)) (q (w 0x104418a840307f6 0x24c04c8397079a 0xedc3eb84ad0946 0x11d428d85550af6) (w 0x1f5c25180b9033e 0x146c2aa857b072e 0x29dc33c40938092 0x12bc0d78c1712da))) (q (q (w 0x67e358857d0946 0x11c35881af0129 0x4dc21d43fb8cf2 0x5ec2bc80530a06) (w 0x98402383fb095e 0xc6c1e687370cf2 0x104c4e88307062a 0xe5c1db83bf082e)) (q (w 0x2e45b1851b033e 0x2e618a895c80a7 0x1ac404c84230cf1 0x126024809300a6) (w 0x4ec25680c1134d 0x984029c177008a 0x220435d83070cc2 0x111c1ea8837082a)))))) (q (q (q (q (q (w 0x7e410c81fb0cfa 0x4de0bb889a8127 0x111c04980990cc2 0x54c22340938cfa) (w 0x67e0a98c0482f7 0x29fc47f81d1040d 0x2b244e7819e8433 0x7841ea8881106e)) (q (w 0x2fa430788fe833f 0x1a7c1fdc2ab14fe 0x29c3478c231382 0x11d441b819f088e) (w 0x273c20a8b590d32 0x7841ea8ac9140e 0xc1c0298662833f 0x104c20a8881072e))) (q (q (w 0x20dc22386d504c2 0x24c1ea819f0d02 0x6f2029c1f903f6 0x139c54b419f81c6) (w 0xe7458281a10c8a 0x2b241ea83ab081e 0x103c5cc8ae2881f 0x158c0a980990cca)) (q (w 0x1a1224fc44703c2 0x11d424f80a9133a 0x7841ea8ac9139e 0x13362a38a0e893f) (w 0x26422381370cc5 0x7e4049849f0d02 0x1dfa029c04900a6 0x15ea049c8ff09ca)))) (q (q (q (w 0x1f6c4e74137983a 0x127e1ea8a071592 0x12bc27081af01ad 0x2e641cb857d0946) (w 0x4da2a9c473062a 0xd433041378a36 0xe5c208831b0c07 0x154c35d8261026e)) (q (w 0x278a2a9c3d50cfa 0x13842c7860f82ce 0x15f42bd84a30a8e 0xf5418a8b99072e) (w 0xc6c01a86648b1f 0x98409b83970822 0x163c59283d50dda 0x146c2a98475093e))) (q (q (w 0x154e28d885e826f 0x1b5434ac0350cc5 0x104418d80690d33 0x163c2a983d5072e) (w 0x20c09b87e508ea 0x14c02483d50a36 0x14e51c86808093 0x20dc09bc0350d75)) (q (w 0x163e084860a8aa7 0x20fa387c049130d 0x30a2266c8ff099a 0x2ffc281848f04c2) (w 0x10fc41f84a30aee 0x10aa3cdc5390a36 0x1d5c3cd842b82ce 0x1a6c0fc8583002a))))) (q (q (q (q (w 0x1f5e024870f03f6 0x137c1638b050c89 0x1f6e25b883f16a6 0x1f6a405c9710e55) (w 0xb7c00a87570856 0x7e436d87d71862 0x1a6c386856303f6 0x160c024896b0d82)) (q (w 0x183c2c6442b8e1e 0x543ab84b70f36 0x15f42bd84af0a8e 0x160c21580490a36) (w 0x12400a479b8e1e 0x8f23ebc70f0b06 0x1f5c3ab87db02ce 0x6743cd8c3105be))) (q (q (w 0x25ac360870d0ac6 0x10ae387842b0092 0x12421580690db5 0x8b40cf84468093) (w 0x7040ca85ec833f 0x10ae29a8213033e 0x1c3e33186dd0d9e 0x46a3cdc10f0bd9)) (q (w 0x7a08dcb07132a 0x2c1c2e6811b0f2e 0xeac208401f932a 0x281c3ba411b8626) (w 0x29fc0a382188faf 0x154c330421997d2 0xd5c2d488c71102 0x2222a9c4070092)))) (q (q (q (w 0x20d6216826100d2 0x217e39b80350cf1 0x18143058a950431 0x104c1ce8415061a) (w 0x17740e482069103 0x1e2447082010466 0x745c841c989ca 0x722103c36106c6)) (q (w 0x1cb424f86ed033e 0x20dc34786690daa 0x231403484150636 0x182c44082070662) (w 0x16a43eb885f0c0a 0xe7441b831b061a 0x146c2098415072e 0x40c322419f8e02))) (q (q (w 0x21f413686c7098a 0x2d3c24a85f90c92 0x16a454141c9862a 0x158c1ea81c907aa) (w 0x67c1e98701079e 0x217e2d4885e833f 0x722440c5a90ee9 0x67c02441c98e02)) (q (w 0x67e5f68553080e 0x1194505883511c5 0x154c0cf846f106b 0x154e44987e2833f) (w 0x19842a9842b0d69 0x19f40cf8099010e 0x1b3404986c31732 0x101c02485a9118e)))))))) (q (q (q (q (q (q (q (w 0x1e6c0e9455386ae 0x6843f5479b8426 0x724134836109da 0x104408d839d010e) (w 0x1f8e0418563062a 0x3dc19e816f1629 0x1e242e68919002e 0x17bc15580930676)) (q (w 0x6c42f3433d8c46 0x246400b83e101ee 0xcf41b182ab003e 0x21c20743e185e2) (w 0x179e340870e881f 0x1c4001825b1231 0x9bc19e836307c2 0x181430985d510fa))) (q (q (w 0x20c08d839d0bea 0x10442d487d70e02 0x3f2001c2f1062a 0x3dc12884a3015e) (w 0xa3c0b8829909c2 0x67c00187e281fb 0x101c02485a90aa6 0xcf61ac887c8007)) (q (w 0x17cc2df807700b5 0x1b1c26e816f0c92 0x2464165825509c2 0x2e543cd405b8e02) (w 0x9bc02d86ff138a 0x1ac44b783650ed6 0x16c1af887c80b7 0xf4c1e781c9067a)))) (q (q (q (w 0x3f433c856307aa 0xc1ea840d1102 0x12429c851b0b52 0xe2a9819f080e) (w 0x12bc26c88cb0239 0x1554114852d0946 0x1aec04c860280b7 0x2a5439886ec80ef)) (q (w 0x127c21586ec8393 0x19a434780690daa 0x7260e4872d0132 0xe1410080750809) (w 0xc341038377135a 0x1f5c20383570822 0x1a642a781a080eb 0x162c0348623029e))) (q (q (w 0x139419c8b4d0f12 0x81e08d870109da 0x2a543c08b5307f5 0x103c03a433d896e) (w 0x1a452a847d0dba 0xd96130811b118a 0xcf41b2839700e9 0x46c42f81c9040e)) (q (w 0x1c0428d85630fae 0x1242d4800300ee 0x1d60cf8099080e 0x26403a83d510bd) (w 0x101c0248003033e 0xc23388348007 0x1d604388928007 0x1de41b83150822))))) (q (q (q (q (w 0x1054209839d135d 0x19144388ac2833f 0x53444980b50a9e 0x27040cf8623003e) (w 0x7e5ac8c1b140e 0x17541b0801d00e1 0x181427681870f2e 0x46c043839d0342)) (q (w 0xcc331401d8e02 0x264001806900ee 0x125400e40b5906e 0x13b41b08269169e) (w 0x21c08d87010342 0x7618a8411073a 0x1fac59680930bcd 0x20c03488f70d02))) (q (q (w 0x20dc04c801d0006 0x1bfa00ec0b50ac6 0x7c42f40b58446 0x1c042b186d5165a) (w 0xc00e8bc700d2 0xc20a80390636 0x46e0198668803f 0xc00f80990072)) (q (w 0xc6c08d401f803a 0x740c3c4150072 0xcc009419f8006 0x2645bb87f700ce) (w 0xc00e801f033e 0x7e0368570803b 0x67e03488f70dcd 0x6da0e4c5a91451)))) (q (q (q (w 0xa5c1af826d1666 0xf542fc8649169e 0x125418a83cf07a6 0xc5420b83ab169e) (w 0xf3c1e987010ac6 0xc0cf801d0306 0x2d3a103c01d07aa 0x1164111c4b517d6)) (q (w 0x1bd4216847f0a5a 0xcf618a87010ac6 0x9b419e8223117d 0x1c042b1829704ce) (w 0xc542aa83cf07a6 0xc103801d079a 0x99c13680b48447 0x88c1ea887b016b))) (q (q (w 0x81e00e8003040e 0xa5a111c69f1115 0x81c206833d84da 0xd7c4274365803a) (w 0x29c02d43e184ce 0xa4c128898f0866 0x10b423f852d07c2 0xc28d83650446)) (q (w 0x74103840d079a 0xf54001819f0306 0x26433c405b803a 0x16c10380030066) (w 0x27da02dc01d07aa 0x158c4f887130b2e 0x16c00e83cd0006 0x94407c419f8aaa)))))) (q (q (q (q (q (w 0x111c1498b490466 0x146c05a89c5133a 0xf344c186b1081a 0x741ea819f0dfe) (w 0x16e103800300b6 0xc02d8bc71115 0x741ea800312f6 0xd64224401d80b6)) (q (w 0x2cb4001405b89d2 0x11cc5e340b58b52 0x2d600e8003016a 0xa07cc03915a5) (w 0x61e00e8473030e 0xf5401c84730e6d 0x7400180b5030e 0x61e23986ec816b))) (q (q (w 0x46a0cfc4730da9 0xc01c809908e6 0x1cda001c0b5003a 0x1d6a00ec76b08da) (w 0x18cc37980b58426 0x12dc13686c10db6 0xc02487c30e56 0x282c001875700d2)) (q (w 0x9441988ac68237 0xc1c1e682930efe 0x9b41dd84270842 0x88e3ca85e2840f) (w 0x136432084a31819 0x19fc213830713f2 0x146c1038737096e 0xa4e11183bb1416)))) (q (q (q (w 0x31c2a8816f0b1d 0x2fa447f84cd0432 0x27e452d87a68433 0xa4c1dd867f084e) (w 0x46e08d85b50236 0x19fc4978c430ec9 0xc36083bb0b6a 0x2fdc52942938236)) (q (w 0x12dc3ed84df07b6 0xc018865886cb 0x27421f0c11b00ce 0x2a5410c43fb8cfe) (w 0xc1c20e83cd0fae 0x88c1fd84b709b2 0x146c2bb84a3095a 0x1414130894d08ce))) (q (q (w 0xf842da83bb13b2 0x1e9a10cc11b0526 0x16d42bb84ad17fa 0x1414130894d0a36) (w 0x8643ab83bb13b2 0x25ba08dc11b0006 0x19c2224219938e 0xc3e18ad68527)) (q (w 0x2034479823a87c3 0xf841dd82230d62 0xf8600187c30a36 0xfee34d8b3b0ec1) (w 0xfec11186b116c1 0xf8600187c307c2 0x6c422743fb8236 0x103e25b840591e2))))) (q (q (q (q (w 0x1cac13684b70169 0x12dc3c840b58006 0x9b405a86f3081e 0x46c00180390e56) (w 0x1a3c5b040b587f6 0xfec2da820687f7 0x3e405a811b0072 0xbc32b40b58236)) (q (w 0x3e605a811b00ce 0x5208dc17d0465 0xc02480f90b52 0x160c1f0404980d2) (w 0x1a6c07c85c1002a 0x88a024c0490006 0x3e400180150b52 0xcb2001c04900d2))) (q (q (w 0x5621389f90066 0x1342024c5c70bfd 0xfb41b540f985fa 0x11cc357872e840f) (w 0x141410340db81b6 0x1cfa103c537121a 0x1a2c1cb83a50b42 0x2b3411c42238ee2)) (q (w 0x81c3ac82231102 0x59c10a86a30502 0x1d343ba80db1366 0x7844ef42078dee) (w 0xfb42d78b9b0472 0x88e10a83150eb2 0x59c11182070e5d 0x1d8c06d89b313b6)))) (q (q (q (w 0x36e37b874d0eea 0x81e140848508bd 0x1db2111c31513b5 0x36e3b1893b01b6) (w 0x1cba1f0c31509b1 0x99c22843fb8446 0x125c24a836d0d4a 0x1bdc3ba80db0802)) (q (w 0x2aec1b740db8e9a 0xadc17f8096881f 0x10761e6836e812f 0x1f5c29b81c10a1a) (w 0x125424c888d0b06 0xd1c535442b8dee 0x114627b836a888b 0x36e3a6842b01b5))) (q (q (w 0x1fc2215cc3506a9 0x20cc1a744978a2e 0x127e0628bd28933 0x13361f483b3083d) (w 0x107a26eca5506a9 0x272217cc3f305f2 0x24404a832d00ba 0xbe461a83e9083e)) (q (w 0x303a02ec26304c2 0xa3217cca5305c6 0x3a22a8c37107fe 0xae22d84590056) (w 0x83a0adc15b127d 0x10822a9c4f109fa 0x11cc3934571876a 0x2ac056850e8b1f))))))) (q (q (q (q (q (q (w 0x1b5c04186d88b2f 0x178e2788bb08bab 0x179e3a880830bad 0x190a2f7c3e70dc1) (w 0x1d0a2fac0030106 0x296a2ffc5b5179a 0x87411b46038b6a 0x2fe50181f9017e)) (q (w 0x15f44d381fb0181 0x15f62da825f095a 0x2552319c3eb16ad 0x15f2345c267096a) (w 0xfac1e5457d877a 0x16d40bd820a8797 0x1abe40d86968d4b 0x25d2352c0830d4a))) (q (q (w 0xd94150873d08fa 0x26340fd8575088e 0xf2c306820b0e72 0x212434986bd0dae) (w 0x180c2b187430e8e 0x24bc380818b14c2 0x1a9428c83bb0b6a 0x82c48b80be8417)) (q (w 0x1aa105c5b50ac6 0xd961e582a18022 0x15d634b80830d25 0x29843a184750d79) (w 0x1afc23a87508d4b 0x2fc1b246c794c2 0x1a9404186c71036 0x16d449786030416)))) (q (q (q (w 0xdc2105c0390776 0x21240418a210a6e 0x924125824d158e 0x82c33f82bf0022) (w 0x180c2da8031125e 0xcb40bd87c68417 0x82c2da867f084e 0x206c2ba417b8c1a)) (q (w 0x1aba2bac17b06cb 0xd2c2ff817b0006 0x5ee1058a610aea 0x5ec1dd8365017d) (w 0x23ec3068a630b6a 0x82c0bd83bb06ca 0x3414640bf8b6a 0x10941b6817b85e6))) (q (q (w 0x82e1de83b50b6a 0xfac1b2c00d0075 0x82e1da83bd0416 0xd961da83bd06c9) (w 0xd941f5828706d9 0x14443f7420b8416 0x15d61f7842086cb 0x15d2105c5b50416)) (q (w 0xafc5b945758b6a 0xef41908419001a 0x16d44994419876a 0x15d420c820a8bff) (w 0xed4150420b8bfe 0x16c419684270776 0xa862da820b0066 0x2d6a20cc4f10f49))))) (q (q (q (q (w 0x8ec0b0815b0a06 0x29ac56785b502ea 0xb5403583470832 0xa841de842713f2) (w 0x56e10585b50b62 0x269a150c3e50ae1 0x111c16a82d1014e 0x16d41de87c7084e)) (q (w 0x106415f8b2c8833 0x82c2da82a102b6 0x82e179836c82b7 0x16d40ad83eb084a) (w 0x1e9c2998ade82b7 0xd45a2817112fa 0x93c14180390eca 0x4415f80bf0552))) (q (q (w 0xa8449786eb001a 0x16d41b2815b0796 0xaa60f789e082b7 0xd961eb84bd0b21) (w 0x106626382871621 0x1ea1c1c2130705 0x5fa03dc55903ea 0xd522acc10f022a)) (q (w 0x19042bacc350772 0x7ac5df46038a3e 0x189451e83628c1b 0x53c34185f706f6) (w 0x1e0c47f8aa9097a 0xdee25385491262 0x624385835b0369 0x279c56086250bf6)))) (q (q (q (w 0xde458a86270c46 0xb342a4837b07b6 0x140424d42cd894e 0x92c126836a86f7) (w 0x1bc404186ee8937 0x1abe18c80fc8d4b 0x12ae2fe86470955 0x702049c3d50125)) (q (w 0x207c3a346479272 0x15342a586828d8f 0x1c3e28987f08dc3 0x65c0de80230c85) (w 0x1d6e295885b0426 0x1dfa387c5b70e1d 0x1c1a3bac33907b2 0x1cea383caf1005e))) (q (q (w 0x69a3c0c0830006 0x231428487919786 0x15b42b583970946 0x117a3cbc2610a3e) (w 0xa043d2c0a9015a 0x21723e1c6970a66 0x17523edc3fd07ee 0x257a3f1c6d90006)) (q (w 0x2092406c0ad0152 0x297c48148258a52 0x18fa419c1130152 0x16945fd48359296) (w 0x146c2cb48498a4a 0xb24162484f867e 0x213e2aa884e858b 0x304a2a2c54507bd)))))) (q (q (q (q (q (w 0x30d4131885f8ab6 0x190a440c4a30876 0x11f43e180051846 0x1f0e053800b001e) (w 0x1e5a446cbc71789 0x2f523cbc1a109ce 0x154446a489b88de 0x213a2a8c33f0a6e)) (q (w 0x11b444d484f8a5e 0x229e1a282be9137 0x1a8245fc3ff057d 0x25429782ff060a) (w 0x344138844e8d43 0x232e19b834e918b 0x674007834b00d5 0x1ae0ce806a91ab))) (q (q (w 0xbfc5f948e1801e 0x3c1b4828d056e 0x22fa478c1190016 0xa7c41648bf87f2) (w 0x22fc1b6836f11e2 0x6840f686ad184a 0x60c19f80ad014e 0x194c46a8643087e)) (q (w 0x1ab2416c00b001e 0x10fc05a81831186 0x80407f8834816b 0x6840f08237047a) (w 0x230c35685b30a86 0x1aa4007800b0306 0x2d6470882d016a 0xa3207fc89b0009)))) (q (q (q (w 0xe2c2cc482d85e6 0xafa1c5c4d1057e 0x10941d983b9063e 0xee449645998842) (w 0x16641f883e7057e 0x25e456045998b5e 0x2d44ce8654906b 0x2d6054800b001e)) (q (w 0x18fc009817112f9 0x206c32a8039006a 0x1a434980ff0ca6 0x14a009c00b001e) (w 0xe9441081e10a42 0x4e00986809037 0x29aa40dc81b0d01 0x23f44a383311772))) (q (q (w 0x44c009881b0d36 0x1a4c07f8653087e 0x2c34080a700d2 0x29241e44013801e) (w 0x109421082d3105a 0x1a400585af07da 0xd3c0f0889c8793 0xe94290881b80a6)) (q (w 0xa3c1e4869b1137 0x1ab434080690d26 0x22fe44e834e8793 0x1a4349889b0d59) (w 0xe2a44dc0b50d02 0x10941e5842105a6 0x226c34d85af07da 0x194429783c90d1e))))) (q (q (q (q (w 0x10fc08986ad0026 0x1a434980ff0ca6 0x2c00780b50d02 0x7e428e80528027) (w 0x251c35840ff8d02 0x1aa428b8053102a 0x1a434980ff0026 0x4e08980b50d02)) (q (w 0x14e2d783ed0849 0x2d605680a711cd 0x28fa1c5c4350966 0xf262318287114e) (w 0xf5434f86530a66 0x12d45a386b1096e 0x2b4054800b001e 0xf2244dc3cd0a22))) (q (q (w 0x2b4054800b001e 0x23342c988768793 0xcfc28a80ad0156 0x2b446687a511b2) (w 0x1c422c9c5270226 0x1ac23d2c0a90156 0x2c3c40986570126 0x2a400580ab001e)) (q (w 0x195410987a50d2e 0xa2a3d2c00b001e 0x2c419890306fe 0x4341c5437f8152) (w 0x1aa21c5c0ad014e 0x2c00785f506fe 0x1d432d483386ae 0xc5441b841100d2)))) (q (q (q (w 0x2c00786430f4a 0x99c41c843a90ef 0xc543fd88769073 0x126024817290ef) (w 0x229e009893b0d3d 0x10e434f859304c9 0x29c2328469016a 0x2d6289828f015a)) (q (w 0x10ea2c9c267052d 0x136426384a3186a 0x12d444084d8919b 0x164c04a8463060a) (w 0xc5405680a9014e 0x217a440c51f079a 0x233242fc2b70562 0x147c05680a7096a))) (q (q (w 0x4c440869e919b 0x86c28f838b08ca 0x4c32b488190ee 0x3c440852d11ab) (w 0x1a0c61748818016 0x1c744d08203040a 0x3c32b84b715fa 0x1ac435686890016)) (q (w 0x12cc41c846291c3 0x158415b82b109a6 0xcfc47085330b2e 0xf441ea83d70ca6) (w 0xe2c23288810d62 0x2c007810d0a3e 0x44c05680a9014e 0xf343d283150232))))))))) (q (q (q (q (q (q (q (q (w 0x23641b5411990ee 0xf3408985330792 0x2b40538c250a36 0xf54329833f0232) (w 0x2c00788770d62 0xf26005800f11aa 0x20cc354821b1091 0x44c42786970006)) (q (w 0x1aa61018a1a8b2f 0xa3c08c85970791 0xf444e186b08233 0x80c10286828793) (w 0x2b041e883d710c6 0x14cc29786570d62 0x165e344800b001e 0x1e1e12984a50f0d))) (q (q (w 0x2c007837f11a9 0x121bfc357051e 0x3c1bf871d08e6 0xdfe08c86930016) (w 0x1a244318bd707c5 0x114421d48338d46 0xe942cb88330946 0x194c1e680ad014e)) (q (w 0xa64129825106fe 0x1a4c14b82e704ce 0x1c7423987a50232 0x21dc18a800b001e) (w 0x12d440688d488a3 0x114435683c9169e 0xa5c129826705ce 0x1a2438e84730532)))) (q (q (q (w 0x4643498877062a 0x2c007837f0ca6 0x46405a80b88233 0x2c007837f0ca6) (w 0x194c05a83e08793 0x12b444d84a306fe 0x29c1e488770876 0x3c08c80ad0a26)) (q (w 0x16b451443c98016 0x277415686b109a2 0x44c08684a30966 0x436005800f0cae) (w 0x11ec08680b90875 0x144c05a83c90716 0xf341bf86530232 0x29c005800f10ee))) (q (q (w 0x150a053c315015a 0x149c22f845b153a 0x2a4009869f0902 0x112205ac113015a) (w 0x1f0a05cc44b149a 0x1a7c01c863f08ea 0x1c74053868f0026 0x1a3c05a800b001e)) (q (w 0x2c46a40a7814e 0xb4c21040b5801e 0x44e0ce80fe821b 0x206a08cc4650715) (w 0x1ab434983b1033a 0x44e03485210226 0x190a1bfc3b30841 0x22fa1c5c00500d2))))) (q (q (q (q (w 0x2ac58743c98762 0x3c32a82130152 0x20d432b40ab8016 0x15ac16686550156) (w 0x1a8c34480a90ada 0x17d435686b10a92 0x2c00788a70e3a 0x1ab4089865b03da)) (q (w 0x3c453871d0bea 0x217c46640ab8016 0xecc15f43e18a3e 0x147c08c42bf8772) (w 0x11461f884248233 0xafe2d7878b057e 0x2b405482f31859 0xa2c1f084628903))) (q (q (w 0x14b415f83070902 0x4642cc80130d3e 0x29c34d80ad0152 0x229c38e85f506ae) (w 0x2a6055800b001e 0x1a4c00284731119 0x2c453871d0152 0x218434940a9801e)) (q (w 0x2c3298533174a 0x56c34f86ad001e 0x196c053869b0026 0x3c05486530226) (w 0x10041ba400f8016 0x2a6232820e814f 0x2afa055c4a50ad1 0x29a056c18f0a3a)))) (q (q (q (w 0x3c297824d0496 0x4661d787868227 0x3c126824b06e1 0xebe125836c857f) (w 0x4941f0c26b0fd9 0x13640a384e303a2 0x12dc5f487c111fe 0x190c1d1839908e6)) (q (w 0x8fc31e839706aa 0xc54007824d0492 0x18fa0e8c3150822 0x7443208a950072) (w 0x195c233880916ce 0x14a429986550e3a 0x92c1b884f10a6e 0xabc15d82b5049a))) (q (q (w 0x92c1b683cd001e 0x13a41a641d1801e 0x134a11fc2cb0172 0xd3622f845902be) (w 0x189c240c61d0171 0x16662358a948b2f 0x126a31ec47b0699 0x14840544655879a)) (q (w 0x1a264d4863e8153 0x3c53f83cd075d 0xafc0e885330cae 0x744089865083a3) (w 0x8ec44382368227 0x7b43cb41d18b3e 0x288423a80050c86 0xaec15782b50226)))))) (q (q (q (q (q (w 0x144c10742bf801e 0x93c2b183af890e 0x1a3e0078249055e 0x1a3c32584870111) (w 0x3b40ce8249049e 0xafc325468f801e 0x2884347871d0bea 0xaec15782b50226)) (q (w 0xad415d8641001e 0xcba15fc00f055e 0x1902347c2a3006e 0xad415f863f0072) (w 0xafe00782bb055e 0x1a3a08dc21b0235 0x1234125824905de 0xabc15a82bb0c82))) (q (q (w 0xbbe15f865b001e 0x143218523041d 0x92415f865b0152 0x44c51085f5049e) (w 0xad415d82ef0e3a 0x1904245800f055e 0x3c15d82af056a 0xafc1c5865a8153)) (q (w 0xabc15a81131442 0xd32177c00f0576 0xebc2938a41015a 0x11d423586eb0cae) (w 0x2a431f82ef08ca 0x93c32082bf0cb6 0xad412582490576 0x2a6007824d055e)))) (q (q (q (w 0x11a423b86890cad 0x2b6054800f0492 0xafe1278489041d 0x44c51080ad0715) (w 0x3c15d82af056a 0x20c476864a815b 0xabc15a81131442 0x25a2177c00f0576)) (q (w 0x120c467438b825e 0x2b1c5b343af8a4e 0xabc12482be8907 0xbbc3218515001e) (w 0x14942d28900857f 0xebc32b80930ca2 0x28841778643057e 0xaec15782b50226))) (q (q (w 0xafc24180a9001e 0xabc15a82490576 0xbbc321800f049a 0x29b44108650857f) (w 0x2b1c1cb864b03da 0x3c126824906aa 0x190c28a80ad0cb6 0x149c31e43af85de)) (q (w 0x93c32880930cae 0x2d9c0898a210496 0xaec15782b5075e 0x2eaa125c0a9001e) (w 0x93412485630a2a 0xabc1778643075e 0x66a1d7c00f0576 0x88442481150fe2))))) (q (q (q (q (w 0x1694044850f08f6 0x14941d7864b0aaa 0x190c28a82bf0496 0x92412780ad05de) (w 0x2002044c00f049a 0x11cc0028643049a 0x2884044871d0152 0xaec15782b50226)) (q (w 0x2072056c00f0492 0x196c056819b872e 0x11cc002864300d2 0x44c51085f50c96) (w 0x3c15d82af056a 0x2b605480890e3a 0x128c28f8bbd0875 0x92412781ed0ade))) (q (q (w 0x192c23980050c86 0xad40898a210bea 0x1c7400782bb055e 0x2b427380a90112) (w 0x884034865a8443 0x2a423980050c86 0x44c51080890e3a 0x3c15d82af056a)) (q (w 0x1a40d0865a8443 0x2b427382210aca 0x11cc32580050c86 0x2a4044871d0bea) (w 0xad415781131442 0x12a044c00f0576 0x208c10740ad87e6 0x12f449841138546)))) (q (q (q (w 0x7bc2b5422180be 0x194a124c5fd0d06 0xb4329424b80ca 0xa8e0178652849f) (w 0x20c19988fd0ef9 0x10c409a8578855f 0x16cc27d85430182 0x76209ac51514e2)) (q (w 0x1df405783ad03da 0x1d3a09ac19d026a 0x3062db80c1025e 0x67406081350ec1) (w 0x1d1c3f582930ef6 0x24540ca811c8183 0x4d60128a8e825f 0x194409a814d0dfd))) (q (q (w 0x2bc3a380670fd6 0xbf4180836c826b 0xaee216870283b3 0xafe0f784a70add) (w 0xbbe05781a70fd5 0xbba1d7c09912b5 0xc3be87eb03da 0x1d1c06081350eaa)) (q (w 0x4d61f28afe8183 0x47a177c3f91869 0xfbc5b9411f8242 0x10c620387a287cb) (w 0x32c3b744838fe2 0x14fc23285270ed2 0xb436587a315e6 0x10bc033864b134a))))))) (q (q (q (q (q (q (w 0x120c37e448d880e 0x17ea217c42f091a 0x66431d4483945e 0x14cc07d82070cb6) (w 0x2e5c28c842d16f2 0x217207dc4651292 0x6661c382f505a6 0x81e193832110b9)) (q (w 0x1b9c36c8719124d 0x14f436e88150fde 0x1acc28987f10d9e 0x16dc579848715d2) (w 0x123649d86dc870f 0x1b92291c9070b35 0xe1c36d45659246 0x17e4518897e8af3))) (q (q (w 0x71a2d2c61b0c3a 0x11240618267100a 0x138c2c645f58896 0x28c4ff85968c77) (w 0x120624085f68b2f 0x1b5437285b311dd 0x149c23d88ce8c7b 0x159437380930dba)) (q (w 0x1b941ab85d50c7a 0x14a453886e488f7 0x28c223dc47b0db2 0x15e2293c7410bc2) (w 0xc644de447b88f6 0x59c0be84df0cc6 0x2d2402e84328acb 0x129c28f8b150d9e)))) (q (q (q (w 0x20842b583970946 0x1a042b2823303c2 0x8042a486df0da2 0x1596061883480bb) (w 0xf6c02e456b889e 0x2fbc5a9858d12a6 0x1f8c37285490dba 0x1436b872106ae)) (q (w 0x1761c386e3172e 0x112c27781cf0485 0x129c21984290892 0xc7441f42438946) (w 0x152414782610486 0x159436742438a3e 0x90c38c8925089e 0xf6c02d85f90c62))) (q (q (w 0x26845f78b5312a6 0x1436b805d0d66 0x1b942a48721172e 0x1b7c36883570fc6) (w 0xe1c37184070dba 0x176319885c80b7 0x19c36b83a511b5 0x1b5434c80310152)) (q (w 0x90e57b84248153 0xbba18eca750dc5 0xeb423d42ef87fe 0x27745bf88ba870f) (w 0x1b441e883d70d06 0x15242c682050406 0x219436a444f88f6 0xe1e1c3844f16fe))))) (q (q (q (q (w 0xe1c227cb2b0db1 0xc7437386e308f6 0xc74373843f0e42 0x103a1c3c6e3091a) (w 0x1b72207c3cd0426 0x15041b8845512a6 0x216c0de84f90a1a 0x1b9c23d840f0426)) (q (w 0xe1c367852b063a 0x1c8459543878dc6 0x1b6449d847b0acb 0x1b8c18e86e7070e) (w 0xe1c235848c870f 0x14a422743878dc6 0x113e49d85410e42 0x113a05cc5a50171))) (q (q (w 0x1b8c23d85130912 0xe1c359831d0dce 0x11dc0b784e0863b 0x113e25a8930870f) (w 0x77428783930ac1 0x1b8c18e857883bb 0x147c2ba885c863b 0x12363ed879e8727)) (q (w 0x1b5a287c53706e9 0x82a2a0c00500ce 0x23a105c7e30332 0x105c04c8663009e) (w 0xe340cc8397060e 0x1ffc36d82d310ba 0x3ec3f1420b8416 0x158610583c481f7)))) (q (q (q (w 0x15e60cf80391291 0x169618f890910b9 0x98428f842d041d 0xc7c1e345d588ca) (w 0x18c610582d310ba 0x10441ea8afb0dcd 0x18c41d9838d0db6 0xe5c18389f50db2)) (q (w 0x16942b046318332 0x18c436b80050db2 0xcaa2b0c2d30af2 0x14cc3e7432b9456) (w 0x1b5c00286d90b4b 0xb4c42e83b30712 0x2f8435746318af2 0x5c407a80c3085a))) (q (q (w 0xad2319c5390d66 0x38429986d90a82 0x10b423f845d08b2 0x18cc17982f70d02) (w 0xbdc17983210cc6 0x158436a85790c62 0x82c16985610656 0x13c427e88508a83)) (q (w 0xe242468aff0dce 0x1a04141829b053a 0x1b941698199072e 0xe260cc836d0416) (w 0x20b2246c25306a5 0x7844f144f19626 0x292437388211582 0x12e426f816709e2)))))) (q (q (q (q (q (w 0x1b5c3c389eb057e 0xc1c36883770766 0xe2436a8579072e 0x82c37285410dba) (w 0x1e4c2c042bf8836 0x78430784de8973 0x1b9c41087211582 0x21740bd82f70972)) (q (w 0xe5c183841b057e 0xe242bc82d30332 0x82c37285410dba 0x82c1c482d30656) (w 0x217410d8af682f7 0x1b5c169841b0766 0x15e40bd86d9000a 0xf1c1c68afa857f))) (q (q (w 0x82c1698199057e 0x137c0b58b548333 0x27ac33188ff094a 0x1b6c1d982070e42) (w 0x2084431812b170a 0x1b5c0cc86e70a92 0x1b740bd86d9000a 0x82c37285790a82)) (q (w 0xe5c18386df0da2 0xbdc17984b882d7 0x6662948afe82f7 0x1b6a0b5c16b0639) (w 0x202436c4207875a 0x1a04418420b800a 0xbde4fd8a50857f 0xcae1fc83ff10b9)))) (q (q (q (w 0x158c23d80fb0dc5 0xcbc195897281f7 0x15dc223822d0b6a 0xadc15885570afe) (w 0x11ec37187e30d02 0x1b9a116c16b0ac6 0xbd41b6432f8e42 0x1f8c340885d0506)) (q (w 0xbd62b1847b0dc6 0xc9436d822b0cc5 0x146411682f50646 0x5ac2d086d7060e) (w 0x158c23d86e30fc6 0x12d45068720845b 0x270c3e5832e864b 0x1b8c07d87e309b2))) (q (q (w 0x1f8c1a2856308f6 0xbd42b1847b0dc6 0xc1c11684a305aa 0xa8401e805c845b) (w 0x11ec37187e30b6a 0xcac1b6403d8ac6 0x158c23d86e30fc6 0x1f8c340828300bb)) (q (w 0xbd62b1847b0dc6 0x2eb405d8037007d 0xb7428184370afe 0x1464256885504be) (w 0x5dc022813a807f 0x26c2022c681088e 0xcac407804100fa 0x12bc19284db02ce))))) (q (q (q (q (w 0x1ea42bf86e70946 0x146407d8681008a 0x11ec37187e3068a 0x8aa020c5570ac6) (w 0x10433180458636 0xf436d803f05ea 0x1b8c3f185a10dae 0xf6116856308f6)) (q (w 0xe5c20b80990d29 0x14bc5b4403d807a 0xc6c34a403f8b52 0x17fc36d403d807a) (w 0x1b8c3f1822d007a 0x217201ec56308f6 0x16d42be82a10796 0x158c23d86e30fc6))) (q (q (w 0x172020c03d0916 0x11ec37187e304fa 0x1f8a02ec2ad0ac6 0x158c23d86e31386) (w 0x80429b85f480fb 0x23fc2c886cf09c6 0x1b8c07d87e3152a 0x168209dc56308f6)) (q (w 0x11ec37187e3186e 0x10241a741778ac6 0x28c2cb8b4f09d2 0x8b616583528147) (w 0x103420584d9169e 0x4ec1e883d70146 0x1b4402e81770dae 0x3ec14783570dbe)))) (q (q (q (w 0x11f436e848b0d66 0xc9402086db007a 0x1b8c3f1807d0dce 0x112201ec56308f6) (w 0xcc4274836b04ce 0x11f40af845e8083 0x134c2998281085a 0x2a240e9405d899e)) (q (w 0x28e12988aa80fb 0x3ee1eb83090821 0x4ee212816b0841 0x21a20afc28915b1) (w 0xc436a41778a6e 0x97e033865a83a7 0x2d444b283eb0725 0xbd619f825f004a))) (q (q (w 0x10520e9c1d304bd 0x285c59f43098132 0x196c01680250cc6 0xbd436d81d300ce) (w 0xcae2d7813a85eb 0xee442e432f87da 0x65c04b828c86d7 0x1fdc1c180df032a)) (q (w 0x280204bc99d0426 0xd945a743899462 0x1b4439083151582 0x20f21c6c9ad0dba) (w 0x15542ce813d02c2 0x5861d9836a827b 0x46e58c811b0b71 0xdae41f88ad1781)))))))) (q (q (q (q (q (q (w 0xbe20efc53103bd 0xa7c53442e185c2 0xb7214fcaeb06e2 0x18440e342dd95de) (w 0xdbc1b6850d04ce 0xd8427480d285f3 0xc38240d386ce 0xa143e943718e3e)) (q (w 0xa243e943c78a6a 0xd14436441b8a6a 0x874159889088bf 0x20c35f447b8a42) (w 0x30d421944b98d7a 0x134e4618752899f 0x1cca278c8c30e69 0x140e50586c908ee))) (q (q (w 0x1b622a0c8c30ef1 0x133a2b0c6d7000a 0x39c55844cf8a3e 0x1d0c04187508aef) (w 0xcd41cf87f88af3 0x15f603382b4873f 0x16461d983b90ec9 0x137421982db041d)) (q (w 0x16d45be44dd84c2 0x13b42ca459783f2 0xa4400f85c9036a 0x6d42d381b68b2b) (w 0x29ac1a3865a8b4f 0x218c12a84408b73 0x24742fd82c50b92 0x110c38544418986)))) (q (q (q (w 0xf64220835b0312 0x12543c182910432 0x9d413681ab03ae 0x1dfc19c84408433) (w 0x8641018589132a 0x75c24a826d04ea 0xb1c59a42198356 0x179a13ac2c510c6)) (q (w 0x119c47142c58a22 0x110e2d487cc8883 0x30c224ac3bb1841 0x14543f845c98776) (w 0x17d62958a708bcf 0x6622ffc52911b9 0x3c2e0419987f2 0x17be2ad85ee8b83))) (q (q (w 0x10ba03dc20d00f5 0xff40bd442f8a2a 0x11ee108847a82f7 0x1a82307c3b7133d) (w 0x124c25544038806 0x1276007849c8927 0x18e2255c46f1249 0x3b4357461188ee)) (q (w 0x3f623b80fc8c63 0x1bd223bc8d10111 0x1b2a319c6ed08da 0x2524430863988ea) (w 0x18f600280830072 0xa14320c0650111 0x201a321c0050882 0x1484321811304a2))))) (q (q (q (q (w 0x11940418441085a 0x44e31e8039000a 0x1bf231ec4670ed1 0x11cc39a464390c2) (w 0x67c42989a88caf 0x2b4c29c850310c2 0x20c19986570762 0x13ba089c0050226)) (q (w 0x1b52344c9b91726 0x1aca347c6ed057a 0x1a3c23c86b5057a 0x2f0409488288d1f) (w 0x1524124469583d6 0x7bc5e042498556 0x152c1bc856c8d3f 0x10b423e87c88a97))) (q (q (w 0x43449946a18a66 0xbc1f2410d87de 0x20c001873c87cb 0x1abe29b86f48d47) (w 0x2aa11ac2e70469 0xb8c49840ab8592 0xc35e42c985ca 0xfa41bf46b18d96)) (q (w 0x1084169842486ff 0x1c1629e87688e07 0x1d1439a89570ed1 0x1b2c21780390be2) (w 0x1b2c32e87530a26 0x19432545f18a26 0x24cc179865e8cbb 0x4364048199021a)))) (q (q (q (w 0x10841e6877f0e09 0x10bc3a2833305a6 0x66608687530e6a 0x1fc43b487d10df9) (w 0xc844c585130a7a 0x150c0cc84650cbe 0x1b920ccc5f10c5e 0xcb40b28423173e)) (q (w 0x66415882b70d5a 0x13c026416591de 0x125c4c1808f1626 0x2b141bf81650dfa) (w 0x1360cc82b707d2 0x1d4c3a283970f39 0xfcc32f83b9021a 0x134213842507d2))) (q (q (w 0x2ecc37e404d8862 0xd041d989d8809f 0x18dc3148100821b 0x65c48d40bd817a) (w 0x13408987788203 0x594457875e82cb 0x6664d784d882cb 0x5fa199c3d517d1)) (q (w 0x8dc09885231642 0x192a1f4c2150476 0x98409c4431805a 0x4e628f842d1846) (w 0x98619a83370ee5 0xd3a24bc0651349 0x3ec130c35304c2 0x1cd400c877d0ee2)))))) (q (q (q (q (q (w 0x2d42291c0690e8a 0x148c3af853d87de 0x1a43a281650ea6 0xba44c58b648a47) (w 0x18be0c788188be3 0x179430e86f904f5 0x95c2f8899b0c4e 0xe8c5af8317052e)) (q (w 0x59438f87710732 0x1d7a13dc6770e6a 0x18bc37e827b1012 0x148c21880250046) (w 0x18e4365819d0062 0x1d4c00c8009092e 0x1974034874502ca 0x10c41a380a684f7))) (q (q (w 0x99c29080fd0cee 0x14bc24b86cb10fa 0x1a43a281650ea6 0x1d7c13d8539062a) (w 0x1cd4018865c814f 0x9432e40a7814e 0x5943a9827b12ce 0x29e05380690e8a)) (q (w 0x19dc5af83cd0611 0x1974016877716a2 0x1de4032804d0ebe 0x1d140b28753014e) (w 0x7ec54c40a780d2 0xc5e1d8826084f7 0x194c1ccc0310e51 0x176403943a380ca)))) (q (q (q (w 0xcd419b82ab162a 0x204410443189da 0xf541cd83850826 0x104402b84de870b) (w 0xcae19586da80af 0x21721cdc39710c5 0xfb41f885610faa 0x22cc2cd859f0a0a)) (q (w 0x85429885af0bde 0x148e17a86d6892f 0x6d22cdc2691425 0xadc1e045e5917a) (w 0x13ac4e543c1855a 0xc7629c831c8be3 0xc7437182bf0fc5 0x65c1e686468c5f))) (q (q (w 0x1a04539865b1606 0x18bc37286e70a6a 0x39c32d462f8db6 0x84c0de80670c8f) (w 0x18bc36c81130dae 0xe42317c31d0dc6 0x15843c187cb0402 0x192e01e86e50dce)) (q (w 0x15843258281142d 0xc7437180ed1292 0x197628c88a48c97 0x6f40cb80e70ca9) (w 0x1a0429a82130706 0x19de18a87fa8cab 0x1b5434785610caa 0x3b40d586d70c96))))) (q (q (q (q (w 0x192e18e86e30c5e 0x80446486470379 0xf5429a87831152 0x1b94373862f0db2) (w 0xc7437182f50fc6 0x18be325851f085a 0x18be31789110d65 0x192e340847f0e0d)) (q (w 0x173e08e88790b9d 0x25242b0851f09b9 0x137618e86e30fc6 0x1956216864b08fa) (w 0xab410782510529 0x116c13380e70516 0x10b431785351622 0x6ac34785610a3e))) (q (q (w 0x1b8c36a87e30c96 0xbec0ef420f863a 0x18bc32a820f08aa 0x77c2bb828a83bf) (w 0x1f120efc6550c5e 0x18bc32d820f832e 0x14d40ef846301ce 0x12c426741df885a)) (q (w 0x196c464855b10ba 0x10b429a80e708a6 0x2ac431784c70a3e 0x147c21686810b9e) (w 0x192c0d5868f0ac2 0x195431781df0992 0x71a0efc31d0dc6 0x77c28683430c8e)))) (q (q (q (w 0x195434785610a6a 0xc7432581ab0dc6 0x71c3408b02838f 0x89c0e3862f0802) (w 0x80417c41c78c5e 0xa2e55d850e83bf 0x1c217cc4f90afd 0x1dfc2ec801b0676)) (q (w 0xc3c20682ab1516 0x1044163856880e3 0xe44511430f8752 0x118e17a87e288a7) (w 0xe9c1d686d70dca 0x21d427cc31d0dc6 0x9c04b80ea8aef 0xe440de898306ea))) (q (q (w 0x71c10980950a6e 0x1c204bc28f10ce 0x1dfc3c682e10672 0x6ac36886df0822) (w 0x15dc0e386dd08da 0xc7437180970db2 0x1c4206829680e3 0xa3c04b86d90e32)) (q (w 0x1b7418e86e308da 0x1c627c8577038e 0x141c38983cd0151 0x1b5401e86e50f8a) (w 0x4bc1c700e2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139102516093015),(2,6980034645),(3,76775866388575340004229286),(6,119860593524871),(7,163),(8,119860593524883),(9,1335399),(10,633901772974231068242785927337),(14,9371981927318366920809),(15,14647106643980540108804),(20,122059146903687),(21,609138438975003871658447847592),(30,139101711269940),(31,9408979025751449460898),(32,74357129229002821289697363),(34,6510256145),(36,32038674262801896899411984),(37,14899863687),(38,138555177050236),(39,9298172441277567565878),(40,1148518521837527202),(41,140202833797328),(43,5172633493306766785719396249239600),(44,21103644583925042700473246135189913604),(45,70126184053331279255101492),(46,1144045711421718729),(47,57180980633648),(48,100067639189659),(49,14161494171),(53,14228275253),(56,824257694365458484),(57,10256777048639016419346),(58,51130982113313),(59,436900845800841269),(61,139100771729555),(62,1040435980145189009),(65,16979255381),(68,1196166),(73,572013784035156041),(75,1148518522373808180),(77,633902377325937933076073472041),(78,17614035657403322253988199937570127876),(79,16711950505),(80,140754200223925),(81,436895898602676297),(82,572017632124526614),(83,16912916604),(85,68727664648261),(86,15101190279),(90,1884323),(91,1315075283132653572),(92,1416247061962520352205627439264572794152222786),(94,1044934630695026850),(95,16980385975),(96,139649050722388),(105,727940178971566247381821734952),(106,10847144907794660253702),(107,140750240579633),(109,7181353014),(116,819750800968704134),(117,1035923583082487942),(124,131407076188334),(125,572010485164662857),(126,74962403583863701855608849),(127,16979877940),(128,136901949841555),(132,1806001728584532012),(134,123709756711113),(136,468412297619251205),(137,8120885333),(139,10773146266165894774788),(140,68725181620297),(141,76171477229691879910817937),(142,102266259734690),(143,3557171245),(151,1107986125325435042),(153,130304880115885),(154,135255031505111),(155,92368708108328),(156,8560329698826633248936),(157,1153045214564614196),(158,633902378470275654318923940002),(164,30239925592079),(166,3691421732),(169,17181368495),(172,140754603073711),(173,16980386007),(175,127008023134343),(176,8302030245798761365556),(178,138546787311701),(181,121510062096436),(182,140200551743650),(187,118209782268051),(189,1153061706769506511),(195,900819989153259574),(197,17114833079),(198,17614218290707897049534109230584750124),(200,103366643851433),(201,1139538264241766564),(204,1010192321501883865282869149762),(205,121504424476725),(207,900818889641631796),(214,136350784438392),(215,12819202210),(222,12752183462),(223,9445872511697697562798),(226,118210252169397),(227,127005875404852),(228,140204713033950),(230,33539064520742),(232,9445881521647878914210),(233,117110068543540),(234,927845989125062799),(235,1491011),(236,16040779983),(237,136904768676053),(238,628949711360505988119847649435),(239,609133602644319878076600999999),(254,1153060604975915181),(259,1008905280966860852),(261,8301926644858544103476),(263,17114259603),(268,2576175538225112369901912153579564),(270,105015642783906),(271,77078245444448234050519202),(272,572025879132758064),(273,58830852202569),(276,1148555359436914863),(277,53332018855953),(278,59929558425677),(279,1099008066617647141),(280,68725181481011),(282,69827377619015),(287,443746485560885968408930794088100249837640),(288,123314270960358154520010800),(289,9445881507354227892414),(290,20771337580030681127413450389388836868),(291,3652860698394811244615),(292,2576175536713438473953523349798958),(293,117659891974230),(294,116009349562502),(295,117657543254102),(300,1459208065542299652),(301,1459212463857246212),(303,117110069051444),(304,3911124121526622298118),(306,116561924391109),(309,56631426146377),(314,4686036001855420047430),(315,12027664488512367419398),(316,77380661434360919186120824),(317,9445881522748866937005),(321,8043748802220925706402),(325,9076798001593164742839),(326,1035941177416278150),(328,47832917008403),(329,139652272300158),(335,1108013616874578130),(336,1153060607929049303),(337,117659086766166),(340,4649142514806572949550),(341,15053020595190753755202),(343,139646433157205),(345,103915996954786),(346,113810326306950),(348,140204712566946),(349,1044962120432017574),(350,15503646901),(351,1040455223410589748),(354,139104664338552),(356,69827377635407),(358,314474552932217187748400349239),(366,4949492319301976595413297863753896),(373,38387453479846891496267846),(375,122609976647877),(376,69824827482185),(378,118211795648564),(379,3837386691972967055367),(380,9335178530961013309619),(388,53332622835729),(391,563017030140936269),(395,4612163446722368446470),(398,16711581748),(402,7933005274184778899508),(404,32038674249289998237212676),(405,1148539962850541620),(407,1148541614467481652),(409,4685941425714831745062),(414,468430991934488649),(420,33249297426088229165522985),(422,76775866388575340004491462),(434,69825498570814),(437,7010334773889903460455),(438,14899929286),(440,558512880086581315),(441,123709488226505),(445,122060220711091),(446,144296673199048180279921125094338419023878),(447,140752589643989),(449,14429905074),(450,572025878663094359),(451,486432745120440361),(452,980486898419940576773024530464),(453,1099002567047127213),(454,4665399905641259066829589560410164),(456,14161526967),(457,68010121093121211618459700),(458,9224371956933029675195),(460,117656804573256),(461,121504558719084),(463,563001636575420442),(464,1008898681212649512),(465,117659891581000),(471,68725986893841),(480,1135030266232471759),(482,138553499295956),(483,8560329705973458854023),(484,8389304380),(485,1153045214095073481),(496,17614360275002762773138871416682561580),(497,311992929939422362203222278210),(498,8302003220352303702178),(500,9445881518896482418832),(509,109958344278113),(513,140202162643134),(514,33249297426088228964261943),(519,135254360121439),(524,9408884439714182652111),(525,8560329705974398378119),(526,135254360342623),(529,140750106149009),(533,9003002019749346033870),(535,136904298897532),(536,21103644581454906052675932435790618668),(539,129757942939812),(542,172881056005563541084852520398541734068228),(544,126455112474729),(545,140204712779959),(546,9076834035888882778259),(547,139100905914530),(551,131400163369054),(552,1153061707440586959),(553,122060220645559),(558,1071984270166769830),(559,76473634987712128990503090),(560,1153061707843035311),(561,1139527815793680436),(571,1148544912062750866),(573,105015642857634),(576,149741855825782718108923087000120150310956),(577,2576128492272046993798201285656620),(582,50583239761993),(584,468430992672546863),(585,4575283464424686731308),(586,1139534415615606868),(587,631421359423751167946242457652),(588,50583239622709),(589,9076798001590748463238),(590,140754602934444),(591,2150098843603716459575852614696964),(592,1153025970359517329),(597,4464607518426269147177),(601,138554371571884),(604,1139528367697362984),(610,13503584176538181550126),(614,123709756711120),(615,8707908162163903733966),(616,131407076245678),(617,1135024759613333554),(622,70126036429850642107138100),(632,1135017062092415026),(641,136352864993385),(647,999917328870719671),(657,118209580269620),(659,172881056776391677436897782095543741497348),(669,103365905580194),(670,15101255815),(672,1135043453592707122),(673,17181909224),(674,262472306053458114634320543810),(677,68725852823612),(679,1819512527668027438),(680,8486470664937690030214),(681,1135042911354323140),(684,102816216842384),(687,74357940935341591244529847),(688,963886880570277940),(690,69519876027733591647248436),(691,1139534415213011140),(693,55313042283374440509923398),(696,1153060607929073883),(698,73752777013227379804979405),(700,1139547059529613432),(702,117111881220230),(704,1148536116574019782),(706,1153061704957182097),(711,954873080286355540),(712,8302030245798761267240),(713,109408386941001),(714,1002851420918817042500185153540),(715,139103321890978),(716,572013783833567273),(717,468427693399597129),(719,1153061708313116862),(720,120960709206217),(722,127008694264018),(723,88859811125191751070040070),(725,140204444647649),(728,139103321890985),(732,609136020865038153480341078068),(733,2804229396311381688324),(734,12752126013),(735,1769950938648330244),(736,139103724544169),(737,1787965337157812228),(738,6174711859),(739,1751958533056086060),(740,1139532216055480416),(741,3318039),(742,1842008532686258180),(743,5172618633494152180603390147264674),(744,633901773675207329297907171490),(746,9298199461775216812137),(747,139104663568468),(748,3350807),(750,102266460979345),(751,69824827498575),(752,3252517),(753,134702926586022),(754,391851654649405462),(755,140754200207543),(757,3252519),(758,855787295776981137),(759,1153061707440677047),(760,3837386676579804274729),(761,1769972931565568044),(762,16980582583),(763,1783483730447679532),(764,14499618272979467206722),(765,1819512527466643500),(766,1842030525603495980),(767,136904768676021),(769,68010121093121211618623560),(770,14794766178158820032578),(772,8560244123286015221929),(774,562979093835259945),(775,1153060608465920213),(776,8032148671855894959514784274792489),(778,3252549),(779,3318085),(780,139103321890992),(782,3252551),(783,468430992672481327),(784,626471413061253009550160543838),(785,14942340130748496445506),(786,26643054691),(787,14610298737421724516418),(788,102266461036706),(789,26374619235),(790,3910993502292410744876),(792,9150683996048519929873),(793,8486403093895547002934),(795,12550840489),(796,1134999473396588649),(797,69826371149886),(798,1135033558257049705),(799,92368775725096),(800,1482886),(801,1135007167360188469),(802,37480722203628425615786028),(808,139647775719550),(809,117657543163990),(811,1135017065582633065),(812,123155101302880),(813,98965845491764),(814,1139548159443697837),(815,1135026966690889852),(819,9372085527155850346583),(825,563017030140862524),(827,53332622876745),(829,549493036716564530),(831,140752589652175),(833,37782953658532082238308398),(835,37782953658532082641051652),(836,302088200514816231442559287346),(837,5030646718633210493919930423828551),(838,68725987065936),(840,68725987065929),(842,572025875844210733),(844,98960878764048),(846,1071984270166646959),(847,69827377856557),(848,127008023060646),(849,1139537157682937943),(850,1139528367697477686),(851,140204713033911),(852,69826370822199),(853,16980582615),(855,1112515566226948150),(856,6198664521646495924264),(860,968384433085546643),(867,9371900821291441750069),(873,1153023770732282001),(880,4612240021110173220910),(884,16510574807),(885,1117012568181407864),(896,67),(897,140752589668557),(901,563003834994483255),(903,16711950519),(904,968378385771675814),(906,486445939729866797),(907,117109263745064),(908,8486403092793753395252),(910,136349240836216),(912,1035926878865449012),(913,9408947493956987895991),(914,544994933439070225),(920,824228557777330270),(941,136903426236500),(946,981897982156013608),(954,572013783632502857),(959,463922444504809545),(960,1139533859148005463),(961,69827377741886),(962,15503646892),(964,69825297276990),(965,140202833838288),(966,463922444504735766),(967,70126220757660545743331415),(968,9003074081740288393269),(970,1153060607929000143),(972,34088551882774),(973,1040434880297844881),(976,119859049816219),(979,1035947774888738918),(980,1148557009576755388),(981,572024227046481959),(982,2109623162728739484342333489594372),(983,141295700902008),(984,16980582569),(985,68723436593188),(986,140204712886453),(987,140202833854684),(988,17114603740),(989,1148557008301686972),(990,17114521810),(991,17114521813),(992,544996034964226096),(994,17114259634),(995,1153060607928934588),(999,135255031472338),(1003,17046528094),(1004,118210989973599),(1006,1008928926910283980),(1007,3173137230899041058820),(1008,8523332621290513662121),(1009,1139528365549494324),(1010,92364614303784),(1011,109956800512052),(1012,136347495596084),(1014,262470492037476332793191841836),(1015,140754200461527),(1017,17181958320),(1018,140200484724914),(1022,1148541612185690274),(1024,120960574963908),(1025,572010484829126688),(1026,135254360244403),(1028,15101255878),(1029,554657587949583221822182842406),(1031,9335052421375286984858),(1032,12751888526),(1033,140200014921894),(1034,17114800372),(1035,140754602959056),(1039,69827377766453),(1040,69827377725500),(1042,16711868585),(1043,1157562007659987028),(1044,32989040255012),(1045,9371954913422083604622),(1047,68723033915428),(1048,127008694263970),(1051,53332622778400),(1053,34088551882790),(1054,9445881522749001547998),(1055,572023680378134576),(1056,2150190453584585897409895756611588),(1057,1148522921024987298),(1058,896324634722041929),(1059,1153061704487477410),(1061,105007051849766),(1062,68725986951200),(1067,1139538264241840292),(1068,134152566751405),(1069,16510279858),(1070,981897982156111924),(1072,8389304373),(1073,69827377856604),(1074,53332622934089),(1077,1099005867595431973),(1079,6510256210),(1080,69822679752751),(1081,140754200477865),(1082,53332488560672),(1084,1148555905367113890),(1085,57181114802246),(1086,53331213467689),(1087,30240126844950),(1089,50583239565348),(1090,1153060609606516898),(1092,103366375415977),(1093,140204712468642),(1095,846773495492722798),(1097,4026982453),(1098,563003285440167968),(1099,468427692459999300),(1100,68726725247061),(1102,68725651431484),(1103,9003056067342383816868),(1104,53332488618001),(1105,109960827248721),(1111,6510272597),(1112,468418345805676589),(1114,9408965512754081022142),(1115,309517956186227380807954571270),(1116,9445881522749001547966),(1119,68725651447868),(1120,68725651243061),(1121,8389042226),(1122,4058752127207096115207),(1123,9371909852130196578344),(1125,6174711827),(1129,14899372174),(1131,68727664451629),(1133,53332622934033),(1135,53332488224785),(1138,123709823836368),(1140,633902378396380561943999946914),(1141,68727664713781),(1142,8389320789),(1143,17181909193),(1146,16980582581),(1148,2535563671855448907461402672087084),(1150,8389304402),(1151,69827176489054),(1152,140754200477909),(1154,77077544288009656045191330),(1157,118210789040275),(1159,9372062950879570657340),(1161,140204511772897),(1164,57181114802244),(1167,38387232159454252388393015),(1168,17114833069),(1170,4058752127206894788649),(1171,572013782222954537),(1172,572014334193483838),(1173,1013432524188377234),(1175,1153060607928934601),(1176,69827377872990),(1178,609136323133165828765366542398),(1179,9076838540034976899143),(1181,2040039),(1182,57179504148497),(1184,1040435979809603759),(1185,1139534412930949282),(1186,31435871762645741338026025),(1188,810740300024455220),(1189,463904850171043881),(1191,1035944471051493460),(1192,1108013067185963143),(1193,69827377815646),(1196,12147802196),(1200,4649056922774018629678),(1201,139103322226908),(1206,1143993478645424169),(1208,4058752127208035786790),(1211,127006345191605),(1214,544992183452041257),(1216,122058542801063),(1217,14899667119),(1218,17114259637),(1220,633902378211985178799935684770),(1221,1134986279256465449),(1222,954842291477291049),(1224,752191854459879465),(1225,69825901322327),(1226,51682885427219),(1227,138551150149807),(1228,122604070346862),(1230,1499302),(1232,69827377872958),(1233,16711950551),(1237,57177759096870),(1238,69825498669118),(1242,122604070322279),(1243,1116994974048518160),(1245,53332018798624),(1247,14429905077),(1249,17114833111),(1250,12818825270),(1253,3837386691973973729321),(1254,1117015317564457080),(1256,1144034165945630846),(1257,1148557009710989502),(1258,9335169517714511872120),(1259,140754602655920),(1260,120960574963913),(1261,7181500496),(1264,4649056922774018572332),(1266,8389484636),(1267,69827176153135),(1268,14430101702),(1269,8389361723),(1270,9408965508355497582782),(1271,69827176046639),(1273,1148557009576886460),(1278,3837386691975651647561),(1282,807168341448901064183173947398),(1285,109962438058089),(1286,130857387614409),(1288,1148555360644874430),(1292,14429184071),(1293,69826370846779),(1294,127008492937417),(1295,68725651497020),(1296,981902380337037398),(1297,122060220809399),(1298,68725584339012),(1299,1117010918779699320),(1302,1108007568553853075),(1303,122408425186410819356295234),(1304,119688342092277903713206338),(1305,1004420928631717972),(1306,906210193905181372407999758382),(1307,9076870068535266394151),(1309,9297978721614351212598),(1312,609136625549358428175966994566),(1313,122602056712224),(1314,8389058613),(1315,118211661283462),(1318,12027664488512367419431),(1319,463904850171019311),(1323,1107986125593895081),(1324,69823399128548118870745222),(1325,140754468741339),(1326,140752589545673),(1330,4027015221),(1331,119859452272786),(1335,1148557009711120574),(1336,16980582646),(1337,14429905031),(1338,2089209),(1339,486445940870610961),(1340,122602056810576),(1341,16712122569),(1342,1121522765482492051),(1344,116011228913830),(1346,135805256892580),(1347,30240126869509),(1350,1099008067021627556),(1352,486445940870815792),(1357,10810269458237556883522),(1359,1459209714809741316),(1360,15053034108739421585474),(1361,69827377668149),(1362,6376087637),(1363,140750106230946),(1364,69825297080375),(1365,12684009522),(1366,136904298971356),(1367,463901001544704022),(1368,17114259622),(1369,495453138514739217),(1370,123709823770825),(1371,127008023060627),(1372,549493036112338997),(1373,135254091743415),(1374,1013431976714674377),(1376,69827377815614),(1377,572016533283668015),(1381,123709958094929),(1382,1148557008704086178),(1384,9076870068535266394247),(1385,126457259958377),(1386,140752589545662),(1389,696387),(1390,138554371571901),(1392,1153061708313141438),(1394,6644531285),(1395,12012978229),(1396,17181909161),(1397,135254360342735),(1398,1153060607593390268),(1401,16712007905),(1402,21103644531929143198848045331077283846),(1403,1153061706366836926),(1404,123709957996637),(1406,136904097587413),(1407,135254830178519),(1408,628947897455209185317398036615),(1409,127008492937378),(1410,3557138473),(1412,1153058405079384104),(1413,1139538264241610925),(1414,139654017433777),(1417,14228553863),(1418,2576128490155799620174094440783916),(1419,9445872510600199241890),(1421,963883583378350223),(1422,252559716987521837668862312452),(1425,66527366406229),(1427,563003286044188745),(1428,968348145443381358),(1429,572025879535558743),(1430,140754468282530),(1431,495453137709432877),(1432,47832447107091),(1435,121502545199184),(1436,6510329873),(1437,140204712648866),(1438,12752224305),(1440,140204511650017),(1441,130857387352233),(1444,15235268791),(1445,57179973738535),(1446,69825297277007),(1447,307042379040141845761037533250),(1448,14899929223),(1449,69826371084375),(1450,2576128491667288936085707345477676),(1454,1144041311227461801),(1456,139103321792674),(1458,495453140125556784),(1459,1008926177124515936),(1462,122060220588179),(1463,77380661434355422500454590),(1464,9445881522749001294014),(1465,8191322755910046335110),(1466,572024230133956687),(1469,130307229204685),(1471,16711868617),(1472,38085074311360362366484524),(1473,68725986992210),(1475,73753182904654543158083784),(1476,117661570236615),(1477,131404391702703),(1478,51683154124870),(1479,68726725247027),(1483,1035926878462746676),(1484,572010485164728393),(1485,140204712902839),(1486,32038969460250520578236422),(1487,12684025909),(1488,131407076245671),(1489,1116992771199565877),(1491,140750239473714),(1492,140750239490101),(1495,1035941177416278159),(1498,68726725238869),(1499,1148522370866495654),(1501,1035941177416278183),(1504,69827377856572),(1508,572024229798355023),(1509,468427692728459296),(1511,549493036112338963),(1512,468408999084417065),(1515,68726725271643),(1516,20771378196846996932004104412875571244),(1517,279253417023889449),(1518,9445881522748867059900),(1519,2150158270771006118243477641109550),(1521,495453138984509485),(1522,60480119504941),(1523,554003234286264358),(1527,563017031013433421),(1528,468426593351049284),(1530,468414496575381521),(1532,9445746396616359321797),(1533,77380661434359820144066734),(1536,572016533216559145),(1537,4026966035),(1539,37480722203630075017445420),(1540,860244157368016937),(1541,495449290224042025),(1544,9335047913926496157736),(1546,9408979022453518598306),(1548,16510279843),(1551,122059683774609),(1554,1139534964834541732),(1555,9335169515514951745656),(1557,1153061709319946447),(1559,544996035299770441),(1561,495453138783379504),(1562,119861063303365),(1564,57179504164881),(1565,51683154124822),(1566,69825095983126),(1567,571987392802971689),(1568,123159597596768),(1571,126457260343401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254c36c8537081d 0x1b9404b86e70aca 0x1b7403886d5007a 0x13444c44071838e) (w 0x8ec1f889970262 0x8542d7832b046e 0x2fc0e386810a62 0x15aa04bc0710db6)) (q (w 0x1c6404b86e70e42 0x1b9436e82f50db2 0x2e5c03886db017e 0x2a618e86e3038e) (w 0x1c436d8a730b71 0x2e5c05485610a6e 0x2a618e86e3038e 0x21740b083230f15))) (q (q (w 0x4ee2d7813b07e2 0xb8642e81611579 0x1b7439081df1581 0x71c5cb80bf0dca) (w 0x1b6c29b831d0dc6 0x1b9a0efc3cd00e2 0x15840ef8097812e 0x1b8c0e38b970696)) (q (w 0x254c04b41df863a 0x2fc37286dd03be 0x25e03886db038e 0x276405441df8a46) (w 0x16a195c0970dae 0x125c02dc6e70916 0x71c5cb8a5709a2 0x1b64054831d0dc6)))) (q (q (q (w 0x584195850d03be 0x25c36b80710db6 0x4ec1b586e68673 0xb7425184b1043a) (w 0x2fc37286dd0d02 0x13dc18e86e3038e 0x217412e83230a12 0x1b6c0b0832b0682)) (q (w 0x2a404b86d700e2 0x87427f8338843b 0x1c436d81610656 0x254a10ec0970dae) (w 0x4ec20f86e7079a 0x2fc37281c70dba 0xc7c15b80970dae 0x1c436d80a9043a))) (q (q (w 0x1b6c09d805a8657 0x1b5c05481c700e2 0xadc0ef86d9012e 0x27bc5e8405b843a) (w 0x2fbc25389eb0fda 0x1c845a98ac110c6 0xcac37383970a92 0xb7c02d86b30276)) (q (w 0x77c36c821d056e 0x2e5c05480970dae 0x1c436d80bf0dca 0x71c36e86d10dbe) (w 0x1ca02dc31d0dc6 0x149a038c4ed066e 0x98412982570192 0x1b3c36886df06a6))))) (q (q (q (q (w 0xe9c07d841100b6 0x1acc4a486d7062a 0x25e36d831d0dc6 0x24c41028bef0905) (w 0xe942a48863094e 0xc9437289a10d52 0x1b7c04b86d5007a 0x158436b86cf0da2)) (q (w 0x1b8c02d86db1292 0x31407a4097863a 0x15a409589e102d2 0x16c36786df0ada) (w 0x1b5401e86e5074a 0x4ee272834e8153 0x30c06586a10db9 0x6ca0e3c05b0d9e))) (q (q (w 0x4ec05481df8b8a 0x1b8c02d89490d9e 0xf437283a5063a 0x2a635986d5038e) (w 0xc541d28aa50821 0x1b4436f83e28277 0xb9c14b41c78822 0x1044002813b038e)) (q (w 0xe1a09dc315074a 0x46409d41c7894e 0x1b9c05489c30dca 0x1b5c4a48561012e) (w 0x25e18e86e30db6 0x193414b826d0989 0x1a341e983cf0c46 0x1b7c27084d9028a)))) (q (q (q (w 0x6e2054c3150da2 0x5a40628b65029e 0x91c1af870b0d06 0x1a441e7829706b2) (w 0x1b3c36880a90b36 0x2a618a805b0d66 0xaa416782550b29 0x5a42fb80850bf6)) (q (w 0x15a42b784e10a9a 0x2a41d484a5082e 0x1b4436f8315038e 0x1b6402d86b30d9e) (w 0x11f409c408585ea 0x11f421684dc8153 0x25c04281d28273 0x4e42b240858db6))) (q (q (w 0x2c5209cc2f50db2 0x1b5418a84bd038e 0xe143c1830f0272 0x152436c83d51656) (w 0x1b4436f808505ea 0x16c35986db0d9e 0x118c3714085812e 0x25240424139863a)) (q (w 0x1b8c04b81390dca 0x25e01c8085863a 0x8143f68081073d 0x24c43c1841105ca) (w 0x1b7c209830f1552 0xe94431812b0da2 0x16c36785490ce6 0x1b7c1168b148103)))))) (q (q (q (q (q (w 0xe94431812b0da2 0x16c36785490ce6 0x20604083d707a2 0x10b423f8a370399) (w 0x1c8425f86830a66 0x15b443189a1096a 0x3ec04286d10a92 0x1b6c4d680970daa)) (q (w 0x10ca09cc05b0d9e 0x14cc2168459108a 0x28a09dc4b50e42 0x2d3c051c58d09ca) (w 0x1b5c36885190276 0xc5437289ad05ea 0x1c84051838c8277 0x2140cf813b08fe))) (q (q (w 0x1b5417a80fb0dae 0x1b6c18e86e3012e 0x117a051c4a30272 0x30c42e81b30302) (w 0x116422d84ad050e 0x10b423f85190276 0x30bc25a87210a66 0x1b94051819f062a)) (q (w 0x21402d86cf0272 0x1b8c04b86d501f6 0x2462051c6db063a 0x494249813984a6) (w 0x10442c48b65185e 0x1b5418e86e3062a 0x1b3c1028203012e 0x11cc36d808100b6)))) (q (q (q (w 0x1b5c04b86d50146 0xe9c18e86e305ea 0x20636d82f50dae 0x1a0c58a87151781) (w 0x80c10282f1061e 0x67c18a8783070a 0xf5436a86d10dbe 0x1b8c02d86cf0a92)) (q (w 0x1b8c3f186e5063a 0x25c04086d9063a 0xf4c20840818db6 0x1b941d686db061a) (w 0xc7437183570fc6 0x81c37240a38db6 0xc7437183570fc6 0x10441af82968277))) (q (q (w 0x1b8c36a819f062a 0x4ec36d8039063a 0x4ec4504145810a 0x6ea0dcc6db062a) (w 0x1b8402b8b4b0286 0x15b42b784e70a8e 0x46c36e81e10a5a 0x86c0dc8663067a)) (q (w 0x1a0418a8473028a 0x1b9c02d86cf0da2 0xd5c3f186e50102 0x28c36d831d0dc6) (w 0x1b52051c0850276 0x1b92051c0a3012e 0x1b9c36d89c3164e 0x1b6417a86d70102))))) (q (q (q (q (w 0x46e04b86d50146 0x1b6c18a831b0d31 0x2e5c55b84768277 0x21418e86e3033e) (w 0x28c36c80810dce 0xe9c09d8416828b 0x1b6417a86d70db6 0x86c201413b8146)) (q (w 0x196c1338a2c8373 0x25c36a802f052e 0x1b9c2978085028a 0x28c36c83cd0102) (w 0x1b6c08d813b081a 0x5ac042c7b90103 0x2142288160812f 0x44c36b80970b5e))) (q (q (w 0xc7437180810db2 0x204373832f0dce 0x25e4048080810b 0xc7437186e50fc6) (w 0x137c09280488147 0xc940cf404989b2 0x46e042831d0dc6 0xc8c12e87e10151)) (q (w 0xb4331413b8102 0x1acc05486d50c62 0x44c36b851f005e 0x1b5c12f831d0dc6) (w 0x1b6418e86e30226 0x4ec2ea40a9812e 0x44c36b80a9033e 0xc7437180970db2)))) (q (q (q (w 0x1a7a04bc0a30ac6 0xbd436c8b55094e 0x2a636886df0dae 0x814101854917de) (w 0x1c845cb89311342 0x1b8c02d86cf010a 0x25c5cb820b063a 0x28c18e86e30102)) (q (w 0x9fc08682e0812f 0x1a22051c081012e 0x1794124835b0312 0xf6405186d504ea) (w 0x1b4436f86d90ac2 0x152421f809704ce 0x16c36784bd097e 0x28e0428783079a))) (q (q (w 0x1b4436f8aa50a89 0x1e0c25e8081080e 0xbd436b827506ae 0x4ee04b8267010a) (w 0xc1c26a839b083d 0xa0409d86d4828b 0xd3a051c0970146 0x129c34188f9066a)) (q (w 0x12f425f86d10dbe 0x514270413b810a 0x2f045da87ed0242 0xd2c2b083ef0276) (w 0x12f425f86d10dbe 0x99c04282750102 0x2e3436c413b812e 0x4ec36b824905ea))))))) (q (q (q (q (q (q (w 0x99c36886df04ea 0x21425e84bf012e 0xd8419889d88277 0x9fc36c856102c2) (w 0x20409d86d50502 0x1624101809704ce 0x21402d86cf0146 0xe4c1a1865a8147)) (q (w 0x1b6408986d7021a 0x46c086c27f050a 0xc7437180a3033e 0x432051c0970102) (w 0xc74371819f0502 0x24c2086c0970102 0x202054c0850152 0x2a41a58561057e))) (q (q (w 0x2fbc4d08203040a 0x16c367810d0a92 0x1f8a051c0a3010a 0x20418e86e302b6) (w 0xf92051c0a30dca 0xbcc0408681051e 0x101436c84ab0d66 0x99c22484e30b1a)) (q (w 0x2e5c36e8721012e 0xc7437180850146 0xa0a054c05b0d9e 0xc8c14d8553026a) (w 0x2a436a803d053a 0x138c2c684050db2 0x16c36786810892 0x1b7404b82670102)))) (q (q (q (w 0x28c5cb80850e42 0x1b5a01ec31d0dc6 0x101436c82f515ca 0x99c22484e30b1a) (w 0x2e5c36e8721012e 0x1b3c18e86e30146 0xf457c808500b6 0x138c04088ff079a)) (q (w 0x1c8404b82670892 0x1b8c0518b970dba 0x2eba01ec085063a 0xb9458a405b85fe) (w 0x224c3c4858b03d2 0xd4c27283350586 0x2061d3841110de 0x19b4042c02d0495))) (q (q (w 0x1d241d384130132 0x7e42d98236812f 0x12f418b83988147 0x2a600c87390e9a) (w 0x93c33683190745 0x19432980a909be 0x223a086c06902ce 0xec42b680a903c2)) (q (w 0x194c08685490e72 0x2f2054c06900ca 0x119c35f874b01c2 0x2a434b846508ea) (w 0x5fa054c0650ca6 0x8dc0fe8155049e 0x7e42da86190b62 0x2a603280a9014e))))) (q (q (q (q (w 0xf205ec2b30079 0xef4510410d8c6e 0x7e401e411b876a 0x4ee5e58388826b) (w 0x516296855b0b39 0x163417689e70fd9 0x2d3458a41618f06 0xaf401e416b8f12)) (q (w 0x626033808882ff 0x67e3a981650e89 0x33c0a8c87102a1 0x33e10281490986) (w 0x2adc0ddc0310111 0x14bc1fb8afe838f 0x7e603281ba83a7 0x222103c1970111))) (q (q (w 0x82e01880390d72 0x23210ec4410009 0x2f02116c0910606 0x218439c424783da) (w 0x1d5408987468493 0x97601181bc849f 0x97e3a581130e79 0xf213fc4a3048d)) (q (w 0x26fc01e428590c2 0xa0e14183748537 0x1d2214ec6a30e95 0x18b43c142a98f02) (w 0xaf643086ee8567 0x512026c04d0ebd 0x85413d42bf87ce 0xabe157875484f7)))) (q (q (q (w 0xd9a167c3cf1875 0x2f62037c06f04de 0x2bcc3a442e191ae 0xbce016808885cb) (w 0x23217ac17109bd 0x19453380890042 0xcfc0af81888607 0x161442184a0861b)) (q (w 0xc5e0b880f6861f 0x36008800d0111 0xc7626383fd1079 0xc961db83bf0019) (w 0x32195c495084d 0xf9c00643238646 0xcbe2138421064e 0xce604188ed02c9))) (q (q (w 0x101c04188ed0099 0xd141fc8394867b 0xc84056803a8683 0x2b621084250b22) (w 0x2b21a1c5910855 0xdfc27f834307e6 0xcf435e85151202 0x1afa056c28f0b6e)) (q (w 0x16dc58480ad1346 0xcf64f784de815b 0x19021acc9c30d95 0x1b0404c8661005a) (w 0x126a142c285015a 0x24ec016803514fa 0x104c1e688c70a52 0x2b436083a50cfa)))))) (q (q (q (q (q (w 0x19821adca75050a 0xe94142835b11be 0x2052142c0ad0d82 0xd6e14286bd0a2a) (w 0x1c5a1afc0690079 0x2643308361805a 0xa1435e80ad0d82 0xf3457e88c686d7)) (q (w 0xdac36083ad0826 0xa1435e80ad06b6 0xa1435586ca850b 0x9ae135826086b7) (w 0x2b436080931611 0x1afc49d86c30b66 0x2b614286cb06b6 0x144405688150d99))) (q (q (w 0x20f2056c2850d96 0x14bc1fe858105fa 0xd541fb8c34850b 0xcfc1428c11027a) (w 0xc28d86bf0a5e 0x2b4364867d0b52 0xd2c52287e4827b 0x4f6366813d0d96)) (q (w 0x2d440dc8b030519 0x19f420081f906da 0xce435f8861007a 0x1af419c86bf06b2) (w 0x198209ec6cd027a 0x104446d8315026e 0xc25c4137875a 0x2b436489c30d7e)))) (q (q (q (w 0x1f140f68ae68373 0x6e44c286cb007a 0x4f6366813d0d6a 0x1ad20dcc27d13d1) (w 0xc438b427d94e6 0x1741808a1c850b 0x2b43648441141a 0x18fa1acc13d0b06)) (q (w 0xc0433e8283068e 0x116420d82ad056e 0x14dc09e8583069a 0x9f2141c42d0502) (w 0x18ea13ec71700ea 0x25425b84490402 0x14cc133805b0d86 0x282c1e6836f06da))) (q (q (w 0xab605686c9027a 0x1044034827d0079 0x1aec18a82ad106e 0x1afa13ec33f050a) (w 0x1ac2156c6bd000a 0x28401e42b7800a 0xcf625f833c8143 0xd363b880030e7d)) (q (w 0xd5c15485970ccd 0x12d406b8c0a86b7 0x1a4c56685a91172 0x1a4c59d436b8a5a) (w 0x1254576800c870b 0x2dc41b582a9057e 0x16a4566852d070a 0x14001869306ae))))) (q (q (q (q (w 0xafc349835a857f 0x5aa1adc0050006 0x246412a811102de 0x29417486110b86) (w 0xd341b18367059e 0x1bc002856306e2 0x1be1ea8aa9132a 0x3cc3f681b11359)) (q (w 0x44400b816902de 0xdc41a6891904aa 0xf5455480050ac6 0xe74308416b85e2) (w 0xbc45cc816b003e 0x142b18371069a 0xd6c03783d51552 0x1400182bf0e8e))) (q (q (w 0x160c4a1866680df 0x222c3a3416b8d26 0x1a4c1ab82a902d6 0x1a4c445416b8006) (w 0x158c03782b70006 0x1d441b41b1800a 0x5ac1ea803d1732 0x1d1c2b1806f056e)) (q (w 0x170400280030362 0x1be2b1806f056e 0x1822094c129107d 0xc4414c416b88fe) (w 0x7b401e41b18156 0x152c3a9806980d2 0x258a12ac3d90ea6 0x9561e682550776)))) (q (q (q (w 0x5ee02985af02f5 0xf20d4c1a90079 0x7dc01e41f383e6 0xade290803c83ef) (w 0xf2032c0650079 0x147401e42bf8a2e 0x63e0c7803c859f 0x1820ffc19d03fd)) (q (w 0xae401e4061833a 0xba64c2803c8573 0xf20fec1fd0079 0x1ed401e41c5838a) (w 0xd8e4ac803c86b7 0x2c4a0c8c1910079 0x25dc01e436b833a 0xe1e444803c870b))) (q (q (w 0xf21c4c7fd0079 0x23d401e438d908e 0xe56304803c8727 0xf21ccc5ff0079) (w 0x165c01e439b88f6 0x6760ce82dc873f 0xf2053c0a70079 0x2a401e41f983f2)) (q (w 0x25e04b803c8153 0xf2125c24b0079 0x28c01e4085810a 0xb76181803c8147) (w 0xf2181c30f0079 0x5ac01e430f90b2 0x1d0c49d873c807b 0xe8e057882e82d7)))))))) (q (q (q (q (q (q (q (w 0xea62198437056e 0x46a18bc475062d 0x2b521dfc5b514ba 0x17642da80710402) (w 0xd3c12983350556 0xefc394870906a6 0x1a941cb811b05be 0x46e05f87390e9a)) (q (w 0x16d41678135162d 0x1a5c28c8b1685bf 0xb7c5cf811b0b6a 0x2fc35286970236) (w 0xe24054824e8237 0x2a940b042df8d2e 0xefe0c184d28713 0xb7e378811b05be))) (q (q (w 0x18a21e7c2ed0a89 0xec40cf410d821a 0xa5a1e9c7390236 0x96421882c9046a) (w 0x5340598353069e 0x80c2e386130152 0x1bc4384874d040a 0x11d42a4856d0256)) (q (w 0x218c25282df0d7e 0x46c0cf873907a6 0x1c243a683888153 0x8d63c1812b0a92) (w 0x2a9445b81110d0d 0x8d40e680c906a6 0x16343c184d7097a 0x218c23a84a50152)))) (q (q (q (w 0x1c242a483d30ada 0x1ce4378811b033e 0x67a054c2df0d7e 0xd3a064c11b13d6) (w 0x17ec2e5873900e2 0x1bc416f86bf018a 0x77c064812b0e9a 0x1d2a038c7390de2)) (q (w 0x151c0d980cb1682 0x67c0388569171e 0xb7c35f86f10236 0x67c1d880a9049e) (w 0x1ce2038c7390236 0x1c408d819f0792 0x93c2d7823680e3 0x1c603882010152))) (q (q (w 0x67c03881e10791 0x67a038c7390236 0x1ce408d80a990c2 0x30c3458436818b) (w 0x128c26f829709ea 0x18c407a8251015e 0x24f418b87250632 0x11cc147853902e2)) (q (w 0x2dd417040c981da 0x26420efc549176a 0x11040d486bf02ce 0xadc1c38233037a) (w 0x63c34b839b02fe 0x254c1e68983017a 0x93c10983850e96 0x46c0cf869705d2))))) (q (q (q (q (w 0x2bd2038c071018a 0x4cc25940c58406 0x2a1421a82d915ba 0x207c3a4413389fa) (w 0x8542d78242831f 0x8c2be423587e2 0x1a5c0388023837a 0x1c2434182468487)) (q (w 0x2992123c4bf097a 0x1d4c123825983ca 0x12dc3a5817f017e 0x2aec1aa42478e92) (w 0x1e0c1008243186a 0x66c123837704aa 0x1524038851f02fe 0x1d2c29a80bf0ea6))) (q (q (w 0x2f7a0cdc749096e 0x136c5eb81cb13de 0x24c44d08bc116ea 0x194a121c54917de) (w 0xf3404a80670042 0x66c4d089310402 0x1d2403880bf0ea6 0xcbc02883e88337)) (q (w 0x17bc098800d0772 0x16bc11a82370476 0x1d52028c531042a 0x1d2403880510336) (w 0x1c3c3a840518d2e 0x1bc2028c74900a2 0xd7c20380511126 0x19fc006413180e2)))) (q (q (q (w 0x1d2a0cdc5b50f8e 0xc8a11ac16b0106 0x7b44604247863e 0xecc1b9801084ab) (w 0xad2008c5a10772 0x3c00683eb16a2 0x442d083b90766 0x9b42f881b28023)) (q (w 0xad6065846f0e4e 0x296c52e82470655 0x11d401c86bc85bf 0xb860b5858f02d6) (w 0xb8403782df0e4d 0x16d40b5873d0e72 0xc5e58a89a085c3 0x1a9218fcb610f01))) (q (q (w 0xd5c3c08003017e 0x1d7c02787528647 0xa845fc404f8e8a 0x1bc42b383bb0b6a) (w 0x1882195c0bf0dde 0x2d9c1e6835505b2 0x2bac374836f0b92 0x146c19f8537088e)) (q (w 0x1d2439d86f30d36 0x301a027c04f0656 0x2d4c26d84df0bbe 0x18f216cc04f06e2) (w 0x1bf416c863916ba 0x13e2c1804f0646 0x67a0b2c08302c9 0x1bf429b83910f9e)))))) (q (q (q (q (q (w 0xb661a5819f0ebe 0xc8e1a5815b0235 0xc8c360847501e9 0x5e4119432382ca) (w 0x1bcc2238537025e 0x32195c69b0e92 0xcbe1e5892f0ae2 0xcbc37681871565)) (q (w 0x111c11c817d0cca 0x2fc2da868507de 0xd2c191832b0236 0x53c02782d902ca) (w 0x40c1028143028e 0xf72027c201027e 0x1f7a081c5f90c6a 0x13b419b81b705ee))) (q (q (w 0x6de2d4827a8237 0xfb402982d30f6d 0xd4c165843080a7 0x59c07a427b869e) (w 0x15242c682010476 0x32c17284650b6e 0x1afc20380510de2 0xb4e49d874b096e)) (q (w 0x108c03d81fb0da5 0xe4c1b586530076 0x14041698753085e 0x2054477853f0eaa) (w 0x1d4428986970b6e 0x1ec24482e480f7 0x2cb203dc751080e 0xb4e3a886970b66)))) (q (q (q (w 0x228c39c80991129 0xa8c01980670cda 0x1d2416987530072 0xeb43a442a380f6) (w 0x156408e42d380f6 0x21411e81fd02aa 0x1a5c2d980a3026a 0x237a051c7510546)) (q (w 0x264051875305a6 0x1ec3a480850cda 0x55604c88de8147 0x1d54051807b031d) (w 0x1d4439c8515102a 0x234307807e831f 0x111c0fa815700ce 0x252c100823b046e))) (q (q (w 0x16cc2fa85430de2 0x1a5c39c818f0ea6 0xa8c35f893b0e96 0x302a0c7c0a30ea2) (w 0x134c2d9823b02ce 0x7f649d874b096e 0x16cc09983a30ea5 0x1ca4477848714f6)) (q (w 0x60c03d874903fa 0xa8c35f80a30a26 0x13a408d41338ea2 0x1d542d68ba68237) (w 0x1d4405181830266 0xa8c35f80a31812 0x4ce3a8893b0e96 0x14ac2d98153037d))))) (q (q (q (q (w 0x8c426941538ea2 0x84c0a9875303da 0x28c0c781330de2 0x78444980bc8147) (w 0x53c41d41338d2e 0xefc0c8414b8296 0x86c09982330c52 0x4ce3aa86971116)) (q (w 0xd7c1d688bf0e71 0x16bc0f0874903fe 0x4540ba823b0466 0x222c3a981330216) (w 0x4563aa821b0d2e 0x426084860b0411 0x11d40b4814b09bd 0x1d4c2d48ba88267))) (q (q (w 0x54e3aa821b148a 0x78409a86730ea5 0x2ac45b8244831f 0x17c0888899117e) (w 0x8cc2d481670ea6 0x139419b818f046e 0x1d241d3886f06a6 0x6439c8071012e)) (q (w 0x1c243a6824b06be 0x1d540a984750436 0x25e08a86bf0146 0x1c439c80450e91) (w 0x21433680a306be 0x2160658332808b 0x952055c1ed0df9 0x4563a98111875a)))) (q (q (q (w 0x1d820a9c0670375 0x207c3bd418f9042 0x6ee401877a8323 0x2920dfc81f0ef1) (w 0x2b436440a587aa 0x7fe0b286b083fb 0x1c5a104c6830485 0x8a118c3ef16a2)) (q (w 0x2f0416686b50426 0x1b1409e80691042 0x1afc0ff86b70cfa 0xd8419640238462) (w 0x200211ec2850046 0x8f416880230b22 0xd7c0348790848b 0xb4411886bf03fe))) (q (q (w 0x142427b823d05aa 0x9fc0ce4069848a 0x98c1a1850906be 0x8c2c882b10a3e) (w 0x1a411886bf03fe 0x1a4266419d827a 0x8e011819d001a 0x4f41ea813703fd)) (q (w 0x2a32034c0230d82 0x4de05784a30a3e 0x1b020cecb750fd9 0x1a435f802304fa) (w 0x56c1d0402383fa 0x1af447f84e500d3 0x59436586bf0046 0x7fe01186bd12a6))))))) (q (q (q (q (q (q (w 0x4f2118c5050f9d 0x23e450f41ff83fe 0x35c270423d8fda 0x1af4430817e81af) (w 0x20c436042458046 0x140c156867d164e 0x24ec01186bd0d76 0x1b02125c1ff0d86)) (q (w 0x140c156815b0cee 0x24ec01186bd0d76 0x92c36581ff0d86 0xa0c5808a408497) (w 0x12e429982558502 0x160c011847d085a 0x113c506427d827a 0x9f613e86cb027a))) (q (q (w 0x9f413fc1130d7d 0x8c35e893b0d92 0x7fc361824b04fb 0x244858a4083ff) (w 0x254431f40098a66 0x14cc23e842d0012 0x140c44b40098502 0x2602125c43304a2)) (q (w 0x10b422d802b042e 0x123458a402b848a 0x1ad401584b51342 0x218c339812b048a) (w 0x4f42a483d107ae 0x1adc36286cb074a 0x1aec29981ff079a 0xae01186bd0012)))) (q (q (q (w 0x2d3c25182c1170d 0xf5c2818315185e 0x7fc35b813d07a2 0x158c01186c90d76) (w 0xc5461742178a32 0x10b425a8216848b 0x85e015893b0012 0x116413385190495)) (q (w 0x14cc0158217085a 0x92e49d80090d76 0x162434e81b30d69 0xd041228181023a) (w 0x12b43b2845f0aae 0x4f412584a3095e 0x116422d82870186 0x19f40158519042e))) (q (q (w 0x1aec299842d03fe 0xae49d86c90012 0x9d41218bb5079d 0x1adc362815b0d96) (w 0x128c360835703fe 0x1af400486bb0a06 0x8a210bc93b0046 0xf3410b86cd0462)) (q (w 0x3a4360853303fe 0x90c25f81de81d3 0x157c3b241df84ea 0x19f425784ad023a) (w 0x136210bc533085a 0x77c08182ed0616 0x85c3658bb50232 0x140c074817f0d3a))))) (q (q (q (q (w 0xd5c0ff86b70d8a 0x1af449d80090d76 0x116c568802b0046 0x10b422c828704ce) (w 0xa52015c4a30a66 0x99c49d86bb0a06 0xac219825108b2 0xae299842d0012)) (q (w 0xadc28c88610d95 0xae01186bd0056 0xdb40ec828916e5 0x240ff83cd0cfa) (w 0x1154145402b8056 0x14cc1e68213037a 0x23f2074c02b03fe 0x40e01186bd09da))) (q (q (w 0x17a4315867b0bf1 0x6cc0da801b01aa 0x279c176810301ab 0x1b1408c85491342) (w 0x1aec21f81ff0d6e 0x4f401186bd0012 0x1a2081c0e90d6a 0x1b2c01186bd09da)) (q (w 0xdf413040698206 0x5fe18a83d71696 0x5fc0ecc15b0d81 0x10fc0ff86b70d8a) (w 0x6d400d81030d96 0x1ad409e80690366 0x1aec015846501d2 0x1a601186bd0012)))) (q (q (q (w 0x189455c83310f9d 0x56c36586950bee 0x5ca081c6b50d8a 0x1a0c13382211872) (w 0x129c198833506ea 0x60452381dc82ff 0x19f400c817f09de 0x160c01186bd085a)) (q (w 0x40c15b83cd0122 0x2435d82010b0e 0x18942f986010a66 0x1adc12184a70bee) (w 0x1b2c0ff858908ca 0x80c10286c50056 0x4f407486b500d2 0x289458a417f887e))) (q (q (w 0xcdc5e741dd97e2 0x5fc0ee82570b86 0x90c25385f70c4a 0x1adc36286cb0232) (w 0x1aec0158465087e 0x162401186bd0012 0x80c10281ff0b0e 0x4f407486b500d2)) (q (w 0x8e40ab85d08233 0xadc08c85b5026a 0xf3433e80950206 0x161c1008533087e) (w 0x1a4101820503fe 0x40e07486b5027a 0x1a0c5a782530531 0xf441eb8119848a)))))) (q (q (q (q (q (w 0x80c08186c1062a 0x1ad40348589040a 0xac232813d01d2 0x24ec36480090d76) (w 0x7fc01186bd0d6e 0x1adc08c86c88013 0xc5436184b708d2 0xf5c05680230d7a)) (q (w 0x4942f9402b87a2 0xc4431a84df09b2 0x1adc362854507be 0x1a625b846906ae) (w 0x3a60ff83cd1595 0x49424985bd0479 0x3a426f84d902ce 0xa9c1c0858d0402))) (q (q (w 0x11a435b86c500d2 0x7fc01586c1096e 0x8c35e80090d86 0x128c1d484928057) (w 0x13ac21484d9024a 0x27f4185805f04a2 0x123c01582a517e2 0x12dc234828f03fe)) (q (w 0xae05680090d86 0x72c0e781a10535 0x12dc3548a1b0d6a 0x2d2c5f340698d86) (w 0x11a418a8103867a 0x40a08cc6c3096e 0x11a40748103896e 0xac08c86c10d86)))) (q (q (q (w 0x1af2015c00900d2 0x1ad2034c0230762 0x80410280e988a6 0xc1c59e84de8233) (w 0x28bc360820111ca 0x2b040e581190bf6 0x1adc36284b717de 0x15b409581e1079a)) (q (w 0x7fc03488630a92 0x2f9a034c0090d86 0x1634494861b149a 0x2f9a08cca1b0be6) (w 0x7620a0c9ef0282 0x17cc30081730636 0xb8c0a081190396 0x1b1441f84d90242))) (q (q (w 0x55e25b86cb06ae 0x124c30d8aa1047d 0x3a20bfc5f30bfa 0x239436040e98d52) (w 0x5cc183831b039f 0x5fc300883f09b2 0xf3435b80e90be6 0x1af425b81190402)) (q (w 0x5ce36283570046 0x124c2c6820101d1 0xb8c22484d909c6 0xf340b982a505ce) (w 0x2f8c02f40e9896e 0x2b9405c417385c6 0x73c0bfc4b70812 0x12a409287c1060e))))) (q (q (q (q (w 0x5cc1ab86b70d8a 0x49601186bd096e 0x2394360831302fd 0x5cc09284d9060e) (w 0x1af41ab86b70d8a 0x1632092c4b70046 0x19140bf8381009e 0x504171883f058e)) (q (w 0x12dc09280e90206 0x1af41ab86b70d8a 0x2436181ff0046 0x2422080690056) (w 0x14a420e81fe8013 0x932004c0090d92 0x1aec00483470fb2 0x4f40ff867d0056))) (q (q (w 0x7f401186bd04fe 0xae24883e08013 0x140c01585a50d85 0x13a419a825302c2) (w 0x79c47e83530662 0x4f42a4856d03de 0x241cb86b70d8a 0x1b2435d81130d7e)) (q (w 0xae01186bd015a 0x1af4089815b0d7d 0x1b2401586cb0046 0x94c54d402b815a) (w 0x13e00b80b7066a 0x6e41d801b0f31 0xac00485630789 0x160c09e40698046)))) (q (q (q (w 0xd4c07d804e816f 0x220c24c812710de 0x241cb86b70d8a 0x1af435d802b0d82) (w 0x13e05b86cd0046 0x72c0e680d101a9 0xa6c0f886b5020e 0x59435f86b70d8a)) (q (w 0x2a42068c0230d7a 0x48409580d58a06 0x984027806901a2 0x181430384e509da) (w 0x21bc19a835304a6 0x241cb80fb0d8a 0x8c35e802b0d82 0x1adc35d80b70d9a))) (q (q (w 0x4b409180d481a3 0x1aec08280790116 0x10c414d86b480f3 0x18142ed80d100f2) (w 0xd4c19b833504a6 0x1afc35b86c510de 0x3ec027806902ca 0xac3608009072e)) (q (w 0x1af405b86cd0d76 0x102015c0ad0046 0x21bc25b84e5136a 0xd6401186bd027a) (w 0x11f412a40418056 0x4f42c1802b085a 0x13c02086c2809f 0xf5c13d81568083))))))))) (q (q (q (q (q (q (q (q (w 0x7e4449808103d2 0x14cc29b86c30d6a 0x1adc36285630082 0x4f41478009072e) (w 0x8c35e80ad0d92 0x10601586bf06b2 0x2f2405c84e91705 0x129450686c3096e)) (q (w 0xf042a4886300ba 0x1afc1ac80410d96 0x241cb86b70d8a 0x160c0158407051e) (w 0x10601186bd027a 0x1041ea827d0439 0x1af4056813d0d92 0x7f2020c02b0046))) (q (q (w 0x13e01186bd0226 0xef41da83730ec9 0x1afc02086c10012 0x7e2004c02b009e) (w 0xac01186bd10c2 0x1c2004c0090d96 0x20c03d834b0106 0x8c2da82de8047)) (q (w 0x16d43ca402b82b6 0x1c4203831e8083 0x13e0ad80230d26 0x13a412785890efd) (w 0xad425589cb0136 0x11b41f9804f0012 0x1c439382e104da 0xac2da815b0046)))) (q (q (q (w 0x2494004405d8082 0x11943a384b715d2 0xb84579826d0b56 0x28c16285790e4e) (w 0x16d402e815b0046 0x180a020c0410056 0xc394833f0542 0x27c623405d8b6a)) (q (w 0x17602e87331276 0x1c9c041815b0e51 0x176020802b00ba 0x11e4004800f16c1) (w 0x24ec3d3405d80ba 0x2d8462340698dd6 0x1e6007802b1276 0x15e44ea80150a05))) (q (q (w 0x10401585b500f2 0x2c5a00ac05d02b6 0x56c00785b5058a 0x15ec2ab819a80bb) (w 0x1d1a03cc5b50a36 0x24492894f0f76 0xb84037826d009e 0x17403c87390e4e)) (q (w 0x8c24a80150056 0x565cf804102b6 0x5600a80ff073d 0x11e400484650729) (w 0x1eac41d40238e4e 0xf6c175402b840a 0x22020c2c90982 0x1f7401f404f9686))))) (q (q (q (q (w 0x1e651d86ee80bb 0x1d5203dc3a70ddd 0x1bc2045c7470106 0x19b2056c6ef0226) (w 0x8ea05bc66b0106 0x2fc37840b98bba 0x12d435340d1802a 0x13ac37880cd0896)) (q (w 0x1d340d08893173a 0x111c09f81e10e12 0x11d434b8acd053a 0x1ca418a80d681ab) (w 0x16a434b8b3b02a6 0x27cc25180d10e92 0x35e23a80d50a36 0x1bc414e849f0895))) (q (q (w 0x167c5cd8145096a 0x1ea416d87dd0786 0x78c28c8b3b13e6 0x126427483370166) (w 0xe9c4378b051106 0x16a434b87090e9a 0x35c39c80d50e92 0x28206ac47501a2)) (q (w 0x19404440a18b5a 0x1d8425b8b2881af 0x1aac02680a10eae 0xb6c4f940a19276) (w 0x3a6167813506b6 0x1d5c01ec03d0011 0x1bca081c46d08f2 0x24143b041058736)))) (q (q (q (w 0x7cc05383b11042 0x41e0f0813503ee 0x13dc28680af0351 0xbc004815f01ee) (w 0x1cac081823302ce 0x48e05080310eba 0x48c05e80e5020d 0x2f639d800b0512)) (q (w 0x78409a83c9014d 0x41e0b3897c81cb 0x8cc083810d0011 0x1bcc05e875701ca) (w 0x2843ae800b038a 0x2bc07940bd8e76 0x6cc0c082b70352 0x80401780090196))) (q (q (w 0x5c4016866e81cb 0x6a2083c0af01ee 0xa2429982b7100a 0x40c0728757020e) (w 0x2843ae80310e56 0x3943ab803d017a 0xc43958103017a 0x2c08280a10eba)) (q (w 0x1141af80d7017a 0x5b41d8818e807b 0x78409a81f7014e 0x11439d80bd007a) (w 0x14f406b800b06be 0x35a005c04501ae 0x228c208403d805a 0x941d6836d079a)))))) (q (q (q (q (q (w 0x1140fc803d0076 0xa6c37740258016 0x2f611586688143 0x98404c80fb0cf1) (w 0x2f44ed83a7082e 0x19404480191146 0x281205ec03d0016 0x20dc30e83d712fa)) (q (w 0x26405083150276 0x1cfc00c866b131a 0x35e1e68b368143 0x1c9c3a3803d0141) (w 0x2f4004870106be 0x2f41b180450016 0x29c09a835f0046 0x2f2011c1f9004a))) (q (q (w 0x2401181f908ea 0x1554074805c8047 0x3fc1af802306b6 0x101c0228025014e) (w 0xbc04440238016 0x8e0118065004b 0x6b202ec3a70e4d 0x1140118065104a)) (q (w 0xb445086748143 0x7e43998315074e 0x19438e800b0046 0x2e011835f0e86) (w 0x23429d855900c5 0xd1418781af05ba 0x224010829f0a1a 0xe6429480b500ca)))) (q (q (q (w 0x2c01e893b057e 0x12005c0450142 0x54c395402388ea 0x9b42b540458e76) (w 0x1f9c56980a1896e 0xba401880a70e8e 0xd8c21f835f017e 0x822018c00b0226)) (q (w 0x2b0435483db040a 0x1cfc38088ff1326 0x119c2a4835f0226 0x1bbc00a80a7096e) (w 0xd7c00581130062 0x244c6897c817b 0x93c2d7838d0606 0x44c01886ef017a))) (q (q (w 0x2c009835f06ae 0x29c47687e88063 0xd5c1af80310af2 0x7cc49540318016) (w 0x6bc5538095011a 0x2240098021061e 0xafc29f850100ca 0x29a010c0310b6e)) (q (w 0x19aa009c0130572 0xd8c00983af005a 0x1f9c1af80210e76 0x24c3a3401383f2) (w 0x7e43f380130063 0x2c010835f0e76 0x12009c00b0672 0x2a00ec77b003a))))) (q (q (q (q (w 0xbc00440218672 0xc6407e800880cb 0xf433582b7005e 0x841b181f90fce) (w 0xce439e402186be 0xd7c00980211276 0x4e430800b8016 0x862d681d11421)) (q (w 0xbe49d8a7d05e5 0xf649d8a7d0049 0x137a053cb510075 0xf401780091316) (w 0x12dc026828f062a 0x28c355893b0ed2 0xf629c801302ca 0x5940518b7f0e69))) (q (q (w 0x11a401e40bd8a72 0x28c3558769017a 0x4c49d853902ca 0xf453a877c807b) (w 0x14e40b280a30d56 0x24ec14f403d8026 0x2f619f81db0a52 0x39601e86ab0e8a)) (q (w 0x24c074c1530e69 0x20543be893b0ed2 0x394051819f0a2a 0x1caa026c04d0a72) (w 0x28c25b80850692 0x150c23280090a72 0x394217804d0b66 0x6bc03f822c81fb)))) (q (q (q (w 0x22140fd81f500ce 0x3f40608c2513a2 0x13ec01e893b016a 0x183c538852509fa) (w 0x1fe02685b30a86 0x6bc05c83090ce1 0xc5444281fb03ea 0x1dac3ab872d07aa)) (q (w 0x28c49d80b500fe 0x13ec217853901ca 0x1342d98a710a4a 0x2e63d8804c80ff) (w 0x1bfc37980930de9 0x24ec05c807f0dda 0x10bc29c80e50146 0x29c429285b30bce))) (q (q (w 0x1c9a03fc153009a 0x394051809311de 0x1cec29c816b0b66 0x1343ad86ef002a) (w 0x2fea05cc03d00fe 0x149459d8a6f02b2 0x24ec05a80b90e8e 0x1fc01e804d0b66)) (q (w 0x1fe2388944809b 0x21cc39385250061 0x2094051816b11de 0x1224579873b0a72) (w 0xe43934031807a 0x1cec01888270126 0x209424480a315e6 0xc629c803d02d6))))))) (q (q (q (q (q (q (w 0x216004846b0109 0x2dfc0178999014d 0x1cec25b80850146 0xc402685b7104e) (w 0x1d6c377853902d6 0xf344a2402f807a 0x2143a3821b0042 0x24235893b016a)) (q (w 0x1d6c377816b0062 0x28c01e88ef0e4e 0x14e4289802f0fde 0x16ac49387468043) (w 0x28c13680210e76 0xbc47787ef0e4e 0x5ac28980310012 0xf43ad86ef0a72))) (q (q (w 0x92017c1530043 0x3102012c02100ce 0x32018c6f304ba 0x2ab438183b315aa) (w 0x8041e680310b6e 0x840268ac112a6 0xf605e80208063 0x12dc042c1531015)) (q (w 0x2ea2053c0cb08d6 0xf405180a70b6e 0x14e4018894b0402 0x9400480210016) (w 0xc60a986ec804b 0x9401e8b2b0145 0x960268539096e 0xf6026881f0015)))) (q (q (q (w 0xea026c57500d1 0xfcc212804b0642 0x13fc1bf809f009a 0xf43ab85b71202) (w 0x14e449d8025005e 0x1542012c0210a2a 0x974328402f94e6 0x205437f89c50202)) (q (w 0xee01280210a2a 0x3d4328802d12d9 0xec065846b00ce 0x205449d80250ed6) (w 0xa4c00480210a2a 0x940108515102a 0x15243708a348043 0x189432780ef09de))) (q (q (w 0x2742fb85fd1662 0x2d9a012c0b30306 0x1a9201dc3ff07f2 0xd3201ec6f10006) (w 0xa7411a404b82ca 0xee1f7803a809b 0xfa034c52d0639 0x3064097403f8aaa)) (q (w 0x1061398040813f 0x1cc204ec0b30139 0x11b410c40a388ce 0x2d60bc8008814f) (w 0x2205cc1750011 0x11fc00440bd82fa 0x39624280088183 0x22019c0330011))))) (q (q (q (q (w 0xe40044037806e 0x36606c80088073 0x22070c0e10011 0x2ec00440df81be) (w 0x2606e80088177 0x163206ec0ed01d5 0xa72075c4c30922 0xaa2076c35700de)) (q (w 0x246207ec357002a 0x5dc04440ff8482 0x2edc2868a228203 0x115c1b64103844e) (w 0x702082c5350b46 0x89c08181050a0e 0xcf43f641038a6a 0x141402d8374820b))) (q (q (w 0x41e20088b5012a 0x222086c0df1025 0x142c49a412384ba 0x37c0de81c30402) (w 0x19404441258a6a 0x4b600481bc8257 0x27b2097c5051169 0x272c25a84eb1096)) (q (w 0x2ac209ac0cb124a 0x16c04a413b8012 0x2eea09fc36d027b 0x37c080414185f6) (w 0x116002804482af 0x9b405384051341 0x1d7c3798695008a 0x843ae83570552)))) (q (q (q (w 0x2462041598016 0x1439d8213037a 0x5bc3f6400982b2 0x1ecc07980f7018e) (w 0x31e38687590166 0x642e681ed1805 0x9d415580c71882 0x1c34022826d0eea)) (q (w 0x104002873b0eb2 0x241ab82a90ebe 0x119c00580210eba 0x2672004c0210eba) (w 0x65c32c401981be 0x1d5c4ce804581ce 0x1d5c29a885b0012 0x291437940098012))) (q (q (w 0xaa43af8009018f 0x2c010875d06ae 0x50c07a80c08013 0x1cea073c465028e) (w 0x1d5c042c005010a 0x53c0a3846501ce 0x1cac236897081cf 0x1d5c010875d02a6)) (q (w 0x3cc591873a81e7 0x51c010875d0eae 0x4c3af40f3829e 0x843ae83570552) (w 0xc64019866e8027 0x54c395847309be 0x3c409b84da81ef 0x4c39d80f708ea)))))) (q (q (q (q (q (w 0x51c0a780e701e6 0x4e010875d0286 0x3d4073c0c31561 0x1bca078c47502d2) (w 0x243b080f117b6 0x2c010875d0026 0x12ec073808481e3 0x1d7423380090ec2)) (q (w 0x293a073c7570042 0x3ce3ab800b0306 0x4c07980e70de5 0x43409d820681cf) (w 0x19bc2398bf481e7 0x20ec01c80330e56 0x3c407380f30de6 0x843ae800b0026))) (q (q (w 0x532009c0090ec2 0x2f945c04017802e 0x2c74324883b098a 0x9a413780170b7e) (w 0xc6449e8055052e 0x1cac32c866f08e6 0x1c3403280390066 0x60c21f80130eb2)) (q (w 0x843ae800b0012 0x224c0f2809c80cb 0x1d6403680e7829a 0xd5c154875f0026) (w 0x843ae80650016 0xcec02f802481e3 0x39c07781e5132a 0x3c443f814d1126)))) (q (q (q (w 0x60c03284750c1a 0x2c00987590e1a 0xd5c154875f087e 0x2ac2012c0210eba) (w 0x9437987c5008a 0x1d82012c0090ec2 0x1d7c06380091562 0x843ae83570552)) (q (w 0x1d72022c0c30016 0x943ab802108ce 0x140a9873a80bf 0x20ea02fc72b00be) (w 0x4c00487591702 0x2c27188d709d6 0x114236826d089a 0xd5c154875f00be))) (q (q (w 0x943ab80210eba 0x14c410a87228027 0x1dfc1e680130de6 0x21422684b509d2) (w 0x11b402280090ec2 0x17c13680210eba 0xaea004c0250eae 0x2d9a009c0df0182)) (q (w 0x146401f8bdd07ee 0xaa434d8acd00d2 0x1164e182a8804b 0x186c22682a504ed) (w 0x16fc27488410b76 0x2cc43783531196 0x12640f481e31106 0xf3403f405f88de))))) (q (q (q (q (w 0x2db2032c26d0136 0x1bb2034c90b0282 0x1bba03fc015017e 0x472042c015017e) (w 0x8e42ae84c9016a 0x227a04dc59d0b3e 0x34264811d0176 0x5142cf84f30aba)) (q (w 0x31e216800f0b3a 0x32073c20f0245 0x14e029817b03a6 0x91a078c0670255) (w 0xfd421284210766 0x12bc05d843481eb 0x243a440bb8a32 0x1bbc00286f08013))) (q (q (w 0x47609088b081ef 0x41e297821b020d 0x27b209bc9c30e69 0x2e45b28879096a) (w 0x4ee1198167016a 0x4aa0a0c0171231 0x25c07b4143841e 0x160c56980050286)) (q (w 0x21ec39d4143820e 0x1cf439c846d04da 0x50e08381430e4e 0x8ec05a80b9013d) (w 0x1bba05ac531042a 0x1d142d780b5148a 0x50c0388113010a 0x2e0a05ac00b020e)))) (q (q (q (w 0xa72083c3a5113a 0xe405a414388ce 0x516430875e816b 0xca20a3c11300e1) (w 0x224c0a6825903d6 0x10b420d8156829f 0x270c37e41578182 0x920acc0b501e6)) (q (w 0x21840ac40258b52 0x50418a87ac82b3 0x2d20afc1ab03ae 0x86c09d41618182) (w 0x5642398401173e 0xfdc1e1416b801e 0x146401f8c1517ba 0xfe2d4800f159a))) (q (q (w 0x41a09bc16b026d 0x2c9c1e6813b03c2 0x232c0af413b88e6 0x57e239883b0036) (w 0x3c0af82010275 0x5641d280b5087e 0x4dc2b184f1026e 0x51209bc1590306)) (q (w 0x2d409b8025804a 0x6dc2e741378072 0x11842f18a810a16 0x16a410a80df021a) (w 0x1bc42c18096821b 0x3c0b2819f021a 0x41a086c137016a 0x2d407980090156)))))))) (q (q (q (q (q (q (w 0x2ae0868563026e 0x2ac00488af012d 0x31a04bc583026e 0xfb421684190436) (w 0x25c0a3852d0b5e 0x25e0058161016a 0x274a037c47300dd 0x86c18d80991486)) (q (w 0x16a43f980bd0cd6 0x25c39d80b50a5a 0x1d14088873a8157 0x26a04bc0970156) (w 0x86c48987f311d2 0x3c2d7852d07ea 0x25e0058097016a 0x42c1128b8b043d))) (q (q (w 0x27b407c837a8137 0x2ac204dc09b0fea 0x21f2055c6a71742 0x270c06a40c784e2) (w 0x1ef2079c0970106 0x160c4e2852f025e 0x3e607980a90802 0x4d2085c8610ed1)) (q (w 0xdbc1b6850504ce 0x25c23a84010a5e 0x42e079810b01f2 0x5345c180b30235) (w 0x11d401180cb15b6 0x3e4085819f0e96 0x3e607980970046 0x11607c80450289)))) (q (q (q (w 0x51a07cc15d01b9 0xfc022c0450216 0x1004081403f8c86 0x20ea01fc045007e) (w 0xc5424f813312c2 0x42e0f184750446 0x302c43e842d126d 0x20ec061814d01de)) (q (w 0x224c08e89e08187 0x1cd418a81330186 0x160c4e18771143a 0x25c23a80450a5a) (w 0x153433940c3807e 0x26ac084410d83ca 0x232c086849f1076 0x30c30683a513ca))) (q (q (w 0x60c23a8adb0b06 0x9404b803f150e 0x20c2012c401008a 0x94022803f801e) (w 0x9407980a8804b 0x40c04d40258016 0x28cc3e28507042a 0x1bbc012800f0b06)) (q (w 0x29143a24045804a 0x9402289c30016 0x1bbc0c58744808b 0xeb402b409b804a) (w 0x11d4335898d0636 0x1f1428380970e76 0x15e01282270a62 0x65402b8aab0bd9))))) (q (q (q (q (w 0x89c04d87c50302 0x15e01286ef001e 0x86c5b780d70391 0x29dc26f84a3096a) (w 0x11d4335898d0636 0x16a401280970e76 0x19603280ec8137 0x26c03280350e4d)) (q (w 0x15c23a87450b52 0x1140128739012e 0x2c012873b0222 0x9e01380f8808b) (w 0x12d426f8307102d 0x11d42d7821b15c2 0x8ea02bc097008a 0x2e7c4eb4065842a))) (q (q (w 0x16bc0b380650dde 0x2c022802500ae 0x143a022c7bf004b 0xe9c3a34057851a) (w 0x2f941d5864480cb 0xf5c1d3894f048a 0xc5441b841700ca 0x11418a884d012f)) (q (w 0x164c1ba409b86ee 0xd1418a8837079a 0x26e380809b0a66 0x2a6022806510e9) (w 0xf341ba83470255 0x25c1438533106e 0x20dc20b8379075a 0x343808045062a)))) (q (q (q (w 0xcc334409b8136 0x26c02e81550187 0x35e109812c8137 0x6403d814104b5) (w 0x185404b82991376 0x105c51883d1075a 0x1c040228315106e 0x26c16080a907f6)) (q (w 0x105c01988a2812f 0x2c5204bc09700ba 0x16fa04dcbe50272 0x1cc2e98353002e) (w 0x232c0c187010036 0x8cc06c84468037 0x19e44e280bd037a 0x1bfc43080990efa))) (q (q (w 0x21aa039c00f008a 0x1bd40d2842d0182 0x2d3c19e84b70a9e 0x9441298a2f0a32) (w 0xd4c37e84ed09ca 0x2b6c376886110de 0x143a054c3d107ae 0xf341a783310b26)) (q (w 0x1cc205840d0152 0x3b61ab80db012e 0x19a41988c1f00ad 0x21bc00c821301ae) (w 0x103405480ed0132 0xd5c06d83cd0816 0x15e33b809700e6 0x25c02b80990185)))))) (w 0xaf 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139102516093015),(2,6980034645),(3,76775866388575340004229286),(4,15034138720),(5,52),(6,14631420108),(7,163),(8,123709488275657),(9,127006882062376),(10,16980385847),(11,37936842579973),(12,15503646760),(13,3394588265863916740661),(14,76775940166527386445865045),(15,14647106643980540108804),(16,249),(17,66526292647977),(18,17114497145),(19,126455045546025),(20,122059146903687),(21,572024226576769071),(23,1035946126091026615),(24,117110202761270),(25,1187880),(27,13490069544),(28,1646632),(29,122609976574048),(30,1139528365683712054),(31,15503990999),(32,572025879065714767),(34,17114521721),(36,272378849014286535341637959696),(37,68177841971287),(38,1139537163924963430),(39,130857387352104),(40,117660025880662),(41,17114603735),(43,35727302752768177795974807282801614888),(44,21103644583925042700473246135189913604),(45,126457260597391),(46,954873078675644488),(47,1349339381350455245240727771898888825247965190),(48,100067571884085),(49,14161494171),(50,1144030862041161821),(52,8486470657789723467923),(53,14228275253),(55,9335092899337248251959),(56,1013427578130604118),(58,51130982113313),(59,436900845800841269),(60,9298113876332685008950),(61,954863183070994486),(62,1040435980145189009),(63,139103322046536),(64,314468810091798112895806922805),(65,16979255381),(66,139103322144852),(68,1196166),(69,1144053407936053374),(73,572013784035156041),(75,4361243011812521703610203819540512),(77,11601895931596966603554231692917971927191406501943),(78,2150150837085366486082543937691666),(79,135252212564140),(80,55313042283371141907800137),(81,824228558918180958),(82,572017632325853206),(83,2576175541247685173355517024067628),(85,1148557008637116599),(86,963886880704634934),(90,1148544363044741160),(91,1139528367697166352),(92,11879702568),(93,1139538264241578024),(94,11879456808),(95,16980385975),(96,15638257704),(98,21103644531930654356122563617545666566),(99,463924092832391175),(100,1107952033685905425),(103,572013781216280623),(104,139103322161238),(105,727940178971566247381821734952),(106,77078356016770753403199529),(108,100617059360808),(109,7181353014),(110,1035923583015108649),(111,127005875298344),(112,127004801294376),(114,128108608430120),(115,17114316983),(116,138552760303688),(117,4686022491058282971183),(120,1744936),(122,1153061707440627913),(123,963886880704495670),(125,572010485164662857),(126,1139477232621379639),(127,123314270960358154520043568),(128,118209782268038),(130,172883715272965396125487279372101946392620),(131,68725986992188),(133,1405111660291389220352761389186334967841570820),(136,8389402677),(137,8120885333),(138,1135024760351801397),(139,10773146266165894774788),(140,172881721430971722680908198335741566500908),(141,2109625640422907954469257880059908),(143,3557171245),(145,12752183442),(146,8523219990610918957096),(148,4686017986905208365093),(149,1196072),(152,1013427572023410748),(153,4464472384048028049449),(158,1035949973509300414),(159,1035949974515941566),(160,3837359656631307509765),(161,1139537163924217961),(164,30239925592079),(165,61026586763311),(166,3691421732),(167,37782842820427907785359364),(168,38387453335714109019439118),(169,1745097),(170,6510313489),(171,127008022913064),(173,16980386007),(178,8322211925),(195,900819989153259574),(196,1745030),(197,17114833079),(198,17614218290707897049534109230584750124),(200,9372062950879570698293),(201,1139538264241766564),(204,1010192321501883865282869149762),(206,172883715313535171324557056261074998116396),(207,138552828133500),(215,12819202210),(216,563017030610559049),(219,1148557009576452269),(220,14430101705),(221,76775939671074799968976928),(222,12752183462),(223,9298275975684244119605),(227,15503909065),(234,927845989125062799),(235,1491011),(259,12282388614),(261,14430052535),(273,58830852202569),(278,13893091482),(279,1099008066617647141),(290,544996035299909705),(292,963886876879142965),(295,1144031967324389497),(300,8389091381),(303,1035945576267456614),(306,116561924391109),(309,32040334690470204019384326),(314,4686036001855420047430),(316,77380661434360919186120824),(317,21103705478203434309998731613725712428),(328,47832917008403),(334,1139537163924217958),(340,1139533865389334624),(343,139652339056725),(345,314474552821482660866946351148),(350,954863184949723189),(375,122609976647877),(376,69824827482185),(378,495453138984443921),(380,9335178530961013309619),(390,15503909077),(395,21104030006664844438919634463823945772),(402,139103053717710),(412,712789),(434,69825498570814),(437,14228185141),(438,14899929286),(447,140752589643989),(449,14429905074),(453,1099002567047127213),(456,14161526967),(483,8560329705973458854023),(533,9003002019749346033870),(536,21103644581454906052675932435790618668),(542,172881056005563541084852520398541734068228),(545,140204712779959),(546,9076834035888882778259),(547,139100905914530),(558,1071984270166769830),(559,76473634987712128990503090),(576,149741855825782718108923087000120150310956),(582,50583239761993),(585,4575283464424686731308),(588,50583239622709),(590,140754602934444),(615,8707908162163903733966),(647,999917328870719671),(672,1135043453592707122),(679,1819512527668027438),(700,1139547059529613432),(711,954873080286355540),(716,572013783833567273),(723,88859811125191751070040070),(747,139104663568468),(752,3252517),(757,3252519),(763,1783483730447679532),(764,14499618272979467206722),(765,1819512527466643500),(766,1842030525603495980),(779,3318085),(783,468430992672481327),(786,26643054691),(787,14610298737421724516418),(790,3910993502292410744876),(792,9150683996048519929873),(793,8486403093895547002934),(802,37480722203628425615786028),(811,1135017065582633065),(814,1139548159443697837),(815,1135026966690889852),(842,572025875844210733),(852,69826370822199),(855,1112515566226948150),(867,9371900821291441750069),(884,16510574807),(896,67),(904,968378385771675814),(920,824228557777330270),(954,572013783632502857),(962,15503646892),(966,463922444504735766),(967,70126220757660545743331415),(973,1040434880297844881),(976,119859049816219),(983,141295700902008),(988,17114603740),(991,17114521813),(999,135255031472338),(1003,17046528094),(1014,262470492037476332793191841836),(1017,17181958320),(1028,15101255878),(1031,9335052421375286984858),(1032,12751888526),(1035,140754602959056),(1039,69827377766453),(1044,32989040255012),(1045,9371954913422083604622),(1053,34088551882790),(1067,1139538264241840292),(1069,16510279858),(1072,8389304373),(1074,53332622934089),(1079,6510256210),(1082,53332488560672),(1089,50583239565348),(1097,4026982453),(1104,53332488618001),(1111,6510272597),(1120,68725651243061),(1121,8389042226),(1122,4058752127207096115207),(1125,6174711827),(1129,14899372174),(1131,68727664451629),(1141,68727664713781),(1159,9372062950879570657340),(1164,57181114802244),(1167,38387232159454252388393015),(1168,17114833069),(1170,4058752127206894788649),(1176,69827377872990),(1182,57179504148497),(1184,1040435979809603759),(1189,463904850171043881),(1200,4649056922774018629678),(1217,14899667119),(1226,51682885427219),(1230,1499302),(1238,69825498669118),(1243,1116994974048518160),(1249,17114833111),(1254,1117015317564457080),(1257,1148557009710989502),(1267,69827176153135),(1268,14430101702),(1292,14429184071),(1299,1117010918779699320),(1303,122408425186410819356295234),(1314,8389058613),(1324,69823399128548118870745222),(1337,14429905031),(1340,122602056810576),(1347,30240126869509),(1359,1459209714809741316),(1361,69827377668149),(1364,69825297080375),(1367,463901001544704022),(1370,123709823770825),(1376,69827377815614),(1377,572016533283668015),(1382,1148557008704086178),(1385,126457259958377),(1394,6644531285),(1397,135254360342735),(1403,1153061706366836926),(1410,3557138473),(1413,1139538264241610925),(1414,139654017433777),(1421,963883583378350223),(1425,66527366406229),(1431,495453137709432877),(1432,47832447107091),(1436,6510329873),(1444,15235268791),(1445,57179973738535),(1450,2576128491667288936085707345477676),(1469,130307229204685),(1476,117661570236615),(1484,572010485164728393),(1485,140204712902839),(1489,1116992771199565877),(1512,468408999084417065),(1522,60480119504941),(1536,572016533216559145),(1540,860244157368016937),(1541,495449290224042025),(1546,9408979022453518598306),(1551,122059683774609),(1555,9335169515514951745656),(1557,1153061709319946447),(1561,495453138783379504),(1566,69825095983126),(1567,571987392802971689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x78410080bd0465 0x264449801b0cf2 0x1ce022835700ca 0x1d604b807500ad) (w 0x26a054c2530861 0xf5c20681ab03ae 0x26e111858907a2 0x26c39780990091)) (q (w 0x6c10282030b12 0x15c0398075081a 0x202024c357012e 0x75c02280490fae) (w 0x25c02b80730356 0x264019866a8093 0x2b4a024c0970092 0x15e024818702ae))) (q (q (w 0x64a039c2010035 0x53432b8251015e 0x10b41d3886106a6 0x12402b846515a6) (w 0x9aa024c0490b1e 0x1943b58ae5018e 0x94c08240578e6e 0x3ec272833503c6)) (q (w 0x2c14437849906a6 0x1c0403ac315074e 0x334225409780ae 0x21bc02f84b709d2) (w 0x1c0404b805d0e5a 0x1241ab80db00ae 0x7843cd4057808a 0x55424c8679012f)))) (q (q (q (w 0x1d400780650dfe 0x1c041ab80db00ae 0x19a203ac0450092 0x1bb40aa8499012e) (w 0x3c02b807500ba 0x2c14085889280af 0x2a41a94075950e 0x88c07d8b0510de)) (q (w 0xd5c1d388cb00ea 0x1d602480570e02 0x28bc13d82c309b1 0xd4c00d83d70b12) (w 0x2c1444980810a9e 0x1cbc39b805d187e 0x1141ab805700ea 0xbe202bc0490e02))) (q (q (w 0xc9c006405d8a0e 0xa428740758642 0x5405f86fa8053 0xe9c0788742812f) (w 0x302409e409b8eba 0x1bec3b382ef144e 0x224131815314e6 0xcfc1aa8067061a)) (q (w 0x1de41cb87430bae 0xeb43ae809b074e 0xbc5d1409b8eba 0x1d0c00881ed061a) (w 0x26c0ad87790762 0x2d2c0a8402f8042 0x1dea04dc2050292 0x187c24040a99386))))) (q (q (q (q (w 0x7940f585f68187 0x14340138710818f 0x2962013c05b0a1e 0x6ba014c0950052) (w 0x3c22340cd801e 0x3b60078acc81af 0x1e6a079c00f1829 0x21843a1400f801e)) (q (w 0x264019867481f3 0x1ccc3ae802f10ea 0x1ba4192842a81f7 0xd52081c33f15d6) (w 0x27a41b6832505de 0xda409e4105867e 0x1d9c4a58201020a 0x1d0c2eb81030a66))) (q (q (w 0x1bec29b81028213 0x4263a185d70212 0x78c0f4848d0fd9 0x1044085c3d107ae) (w 0xbc61f83151126 0x436399871b0eda 0xa41c582d71399 0x7ec32e807d0466)) (q (w 0x2d2428c878501c6 0xa61c185070426 0xa453c80270129 0x1bec1098391037a) (w 0x1ccc18a802f021a 0x3ec054875d0212 0xa60838742804f 0x1dea03ec1bf0eb9)))) (q (q (q (w 0x1de407c807d0f7e 0x1f601c8027804e 0x11ac01a82f50ce9 0xd433a40fb896e) (w 0x1d9c05480fb0636 0x71c3ae802700fa 0x54c07c407d804e 0x9c03e87790153)) (q (w 0xbc029890e804f 0x1de40f6815b0ef2 0x9e010802702b6 0xbe3bc81530af1) (w 0x81c4a04053804e 0x10b41e380070422 0x1e29a80df01ca 0xc5401381bb0ea1))) (q (q (w 0x35c11b407d8e66 0x16a43f9821b0172 0x3963bc807d01bf 0x274c557852d0ecd) (w 0x2e6c37d821b0306 0x30ac61340f9879a 0x1e343b380f30a5a 0x39403e85a901f2)) (q (w 0x5943bc85d70af2 0x1f639980270ea2 0x117403380e10111 0x12d405240e18182) (w 0x1d9c3bc857901c2 0x29601387510126 0x39641582ff1635 0x10b405d80cd014a)))))) (q (q (q (q (q (w 0x24c3b384070182 0x1d443bc80df0ef6 0x20a2052c733004e 0x9bc0da8995018a) (w 0x9c3a883d50306 0xf541b3871b0eda 0x31601387510e66 0x1ebc10d80ed046d)) (q (w 0x2abc3b380c50ef6 0x29605287790306 0x7ec1198099136d 0x24c3b38785021e) (w 0x1bec0c582130ef6 0x9c3bc8751014a 0x15e40a9807d0e66 0x228203ec0270ef2))) (q (q (w 0xc540198675075a 0xa60a980288133 0x158c052c1830a81 0x31407386fa818b) (w 0x1f603e81910436 0x35a062c0df0ef1 0x2e611b823b0172 0x254046838f099d)) (q (w 0x35c2b981630996 0xc0404a408d885a 0x2341198b0d060a 0x33407280e10172) (w 0x15e421680c10176 0x3143bd80930ece 0x9c20387790ea2 0x23639980990e66)))) (q (q (q (w 0xa6046802900a5 0x16a449082790939 0x7c05981a680a7 0xbc41d5839d0c4e) (w 0x1d4403e876d0e36 0x21943998029004e 0x9c3a8873307aa 0x7c029877a803f)) (q (w 0x7e01387790af2 0x14d4257805d10b5 0x1d9c014c78503f6 0x9c3a8877b0126) (w 0x1e84116405d8e66 0x309c1db82130382 0x24c3b3853500ba 0x15e439987510ef6))) (q (q (w 0x1e14055405d804e 0x1bec02e81b70886 0x1de40b285d7003e 0x230200fc0270ea2) (w 0xba00fc01f075a 0x7e00f80270152 0xc541ea80870829 0x1d44399877b003e)) (q (w 0x1dec3998b99004e 0x15e2017c0270ea2 0xbc3bc802700a6 0x15e40a9801f03da) (w 0x7c0f680270ef2 0xbe2d780f4803f 0x7c3ae80970149 0x84c091401f8df6))))) (q (q (q (q (w 0x1d0c033801f00a7 0x7e01387510672 0x84c0ea88110245 0x7e010801e804f) (w 0x8632281691585 0x62202ec0750659 0x52c04d402d805a 0x484597407d8306)) (q (w 0x17840a08116810f 0xb2c14c408d8bee 0x7c02b87468127 0x5a45e889e6812f) (w 0x26e14e87688133 0x1dc2052c5330d5d 0x1fb2054c0db002a 0x4a40d340218042))) (q (q (w 0x1d12055c01f023e 0x3443a94085810a 0x21e04380aa8173 0x5600a80bf0dfd) (w 0x1df2043c4b7010d 0x2ae1ab824f0006 0x13bc2d3835d0529 0x53c3128001002e)) (q (w 0x224c06385eb0306 0x2645aa82b2802f 0x2662a488d70362 0x7c39d80490e71) (w 0x1bc402286fe8177 0x1df40228752817f 0x31e02b86ee818b 0x3363a480450ec1)))) (q (q (q (w 0x53201ec03d0df9 0xc5a068c893024e 0x9b413a8041014e 0x10600f846d0eea) (w 0x29e0c281e30341 0x1cea06dc0b90e91 0x543b040df810a 0x5606280db008a)) (q (w 0x38600f80570e4d 0x39639481650e4d 0x22a025c04b0e99 0x1fc395408b804a) (w 0x2a6054875880ff 0x36c08980030109 0x2a7c08c40e78552 0x3b62fd862d0c2e))) (q (q (w 0x3ce37880110ddd 0x2492039c39700e5 0x1d1a07ac5991432 0x56c37e40f990c2) (w 0xcc49e866e81f7 0x36c0f68130820f 0x43601f8109803e 0x3c4105844500d5)) (q (w 0x7b444986f5014a 0x424086815b0ed2 0x215c132843880d7 0x1d7c28c814d015e) (w 0x1bcc186873b1546 0x30401c842d02ae 0x1ac00480cd0eae 0xbf45c4406b803e))))))) (q (q (q (q (q (q (w 0x2b401c804f0026 0x11cc00b4013803e 0x152401c87270056 0x1d1c39f801301be) (w 0x44c1ab80f1004a 0x97a009c01f00d6 0x1ac009835701e2 0x643784013803e)) (q (w 0xae01c8048802f 0x7c01282af0e8d 0xe9c085404f81e2 0x1f438080811126) (w 0x1bc05d8473062a 0x29140cf80e50096 0x10fc0098407009e 0x2da037c01f01e2))) (q (q (w 0x13c1ea80331672 0x3c40cf843f0026 0xdc05b4033948a 0x10fc00983a702aa) (w 0x1ce4522819f00de 0x4c01580f10066 0xce00f80f1087e 0x49437680791731)) (q (w 0x4c02783d50066 0x1bba01bc0f1087e 0x6601980f10032 0x6600c8083006d) (w 0x7c0788025000d 0x1c45786ee800f 0x3c421f80130032 0xac01980170066)))) (q (q (q (w 0x7c21f801301e2 0x17a43ba85f8800f 0x9b4260827501a6 0x1bdc31986ed1262) (w 0x7c1ea8a450dea 0x247a00bc0070e02 0x743a3401987aa 0x3f42368018803b)) (q (w 0x67c04d80e5007a 0x1043934019803e 0x2b408986950e7e 0x7400c80170026) (w 0x3c405a87010a72 0x1daa00bc01f000e 0x3c405a87471646 0x5a00cc01f000e))) (q (q (w 0x22bc39e40178072 0xae1ea80a2803b 0x3c4003801d0025 0x5c23680a08027) (w 0x4e00f80130032 0x3c400980390e4d 0x37a009c01f0226 0x4c04d81650056)) (q (w 0x1c07880170032 0x3c41244013803e 0x2f9404640178026 0x1d3425b83150d52) (w 0x60c067801701b6 0x1c3a580b50eaa 0x3c400f80130e52 0xf5c27480c28033))))) (q (q (q (q (w 0x1aa4040886f01a2 0x2d43aa8701096e 0x1c3a5874d0e72 0x3c4009801701b6) (w 0x50c00c828f003e 0x3c400b819f000e 0xc6c05b4019803e 0x8cc0b380bd09be)) (q (w 0x84c06c80d7096e 0x1d2c05a8755133a 0x6401e819f01b6 0x3c40098007002e) (w 0x4c3a58467003e 0x122009c007003e 0x7c009803901e2 0x16c469812a802f))) (q (q (w 0x1c3af880907de 0x231421e40198026 0x41c25b805504ae 0x1fc0ad87590112) (w 0x78c0f481a30032 0x3c406f836b1126 0xd5c03581830e02 0x119c52280390026)) (q (w 0x4c1ab801f00d6 0x5407880f88033 0x1141ab80170032 0x1bba00cc01f0026) (w 0x3ec2a480f111d6 0x6437f80170de6 0x5e00f8013008a 0x29cc09580690201)))) (q (q (q (w 0x4c00b80070072 0x4e25b80f5000f 0x17f413d85890331 0x29c1eb83d10036) (w 0x1c0404083a701a2 0x1d8c00bc007187e 0x4c3ab81530e7a 0xa3c018401986ae)) (q (w 0x407580ec8037 0x29c1a984e509d2 0x1ec437805f010e 0x12dc37b83570e02) (w 0x1c00d86ef051e 0x6437a86f3003e 0x19408d834e8003 0x2a1c06583570e02))) (q (q (w 0x7c00380450e8e 0x1d843b580bf02a6 0x7c02283570002 0x218439e4001838e) (w 0x291400a40198ed2 0x6e00f83570026 0x6c07d886101e5 0x202400882810032)) (q (w 0xd5c000840702b6 0x7c23a80068003 0x6601a80268023 0x60dc80110002) (w 0x29c07785fd01fd 0x20ec4d6814d01a2 0x460038c3f06ca 0x80409f83cd00ed)))))) (q (q (q (q (q (w 0x1da40ad87570022 0x4009872d0ec6 0xda40814013948a 0x25c28c8105027e) (w 0x1141ab8015018a 0x8044618001003e 0x60c009876b1296 0x4e00f8007008a)) (q (w 0x6e00080c7003d 0x302c0b8802d0cc9 0x3ec379801b096e 0x7c02286ff000e) (w 0x4c37a80010dda 0x11440f86fe803b 0x9e00e8013003e 0xfbc09f82011581))) (q (q (w 0x1bfc00080270de6 0x4c37a801f008a 0x761868013803a 0x124a013c28713d1) (w 0x16241228be50126 0xc5400880770406 0x1cfc0038c3f01c2 0x400e809700ae)) (q (w 0x25c40f801f008a 0x7400f80450002 0x53411783508057 0x13dc198850916f6) (w 0x9c1f787cf0cbe 0x4c299875f0dd2 0x9e00e802b01be 0x1840488073101d)))) (q (q (q (w 0xd5c1a283f908be 0x139419a819c805b 0x124c21d825106a2 0x146438082c1095a) (w 0x834031808e8067 0xa1c60f804706ea 0xb4019803b001a 0x146406480af0cde)) (q (w 0x7a40f1814d085a 0x9c0ad807f1126 0x5406f8c3f0152 0x7c003800106ae) (w 0xac00e80130a66 0x218401f873a8003 0x4c00e802b0002 0x1bcc186801a8003))) (q (q (w 0x36000801301f6 0x4006801d0579 0xe0c0cb81228003 0x1c23a80010426) (w 0x2740d14001803e 0x3543aa400d932a 0xf54554800c8027 0x60c00f80010096)) (q (w 0x2462006c007187e 0x9145f280210596 0x80c1eb83d10b12 0x1ca418a801100ee) (w 0x1c380800d02a6 0x4600f80010096 0x25840f182910139 0xc540998893000e))))) (q (q (q (q (w 0x1c3a9814d01d2 0x7c01e80110096 0xc00940158002 0xf40038011002a) (w 0x30ca001c01f0002 0x30f4077818d0b12 0x1b45988291132a 0x2c405982f100b2)) (q (w 0x12c380814d01d2 0x1c00080db01ce 0x2bdc02e4011803e 0x86c40b837f0772) (w 0x2ac2d7802f0f72 0xc00480db0022 0xe00f8001007a 0x4440014011948a))) (q (q (w 0x1d200ac0010012 0x1bfc2d7881706fe 0x18c433282590132 0x1bc400a80310a3e) (w 0x1c0400180110dee 0x7c00380010a72 0x2400b80f68007 0x943aa87390e9a)) (q (w 0x46000801f0006 0x8c3a3881f0019 0x9400380090022 0x7c000800301ee) (w 0x40018071001b 0x29140424011803e 0x3dc00680110046 0x7c00380010006)))) (q (q (q (w 0x10c00780dc8007 0x1c4c1809501ae 0x26a006c99d0426 0x219439883970052) (w 0x18c4336800d079a 0x146c29c81530e52 0x400f80070ea6 0x4c00080090006)) (q (w 0x1ce43a9801f000e 0x3600080b90002 0x1e142518c010135 0x2d240b3838b0876) (w 0x94405782130466 0xd4c441851903c2 0xc00483a70932 0x341a587530116))) (q (q (w 0x1c400f80070002 0x400f800d0696 0x408a8050801b 0x3600685630006) (w 0x3e001806700a5 0x84c04f8b0b0465 0x11f43c780e301ae 0x1cc4026842d0a6a)) (q (w 0x943a380df07aa 0x1400787450006 0x46000801f001a 0x3945cc83970051) (w 0x37c1ea8731009a 0x1d1400180250e8e 0x7c0068005001e 0x1b1a008c0110002)))))))) (q (q (w 0x3c0068005004a 0x62009c011003e 0x7b42b68397156a 0x442a480030e4e) (w 0x400480250e8e 0x34002800f0026 0x96404c4001803e 0x1d1c39f80110002)) (w 0x34002800f004a 0x1c38080030356 0x1c00f8475003e 0x16)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h14 h15 h28 h32 h44 h56 h58 h59 h64 h75 h76 h78 h79 h92 h96 h108 h114 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u74 := (R (R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92) u108 108)
  have u68 := (R (R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92) u108 108)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1553,(R u79 Z2427 79),Z3546⟩,⟨(R u14 Z674 14),Z1799,Z2681,Z3984⟩,⟨(R Z1037 u92 92),(R u101 Z1998 101),(R u121 Z2938 121),Z4079⟩,⟨Z1235,(R u37 Z2290 37),Z3210,Z1235⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u79 Z1595 79),(R (R Z2484 u80 80) u108 108),Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),(R u68 Z1860 68),(R u101 (R u85 Z2746 85) 101),Z4006⟩,⟨(R u21 Z1078 21),Z2046,(R u121 (R u114 Z2981 114) 121),Z4100⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u14 Z2336 14),Z3262,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R u37 (R u1 Z1666 1) 37),Z2606,Z3774⟩,⟨(R Z930 u66 66),Z1905,Z2823,Z4025⟩,⟨(R u21 Z1130 21),(R u121 Z2096 121),(R (R Z3102 u92 92) u108 108),Z4119⟩,⟨(R (R Z1390 u75 75) u92 92),Z2376,Z3320,(R (R Z1390 u75 75) u92 92)⟩⟩,⟨⟨(R u65 Z449 65),(R u114 Z1752 114),Z2645,Z3900⟩,⟨Z972,(R u37 Z1959 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4045⟩,⟨(R u85 Z1170 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3155,Z4140⟩,⟨Z1500,(R Z2406 u15 15),Z3491,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1577 u15 15) u32 32),Z2437,Z3608⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),Z1811,(R u114 Z2688 114),Z3991⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2016,(R u121 Z2942 121),Z4083⟩,⟨(R u57 Z1248 57),(R u101 Z2307 101),Z3231,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z127 65),(R u79 Z1599 79),Z2488,Z3666⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),(R u56 Z2769 56),Z4012⟩,⟨(R u21 Z1083 21),Z2055,(R u121 Z3028 121),Z4104⟩,⟨(R Z1336 u92 92),Z2343,(R u96 Z3294 96),(R Z1336 u92 92)⟩⟩,⟨⟨Z336,(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u59 59) u179 179),Z3820⟩,⟨Z944,(R u37 Z1910 37),Z2850,Z4031⟩,⟨(R u21 Z1141 21),Z2112,(R u57 Z3106 57),Z4124⟩,⟨Z1447,(R Z2380 u78 78),Z3325,Z1447⟩⟩,⟨⟨(R u76 (R u74 Z501 74) 76),Z1770,(R u56 Z2653 56),Z3906⟩,⟨Z983,(R u37 Z1970 37),(R u57 Z2926 57),Z4051⟩,⟨(R u56 Z1189 56),Z2213,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4152⟩,⟨(R u14 Z1517 14),(R u79 Z2412 79),Z3500,(R u14 Z1517 14)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1584 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3613⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1819,Z2700,Z3995⟩,⟨(R u85 Z1064 85),(R u56 Z2023 56),(R u121 Z2973 121),Z4089⟩,⟨(R u121 Z1268 121),(R u101 Z2320 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u121 Z1268 121)⟩⟩,⟨⟨(R u76 (R u68 Z176 68) 76),(R u96 Z1647 96),(R u114 Z2580 114),Z3690⟩,⟨Z894,(R u101 Z1891 101),(R u114 Z2798 114),Z4016⟩,⟨(R u85 Z1104 85),Z2064,(R u121 Z3038 121),Z4109⟩,⟨Z1358,(R u14 Z2348 14),Z3302,Z1358⟩⟩,⟨⟨(R u68 Z398 68),Z1712,(R (R Z2620 u59 59) u179 179),Z3854⟩,⟨Z956,(R u101 Z1932 101),(R Z2855 u120 120),Z4036⟩,⟨(R Z1154 u151 151),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u57 Z3118 57),Z4130⟩,⟨(R u21 Z1462 21),Z2385,Z3372,(R u21 Z1462 21)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z1775,Z2657,Z3911⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1983 u167 167),(R u121 Z2930 121),Z4055⟩,⟨(R u56 Z1201 56),(R (R Z2220 u75 75) u108 108),Z3197,Z4158⟩,⟨(R Z1522 u32 32),Z2416,Z3506,(R Z1522 u32 32)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1588 96),Z2463,Z3641⟩,⟨(R u14 Z792 14),(R (R (R Z1844 u4 4) u44 44) u164 164),(R u37 (R u21 Z2720 21) 37),Z3999⟩,⟨(R u85 Z1069 85),(R u56 Z2030 56),(R u121 (R u114 Z2977 114) 121),Z4094⟩,⟨(R u121 Z1280 121),Z2330,Z3258,(R u121 Z1280 121)⟩⟩,⟨⟨(R u76 (R u68 Z187 68) 76),(R u96 (R Z1656 u80 80) 96),(R u114 Z2591 114),Z3765⟩,⟨(R Z908 u50 50),(R u101 Z1896 101),(R u56 Z2812 56),Z4021⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),Z3052,Z4114⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2366,(R Z3311 u120 120),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1735 u50 50),Z2641,Z3870⟩,⟨Z967,(R u101 Z1937 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4040⟩,⟨(R u85 Z1159 85),Z2181,(R u121 Z3138 121),Z4135⟩,⟨(R u85 Z1487 85),Z2394,Z3430,(R u85 Z1487 85)⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z1788,Z2667,Z3917⟩,⟨Z1016,(R u101 Z1988 101),(R u121 Z2934 121),Z4060⟩,⟨(R u96 Z1219 96),(R u37 Z2278 37),Z3206,Z4165⟩,⟨(R u96 Z1539 96),(R u79 Z2421 79),Z3522,(R u96 Z1539 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1566,(R u79 Z2428 79),Z3551⟩,⟨(R u14 Z681 14),Z1800,Z2682,Z3985⟩,⟨(R u21 Z1044 21),(R u101 Z1999 101),(R u121 Z2939 121),Z4080⟩,⟨(R u57 Z1239 57),(R u37 Z2296 37),Z3211,(R u57 Z1239 57)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u79 Z1596 79),(R Z2485 u80 80),Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1865 u108 108),Z2753,Z4007⟩,⟨(R u21 Z1079 21),Z2048,(R u121 Z2982 121),Z4101⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2340,Z3263,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 (R u1 Z1672 1) 37),Z2607,Z3811⟩,⟨Z936,(R u37 Z1906 37),Z2824,Z4027⟩,⟨(R u21 Z1131 21),(R u121 Z2100 121),(R (R Z3103 u92 92) u108 108),Z4121⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z2377 u78 78),Z3321,(R (R Z1391 u75 75) u92 92)⟩⟩,⟨⟨(R u65 Z450 65),(R u114 Z1755 114),Z2646,Z3901⟩,⟨Z980,(R u37 Z1960 37),(R u57 Z2923 57),Z4047⟩,⟨(R u85 Z1171 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3158,Z4148⟩,⟨(R u14 Z1506 14),(R Z2408 u15 15),Z3495,(R u14 Z1506 14)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1580 96),Z2439,Z3610⟩,⟨(R (R u14 (R Z696 u10 10) 14) u142 142),Z1813,(R u114 Z2689 114),Z3992⟩,⟨(R u85 Z1060 85),(R u56 Z2017 56),(R u121 Z2943 121),Z4084⟩,⟨(R u57 Z1251 57),(R u101 Z2310 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1634 96),(R Z2511 u50 50),Z3668⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),(R Z2778 u50 50),Z4013⟩,⟨(R u21 Z1085 21),(R Z2058 u120 120),(R u121 Z3029 121),Z4105⟩,⟨Z1341,(R u14 Z2344 14),Z3296,Z1341⟩⟩,⟨⟨(R u79 Z344 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u59 59) u179 179),Z3823⟩,⟨Z945,(R u37 Z1911 37),Z2851,Z4032⟩,⟨(R u21 Z1142 21),Z2117,(R u57 Z3111 57),Z4126⟩,⟨(R u21 Z1449 21),(R Z2381 u78 78),Z3326,(R u21 Z1449 21)⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u78 78),Z1771,(R u56 Z2654 56),Z3907⟩,⟨Z985,(R u37 Z1971 37),(R u57 Z2927 57),Z4052⟩,⟨(R u56 Z1192 56),(R Z2217 u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4153⟩,⟨Z1518,Z2413,Z3501,Z1518⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u96 (R u79 Z1585 79) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3632⟩,⟨(R (R u79 Z774 79) u80 80),(R (R Z1839 u44 44) u164 164),(R u37 (R u21 Z2710 21) 37),Z3996⟩,⟨(R u85 Z1065 85),(R u56 Z2025 56),(R u121 (R u114 Z2974 114) 121),Z4090⟩,⟨(R u121 Z1271 121),(R u101 Z2322 101),Z3239,(R u121 Z1271 121)⟩⟩,⟨⟨(R u76 (R u68 Z184 68) 76),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u114 Z2588 114),Z3703⟩,⟨Z897,(R u101 Z1892 101),(R Z2803 u120 120),Z4017⟩,⟨(R u85 Z1106 85),(R u57 Z2067 57),(R u121 Z3039 121),Z4111⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2356,(R u96 Z3303 96),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z403 u80 80),Z1723,Z2627,Z3865⟩,⟨Z957,(R u101 Z1933 101),(R Z2856 u120 120),Z4037⟩,⟨(R u85 Z1156 85),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3129,Z4131⟩,⟨(R u21 Z1467 21),Z2387,Z3424,(R u21 Z1467 21)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z1782,(R u56 Z2664 56),Z3913⟩,⟨(R (R (R Z1013 u4 4) u28 28) u148 148),(R u101 Z1985 101),(R u121 Z2931 121),Z4056⟩,⟨(R Z1203 u32 32),(R (R Z2221 u75 75) u108 108),Z3199,Z4159⟩,⟨(R u96 Z1527 96),(R u79 Z2417 79),Z3517,(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 (R u79 Z1589 79) 96),Z2475,Z3644⟩,⟨(R (R (R Z802 u12 12) u15 15) u32 32),Z1845,(R u101 (R u85 Z2736 85) 101),Z4000⟩,⟨(R u85 Z1073 85),(R u56 Z2031 56),(R u121 Z2978 121),Z4097⟩,⟨Z1282,Z2332,Z3259,Z1282⟩⟩,⟨⟨(R u68 (R Z190 u66 66) 68),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u114 Z2592 114),Z3767⟩,⟨(R u114 Z922 114),(R u101 Z1898 101),(R u56 Z2813 56),Z4022⟩,⟨(R u85 Z1110 85),(R u57 Z2080 57),(R Z3099 u108 108),Z4115⟩,⟨(R (R Z1367 u59 59) u155 155),Z2367,Z3317,(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),(R Z1737 u50 50),Z2642,Z3871⟩,⟨Z969,(R u101 Z1939 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4041⟩,⟨(R u85 Z1166 85),Z2183,(R u121 Z3143 121),Z4136⟩,⟨(R u85 Z1490 85),Z2399,Z3446,(R u85 Z1490 85)⟩⟩,⟨⟨(R u79 Z656 79),Z1791,(R u114 Z2675 114),Z3981⟩,⟨Z1022,(R u101 Z1995 101),(R u121 Z2935 121),Z4062⟩,⟨(R u96 Z1222 96),(R u37 Z2281 37),Z3207,Z4166⟩,⟨(R u96 Z1541 96),(R u79 Z2424 79),Z3524,(R u96 Z1541 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1571,Z2429,Z3560⟩,⟨(R u14 Z685 14),Z1801,Z2683,Z3986⟩,⟨(R u21 Z1046 21),(R u101 Z2000 101),(R u121 Z2940 121),Z4081⟩,⟨(R u57 Z1242 57),(R Z2299 u173 173),Z3225,(R u57 Z1242 57)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z1597,(R (R Z2486 u80 80) u108 108),Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),(R u56 Z2767 56),Z4008⟩,⟨(R u21 Z1080 21),Z2050,(R u121 Z3026 121),Z4102⟩,⟨(R (R (R Z1313 u10 10) u58 58) u154 154),Z2341,Z3291,(R (R (R Z1313 u10 10) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 (R u1 Z1677 1) 37),Z2610,Z3816⟩,⟨Z941,(R u37 Z1907 37),Z2832,Z4028⟩,⟨(R u21 Z1133 21),(R u121 Z2102 121),(R (R Z3104 u92 92) u108 108),Z4122⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z2378 u78 78),Z3322,(R (R Z1392 u75 75) u92 92)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R Z1760 u66 66),Z2647,Z3902⟩,⟨Z981,(R u37 Z1961 37),(R u57 Z2924 57),Z4048⟩,⟨Z1180,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3168,Z4149⟩,⟨Z1507,Z2409,Z3496,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 (R u79 Z1582 79) 96),Z2444,Z3611⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z1814,Z2693,Z3993⟩,⟨(R u85 Z1061 85),(R u56 Z2019 56),(R u121 Z2944 121),Z4085⟩,⟨Z1256,(R u101 Z2311 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1256⟩⟩,⟨⟨(R u76 (R u68 Z172 68) 76),(R u96 Z1636 96),(R u121 (R u114 Z2516 114) 121),Z3670⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),(R u114 Z2796 114),Z4014⟩,⟨(R u21 Z1086 21),(R Z2060 u120 120),(R u121 Z3036 121),Z4107⟩,⟨Z1353,(R u14 Z2345 14),(R u96 Z3297 96),Z1353⟩⟩,⟨⟨(R Z349 u69 69),(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u59 59) u179 179),Z3824⟩,⟨Z946,(R u37 Z1913 37),Z2852,Z4033⟩,⟨(R u21 Z1143 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3112 57),Z4127⟩,⟨(R u21 Z1452 21),Z2382,Z3327,(R u21 Z1452 21)⟩⟩,⟨⟨Z528,Z1773,Z2655,Z3908⟩,⟨Z989,(R u37 Z1972 37),(R u57 Z2928 57),Z4053⟩,⟨Z1194,(R (R Z2218 u75 75) u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4156⟩,⟨(R u14 Z1519 14),Z2414,Z3503,(R u14 Z1519 14)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u96 Z1586 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R (R (R Z1842 u4 4) u44 44) u164 164),(R u37 (R u21 Z2716 21) 37),Z3997⟩,⟨(R u85 Z1066 85),(R u56 Z2028 56),(R u121 Z2975 121),Z4092⟩,⟨(R u121 Z1274 121),Z2325,Z3242,(R u121 Z1274 121)⟩⟩,⟨⟨(R u76 (R u68 Z185 68) 76),(R u96 (R Z1654 u92 92) 96),(R u114 Z2589 114),Z3752⟩,⟨Z900,(R u101 Z1894 101),Z2806,Z4018⟩,⟨(R u85 Z1107 85),(R u57 Z2070 57),(R u121 Z3040 121),Z4112⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2358,(R u96 Z3306 96),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z406,Z1725,Z2630,Z3866⟩,⟨Z959,(R u101 Z1934 101),(R u56 Z2862 56),Z4038⟩,⟨(R u85 Z1157 85),(R Z2164 u108 108),(R u121 Z3132 121),Z4132⟩,⟨(R u85 Z1475 85),Z2388,Z3427,(R u85 Z1475 85)⟩⟩,⟨⟨Z618,Z1785,(R u56 Z2665 56),Z3915⟩,⟨(R (R (R Z1014 u4 4) u28 28) u148 148),(R u101 Z1986 101),(R u121 Z2932 121),Z4058⟩,⟨(R u96 Z1213 96),(R Z2222 u75 75),Z3204,Z4160⟩,⟨(R u96 Z1530 96),(R u79 Z2418 79),Z3519,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u79 Z1591 79),(R Z2482 u108 108),Z3645⟩,⟨Z830,Z1850,(R u101 (R u85 Z2742 85) 101),Z4003⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2033,(R u121 Z2979 121),Z4098⟩,⟨Z1288,(R u14 Z2333 14),Z3260,Z1288⟩⟩,⟨⟨(R Z270 u5 5),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u114 Z2593 114),Z3769⟩,⟨(R u114 Z924 114),(R u101 Z1901 101),(R u56 Z2814 56),Z4023⟩,⟨(R u85 Z1111 85),Z2086,(R Z3100 u92 92),Z4117⟩,⟨(R (R Z1388 u75 75) u92 92),Z2369,Z3318,(R (R Z1388 u75 75) u92 92)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z1749,Z2643,Z3898⟩,⟨Z970,Z1957,(R (R u56 Z2882 56) u184 184),Z4043⟩,⟨(R u85 Z1167 85),Z2185,(R u121 Z3144 121),Z4138⟩,⟨(R u85 Z1493 85),Z2403,Z3470,(R u85 Z1493 85)⟩⟩,⟨⟨(R u79 Z660 79),Z1796,(R u114 Z2676 114),Z3982⟩,⟨Z1028,(R u101 Z1996 101),(R u121 Z2936 121),Z4063⟩,⟨(R u96 Z1225 96),(R u37 Z2284 37),Z3208,Z4167⟩,⟨Z1544,Z2425,Z3525,Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1574 u15 15) u32 32),Z2435,Z3602⟩,⟨(R u14 Z687 14),Z1808,(R u114 Z2687 114),Z3990⟩,⟨(R u21 Z1050 21),Z2011,(R u121 Z2941 121),Z4082⟩,⟨(R u57 Z1245 57),(R u101 Z2304 101),Z3227,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z126 65),(R u79 Z1598 79),(R (R Z2487 u80 80) u108 108),Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1875 37),(R u56 Z2768 56),Z4011⟩,⟨(R u21 Z1081 21),Z2052,(R u121 Z3027 121),Z4103⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u14 Z2342 14),Z3293,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 (R u1 Z1678 1) 37),Z2613,Z3817⟩,⟨Z943,(R u37 Z1908 37),Z2849,Z4029⟩,⟨(R u21 Z1140 21),(R u121 Z2106 121),Z3105,Z4123⟩,⟨(R Z1393 u75 75),(R Z2379 u78 78),Z3323,(R Z1393 u75 75)⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z1765,(R u56 Z2652 56),Z3905⟩,⟨Z982,(R u37 Z1969 37),(R u57 Z2925 57),Z4049⟩,⟨Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3178,Z4151⟩,⟨(R u14 Z1510 14),Z2411,Z3498,(R u14 Z1510 14)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1583 96),Z2450,Z3612⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),Z1818,(R Z2698 u120 120),Z3994⟩,⟨(R u85 Z1062 85),Z2022,(R u121 Z2945 121),Z4086⟩,⟨(R u121 Z1265 121),(R u101 Z2317 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u121 Z1265 121)⟩⟩,⟨⟨(R u76 (R u68 Z175 68) 76),(R u96 Z1641 96),(R u114 Z2579 114),Z3689⟩,⟨Z883,(R u101 Z1890 101),(R u114 Z2797 114),Z4015⟩,⟨(R u85 Z1103 85),(R Z2061 u120 120),(R u121 Z3037 121),Z4108⟩,⟨Z1355,Z2346,(R u96 Z3300 96),Z1355⟩⟩,⟨⟨(R u68 Z386 68),(R u101 (R u65 Z1704 65) 101),(R (R Z2619 u59 59) u179 179),Z3825⟩,⟨Z954,(R Z1931 u166 166),(R Z2853 u120 120),Z4034⟩,⟨(R u21 Z1144 21),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u57 Z3117 57),Z4128⟩,⟨(R u21 Z1458 21),Z2383,Z3328,(R u21 Z1458 21)⟩⟩,⟨⟨Z532,Z1774,Z2656,Z3909⟩,⟨Z990,(R u37 Z1974 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4054⟩,⟨(R u56 Z1195 56),(R (R Z2219 u75 75) u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4157⟩,⟨(R u14 Z1520 14),(R u79 Z2415 79),Z3505,(R u14 Z1520 14)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 (R u79 Z1587 79) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3639⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R (R Z1843 u4 4) u44 44) u164 164),(R u37 (R u21 Z2719 21) 37),Z3998⟩,⟨(R u85 Z1068 85),Z2029,(R u121 Z2976 121),Z4093⟩,⟨(R u121 Z1277 121),Z2329,Z3246,(R u121 Z1277 121)⟩⟩,⟨⟨(R u68 Z186 68),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u114 Z2590 114),Z3756⟩,⟨(R Z906 u50 50),(R u101 Z1895 101),(R u56 Z2811 56),Z4020⟩,⟨(R u85 Z1108 85),(R u57 Z2074 57),(R u121 Z3041 121),Z4113⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2361,(R u96 Z3309 96),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z417 1),Z1727,Z2639,Z3868⟩,⟨Z962,(R u101 Z1936 101),(R u56 Z2863 56),Z4039⟩,⟨(R u85 Z1158 85),Z2170,(R u121 Z3137 121),Z4134⟩,⟨(R u85 Z1481 85),Z2390,Z3428,(R u85 Z1481 85)⟩⟩,⟨⟨(R u14 Z624 14),Z1787,(R u56 Z2666 56),Z3916⟩,⟨(R (R (R Z1015 u4 4) u28 28) u148 148),(R u101 Z1987 101),(R u121 Z2933 121),Z4059⟩,⟨(R u96 Z1216 96),Z2276,Z3205,Z4161⟩,⟨(R u96 Z1537 96),Z2420,Z3521,(R u96 Z1537 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1592,(R (R Z2483 u80 80) u108 108),Z3649⟩,⟨(R u21 (R u1 Z836 1) 21),(R u68 Z1854 68),(R u101 (R u85 Z2745 85) 101),Z4004⟩,⟨(R u21 Z1077 21),Z2042,(R u121 (R u114 Z2980 114) 121),Z4099⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2335,Z3261,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z1659,Z2594,Z3773⟩,⟨(R u114 Z927 114),(R u101 (R Z1904 u69 69) 101),(R u56 Z2815 56),Z4024⟩,⟨Z1129,(R u121 Z2093 121),(R (R Z3101 u92 92) u108 108),Z4118⟩,⟨(R Z1389 u92 92),Z2372,Z3319,(R Z1389 u92 92)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R u114 Z1750 114),Z2644,Z3899⟩,⟨Z971,Z1958,(R (R (R u56 Z2884 56) u64 64) u184 184),Z4044⟩,⟨(R u85 Z1168 85),Z2188,(R u121 Z3150 121),Z4139⟩,⟨Z1496,(R Z2404 u15 15),Z3488,Z1496⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z1797,(R u114 Z2677 114),Z3983⟩,⟨(R u68 Z1034 68),(R u101 Z1997 101),(R u121 Z2937 121),Z4064⟩,⟨(R Z1231 u120 120),(R u37 Z2287 37),Z3209,(R Z1231 u120 120)⟩,⟨(R Z1551 u78 78),(R u79 Z2426 79),Z3545,(R Z1551 u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
