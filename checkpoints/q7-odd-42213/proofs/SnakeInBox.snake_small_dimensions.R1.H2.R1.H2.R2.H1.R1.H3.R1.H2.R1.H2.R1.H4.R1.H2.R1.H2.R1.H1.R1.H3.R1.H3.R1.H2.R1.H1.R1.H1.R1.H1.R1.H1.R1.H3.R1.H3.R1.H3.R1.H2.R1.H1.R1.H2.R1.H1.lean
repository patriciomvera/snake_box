import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2595119 : Store4 := (node (node (node (node (node (lf 57349) (lf 128105521160357) (lf 14698602707) (lf 3457321)) (node (lf 110511187370119) (lf 12550840499) (lf 123709890928797) (lf 3285391)) (node (lf 83417800140907063963435012) (lf 1728707) (lf 15638257833) (lf 92369446043676)) (node (lf 51131384569877) (lf 1925327) (lf 3080313) (lf 1925315))) (node (node (lf 872488965) (lf 1053944579064430754) (lf 990909030104334484) (lf 3506487)) (node (lf 112710479093893) (lf 20804157478) (lf 6376087639) (lf 3473785)) (node (lf 117108525670533) (lf 47834058006599) (lf 7315497005) (lf 1335363)) (node (lf 157236471185422) (lf 15906611405) (lf 2089087) (lf 14227955796))) (node (node (lf 7231862348606289805445) (lf 3288719399) (lf 6376104027) (lf 3490121)) (node (lf 7674566190327676371080) (lf 4094124061) (lf 1585320401457348688) (lf 3539327)) (node (lf 5838659603) (lf 127008023044231) (lf 7449976913) (lf 116559507521576)) (node (lf 29140078370853) (lf 16040845519) (lf 3326211) (lf 15772467302))) (node (node (lf 1122313) (lf 3288703017) (lf 6241869909) (lf 3211615)) (node (lf 1220629) (lf 103915929829532) (lf 129757943185572) (lf 85772107743256)) (node (lf 828750302635278484) (lf 8560226109437932765320) (lf 2023651) (lf 15772057652)) (node (lf 2751782919) (lf 123709085556937) (lf 3326229) (lf 2751782919)))) (node (node (node (lf 9518817198302440767492) (lf 8560081976655523119240) (lf 51132995625029) (lf 3309867)) (node (lf 110510650499205) (lf 33538661720085) (lf 1008927827197264028) (lf 3441009)) (node (lf 99516071190675) (lf 46734143692805) (lf 1925227) (lf 109961632350236)) (node (lf 88521223397517) (lf 5436448837) (lf 1007675) (lf 17047249022))) (node (node (lf 2483200005) (lf 7315267629) (lf 1540282755446358086) (lf 3408193)) (node (lf 9961593105863934074886) (lf 101716973658265) (lf 8523604047) (lf 3219847)) (node (lf 7822230220957683957892) (lf 56630687948871) (lf 7449927759) (lf 14362632278)) (node (lf 123705863905425) (lf 5436465223) (lf 210015244632158) (lf 123159664394326))) (node (node (lf 4764803079) (lf 11879702695) (lf 14832853203) (lf 3293515)) (node (lf 7674638256168252833928) (lf 4094009373) (lf 193520556802128) (lf 92368640737296)) (node (lf 118207768879251) (lf 1646665) (lf 202317522370608) (lf 11275165736)) (node (lf 10773132750418740527108) (lf 5436465225) (lf 3514795) (lf 1925240))) (node (node (lf 22541666164741) (lf 401449) (lf 53332555767837) (lf 3440993)) (node (lf 29139004465171) (lf 21475328048) (lf 1892455) (lf 10201096216)) (node (lf 1269787) (lf 647245) (lf 2056371) (lf 13423370312)) (node (lf 88859811084653856798556166) (lf 1008921229322191048) (lf 3473689) (lf 88859811084653856798556166)))) (node (node (node (lf 1597573) (lf 10994736881380318609442) (lf 1531270608053633044) (lf 3391797)) (node (lf 92919001391241) (lf 1387141674136010772) (lf 69825498701915) (lf 3359091)) (node (lf 117110136283283) (lf 13758963909) (lf 1007723) (lf 126454307012636)) (node (lf 8117414157133615939732) (lf 7315497029) (lf 17114816699) (lf 126457259802696))) (node (node (lf 10000343173) (lf 12685025453) (lf 12617996332616565440534) (lf 3522881)) (node (lf 1187857) (lf 8254890043) (lf 123710025162959) (lf 3441021)) (node (lf 47830433718291) (lf 118211393167559) (lf 69826438291535) (lf 1925283)) (node (lf 319523) (lf 7449862223) (lf 2105598) (lf 14362280022))) (node (node (lf 9597689991) (lf 16040452263) (lf 16846151899) (lf 3424597)) (node (lf 3422724115) (lf 4094074925) (lf 1013431976714698912) (lf 109960827043856)) (node (lf 1253401) (lf 1477220814650114056) (lf 1007715) (lf 12080144436)) (node (lf 11342749829) (lf 6510223437) (lf 3326221) (lf 11342749829))) (node (node (lf 40133852274697) (lf 97318390276241) (lf 6241820749) (lf 3539297)) (node (lf 29139004497941) (lf 21475328048) (lf 131407143297191) (lf 117657945423896)) (node (lf 120407060603027) (lf 745539) (lf 1126035161941164210) (lf 14362894422)) (node (lf 1035923583015338118) (lf 5839167571) (lf 3490077) (lf 1035923583015338118)))) (node (node (node (lf 1335443) (lf 1925293) (lf 121510330671253) (lf 3359031)) (node (lf 9887797121270329483268) (lf 846777897163571348) (lf 6510338135) (lf 3375481)) (node (lf 99516071190661) (lf 14295867589) (lf 2056427) (lf 139648446742556)) (node (lf 157231907782670) (lf 15906513101) (lf 208915397443676) (lf 139651399532616))) (node (node (lf 13221601413) (lf 12684992653) (lf 1108003719927611542) (lf 3342661)) (node (lf 10035389090457605750792) (lf 4094124085) (lf 140202699579599) (lf 3383707)) (node (lf 1677910023) (lf 118210990497927) (lf 140203773452463) (lf 98967321215016)) (node (lf 1368227) (lf 14027448463) (lf 3227907) (lf 15772418144))) (node (node (lf 13355835527) (lf 3288719401) (lf 1810525) (lf 3473751)) (node (lf 10403111059) (lf 103915996946589) (lf 1859683) (lf 9664552976)) (node (lf 153933305790472) (lf 128106595147913) (lf 811059) (lf 117659824472116)) (node (lf 6641602578041397330052) (lf 6510223377) (lf 3522833) (lf 6641602578041397330052))) (node (node (lf 84122371432583) (lf 3959857203) (lf 123709890978005) (lf 3408231)) (node (lf 46732801155093) (lf 680003) (lf 9076843046387410583718) (lf 15771828248)) (node (lf 119859250946194) (lf 1794253) (lf 3080313) (lf 15436636262)) (node (lf 1333091880732508168) (lf 5839151123) (lf 3211559) (lf 1333091880732508168))))) (node (node (node (node (lf 548869) (lf 128105521225897) (lf 14430134419) (lf 3522857)) (node (lf 110512261111943) (lf 12148170899) (lf 123709890863261) (lf 3342703)) (node (lf 83418980732527781374738436) (lf 1859779) (lf 128108608430249) (lf 98966515908636)) (node (lf 51131384569869) (lf 1794243) (lf 2056315) (lf 983107))) (node (node (lf 1409359877) (lf 1417261) (lf 120960574849172) (lf 3522871)) (node (lf 918828891648401540) (lf 20804157462) (lf 8523604059) (lf 3506553)) (node (lf 117110136348821) (lf 56630151028807) (lf 130307833036972) (lf 1597603)) (node (lf 88521223381137) (lf 15906480269) (lf 1720444884832075870) (lf 15772319828))) (node (node (lf 1105927) (lf 3288719375) (lf 6376087635) (lf 3162443)) (node (lf 7674638247921714299016) (lf 4094074925) (lf 193520556818524) (lf 83572547584016)) (node (lf 188423) (lf 7896134315035445444742) (lf 7449976881) (lf 117659019165736)) (node (lf 29139809902597) (lf 8781650092566125265038) (lf 3350935) (lf 15436021862))) (node (node (lf 22541666164743) (lf 3288702993) (lf 6241869853) (lf 3318163)) (node (lf 15944596496403) (lf 12819316910) (lf 127558517031076) (lf 10939990040)) (node (lf 828746454143238280) (lf 1044945627757707400) (lf 2023635) (lf 12080578612)) (node (lf 6912548903) (lf 114912724066449) (lf 3375385) (lf 6912548903)))) (node (node (node (lf 1106053) (lf 8560118005452542083208) (lf 51132995510293) (lf 3326251)) (node (lf 92919001325701) (lf 1387141674136125476) (lf 995415378645057692) (lf 3457393)) (node (lf 117108257235091) (lf 11953832472922519257092) (lf 893035) (lf 116558702215196)) (node (lf 103914386186381) (lf 6241787981) (lf 8523833435) (lf 116561655005256))) (node (node (lf 4630683653) (lf 7315234853) (lf 1540282755446358038) (lf 3440961)) (node (lf 113809185431687) (lf 12416614568) (lf 105785658228184424664186958) (lf 3375485)) (node (lf 1237015) (lf 56630687883271) (lf 7449927727) (lf 15033720928)) (node (lf 88521156264080) (lf 6376005711) (lf 9445881521099734106334) (lf 126458199326806))) (node (node (lf 2617434119) (lf 11879702671) (lf 16846135515) (lf 3342667)) (node (lf 1204243) (lf 499757) (lf 141302345474257) (lf 98965710602256)) (node (lf 118207768879239) (lf 40136939708425) (lf 1657385143260282928) (lf 15771959336)) (node (lf 11611218085) (lf 6510223439) (lf 3547567) (lf 17046683755))) (node (node (lf 40133852209157) (lf 3288670225) (lf 6510321741) (lf 3473761)) (node (lf 46731190509587) (lf 2621500) (lf 1612349146651181126) (lf 13087473688)) (node (lf 6107144219) (lf 876621) (lf 1859795) (lf 14227767363)) (node (lf 96218610196615) (lf 941365585509941392) (lf 3490073) (lf 96218610196615)))) (node (node (node (lf 1204359) (lf 1433773) (lf 12544200348022960848916) (lf 3424565)) (node (lf 110511187435657) (lf 103916265447603) (lf 6510338139) (lf 3391859)) (node (lf 86321931657349) (lf 14295834821) (lf 1941739) (lf 10469859356)) (node (lf 8117414155484147122316) (lf 7315628109) (lf 8255283261) (lf 13422649416))) (node (node (lf 11074084997) (lf 15906250925) (lf 1108007568553951430) (lf 3547567)) (node (lf 26939175854089) (lf 12685107355) (lf 140202833862871) (lf 3506557)) (node (lf 1677910023) (lf 127007486189767) (lf 69826438291503) (lf 983075)) (node (lf 417827) (lf 14027448519) (lf 2105568) (lf 139652339056726))) (node (node (lf 10134560903) (lf 16040583343) (lf 14967070875) (lf 3490133)) (node (lf 10134659219) (lf 4094074909) (lf 1153045214564941984) (lf 116557896908816)) (node (lf 1261021641035644936) (lf 1477224663142154248) (lf 1007699) (lf 13087703092)) (node (lf 12148121765) (lf 6510223433) (lf 3211535) (lf 12148121765))) (node (node (lf 40134926016521) (lf 97318457409704) (lf 6241820701) (lf 3228003)) (node (lf 46731190542357) (lf 1597507) (lf 9076870068535266394310) (lf 123155503644696)) (node (lf 120409073885339) (lf 12175328519692063703106) (lf 17114783975) (lf 15033172035)) (node (lf 1384489) (lf 6107603027) (lf 3522847) (lf 1384489)))) (node (node (node (lf 1597587) (lf 1532079) (lf 120960574963908) (lf 3408183)) (node (lf 86321394720901) (lf 828761849185206420) (lf 69825498701903) (lf 3408249)) (node (lf 117108257235077) (lf 14295801989) (lf 1941613) (lf 11275624488)) (node (lf 1288081172219478030) (lf 14832738501) (lf 208915397443644) (lf 117661971955796))) (node (node (lf 11074183301) (lf 15906349229) (lf 1108007568553853078) (lf 3342663)) (node (lf 10035389090457605734408) (lf 4094124061) (lf 1144037465621479630) (lf 3408255)) (node (lf 47830433718279) (lf 127007083520135) (lf 1144045712696983758) (lf 11274838056)) (node (lf 1466531) (lf 14966972615) (lf 3252619) (lf 15033368672))) (node (node (lf 11208417415) (lf 3288719377) (lf 53332555817045) (lf 3490135)) (node (lf 12013723795) (lf 103916332548268) (lf 13060772241828601151522) (lf 15771762704)) (node (lf 153933305774088) (lf 128107132035209) (lf 679987) (lf 123157382692916)) (node (lf 1368103) (lf 123709085573321) (lf 3178773) (lf 1368103))) (node (node (lf 92918464454791) (lf 3557187603) (lf 123709890977949) (lf 3424615)) (node (lf 29139004465157) (lf 811075) (lf 9076870068535266164902) (lf 10201530392)) (node (lf 1286173) (lf 1925325) (lf 3080313) (lf 876611)) (node (lf 1333091880732491784) (lf 14430150867) (lf 3375401) (lf 1333091880732491784))))) (node (node (node (node (lf 548871) (lf 128105521160329) (lf 14698569875) (lf 3195179)) (node (lf 84122371432581) (lf 837768498751226002) (lf 121510330736797) (lf 3375473)) (node (lf 83418980840616371454885892) (lf 1613893) (lf 15638012073) (lf 10469531676)) (node (lf 10478164998020038606868) (lf 1053962173398220994) (lf 1040507) (lf 1597560))) (node (node (lf 2483101701) (lf 3288703013) (lf 1761367) (lf 3350935)) (node (lf 918828892453707908) (lf 170427658059798) (lf 6376054863) (lf 3539321)) (node (lf 117110136283269) (lf 56630687899719) (lf 1957999) (lf 13423108168)) (node (lf 123705863938201) (lf 8707854109071898083468) (lf 210015244730478) (lf 14228062292))) (node (node (lf 1543577607) (lf 7449485359) (lf 8255168603) (lf 3195211)) (node (lf 7674638256168252850316) (lf 4094074909) (lf 1585320401457348688) (lf 85771570872336)) (node (lf 712727) (lf 8486430125394151096454) (lf 7315529777) (lf 123156577386536)) (node (lf 10773096719422698307588) (lf 1712209) (lf 3416479) (lf 139653412798566))) (node (node (lf 40133852209159) (lf 401453) (lf 53332555767885) (lf 3375457)) (node (lf 29138736029715) (lf 17047216314) (lf 129757540286628) (lf 92369177608216)) (node (lf 828750302635278472) (lf 1044949476249747592) (lf 2023603) (lf 139650057355316)) (node (lf 6912598055) (lf 123709085556881) (lf 3408153) (lf 6912598055)))) (node (node (node (lf 1204357) (lf 8560118009301034123400) (lf 1531274456545771588) (lf 3391789)) (node (lf 110511187370117) (lf 1387141674136125460) (lf 1826911) (lf 3482023)) (node (lf 99516339626131) (lf 11953868503918561476612) (lf 909419) (lf 117658213859356)) (node (lf 6936696433977169445004) (lf 7315529805) (lf 8523833403) (lf 117661166649416))) (node (node (lf 4630814725) (lf 7315365933) (lf 1540278906820018198) (lf 3473729)) (node (lf 113811198713999) (lf 12416516248) (lf 123710025195735) (lf 3391869)) (node (lf 1677910035) (lf 98530627489893313900199942) (lf 8523735119) (lf 15436374118)) (node (lf 123156108116112) (lf 7449747535) (lf 9445881521099733975230) (lf 14362173526))) (node (node (lf 4764917767) (lf 12819226791) (lf 14832853147) (lf 3375445)) (node (lf 1543675923) (lf 499741) (lf 123709890896033) (lf 9664225296)) (node (lf 83573018345606) (lf 44535120453641) (lf 202317522141232) (lf 11275272232)) (node (lf 99517145063557) (lf 53331750395977) (lf 3383707) (lf 17047576702))) (node (node (lf 40134925950981) (lf 401425) (lf 53332555702301) (lf 3490145)) (node (lf 46732801122323) (lf 21475328048) (lf 1612349146651181094) (lf 109961363914776)) (node (lf 10404369013426366930962) (lf 647235) (lf 1859763) (lf 14228676692)) (node (lf 127004935774343) (lf 1008921229322190992) (lf 3522841) (lf 127004935774343)))) (node (node (node (lf 1335431) (lf 1417379) (lf 1531274456545656852) (lf 3506485)) (node (lf 110512261177481) (lf 101716973625493) (lf 53332690001999) (lf 3539315)) (node (lf 99516339658901) (lf 117111478853765) (lf 1958123) (lf 15771861020)) (node (lf 8117414157133615890572) (lf 14027432133) (lf 8255152189) (lf 15772221512))) (node (node (lf 13221568645) (lf 11611185293) (lf 999917328870719638) (lf 3178821)) (node (lf 44533509398543) (lf 9224227824150620029082) (lf 140202833862863) (lf 3539325)) (node (lf 204823) (lf 113812943986823) (lf 110621361574202983892762670) (lf 1335416)) (node (lf 811043) (lf 14966989007) (lf 3162371) (lf 126458870415456))) (node (node (lf 11208302727) (lf 1450033) (lf 14698569883) (lf 3359063)) (node (lf 10403094675) (lf 4094009373) (lf 1153045214564843680) (lf 117657408552976)) (node (lf 153933305790484) (lf 1477224663142137864) (lf 1007667) (lf 109963242962996)) (node (lf 11611185285) (lf 53331750363153) (lf 3326223) (lf 11611185285))) (node (node (lf 40134926082057) (lf 1466419) (lf 6241755165) (lf 3342691)) (node (lf 29138736029701) (lf 565315) (lf 9076870068535266394278) (lf 126454038577176)) (node (lf 102265051635858) (lf 1695949) (lf 17114783959) (lf 15033983072)) (node (lf 1333091880732508196) (lf 5704933395) (lf 3178789) (lf 1333091880732508196)))) (node (node (node (lf 873787397950718084) (lf 1925295) (lf 120960574963860) (lf 3424567)) (node (lf 95118293082253) (lf 846776247694688404) (lf 6510338127) (lf 3424633)) (node (lf 117110136316053) (lf 7822338331541218279556) (lf 893005) (lf 12080930868)) (node (lf 157236471218198) (lf 15906480325) (lf 208915397312572) (lf 123159530176596))) (node (node (lf 13221666949) (lf 15906218125) (lf 9076798001593970114710) (lf 3424585)) (node (lf 114910844690577) (lf 499771) (lf 1843297) (lf 3441023)) (node (lf 5838675991) (lf 127008023109831) (lf 1076488969238724782) (lf 13087604776)) (node (lf 1859747) (lf 16040714439) (lf 3260675) (lf 139653010145376))) (node (node (lf 13355901063) (lf 401455) (lf 6510321755) (lf 3539287)) (node (lf 12013756563) (lf 103916332548252) (lf 1892579) (lf 9664659472)) (node (lf 101715631349909) (lf 1044949476249747652) (lf 1666398938913718322) (lf 126455917625396)) (node (lf 3154452519) (lf 114912858284177) (lf 3277077) (lf 3154452519))) (node (node (lf 110510650499207) (lf 483379) (lf 121510733455517) (lf 3457383)) (node (lf 46731190509573) (lf 1614019) (lf 9076870067985174806694) (lf 139648178307096)) (node (lf 33537050976269) (lf 1695939) (lf 3080313) (lf 1925187)) (node (lf 128105521160359) (lf 14698586323) (lf 3408169) (lf 128105521160359))))) (node (node (node (node (lf 548883) (lf 6789194545579406164104) (lf 1744981) (lf 3244331)) (node (lf 92918464454789) (lf 1482805) (lf 1008927827197329612) (lf 3408241)) (node (lf 86321931657363) (lf 46734412161093) (lf 128108541313192) (lf 13087506460)) (node (lf 10478164998020038557708) (lf 1679437) (lf 1007707) (lf 17046683715))) (node (node (lf 4630585349) (lf 4094042157) (lf 52232641470535) (lf 3375425)) (node (lf 1171471) (lf 20804059158) (lf 8523604055) (lf 3187075)) (node (lf 6641530511650192507012) (lf 47833655336967) (lf 8523735143) (lf 14228414548)) (node (lf 123705863938193) (lf 1695823) (lf 210015244730462) (lf 139652204838996))) (node (node (lf 2617319431) (lf 7449468967) (lf 14967087323) (lf 3244363)) (node (lf 7674638256168252850312) (lf 499765) (lf 193520556818512) (lf 10939924496)) (node (lf 5838659591) (lf 8486466157489704943750) (lf 202317522370640) (lf 126455112319016)) (node (lf 10773132748219717271556) (lf 53331750412361) (lf 3449251) (lf 983147))) (node (node (lf 13745036271621) (lf 3288670225) (lf 6510321749) (lf 3408225)) (node (lf 46730922074131) (lf 17047216302) (lf 129757942939812) (lf 98966247473176)) (node (lf 828750302635262088) (lf 1044949476249731208) (lf 2056403) (lf 13422362691)) (node (lf 6912532487) (lf 123709085524113) (lf 3424537) (lf 6912532487)))) (node (node (node (lf 1335429) (lf 8560118009301034107016) (lf 1531274456545771540) (lf 3375413)) (node (lf 110512261111941) (lf 1387137825643986964) (lf 53332690034775) (lf 3539313)) (node (lf 117108525670547) (lf 117111747322053) (lf 876643) (lf 123155772080156)) (node (lf 8117288054694580748428) (lf 6241755205) (lf 17114816731) (lf 123158724870216))) (node (node (lf 9463472261) (lf 90673421238059478307602444) (lf 1540282755446259734) (lf 3506497)) (node (lf 113261375774854) (lf 4094124083) (lf 140202833862875) (lf 3416479)) (node (lf 1677910035) (lf 98531217785703672605851654) (lf 8523735087) (lf 1335403)) (node (lf 303139) (lf 6375989319) (lf 9408965512754617893054) (lf 15772336214))) (node (node (lf 4765048839) (lf 11745419407) (lf 14967070931) (lf 3391829)) (node (lf 1812111379) (lf 33538661785629) (lf 141302345474209) (lf 13087408144)) (node (lf 117657878806662) (lf 1477224663142154308) (lf 202317387923504) (lf 139649252048936)) (node (lf 12148088997) (lf 5436448841) (lf 3178761) (lf 17046683768))) (node (node (lf 22541666230281) (lf 97318524493969) (lf 6510321693) (lf 3514795)) (node (lf 15944596496389) (lf 2621488) (lf 1612345298024710182) (lf 116558433779736)) (node (lf 102814874558611) (lf 745551) (lf 1728691) (lf 14362001475)) (node (lf 783718705347707014) (lf 1728595) (lf 3293467) (lf 783718705347707014)))) (node (node (node (lf 1597575) (lf 1532077) (lf 121510330785941) (lf 3522869)) (node (lf 110512261243017) (lf 846777897163571364) (lf 69825498701911) (lf 3252619)) (node (lf 117108525703317) (lf 13490495621) (lf 1925347) (lf 10469965852)) (node (lf 6375530511) (lf 14832771277) (lf 7315628093) (lf 13422755912))) (node (node (lf 11074117765) (lf 15906218149) (lf 1108007568553951382) (lf 3227973)) (node (lf 10035389090457605750796) (lf 1548349) (lf 140202699612375) (lf 3359103)) (node (lf 5838675991) (lf 127008023060679) (lf 140203773452495) (lf 17046986878)) (node (lf 1351843) (lf 16040730831) (lf 3187075) (lf 15033262176))) (node (node (lf 13355786375) (lf 3288719401) (lf 9224371956933029675162) (lf 3424599)) (node (lf 12013707411) (lf 103916399665309) (lf 1153045214430625952) (lf 123154966773776)) (node (lf 1261021641035644936) (lf 110514274869385) (lf 811091) (lf 116560312827956)) (node (lf 12148056197) (lf 5436416017) (lf 3457297) (lf 12148056197))) (node (node (lf 79791760605864921497911300) (lf 434227) (lf 105180088500219139439820828) (lf 3359079)) (node (lf 46730922074117) (lf 581699) (lf 8781695141208057757862) (lf 10201423896)) (node (lf 119857237680274) (lf 1679555) (lf 16577781975) (lf 15435874371)) (node (lf 1333088032240467976) (lf 6107619411) (lf 3309861) (lf 1333088032240467976)))) (node (node (node (lf 1089541) (lf 1925307) (lf 117112082825364) (lf 3473719)) (node (lf 112710479126669) (lf 846777897163456660) (lf 8523620447) (lf 3449251)) (node (lf 99516339626117) (lf 1630279) (lf 892973) (lf 548899)) (node (lf 157236471218190) (lf 13758931085) (lf 208914457788476) (lf 126458065109076))) (node (node (lf 13221798021) (lf 1433647) (lf 1794139) (lf 3457353)) (node (lf 6493974569610265067656) (lf 4094124085) (lf 53332690051153) (lf 3473791)) (node (lf 188435) (lf 118211393151111) (lf 1144045712696787118) (lf 109962437656616)) (node (lf 1351717) (lf 13893165199) (lf 3293443) (lf 15435915366))) (node (node (lf 13356032135) (lf 3288703017) (lf 53332555816989) (lf 3178845)) (node (lf 7748434236364146507923) (lf 103916332482716) (lf 129757943185604) (lf 139647641436176)) (node (lf 720660063086346376) (lf 936859236700815496) (lf 2056439) (lf 12080472116)) (node (lf 56628003282983) (lf 123709085573265) (lf 3293461) (lf 56628003282983))) (node (node (lf 92919001325703) (lf 417811) (lf 123709890928845) (lf 3539303)) (node (lf 46732801187861) (lf 1630403) (lf 15638257865) (lf 10940022812)) (node (lf 51129237020685) (lf 1794255) (lf 3080313) (lf 1597547)) (node (lf 101716705222821) (lf 14295916691) (lf 3424553) (lf 101716705222821))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4619484950851 0x1f4e2f3869f0cd1 0x10aa3eac5850b4d 0x154c20647d787e2) (w 0x195421747d98b32 0x5643edc5e30b9a 0xe7c05147dd8932 0x1f7e24c842e8147)) (q (w 0x10ca3f0c0f90519 0x19523f1c5750972 0x1ae430c47e58d72 0xa8c3f4c5e30fcf) (w 0x1fae07c827702aa 0x1ab23f6c49f0fa9 0x1fc633387ef8d5e 0x1fd626187f38b32))) (q (q (w 0x16923fbc13d02a9 0x73c14e47f98a4e 0x158c2b385aa8ff7 0x65415981788ffb) (w 0x1f942f147ff831e 0xa8a401c42b1003 0x201e2d388058aaa 0x171c2e486bd0c42)) (q (w 0x10aa32bc6570cb6 0x9dc15148098ab6 0x10da406c1451017 0x1ae435b480f8aea) (w 0x204e0a2842c9023 0x195c215481587e2 0x205e1f88145094e 0x10d621a85630875)))) (q (q (q (w 0x107a21dc4b10662 0x206e0928819862a 0x166440ec7ef0d0d 0x3c4146481f8a8e) (w 0x4dc3ef4821858a 0x1adc35c86988fbf 0x47420e48238afa 0x209e3578628904b)) (q (w 0x1adc414c6b90cc9 0x1734348855c9057 0x20b634f86128d23 0x196633e868d0cb1) (w 0x137a417c6af0c9d 0x20a432a48318a0a 0x13e2414c4290cab 0x19bc3364833866e))) (q (q (w 0x184241bc62f106b 0x20d42624839904e 0x20f619b84389077 0x12cc41fc3390869) (w 0x210e35c86269083 0x1c2a422c7e70c4d 0x108a423c703023a 0x47439c4849861e)) (q (w 0x2114177484b8e82 0x17c62e485f0909b 0x213e2be85c90d45 0x198c32448518cda) (w 0x214e10883730c12 0x215608882830531 0x182a42bc3390039 0x1a6a305c2110b86))))) (q (q (q (q (w 0x15f442cc6110d5e 0x21761fd841c90b7 0x211c08a81170ead 0xd8c1ca8364908f) (w 0x2186357861090bf 0x1e1639a87850039 0xbbc421c8430d6d 0x219641c82f090c7)) (q (w 0x1a7242bc2ff10ad 0x21a631588678d3e 0x21b6177886b8af6 0x1044437c82f0d35) (w 0x12b441f48718afa 0x21d60d2815e90e7 0x169a33bc6b90ced 0x1824108458b8b16))) (q (q (w 0x10140b884568c13 0x1ae64378578880b 0x61a43bc8430ff1 0x2114175487988de) (w 0x20b641686b090f7 0x11bc169859d051a 0x1a7c358487d81e2 0x20b6416859c90ff)) (q (w 0x2122440c46f0b39 0xc4c20f4883890a 0x221e13482f0910b 0x22261e2806106cd) (w 0x137a445c31b083d 0xbaa446c3950732 0x21ec150488f8c4e 0x1ab2448c27710f7)))) (q (q (q (w 0x224e1758827904e 0x18aa44ac11302cd 0x138a44bc5ff0d3e 0x172c35a48998626) (w 0x156c146489b8b3a 0x227e0bc8190913b 0x18f2450c2cd05e1 0x228e334863d8d3e)) (q (w 0x1a7c30e48a586a6 0x169c15086bd0c3b 0x173435b87ec914f 0x22a634b85b88d6f) (w 0x7ba455c0090c0e 0x148a456c1b903e6 0x22be26f84e3046e 0x148c1198237041d))) (q (q (w 0x17fe34f85fe9163 0xdcc00488a90c8d 0x1fce3f984c09153 0x1324459c7f10b39) (w 0x173430c82a4916b 0x1866356859a8b9b 0x170245bc2770541 0x6e40f745c18b86)) (q (w 0x22e6337865a8b87 0x18d418548bb8c42 0xdcc32188bd8b6e 0x23062c28598917f) (w 0x230e23480ff081d 0x1322462c5850b39 0x20dc17548c78fe2 0x20a426148c98986)))))) (q (q (q (q (q (w 0x232e449859c9053 0xa3441cc83905d5 0x233e1e984c8919b 0x130a459c8b30985) (w 0x9a417748d18caa 0x1724310880c91a7 0x209c2cd48d58cb6 0x236616382f111af)) (q (w 0x166a46dc8bb0549 0x4dc3ee48dd8a3e 0x18662e286188fbb 0x166a46fc66f0c81) (w 0x172c2f648e18a86 0x1c0a471c15b0bdb 0x154c20748e581e6 0x172435886530b3a))) (q (q (w 0x184e30986150b8e 0x16e62dd85b90011 0x156c2e38651081d 0x184c2ce828d0d62) (w 0x146c0df84e68b77 0xa3c2ad840e8b8f 0x194e15b859c8ca3 0x1ac607c82c70b75)) (q (w 0x180a473c3910b31 0x172c31146038b96 0x172e2e586168c47 0x132230bc8ab0421) (w 0x184c14648a39146 0xb1c07c86138aaa 0xf4c1a746b18d62 0x181e30382109157)))) (q (q (q (w 0x1662474c5590541 0xdca475c40f0aa6 0xb5c11046478c8e 0x209c2cf48ed85b2) (w 0x10342a9859c91df 0x193e2e2864f0d5a 0x1792345c68d0d15 0xa3a478c6110d5e)) (q (w 0x4d43f548f381f2 0x18fe346863e8fd7 0x652472c0f911c9 0x1c436448f58136) (w 0x4d415348f780ea 0xa9c3f4815891f3 0x23f641785e491f7 0x16de2db85b50011))) (q (q (w 0x196c2e48621054d 0x18022e4c13d085a 0x23fe2f4865b8d1a 0x16d600488bd0b69) (w 0x20063fb88010859 0x236c21648bd827a 0x103c47e81549203 0x240e09c815891fb)) (q (w 0x18ac2f3c69f0bcd 0xbbc483c155120b 0x242e18d84e29213 0x562486c55b0859) (w 0x18c2487c2f1120a 0x1614465489b9136 0x171435685989223 0x245624c84c69227))))) (q (q (q (q (w 0xa3448bc5550b39 0x171430886ad1233 0x10bc32a84c68b8b 0x1ab618d84228c23) (w 0x19c248dc3130835 0x185448c48e391c6 0x20dc26449198d66 0x30248fc2ef123b)) (q (w 0x20e41454921810a 0x248e1fd84369073 0x249628f82d10b35 0xb6a490c09b1241) (w 0x9b417642b38566 0x19bc31782f085db 0xbc2336c4c90cda 0x75c14d492784ce))) (q (q (w 0xb7410b82e09253 0xbbc42282a685bb 0x138c1ce84e085c3 0x24ae1d984d0908b) (w 0x562496c62705e1 0x7e4300868d0bd2 0x241e48382f08c03 0x107a432c8650519)) (q (w 0x129c2d3492f87f6 0x23ee09a88fa9263 0x103a499c5270b45 0x14e4110493588e6) (w 0x24e62588432926f 0x24ee20084ad0865 0x14fa49ec30509c9 0x14cc429493f877a)))) (q (q (q (w 0x1a7c34445338a62 0x59c019829a9283 0x129c3ea49438232 0x251e2a884ea928b) (w 0x134a33ec68d0cf9 0x22524a4c4ad08f6 0xc7c27e4895811a 0x21fc34e494b8a4a)) (q (w 0x25362bc859d10ff 0x1f9434c494f8b0a 0xfc42bc842b12a3 0x255641187d492a7) (w 0x21be2bc886f081d 0x7ba4abc51b09c9 0x13e20f7c24d00b6 0x213c320495980ae))) (q (q (w 0x213e35c89348c83 0x107a49ac9510af1 0x20742a7495b823a 0x13f4283481d8b32) (w 0x257e1eb835492bb 0x256a4b0c56d0535 0x1704004496387f6 0x259625984348b83)) (q (w 0x15e24b3c07306a9 0xfc442749698d32 0x25b619d836492d7 0x153434ec9410d39) (w 0x12cc40749418af2 0x34005814e92df 0x25c62938548829f 0x19ea318c6330c61))))))) (q (q (q (q (q (q (w 0x18cc2f9467b8d3e 0x1a7e2c285a48be7 0x1c224b9c2cd0e21 0xe40514709859a) (w 0x7be0dc81ee8147 0x14ea142c1bb0509 0xbfc1a3453b8a2a 0x14f628a853c868f)) (q (w 0xd0a1a2c2ff0689 0xbf418e434385fe 0x6e60dc81f0863b 0x148a0f8c5150a7d) (w 0x6dc0ec45238a26 0x14fe28a893e83b3 0xc320f4c1b103d1 0xbd4185430d85ea))) (q (q (w 0xcb617b832c8617 0x14d2197c2f7065d 0x143c26d45358a1a 0x7160d781c489b7) (w 0x71a0e4c1af0391 0x68c49041af835e 0x24860a282a6838f 0x14ca458c5131161)) (q (w 0x16fc00445338a1a 0x262de80088b7f 0x8ba108c6050421 0x190c1b9422f8c1a) (w 0x181632283728b7b 0xdca306c64906e5 0x19cc26d43738c96 0x136e33a84da8c87)))) (q (q (q (w 0x1572322c6930ab9 0x1abc117455d8d2a 0x19163578644845f 0x17aa2ebc68d0bad) (w 0x18cc2ec45eb8cde 0x16f635385bc8bb3 0x1812108c6a90421 0x1a5c31b46058d52)) (q (w 0x18de34b86428c67 0x177a004c6810011 0x198c2f745df8cc6 0x16fe33185be8bdf) (w 0x1752306c6630c19 0x18942f045d58c4a 0x174631285d08bc3 0x72312c7810039))) (q (q (w 0xc0400e437d86fa 0xbf617e801c8603 0x72321c77f0039 0xbfc00e42f385e6) (w 0xc0e181801c85ff 0x721bbc3770039 0x1cf400e43838706 0x192e3b4801c8c93)) (q (w 0x72331c76d0039 0x1dc400e466f8f12 0x19d63bc801c8ce7 0x72340c6eb0039) (w 0x1d4c00e468d8eea 0x1a56367801c8d27 0xe1200ec7070039 0x1c8c1c2401b8036))))) (q (q (q (q (w 0x4600883848d2f 0x1a5a00bc0170709 0x1cc431243858e62 0x190e39786428c4b) (w 0xc0a179c72105e5 0x6d426d4303837a 0x6d60da863689b7 0x192a31bc71b0c91)) (q (w 0x1c9c33146498e4a 0x198e39b866e8c97 0x19d2337c7290ce5 0x1b8c34046738e5a) (w 0x1a06395868c8ceb 0x1a52346c71d0d25 0x1bfc00e46938d8e 0x1a564ab859e803b))) (q (q (w 0x185a34bc86b05e1 0x70c353c27b04f2 0x1e12354c291051a 0x1f2400880170036) (w 0x1b1e2e286288d5f 0xa8a367c1450545 0xa32375c6c10c46 0x9dc383c57b10b2)) (q (w 0x1cb643482ea8e47 0x46c31b47378afa 0xc943ae473d8216 0x128430647538eaa) (w 0x149c3ae4769894a 0x1dc6136886c8edb 0x1dd616382cd0e05 0x20943bcc3ff05f9)))) (q (q (q (w 0xb3439b477f8846 0x15e434e854e8f03 0xb14175469d87ae 0xfd41f988a88f13) (w 0x2166451835487eb 0x16e22ddc6130b75 0x12442c54613825e 0xf2c1e883728b17)) (q (w 0x228e077815a90d3 0x185a454c4930985 0x14342a4461784fa 0x10c181493f8a16) (w 0x25de13f82a292eb 0x12442614979825e 0x116c454497b88b6 0x39c096815488b7))) (q (q (w 0x25f625b86ae825b 0xa724bfc55b0545 0x242ee4981837e 0x17760f184ee8013) (w 0xbca4c1c49f0b51 0x201a4c2c111024a 0x10cc21c848d0256 0x2626091841c930f)) (q (w 0x10724c5c3310fc5 0x38c2df498d824a 0x26460958436931f 0x13aa4c9c51b0a8d) (w 0xf4426449958a4e 0x142c2868546932f 0x266e1d885469333 0x562309c1390c25)))))) (q (q (q (q (q (w 0x4d4151499d80ea 0x201e4088806933f 0x268633886650c46 0x16624d1c4670991) (w 0x151426449a58a22 0x269e13e86448a8b 0xb044d4c5890b39 0x26b62ba85ae9357)) (q (w 0x10324d7c2450b49 0x16a24d8c2f905ea 0xcdc2194245848a 0x156427749b38aee) (w 0x26de12082a6936b 0x167a4d2c50b1349 0xaf44d449b9844e 0x2600481049353))) (q (q (w 0x13aa026c04d09dd 0x26ee1d781058762 0x1a92026c04b0099 0x15fc0ac89bd8bda) (w 0x16362c685a6937f 0x16020d0c2430341 0xcdc27949c1937a 0x27161fd84209387)) (q (w 0x26224e3c2b705d5 0xfc17e498987f6 0x272e15e82ea9393 0x16b24dcc2291371) (w 0xfec41e49cd8b66 0x17a432d81f8939f 0x56c47f81fa93a3 0xfec091842091ff)))) (q (q (q (w 0x27260db89c893a7 0x10d24eac12b0869 0x12224ebc31f091a 0x1a824ecc41f0736) (w 0xbfa33ec57f0cfa 0xe343ec49db8036 0x97c30449dd8712 0x5c337425784ae)) (q (w 0x97e3d7801b0022 0x225e177889703f1 0x10f24efc63105d5 0x229426449e187f6) (w 0x278e1f9840c914b 0x27962f3862b05d5 0x201a4f3c5d30151 0x18fc1aa48078fce))) (q (q (w 0x20442d3463f8bd2 0x26ce1fd89b293d3 0x10d2196c63b0659 0x19fa4f5c12b063e) (w 0xb34465467f8c46 0x235c17548cb88de 0x27b63f482a691af 0xfa241bc8370985)) (q (w 0x119c26149ef8766 0x27ce23784c293e3 0x27d60dd81b7052d 0x131a4fbc5690535) (w 0x49400e49f98fa6 0xce44ed49fb8246 0x1f9c15149db8662 0x44417f49fd8c4e))))) (q (q (q (q (w 0x28061fd881a93ff 0xbc2501c5870b31 0x23be165851f11de 0x170a4fdc11113f5) (w 0x281627c84f304a2 0xd72503c9a1098d 0xb82504c365006a 0x44420f4a0b83c6)) (q (w 0x283e0f18896941b 0xd7a129c2530a79 0x21dc177453d80a6 0x100c18048778b0a) (w 0x130c41585a29423 0x28562c285a29427 0x1f5250bc09f0329 0x1940ac4a199056))) (q (q (w 0x96e12d82ee9437 0x1daa082c3230209 0x26ec2634a1d9362 0x287e0f282a09377) (w 0x13aa510c1e70549 0xea64dd83ad0752 0x1d9a4ddc8510985 0x288e17b82f5069e)) (q (w 0x10ca512c49d098d 0x1ae44d84a27896e 0x28ae2a9894c9453 0x1302516c2c70b35) (w 0x20d43514a2f87a6 0x28ce1ed84d49463 0x207e2938585103d 0xb9a51ac6450d75)))) (q (q (q (w 0x21ba172c2e50436 0x4640b342e787e2 0x1544ac4a37811a 0x130c32a842a80ab) (w 0x2566189873e8cab 0x28e62bc8a31098d 0x2140b34a3b87a6 0x28fe0408300947b)) (q (w 0xd12520c30512ad 0x18da521c4370776 0xc8c2754a45810a 0x149c2d443238a52) (w 0x58402981668b53 0x22cc2a98654948f 0x231e463859e9167 0x12642bc8a310981))) (q (q (w 0x41c08986369493 0x29361fd84389497 0x13ba527c3130845 0x1c44af4a518cb2) (w 0x29561fb865494a7 0x167a52bc45d091e 0x11ac28e88cf0fe2 0xb2c4dc82f08fe3)) (q (w 0x161441185a49373 0x25e40f2861694b3 0x10ea30bc2a70546 0x11fc00b83db0a7a) (w 0x296e19c84790832 0x110e2208443081d 0x5b252ec13d0859 0x98c0cc86090bde)))))))) (q (q (q (q (q (q (q (w 0x56436682ef0166 0x5b6382871f034e 0xbdc2f7c93514b9 0x3e44384a5f85f2) (w 0x1032530c2f505f2 0x1f9c34c4a638d72 0xa8c533c57d14cb 0x15c2535c27714d3)) (q (w 0x9dc1464a6d89ba 0x106c01e841c94df 0x29ce2f6815494e3 0x202a53ac4671361) (w 0x3541794a77827a 0xbd417b88aa94f3 0xba447085a49157 0x18a435d86ab11c3))) (q (q (w 0x9dc16386450d22 0x29ee2c282fb05f2 0x19742f981450339 0x26c623989b094fb) (w 0x29e620e811b14f1 0x195253ac6b914e9 0x1a444b44a7f8932 0x48418a84229503)) (q (w 0xbe417b88129507 0xf141f38a229027 0x113422a8a78950b 0xa8c4c8876e950f) (w 0x95c43649918d9e 0x250c2ef82a90e76 0x20943b584110202 0x9d413e82770ea2)))) (q (q (q (w 0x5c40d2899105e6 0x1a6c3828623105e 0x5442be87810d4a 0xc3bd871f05f2) (w 0x114c22a82f5000e 0x2cc4f34003889a 0x5640cc82cb0422 0x17cc17589cb136e)) (q (w 0x1a9431886230bda 0x1c7c1b6857d10da 0x2ce09a80050ef6 0x1e0c0b480030dd2) (w 0x1dbc2ba85b08007 0x1c140d284d31026 0x1a6441787e51362 0x1134229857d0d36))) (q (q (w 0x11cc48841718f06 0x5c43b54199859a 0x5a40594171950e 0x5c42efc6e90167) (w 0x204a001c7830006 0x5c62be86990fca 0x2a1c37449438ede 0x1dcc53a876b0166)) (q (w 0x1b32001c7830006 0x24d421649918126 0x14dc19984f293cf 0x73c14f43338ae6) (w 0x126453e4a878552 0x1c1253ec1691026 0x31c10881890576 0x2a404885d30186))))) (q (q (q (q (w 0x131c1e280b50d9a 0xdb42be86a3106a 0x954002877b0e3e 0x90c05382eb044e) (w 0xbbc0b485f3033e 0x9f454040a78c62 0x2a42e982110562 0x90c053873b04ce)) (q (w 0xbac177819f044e 0xbe41b686310be6 0xbec002877b0e3e 0x1a942be400582d2) (w 0x258a05ac005014f 0xb1c17987510636 0xbac1fd880f01b2 0x1daa061c6a50c62))) (q (q (w 0x15f4061818994ea 0x2d4246849f0f0e 0xac44d340b58ee6 0x1dba061c2fb05f2) (w 0x2d63b98a7d016a 0x26520cfc3fb14f1 0x1ddc2be86990cee 0xbdc2ba85770f0e)) (q (w 0x12c4495424385f6 0xdb605087fe8563 0x1df417981770022 0x169c2c18a6c8ba7) (w 0x36406e8437091a 0x261c15883450ba6 0x36415885d281bb 0x160e259896f0866)))) (q (q (q (w 0x1a64311881101b9 0x160c3c3857d0d4a 0x1e0438240dd8486 0x3742d3c1a50b07) (w 0x1c7e0d2817681bb 0x26c495c7710d99 0xc0438f81770ffe 0x37639080dd0806)) (q (w 0x3744c3c0e110e1 0x67c3b582f505f2 0x12c41ed84d081bb 0x5dc08985d2833f) (w 0x21b20cfc19f05e6 0x1cec36685d384ce 0x3640af80970126 0x169c06e819f01aa))) (q (q (w 0xbe417b842c81bb 0xbdc0308350833f 0x204c3b745a785ea 0xc05a80dd1027) (w 0x441794003926a 0x116451440dd8036 0xd7a4cac76b126b 0xaac0b349a7862e)) (q (w 0x29b624085829453 0x2d400189350ed6 0x2d607f828c8007 0x76249ac5770871) (w 0x15dc41e4a79846e 0xbec17b85dc907b 0x21c6438876a94fb 0x267a001c0030bbd)))))) (q (q (q (q (q (w 0x9dc2be86a50c46 0x2a2631186ce8bbf 0x10e2545c3df09a9 0x130a546c4370776) (w 0x10c24d0c1351342 0xe6c20f48d591aa 0x276420e4a8f883a 0x27f64fe82ea93b3)) (q (w 0xbba548c277058e 0x78c45b4a9384ce 0x1dbc0a288d4952b 0x123417c82f70966) (w 0x161451a87d491ab 0xbe424688d50f0e 0x1daa46ac27705f6 0x11fc2114a35902e))) (q (q (w 0xe0018782952f 0x2a66219805d086d 0x234a19fc33f0869 0x16c21c4a9b8c62) (w 0x2a7e29c82e2953b 0x562550c1cf0535 0x94c2d64aa380e2 0xc4c26f42538b56)) (q (w 0x2a9e070828c954b 0x1e0a320c6411155 0x127c3c3417182e2 0x113426180171316) (w 0x1df4547841d08b2 0x1a8c41a818907f6 0x5c43b780030afa 0x1e0c2f6815501c2)))) (q (q (q (w 0x19043b341898dd2 0x1e0c05387830312 0x62635b8698814f 0x29a35bc55514d1) (w 0x57a053c6e9026a 0x22ae17a82f9130e 0x2a020bbc45302ed 0xbec17c8a8184ee)) (q (w 0x10d424680049553 0x1a9432087670672 0x1dbc053814b0afa 0x163c1800302e2) (w 0xd8a053c9430f05 0x159c54c41718676 0x90c54c4aab8abe 0x114c22a8783014e))) (q (q (w 0x5dc08a8750814f 0xce40af843511aa 0x5de04080130296 0x250a121ca671019) (w 0x2cc374871f02ee 0x1dcc05380130f06 0x67a0bbc003000a 0x52c3b7857d12a2)) (q (w 0x1dd4537419f8256 0x1dac08e81170ea2 0x172c0af88ab01c2 0x237c2d3857d0d4a) (w 0x67e0cf857d0d46 0x2cc37480130e3e 0x1e0c05381770ece 0xe00287730006))))) (q (q (q (q (w 0xd7a002c3e109a1 0x2962053c3e10622 0x271c0c840b38a4e 0x15f454486a482ef) (w 0x1e1c4128a3488ab 0x12b4257844f0ede 0x169e08e8a4e889f 0xbac12d80c302d9)) (q (w 0x1c140d386cd026a 0x17cc417841101e6 0x1a9434d86310bda 0xbd4003877b05f2) (w 0x4d4539400786e2 0x37a061c57f0d4a 0x52408482830806 0x10ec439801681bf))) (q (q (w 0xdc633e8a7c82db 0x1f5233ec3ff0839 0x5c06e471f9022 0x1ddc1b8873a81bb) (w 0x3763be80dc86e3 0x5b219fc14b067d 0x2040a58339014e 0x13fc2828370814f)) (q (w 0x1df4053894282db 0x203611e852286e3 0x21ce406816d09cd 0xf6c455c16d06cd) (w 0x75c439804091ab 0xc06f82f30232 0x1374457487386e2 0x5b41b18873068e)))) (q (q (q (w 0x21ce1b888d50efa 0x21ce43983e11155 0x22ae17980df1285 0xdc40018873062e) (w 0x23561ff888490e7 0xdc4439808d1155 0x5dc38243718006 0x18c4417841101e6)) (q (w 0x15f4352869b000e 0x1e00182f505f2 0x138a0bbc407132a 0x1164003487389ba) (w 0x5dc3744007943a 0xbd417c898706e2 0xfec52d841a82ef 0x22ac2f7876e9157))) (q (q (w 0xbe43be82f7130a 0x15ac0b688ae8bdf 0x17bc211888508fe 0x1ba40bb876b0626) (w 0x1dda0bbc77d06e2 0x1e1c27587e3067a 0xbdc2cf894f0a82 0x37438282cd05f6)) (q (w 0x2a3c22c84790902 0x1daa1b8c3fb083a 0x237c5118371000e 0x1dbc41787ef0cee) (w 0x297c34d86990d46 0x372003c1770afe 0x27c22785b1096a 0x63c36684d109ae))))))) (q (q (q (q (q (q (w 0x1c141e283d7034a 0x28744d88a2308b2 0x1a6c351882f11be 0x1c37480030af2) (w 0x5de0bb87670ed6 0x29b441283fb1025 0x5dc2bd86990fca 0x1ba2003c0070dd2)) (q (w 0x21c4070811d0186 0xbd417c800701c2 0xbd417c8986800f 0xbb436641778ed6) (w 0x12b425880dc86e3 0x134424684290ede 0xbe417b8371150a 0x37404f837081bb))) (q (q (w 0x6940c78191056e 0x104422c80ff0e0a 0x20bc3f288df143a 0x1a6435186e90c62) (w 0x15f453086a50d36 0x1d4400182f505f2 0x5de00381770ed6 0x63c15b839f01b9)) (q (w 0xc08b84230322 0x1f9435286310902 0x15f435188df0d32 0x267c37440dd82ee) (w 0x1a94311827701ba 0x37600387510afa 0x37606e81a71255 0x5de257858f08ad)))) (q (q (q (w 0x1e221b8c8610519 0x10a62be86a50c62 0x1c3a880dd0e0a 0x37604689a6800f) (w 0x221a227c2cb11b9 0xf5c2a645ef859a 0x8ec291470584da 0x1e262008a988eef)) (q (w 0x1532003c0070f05 0x1a2c2a5487184d2 0x20f6201883c8a97 0x1322455c12b0545) (w 0x38422c815b1112 0x17b441a88850836 0x1a94351831307f6 0x15f40b6876b0ede))) (q (q (w 0x19043b38a7514be 0x1dbe3c180070ee6 0xbca444c3fb1109 0x222a46ec14b0292) (w 0x10dc46e892b8236 0x123440983fb0aea 0x1a643f2876f0dd2 0x2aa42c287870afa)) (q (w 0x26441b347878f06 0x1e1c26083c507b2 0x19043b3816d0626 0x1dbc37480070ee6) (w 0x15f4351883508b2 0x67c179416d8f06 0x1e0c442831b0ece 0xc06f83fb023a))))) (q (q (q (q (w 0x67e3b786e912c6 0x1e1e00384c30ee5 0x1dbc37481a30b05 0x20fc17945838f06) (w 0xf543b3881b11ba 0x67c26485830d9a 0x1dcc00183fb01be 0x12343b786e9000e)) (q (w 0x15f435188350f0e 0x1a643f288130f06 0x5b43a887830afa 0x1264261400388b2) (w 0x5b61a2843281bf 0x11640018a630ed5 0xe3c182f505f2 0x1e0c00386410ee5))) (q (q (w 0x160e1fd891a833f 0x1dcc53a876b0006 0x67c3b38783000e 0x2172001c7831286) (w 0x18c44e34007823a 0x10da0cfc57d0d4a 0x29e426f46418802 0x2352366c56b09c6)) (q (w 0x2040b246e98216 0x1dae08e829a8ecf 0x1dbe2c288111261 0x1dce0e781090535) (w 0xbaa11ac23503b1 0x2241af4787858e 0x10dc1a08a109027 0x192a40dc577086a)))) (q (q (q (w 0x279a41fc1070226 0x15cc27948dd87e2 0x250e2bb89ce9263 0x284a4a8c0e11541) (w 0x119c32749858b0a 0xf6c1f08016930f 0x265640482a29323 0x269e3f287e7027a)) (q (w 0x289a353c6a70519 0x22024d8c5750802 0x167a440c58505a6 0x2184168828b0456) (w 0x86c16d422b8fde 0x13c21649c78426 0x1a6431187e5054a 0x24824e7c1470d4a))) (q (q (w 0x119c32a484d909a 0x55232ac49907e2 0x27940aa49e79382 0x22961e988a493cb) (w 0x56a508c5eb02b5 0x56a509c57d137a 0x299c1504a1d80de 0x1ccc0d981b11447)) (q (w 0x6ce2b7829a8363 0x270a399c8db0855 0xe441a748db89ba 0x270e1ce831c8723) (w 0x1082513c467145d 0x17342fd4a358626 0x265e232899694b7 0x135a42dc85b0515)))))) (q (q (q (q (q (w 0x52441e4a5f876a 0x298601f831c907b 0x1072536c11b13b1 0xbec0da4a738902) (w 0x136e17d84da836b 0x1dca1d1c3a31019 0x4743bf47738552 0x203613288ee8eff)) (q (w 0x13ea477c5731399 0x1dca27bc4f70ac2 0x11c44ee44fb8506 0x1d3404a86dc8ee7) (w 0x1d340418784939b 0x6c4077898e93bb 0x16d60d885b4931f 0xc941fc81310859))) (q (q (w 0x29e615782a094eb 0x13aa474c8e909d9 0x155c4374a7d864a 0x2a16098842a90df) (w 0x2a860a581490cc5 0x2aa62bc8a310991 0x4a6009800b0251 0x27fa556c3250859)) (q (w 0x2abe20e89ff824a 0x2ac62ba84010879 0x2ace0a0827f0549 0x20bc23888e70819) (w 0x176c08048e78fde 0x28f255ac1b10b6e 0x4240b04ab78232 0xe8c0204ab98292)))) (q (q (q (w 0x2af623787169577 0x15cc27e8515126d 0x297e52f84d2926f 0x4f40a081471569) (w 0x105418483f4957f 0x6c42cb851d081e 0x904123854c9583 0x2b16165859c9587)) (q (w 0x2b1e02d805f0869 0x2b2602980570869 0x2b2e2bb83371275 0x10aa409c3151025) (w 0xcba566c1370942 0x9e43f0432f8c76 0xf941ef80108c77 0x2b3e2b584208fc3))) (q (q (w 0x130a568c13702b1 0x14ca569c4c70716 0x6c435445338362 0x16de0d885b68d53) (w 0x17021fac1b107e9 0x6c42dc45c18362 0x16fe0d885be8b73 0x182a304c1b10c11)) (q (w 0x6c4303460b8362 0x8460d882108c0f 0x95a429c1b110a5 0x6c400442578362) (w 0x184e0d886128013 0x1a9a30bc1b10c2d 0xf1c42941b18362 0x41c08987848d4f))))) (q (q (q (q (w 0x12ee22384ba95ab 0x182246dc4ff11b5 0x76c1034ad78b7e 0x277e4ef86c095b3) (w 0x16dc2e747ed8fda 0x16fc2fb407780ee 0xf4c2a641c5838a 0x4400b86808b9f)) (q (w 0xdca56dc7b90036 0x15b44ab4add8b82 0x52c564815e95bf 0x16f432f847695c3) (w 0xa3401481c488ef 0xeac2a341c58516 0x1a64408852d0b46 0x191a32fc6a10d16))) (q (q (w 0x1342571c495091e 0x2d2572c3a10732 0x46c21140b5858a 0x20bc3284ae7862a) (w 0x1946352869b0b96 0xdec26f8a6109c1 0x2a921bdc5170a26 0x298628b851309fe)) (q (w 0x13ca552c0570685 0x1c52574c4f500be 0x2bae070811512d6 0x254a576c1b50c8d) (w 0x141c26f4aef828a 0x47457587a295e3 0x594069816695d7 0x2506293894095e7)))) (q (q (q (w 0x1fe257ac1e311f1 0x1f9c57a4af78b0a 0x24f60df893c95eb 0x189257cc1e303f1) (w 0x2bee57981650296 0x13bc2e085290659 0x149c4c1432d89da 0x2bfe28f885295fb)) (q (w 0x1a62580c325069d 0x2c0e2be876f8ede 0xd42197c5c1065d 0x156c52e493d927a) (w 0x16c2e14b05854a 0x44c08382fe960f 0x2972083c1a302be 0x1a94311813d12fe))) (q (q (w 0x16ba4bfc6990fca 0x2c2628a85190966 0x188c0f189b50541 0x26d634c86770d4a) (w 0x9ca585c2cb10a5 0xb3438a4b0d83e6 0x161c2308598961f 0x2c4e16387229623)) (q (w 0xa9a58ac07515a1 0x1d40fd4a6794ce 0x2a7602f8a9c962f 0xa2a341c60b0d05) (w 0x14ac4294b19837e 0x2c762c2859a9637 0xa3415180cd0389 0x113c0f38277152a))))))))) (q (q (q (q (q (q (q (q (w 0x188c2c282c7116e 0x1aec3f786c10b96 0x20dc1784b1f95ee 0x2c8613a82a0906f) (w 0x2c8e177890515a1 0x1f5432b88090dd5 0x1bae13488768caf 0x139243bc0590689)) (q (w 0x9e41454b25837e 0x126c29885a2964f 0x168e23089e28a63 0x1342594c4710b31) (w 0x7842dc4b2b87ce 0x15dc46d4b2d8c0e 0x9a443687c891b7 0x15d45844b2f8e96))) (q (q (w 0x2cc60f187c09613 0x130c263845d10d1 0x2cd62c187949667 0x2cde098813b0b81) (w 0x1be42c089a70d31 0xafc2cd4b398f92 0x9d42b84b3b8b12 0xfec491812b0546)) (q (w 0x139259ec5170a32 0xb8c5844b3f839e 0x2d0610e821f1613 0x2d0e165826505d1) (w 0x20443ea8b410f99 0x1ebc3dc857d0d32 0x2cd25a2c7c91672 0x1e8c2618a3b08b2)))) (q (q (q (w 0x1604351883513e2 0x2ce43d787c9168a 0x2ce612e8608966b 0x214a232c4650991) (w 0x11c5824b4584ba 0x2cd2024c13d0092 0x13c2e04b058932 0x278c1828b3e968f)) (q (w 0x2cbc28b85130882 0x1adc4734b2f966a 0xebc02485b90c8e 0x3dc09e8a5d02b2) (w 0x2cd43be850901ce 0x1f9435285ed0c46 0x1d8459783f10d32 0x1be42c0869b105e))) (q (q (w 0x1a942f687f70f92 0x1f2437c87af0b02 0x84610885f88d6f 0xbac4bc82cd0011) (w 0x5540ac80230092 0x188c318877d027a 0x1a643f286a50bda 0x1adc3e486f90b02)) (q (w 0x1a943118a770f5e 0x1f2437c87af0b02 0x1ade1d7834e8bf3 0x9742a18b2910a5) (w 0x1df42848b2f10da 0x1e8a284c7c9089e 0x1f042bb8509167a 0x272c2d28af70a5a))))) (q (q (q (q (w 0x14262c28b35091a 0x142235bc3ab0d6d 0x188c41787ef1022 0x1a9434d86990c62) (w 0x14262fc87c90af6 0x8742848b090f99 0x14262fc87b9043e 0x1cda0f4c21103d1)) (q (w 0x21ac3e44211858e 0x1d842fcc2c705d6 0x127c59a45098a12 0x2c1428446f98a12) (w 0x21ae2d985aa8efb 0x1f343be87af0aea 0x123428a85190df2 0x142628484bd166a))) (q (q (w 0x25a237cc9470ff1 0x2c0c3e4477d900e 0xaa455b8afa960b 0x1b6c3a581a90122) (w 0x14243e4877104d2 0x15ec352863105de 0x2bee3e48b050f5e 0xbaa473c3f111cd)) (q (w 0x1f22582c1a5161e 0x1e1a575c50915d6 0x8443b047878c62 0x2bee3e487b915f6) (w 0x7e2584c1210d59 0x1d2c0ed806104d2 0xdee283837a961f 0x1fc04584fb0c49)))) (q (q (q (w 0xd6427a44fb8a12 0x99c57c87c1126e 0x145410c80930db6 0x142428b821f0e62) (w 0x2a9449b462580c2 0x87c398821906f6 0x101c21285170702 0x15ec3528603161e)) (q (w 0x2be43e0437b8f92 0x189436d857304ce 0x184587837b0126 0x15ec35286030a12) (w 0x1c521bdc74b0f92 0xdec0af81a50f02 0xdee3e48aeb0a12 0x78c192893d03ed))) (q (q (w 0x1e5455284fd0f82 0x144c1c085150c4a 0x144e03084250a2e 0x78c16f898103ed) (w 0x15cc20e87c10902 0x2c3c28985630aca 0x2bac10f821900c2 0x1a8c46f86a50c06)) (q (w 0x7de3a587c90af6 0x1e8a10ccb050a11 0x14241bd815f03ee 0x1a94318821915d6) (w 0x2cc20fbc7c90af6 0x16bc0f782a709fa 0x1d2c28b85150a32 0x78c153437b8256)))))) (q (q (q (q (q (w 0xc7c1bd85730f82 0x1f344a988dd091a 0x15ec352862315f6 0xdee095874b0f92) (w 0x13f402e8a610685 0xe0628b83810a2a 0xe043e081e31241 0xb3448b4381884a)) (q (w 0x12040f18715054a 0x15cc20e87c108b2 0x1e8c58383810ac6 0x1d2c0fb812b06f6) (w 0x1a943118aeb043a 0x1f242bd869b0fde 0x7de3dc8afb0f9a 0x7dc15484fb02cd))) (q (q (w 0x2bac35286310432 0x1f243dc85090af6 0x7dc121876083ef 0x2d043d741f78f92) (w 0x1ee457d87cd03ee 0x8662a884ec83ef 0x214a1bdc5271266 0x5144ca4381875a)) (q (w 0x188c27dc7e50932 0x144e2c086a50d32 0x58a28bc7c903ee 0x27c40fb46258236) (w 0x130a36dc6a3106a 0x1e8c003871588b2 0x145c3d785090db6 0x1d84351883503ee)))) (q (q (q (w 0x14262fc87c90b02 0x26b22fcc2771155 0x145c3d785150a32 0x1f341718509091a) (w 0x142410f821d093e 0x116426441f783ee 0xec41d5854c843b 0x142609b89e6843f)) (q (w 0x10b228ac26910d9 0x145e59b85c10656 0x118428cc5871299 0x1be03781fa8db7) (w 0xebc013834b117d 0x1f5c221842d02ae 0xfc42078411071e 0x1d2e136854e8e63))) (q (q (w 0x1d8628585111459 0x1e56190832515d9 0x1e8e13082590c0d 0x1ebe23884610c8d) (w 0x8d23dcc2bf164d 0xa4201bc4e5006e 0x25da11ac1c1059e 0x7dc11041418282)) (q (w 0xb3e0fb88ec8443 0x423e0c1f7115d 0x7dc00b401183ee 0x6e0fb801a802f) (w 0x29a3e4c1f713b5 0x7dc4c840a783ee 0x7de0fb87e08f9b 0x1f862c4827d0d21))))) (q (q (q (q (w 0x273a455c0110d19 0x5c45548af84ee 0xc1434a48ab8036 0x8ae11581c48d2b) (w 0x2376008801b0c6d 0x22bc07682770455 0x504080422b858e 0x22be04d80408203)) (q (w 0xa2a476c2c70b3d 0xb3417549178aaa 0xcba49ecabf1267 0x1034024834b0c2e) (w 0x10b43f78ac5105e 0x1784080434b87e2 0xa9a080c3730f02 0x5042f0cab5009e))) (q (q (w 0x1b6c1668abf085a 0x10b2080c4a50202 0x5144908141168e 0x1554367461786e6) (w 0x24f421648e791ce 0x1f943528631075e 0x20bc206802b0d32 0xb9c1f885790d36)) (q (w 0xd2e1a58158927b 0x2afc21681410bc2 0x185c22286db059a 0x188c1438003127a) (w 0x1a643f286a50bda 0xfc4417840d0056 0xb9e2bc869b05ce 0xd2e30b84450695)))) (q (q (q (w 0xb9a080c1510201 0x1a6c352862311ce 0x140443942e78af2 0x1a942e5822a8bc3) (w 0xfc434d882f081e 0x39c09e834a8457 0x103401586e7127a 0x4041f8882f081e)) (q (w 0x188c00185150456 0x1a643f286a50bda 0x20bc207840d0056 0xb9c2bc869b07e2) (w 0x1a6c352862311ce 0x89417441018af2 0x71614581c5044b 0x8ae15c82c30c11))) (q (q (w 0x1672145c2cd0e01 0x3fc37342e7922e 0x1b2a1a5c8e50dc2 0x165c2a4440d8ee2) (w 0x214c4db824705d2 0x1b3c4908b4304fa 0x1a8431886230d16 0x12940a285790d4a)) (q (w 0x40422084710006 0x68c3b886d68203 0x1b6e15e87368c2f 0x1422439c1cf0bc1) (w 0x1dc436f48e581c2 0x239e28283628dbf 0x72080c10115dd 0x245e008801b002e))))))) (q (q (q (q (q (q (w 0x239a49ec39906c1 0x6a436248e7812e 0x5c46e4953834a 0x25de295854c91bb) (w 0x1a324c0c25d10d9 0x3dc2e0499181a6 0xbd445f49ad81ce 0x22fe29785a485eb)) (q (w 0xd3a4e7c5b90f5d 0x21cc3df438b8716 0x1d24287850d14fa 0x276e18285150202) (w 0x16d24a8c9510821 0x239c37b45b58056 0x10b418f85b50a12 0x9fc3f2877b06d6))) (q (q (w 0x25444ed8793060a 0x143c288864504ea 0x14543a4869b105e 0x15e434c867707e2) (w 0xdae0a281010ebe 0x51c216804f1241 0x1f94352862306d6 0x51e2bc869907e2)) (q (w 0xadc28480e10ff5 0xaa437b850b0b36 0x1fbc28a87490ebe 0x15fc34d864504ea) (w 0x143c1f88511028e 0xfc454041478202 0x51c080850f0a22 0x51e29f84f48203)))) (q (q (q (w 0xdae38b80f30df5 0x1aba29fc6591559 0xf9435745b588f6 0x294452e465987be) (w 0x17ac45c87308ef7 0x1cc630d8621105e 0x148a32ac1450ca9 0xa7a3fdc23b073a)) (q (w 0x1a3a473c115059e 0xf44e1468f8c62 0x56201ec4e309c2 0xca430840498092) (w 0x13b24a8c4950796 0x2bfa4e1c52b03ca 0x120c00d49db8a3a 0x1a3c1774a5188f6))) (q (q (w 0x29764d688688d1f 0xeb62a783ad0a91 0x29860ab80270821 0x56253ec25d05dd) (w 0xc743e0463f8c7e 0x16d624185b49503 0x2a9625784b50d5d 0x181a55fc335002d)) (q (w 0x1940ab4ac584ba 0x2bb659b837295d7 0x139a1a1c5370685 0x2bbe28281d1062e) (w 0x71257cc3e10d5d 0x2bba0e2c6310b96 0x2aee0e883171576 0x6e2478c8f102a9))))) (q (q (q (q (w 0x2a2432e41b98492 0x2a260478aba8493 0x2aee238846110a5 0x23f2577c3d90991) (w 0x92440a4afb827a 0xcac1948adc8493 0x205613682ee8653 0x9be138826f0441)) (q (w 0x24521eac3d506a5 0x2043c24aff8cca 0xc5c0eb84e2960b 0x2c3e02d84f8960f) (w 0xdee33b881106f5 0x28120a3c14709f1 0x5c32440138026 0x2c12593c01b0022))) (q (q (w 0x92c1394b05811a 0x562139c0c90182 0x9dc05a4b2980c6 0x8ae12e822a816b) (w 0x23d258dc5291635 0x114c0bc48f58226 0x219613b886488a7 0x20fa597c0790f09)) (q (w 0x12dc558483f822e 0x2cc60d48b2a9563 0x2b3217cc2f907e9 0xc55a43f587ee) (w 0xcbe17b832e956b 0x276a17dc2fb0f29 0xbdc19447958a16 0xca62868b1a85ef)))) (q (q (q (w 0x29fa17dc50f05f5 0x142c56049db826e 0xadc09b89068a17 0x27b64f6815494ff) (w 0x42038c07102b5 0x13ba560c3e107b6 0x1a0c29a44ef8cfe 0x19fe12a8ad88a6b)) (q (w 0x4f43bd85591201 0xf6448e88148d07 0x2476042815e8ef7 0x2b3637280f30e01) (w 0x1f9c3f285e70091 0x182a024c6270c56 0x37a56cc26504ba 0x200c0aa4b1b88b2))) (q (q (w 0x4c4478828e9007 0x4c440148f184f6 0x1f6c0aa480387f2 0x2cd63e981548fb7) (w 0x2cf624c8137098e 0x238a59fc03b0845 0x1d450948e380ea 0x2d1e2e088689683)) (q (w 0x8ae175822b05dd 0x2d2604d81210329 0x22625a5c3af065d 0xbba5a6c4dd09fe) (w 0x2ce615d82c91672 0xaee15d82c90c11 0xa42164c5bf0455 0xbf2112c2c3044a)))))) (q (q (q (q (q (w 0xc641c280170036 0x176433842c38636 0x4ec59445d98176 0x27e64fc81589653) (w 0x28c62bc8a31119d 0x40a428c85101bd 0x40e00185b70bb6 0x1b222dbc4af0585)) (q (w 0x13422edc26904da 0xb144fe4b4f87d6 0xedc00b4b5184ee 0x90c3dd4b53872a) (w 0x188c3f289948487 0x26562bf86a50d32 0xb8a27dc7e709f5 0x20225aac213042e))) (q (q (w 0x13ba404c5e30fca 0x13be48082a50aae 0x2b5a341c6830ab6 0x4f43414b5784fa) (w 0x49a5acc1e30d07 0xe141804b5b81a6 0x2d760a28994870b 0x514367855b1559)) (q (w 0xaee15d82ea955b 0x195a236c46d0991 0x199406f4657828a 0x78c1bd4b5f89f6) (w 0x27d64fa871c86f7 0x195a5b0c11d0841 0xf4423644a7894e 0x195e0348b3688db)))) (q (q (q (w 0xd7a451c0691145 0x145c1974abf957e 0x5540ac80e300c6 0x1a643f28b37085a) (w 0xcbe35285ed1146 0x141a216c1170845 0x6fc27284e709ba 0x153c0fd83050a36)) (q (w 0xd24135807312ce 0xf8c1ee88dc92cf 0x130c22f8868966f 0x2ce41754b63898e) (w 0x14141b34b398c1a 0x16e25b2c313012e 0x9c1864b67808e 0x2ce25b4c353069e))) (q (q (w 0x3942e04b3988da 0xc4c1b04b6b81ea 0x264c26f4b6d8a0a 0x2dbe28288989327) (w 0x25fa5b8c0110601 0x8b41784b73864a 0x2dd60d484d0845b 0x19d25bbc11b0d99)) (q (w 0x3944014b79824a 0x4ec195842e9007 0xfe61fc8a8496f7 0xaee0aa898f0575) (w 0x1da2542c1a71655 0x9ac0374769879e 0x336066810280df 0x2cae0eb831b09c9))))) (q (q (q (q (w 0x26625bec4b30865 0xfec4454b7f87a6 0x189604686249117 0x10ca43fc87f0af5) (w 0xb1c4494b8187f6 0x3e40aa4893945a 0x2e164a287589707 0x2cb25c3c49d0989)) (q (w 0x118c0814b2d83ba 0xc2dc86470f5e 0x16942a18a2c8f5f 0x183c2e588110d6a) (w 0x161413b828d10ca 0x108c5bb841a8a87 0x2dde07f88cc90cb 0xfaa2b0c5610f81))) (q (q (w 0x10ca5c4c37906fe 0x28ca5c5c4b10662 0x15ac27e4a338962 0xd125c6c5770866) (w 0x2a2a5c7c3b3002e 0x15d45be4a8b8962 0x56c013841496fb 0x20bc33885ed01ee)) (q (w 0xcf44984b918cce 0x8c0aa4b938a6e 0xcac3414b9582b2 0x26a43034b9783ce) (w 0x11fc20d4b999372 0x9c17c4b9b8586 0x56c20a840f008a 0x29944db4b9d82aa)))) (q (q (q (w 0x2b5a532c86d0afa 0x2e540ac827d008e 0x17b453282a3054e 0x15f4352862312f2) (w 0x15942b78432808f 0xbfc180843294cb 0x192c4e9801c973f 0x2e8622c846708de)) (q (w 0x189a4b3c3d712cd 0xb143f649e993d2 0x16242c387948fdb 0x2e96163828c9747) (w 0x216a5d3c3290a8d 0x2c94148485b858e 0x293c48d80e10ad6 0x16742cd84590a36))) (q (q (w 0x12dc4554ba98626 0x4ac4fe4bab8972 0xe2e1c7838a975b 0xb1c38e81150539) (w 0x1e0439b86ff056e 0x134237fc1b70376 0x15545d44baf87ca 0x67c14e4ba9851a)) (q (w 0x1b8c37f87349763 0x1624180048dc7 0xd1237fc2d30039 0x28ac2074bb38766) (w 0x4dc24c8994976b 0x6f40db8844976f 0x1a3e34785ce908b 0x211627088450a45)))))))) (q (q (q (q (q (q (q (w 0x11ac2cb899b10a5 0x1cdc39787210db6 0x994350868b0882 0x1a9431882ef04ba) (w 0xf4c51d8a310b02 0x85442246db8e6a 0xa72422c1bd036e 0x214c59d871d13f6)) (q (w 0x166415b846f08d6 0x6dc00a81bb0b36 0x1f624cdc72f0e42 0x280a183c3070a3a) (w 0x1f4428b837308ba 0x1fbc3f28a3507de 0x1a6c34c83870742 0x13942be851b0a46))) (q (q (w 0x2d3418987290ce6 0x3d4072864b1112 0x3c00c821501f2 0x1c840de81b7002a) (w 0x1ca228bc0e10e5e 0x3c3c28889176e 0x193a501c0150032 0x280c39384670d2a)) (q (w 0xadc2c0869b0fde 0x1b8c28b871d053a 0x6f40db81bb01c2 0x3c3c286db0e4a) (w 0x166228bc0150032 0x10542a9830512ae 0x6f40db8467081e 0x21a419787288c9f)))) (q (q (q (w 0x154c2c385830796 0x11bc2cc83a10992 0x13944fd851b0a46 0x193c32583131406) (w 0x1a8c41787ef106a 0x141431b85790d36 0x6f40db8215108a 0x1b6c392872f0e42)) (q (w 0x5400c800f0f0a 0x1654383432f8a2e 0x9644cd464f8aaa 0xca42a385490796) (w 0x214422e864f124a 0x1a2c2c18b3b0e52 0x1a841c383a10fde 0x160428d85230d36))) (q (q (w 0xc4c339863709ca 0x6dc10a8b4d16de 0x1b6c3928721037a 0x1e14197868d0a2e) (w 0x193e00a8019001e 0x1a6c41787ef11d5 0x1e8c10f46958afa 0xf2c31986370982)) (q (w 0x139c17a830b0a0a 0x10541f98305005a 0x20bc41a868b081e 0x1a6c35186a10ca2) (w 0x1b6c392872f036e 0x147428d85bb057e 0x193c39384670d2a 0x1e1428b832f0d1a))))) (q (q (q (q (w 0x15f400a8019001e 0x5400c800f0f0a 0x9a447f402d8dc6 0xcbe2408422843f) (w 0x32228bc4b31245 0x16ee18e839f072a 0x148c1d183990191 0x16ee0d385bb09ca)) (q (w 0x3cc327c6b91769 0x743c087848ca3 0x1a560078019002a 0x1ae62398a2b109d) (w 0xab410282030b75 0x3c39b87848b77 0x1a4a36dc0150032 0x141432485bb00e2))) (q (q (w 0x1a942f68151055a 0x27d414e80e10b02 0x6dc0dd8215108a 0xa1c016872b037a) (w 0x6400787850d2a 0x1c636d82b7002a 0x1c40dec4811311 0x1a54371802d0e56)) (q (w 0x192c0918bb0805b 0x1ca40db81bb0202 0x3c00c8785005a 0x2382016c695002a) (w 0x177c34640718b0a 0x3c3c286e3005a 0x16a2007c0150032 0x15dc3c286731046)))) (q (q (q (w 0x662598b9e802b 0x62016c4610b39 0x2a4200cc575001e 0x5a40c841b78256) (w 0x121c0ce81150346 0xb344b185f3122e 0x23240a68671056e 0x10e4246812b0986)) (q (w 0x2b6c5d085750866 0xbf45d0877b0d26 0x6456d830105fe 0x3c1bb838306fa) (w 0x15d40db84388033 0xc0417f80190d1a 0x14742cc4019801e 0xa8c0328b5682d3))) (q (q (w 0x18740ac8b9512f2 0x4d4023419d8bce 0xc1a0ddc2ef04ca 0x1df4331421588e2) (w 0x10e409586af0032 0xdf41bb830105fe 0x54246800f0706 0x5600c8663091a)) (q (w 0x155431189d50545 0x208c2bd87f90d4a 0x198c00a800f05fe 0x15dc33986af0032) (w 0xdf41bb8015173e 0x214a00ac00f0706 0x3dc2df40198646 0x20fc48b446181ce)))))) (q (q (q (q (q (w 0xb4c5d445bb8846 0x2214070883f003a 0x1a6c2e587ef0c96 0xc042bd81010d4a) (w 0xddc1be801504be 0xe0c357800f0706 0x1876007837706fa 0x246c24081271109)) (q (w 0xc043c281010c96 0xddc1be801504be 0xa1c30e800f0706 0xc0417e841a8c3b) (w 0x5412f81010c96 0x3c1c1837706fa 0x15ec35188351636 0x2b6c00a825f0f0a))) (q (q (w 0xe0c1bb837d0c3a 0xdf41c18b27001e 0x19d230ec00f06ee 0xbf44ad841f11ca) (w 0x1a34080864b0602 0xdf400a825f0c3a 0x1876007838306ee 0x19261e5848f15d9)) (q (w 0xdf41c1861d0d5d 0x221a30ec00f06ee 0x2c6c20d4663858e 0x192c18082fd15b6) (w 0x15e435188350202 0xddc1be801504be 0x1a4e3c2800f0706 0x3c438385551299)))) (q (q (q (w 0x1164240801d05a6 0x6fc4ab8a2c8d2b 0xb1c38382910aaa 0xc0c34a842101c2) (w 0x404325830105fa 0x1a6c3f786a50b96 0xdf400a825f0af2 0x1e14007838306ee)) (q (w 0x19ca349c6930cea 0x18dc00782fd10e6 0x15e4349868d16e6 0xddc1be801504be) (w 0x18743c2800f0706 0x17b433a8b150cea 0x5412f85790d4a 0x3c1c1837706fa))) (q (q (w 0x16ea33ac61d0f0a 0x1a322ddc45908c6 0x106c4ad84810dfe 0x1a5624784c08d27) (w 0x16743498adb07a6 0xc0417e85870b76 0x1a6c3f781010c96 0x97c2bc86a3106a)) (q (w 0xe0c1bb837d002a 0x19d430e8785001e 0x96456181f48b77 0x140415786370f2a) (w 0x109c17d86730d22 0x18cc0df8b69064a 0x125457187c109ca 0x1664260851b0a3a))))) (q (q (q (q (w 0xbcc32183030b3a 0x180c34c810105fa 0x237c34d87ef0d4a 0x1a8434586a3106a) (w 0xdf400a825f0af2 0x1e14007838306ee 0xabe30e83d30b76 0x11bc48b883f0841)) (q (w 0xc0417e82af08b2 0x5412f81010c96 0x3c1c1837706fa 0x106a157c6750f0a) (w 0x1e14080864b0602 0xddc1be801504be 0xbce00782fd0706 0x116424086ff0b39))) (q (q (w 0x2b6c4ad868d05e6 0x192c18082fd055e 0x15e434d87ef0202 0xddc1be801504be) (w 0x19d43c2800f0706 0x146c58c84e4855f 0xc0c00e82d30b3e 0x1fbc35285cb05fa)) (q (w 0x1e1400785790d36 0x130200ec2af0aaa 0x20d41e982f38932 0x1e1430e85790d46) (w 0xddc1be801504be 0x2b6a17dc00f0706 0x7441f82fb065e 0x1e14080864b05fa)))) (q (q (q (w 0xddc1be801504be 0x7633a800f0706 0xbf400e895b0d19 0x19d4080864b0602) (w 0xdf400a825f0f0a 0x76007838306ee 0x192c00e84590841 0x5412f87850202)) (q (w 0xc041c1837706fa 0x1a34553800f05fa 0x7422c859516c2 0x172c33a82af0aaa) (w 0x4042bc864b0d4a 0xc0400a825f0f0a 0xe0c17e837d06ee 0x12b454c4015801e))) (q (q (w 0x97e1f18360803b 0xe640ec803306c1 0x7663e084df046e 0x19ba11bc11b083d) (w 0x22157c1090232 0x506001814114ee 0xbee2cf8827110d 0x1fbc1734303859a)) (q (w 0x73c3b242e790c2 0xdde23584c886c3 0x1d44fc4383879a 0xb3431688868843) (w 0xfc59f44278cb6 0x3241dc80be807f 0x165613481f48773 0x13ba2ddc2c71071))))))) (q (q (q (q (q (q (w 0xb0a277c1e3064a 0x206c21c84470776 0x10ca1ddc57707f6 0xf062bb84f30782) (w 0x281230ec0651205 0xcf449c4643961e 0x11e420e464b8aee 0x4e44df467387f6)) (q (w 0x3640c6467580ca 0xb4c14840d981a6 0x11340bc469181e2 0xffc5064693832a) (w 0xb5428f859e8db7 0x1bfe28a87ce8dc7 0xd84383c27710b5 0x1f3c0df86ff0e9e))) (q (q (w 0x63c159819486c3 0xbac2aa889a831f 0x45c539419593fa 0x1bfe25686408567) (w 0x107211bc315046d 0x45c197431588fa 0x3542af8456865f 0xfec33986ff095a)) (q (w 0x9dc07888cc81ab 0x1f541d885a48abf 0x3a402588110f5e 0x27f423a86270052) (w 0x244417585bb119a 0x157c2c2827710f6 0x9dc46640e9859a 0x107401a87788ce7)))) (q (q (q (w 0x12041978a4702ce 0x3540934721834a 0x11e420e8a7116b6 0x95c17740d58802) (w 0x1dcc55442578c1a 0x52421c472588ce 0xdd41bf84888e53 0x1de61da83ec8e5f)) (q (w 0x1df63e483310021 0x111c1da83971155 0x1f2606988888f5f 0x11bc411c8470839) (w 0x2a5a41cc40708b2 0xf7c45543198632 0x120c1b6483f87ca 0x524346436d86f2))) (q (q (w 0x19ec47448458296 0x12b441f467b8c46 0x22aa427c4d309ae 0x213c23d8a8b0906) (w 0x1db452c484f834e 0x216e13e8b2c90a3 0x1af2439c8e3119d 0x19ee2d286c10cf6)) (q (w 0x1a5a130c2610a9d 0x2e6c45546978eea 0x10dc22885708eeb 0x15c206bc0d301ae) (w 0x107c22583bb01b6 0x15dc1fd80d7083a 0x2cd426440d789ba 0x1074538899081b7))))) (q (q (q (q (w 0x1dd423c86ff003a 0xeee2bb83fb0c96 0xa1206bc00d01ad 0x13f42b881f10436) (w 0x2a641a084511756 0xde42bb83fb153a 0x1d545a087388437 0xec4d986e70bc2)) (q (w 0x107c22380e10236 0x86c346831b14e2 0x13741fd871d01ae 0xd0442284388437) (w 0xa162bb868d024e 0xa140858b410dcd 0x13fc01d87390eaa 0xe8426f84e50a02))) (q (q (w 0x2a3c20d80e1090a 0xfec10d88ab0586 0x1084373403b89ba 0x24ac422421b8e72) (w 0x13fc3aa83d30436 0x10cc1e0848d0a02 0xec546833d0256 0x15dc1fd83bb0eb6)) (q (w 0x1e241a2403b89ba 0x21fc460421b9362 0x1ac03285b8850b 0x11641e28aa88777) (w 0x2b2c45543c18eb6 0x29243ad442187b6 0xf1445583db08a3 0x26cc3ac839708b2)))) (q (q (q (w 0x11e422845e18f5e 0xf144d987590bc2 0x10ca228c7af08b2 0x108419b84870892) (w 0x1d5c08087590aee 0x11261cb87af08a2 0x11ec228c7810e05 0x1bfe1cb88ab0bc3)) (q (w 0x180c46f868b12cd 0x160435286a30d42 0x2e143b247758e72 0x140427989310aee) (w 0xedc34c881109ba 0x1b2c3ba85790766 0x11243aa86ff07be 0x1dd61e28a488dff))) (q (q (w 0x21ee37f875b08b2 0x21ec3ac85771701 0xfa44f7837f090e 0x11241cb87af0dfe) (w 0x26c442887648893 0x1df42f083c08dff 0x22aa1e0c3970e3a 0xf041cb83db0dfe)) (q (w 0x2aa43ad43c18892 0xf0622c83c50782 0x21ba094c12915c1 0x2ecc27581290696) (w 0x2bdc3b24129863e 0xca409489b10697 0x1c0c18389ab0dc6 0x10fc23c847b0eae)))))) (q (q (q (q (q (w 0x20bc3d784590ea2 0x204433b869b0fde 0xf043aa85790d32 0x4a626684490eba) (w 0xd2c183c7fd0fc5 0x4a44558b8f076e 0x20441cb87af0996 0x1d741e085790d32)) (q (w 0x1f8c1a541298892 0x27bc1bf848707f6 0x20441cb812907d2 0x1d741e085790d32) (w 0x1dd43ac41298892 0x1a5a1a5c4590252 0x11e441f86cb04da 0x1d5c1a5875b0902))) (q (q (w 0x4a609487590202 0xc1e1db83b3060d 0x1d62094c1290ec5 0xd2e18f87531362) (w 0xd3a1e0c1291235 0xb3403887650696 0x4a41e2841d108e 0x1a94318875507fa)) (q (w 0x1a64408869b0fde 0xc142bd86a311be 0x213a224c7570ec6 0x1d6406a834b0b62) (w 0xc14224834f1602 0xdfc1f58755078a 0x15ec35188df06f2 0x13a43b183fd0782)))) (q (q (q (w 0xff4094841b0eae 0xf1448a40d58eae 0xd2c2c187588697 0x4a42c086a3106a) (w 0xde41f487570ec6 0x35606a875b06fe 0x149c33b88110df1 0x21456886e68697)) (q (w 0x8c405780bf00c2 0x2d24090818f138e 0x267a1e0c00b0136 0x14245ca800901a2) (w 0x17b43118751026e 0x1b9a224c57b0d4a 0x1a3402184491046 0x5ec20281a70782))) (q (q (w 0x17b42c783fd0252 0xfac1f4857b0d4a 0xec3ac837906fe 0x11443ab80d50eba) (w 0x3561ec84c48077 0x10d2026c04d1441 0x94427c43798efa 0x15dc19b84dd09fe)) (q (w 0x16920f8c53b03e2 0x23451f4251900a 0x126c1e384c08783 0x11261a0893487d3) (w 0x13361ff810f1469 0x2114284c11b1115 0x178624988528a77 0x20d416187150835))))) (q (q (q (q (w 0x1d6c2ba8a8d0d46 0x203c25b848d12de 0x1a5e2c0853b07f6 0x10da37cc11710e9) (w 0x2964246876d0aee 0x15ec34c88110faa 0x1a5c3b2853b07f6 0xd2c4eb85a88a77)) (q (w 0x14ec3b1434b9022 0x1a5e22c89ba8a77 0x116424689bb0ec5 0x12c423f88aa8dff) (w 0x107422386ff0eb6 0x116451846ff87f6 0x1d6c3b183130eaa 0xfec20f83fb083a))) (q (q (w 0xe342998a588e2b 0x1d4421a831f069e 0x1d8c2bc86a311be 0x263c12386088a67) (w 0x19d44f388f914b2 0x1d5418285330256 0x1d7c3a88889083e 0x15e435286230dfe)) (q (w 0x14ec373876307f6 0x128c3b68a148a67 0x1fbc40888c10a66 0x1a6c34c82c105aa) (w 0x1c0c3b18579129e 0x22ac1fd864b0eba 0x1c5422c848108f2 0x1a5a299c3fb083a)))) (q (q (q (w 0x217423f875b093e 0x1b9a299c7630a66 0x279c29d8697826a 0x14ec07087630dce) (w 0x18cc18645338a66 0x1cdc11382ee861b 0x18c438ac0470dff 0x94a3a9c5810d4a)) (q (w 0x1d443a9475d8b1e 0x14ec373876d8ebe 0x1ebe0d384d08eeb 0x1dd23fec3c71449) (w 0x14ec3738763026a 0x20165a282ee8eeb 0x172c07f889d1185 0x3fe333882f0ce2))) (q (q (w 0x694006811306d9 0xde01b83a49047 0xa721d2c2cd0e15 0x21160e984e10476) (w 0xbf6271890b05f9 0xbf617e81d70029 0x9ca423c11f0081 0x47c00a4273814a)) (q (w 0x46c1be410d821a 0x11fc46e411f8216 0x4445bc484f88f2 0x228c59485b890eb) (w 0x2e54027814090f7 0x4f44bf87f7054e 0x13e35285ed0c46 0x1a9a28bc5750a2d)))))))))) (q (q (q (q (q (w 0x2b4c26184c708ba 0xba4114859a8d4f 0xe341c8488b8596 0x1a6c3f7838b1182) (w 0xe362bc86a311be 0xe4623c847f0d5d 0xb3417488271189 0x17261f885c89137)) (q (w 0x23d243ac11d10e9 0x100400e489d8346 0x1ca62018728803b 0x2c7a183c4b9060d) (w 0x341b648c394f6 0x10861f0842086db 0x2e62470c0e511e1 0x92c05748e3934a))) (q (q (w 0x1822060c0c90182 0xb9a125c60d117e 0xc1420588ed0b8e 0x63a205c2c70fde) (w 0x4400a40a38146 0x56409c89ac831f 0x11922e3c3bb02b6 0x150426043cd879a)) (q (w 0xc5c2714465942a 0x13fc41948e989fe 0x1f02419c57709ba 0xaf455d48eb8742) (w 0x15d42598a9891db 0x23d62d88a5e91e3 0x19f247fc9df0b49 0x12c4268467d821e)))) (q (q (q (w 0x27a4175490387be 0x5a61c78168922b 0x74418d8acf09c5 0xf6424c8a38871f) (w 0xc1e18384d4922f 0x1df2492c56b09c1 0x11e448d492b800a 0xc4412f493187fa)) (q (w 0x99e133889684bf 0x13745a6831303b1 0xc4449e84de83b3 0x17045718b62926b) (w 0x209249cc0090b72 0x299a412c3fd08f2 0x127459c493d8256 0x1d9e0a58766929b))) (q (q (w 0x255e0a4840312dd 0xc4b3c1350ea5 0x55432b815a92ff 0xdcc43483768caf) (w 0xdde5998495091e 0x262600e833f1155 0xd1645583451275 0x23024c8c26d1141)) (q (w 0x77c276499b88b2 0x78c33d41df8a56 0xaf413e89fc89db 0x12609e80488cf7) (w 0x1f9c3f2890d0545 0x85c11c889e921b 0x28e21187ff0146 0xd1211cc4731135))))) (q (q (q (q (w 0x20fc1f283df003a 0x226e2308608868b 0x139a44fcabb0b31 0x127442949ad8732) (w 0xeec53e88e293af 0x1fbc0aa815901ce 0x19c433386310bda 0x2a6c33849df919e)) (q (w 0xce4049810693d3 0x23ae47584de820f 0x226243dc87b15c5 0x1b362b586cd0066) (w 0x19b6166846f0cd9 0x15642ad853f0bb9 0x29f430344ef89de 0x20345c889df0c26))) (q (q (w 0x1fbc4d486710c62 0x2a8a29fc8cf0cce 0x16ba44cc579137a 0x27c2278c43d09e2) (w 0x116c4e5872513ae 0xdcc2e38646937b 0xf1c26345c7825a 0xf343fe85c6878f)) (q (w 0x44c48e43cd88b6 0x2a4067819a8b8f 0xfe45ca82f68153 0x33e24c87df026e) (w 0x137c27281d10a0d 0x110c015830a8337 0x182c319886913c6 0x130c264880d11c6)))) (w 0x185c981132e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,8302034745000006516893),(3,990910129817165977),(4,207993875794555023565875363844),(7,163),(8,119860593524869),(9,74357498236005667501834387),(10,9798992004),(11,119860593524871),(12,487301963791058882442325576713708761366572),(13,119860593524883),(14,1108009218089869447),(22,1711434934717685820),(27,584376010969011970168549965992),(29,5172564160505018930691251838287924),(30,8560307180278673342613),(31,120960574595205),(35,4464589483685049475094),(36,176477454934023),(38,13209264929291949719559),(39,1697904893911859225),(42,9076843046387410083975),(55,1333088032106160145),(56,1720583986340683836),(59,178283314408939000453610389508),(81,4462669919042437362076052268138640),(83,1013428127148482695),(84,47525377332660031543659090632039858182),(89,8523817063),(90,169330495365149),(96,62871743399174749788635270),(97,8120377364),(102,25388475337674377253666820),(103,6937277362911205783909408464011289),(106,1585320401457348625),(107,8523382168584002486419),(108,6936696433976968110220),(109,3579082725447514112020),(110,936859236700463237),(111,193520556802135),(116,69826102337565),(127,13023838211936069525533),(128,8120885333),(129,25388475337673277540712452),(130,13208332681420103868489),(131,532374972757682964120619630737),(134,99516339626118),(143,7859245309593845407878),(148,121510062096436),(150,153937332346899),(160,767549121592691507540082606084),(163,76775866388575340004229286),(167,14362534021),(180,208915397189701),(182,609136020754357694537387278470),(184,8560329692229227577479),(187,9408852908469007302810),(196,25301082209),(199,981897982155833478),(202,6174507030),(204,8523522077),(205,8707899154963440894085),(206,1042377552306031876766913732630),(207,1548409),(208,1288081173763186710),(215,1315079681179164676),(216,51177427936563469212387987540404125700),(217,950360688592978068),(218,26643054691),(219,1237045),(220,126455716831366),(221,1441218408326119449),(222,1013428127954018461),(226,1072076023511010966559896256518),(227,7674552683927042113669),(228,1315079681447600132),(236,70126220892787780783341736),(239,1612345298024521769),(244,262474118076930293647676858374),(247,105014636109975),(248,1144045711421718729),(251,1013429776952729733),(264,991285),(266,1711554781082394697),(268,1612356293946564646),(269,631423777459952433327421112520),(270,193528878342224),(271,184667377609375752),(272,102266259734690),(274,1441321209106374676),(277,222122824515637),(278,175929175703597),(279,126034501461787381667758092),(282,11363433064927097757716),(283,959382182840967301),(284,69824693010461),(289,123151745474613),(290,1720444882952527919),(292,47834460635186),(293,63473212966838806133918459002341507116),(296,1720545490481561622),(297,77380661420849021262217422),(299,792313664997628419433094922281),(301,21475221521),(303,8560212598639050236040),(304,1657384041869320233),(307,22542538645512),(311,837766848812695697),(313,4219246329085584953432720050028676),(322,69827109421148),(325,92369446215720),(343,7896021699202881994838),(344,8302025743298712887456),(345,1013427028240867481),(349,6491064351629503745803994167164934),(353,119861063303365),(356,96717976576180674074034180),(359,851279847053607069),(366,12685050012),(368,3221536790),(370,2080959),(371,1878051626175340580),(374,21475328017),(377,1585320401323090000),(378,32039854985043498058162180),(379,262474421489161483201370275844),(380,32039670540121858879045636),(381,59379802406953),(382,70126036425336046155350150),(383,896305396087570564),(384,950348591616016516),(385,59379802251293),(387,77380661308245835431665824),(389,4237620761792123569793965656562458196269613114),(390,1787975236655292420),(394,986405430476644500),(396,123709353992340),(398,954875284611965060),(401,1612345298024783945),(404,33551491928950896100589612),(406,59485042142226403696183686003423232004),(407,1013427027301343385),(409,9408884439714182586569),(415,999917328669024391),(417,77077839584549018143350918),(418,4990042282926392593854348961914932),(419,1035945575865442438),(421,1860104853671370855),(432,17047003262),(437,702645112807268373),(438,8301958159064376705157),(440,1878034033519509524),(441,15053020595190753755202),(443,15054128489496455077954),(444,67103426737414140121596054),(445,1860056472005361705),(446,932334193106534532),(448,2251609936497483573855380341899308),(449,193520556679241),(450,65894242622850078675615876),(453,1477231810236194886),(454,572023678297514054),(455,8560280159228584427653),(456,1013431426489106552),(465,1941645),(466,116558702215229),(468,13209454080476299665487),(470,202317387915312),(476,7637744768020833730696),(477,14647043593583743614985),(480,7785431311701242953865),(483,1585320401457242185),(486,871594416375427377095636434969),(490,12101501001654192971784),(500,12987079838376689000521),(506,188022595969049),(514,9224371956933029240979),(517,15385629439321191129109),(518,98965711167540),(528,69823768085966836477624372),(531,19931668509),(532,8120606749),(534,990909029164490905),(538,122060220711062),(541,1013428127551529110),(545,1531276106215890964),(548,1040449725516660871),(551,25502367789),(552,98966516473908),(553,122608030015634),(554,8120885298),(557,193520556793941),(560,14942245541958624911366),(562,115465402853042060278874204),(566,193520556679197),(571,2150173130585465956269840052797468),(595,1040471),(605,1144037465621504206),(614,990909029500035219),(621,27381252195),(630,572024230268166185),(631,3800421132488621236246),(632,42374213577181429352227435052864430230),(635,1071984270166769830),(637,27716755543),(644,118211795427461),(645,6896289161862683844727422874451974),(649,8120967255),(650,991273),(651,1148541614467752086),(652,66526628241468),(657,15906472108),(664,14093884496543895789647),(665,968391029953650740),(666,311994441502579288907440308268),(669,968391029953863732),(670,7674750867053080666247),(671,32040113302515872644481049),(673,69823015329812),(674,1585326998728441905),(677,1914090322020401200),(686,1945622115810689074),(687,32988905840665),(688,135805256958148),(705,120960709206217),(709,210015244525659),(710,210015244501051),(714,162730472685604),(721,186923084324932),(723,990909029500231833),(724,210015244574814),(730,1013431426018943096),(731,9408852910117872058565),(732,1787965337157812228),(733,3557179428),(734,14352044320389790793794),(735,1823994134176776196),(736,1842008532686258180),(737,95668787273862),(738,1878051626175340564),(739,5903665252851260727429),(740,391859901523345433),(741,3547445),(742,227052506890262),(743,1657385142522028080),(744,3350797),(745,8120508433),(746,3350799),(747,3481873),(748,13023761630398553096200),(749,11275468849),(750,1612345298024710185),(751,8120606745),(752,2150175607069564678944540112306220),(755,3449113),(757,3514649),(758,3547417),(759,21475172381),(760,3514653),(761,3547423),(764,20804984885),(767,3449129),(768,1771072099553237975048),(769,3547433),(770,14499618272979467206722),(771,1783483730447679532),(772,1819512527466643500),(773,1842030525603495980),(774,14942340130748496445506),(776,3579091736498750930966),(777,1787965337627713540),(779,8264866510883817201760),(780,229256362557500),(782,153936527040519),(785,3547447),(786,7859218300090709098629),(792,3547457),(795,756685010740740136),(797,11363577188362718978073),(798,3449161),(799,2951807851951399550984),(800,1108007568822427798),(801,74357498236005667501834391),(802,1878068121400131634),(803,14610298737421724516418),(804,17614238573116594117520286645661917188),(805,1040455223410835663),(807,544986138151452692),(808,4464526443736700526617),(809,208919893852252),(810,6510272597),(811,123622995624126564679229460),(812,1013429776952729720),(813,3481897),(815,1697926886695206991),(817,21475270697),(822,53331683049501),(823,963850593599782998),(825,4026966036),(826,66525352632327),(827,3383655),(829,483350),(830,120960574529683),(831,6789163017631221293095),(832,1008886589873487968),(833,463918595072901145),(837,3481969),(838,810728206269186100),(839,60479649685552),(840,1387137824704405529),(841,465521675725580317569332691084),(842,12986944727639021772880),(843,98966247473175),(846,544994933439070225),(847,25636626542),(851,7139670653093635932187386523795500),(852,51177427936563469212387987541813526534),(854,120960574455941),(855,119860593524856),(856,50583239565337),(859,1477232909882040388),(860,544982288182779924),(867,1445706061947772948),(870,574468561313742256951499489417),(871,20804460594),(877,117111143178387),(879,139647641436281),(881,208913383661597),(884,117111478493331),(885,8523669545),(892,8301994186211859808392),(895,21475827757),(898,202317522083857),(899,8120606756),(900,109961632350269),(906,11806461201007570526230),(911,27717001310),(912,68009936495049693761577108),(913,66524480446484),(914,14021056786419528933453),(916,1108003719121936531),(918,3088444),(919,123160135065756),(920,770030744179842629739735072788),(921,3468379744108309430294),(923,991292),(926,7859069664260307075112),(933,202317387923473),(937,544993833457491990),(942,77380661402825826122817742),(944,25502244917),(947,7933005276386017091719),(948,122407650373614629156364354),(949,7859141737249454194841),(950,810714456870035478),(951,25301082199),(952,991249),(953,1711554781082427469),(954,118211795648564),(955,15906472125),(956,1008928926104912016),(957,6510313489),(958,8043748802220925706402),(959,66498779207020608142491780),(960,991261),(962,80273342496888),(963,3547189),(964,1108007568822427783),(970,4021795574920528740398),(977,1783483730447704105),(983,8302034753246813462673),(988,169328750534692),(992,127558517096644),(996,968391031363133587),(998,1013429776953188487),(1000,12618036870511105556559),(1001,2892057),(1002,25636626526),(1003,1540282755446382614),(1004,14021056779272367808580),(1005,3468379737509561810964),(1006,436896997308571656),(1008,227055728476219),(1009,1148536116574019782),(1010,3383639),(1011,3383607),(1012,2547993),(1013,5704687641),(1014,69825498357789),(1015,3416445),(1016,53331481927740),(1017,4501491996077509541968),(1018,549498534677430364),(1019,153937466564628),(1020,210015244730471),(1021,15906414781),(1022,193520556695625),(1023,66498963579883003948712076),(1024,3210102802479491235860),(1025,423386197285609491),(1026,792313664997628419433094922284),(1027,227057674731542),(1028,1265563178176503830),(1029,20804182038),(1030,753709),(1031,1148539965200285846),(1032,3383679),(1033,7859249834636969386117),(1034,2621457),(1035,8523538517),(1036,959382182840926341),(1037,8523395679379461947524),(1038,549498534341771312),(1039,572016533216919632),(1040,1387137825643929625),(1041,1013422626637553797),(1042,1013430326977274009),(1043,3121473),(1044,3579091739247999860806),(1045,3137889),(1046,169882734526524),(1047,3416405),(1048,1062973770363863209),(1049,127008023060646),(1050,3514721),(1051,436900847075950640),(1052,7859258815441166639156),(1053,1932097572764876880),(1054,1040449724912705683),(1055,8302016732799110881332),(1056,9408852905719019782279),(1057,3137857),(1058,8560307163234766790804),(1059,59244043621148172366184581),(1060,990909029768831124),(1061,6198795141428650868776),(1062,5838864422),(1063,8302030245798761267240),(1064,1035926878865530932),(1065,262470492037476332793191841836),(1066,959370087072440467),(1067,7933005284632488460420),(1068,3579082725450735714312),(1069,262463237486290336104581316612),(1070,120960709206164),(1071,1044947826982305928),(1072,3416373),(1073,3137584),(1074,70125815064415409186078873),(1075,3449209),(1076,15053020599039849799746),(1077,9408965512754617909470),(1078,991280),(1079,544989986912116756),(1080,202317522141225),(1081,3579082721600297181204),(1082,959366236432547864),(1083,1035941177416278159),(1084,10478187516018175410188),(1085,381133865190024195672912568119749062631442),(1086,4501442432289399349273),(1087,3121273),(1088,1711437683899146269),(1089,959379434061930644),(1090,117112082866324),(1091,21475328041),(1092,118211795820692),(1093,208928685113389),(1094,127558517137613),(1095,3375164),(1096,4026966054),(1097,8188166197),(1098,7416419867934143488133),(1099,26391030841352),(1100,544975688764145681),(1101,2150145887743171632728846970822662),(1102,8117414155484079988869),(1103,63140804521182237622882293568648888364),(1104,21475229725),(1105,1261030437598470149),(1106,436899746289336328),(1107,572024229193990182),(1108,193520556802139),(1109,981897982156111924),(1110,95668719894569),(1111,59243416400319521383055493),(1112,8744801638214412869768),(1113,3579091739247999680534),(1114,549492487027818556),(1115,20804182054),(1116,3514711),(1117,2810167),(1118,391858252255797268),(1119,210015244730415),(1120,208915732987996),(1121,8523669557),(1122,208915732856892),(1123,486442092244631612),(1124,53332622934076),(1125,8188076061),(1126,32988906012692),(1127,193520556802121),(1128,188572754493532),(1129,2621481),(1130,117111478452371),(1131,8188166204),(1132,67077457485872),(1133,130857387614409),(1134,981897982156013608),(1135,3514697),(1136,391842307055493139),(1138,81921737154585),(1139,55617266207344130883035289),(1140,1040455772226748549),(1141,127558517235908),(1142,262471398990104467996462661676),(1143,9408965504507341160638),(1144,1148541614467727495),(1145,11363577184513824161817),(1146,1144038015175876768),(1147,756683907134595081),(1148,20804059161),(1149,2550341640),(1150,3394583760612538630164),(1151,69827176546364),(1152,3210102802481169088534),(1153,8302025743298712567953),(1154,2629913),(1155,270242367599198228),(1156,26389956968468),(1157,1044959372659425413),(1158,227054990180374),(1159,270242367599198216),(1160,8523579452),(1161,229256362557532),(1162,69827176415292),(1163,66526963752977),(1164,1927591222076416020),(1165,120960574963913),(1167,53332488618032),(1168,20804460582),(1169,1108007568553975958),(1170,129757943062692),(1171,175925887311889),(1172,828761849185075333),(1173,4564091872093458728512109260570781),(1174,27649343536),(1175,118211795779732),(1176,123709756711113),(1177,2621469),(1178,8560307176430450032776),(1179,631419243840446821342454792354),(1180,3925075450783618377343316166826187305271738372),(1181,1108009218089869510),(1182,10134429734),(1183,24696938544),(1184,572023680042401840),(1185,1040449725718405270),(1186,25636626519),(1187,1612356293946564678),(1188,9445746396066401747101),(1189,9076838540034976899143),(1190,871606505633623528886082486301),(1191,69827109290044),(1192,463924093772226582),(1193,1013398437112283152),(1194,8523817054),(1195,1148541614467260563),(1196,959375033800130600),(1197,959382182505652377),(1198,609138439011874827515152629926),(1199,1477220814515478536),(1200,1022418282630906004),(1201,968391031027835033),(1202,1148541614467629206),(1203,66527567560729),(1204,3375225),(1205,544983389372129300),(1206,8560329696077853819015),(1207,1148541614467727510),(1208,1657394489109307440),(1209,126454307012669),(1210,124804368728071),(1211,1657381293090275375),(1212,20803952659),(1213,1585336894333083733),(1214,9408843898520101027960),(1215,8121040921),(1216,991279),(1217,210015244632161),(1218,572017632325910620),(1219,1878054376632254524),(1220,4990029902619305352811633024491572),(1221,1148536116574019785),(1222,990909030104211589),(1223,14942159953224739758086),(1224,21475074065),(1225,13577848597621748121680),(1226,66526762426390),(1227,193520556744781),(1228,24696938576),(1229,208922041376876),(1230,1261048030589820950),(1231,20804157465),(1232,572010485298987033),(1233,193520556744784),(1234,25502244956),(1235,227055460081689),(1236,25502122043),(1237,208913383776285),(1238,1044950026273980580),(1239,1720444884831576111),(1240,140202431144134),(1241,1040453574143418569),(1242,207264854622249),(1243,170427591024662),(1244,208928684867629),(1245,66526963810396),(1246,517287690648452584203364948306997381808172),(1247,66522131382280),(1248,2302073),(1249,196819494387759),(1250,990910129817288852),(1251,12685050031),(1252,108312969494662),(1253,2621499),(1254,905298849701363728),(1255,262471398990104467993576652804),(1256,1265537886321950728),(1257,8117535783463230546077),(1258,122060220710935),(1260,8265123246852728389780),(1261,436899747228958745),(1262,7416248718502241697832),(1264,9076798001594171441302),(1265,1531274456948449348),(1266,32987026735124),(1267,66522131382292),(1268,2891817),(1269,122060219670551),(1270,20892398829588),(1273,193520556818461),(1275,1130504673687797908),(1278,4026941462),(1279,7859209291242790887558),(1280,968391031363379333),(1282,74357498236005667501834374),(1283,572010485298888726),(1284,1044949476249747589),(1285,56628070391830),(1287,56628070391816),(1288,235846922043400),(1289,66522131365896),(1291,66498484090639526938181777),(1292,23690469470),(1293,1261048029516054535),(1294,1261030437329993745),(1295,170431214927919),(1297,8120582182),(1299,1585320401457291337),(1300,6641584559244035915912),(1303,1585320401457348681),(1304,66526963793993),(1305,9445746393866841956512),(1307,7416419879479216906373),(1309,66526963810377),(1310,6789122479188067098757),(1312,124255820685381),(1313,609136020496080754009288392838),(1314,50780529785106249844572200),(1315,828750302635262087),(1317,6198813158030546354216),(1318,1108003720128938134),(1319,120960574890132),(1320,1013431426018943123),(1321,1477220814515544081),(1322,3579091739248268337174),(1323,53332421566486),(1324,8523817070),(1325,163280832479254),(1326,2150175605558665681361281499701254),(1328,841883854657747412419073966085),(1329,544986138151632964),(1330,122060220711091),(1332,8120582166),(1333,8120606742),(1334,67707889638217550969118853),(1335,169328817643540),(1338,12618036865012607426579),(1340,170428396429350),(1343,851228161550262292),(1344,8560307180278942072964),(1345,990909029500035205),(1346,8302034753246343700625),(1347,846776247090618516),(1348,110512261202053),(1349,9445746393866841620625),(1350,1108003719927685270),(1351,117112082899092),(1352,434198),(1353,21475172369),(1354,170431214952489),(1356,1108007568553951367),(1359,1148549312122708154),(1360,9371914347487110922366),(1362,1148541615004549240),(1364,66526963794000),(1365,138003609215111),(1366,1540401503775940681),(1367,66498779337645340180627590),(1368,1148538315932745878),(1369,170430141087763),(1370,15717068780756244143063044),(1371,6789217058628868120709),(1372,7932928713543084351635),(1373,262471398990104467996261335084),(1374,85769960824925),(1375,65894131933376791251583111),(1376,1013429776953188485),(1377,202315508604967),(1378,1783483730447704108),(1379,122060220457095),(1380,122060220211335),(1381,1040455223679312073),(1382,6198808653876867432469),(1383,1022438075987951764),(1385,193520556818509),(1386,707149264137011320),(1387,262463237744553761983627837444),(1388,224857241894961),(1389,1008926177124515936),(1390,262470492037476332790507159556),(1391,107764153352301),(1392,8191322730618124664967),(1393,119687567288493311217205314),(1394,1067476821644779680),(1395,990909029500002437),(1396,9076870068535266394247),(1397,10330505457795518857223),(1399,193520556802065),(1400,8707899154963440894120),(1401,828750302635253896),(1402,227056063684633),(1403,25636626535),(1404,8302016732800856170616),(1405,3394592769464886042644),(1406,210015244574817),(1407,226505905594448),(1408,12101528030949210136644),(1409,8523817047),(1410,905307647540011128),(1411,1044959371854258309),(1412,120960574529669),(1413,262470492037476332793393266734),(1414,97318457409577),(1416,208914457780309),(1417,8120606740),(1419,10920801280799883427865),(1422,208915732987964),(1424,20805214246),(1425,47831977238536),(1426,129757540286501),(1428,1261055727171215367),(1429,1062973771169046661),(1431,5645361291824506896504),(1432,8302034753246343667857),(1435,8043721778971679006760),(1436,871606505633623526136498110493),(1438,436896997979660308),(1441,2621485),(1442,262470492037476332793191866412),(1443,262472608100405034158728986628),(1445,30831113605845255811284996),(1446,127007888842916),(1447,557140121178904981742852243600),(1448,3557007382),(1449,1076480171736342663),(1450,1564845),(1452,463918595072925721),(1454,8120942679),(1455,6510313559),(1458,959381083329470617),(1459,14647012053542475210756),(1460,99143871076905710380458054),(1461,15089733919008555704326),(1462,7859249834636969582728),(1463,1017930627264356516),(1464,65894242622850079749456006),(1466,8302034753246813429905),(1467,382838957232504861),(1469,12618036868861837647879),(1470,1148541614467727558),(1471,202317320953929),(1472,1108007568553976006),(1473,1261054628464893974),(1475,1585320401323032655),(1476,120410550632592),(1477,9076811512392852299977),(1478,8781690632659889864870),(1479,8486484173537817460935),(1481,9408884439714182652111),(1482,153933305790469),(1483,56630687506439),(1485,8302016735000147902669),(1486,6896712543703496560642099014475796),(1489,554002682785316910),(1490,169328347856916),(1491,7464194160325460987491691713216556),(1494,10133930034),(1495,8302034753246612160657),(1497,1035942826683719814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595119,get4 s2595119 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595119 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x762130c51f04c1 0x25a43b141d989fe 0xfe427d875a87f3 0x1a8c41a84c287f3) (w 0x1d8c319c57d08ce 0x1f7c3ba87568fbf 0x1f7e1fc87590eb6 0x214c09a89b705dd)) (q (w 0xfe43ba875891c7 0x116c47147758eae 0x1c944dc89a30756 0x1d443af84671352) (w 0x188c31886e70fbe 0x1a6c3f7882f0d4a 0x1dd42be86a3106a 0x20ca3bac7630eb6))) (q (q (w 0x26e44de47df83b6 0x1d5c3a8875f08ce 0x1fbc41786a50c62 0x15f435188350d36) (w 0x1d643ba853b1302 0xfe63b1875b07f2 0xa9a29dc3fd0839 0x188c0f189b513d6)) (q (w 0x4e4575475b8d4a 0x204410a824a8eeb 0x12a4251882f0fde 0x1a6c34c82c105aa) (w 0x1d542bc894f12aa 0x16143b187510ebe 0x4a429d424b88e6 0x1d8c3ac81010eae)))) (q (q (q (w 0x19f40d280a28583 0x1a9431889910e06 0xb0441f86cb0af2 0xfe43ac81010eae) (w 0x1d8a051c1290ec6 0x28c08b812988a2 0x1d8c3ac81010eae 0x1a9431889908147)) (q (w 0xb0445542d58af2 0x1d5407083e107b6 0x4f41fc88990fee 0x15f435285ed0eb2) (w 0x28e3b180a30dce 0x20fc1f384af0075 0x1d6408080a30d96 0x1eba01dc3f90ec6))) (q (q (w 0x1d5c22880a38902 0xec1fc87590202 0x12345ae403b8ec6 0xee3b187590076) (w 0xb0636587710ec5 0x1d8a01dc7650076 0x2d9c1a944518eda 0x24ec346831f003e)) (q (w 0x9f441f86070f12 0x2d0c3658ac304fe 0x255c3b882a70546 0x237c34584510dce) (w 0x1a8c35086310c46 0x10843aa857b0d4a 0xfe425987510ebe 0x1d8c3b2803b0aea))))) (q (q (q (q (w 0xf9c1a24421878a 0x1d9401d857507f2 0xd163b18421081a 0x2492206c37f0eb9) (w 0x7fc10187e30a46 0x3241df82ab04e2 0x44c04d81c702ce 0x2624455868d010a)) (q (w 0x1344094848308f6 0xfe425989570352 0x7fe3b2803b0aea 0x1d7c0ff87530dcd) (w 0xb041a287630ea2 0x141a160c13503ff 0x1f040b0815f040a 0x22ac18280e1067a))) (q (q (w 0x11642418a63081e 0x6943b185170eae 0x15d4259864112ca 0x4ac4b7856b07de) (w 0xfe43b2803b03fe 0x5941008738840b 0x18403984df09ca 0xd4c3658ae5072a)) (q (w 0xac41e2883f1156 0x15ac18f820509a2 0x6944b789650c82 0x15d425982c10dce) (w 0x237c34d882f0692 0x4ac3b1857f0d46 0xfe43b2803b03fe 0xfe40d286968403)))) (q (q (q (w 0x8061008754840b 0x804320892b12c9 0xfe4259871d040a 0x4ac3b2803b0aea) (w 0x24f201dc12903fe 0x1d8c5c6843503b6 0x123438f41298a4a 0xec2bd81290d32)) (q (w 0x1dbc3ac41298ec6 0xec2bd812903ff 0x296401d41298ec6 0x1d8c42887630252) (w 0x7fc2bd41298076 0x13420ffc03b0ec6 0x8061e285411336 0x102411387e11575))) (q (q (w 0x14bc58e88c10a9e 0x11417c42058a5a 0x1e5413e87e10546 0xd4c1a78309040a) (w 0x1b9c0d281b50402 0x188c34c852f07f2 0x237c34d87ef0d4a 0x15ec350868b0d46)) (q (w 0x191c3818955091a 0xe343a8875f0a5a 0x4a418f803b0ec6 0x1d5412584a312ce) (w 0x7fc29983370eae 0x4a43a8875f12aa 0x29643b1803b09d2 0xea022c7630076)))))) (q (q (q (q (q (w 0xee3b1804510a2 0x21da022c0eb15ad 0x85442940eb877e 0x20bc4e5886d135e) (w 0x161435286311116 0x128c254869b0fde 0x15f434c88110faa 0x131c11383808253)) (q (w 0x9142c5858d15a6 0x204441a82eb1306 0x1a9434c86a30c62 0x11cc32841b590da) (w 0x80602f836283ff 0x8162b9858f0b59 0xa409f81430205 0x9dc2dd88cd13fa))) (q (q (w 0x89e25c897c8207 0x1532122c5c312b9 0x1122125c34f1296 0x9fc42d42b18296) (w 0xbe625b840c8583 0xd16090810f0029 0x1e6a1a9c1211031 0x12dc3204381894e)) (q (w 0x11fc424438d8aea 0xfe63b38014877f 0x2762204ca371572 0x21fc58e440f871a) (w 0x1ecc08087a68843 0x1c34080870a8893 0x204424f846488a3 0x230435188350d32)))) (q (q (q (w 0x11962bc869b0fde 0x1c2a0c6c6930319 0xdf2257c46708de 0x161444945338062) (w 0x162e15c863a8a77 0x2364314855506e1 0x10ba1b8c269110e 0x19f400a442f91a2)) (q (w 0xf9426b458d9506 0x16ee165860a8b5b 0xdda2e1c5c106ed 0x11bc18143778cae) (w 0x1d41348b228c77 0x19463b988528c83 0xa7233ec2771749 0x243a346c2830222))) (q (q (w 0x2bfa349c13d056e 0xd9234bc3d309f6 0x1b2e1b184f716a6 0x52081c2c70205) (w 0xb0415346e78296 0x2dda153c0030546 0x1b9c40d470384ee 0x1b9c0a4881a8dcf)) (q (w 0xc561fe83148dcf 0x2822385c05512d9 0x1f345b8471d9582 0xd8a39cc3e107b6) (w 0xe1202ac33b00aa 0x16c36540118022 0xfc0d9438580a6 0x1c32365c98d024a))))) (q (q (q (q (w 0x5c0c74751859a 0x120c528847b031f 0x63e00d818e8ea7 0x63a2d6c1a70b59) (w 0x69c2d689491516 0x14fe233853e8b5b 0x273a3aac13502b1 0x286c15d475781ce)) (q (w 0xaee00186290bca 0x123c22e85870fe5 0x14fe001853e8eb3 0x2952008c0170021) (w 0x1e5200bc48f08be 0xb142af445f8a5a 0x904123868e8abf 0x7a615c81e8848f))) (q (q (w 0x55e31085eb02ad 0x281a15cc2b91199 0x63a347c135093e 0x2d2c21543e187c2) (w 0x28743e98aee8ebb 0x150e16385428ebf 0x267a3b1c1351521 0x1d9613b81530fd2)) (q (w 0x1d9e175884315ed 0x246c1b383ff0e71 0x16523b6c3131262 0x23dc1ea459583c6) (w 0x15f43a643d58d92 0x1dce08b88848edf 0x226a20fc567083d 0x293a3d7c1e503ce)))) (q (q (q (w 0x4043a147d3909e 0x6d23f4c7410fc3 0x68405441b5893e 0x1941dd861302aa) (w 0x12fc5b440a980d6 0x101c35188df0716 0x56401586128343 0x684054835102b6)) (q (w 0x191c17785d50c6a 0x17b431883730b7a 0x237c1c586a50be6 0xf540588a310d46) (w 0xf343a087fd11be 0x1a942f686a3106a 0x160418f873b0e92 0x2192015ca3b0926))) (q (q (w 0x204412840a98626 0x2c635286990c46 0x12040d0c28b0e6d 0xc6c31b425190ba) (w 0x9443a6438b8292 0x1c04074874e879b 0x212c39e811711e2 0xfec2038749079a)) (q (w 0x6f60de803a879b 0x1d2439d89670e99 0x454589803a87ab 0x68425fc74d01c2) (w 0xf5437245d58e9a 0xbaa2eac5d50be7 0x48c01d46358516 0x1fce14582c70247))))))) (q (q (q (q (q (q (w 0x59c52381491489 0x12541e3481982c2 0x2b8c01085b8878f 0x27cc43c813b0262) (w 0x199c2f8815502b6 0x3c42e289190bca 0x45401d413b88de 0xf4428e88c6822b)) (q (w 0xdfc25b821a892b 0xa0e141803a8437 0x1fbc33885450b3d 0x241c0aa85e50bda) (w 0x5a41e783548a8b 0x82414a820c82d3 0xb6616c803a9037 0xea14bc2970075))) (q (q (w 0xa6401d429b8536 0x47608e803a8533 0xea14ec29d0075 0xa1c093429f853e) (w 0x426084803a824f 0xea088c1110075 0x49401d41198232 0xa5614a803a824b)) (q (w 0xea154c2a90075 0xa4c01d41cd839a 0xa06140803a8527 0xea16bc2d70075) (w 0x74c01d41cf839e 0x75e0eb803a83a7 0xb72155c2870555 0xa1c16d42dd850e)))) (q (q (q (w 0xb3e167803a85b7 0xea41fc95b0075 0x24a401d484392c6 0x212e4b0803a9093) (w 0xea3bfc77f0075 0x169c01d485193a6 0x216e543803a8b4f 0x271a3b5c76b0075)) (q (w 0x280401d485d850e 0x1e003803a90cb 0xea43bcaaf0075 0x27fc01d4879956e) (w 0x2266473803a9127 0xea44dcb070075 0x1b6c01d48ab9656 0x215642a803a8db7))) (q (q (w 0xea423c8470075 0x211401d42fd85fa 0xde1438036908b 0xea43ac8750075) (w 0x209401d410d821a 0x23064fb803a904b 0x1b320ecc28703b1 0x6cc01d46cd850e)) (q (w 0x1026204803a8367 0xea157c2af0075 0x1b2c01d468d8d1a 0x2a614380a88d97) (w 0xea143c2871451 0x156c479403b9036 0x9e01380250822 0x23a2208c1451521))))) (q (q (q (q (w 0x12140c7481b89ba 0x114c206447d88fa 0x55c152417982f2 0x114e2c2887c82af) (w 0x204e03e88130f09 0x16ac1de835f0356 0x159c2b1818f09aa 0x24c400788d50e72)) (q (w 0x22145278481154a 0x1b720d5c3bf0626 0x74c455806104e6 0x6fc17381fb00de) (w 0x18a431584e50bfe 0xb3413488870a36 0x1d340d584cf0606 0x1ce438b87c10a0a))) (q (q (w 0x235422c84810ad6 0x24c41898a4f110a 0x6ae1df86fb001e 0x9ce2c882810ae1) (w 0xf821dfc6c7110d 0x4d450543e187b6 0x4dc505459184d2 0xb5c14e46c784d2)) (q (w 0x2be426b42d78502 0x21f651985b51292 0xbf2466c5830f49 0x137427f835d0676) (w 0x15ac44248d18db6 0xd9c02b889305fa 0x27821aec6db06ba 0xaf42dd48d98aea)))) (q (q (q (w 0x2e340f785ae8b77 0x10d419985370a06 0x15dc219856b0ace 0x11ac24a41ef866e) (w 0x116423388cc91c7 0x13ac1d784c0919b 0x15445d183cb0a52 0x1e0c466859d0b3e)) (q (w 0x1ad415281e50f2e 0x172c3f38677106a 0x9dc537860f0c2a 0x3e444487a48983) (w 0x1e5c3d884c101c2 0x1ec44448796919b 0xcdc46687c291cf 0x4d40a9806106be))) (q (q (w 0xb4c41086150bd6 0x20863d8879704ee 0x1f3c06a837b0cc9 0x250c52687c30aea) (w 0x277440980530dba 0x21943c2833906be 0x1e5c1cb88210222 0x38422c848d0f62)) (q (w 0x2bd42f1437b8832 0x14c4a181530f86 0x4d439a837d13ba 0x1d94088482180c2) (w 0x4d403080311042 0x1abc3be83b506be 0x1cd4070841906f6 0xdee22387b10f2e)))))) (q (q (q (q (q (w 0x1aba20cc71711ce 0xcc42c18447072e 0x15cc321476586c6 0xb342ce482189ba) (w 0x239e1fd898a919b 0x1f3a08dc11b0d59 0x1f0c356c2c70ece 0x14f629e8a4c8ecf)) (q (w 0x10ea474c0d30299 0x11fc23c801b0f92 0x2b24299401b8b06 0xfec189888506be) (w 0x63c1f0877d0962 0x160c23f8479001e 0x15642ee401b8036 0x259a299c6770542))) (q (q (w 0x7c446d45dd8f42 0x23ce0d488788f93 0xc1a2b2c5650535 0x198425543078966) (w 0x114438b44ab8c0a 0x7840a182a488a3 0x14140e784e683c3 0x53e0a786248c0b)) (q (w 0x2a543f386270cc5 0x13b629384ec8c4b 0xb82330c9cb0651 0x1e40b148f78256) (w 0x174c15186d50256 0x75c13a82830cde 0x216c14f82990e86 0x1ec42be86a50c46)))) (q (q (q (w 0xa8433f886c8ba7 0x73c03f829704ea 0x1ec42be86a50c46 0x1ec2157c5d3055e) (w 0xadc15787430a2a 0x6d60da857c855f 0x1ec22e9c11502cd 0x58a157c2af0e6e)) (q (w 0x8f4020466f8556 0x53a0eac1d509ca 0xd7c19a82ff0556 0x1ba41e08b650626) (w 0x22aa0a7c00f07f6 0xbfc0ea814f0a46 0x15ac1ba8335023e 0x1ba400783c106be))) (q (q (w 0x109c2ca411f8626 0x53e3e1874d0e2e 0x18d42ca8973110d 0x15ec35286310c06) (w 0xe8427281bf029e 0x2d942b585a7090a 0x13fc08f83fd0022 0x3c1e0831306ce)) (q (w 0x105c337414f8dd2 0x13fc1fd834700ba 0xf04189835f06ce 0x1ba408f814f001e) (w 0xdc43a641d596ca 0x3841638723047b 0x75452780370a36 0x2d9408f8011029e))))) (q (q (q (q (w 0x1ba41fe856b0626 0x53e1cb8488823f 0xb4c24c883b1231 0xb4c1df41d588de) (w 0x1c5a1a3c46f05ff 0x1ec41e287bb03aa 0x53c52780e107f6 0x1ba41fe811f0e72)) (q (w 0xe6429141d5801e 0xc4c5b788310396 0x18a21b8c11f0ad6 0x1d34173c92705ce) (w 0x21ac3e74399858e 0x6fc272851b103e 0x1b740ec87c30732 0xedc1ee83b3076a))) (q (q (w 0x10b444184590022 0x158c18981d5022e 0x1ce41e2856b0ace 0x1ba41fe800f023e) (w 0x6fc3dc41d586e2 0x14ac24984e510a6 0x131428d851f0a3a 0x1eac135854f0a9a)) (q (w 0x172c00189170e86 0x1a2c35188350d4a 0x1a6c3f789a50d42 0xbcc36a43998af6) (w 0x15ec35188350732 0x1394435836085e7 0x153c2a6851b0a4e 0x9ac2bd86a10d16)))) (q (q (q (w 0xbcc3a287b50dae 0xf741d983b503b2 0xe5c00883a7076e 0x159c2b1831308b2) (w 0x1ce41e283fb0ad6 0x1ba41fe800f023e 0x15640ef41d983aa 0x19dc11a828d0d52)) (q (w 0xb4c35286990b96 0x1ed438787b70af6 0x77c0d842f38e8a 0xa340e081c30ab2) (w 0x9644bb41b18522 0x165c34a87948383 0xe1c1ee801083bf 0x1d6413588530d8a))) (q (q (w 0x1f440e081df0a9e 0xb4c15f82d10e1a 0x172c1e283ef0362 0x1a6433b87e50d4a) (w 0x1a8434586a3106a 0x11bc2e241b18af6 0x6c438041c185a6 0x1a2c4cc81c10e22)) (q (w 0xbcc2bd869b0d42 0x38427f8043078a 0x293c054842d0602 0xc18981d915ce) (w 0x3c08f873907f6 0xdc40ea86e907fa 0x6c60f1884c8153 0x1b7413587c30f62)))))))) (q (q (q (q (q (q (q (w 0x9a44a041d58e9a 0x2aa43a287b50f7a 0x7544358459078a 0xecc1da836309fe) (w 0xe5c00883b707ba 0x1ce41b880a90b4e 0xff41fd83c1023e 0xc4c00785630ace)) (q (w 0x70438640a98dd2 0x1f3455f411f8f52 0x246c189893108fe 0x8dc37480150102) (w 0x37c17941d58152 0x1a6c3518835023e 0x116407080030af6 0x13fc0b8411f8086))) (q (q (w 0xd7c223814e82e3 0x2040a58339086a 0x2f4106411f823e 0x72c05241d982ca) (w 0xad41378209017e 0x10340ec815d05ca 0x112c2b685b305ba 0x15843e08447089a)) (q (w 0x17402f805907da 0xd8c3978397029e 0x3c08f850516ca 0x2040b88885107e) (w 0x8dc374801503aa 0xc4c05487731236 0x1f0c20686ac80b3 0x53c2b084470b66)))) (q (q (q (w 0x20fc2828b65072e 0x540ea808102e2 0x1dcc48d82370dd2 0x17602c83130152) (w 0x1eec38b83470e99 0x20fc0ea805900ba 0x221407087730626 0xff400840598152)) (q (w 0x43c46a401187fe 0x116416383be80bb 0xd4c20d80e113ba 0xc4c2b5805d110a) (w 0x146c59282e68103 0x1d3440982fb0dba 0xb1c1ad850506b2 0xc4c22c84850f82))) (q (q (w 0x55a040c05d0102 0x1f0c09e827703c6 0x20c4ee86cd09fe 0x163458487b101c2) (w 0x2042c1841b0846 0x1bec030831300ba 0x1dec36e408180b2 0x1f041ad83591026)) (q (w 0x1164240856b0f76 0x17421188851106 0x17618980810246 0xb1444382ed1399) (w 0x3c40ad85eb0c5e 0x1bec02e871700c2 0x1a4c346408180b2 0x23c0e7826d13ba))))) (q (q (q (q (w 0x16437d874d139a 0x5fc57740a580c2 0x175c41a8a1d0176 0x18ac316862f0bce) (w 0x2bba054c3d904d2 0xf640c0817d0bb2 0x60c2eb80ba821f 0x43c0ad875f0bd2)) (q (w 0x9a41ec80a905da 0x2ee23689388153 0x43e0f982ad10a9 0x228c0ad8b290175) (w 0x18ac31785e7106a 0x32c08782b7110e 0x1b74044807d0f0a 0x1e0c20380a50152))) (q (q (w 0x17438b80610f8e 0x20604080590df6 0xdec40784530f9d 0x1ec41fd834904ee) (w 0x1bec18986db01a6 0x160c02e871700b2 0x22604087b11112 0x22400a84191591)) (q (w 0x1ec444485830062 0x16437d83490102 0x27440a9408180ba 0x1b74135813d03c6) (w 0x54468807d0f86 0x384018812713ba 0x16437d8313001e 0x24c41f0805d00c2)))) (q (q (q (w 0x2043dd801b0f62 0x3c416985c48063 0x1ddc4b8829d0d0e 0x2bda03ec4e50a36) (w 0x6fc03785fb1022 0x204c36e826b00fa 0x14141ac87c30e9a 0x15bc2b587c109fe)) (q (w 0x293c44287cf08b2 0xc4c01883190356 0x17438b80590df6 0x2043dd893107c2) (w 0x18450889188063 0x116402c86fb01e2 0x1c5c1ff82d30836 0xc4c01886db00ba))) (q (q (w 0x17627f88208063 0x228c23680e31271 0x1be2f186650fee 0x222443281110029) (w 0x137427f88ea80fb 0x1b1c3a640818f86 0xd7446885050f86 0x24c400d83e10f62)) (q (w 0x16437d8313001e 0x3841f788bc8113 0x1ec418984230836 0xc7c02c86fb0b06) (w 0x20dc28e8648814b 0xb3431d866d0a8a 0x6fc10f806908de 0x9a43dd87c70f06)))))) (q (q (q (q (q (w 0x78c2e6806e8153 0x2a414b8275027a 0x29fc3dd87c70f06 0x1c5c3e1874d04d2) (w 0x48c27f85050086 0x1b2c1b1878501c2 0x1ec405286db0846 0x1bec18984070b06)) (q (w 0x1be044803100b2 0x2acc26483d105ed 0x18bc24787e7106a 0x9a444388370c4e) (w 0x296c2ca40a583c6 0xa7c14c81bf04ea 0x180403480a5056e 0x4f41348b5903c6))) (q (q (w 0x11643e383130102 0x1bec04487bb00de 0x179c43d40a580b2 0x241c315851d0262) (w 0xb34450863b106e 0x29407081230e2e 0x2243dd87c70f06 0x16437d806f08b2)) (q (w 0x23dc21a40a584d2 0x1c5c3e1837b03c6 0x1f4091833902e2 0x9a405287b11112) (w 0x16437d83130692 0x1bc04487bb0062 0x18141d088b08113 0x1bc044874d0a0a)))) (q (q (q (w 0x1e12037c0310626 0x1a3401d81250402 0x148c3bb8233053a 0x18145b7856d0742) (w 0xc41898505039e 0x125c29389848077 0x1bc02c82ac8113 0x2ce201dc03b014b)) (q (w 0x17ac2f6862f0ce2 0x4f43fb8951002e 0x1f0c37d87c70f06 0x48c14a8717169a) (w 0x1ec402c806f01c2 0x2dba00bc03b0b06 0x5c56780a5039e 0xab200bc03b0626))) (q (q (w 0x5c3dd876d0a0a 0x164007806f0076 0xb1c11e40178062 0x38401b803b8a36) (w 0xfc01d84e4806f 0xdc0088335002a 0x293c2b583ff01c2 0x14141af80171236)) (q (w 0x1eec49883e106ce 0xbfa01bc3130062 0x1164240871701e2 0xd9c282874d006e) (w 0xc4c3dd893107c2 0x5c01880590df6 0x248c09584c0806f 0x251a01dc5750692))))) (q (q (q (q (w 0xfe2cf859d0a82 0x1a4411a81c30131 0x174401f86b50b96 0x13141c3816b10d2) (w 0xec246822701aa 0x17c40c381850cf2 0x17941bb87b11232 0x1f1c07881c10cce)) (q (w 0x53a01dc74d0f06 0x1f0a037c35f1362 0x1bc18f83370076 0x1e0c3a683770f62) (w 0x5ec22c84bd0f8e 0x3c40e086670bca 0x1d9447489228077 0x22242ba833906ce))) (q (q (w 0x141401880590626 0x29624a813a8133 0x2943d8809900dd 0x1bec3c183130076) (w 0x5c01887c700b2 0x5ec22c8037097a 0x4dc24c88b28077 0x1ec401b80590df6)) (q (w 0xec38b847d11ce 0x2ca45b5403b88b2 0xfdc4ed406f8cae 0x1f1c3c1806f06e6) (w 0xfd4067406f874e 0x14143e084dd0f86 0x1f1c189806f0e9a 0x1f9433885ed002e)))) (q (q (q (w 0x239c3d880df0cca 0x1be02c86fb006e 0x14742cc855313b5 0x199c3f7806f0133) (w 0x121447387b101be 0xec169871708fa 0x5c01b80590df6 0xcc41b1403b88b2)) (q (w 0x13743e180890f62 0xdc01883130f82 0x11f401d87cf08b2 0x13fc3b3406f890a) (w 0x1be01d801700de 0x1aac4088afd0101 0x1f3c03787171102 0xdc00b83130076))) (q (q (w 0x1fd42a988288077 0x2d1a037c31f0932 0x12643ee861100c6 0x1d344708063826e) (w 0x5400f8121071e 0x11bc22e8717099a 0x146c18f833b00de 0x1f0426f81bf126a)) (q (w 0xc4c26e84ff169a 0x5c01887c70f06 0xdc01d85830f62 0x170a037c0590df6) (w 0x2062f58835172a 0x18c0908a890e99 0x10c000832b0f0a 0x295c3e187c70f06))))))) (q (q (q (q (q (q (w 0x16437d8037026e 0x13342c187b100de 0x8c5a340018076 0x4dc3ee87db0c22) (w 0x11ac04c40638932 0x2e54404828e8113 0x18c04482f701ea 0x1c5c00080810d66)) (q (w 0x1f0c3e387830d22 0x1bc09b8a570932 0x16437d803711c2 0x5c01d85830f62) (w 0x2065bd80808133 0x26430786150fca 0x5c3e3878311c2 0x1bec09b806f0f86))) (q (q (w 0x1ec401b849900b2 0x20204cc03b0b06 0x2af421740819172 0x1bc3e1832b0002) (w 0x126402c86fb026e 0xec2c187b1006e 0x1d341e28b6c8003 0xc7c07a81c3167a)) (q (w 0x191c00080630b72 0x1e0c04086b30112 0x126400b80310f8e 0x1ec409b895114ae) (w 0x1bec01b803b0b06 0x26403787c300b2 0x16437d80171006 0x160c3d880370932)))) (q (q (q (w 0x12a423b40018076 0xfec15940318946 0xee3b886c8806f 0x3841e680c30dc9) (w 0x25143a7406384a2 0x20440d080a3096a 0x18c3a1857b0d32 0xb54364406f87be)) (q (w 0x2562040c06f0e02 0x1fcc211830514a6 0x1a9431886e505da 0x2262bd86a311be) (w 0x15cc125805b0efd 0x2c2426e86f9050e 0x257c58080610e8e 0x13441e283e10e7e))) (q (q (w 0x45c19781a5060a 0x1d3c25a85db0112 0x1b240408481128a 0x204446f868b00de) (w 0x15ec34c86a30d42 0xdfc03187430e36 0x1bc2ea87d280df 0xc840128adc8103)) (q (w 0x106c182834f06aa 0x9ec36483e50022 0xa344c8847508c6 0x1c0402185c50522) (w 0x1fcc08b873d023a 0x213c39d874901c2 0x4420e4089878a 0x224008c423072a))))) (q (q (q (q (w 0x23940084089909e 0x1bc42780890dca 0x1a6c35285cb0c62 0x1cfc2bd86a311be) (w 0x4603187430102 0x18e03188e50e85 0x135c044c5b70b61 0x294c36480a3034e)) (q (w 0x213c0318423060a 0x15ec35188df00de 0x18e00880810e7e 0x69426b808909a1) (w 0x213c03186e5065e 0x460d0801100de 0x1d12031c1d30539 0x1dba037c0110a26))) (q (q (w 0x2062ba874f0312 0x1d0c421814b0715 0x204546408980de 0x1d1418a88dd0112) (w 0xfec08e8a8f0022 0x206108806f0e86 0x15543a78bad101d 0x27642ce88c5088e)) (q (w 0x47400380810516 0x443a282111072 0x46037874307f6 0x44037c9670dc9) (w 0x1d3443f87490e76 0x2062ed82ee8023 0x16a435e88670edd 0x99411685488113)))) (q (q (q (w 0x4431987408133 0x11cc46640a58e9a 0xa2c56686b88153 0x2ee00887410e02) (w 0x6a410d890311b9 0x30e25985751662 0x1b2405d81a9175e 0x2ee25987011322)) (q (w 0x15ac4788bb30865 0x142688507111a 0x162598575034a 0x33e4298abb0a31) (w 0x18c405d80050be5 0x1d143a6857b0d4a 0x13a4044874f014a 0xf8421f8660800b))) (q (q (w 0xe40cd40d38e76 0x292c31b856b0ffe 0xfac5c7833f0fc6 0x147c28e80d30436) (w 0xf142a6854f0a36 0x69406184d10bb6 0x141ea86e512ae 0x1a84318868b0176)) (q (w 0x13a43a6857b0d4a 0x2243a784b30aea 0x1d32002c0a50e8a 0x2263a180398202) (w 0x160088741000a 0x12fc40581d7115d 0x4ac1a783050342 0x7dc4d8838d063e)))))) (q (q (q (q (q (w 0x12cc37384d1010a 0x188c38d87d50e9e 0x237c34c88110d4a 0x289c3a281a90fd2) (w 0x1d342bc86a3106a 0x1d0439f80050e8e 0x1342052c5f30022 0x2943a783c50966)) (q (w 0x1a6440881a90faa 0x1a8c41a8a270e8a 0x17cc3a0873f0af2 0x296008874d0fd2) (w 0x1b24061c7710e99 0x2243a040a5814a 0x1c2c50240898022 0x13fc26e8acb07c2))) (q (q (w 0x4a069c3370aee 0x26b41f640138aee 0xd8c59b83b70066 0x1c2a019c3171412) (w 0xcc31b805516a6 0x15dc27f84dd0026 0x4e069833711b6 0x143a380a50112)) (q (w 0x1d3c02e8ab08067 0x34c3a28033036a 0x1d340528089066e 0x1cec3a480050e8e) (w 0x1004321843c800b 0x13fc2bb84dd091a 0x4e0028013066e 0x1342019c3c90a8d)))) (q (q (q (w 0x6a4373893b03ee 0x14246871b0be6 0x116c4a6405d8aee 0x6a40d187450e02) (w 0x443a0873b0e92 0x1c0444e86e68113 0x132439b8469056e 0x1a8c41a848d0e36)) (q (w 0x443a0874d0b02 0x4c39f83d3000a 0x5d4149889c814b 0x163c22b857104e6) (w 0x13440fb88f30802 0x2943a289570dce 0x14246871b0112 0x1a94318857709ba))) (q (q (w 0x1d342c086a3106a 0x1d342f9803b0e9e 0xd0452588188077 0x1762f9805d0352) (w 0x1c6c37381131031 0x20d4318848d0112 0x172c05a87010d46 0x443a085810d4a)) (q (w 0x27540aa40898e9a 0x22437280f90056 0x30c364805d0e8a 0xec15580b50e02) (w 0x172c2f68005091a 0x4c39f85810d4a 0xae3a680110e82 0xee39d87490251))))) (q (q (q (q (w 0x443a080130e7e 0x10da009c74d0056 0x2b0c10c402b8ade 0x4c059874680bb) (w 0x128c25483728113 0x226044874c814b 0x17ca040cb370101 0x94c2d980bb1046)) (q (w 0x1a9431883310efa 0x10043a6871b0af6 0x2243a785750ace 0x30e002848d0026) (w 0x18404681590dc9 0x30c21a835f0256 0x1a9431885ed0102 0x1424683170af6))) (q (q (w 0x1da040c74d0802 0x11c4df8b9504c6 0x1b944e0812d10da 0xce421a812b0296) (w 0x1d3404083010086 0x1cec38d87490806 0x1424680110e82 0x52403740478692)) (q (w 0x29a2037c73b0e92 0x115c0c5829d04ea 0x211c05088dd0b1e 0xc5c002848d03ae) (w 0x4ac4c5811314d6 0x203c0378637011a 0x1424685751532 0x11c044874f0be6)))) (q (q (q (w 0xadc13a829c8103 0x18c431182eb0546 0x75c08c857d0d4a 0x17cc040870116a2) (w 0x15d454c806f0c6e 0x1d3c023880f0256 0x1d34002848d0112 0x1be518874c808f)) (q (w 0x1d04023873f08ce 0x146c57840818022 0x15e434d87ef0b32 0x264a050c0470026) (w 0x1a8434583ab0a0e 0x1a6433b84eb09b2 0x1adc18283af0762 0x142bc86a311be))) (q (q (w 0x11c39f80130e8e 0x2ad44ab89748187 0x191406883d50dca 0x28427384d903ae) (w 0x102c18283090a36 0x111422189e31622 0x5ec25583f30882 0x1fbc28380bb042a)) (q (w 0x1a9434d8631105e 0x1d143a685790186 0x1d3c023873f0102 0x1d2421280130112) (w 0x1400887410e76 0x1d3400887410fc2 0x4e0d0874c800b 0x1d34008803b0e81))))))))) (q (q (q (q (q (q (q (q (w 0xe43a0403b8e7e 0x75c27340398022 0x33c4f182c7060a 0x14ac28d851f0f2a) (w 0x1b242ed87050d3a 0x1a84345873b0e92 0x85400284591352 0x15e434d882f0fde)) (q (w 0xa72023c0110e82 0xaac53282cf03ae 0x71c40c80eb015a 0x1c6c3a38507008e) (w 0x255c31b8a4b074e 0x1d3426584b1067e 0x120c23d88dd060e 0xec3a781a5000a))) (q (q (w 0x1cfc00980390e86 0x91412783c2808f 0xcf45c9853709fa 0xc1c265804709ba) (w 0xec19f874f0aea 0x69401c87430962 0x4c241847b11ba 0x202a01dc5f3000a)) (q (w 0x1cfa023c8b70096 0x143a2845900de 0xe245ce403b8076 0x124c402404b882a) (w 0x1fbc4d486a50c62 0x1c944dc857d0d36 0x116439d87490756 0x20bc3528631000a)))) (q (q (q (w 0x1d042be869b0fde 0x1422c84c30022 0x13242be86a3106a 0x1a8c41a800508b2) (w 0x2372008c74d0afa 0x1d14002848308f6 0x37431b406f8022 0x1df41ed843b0292)) (q (w 0x4c241847b00de 0xe43a185f3014e 0x1401d80110e8a 0x16ec05240058e36) (w 0xfc40798afa8023 0xf945ba401388e6 0xee25686ae8073 0x1d4c37684b31509))) (q (q (w 0x21a41d383c90de6 0x974361860b10a6 0xca42a4854704da 0xb2037c6f70006) (w 0x1ff42f0402d8b0e 0x1cc13340818d4e 0x28640b87b08113 0x2ee27a834309f1)) (q (w 0x15f42a989130d35 0x1fbc3ec40c394c6 0xcdc5be40cf905e 0x34e2ad88fc81a3) (w 0x1d2a06ac1cf0009 0x83c00240dd87ae 0x424141829a81bf 0x5240a5878481c7))))) (q (q (q (q (w 0x2e8c33b832281d7 0x132446385510cca 0x2aac12940f3916a 0x4262ba833f0dce) (w 0x27f431485550c31 0x26ac022410f85d6 0x129421540458dc6 0x1fe03f80048223)) (q (w 0x1c8208fcb9b0d5d 0x82c0024117822e 0x49641e80148243 0x29ac02380290199) (w 0x27406c818c8053 0x1b4a04ec21705b2 0x33636a86dd0202 0x63a06cc0030bb9))) (q (q (w 0x171a093c4b70972 0x15d417c41298346 0x4de2ba821a8263 0x1b9a09dc4b903dd) (w 0x143429a4157801e 0x5ae00782fc82bb 0x2ea0b8c52f08bd 0x15cc27840bb8ae6)) (q (w 0x5f61148b4482eb 0x12013c0f7004d 0x1404002418184e2 0x61628280048307) (w 0x120c3c5030009 0x24400241898406 0x25604a80048123 0x1204bc0970009)))) (q (q (q (w 0x21c002408b8116 0x1ee03d8004810f 0x12041c0830009 0x7f4002418b839a) (w 0x66e0f58004831b 0x120d0c1ed0009 0x23c00241ab83a2 0x7061548004811f)) (q (w 0x120e1c2070009 0x7cc15540058412 0x73622e88a88397 0xd8a0e7c0d509c5) (w 0x93445641d1812e 0x75624f89a083a7 0xdd439a83790f2d 0xf2c5c341d986fe))) (q (q (w 0xee258803a83bf 0x2da2019c5290065 0x170432386390792 0x7ae03580650776) (w 0x14606480510189 0x592062c479031d 0x282400a41ed8122 0x13740f883b70e16)) (q (w 0xcdc2bb88db09fe 0x7c64d88ada83df 0x7ce43286db0d01 0x48c441831515b5) (w 0x2b6c25c843483ef 0x7f61c6872b0efa 0x23e04780830029 0x80621c885f0806)))))) (q (q (q (q (q (w 0x80e03a8269141d 0x81e0f187e70a65 0x2932104c31b1085 0x6ac485420b9486) (w 0xd7a106c18309ba 0x2b6c187841b029e 0x83e47383fb1362 0x83e107833900f9)) (q (w 0x239c187835703e1 0xce40298a4c83e3 0x15d410781f103e6 0x7c641e81ee80a7) (w 0xa7a0f9c1191091 0xa6a107c1190316 0x218c2d2421981aa 0x82e1fd820a8437))) (q (q (w 0x8660e082830431 0x6e606f81b90241 0x4543ce896b0e1d 0x87e3dd80e1023a) (w 0x70414d827508a9 0x90c10f87bb01aa 0xeea10fc7bb0a2a 0x12144e2422994ea)) (q (w 0x23c40b6422d8586 0x3120b6c5750966 0x316449841d151e 0x1fc11ac08b0029) (w 0x8f65bf8792846f 0xdca121c21f0f51 0x3540e1424595b2 0x9362338a308497)))) (q (q (q (w 0x214a127c8c10b55 0xa8453c85590752 0x99439b824b03b6 0x265c22d898104aa) (w 0x188c318800305de 0x20d434c86770d4a 0x1a84345823d0d46 0x1dc436880910b02)) (q (w 0x94612687910382 0x76c53c846b10a5 0x110436980910496 0x954132825d04da) (w 0x1cdc3fe8a3b0992 0x18c40e0800305de 0x1a8c41a86a50c46 0x1604350868b047a))) (q (q (w 0x844128878b07a6 0x9d406a829684a3 0x95412581db0542 0x18c439b82ef056e) (w 0x7042bf86a50c46 0x9443b886d70122 0xc0dd40918422 0x934128c6ed0497)) (q (w 0x1a2c11e86a50c62 0x93604885810d42 0x8f4126824b0ddd 0x1a9435086310d16) (w 0x92a126c0910b02 0x97637982598f6e 0x9342bf86a50c62 0xe9439640918122))))) (q (q (q (q (w 0xcc2cb886e849b 0x18c412540338646 0x99e0e082ae84c7 0x694570823502cd) (w 0x63a11ac1c1022a 0x254c36280391206 0x6cc0b640398ee2 0x122c327837501c2)) (q (w 0x4dc06a803908b2 0x12cc4ab82350382 0x133c0b2416d8f02 0x540a5807f0212) (w 0xadc166820f0072 0x70409b800f02da 0x8442598957046a 0x2ac0c740398122))) (q (q (w 0x14602880c7013e 0x1441f283df031d 0x287c026804480a3 0x13607e85550aa2) (w 0x142a037cb1100dd 0x38408680330086 0x1a6433b869b105e 0xc8a019c6a10d16)) (q (w 0x168c531860d0aae 0x2b7c50f83050c12 0x165c019829d04ea 0xb3415e86e100de) (w 0x85439b82b70596 0xc37b86f501aa 0x1fbc41786a50c46 0x1a2c34c86770d36)))) (q (q (q (w 0x13aa019c5810d42 0x143c4cc87bf069a 0xc4b387550a1a 0x11841dd8a128087) (w 0x260433a86090c0e 0xb2c15e89790006 0x1be2c086a50c46 0x19dc34580430065)) (q (w 0x1a9434c86a10bda 0xce10880390b02 0x99c378806f0e6d 0x84408080330f5a) (w 0x255c11a87088067 0x25fc37640398966 0x1e4c3c687370072 0x24408082110066))) (q (q (w 0x255c11a83a48067 0x1a2c02140398966 0x1a6435085ed0cee 0xe437785810d4a) (w 0x1e2c04882110e6e 0xc8c3ca40398066 0x1a643f28aac8087 0x1be2bd86a50c46)) (q (w 0xe43cd879f0f16 0x165c5d340338066 0xfe201cc45d08d6 0x181a048c89515e6) (w 0x4cc309807704b6 0x162c0018027025a 0x7fa055c0f9044a 0x62c00a40c7859a))))))) (q (q (q (q (q (q (w 0x7040a581490372 0x42612586f281fb 0x1a9431880030615 0x26943518835105e) (w 0x1a6c3f784671352 0x6b2086c3490af2 0x185c0fe833904be 0x70420480fd0372)) (q (w 0x42406a8185012e 0x1edc2bc86a50c62 0x3f61088033021a 0x25fa084c10104cd) (w 0x42437881010f5a 0x43608082110213 0x1e044a940fd81fa 0x4ce0e084090ee2))) (q (q (w 0x69c1b2847b1255 0x3c1f38095150a 0x2543b886c2812b 0x13435c4149830a) (w 0x13623980a9059a 0x1bdc02681490dc1 0x1fbc33b81330dea 0x1a9434d86990c46)) (q (w 0xcc00184b30af2 0x153a099c21101fa 0x52658883ad0ca2 0x25fc49f826d0db1) (w 0x1604350868b012a 0x1c4c1254165830a 0x1604352863102ca 0xcc2598133018e)))) (q (q (q (w 0x6942e940c781fa 0x404063810881fb 0x66c0dc40c78422 0x25c0e088990242) (w 0x4244bf86ee8213 0x844019818501aa 0xce06387a10e4e 0x31c019824d0b01)) (q (w 0x25c0e080fc8067 0x48402f81b8818f 0x11c37f81e880bf 0x22dc17787370482) (w 0x15f435286230c62 0x42612186f2808f 0x61c0e883170249 0x49641981a1066e))) (q (q (w 0xc02099c1ab1035 0x259438e8403070a 0x61c565833701a2 0xe743bb829e81a3) (w 0x35427084e3007a 0x7040b2c4dd0306 0x146c18280c282db 0x137406a84e109c6)) (q (w 0x61e0d080148187 0x30a0cdc8331036 0xc1406740c38306 0x119c06140cf8a36) (w 0x12dc17182048187 0x148c0c78213042e 0x13840e78b93073a 0xcc26e818301aa))))) (q (q (q (q (w 0xca0d5c5b30422 0x422061c2110186 0x6ac06187b712fe 0x9d40ed8a228187) (w 0xc7401a829d000a 0xe7429182330476 0x35427084e3007a 0x34401984dd0306)) (q (w 0x4261088033001e 0x259c37840c38186 0x4320d6c21104ce 0x13a402340c38186) (w 0x11e06187a10066 0x4363ce85130f35 0x272c1c182cb0101 0x1a9431887371302))) (q (q (w 0x2062bc86a3106a 0x4320e8c0d90ddd 0x424086c1ab0186 0x11c0b680328213) (w 0x1142019c0c303a2 0xcc0e880c70f02 0x30c084810d008e 0x11e0d18a168067)) (q (w 0x2c42019c5150065 0x1fbc41785a31482 0x23bc54f85aa8187 0x2c32063c5690502) (w 0x192c0c740ad815a 0x18a084c5670b1e 0x14e4456406385b2 0x20cc27f84dd00aa)))) (q (q (q (w 0x1562ba831111b6 0x12840ae87950a91 0x9f40ee81e3075e 0x24845a1890d132a) (w 0x18c434c81450d9e 0x1a8434586a50c46 0x1c1a086c2690af6 0x19f421480298052)) (q (w 0x172c0198151080e 0x5b62be86a50c46 0x2a641de89c9049d 0x864093818f1702) (w 0x1c08e81c10736 0x4dc2d9816d1086 0x16401983fb0aea 0xa433e416d8066))) (q (q (w 0x1ec04380148053 0x8f40018080810f 0x9442c086a10d16 0x1a2c3528631047a) (w 0x9740b685810d42 0x5b42c086a50c62 0x38433e88748357 0x15d454c8253083e)) (q (w 0x272c12241d187f6 0x130c1e5845d05de 0x20d40e8848d098e 0x1a9435186310b96) (w 0xc01986f70b02 0x746098818f070e 0x215c00a808306bd 0x106c36d847d029e)))))) (q (q (q (q (q (w 0xc3c00783fb10ca 0x74437941e9831e 0x18c43f787610496 0xc3c2be86a50d36) (w 0x239c2d98131031e 0x16cc09881e90066 0xcc0b681ab11ce 0x6ae166872c82db)) (q (w 0xcc0e8c5f90a2d 0x7a62c086a50c46 0x5434682b7007d 0x116449780d50636) (w 0xfec4788875083a 0xd3c4ab86ec807f 0xc1418d803f002a 0x237c34c8677125e))) (q (q (w 0x15e434d87ef0d46 0xcc1fd88f110ea 0xfc3c08710807f 0xc7c0f48033037a) (w 0xcc2ba816d1702 0x1a9431181d0807f 0x177c01f41d18b02 0xa742c3865283d3)) (q (w 0x32c14180d503d6 0xd441e789a5029a 0xc140a88407069e 0xfec20e8459125e) (w 0x237c34d87ef0006 0x259a065c5810d46 0x224c00180cb0f26 0x23c45c0831f03d2)))) (q (q (q (w 0xfec2ba816d0a2e 0xfe007803f0066 0xfc019801b02d9 0x6c10681568037) (w 0x1bdc040403f8066 0x32e00186f30dda 0x6c01989b30bbe 0xfe01981d1007e)) (q (w 0x7040ab818b0ed5 0x26cc2ba80c70196 0xfc2d980330036 0x32e3188258818f) (w 0x1a94065823d04c5 0x32e2c086a10d16 0xcc00d89b3018e 0x2fe0c080be818f))) (q (q (w 0x23c45c0864b0189 0x31c00783fb0aea 0x6e019801b007e 0x6a01fc50902ad) (w 0x28ec379401b8a2a 0x188c2e58028818b 0x101c2be86a50356 0x2a3a014c5df0066)) (q (w 0x312063c3fb023a 0xd24259848d0196 0x12dc0c78029018e 0xa6019801b0972) (w 0x21d442b814f0a79 0x2a3c36d841b0246 0x31c3768865061e 0xcc1fd85750422))))) (q (q (q (q (w 0x12e425b818f0966 0x31600780290036 0x314014879312fd 0x4ac4a1816c8197) (w 0x116421180e113ce 0x160435188350986 0xc3c25980c5091a 0x6c25c84b7031e)) (q (w 0x31628a80cb0066 0x116407082c70b89 0x160434d85831112 0x31401980290f1e) (w 0x14a065c01b0966 0x3143c780cb03ee 0x6c25984b90052 0x14342d2401b8066))) (q (q (w 0x9e415c40298a22 0x179c013815a80a7 0x18ac3098861105e 0x91411589090c52) (w 0x3e4029860d0c8e 0x42c1588014804f 0x4d44fe405387f6 0x11bc3b18102818b)) (q (w 0x60c27040cb88ce 0x9e1e580268207 0xc2048c0970121 0x1f1c29d89150726) (w 0xc62c282c70f06 0x1f3c47883450839 0x32c0bd80308217 0x11643d283fb0216)))) (q (q (q (w 0x1bec3f580cb0f76 0x14404d80148063 0x16b2028c1a70772 0x1eec22c84b30b62) (w 0x1c7c313410b8196 0x42c36e826d05de 0x1eec24684b30f9e 0x16842d8410b8196)) (q (w 0xc40d2810b09a6 0x48e22c80cb0f76 0x55c56a81cb1479 0x2a1432c8137003a) (w 0x53e2ba81a509a2 0x2340178b890ffd 0x3843e1816702ae 0x21840e5867d152a))) (q (q (w 0x249c31386290fce 0x255c163814f0dba 0x42c26881230f9e 0x32c3dd8031034a) (w 0x2bc05f402f88b2 0x227404d885d05b6 0x4dc00e817302ae 0x240c32c840102ee)) (q (w 0x6942ba84d1150a 0x57a046c957046e 0xb1c33980e1036e 0x26e3e78957046e) (w 0xc40d2802f0246 0x1bea017c0cb0f76 0xbc018c7170abe 0x2fe0d481ec815f)))))))) (q (q (q (q (q (q (w 0xbc38b87c701d1 0x145c08d80ea81d3 0x3a43e784730f4a 0x1eec0178717015e) (w 0x1e9a017c4590196 0xf4c34740af88ce 0x22c07540cb8f2e 0xca402e885281d3)) (q (w 0x147c33b868b0646 0x19ac2a885870b12 0x1fc445a88c70cca 0x1f1c3cb83d3119e) (w 0x20b4537405d8f06 0x4bc03582c88217 0xf4c06d815b0eea 0x233c33885ed0c62))) (q (q (w 0x1f1c3c187bb0f2e 0x1874164406b805e 0x17b403580f501ca 0x1e5c46786710c62) (w 0xbc3e387830f76 0x132422d802680d7 0x2ac0ad4027932e 0x17b42e5882f1706)) (q (w 0x9c33886670c62 0xd2400087a501f2 0x1e0c3e3802f00d6 0x1e5a035c7bb0df6) (w 0x3c400080ab90e6 0x1eec37d802f0e2e 0xc343d140db80d6 0x1fbc31e8b1702d2)))) (q (q (q (w 0x19a415f82890c06 0x22d407a86710cce 0x1f1c05588cf10b2 0x16143cb83d300ea) (w 0x101c035802f0f9e 0x8b2072c6fb0f76 0x236455882270972 0xc7c2f6899d0256)) (q (w 0x233c45280e10ce2 0x1e5c03a802f0156 0x1ac3dd86fb01ca 0x9a055c00101b6) (w 0xbc05587a513d2 0x1eec37d87830f8e 0x1614085402780d6 0x3c110406b8f9e))) (q (q (w 0x36e00782ce8157 0xdf2072c00f0601 0x3c49b40f1801e 0x3e6007889281eb) (w 0x21da085c00f1131 0x3c06b411b801e 0x41e007810681af 0x45a091c00f06b9)) (q (w 0x3c0684117801e 0x34635887a4801f 0x3841a288f100d5 0xfec163802f083a) (w 0xc406880270902 0x3aa013c6fb005e 0xfec105813714da 0x14c20740318aea))))) (q (q (q (q (w 0xfec018820d01d6 0x14e0f880268063 0x4ec4d880550d5d 0x3fc264405380a6) (w 0x3ec2c48ad680d7 0x232c0f38247027e 0xb1444889fd0ce6 0x1f1c017880d04ee)) (q (w 0x1e5c3e187170f06 0xac401840d18f76 0x1f3c03587a507f6 0xb14013802f0fda) (w 0x1eec3cb83d30e2e 0x123401f403181a2 0x18bc3d28835098a 0xc413482f100d6))) (q (q (w 0xbc3cb83d301a2 0x1eec38b82c5004e 0xfe38187a48063 0x762000c2c50002) (w 0x438b406b8972 0xec0ab40018062 0x1e9407085090632 0xb4c01380b514de)) (q (w 0xfc5d685168063 0x230c3e78277058a 0xee3e187170002 0xbac31488610061) (w 0x1c5c00082c50076 0x13243c386708003 0x1eec3cb802f07a6 0x14c441583e88063)))) (q (q (q (w 0xdcc01085c08077 0x65c24980b9016e 0x77c26281e7027e 0x175c41a88b70546) (w 0x189c316862f0fce 0x9dc136881507b2 0x8040c480c88043 0x41c1f1809f0122)) (q (w 0xe1c01086dd0346 0xbc035838d0d5e 0x15d41a487c70f06 0x6dc0138001012e) (w 0x1eec3e186ad0c4a 0x230c3e140218062 0x9c01081a50136 0x18943e140218002))) (q (q (w 0x205436e40218042 0x1ae50c8a26807f 0xc400080370f49 0x50c1514037804e) (w 0x231435a8623038a 0x2d3a048c2c704ee 0x16d4411808d811a 0x1f3c2598b9302ae)) (q (w 0xbc26e81830122 0x40d280210f06 0x2460768031004e 0xb1c46288270cc5) (w 0x27e5c484d08137 0xde01b80910a85 0x15ac279818d09f9 0x15dc3258537067a)))))) (q (q (q (q (w 0x2442da808c8123 0x55c411811302ce 0x1f3c4ab84b3046e 0x40d28021006e) (w 0x2e3201bc031004e 0x14dc19e85af03a6 0x27a046c4b30aee 0x2342da86af029e)) (q (w 0x55c00588230212 0xdc04d87cf0966 0xc40d28021005e 0x9a000c0270002) (w 0x9e0108001024a 0x84000833700a5 0x52c5464001804e 0x100c072402181e2))) (q (q (w 0xbe26e8102804f 0x2cba018c8170f49 0x1a5c3cb4037810a 0x21632a87a480a7) (w 0x600084110f61 0x151c2a483c90489 0x26e001810c8123 0x27e3e2801b0f55)) (q (w 0x1ef205ac4ad031d 0x1f2a05bc7a90036 0x2064c7ad0036 0x25fa000c2c70e6e) (w 0x1eb40da40d18192 0x1e3400d879881cb 0x3c601987a681db 0x1f240f784031715)))) (q (q (w 0x1e400a40fb8aee 0x8642b2802080f3 0xfec08e80d50382 0x52010c0010412) (w 0x15dc158833d0e52 0xce4041836281ff 0x4189807d030a 0x2c4095834a80fb)) (w 0x20e2c085270d32 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,67),(2,8560081975006121230376),(3,990910129816936500),(4,207993875794555023565875363844),(7,9408879932815282085928),(8,38387305910391853193601070),(9,47834460299289),(10,9798992004),(11,117111478222900),(12,487301963791058882442325576713708761366572),(13,17114521721),(14,1108009218089869447),(16,968391031765803048),(19,118211661054084),(20,25636626539),(21,1108007568553697430),(22,208913316880444),(23,129757875568680),(24,116556756353111),(25,17114497145),(27,689131017068421240),(28,7464181779111790084725943323541548),(29,38387896242242555535286345),(30,8560307180278673342613),(31,21476016248),(33,7261372540169318046952295357693998),(34,63140479963008150377349954480201842692),(35,66498484090637877402304657),(36,176477454934023),(37,6896712543703496560643748416135188),(38,7708202108151978703014573067747357),(39,1697904893911859225),(40,557138911773334887366260826248),(41,109959216635991),(42,9408879927317052858409),(44,14295834777),(46,7379238118070464249916),(47,70126183936239890450153512),(49,801735851965055028),(53,572010485298929737),(55,66527366406217),(56,1720583986340683836),(59,178283314408939000453610389508),(60,689131017068421252),(61,79723788034088),(62,118211795820584),(63,84121834545192),(64,544993835538260034),(65,118206023802983),(66,116556286402647),(67,80274080735272),(68,40134926188561),(69,84121834528808),(70,631424986422679044703336316969),(71,110510717607976),(72,7464199113597365744377433227280442),(74,574472188497092523602652307496),(75,110511187370024),(76,202331615248429),(77,69277353435177),(78,52291945363584463420923956),(79,1035897191648772182),(80,117656267980885),(81,8302034749398522765457),(82,15053115179580162408514),(83,1013428127148482695),(84,208915397255197),(85,12483674284),(86,7637749278217530892329),(87,1144030862041161821),(89,8523817063),(90,1013432526134952140),(91,1008875593884500054),(93,631419546256495281921452195974),(95,8301863579623441440808),(96,62871743399174749788635270),(97,1878125300434034773),(98,4026941465),(99,968391031631585332),(100,69277353599062),(101,900789752516321305),(102,117661972430864),(103,1878131349962588245),(104,69277353426969),(105,3394583743570108399636),(106,11073388584),(107,1040451924875976851),(108,116556353404953),(109,103915527053364),(110,202317387866129),(111,8560118009300698333224),(113,828752501658509364),(114,7895778487227327889474),(116,7932789085460417675304),(117,968358042658701432),(118,900789202827526216),(120,116556689252436),(121,255044967938475229056057442350),(122,77077544414117043620905126),(124,959376132037197876),(125,1144041314046369993),(126,8301863581822665949236),(127,8523364151436311208068),(128,8120885333),(130,13208332681420103868489),(132,9408970008107035582668),(133,6789185535630768283700),(135,7248248854),(136,1540278906820091926),(138,86321931657268),(139,1013427026496037017),(140,84122639835188),(141,8117526774614909304884),(142,117108257234996),(143,8302016735000147902584),(144,8560118003803140194344),(145,8560248631284561641524),(146,1040449724912705576),(147,140202699579596),(148,707149264204210309),(150,153937332346899),(152,1153061707776221399),(153,127007082979368),(155,1148544363515273416),(157,1148544913002586313),(160,767549121592691507540082606084),(163,76775866388575340004229286),(164,517290349103919262924207028252172444090412),(171,1040453574142926980),(174,38085258954455229361668140),(178,8523350635138326626344),(181,8560307180824805031988),(184,4685972954210288287802),(186,5172633488774476053746941877870742),(188,77380661402825823706374290),(190,269902968419197943425664499761),(193,15638257704),(194,15638011944),(195,1040423332942479400),(199,14631420108),(202,6174507030),(204,8523522077),(205,8523364146485623144488),(206,1042377552306031876766913732630),(207,1548409),(208,127004801294376),(214,7895751457382488096808),(215,1315079681179164676),(216,56630687694889),(217,950360687451996212),(218,572023680243867714),(220,70126183868674899044253736),(221,1441218408326119449),(222,1013428127953821748),(224,101715093651496),(225,6789194543930004275240),(227,7674552683927042113669),(228,1315079681447600132),(230,23623114843),(231,1044959371517657128),(234,69825498677273),(235,11074052148),(240,170427658084359),(248,1144041313375166617),(249,828760198239789108),(257,56629748113433),(258,9445881510652762874046),(259,227056063922217),(260,968391028141760564),(263,6936804518167793008680),(266,1711554781082394697),(269,69827176546352),(270,193528878342224),(271,123155570753623),(275,1148540514956050552),(276,983027758150590121552694681609),(279,126034501461787381667758092),(284,69824693010461),(286,202323562160225),(289,123159664861280),(292,47834460635186),(293,175929981485081),(299,792313664997628419433094922281),(304,202315508588585),(307,963854438668599336),(320,12550823988),(321,12013690932),(322,69827109421148),(329,103916265431092),(333,828760198978109492),(334,846774597487591476),(335,846777896022474804),(339,11437458731452430729220),(344,1040449725516685447),(349,125732196278453124106231830),(352,32038969419713175794016260),(353,119861063303365),(363,842263300809064500),(368,3221536790),(378,32039854985043498058162180),(379,262474421489161483201370275844),(385,59379802251293),(396,123709353992340),(398,954875284611965060),(406,59485042142226403696183686003423232004),(409,9408884439714182586569),(437,702645112807268373),(438,8301958159064376705157),(448,117661972291668),(449,193520556679241),(456,1013431426489106552),(465,1941645),(477,14647043593583743614985),(483,1585320400987480137),(496,123709689569481),(514,9224371956933029240979),(516,7933005276386017091636),(528,69827109421116),(538,122060220711062),(548,1144031967324389497),(551,25502367789),(552,117661972529180),(562,69827109331036),(595,1040471),(599,116558702321757),(605,1144037465621504206),(621,27381252195),(630,69827176489001),(631,3800421132488621236246),(635,1071984270166769830),(637,27716755543),(649,8120967255),(650,991273),(651,1148541614467752086),(657,15906472108),(671,477434892520071193),(677,1914090322020401200),(686,1945622115810689074),(690,1112490274037334068),(712,6912548889),(714,162734633459748),(724,210015244574814),(726,9445746396616157536401),(730,1013431426018943096),(732,1787965337157812228),(733,224857241919534),(734,14352044320389790793794),(735,1823994134176776196),(740,391859901523345433),(743,1657385142522028080),(747,3481873),(755,3449113),(757,3514649),(758,3547417),(759,21475172381),(767,3449129),(771,1783483730447679532),(772,1819512527466643500),(785,3547447),(792,3547457),(799,2951807851951399550984),(800,47833655091225),(805,1040455223410835663),(812,1013429776952729720),(813,3481897),(815,1697926886695206991),(827,3383655),(829,483350),(833,463918595072901145),(837,3481969),(838,959370085729984564),(847,25636626542),(855,119860593524856),(871,20804460594),(879,139647641436281),(881,208913383661597),(885,8523669545),(898,202317522083857),(901,74357498236005668173193351),(906,11806461201007570526230),(920,770030744179842629739735072788),(921,3468379744108309430294),(936,117658213859389),(937,123709890871453),(938,18790686728),(939,2150165700526935801807229237116932),(941,1697979119738609705),(942,56826565841011078508630176460699648004),(948,122407650373614629156364354),(955,15906472125),(956,1008928926104912016),(964,1108007568822427783),(970,4021795574920528740398),(983,2150190459327278751536607739977749),(1002,25636626526),(1003,1540282755446382614),(1007,127008023060519),(1010,3383639),(1011,3383607),(1015,3416445),(1019,153937466564628),(1020,210015244730471),(1021,15906414781),(1022,193520556695625),(1024,3210102802479491235860),(1027,227057674731542),(1030,753709),(1031,1148539965200285846),(1032,3383679),(1035,8523538517),(1038,549498534341771312),(1039,572016533216919632),(1041,1013422626637553797),(1042,1013430326977044532),(1047,3416405),(1050,3514721),(1052,7859258815441166639156),(1055,959382182505422900),(1056,9408852905719019782279),(1057,968391031027605556),(1058,8560307161585163599924),(1061,1022418281489924148),(1064,8117535783463230349364),(1065,262470492037476332793191841836),(1071,1044947826982305928),(1080,202317522141225),(1084,6789122479187865673780),(1086,77379554458553868021375096),(1093,208928685113389),(1095,3375164),(1099,26391030841352),(1101,1044959371853865012),(1102,8117414155484079988869),(1103,63140804521182237622882293568648888364),(1107,572024229193990182),(1114,549492487027818556),(1117,2810167),(1119,210015244730415),(1123,486442092244631612),(1124,53332622934076),(1127,193520556802121),(1129,2621481),(1131,8188166204),(1133,130857387614409),(1137,6510190652),(1142,262471398990104467996462661676),(1144,1148541614467727495),(1146,1144038015175876768),(1148,20804059161),(1149,2550341640),(1150,3394583760612538630164),(1151,69827176546364),(1152,3210102802481169088534),(1153,8302025743298712567953),(1154,2629913),(1156,26389956968468),(1158,227054990180374),(1160,8523579452),(1167,53332488618032),(1168,20804460582),(1174,27649343536),(1176,123709756711113),(1177,2621469),(1181,1108009218089869510),(1191,69827109290044),(1194,8523817054),(1195,1148541614467260563),(1207,1148541614467727510),(1209,126454307012669),(1212,20803952659),(1213,1585336894333083733),(1219,1878054376632254524),(1223,14942159953224739758086),(1231,20804157465),(1235,227055460081689),(1236,25502122043),(1240,140202431144134),(1245,66526963810396),(1249,196819494387759),(1253,2621499),(1254,905298849701363728),(1266,32987026735124),(1270,20892398829588),(1278,4026941462),(1285,56628070391830),(1295,170431214927919),(1303,1585320401457348681),(1315,828750302635262087),(1323,53332421566486),(1324,8523817070),(1326,2150175605558665681361281499701254),(1328,841883854657747412419073966085),(1330,122060220711091),(1344,8560307180278942072964),(1349,9445746393866841620625),(1353,21475172369),(1360,9371914347487110922366),(1362,1148541615004549240),(1373,262471398990104467996261335084),(1378,1783483730447704108),(1379,122060220457095),(1385,193520556818509),(1392,8191322730618124664967),(1396,9076870068535266394247),(1409,8523817047),(1410,905307647540011128),(1413,262470492037476332793393266734),(1424,20805214246),(1432,8302034753246343667857),(1441,2621485),(1450,1564845),(1455,6510313559),(1470,1148541614467727558),(1472,1108007568553976006),(1481,9408884439714182652111),(1482,153933305790469),(1483,56630687506439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595119 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x92a058c0290495 0x5c06540c98192 0x111c3c440cb8f76 0x1594071818f002a) (w 0x8400381038412 0x1bb2083c11d0382 0xc37b86fb0102 0x31c081407d80fa)) (q (w 0x4740e08021000e 0x8600080d500fa 0x1f600082670de1 0x31c00080d5020d) (w 0x204403840818002 0x1a6416686310fde 0x15ec37086a50d36 0x1bec01086f3037a))) (q (q (w 0x86000807d0102 0x58a081c0b30de9 0x5403f81c300b6 0xa0416f831b0462) (w 0xa6c08b80e3107e 0x4740e0829f0366 0x8202dc00101aa 0xf840914021894e)) (q (w 0x418981851262 0xfec41c846480ff 0x3fc25d41078002 0x41c27687c302ae) (w 0x16841fd80070412 0x41e00084bd0b0a 0xc08380e50f61 0x6f44b940e58042)))) (q (q (q (w 0x15ec246875b0f6a 0x41e0008955129e 0x5406b80ff0585 0x82442183fb0562) (w 0xb3448840d78002 0x41c3dd81bd0e2e 0x4003845901ae 0x69424088f4800f)) (q (w 0x1fbc40880710ea2 0x1a9434d86990c62 0x209418c857b031e 0x168400387b10f52) (w 0x4072811d0042 0x145437d4007894e 0x138a003c021000e 0x3540c1802f0ff6))) (q (q (w 0x144c13340218002 0x4040805b0486 0x16c133824300a6 0x14e00080590102) (w 0x3ac407405b8a2a 0xfec0638209044e 0x95a040c0010f62 0x199456989cb078e)) (q (w 0x13ec24c8a570c4e 0x51421280030486 0x28c2f78716818f 0x209454986dd0cb2) (w 0x1da443840a38002 0xc7c0ae86090862 0x15cc29b84fd089e 0x78c0ee87c309ba))))) (q (q (q (q (w 0x15542ad827d03b6 0x1fbc34586cf1242 0x18a431687e70fca 0x51400180a30c4e) (w 0x1abc1d387cf154a 0x1e5c0638319104a 0x408e80590f8e 0x14c02d87cf0102)) (q (w 0x144c3794053800e 0x1c37e801b0de2 0x1bb202cc0530df6 0x1bc378405b80fe) (w 0x12037c6fd0036 0x5ac36181a100f6 0x148c34680dd0466 0x840e7851b073a))) (q (q (w 0x1bd426e8183005e 0x1a8434580d500de 0x164000805b0afa 0x16602986fb000e) (w 0x1bf400d809b0de1 0x1c02980590df6 0x18c405880c8800f 0x15e434c88110d4a)) (q (w 0x15f4203804e8037 0x1a9431889330036 0x1a027c0070afa 0x7945854053826a) (w 0x23e417581cd0ffa 0x18bc33883830006 0x178c2f585ed0fce 0x1c02780ca80b3)))) (q (q (q (w 0xe4467405b8002 0x1884165868b106a 0xc4cf80c50c3e 0x194004827f07a6) (w 0x101c0ac8155172a 0x19ec00b87970006 0x1f0c3dd800700a6 0x19ec02c8001009e)) (q (w 0x1e5c3e387c300a6 0x13c00387bb002e 0x2d5410240098002 0xe7416181270a46) (w 0x60c0178b93039e 0xe600080d509ba 0x2423782cd00b9 0x16c3e780390f86))) (q (q (w 0x13c3dd80170b66 0xe4408d40098002 0x15dc3258ae909e6 0x149c3e184dd0306) (w 0xfec2c288ff0a4a 0x40de8717059a 0x46c22c81948073 0x145c4788b810256)) (q (w 0xe43e785750966 0x6f438b83fb059a 0x402787b10012 0xe6486888e8013) (w 0x181c0a088bb0451 0xb2c0ac8b9502aa 0xc48680390bc6 0x101c192813d0cf6)))))) (q (q (q (q (q (w 0x1a0c0f28b970f8e 0x1e5c0048007064a 0x402787c3002e 0x19dc021859a80a7) (w 0x178c2a9855707ee 0x19ec00187f71002 0x1661668325027a 0x1b8c28f817f045d)) (q (w 0x17dc30481af04ca 0x1fbc02c80ef131e 0x79402982cd0576 0x1f0c5cb83250d06) (w 0x5c3cb87c70006 0x2409e804f0cf6 0x152a029c001000e 0x17a41eb826d0a4a))) (q (q (w 0x15c0ac86dd09ee 0x6840028061010e 0x148c346823302d6 0x840e7851b073a) (w 0x14c26e8183005e 0x5c09e879701aa 0x40278009000e 0x19c410e88508013)) (q (w 0x56431f85ed060a 0x1eec1e98001026a 0x1e5c03a8717037a 0x1c004804f002e) (w 0x17b43aa40218002 0x1d423788cf0ce2 0x1c00480170f2e 0x402787b10042)))) (q (q (q (w 0x2410180068043 0x402780170f2e 0x7407c893a805f 0x192c1c8811f083a) (w 0x1eec01787c30aee 0x13c3d883fb0042 0x2400386410002 0x402780170f2e)) (q (w 0x51419284ee800f 0x5404581b88013 0xcc0da86fc802f 0x70400ec6fb0dee) (w 0x860008003000e 0xd9442f80bd0ef1 0x37c090805f158e 0x61404b8409002e))) (q (q (w 0x406a80e3024a 0x27c0268718805f 0x1e542a88104809b 0x26a42ce859f145e) (w 0x2bc076809f0186 0x8fc15b80710f4e 0x454085884b053e 0x1a943188003000e)) (q (w 0x204433b869b0fde 0x15e435188350d32 0x1fe44b9404f8002 0x1a644088585129e) (w 0x1343d340538af2 0x8f402784af00a6 0x188c3f786770d16 0x1a9434d86990d42))))) (q (q (q (q (w 0x13600180070af2 0x1a2c4d4817d0b9d 0x1aec35f84910fde 0xec29387f900d6) (w 0x16141e9881f0a3a 0x1f3c3cb87c308ce 0x59402687a50f8e 0xbc06a8003000e)) (q (w 0x425e807d0042 0x8fc15b80f28077 0xf4c08a810b053e 0x13600087c30f2e) (w 0x162433b89c30085 0x22d433285510b0e 0x1c5c16688c70992 0x59423387c3009a))) (q (q (w 0x1e943cb83d301aa 0xec00080070066 0x8425e8003005e 0xc003801d00fa) (w 0x1aba010c515003b 0x4ec02a83371362 0x1bac3e1402f8f86 0xcb201dc5a103e2)) (q (w 0xa842ca8559004a 0x4fc3f386770bfe 0x225c313862b0286 0x78c13482ef1416) (w 0xec3e7802f004b 0x1bec00e80030692 0x247a01dc0210f62 0xf4c00387a508ce)))) (q (q (q (w 0x84134803b0f2e 0x86289801d803a 0x21201dc133030d 0x7600e80070042) (w 0x92a010c00701b1 0x297402540438f96 0x119c4dd84c90936 0xa44bd87150272)) (q (w 0x20bc35285ed0c62 0x20d434c88110d36 0xcc021857d0d46 0x842be86a50c62) (w 0x8600e8003000e 0xa600384670f49 0x2734002404383aa 0x27b412a826d03b6))) (q (q (w 0x354025c1351212 0x64a026c001030a 0xe8c0988179090e 0x138c270819b0622) (w 0x1c14e856d0506 0x15d406a82d7030a 0xbd44c3404f8002 0x238c314849d0926)) (q (w 0x13c15b82eb1192 0x1f1c25e8b5f0f62 0x1c3d287cf0692 0x13407080f70b66) (w 0x1c3d284bd0052 0xa6010801d0086 0x444d80270ae1 0xa41b5804a804f))))))) (q (q (q (q (q (q (w 0x740a880d5030a 0x401080070f4a 0xb843ef87c28053 0x1ec41a48135004a) (w 0x1382012cb5f04d2 0x92021c4e3019e 0x119c00e80290006 0x9600380210f4a)) (q (w 0x1e943e3853f0f2d 0x740108025000e 0xa7430d8b20803b 0x1c01e80010086) (w 0x291c43c80148043 0x9600081150346 0x43c315851f0339 0xa6a014c13505d6))) (q (q (w 0x414e404b8002 0x13e000829e809b 0xa4a029c0010231 0x40e440558002) (w 0x16600081d680af 0x226a02dc00101b5 0x4422405d8002 0x186000811480bf)) (q (w 0x73a032c00105ad 0x406a406b8002 0x1ee00081c080df 0x38a03fc0010139) (w 0x410740818002 0x21e00080fc810b 0x592045c00103e5 0x4031409b8002)))) (q (q (q (w 0x61405380168003 0x5e037807b0102 0x1840af812900f1 0x11c05a815680c7) (w 0x11e4818061113a 0x1e6003807b0135 0x6ea04dc8170f51 0x1a9452c86310a1a)) (q (w 0x67204ec0030afa 0x27e09a88f903ca 0x1e92051c1990e2d 0x95417040a18142) (w 0x1ebc53085b8815f 0x155413e888b0c0e 0x197431189790546 0x189c35585e30c9a))) (q (q (w 0xfc409e89a70fae 0x1eba058c1e703ca 0xa8c4fe87310596 0x23f205ac13d0cf6) (w 0x2f60f287af1576 0xe407b852105ed 0x2f416589e511ae 0xfc409e84a1094a)) (q (w 0x2c405a855504fe 0x29201cc13d0cf6 0x1f543c785bb042a 0x1fbc40888db00e2) (w 0x14942978631105e 0x1a9434d86990f6a 0x1eec2be80b314b2 0x1edc003879d0006))))) (q (q (q (q (w 0x1c3ce809b003a 0x20c3cf409b803a 0x1bd2052c0070f4a 0x20e04d80170106) (w 0x29940a5808b0029 0x1544275831f086a 0x149c2d485a5091a 0x1bea045c6771022)) (q (w 0x20e04d80170106 0x1c4415b8061009d 0x1fbc40880a900e2 0x1a9434d86990c62) (w 0x1bc05280b30af6 0x13e081807b0b0a 0x1c1438b80250db9 0x22c35586850152))) (q (q (w 0x1e943e187970a4e 0x1bc003807b0102 0x20c02786fb0b0a 0x88c29788ec809f) (w 0x296414284210cbe 0x146c1ce85230afe 0x138437786f70df6 0x3ec0c1806b00f2)) (q (w 0x1c2c2804f09ba 0x26c03785a10006 0xfa038c09d009f 0x1b0443e8631034e) (w 0x16843fc85b10146 0x1c43d287c30b0a 0x27a01fc09b000e 0x18c4311868b0132)))) (q (q (q (w 0x1fe436086bd0d7e 0x161429387c70006 0xfc03887c30f2e 0x22fc008403f809e) (w 0x11c43f786c10b36 0x84453861b0c46 0x2743d287c70542 0x17c0a3827503b6)) (q (w 0x161429187770426 0x1384035851b073a 0x15dc07d8183007a 0x1bc027803f09ba) (w 0x26c2d08003000e 0x227a010c5150023 0x14b4251844f02e2 0x86c0ee88070fde))) (q (q (w 0xb8431386290cf6 0x9a42c2813511a6 0x13b401087c2807f 0x1e5a027c0110b0a) (w 0x26c2d0804f01f6 0x116440e404f8042 0x13542698171078a 0x1a7c3ea848d0946)) (q (w 0x16d42d6405f8b0a 0x19ea035c1a51516 0x1f5402f80b9032e 0x189c31688110bae) (w 0x1b7403983d71526 0xfc37d81a500d6 0x1c5c2d085b10f8e 0x1e9402782690472)))))) (q (q (q (q (q (w 0x4400180070042 0x1c1c040118136 0x4043d681ac8043 0x8600880030042) (w 0x8400380110141 0x1cc44bc40218a2a 0x1ec201fc13d01ce 0xc2008c0110042)) (q (w 0x4600380111606 0x5a010c0f10f49 0xcc07686fd01f6 0x1eea018c07d000e) (w 0x3c00b404f816e 0xc43cb87cf0df6 0x5e00e804f00fa 0x54a018c6310191))) (q (q (w 0x18243d785bf00ce 0xa8c4bc8555089e 0x79c3f387ef0bce 0x189c314862b03ca) (w 0x19ec13682ef05c2 0x25436e813500bf 0x6143e380210006 0x3c00387c30966)) (q (w 0x9a007c0110f9e 0x25bc01585670ad6 0x12cc2ba81851082 0x15543f780a8804f) (w 0xae17589fd0c52 0x840078717059a 0x1f3c013812b000e 0x13c00d87970022)))) (q (q (q (w 0x3e0088017003a 0x5e3d880330f65 0x3e0088007001e 0x48406f81db015d) (w 0x1bec03d8097028a 0xcac01180768037 0x23e42e488fb0e62 0x1f1c01f813d0072)) (q (w 0x4f43e3800300be 0x1bc3cb81850036 0x1c00880210202 0xec0024023801e) (w 0x163c2028233011e 0xc44552818f0a46 0xccc27184e10b6a 0x6143e7806f09ba))) (q (q (w 0x9c01187c2804f 0x61400d801308a2 0x109408087bb0f2e 0x84037801d001e) (w 0x1b7a007c0070022 0x6e37e807b017e 0x6c550819f0109 0xcc37e807b0f66)) (q (w 0x1a940188011000e 0x4400e804f0afa 0x21c07481608037 0x8e03d8061034a) (w 0x154428e8a1f0031 0x167c4d4802d0aaa 0x1f9c33b87ef0152 0xbac3138629101a))))) (q (q (q (q (w 0x1f0c00cc2cd08e6 0x1e4013c7170f8e 0x8400186fb0046 0x13c0078349000e) (w 0x4400d87b1003a 0x1a242cb80908047 0x34c1b4836f0a52 0xb2c3d780bd033a)) (q (w 0x267c0f2855b0052 0xa609a867b11f2 0x2d0c17783bb1589 0x17ac313812d0eaa) (w 0x19ec01486210fce 0x1f1c014c7c3026a 0x5340ba8004805b 0x10042c7823316aa))) (q (q (w 0x148c006800b006a 0x2e4c1ce8a81031e 0x13740c184e109c6 0x840378003005a) (w 0x5443d884b30692 0x1f3c003800f0046 0x7400d8011009e 0x12c13a8248800b)) (q (w 0xc9403d806f00c2 0x361a480790f86 0x1f0c006801908a1 0x10941a4800300f2) (w 0x1408087c7001e 0x3600880070042 0x1bec3e380030051 0xc9c3ab80428033)))) (q (q (q (w 0x240430d8731075e 0x9d40ed82a50e66 0x2c00f80010176 0x138c1ce831d0a46) (w 0x13740c184e1007a 0xc00984510032 0x1f3c3e383f100de 0x4f4212800f0692)) (q (w 0x84080800d0df6 0x1600280070022 0x36379821f009d 0x24b2007c5150009) (w 0x2df415b831f040e 0x13942b6856b009a 0x16418b80410746 0x29c582801500a6))) (q (q (w 0x1f3c3cb802f12ae 0x141348011001e 0x660d480468027 0x71c028807f0159) (w 0x1b741ef803700c6 0x1841b68089031e 0x6945708015034a 0x78c4ab84b300c2)) (q (w 0x9c1a484e9026e 0x1c010800309d2 0x1f3c002801d001a 0x15400c401b8022) (w 0x13442b883eb004a 0x23435787530802 0x2c4ab85750212 0x208c0d284b302ae)))))))) (q (q (q (q (q (w 0x2e259815709ba 0xa8420981dd0089 0x15542a9830503c2 0x1fbc28d80a909ca) (w 0x18a418187e7105e 0x1400182eb0c4e 0x2c38b82cd08e6 0x13740ab801f00b2)) (q (w 0x1f3c259801b0f86 0x4c1a4800f0f8e 0x4400680070042 0x1bf2005c005003a) (w 0x1122007c6fb0066 0x2c00b40138066 0x2e0038011001e 0x2a9200bc2690361))) (q (q (w 0x1c2c0608367073e 0x15cc1f380931662 0x5bc0c840198666 0x400a805b0156) (w 0x13d413a833b0a72 0x1f9c0ed82a309f2 0x334549862705c2 0x1c21281450032)) (q (w 0x137427f805d0ae6 0xccc3a981a500c2 0xaa00ac4dd09fe 0x6622882cd028a) (w 0x1e5c00b87c3002a 0x9a401081010f9e 0x34007800b084a 0x14003801d0022)))) (q (q (q (w 0x9f42508852801b 0x1f5c0888b4303ba 0x18b410a89210546 0x20bc3f787e70fca) (w 0xfc42fe85fb0cb6 0x164c0a44015828a 0x157441787ef0d16 0x136c30d861f0c46)) (q (w 0xaf42dd82a70582 0x77413482e91686 0xa9c1a68260802f 0x18b43f3890d0d16) (w 0x7d403680170c4e 0x51413483f103f6 0x1b402b4017802a 0x16f40ee85f503f2))) (q (q (w 0x1fbc061821510a6 0x92430d8321105e 0xaf402682750d9e 0x9a41748b43056e) (w 0x6fc0018005002a 0x9d400080f4802b 0x2484151831f03b6 0x5431387e7121a)) (q (w 0x51400b81bf00ca 0x1f0c26e80050006 0x3c00280610012 0x3408087cf0f8e) (w 0x1c00880210016 0x8400584250032 0x344000c0070022 0xba004c4250022))))) (q (q (w 0x243e787970b22 0x2600880050002 0x2e46989050ea9 0x4002800900ea) (w 0x142c887c28013 0x4400480130002 0x1f943ae400d800e 0xfc486807500d2)) (q (w 0x234c00586270092 0x13a41f8813d0f8e 0x4c3d88003001a 0x8400080050012) (w 0x70022 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h27 h28 h32 h44 h52 h56 h58 h59 h62 h64 h91 h108 h114 h120 h122 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2595119 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1030,(R u121 Z2102 121),Z3512⟩,⟨Z176,(R u121 Z1268 121),Z2368,Z3823⟩,⟨Z480,(R u101 (R u65 Z1703 65) 101),(R u114 Z2677 114),Z3943⟩,⟨Z690,(R u101 Z1896 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4094⟩⟩,⟨⟨(R u1 Z36 1),(R u85 (R Z1075 u69 69) 85),(R Z2168 u122 122),Z3578⟩,⟨Z291,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u15 Z2395 15),Z3862⟩,⟨Z503,Z1770,(R u62 Z2773 62),Z3991⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u101 Z1939 101),Z3211,Z4118⟩⟩,⟨⟨Z87,(R u21 Z1130 21),(R u37 Z2278 37),Z3658⟩,⟨Z401,(R u62 Z1510 62),(R (R Z2456 u44 44) u64 64),Z3886⟩,⟨(R u27 Z528 27),Z1811,(R u56 Z2862 56),Z4023⟩,⟨Z894,(R u101 Z1998 101),Z3327,Z4149⟩⟩,⟨⟨Z141,(R u56 Z1195 56),(R u62 Z2335 62),Z3752⟩,⟨Z459,(R (R Z1552 u96 96) u126 126),(R (R u114 Z2589 114) u122 122),Z3918⟩,⟨(R Z614 u108 108),Z1867,(R u121 Z2936 121),Z4045⟩,⟨(R u27 Z944 27),Z2048,Z3420,(R u27 Z944 27)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1038,Z2122,Z3524⟩,⟨Z180,Z1305,(R Z2379 u126 126),Z3828⟩,⟨Z488,Z1727,Z2700,Z3949⟩,⟨Z699,(R u37 Z1906 37),(R u62 (R u57 Z3112 57) 62),Z4102⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1080 21),(R (R Z2191 u44 44) u59 59),Z3615⟩,⟨(R Z323 u5 5),Z1434,(R u15 Z2402 15),Z3868⟩,⟨Z510,Z1782,(R u56 Z2812 56),Z3998⟩,⟨Z821,(R u37 Z1959 37),(R (R (R Z3236 u31 31) u59 59) u64 64),Z4124⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),(R u101 Z2307 101),Z3668⟩,⟨Z405,(R u32 Z1514 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3900⟩,⟨Z542,Z1818,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4028⟩,⟨(R Z908 u50 50),(R u56 Z2017 56),Z3337,(R Z4157 u124 124)⟩⟩,⟨⟨Z155,(R u56 (R u32 Z1200 32) 56),Z2342,Z3760⟩,⟨Z465,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2594,Z3926⟩,⟨Z618,(R u37 Z1873 37),(R u121 Z2941 121),Z4080⟩,⟨Z959,(R Z2058 u120 120),Z3436,Z959⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 (R Z1059 u5 5) 21),(R (R Z2141 u44 44) u58 58),Z3564⟩,⟨Z184,(R (R Z1314 u28 28) u58 58),Z2385,Z3833⟩,⟨Z495,(R u114 Z1750 114),(R u37 (R u21 Z2720 21) 37),Z3954⟩,⟨Z720,(R u37 Z1911 37),(R u121 Z3144 121),Z4107⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1104 85),(R Z2196 u59 59),Z3619⟩,⟨Z353,(R u21 Z1456 21),Z2413,Z3876⟩,⟨Z516,Z1796,Z2823,Z4008⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1972 37),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R Z4130 u124 124)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1168 85),(R u101 Z2316 101),Z3710⟩,⟨(R u1 Z414 1),(R u62 Z1518 62),(R Z2483 u108 108),Z3906⟩,⟨Z565,(R (R Z1842 u44 44) u52 52),(R u57 Z2923 57),Z4036⟩,⟨(R u114 Z925 114),(R u56 Z2025 56),Z3380,(R u114 Z925 114)⟩⟩,⟨⟨Z159,Z1220,(R u62 Z2346 62),Z3764⟩,⟨Z471,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2639,Z3930⟩,⟨Z651,(R u37 Z1882 37),(R (R u121 Z2945 121) u122 122),Z4084⟩,⟨(R Z988 u91 91),(R u57 Z2067 57),Z3456,(R Z988 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1064 85),Z2161,Z3572⟩,⟨(R Z270 u5 5),(R Z1337 u122 122),(R u15 Z2389 15),Z3858⟩,⟨Z499,(R u114 Z1755 114),(R u101 (R u85 Z2746 85) 101),Z3960⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u101 Z1934 101),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4113⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1110 85),(R Z2220 u108 108),Z3641⟩,⟨(R Z378 u16 16),(R u32 Z1501 32),Z2425,Z3881⟩,⟨(R u27 Z520 27),Z1800,Z2850,Z4017⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1988 101),Z3321,Z4136⟩⟩,⟨⟨(R u65 Z127 65),(R u56 Z1189 56),Z2329,Z3721⟩,⟨(R u65 Z443 65),Z1543,Z2488,Z3912⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1854,(R u57 Z2927 57),Z4040⟩,⟨Z930,(R u56 Z2031 56),Z3399,Z930⟩⟩,⟨⟨Z172,(R u57 Z1242 57),Z2356,Z3786⟩,⟨Z475,(R u37 (R u1 Z1677 1) 37),Z2644,Z3935⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1891 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4090⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2080 57),Z3500,(R (R Z1014 u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1033,(R u121 Z2106 121),Z3515⟩,⟨Z177,(R u121 Z1271 121),Z2370,Z3825⟩,⟨Z481,(R u101 (R u65 Z1704 65) 101),Z2683,Z3944⟩,⟨Z691,(R u101 Z1898 101),Z3105,(R Z4097 u124 124)⟩⟩,⟨⟨(R u1 Z37 1),Z1076,(R (R Z2169 u108 108) u122 122),Z3579⟩,⟨(R Z296 u69 69),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u15 Z2398 15),Z3863⟩,⟨Z504,Z1771,(R (R Z2803 u120 120) u126 126),Z3992⟩,⟨Z814,(R u101 Z1941 101),(R (R Z3232 u59 59) u64 64),Z4119⟩⟩,⟨⟨Z88,(R u21 Z1132 21),(R u37 Z2287 37),Z3661⟩,⟨Z402,(R u32 Z1511 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3895⟩,⟨(R u27 (R u15 Z529 15) 27),Z1813,(R u56 Z2863 56),Z4024⟩,⟨Z897,Z2009,Z3328,(R Z4151 u124 124)⟩⟩,⟨⟨Z149,(R u32 Z1196 32),(R u62 Z2339 62),Z3756⟩,⟨Z460,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R u114 Z2591 114) u122 122),Z3921⟩,⟨(R Z615 u108 108),(R Z1868 u108 108),(R u121 Z2937 121),(R Z4047 u124 124)⟩,⟨(R u27 Z945 27),Z2050,Z3432,(R u27 Z945 27)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1039,Z2135,Z3525⟩,⟨Z181,(R (R Z1310 u28 28) u58 58),(R Z2380 u126 126),Z3829⟩,⟨Z489,(R Z1735 u50 50),(R u37 (R u21 Z2710 21) 37),Z3950⟩,⟨Z705,(R u37 Z1907 37),(R u57 Z3117 57),Z4103⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1083 21),(R (R Z2193 u44 44) u59 59),Z3616⟩,⟨Z333,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2403,Z3873⟩,⟨Z512,Z1785,(R u56 Z2813 56),Z4000⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1960 37),Z3258,Z4126⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1158 85),(R u101 Z2310 101),Z3670⟩,⟨Z406,(R u62 (R u32 Z1515 32) 62),Z2475,Z3901⟩,⟨Z547,Z1822,(R (R u56 Z2883 56) u64 64),Z4029⟩,⟨(R u114 Z922 114),(R u56 Z2019 56),Z3339,Z4160⟩⟩,⟨⟨Z156,(R u56 Z1201 56),(R u62 Z2343 62),Z3761⟩,⟨Z466,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z2615 u52 52) u59 59),Z3927⟩,⟨(R u15 Z622 15),(R u37 Z1876 37),(R u121 Z2942 121),Z4081⟩,⟨Z968,(R Z2060 u120 120),Z3437,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1060 85),(R Z2142 u58 58),Z3566⟩,⟨Z185,Z1315,(R u15 Z2386 15),Z3835⟩,⟨Z496,(R u114 Z1752 114),(R u101 (R u85 Z2736 85) 101),Z3955⟩,⟨Z722,(R u37 Z1913 37),(R u62 Z3167 62),Z4108⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1106 85),(R Z2217 u108 108),Z3620⟩,⟨Z359,(R u85 Z1481 85),Z2414,Z3878⟩,⟨(R u15 Z517 15),Z1797,Z2824,(R Z4011 u124 124)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1985 101),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),Z4132⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1170 85),(R u101 Z2317 101),Z3713⟩,⟨(R u65 Z434 65),(R u62 Z1519 62),(R Z2484 u108 108),Z3907⟩,⟨(R (R Z586 u16 16) u28 28),(R (R Z1843 u44 44) u52 52),(R u57 Z2924 57),Z4037⟩,⟨(R u114 Z927 114),(R u56 Z2028 56),Z3384,(R u114 Z927 114)⟩⟩,⟨⟨Z160,(R (R Z1230 u96 96) u120 120),(R u62 Z2348 62),Z3769⟩,⟨Z472,Z1659,Z2641,Z3931⟩,⟨Z654,(R u37 (R Z1888 u5 5) 37),(R u121 Z3036 121),Z4085⟩,⟨Z989,(R u57 Z2070 57),Z3467,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1066 85),(R (R Z2164 u108 108) u122 122),Z3574⟩,⟨Z284,(R Z1338 u122 122),Z2390,Z3859⟩,⟨Z500,(R u114 Z1758 114),Z2753,Z3982⟩,⟨(R (R u15 Z746 15) u16 16),(R u101 Z1936 101),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4114⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1111 85),(R Z2221 u108 108),Z3651⟩,⟨(R Z379 u16 16),(R u32 Z1503 32),(R Z2432 u79 79),Z3882⟩,⟨Z521,Z1801,(R Z2853 u120 120),Z4020⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1995 101),Z3322,(R Z4138 u124 124)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1190 32),Z2330,Z3722⟩,⟨(R u65 Z446 65),(R (R Z1548 u96 96) u126 126),(R Z2511 u50 50),Z3913⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1863,(R u57 Z2928 57),Z4041⟩,⟨Z936,Z2042,Z3412,Z936⟩⟩,⟨⟨Z173,(R u57 Z1245 57),Z2359,Z3787⟩,⟨Z476,(R u37 (R u1 Z1678 1) 37),Z2645,(R Z3937 u124 124)⟩,⟨Z671,(R u101 Z1892 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4091⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 Z2093 121),Z3508,(R (R Z1015 u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1035,(R u121 Z2109 121),Z3519⟩,⟨Z178,(R Z1282 u91 91),Z2373,Z3826⟩,⟨Z484,Z1712,(R u114 Z2689 114),Z3947⟩,⟨(R Z694 u16 16),(R u101 (R Z1904 u69 69) 101),(R u62 (R u57 Z3106 57) 62),(R Z4098 u124 124)⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1077 21),Z2170,Z3613⟩,⟨(R Z298 u69 69),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u15 Z2400 15),Z3864⟩,⟨Z505,Z1773,Z2806,Z3994⟩,⟨Z816,Z1957,(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z4121 u124 124)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1133 21),(R u37 Z2290 37),Z3663⟩,⟨Z403,(R u32 Z1512 32),(R (R Z2459 u16 16) u64 64),Z3896⟩,⟨(R u27 (R u15 Z531 15) 27),Z1814,(R u56 Z2875 56),Z4025⟩,⟨(R Z906 u50 50),Z2011,Z3331,Z4153⟩⟩,⟨⟨Z150,(R u56 (R u32 Z1197 32) 56),Z2340,Z3758⟩,⟨Z462,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R u114 Z2592 114) u122 122),Z3922⟩,⟨(R Z616 u108 108),(R Z1869 u108 108),(R u121 Z2938 121),Z4049⟩,⟨(R u27 Z954 27),Z2052,Z3433,(R u27 Z954 27)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1040,(R (R Z2138 u44 44) u58 58),Z3528⟩,⟨Z182,(R (R Z1311 u28 28) u58 58),Z2382,Z3830⟩,⟨Z491,(R Z1737 u50 50),(R u37 (R u21 Z2716 21) 37),Z3951⟩,⟨Z718,(R u37 Z1908 37),(R u57 Z3118 57),Z4104⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1085 21),(R (R Z2194 u44 44) u59 59),Z3617⟩,⟨Z336,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2409,Z3874⟩,⟨(R u15 Z513 15),Z1787,(R u56 Z2814 56),Z4004⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1961 37),Z3260,Z4127⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),(R u101 Z2311 101),Z3707⟩,⟨(R u1 Z408 1),(R u62 (R u32 Z1516 32) 62),Z2476,Z3904⟩,⟨(R (R Z559 u79 79) u91 91),Z1825,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z4031 u124 124)⟩,⟨Z923,Z2022,Z3341,Z4161⟩⟩,⟨⟨Z157,(R u56 (R u32 Z1202 32) 56),Z2344,Z3762⟩,⟨Z469,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2616 u52 52) u59 59),Z3928⟩,⟨(R Z643 u5 5),(R u37 Z1878 37),(R u121 Z2943 121),Z4082⟩,⟨Z972,(R Z2061 u120 120),Z3439,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1061 85),(R (R Z2143 u44 44) u58 58),Z3569⟩,⟨Z186,Z1328,Z2387,Z3841⟩,⟨Z497,Z1753,(R u101 (R u85 Z2742 85) 101),Z3956⟩,⟨Z723,(R u101 Z1932 101),(R u62 Z3168 62),Z4109⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1108 85),(R Z2218 u108 108),Z3632⟩,⟨Z363,Z1496,Z2416,Z3879⟩,⟨(R u27 (R u15 Z518 15) 27),Z1798,Z2832,(R Z4012 u124 124)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1986 101),Z3317,Z4134⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R u101 Z2320 101),Z3716⟩,⟨(R u65 Z437 65),(R u62 Z1520 62),(R Z2486 u108 108),Z3908⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R Z1844 u44 44) u52 52),(R u57 Z2925 57),Z4038⟩,⟨(R u114 Z928 114),Z2029,Z3390,(R u114 Z928 114)⟩⟩,⟨⟨Z161,Z1235,(R u62 Z2349 62),Z3774⟩,⟨Z473,(R u37 (R u1 Z1666 1) 37),Z2642,Z3933⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1889 101),(R u121 Z3037 121),Z4086⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 Z2074 57),Z3488,(R (R Z1011 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1068 85),(R (R Z2166 u108 108) u122 122),Z3575⟩,⟨Z287,(R Z1339 u122 122),(R u15 Z2391 15),Z3860⟩,⟨Z501,Z1760,(R u62 (R u56 Z2767 56) 62),Z3984⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u101 Z1937 101),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z4115⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1112 85),Z2222,Z3654⟩,⟨Z399,(R u62 (R u32 Z1504 32) 62),Z2435,Z3883⟩,⟨(R u27 Z522 27),Z1808,(R Z2855 u120 120),Z4021⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1996 101),Z3323,Z4140⟩⟩,⟨⟨(R u65 Z129 65),(R u56 (R u32 Z1191 32) 56),(R u62 Z2332 62),Z3724⟩,⟨(R u65 Z449 65),(R (R Z1549 u96 96) u126 126),(R u121 (R u114 Z2516 114) 121),(R Z3915 u124 124)⟩,⟨Z603,(R Z1865 u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4043⟩,⟨(R u27 Z941 27),Z2044,Z3417,(R u27 Z941 27)⟩⟩,⟨⟨Z174,(R u57 (R u27 Z1248 27) 57),Z2362,Z3789⟩,⟨Z477,(R u101 (R u65 Z1692 65) 101),Z2646,Z3939⟩,⟨Z688,(R u101 Z1894 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4092⟩,⟨Z1024,(R u121 Z2096 121),Z3509,Z1024⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1036,Z2117,Z3521⟩,⟨Z179,Z1288,(R Z2376 u126 126),Z3827⟩,⟨Z486,Z1723,(R (R Z2698 u120 120) u124 124),Z3948⟩,⟨(R Z697 u16 16),Z1905,(R u62 (R u57 Z3111 57) 62),Z4101⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1078 21),Z2181,Z3614⟩,⟨Z300,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u15 Z2401 15),Z3866⟩,⟨Z506,Z1774,(R u56 Z2811 56),Z3996⟩,⟨Z818,Z1958,(R (R (R Z3234 u31 31) u59 59) u64 64),Z4123⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1142 21),(R u101 Z2304 101),Z3665⟩,⟨Z404,(R u62 (R u32 Z1513 32) 62),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3899⟩,⟨(R u27 Z532 27),Z1817,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4027⟩,⟨(R Z907 u50 50),Z2016,Z3333,(R Z4156 u124 124)⟩⟩,⟨⟨Z152,(R u32 Z1199 32),(R u62 Z2341 62),Z3759⟩,⟨Z463,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R u114 Z2593 114) u122 122),Z3923⟩,⟨(R Z617 u108 108),(R Z1870 u108 108),(R u121 Z2940 121),Z4079⟩,⟨(R u27 Z956 27),Z2055,Z3434,(R u27 Z956 27)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1041,(R (R Z2140 u44 44) u58 58),Z3563⟩,⟨Z183,(R (R Z1312 u28 28) u58 58),Z2383,Z3832⟩,⟨Z492,Z1749,(R u37 (R u21 Z2719 21) 37),Z3952⟩,⟨Z719,(R u37 Z1910 37),(R u121 Z3143 121),Z4105⟩⟩,⟨⟨(R u65 Z62 65),Z1102,(R (R Z2195 u44 44) u59 59),Z3618⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1452 21),Z2411,Z3875⟩,⟨(R u27 Z515 27),Z1788,(R u56 Z2815 56),Z4007⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1969 37),Z3263,Z4128⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),(R u101 Z2313 101),Z3708⟩,⟨(R u1 Z411 1),Z1517,Z2477,Z3905⟩,⟨(R (R Z564 u79 79) u91 91),(R (R Z1839 u44 44) u52 52),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4033⟩,⟨(R u114 Z924 114),(R u56 Z2023 56),Z3351,(R Z4166 u124 124)⟩⟩,⟨⟨Z158,Z1214,(R u62 Z2345 62),Z3763⟩,⟨Z470,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z2618 u52 52) u59 59),Z3929⟩,⟨Z650,(R u37 Z1879 37),(R u121 Z2944 121),Z4083⟩,⟨(R Z983 u91 91),Z2064,Z3447,(R Z983 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1062 85),Z2150,Z3570⟩,⟨Z187,(R Z1336 u122 122),Z2388,Z3854⟩,⟨Z498,(R u114 Z1754 114),(R u101 (R u85 Z2745 85) 101),(R Z3958 u124 124)⟩,⟨(R u15 Z742 15),(R u101 Z1933 101),(R u62 Z3178 62),(R Z4111 u124 124)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1109 85),(R Z2219 u108 108),Z3635⟩,⟨(R Z377 u16 16),Z1500,Z2420,Z3880⟩,⟨(R u15 Z519 15),Z1799,Z2849,Z4016⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1987 101),Z3318,Z4135⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1187 32),Z2325,Z3719⟩,⟨(R u65 Z440 65),Z1532,(R Z2487 u108 108),Z3909⟩,⟨(R (R Z589 u28 28) u44 44),Z1848,(R u57 Z2926 57),Z4039⟩,⟨(R u114 Z929 114),(R u56 Z2030 56),Z3395,(R u114 Z929 114)⟩⟩,⟨⟨Z164,(R u57 (R u27 Z1239 27) 57),Z2351,Z3784⟩,⟨Z474,(R u37 (R u1 Z1672 1) 37),Z2643,Z3934⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z1890 101),(R u121 Z3039 121),Z4089⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2076 57),Z3495,(R (R Z1013 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1073 85),(R (R Z2167 u108 108) u122 122),Z3577⟩,⟨Z288,(R Z1340 u122 122),(R u15 Z2392 15),Z3861⟩,⟨Z502,Z1765,(R u62 (R u56 Z2768 56) 62),Z3989⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u101 Z1938 101),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4117⟩⟩,⟨⟨(R u65 Z71 65),Z1129,Z2276,Z3656⟩,⟨Z400,(R u62 Z1507 62),Z2437,Z3884⟩,⟨(R u27 (R u15 Z524 15) 27),Z1809,(R Z2856 u120 120),Z4022⟩,⟨Z883,(R u101 Z1997 101),Z3325,Z4148⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1193 32),Z2333,Z3742⟩,⟨Z455,(R (R Z1550 u96 96) u126 126),(R (R u114 Z2588 114) u122 122),Z3917⟩,⟨(R Z613 u108 108),(R Z1866 u108 108),(R u121 Z2935 121),Z4044⟩,⟨Z943,Z2046,Z3418,Z943⟩⟩,⟨⟨Z175,(R u57 (R u27 Z1251 27) 57),Z2366,Z3792⟩,⟨Z478,(R u101 (R u65 Z1698 65) 101),(R u114 Z2676 114),Z3942⟩,⟨Z689,(R u101 Z1895 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4093⟩,⟨Z1026,(R u121 Z2100 121),Z3510,Z1026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
