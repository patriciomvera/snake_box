import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315234853) (lf 6510321755) (lf 3260721)) (node (lf 84122371432581) (lf 1107989974220161190) (lf 61029808136231) (lf 13087473688)) (node (lf 118207768879251) (lf 745549) (lf 1974385) (lf 13087719478)) (node (lf 29139809902597) (lf 132506252353743) (lf 8389607516) (lf 29139809902597))) (node (node (lf 1089541) (lf 16040452263) (lf 6376087639) (lf 3260747)) (node (lf 1187857) (lf 105015642808479) (lf 136904835916005) (lf 15033679968)) (node (lf 7896026202252887867526) (lf 5436448837) (lf 9445818464106941382832) (lf 15435874371)) (node (lf 56628540153895) (lf 14698602707) (lf 3195139) (lf 56628540153895))) (node (node (lf 7231862348606289805445) (lf 11879653521) (lf 53332555735073) (lf 3342691)) (node (lf 5570224147) (lf 6778626117) (lf 1007723) (lf 15302156388)) (node (lf 118757524668552) (lf 1695823) (lf 1859795) (lf 131955757547606)) (node (lf 6715398561535624495238) (lf 51682885550102) (lf 3211543) (lf 6715398561535624495238))) (node (node (lf 7305658333200028598407) (lf 29140413874196) (lf 59930162520133) (lf 100065222246416)) (node (lf 10268876947) (lf 56630687883271) (lf 131957302051020) (lf 15771959336)) (node (lf 999903581552427150) (lf 13893165199) (lf 9445854497302812360920) (lf 15435915366)) (node (lf 1044931881915957412) (lf 136354476007638) (lf 3227941) (lf 1044931881915957412)))) (node (node (node (lf 548871) (lf 7449485359) (lf 8389402717) (lf 3309875)) (node (lf 756683911430455428) (lf 9076653868811560468630) (lf 60480052314150) (lf 126454038577176)) (node (lf 100615582834823) (lf 12175328519692063703106) (lf 62129722499121) (lf 126456051843126)) (node (lf 55528894275589) (lf 123709085556881) (lf 7449862207) (lf 55528894275589))) (node (node (lf 1409392645) (lf 1450033) (lf 123710025195679) (lf 3211601)) (node (lf 2951695233922430500872) (lf 17181425840) (lf 136904835915945) (lf 1925278)) (node (lf 13745439023113) (lf 7315497029) (lf 811091) (lf 1925315)) (node (lf 88858040197222780681601030) (lf 6241804309) (lf 3293443) (lf 88858040197222780681601030))) (node (node (lf 4764803079) (lf 1466419) (lf 53332488618016) (lf 3211631)) (node (lf 12013756563) (lf 6778560517) (lf 2056427) (lf 16107462768)) (node (lf 10671579283) (lf 6375989319) (lf 16712114405) (lf 126458870415456)) (node (lf 26940786647049) (lf 118211661586583) (lf 3162395) (lf 26940786647049))) (node (node (lf 1677795335) (lf 34638307680295) (lf 59380406698020) (lf 125353990062096)) (node (lf 30238247673875) (lf 127008023044231) (lf 62129856897103) (lf 12214255668)) (node (lf 158336117121040) (lf 1712209) (lf 1153058410315186392) (lf 15436054630)) (node (lf 1044931881915941000) (lf 1794139) (lf 3211559) (lf 1044931881915941000)))) (node (node (node (lf 1335429) (lf 4228243471) (lf 15101305051) (lf 3326271)) (node (lf 1216014783430647814) (lf 549473243359494170) (lf 131407143297191) (lf 136349643374616)) (node (lf 118208171532435) (lf 1925325) (lf 62129655382064) (lf 136351656640566)) (node (lf 125905424130181) (lf 1080987069898670224) (lf 7382745150) (lf 125905424130181))) (node (node (lf 10000343173) (lf 62125695672361) (lf 122610245099679) (lf 3211615)) (node (lf 7674638247921714299016) (lf 680003) (lf 136905372803241) (lf 11275624488)) (node (lf 17593863946248) (lf 14832771277) (lf 2023669) (lf 16644595832)) (node (lf 127005338443943) (lf 6174687252) (lf 3178761) (lf 127005338443943))) (node (node (lf 10134560903) (lf 3959873587) (lf 1153045214564942040) (lf 3252619)) (node (lf 29138736029715) (lf 1630279) (lf 62129722662957) (lf 100066832859176)) (node (lf 1269901) (lf 6375989263) (lf 16577781975) (lf 136354475212896)) (node (lf 26391030824968) (lf 9076798002144061571222) (lf 3178785) (lf 26391030824968))) (node (node (lf 2751537157) (lf 34088551858214) (lf 9003074085041039229092) (lf 136349106503696)) (node (lf 47832447000599) (lf 5436399685) (lf 7449927759) (lf 15033172020)) (node (lf 811043) (lf 6510223437) (lf 8389615707) (lf 16644923512)) (node (lf 876591) (lf 8255168603) (lf 3162411) (lf 876591)))) (node (node (node (lf 1597575) (lf 12819243183) (lf 6510338139) (lf 3342663)) (node (lf 96217938911367) (lf 1432179320012849198) (lf 9076843046387410583718) (lf 1294388)) (node (lf 118209782210711) (lf 1794243) (lf 9445818464107210014928) (lf 15033172035)) (node (lf 30239724216359) (lf 745555) (lf 17248952545) (lf 30239724216359))) (node (node (lf 13221601413) (lf 11879702697) (lf 1843297) (lf 3162467)) (node (lf 1543675923) (lf 1728707) (lf 1925227) (lf 1335363)) (node (lf 84122707067016) (lf 13758931085) (lf 2007219) (lf 125358687682646)) (node (lf 100617059360903) (lf 52232641372183) (lf 3178773) (lf 100617059360903))) (node (node (lf 13355835527) (lf 100067571941522) (lf 6913040483) (lf 10604380176)) (node (lf 1677893637) (lf 6912925767) (lf 68726792429613) (lf 123156577386536)) (node (lf 855771350710796430) (lf 14966989007) (lf 141303956283625) (lf 15772450916)) (node (lf 128104447402121) (lf 136904298930391) (lf 3293473) (lf 128104447402121))) (node (node (lf 79790579942186610048679940) (lf 105015642841255) (lf 9003074085041038983332) (lf 92369177608216)) (node (lf 10256777027746147745798) (lf 5369282628) (lf 132507192058031) (lf 1925172)) (node (lf 1859747) (lf 6510223377) (lf 16846242010) (lf 16107143280)) (node (lf 1925295) (lf 14698569883) (lf 3309867) (lf 1925295))))) (node (node (node (node (lf 155653) (lf 1433647) (lf 68725987057755) (lf 3309873)) (node (lf 92919001325701) (lf 1107989974220161174) (lf 60480052543558) (lf 117657945423896)) (node (lf 87421443301511) (lf 745551) (lf 62129856946257) (lf 117659958689846)) (node (lf 55528894308389) (lf 123709085573265) (lf 8255299679) (lf 55528894308389))) (node (node (lf 1409359877) (lf 12819226767) (lf 6376054863) (lf 3293515)) (node (lf 26940249612297) (lf 1564849) (lf 128108608659625) (lf 15302115428)) (node (lf 7896026205551489900678) (lf 6241787981) (lf 1007715) (lf 15436636262)) (node (lf 56627600613383) (lf 14430134419) (lf 3227907) (lf 56627600613383))) (node (node (lf 1105927) (lf 16174686377) (lf 53332622934096) (lf 3178861)) (node (lf 3025491222364862709779) (lf 827461) (lf 1941739) (lf 15436374118)) (node (lf 1269787) (lf 5436465223) (lf 1859763) (lf 136353804124246)) (node (lf 8486285992611741450374) (lf 119311441748119) (lf 3227927) (lf 8486285992611741450374))) (node (node (lf 1122313) (lf 29140413874196) (lf 59930162520101) (lf 13087408144)) (node (lf 10268876933) (lf 98531217821735768159698950) (lf 130307833233612) (lf 131952670539816)) (node (lf 53328528744465) (lf 16040845519) (lf 1153058410315284712) (lf 15772467302)) (node (lf 8560081976655523119240) (lf 123159866687640) (lf 3260709) (lf 8560081976655523119240)))) (node (node (node (lf 9518817198302440767492) (lf 4228243495) (lf 68725987057741) (lf 3162431)) (node (lf 1207006484530044932) (lf 4228341811) (lf 135805324288167) (lf 10201423896)) (node (lf 118207768879239) (lf 1695949) (lf 62129789829200) (lf 12214689846)) (node (lf 88253503491431971867082756) (lf 132505178579089) (lf 8188182622) (lf 88253503491431971867082756))) (node (node (lf 2483200005) (lf 26941189333009) (lf 123710025162959) (lf 3178845)) (node (lf 2951695242168969052172) (lf 1597507) (lf 136905372803301) (lf 16107421808)) (node (lf 18143619751945) (lf 7315628109) (lf 811059) (lf 16107044931)) (node (lf 88859811084653856798556166) (lf 5570600981) (lf 3318163) (lf 88859811084653856798556166))) (node (node (lf 2617434119) (lf 3691421747) (lf 141302345490649) (lf 3285391)) (node (lf 14161240211) (lf 125907840311429) (lf 1941613) (lf 16644333688)) (node (lf 14698143899) (lf 7449731143) (lf 16712130791) (lf 15033262176)) (node (lf 26391030841380) (lf 122609976533143) (lf 3244315) (lf 26391030841380))) (node (node (lf 2751537159) (lf 34638307680279) (lf 55531914428452) (lf 126453501706256)) (node (lf 47830433718291) (lf 963883583311200390) (lf 62129856897071) (lf 548916)) (node (lf 303139) (lf 6510223439) (lf 1153058410180968664) (lf 16107044971)) (node (lf 385069) (lf 6376104027) (lf 3227943) (lf 385069)))) (node (node (node (lf 1597573) (lf 7449600047) (lf 15101305037) (lf 3350935)) (node (lf 87420906365063) (lf 1564735) (lf 9076870068535266394310) (lf 10201563160)) (node (lf 118209782145171) (lf 1695939) (lf 132507192107217) (lf 12214829110)) (node (lf 92370051022980) (lf 1080987069898653840) (lf 141303956250849) (lf 92370051022980))) (node (node (lf 11074084997) (lf 62125695639569) (lf 122609976598687) (lf 3293535)) (node (lf 936845489248256136) (lf 811075) (lf 1080992019110461608) (lf 426019)) (node (lf 17593863929864) (lf 15906513101) (lf 2056437) (lf 1015875)) (node (lf 100616656707719) (lf 5503483924) (lf 3211529) (lf 100616656707719))) (node (node (lf 11208302727) (lf 3691405331) (lf 1153045214564942032) (lf 3187075)) (node (lf 1677893651) (lf 5839118407) (lf 68727060930637) (lf 11274838056)) (node (lf 1220749) (lf 7449731087) (lf 16577781943) (lf 15033401440)) (node (lf 97318121824421) (lf 9076770979996205891734) (lf 3211553) (lf 97318121824421))) (node (node (lf 1677860873) (lf 34088551858198) (lf 8707908163813707907236) (lf 9664692240)) (node (lf 47832446984211) (lf 4765294601) (lf 7449927727) (lf 15301640244)) (node (lf 1351843) (lf 7583965261) (lf 8389615675) (lf 1015915)) (node (lf 876603) (lf 4501428942933745877018) (lf 3195179) (lf 876603)))) (node (node (node (lf 1335443) (lf 16040468655) (lf 53332690001999) (lf 3162443)) (node (lf 113810124955783) (lf 12819292335) (lf 9076870068535266164902) (lf 12215107638)) (node (lf 118209782145159) (lf 1925339) (lf 9445818464107210014896) (lf 15033983072)) (node (lf 25841275035655) (lf 679955) (lf 141303889133792) (lf 25841275035655))) (node (node (lf 11074183301) (lf 132503030849705) (lf 53332690051153) (lf 3195235)) (node (lf 3422724115) (lf 1859779) (lf 893035) (lf 1597603)) (node (lf 972861642219094152) (lf 15906611405) (lf 2023651) (lf 126458199326806)) (node (lf 127005875364007) (lf 51682885648454) (lf 3277077) (lf 127005875364007))) (node (node (lf 11208417415) (lf 29140480991253) (lf 106993846205060452603936802) (lf 10939924496)) (node (lf 3556974613) (lf 5839052807) (lf 110016382146554406048989228) (lf 125355600674856)) (node (lf 999886538786652302) (lf 14027448463) (lf 141303956283609) (lf 131956697071716)) (node (lf 128104984289445) (lf 123709622509721) (lf 3326241) (lf 128104984289445))) (node (node (lf 84122371432583) (lf 105015642841239) (lf 1892455) (lf 10200973336)) (node (lf 10256777044238822162438) (lf 4698177544) (lf 131407143362735) (lf 16107044916)) (node (lf 1351717) (lf 7583965201) (lf 68727732019293) (lf 16644014200)) (node (lf 15704899746) (lf 16846119067) (lf 3326251) (lf 15704899746))))) (node (node (node (node (lf 548869) (lf 3288719399) (lf 8389369947) (lf 3326257)) (node (lf 92919001391241) (lf 1107986125593821334) (lf 60480052543526) (lf 123155503644696)) (node (lf 100615985504407) (lf 876623) (lf 62129856946225) (lf 123157516910646)) (node (lf 55528088969221) (lf 132505178595473) (lf 8255299647) (lf 55528088969221))) (node (node (lf 2483101701) (lf 16040583343) (lf 12913153249393756520526) (lf 3342667)) (node (lf 44533509529617) (lf 2105535) (lf 136905372803303) (lf 15436333158)) (node (lf 1253401) (lf 7315529805) (lf 1007699) (lf 1925187)) (node (lf 56628540203047) (lf 981902380672499858) (lf 3252619) (lf 56628540203047))) (node (node (lf 1543577607) (lf 16174686353) (lf 53332622934048) (lf 3309933)) (node (lf 10134659219) (lf 565253) (lf 1958123) (lf 1335403)) (node (lf 155037179535378) (lf 6376005711) (lf 1728691) (lf 14362312790)) (node (lf 1384489) (lf 122610110881991) (lf 3277079) (lf 1384489))) (node (node (lf 1140924423) (lf 3557064724) (lf 59930162274341) (lf 117657408552976)) (node (lf 83572884127876) (lf 127008023109831) (lf 1957999) (lf 136350717116456)) (node (lf 158331889188880) (lf 16040714383) (lf 1153058410315284696) (lf 131956831289446)) (node (lf 1044928033423917192) (lf 136354006220952) (lf 3309861) (lf 1044928033423917192)))) (node (node (node (lf 1106053) (lf 3154436111) (lf 8389369933) (lf 3211583)) (node (lf 9731940485) (lf 4228341787) (lf 128108608413863) (lf 15771828248)) (node (lf 118209782161559) (lf 1679555) (lf 62129789829168) (lf 15772074038)) (node (lf 88255274378863047984037892) (lf 132506252353681) (lf 8188182590) (lf 88255274378863047984037892))) (node (node (lf 4630683653) (lf 62125695688745) (lf 123710025162911) (lf 3277149)) (node (lf 792713258540826760) (lf 565315) (lf 132506789388457) (lf 16644292728)) (node (lf 17593863946260) (lf 6241755149) (lf 679987) (lf 16107724912)) (node (lf 88859811120685952352403462) (lf 6241689621) (lf 3326211) (lf 88859811120685952352403462))) (node (node (lf 4764917767) (lf 3959857203) (lf 9445746397716005191888) (lf 3309935)) (node (lf 7748434236364146507923) (lf 112163408068740) (lf 68727060930661) (lf 1335420)) (node (lf 119857371898002) (lf 5302181903) (lf 16712130775) (lf 15772418144)) (node (lf 22542538801160) (lf 9076798002144061571270) (lf 3277083) (lf 22542538801160))) (node (node (lf 22541666164741) (lf 30239992635415) (lf 59380406452260) (lf 15771762704)) (node (lf 30238247673863) (lf 1035941177349128326) (lf 7584211023) (lf 1597492)) (node (lf 319523) (lf 7583965263) (lf 2056315) (lf 16108052592)) (node (lf 483373) (lf 8255152219) (lf 3309863) (lf 483373)))) (node (node (node (lf 1204359) (lf 4058562945784431820814) (lf 1826911) (lf 3211591)) (node (lf 96217938927759) (lf 4228341815) (lf 9076870068535266394278) (lf 1335454)) (node (lf 100615985488007) (lf 1794255) (lf 141303419363537) (lf 14362001475)) (node (lf 125355399856260) (lf 1728595) (lf 17249018097) (lf 125355399856260))) (node (node (lf 13221568645) (lf 11215841098488869093392) (lf 1008928926708973774) (lf 3318163)) (node (lf 936845489248239752) (lf 1614019) (lf 1117024664621465768) (lf 1335348)) (node (lf 119307280507029) (lf 14832738501) (lf 2007267) (lf 1597564)) (node (lf 127005875314855) (lf 6174572564) (lf 3178765) (lf 127005875314855))) (node (node (lf 13355786375) (lf 92484965266054652776169490) (lf 1153045214564909264) (lf 3219847)) (node (lf 3556941843) (lf 6912860231) (lf 68727060930605) (lf 13087604776)) (node (lf 120956615032972) (lf 4058707078566841466894) (lf 16577650871) (lf 126459138850916)) (node (lf 97318121824393) (lf 9076798002144061472918) (lf 3244321) (lf 97318121824393))) (node (node (lf 2751602697) (lf 30239925518358) (lf 9003056068993060733092) (lf 10604445720)) (node (lf 47832446984199) (lf 5436399625) (lf 110620845065368920025317422) (lf 15435874356)) (node (lf 1368227) (lf 62128917192781) (lf 1007707) (lf 1925244)) (node (lf 10994736881380318609442) (lf 14967087323) (lf 3244331) (lf 10994736881380318609442)))) (node (node (node (lf 1597587) (lf 12819226791) (lf 6510338135) (lf 3195211)) (node (lf 113811198828687) (lf 12819292319) (lf 9076870067985174806694) (lf 1597598)) (node (lf 7895918115861830975622) (lf 1053962173398220994) (lf 8892402629997261095088) (lf 15301640259)) (node (lf 56628003282983) (lf 6107619411) (lf 3162371) (lf 56628003282983))) (node (node (lf 13221666949) (lf 11879702673) (lf 53332690051105) (lf 3228003)) (node (lf 1812127763) (lf 1613893) (lf 909419) (lf 14362632278)) (node (lf 118757524684948) (lf 15906480269) (lf 2023635) (lf 14362173526)) (node (lf 127005338427527) (lf 51682885648406) (lf 3326229) (lf 127005338427527))) (node (node (lf 13355901063) (lf 3557179428) (lf 15504023779) (lf 92368640737296)) (node (lf 3556941829) (lf 6912794631) (lf 110016824868412175078228012) (lf 126455112319016)) (node (lf 999903581552459926) (lf 14966972615) (lf 136905641238745) (lf 136354743648356)) (node (lf 128104984289417) (lf 136903762043033) (lf 3178789) (lf 128104984289417))) (node (node (lf 92918464454791) (lf 100617327796375) (lf 61029808365639) (lf 100065759117336)) (node (lf 87421443301523) (lf 5369282568) (lf 1080995317913796782) (lf 16643981364)) (node (lf 29140078370853) (lf 62128917192721) (lf 68727664902236) (lf 29140078370853)) (node (lf 3288703013) (lf 9224371956933029675162) (lf 3178801) (lf 3288703013))))) (node (node (node (node (lf 155655) (lf 4228259887) (lf 6510321741) (lf 3277107)) (node (lf 684626317392527492) (lf 1107989974220062870) (lf 56631426072614) (lf 125354526933016)) (node (lf 118208171548823) (lf 876635) (lf 62129856716849) (lf 125356540198966)) (node (lf 55528894341157) (lf 132506252353741) (lf 8255168575) (lf 55528894341157))) (node (node (lf 4630585349) (lf 16040452239) (lf 123710025195735) (lf 3178833)) (node (lf 2951623176328392572936) (lf 2105521) (lf 132506789404841) (lf 1294443)) (node (lf 18143619768341) (lf 6241755205) (lf 1007667) (lf 1597547)) (node (lf 56628540137479) (lf 6241804357) (lf 3260675) (lf 56628540137479))) (node (node (lf 2617319431) (lf 1080961229026295952) (lf 53332622835744) (lf 3342701)) (node (lf 10403111059) (lf 6778626117) (lf 1925347) (lf 1925283)) (node (lf 155037179789339) (lf 7449747535) (lf 9224480056518695862450) (lf 125359358771296)) (node (lf 22542605918217) (lf 119311441649815) (lf 3293463) (lf 22542605918217))) (node (node (lf 22541666164743) (lf 1499191) (lf 59380406698052) (lf 123154966773776)) (node (lf 1237015) (lf 118211393151111) (lf 7584211047) (lf 11275305000)) (node (lf 158336117121048) (lf 8781650092566125265038) (lf 1121531563521933528) (lf 136354877866086)) (node (lf 1044931881915957384) (lf 136354476007576) (lf 3326245) (lf 1044931881915957384)))) (node (node (node (lf 1204357) (lf 7449468967) (lf 12839492374438441861196) (lf 3277119)) (node (lf 13758505101) (lf 8254906427) (lf 127008828350631) (lf 131951596797976)) (node (lf 100615985488019) (lf 1794253) (lf 62129789599792) (lf 131953610063926)) (node (lf 88255274414894044026257412) (lf 1008921229322190992) (lf 8188051518) (lf 88255274414894044026257412))) (node (node (lf 4630814725) (lf 26941055115281) (lf 123710025097375) (lf 3342685)) (node (lf 936828446616682632) (lf 581699) (lf 136904835899561) (lf 1294460)) (node (lf 13745371906056) (lf 14027432133) (lf 67076786634802) (lf 16643981379)) (node (lf 100617059377319) (lf 6174687300) (lf 3350935) (lf 100617059377319))) (node (node (lf 4765048839) (lf 3557187603) (lf 1013431976714764496) (lf 3342703)) (node (lf 1220629) (lf 125357547602052) (lf 62129722662989) (lf 11274715176)) (node (lf 10403094669) (lf 7449862223) (lf 16712130743) (lf 131956428636256)) (node (lf 26391030841352) (lf 8191327264458147414166) (lf 3326235) (lf 26391030841352))) (node (node (lf 1677795333) (lf 34638307581975) (lf 9003074085041039229124) (lf 131951059927056)) (node (lf 47830433718279) (lf 1035945575395639430) (lf 7584210991) (lf 14362001460)) (node (lf 417827) (lf 62128917192783) (lf 1024123) (lf 16643981419)) (node (lf 483375) (lf 6376087635) (lf 3326247) (lf 483375)))) (node (node (node (lf 1335431) (lf 11879702695) (lf 53332690034775) (lf 3227975)) (node (lf 113810124972175) (lf 4228309039) (lf 8781695141208057757862) (lf 11275583528)) (node (lf 118208171532423) (lf 1925327) (lf 141303419363505) (lf 14362894422)) (node (lf 1368103) (lf 712787) (lf 17249018081) (lf 1368103))) (node (node (lf 11074117765) (lf 11216124826914795126800) (lf 1008928926708908190) (lf 3342687)) (node (lf 1204243) (lf 1630403) (lf 1117024664621449384) (lf 12215148598)) (node (lf 119307280490633) (lf 15906480325) (lf 2007251) (lf 123159664394326)) (node (lf 127004935774343) (lf 1761367) (lf 3244303) (lf 127004935774343))) (node (node (lf 11208351879) (lf 12282388627) (lf 1153045214430691536) (lf 83572547584016)) (node (lf 29138736029701) (lf 5302181895) (lf 68726792429645) (lf 117659019165736)) (node (lf 87421577519247) (lf 14027448519) (lf 2039929) (lf 15301697636)) (node (lf 128104984289447) (lf 9076798001593970114710) (lf 3277089) (lf 128104984289447))) (node (node (lf 2751668233) (lf 34088551759894) (lf 9003074083391570215076) (lf 10939990040)) (node (lf 10256632912558071889926) (lf 5436383241) (lf 132507192058063) (lf 876596)) (node (lf 1466531) (lf 7584096337) (lf 1007675) (lf 136355548954736)) (node (lf 1433763) (lf 14967070875) (lf 3260715) (lf 1433763)))) (node (node (node (lf 873787397950718084) (lf 11745419407) (lf 6510338127) (lf 3244363)) (node (lf 927837190414786694) (lf 12819226783) (lf 132506789404901) (lf 14362591318)) (node (lf 7896026205551489900690) (lf 1679437) (lf 9445818464107209818288) (lf 15302418532)) (node (lf 30239321546759) (lf 5839151123) (lf 3187075) (lf 30239321546759))) (node (node (lf 13221798021) (lf 16174686383) (lf 53332689952801) (lf 3309923)) (node (lf 3422740499) (lf 630853) (lf 876643) (lf 15033720928)) (node (lf 118757524684936) (lf 8707854109071898083468) (lf 2023603) (lf 15772336214)) (node (lf 127005875298439) (lf 47834259308566) (lf 3162391) (lf 127005875298439))) (node (node (lf 13356032135) (lf 3557179412) (lf 1876069) (lf 9664102416)) (node (lf 10182836929063844724740) (lf 56630687948871) (lf 132507057823949) (lf 11275165736)) (node (lf 999903581552459918) (lf 16040714439) (lf 141303956185305) (lf 15301836900)) (node (lf 792726454291169416) (lf 136904298930329) (lf 3195173) (lf 792726454291169416))) (node (node (lf 92919001325703) (lf 855784546461073558) (lf 56631493189671) (lf 10201096216)) (node (lf 100615582834835) (lf 5369266184) (lf 1080995317913600174) (lf 1015860)) (node (lf 55528357437477) (lf 101553901350691461298487312) (lf 8389607532) (lf 55528357437477)) (node (lf 7315267629) (lf 1810525) (lf 3211569) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1a3bec2d90775 0x163a13fc27f0a7e 0xe5c1de42878ade 0x15f429283ae8eff) (w 0x1334161846c8f03 0x1e16292858e8f07 0x92c3c3c0db04bd 0x1e2e16c83c08f13)) (q (w 0x11ce239853508f1 0x7d414b819904e1 0x16942ee85f5031a 0x2c2ce85a30b3e) (w 0x1e36113809e88f3 0x1e3e29f85430929 0x5523c8c4e70b19 0x149c139414d829a))) (q (q (w 0x10bc214831c8f27 0x1e5e29683bc8f2b 0xec23ccc24b04e5 0x40c00f479b872e) (w 0x14f41ea479d81fa 0x165c3a943cf879e 0xa7e14f81fa87ab 0x15ae2b585310ad1)) (q (w 0x11aa3cfc6550c39 0x155414147a18a52 0x1e962b7858a8f47 0x162a3d3c42d07a1) (w 0x1eae1dd87a98a4a 0x16323d6c3970765 0x170407b47af8ade 0x17062e080f88f63)))) (q (q (q (w 0x8c3d9c24b04c1 0x83413847b5804a 0x16ac2e347b78422 0x171e273850e8b57) (w 0xc242fc86350c45 0x15342b247b983ea 0x1ef62a785648f77 0xd361a683530f55)) (q (w 0xd4e0fa85af0bf5 0x17ee14e81b304fd 0xa0a3d5c0e10271 0x14ac23547bf84ae) (w 0x170e32885c28f83 0x7a3e1c4e70b21 0x9fa398c6cb0e62 0x133434347c5835e))) (q (q (w 0x1f26273850a8f8f 0x102434947cb899a 0x5cc0ba81e48f9b 0x1f4621683ce8f9f) (w 0xa123e9c5750b1d 0x163a3eac53d0a8a 0x10b434b47d78a4e 0x1f6e070801e8fb3)) (q (w 0x7d23eec52d0765 0xcd418e45f98bf2 0x115422b835d07ea 0x1a5434e801e866b) (w 0x41c08581010d3b 0x1c5c3ce869e8fbf 0xa123cec7df0d7a 0x5d40bb86b70aaa))))) (q (q (q (q (w 0x1f6e07187da8fc3 0x5023f1c56f0b01 0x15bc2bf47e580c6 0x1f6e3ed813c8fcf) (w 0x2b23f4c0e30281 0xfdc21a414f829e 0xfde0b0815906ba 0x97a21ac41d0775)) (q (w 0x1e7c32447eb8a5a 0x195a3f6c4f50612 0x19442d147ef80ea 0x1fce00585f50fe3) (w 0x151a3fac4e108dd 0x1fc430f47f78af2 0x7323f8c3090016 0x92c12e47f9805e))) (q (q (w 0x1ff616183ae8ff7 0xe5c21a47ff8812 0x200e29582709003 0x11aa402c24b04e1) (w 0x16bc2d648078306 0x16be0ba81fa8b5b 0xebc404c52908cd 0x203616182f89017)) (q (w 0x203e0b083c70acd 0x19d2408c29d0ce9 0x31c09048138232 0x20560878674818f) (w 0x1e0a40bc1830395 0x206e33c88198306 0x11b240ec56f0af9 0x152c2b1481f8306)))) (q (q (q (w 0x208e20487e29043 0x133438748258d26 0xe5c1dd48278e0e 0x20ae1bb84489053) (w 0xf02416c4e30a31 0x15fa417c41d01e2 0x1dc17e483189aa 0x20d614f82a89067)) (q (w 0xed241bc37d088d 0x132c2be48398586 0x20e241ec4711077 0x2a41fc40901b6) (w 0x20f22d1c5a50b46 0x152423745a58a92 0x60c2d28738907b 0x14b41d845a582f6))) (q (q (w 0x10242c0484184c2 0x21162a485629087 0x146c290833309c5 0x211e16182fa89c7) (w 0xbea424c41d0d3d 0xb0c379484b80ee 0x213e1618706909b 0x7ea428c3290af9)) (q (w 0x7ea429c1750376 0xa4c2c648558362 0x21661bb82fc90af 0x36c3d9485b80ee) (w 0x1fce3f981f490bb 0x7d242fc37705f1 0x14942be45f58bea 0x148c23348618762)))))) (q (q (q (q (q (w 0x187e30f830890c7 0x21961d785250b01 0x962433c0db04c1 0x1cc32e40c98192) (w 0x101c1d7486980ee 0x167c2ce800a90d7 0x167e03b81cc8b3b 0x1dc37f80db0265)) (q (w 0x19cc122883490db 0x1dd40ba81630d5e 0x90c271486f8b2a 0x1524437886d0dce) (w 0x1aba436c5950eea 0x70410f821d101e 0x152c4368562901f 0x1de42ca8491091a))) (q (q (w 0x21be406875e90db 0x203c0d887750b5d 0x5d42a58567078a 0x21ba2d7c48d00be) (w 0xddc16885af0a92 0x60c3af45af90da 0x1b9a407c5490dfe 0x21b42d781b510b6)) (q (w 0x16be41282d11046 0xefa436c0770265 0x20043a2486f81e2 0x16bc439c2d110e3) (w 0x21d606d879a8b5f 0x39c1e048778812 0x21ee266857c90f3 0x208c2d7487d8ade)))) (q (q (q (w 0x21fe07681308b5f 0x1954440c60d0531 0xbaa441c3090c3a 0x92c13a4885856e) (w 0x22261bb8446910f 0x9d2445c1610d2d 0x223607883bf0a5a 0x732447c0d70265)) (q (w 0x149c2c048918306 0x194c2e4489384be 0x225620e84428b93 0xf0243cc2d110f1) (w 0x13244294897883a 0x226e03b88909133 0x58244ec1490199 0x1de2063c15f018e))) (q (q (w 0x32c1d2489f8b2a 0x228e04080ae9143 0x4e2452c3a50a8d 0xf742b348a781ce) (w 0x159c1ee88709153 0x16bc246854b05a2 0x22ae1ee856a90e3 0x21ce2d7848d10e6)) (q (w 0xb444068377113d 0x21c443985490ebe 0x1f6c073827490e3 0x17c15b8175032e) (w 0x21ce125855b0b5e 0x1f6a44fc1070fb5 0x209c2be48ad8ab6 0x15bc20485490b2a))))) (q (q (q (q (w 0x22b2413c87110e6 0x1a7a439c105056e 0x1f6c073810d112e 0x5d42ad882710e6) (w 0x16bc02f82b705a2 0x52413c88a48fb7 0x226415b815b07ee 0x1a7c175831506c2)) (q (w 0xadc2a5856707ba 0x10e4247848d00be 0x151a13cc7db0b5e 0x56c06485791142) (w 0xbac18a8361056e 0xadc0ba83dd0e7e 0xbaa413c56700be 0x1a7c413887386ba))) (q (q (w 0x209e02f82b71152 0x159c1ae83dd05d5 0x152c400882704f2 0x123402f82b705a2) (w 0x9e63ed85af091e 0x3f41d282590fed 0xc54400869f020a 0x5d42b383dd05d6)) (q (w 0x17c15b82d10a96 0x1f6c2d7848f091a 0xf2c439425984f2 0x41c17543cb856e) (w 0x9e412c83170d52 0x9662d7805f056e 0x39c13cc0630271 0xc243cf86308fb7)))) (q (q (q (w 0x1fde04688a28f3f 0x1a62413c21f013d 0x17c15b8175113e 0x21ce12c85af07ba) (w 0x96416888010ddd 0x1e0c39c425990e6 0xc5c0fd48738e82 0x5d42b483dd05d6)) (q (w 0x123402f82b70a96 0x1b5a2b4c2590b5e 0x200437788730b4a 0x10241ee82d10ade) (w 0xd5c29085630a92 0xadc2a583dd05d6 0x85c0d8805f0ad6 0x12442d782590ad2))) (q (q (w 0x966438848d091e 0xbae23a833708e1 0x11a2247c4cb08e1 0x73a2b4c2610a56) (w 0x5c08e45a580ee 0x14a4241411d8036 0xf643dd45af877e 0x20061bd82fc8f77)) (q (w 0x158a438c4e70b15 0x21ce2a584a50b26 0x152c250845d0931 0x22662cb87ba912f) (w 0x227e1d084270799 0x1222450c4ab0df5 0x229616c88a389ce 0xa12454c4590909))))))) (q (q (q (q (q (q (w 0x13fa456c05d00be 0x13cc3dc48af86be 0x14a424348b189e2 0x22d622e84949167) (w 0xa0c45bc21d0385 0x122245cc5450faa 0x22f627388bb8342 0xa1414188ad116d)) (q (w 0x22a245bc10d07a6 0x139c24148bf89ce 0xaa414d81fa9183 0x8fe11f81fa9187) (w 0x139c28648c59186 0x1be43ca8698918f 0x10b422a47958dda 0x22dc08687e09193))) (q (q (w 0xe042158454916f 0x233620984569197 0x104422848cf870e 0x15fa469c42711a3) (w 0xb4424e48d5899a 0xa1a46cc4e511af 0x123414248db8526 0x4f2246c10d07a6)) (q (w 0x159a018c13f0062 0x152c25088dd8a92 0x164c252856a91bf 0x238e1bd82fe91c3) (w 0x85c15448e580ea 0x23a60dd828091cf 0xefa475c8b3077d 0x8640fd48ed85b2)))) (q (q (q (w 0x23be02a84988433 0x12d2478c4e70f49 0x16b400548f3893a 0x127c2a884988b5b) (w 0x1d417f48f588ba 0xa6c473828091ef 0x23e608286a891cf 0x1aba47dc1bf0509)) (q (w 0x2540b048fd820a 0x2406110828091ff 0x23a22e3c37b0b8d 0xa4c13f48e98aa6) (w 0x87c0b04903832e 0x9fa482c2a104fe 0x4143564907842e 0x195c119868e9213))) (q (q (w 0x19cc11987789217 0x48c00a811e921b 0x48e22e8492823f 0x241e14d89070551) (w 0x9fa487c4e50939 0xb0c3af4911853a 0x1e361b2878c9227 0x15e2413c057104d)) (q (w 0x131427e44c98992 0xbb615b82ec89fb 0xb321d2c2b90749 0xad416742cd856a) (w 0x7060ba81c0859f 0xbba0e1c1750385 0x131427f42ef856e 0x138626184e089ff))))) (q (q (q (q (w 0x6520c9c1730325 0x5cc10c419582e6 0x15e626288ae8433 0x136a26ec4bb09b9) (w 0x5b40d444db8976 0x6b60b681ac8353 0x9520b6c16d0355 0xabc17141ab82de)) (q (w 0x62e0b5818a84ab 0x116a171c4bd09e9 0x5ac0c6445b897e 0x63e0b5818e831b) (w 0xcd227ac1150bf5 0x14f445c4335856a 0xd36211834c8bf7 0x22c2246c5510919))) (q (q (w 0x99c45b48af897a 0x11e60b584789163 0x2a2d4c5a90015 0x169c00545a18b42) (w 0x169e2f881f48017 0x7d22f8c5f303e9 0x181c0d541f58bee 0x6ae30481aa8be7)) (q (w 0xc222fbc61b0611 0x188418446078c3a 0x186e31183088c13 0x116a184c6250611) (w 0x190422d461d8c7a 0x188e31d845a8c43 0x116a312c63f08b5 0x194c305445b8c72)))) (q (q (q (w 0x16fe32985be8c17 0x17da2d3c6530b4d 0x194c22d45f78ca6 0x177e32a85de88b7) (w 0x17c22d0c6550b41 0x195430345f18caa 0x188e32a86228c0f 0x17aa2f0c6510bc1)) (q (w 0x194430b45eb8ca2 0x1876328861c8c2f 0x18022f1c64b0bc5 0x192c00546018c96) (w 0x7d632581f48017 0x1762304c64b0c11 0x18d431945d98c6a 0x16a631a85a88c67))) (q (q (w 0x184230dc6350c35 0x184c2f346118c26 0x173e30985ce8bcf 0x16f22f7c6130bdd) (w 0x184c2ed45bd8c26 0x181630986048bb7 0x7a309c729003d 0xae400f43138626)) (q (w 0xad615a801e8573 0x7a31ac727003d 0xadc00f42ab8556 0xaee15d801e856f) (w 0x7a186c30d003d 0x1b5400f43198632 0x18ee38f801e8c73 0x7a31ec735003d)))))) (q (q (q (q (q (w 0x1c5c00f463f8e5a 0x192e380801e8c83 0x7a328c723003d 0x1c6c00f46538d02) (w 0x1a06376801e8cab 0xc7200fc663003d 0x1aec18e401d803a 0x4e009831c8cc7)) (q (w 0x198a00cc0190639 0x1b1c309431d8d8e 0x3260bb80c88c27 0xaaa31ac6c50c69) (w 0x5e415d42ab8d72 0x18860b886208577 0x116a312c1710c49 0x5c4311445b82e2))) (q (q (w 0x5c60b8861c8c47 0x18ea30ec6b10c71 0x1b3431e46398d82 0x18f6364863e8c77) (w 0x192a31fc6bd0c81 0x1b0c32846418d6e 0x194633b86528c97 0x1a02329c6bf0ca9)) (q (w 0x196c00f46558d6a 0x196e429827e803f 0x15a2331c5551161 0x1f0412e45698306) (w 0x9343f946818306 0x97c0c086bb849e 0x7439846c784ca 0x1b563b880130032)))) (q (q (q (w 0x1bb608480ff0569 0x1c06407807503a1 0x6d438bc5530931 0x1c7e125825e8e37) (w 0x168a391c2d90de9 0xef41e0839f05b6 0x1bec27386f48e4f 0x42407f86548e53)) (q (w 0x1cd61bd85108e5b 0x16323e0c18304b9 0xe643f847f389ca 0xddc17f47f18736) (w 0x1f763ee825e90a7 0x168a458c23d03f5 0x10643e948b781d2 0xdbc1ba83089173))) (q (q (w 0x2f605e814486df 0x143248ac4cf0a15 0x171248bc4bb097a 0x137248cc0fb0016) (w 0x9ca48dc61b0c8a 0x247e074891d84a6 0x464490c29d0505 0x2496230852e9247)) (q (w 0x1112493c0cf0765 0x72a494c4010832 0x1dc0e8492b835a 0x24be22c88c0925b) (w 0xbfa498c08d0169 0x9d2499c0770586 0xdd42244935833e 0x12ec25e850a926f))))) (q (q (q (q (w 0x22de07688b69273 0x12ec260857f0ee5 0x24f62b788d49277 0x20aa49fc0d30b45) (w 0x13042be482b8812 0x250e128852e9283 0x16024a2c433079d 0x8242c649478ae6)) (q (w 0xab41d74949840e 0x8242c8494b8562 0xb0c405494d840e 0x254616882fc929f) (w 0x254e11b85a70bf9 0x212a4aac5f70c4d 0x11a24abc2af055a 0x12ec4a04959897e))) (q (q (w 0x135c163880a9283 0x2576026848692b7 0x257e03680d90265 0x25861a4834f0905) (w 0x119a4aec04b12b9 0xcac236496388b2 0x24fc30f4965864e 0x130425e858a927f)) (q (w 0x25a62bb858e92cf 0xc224b5c32b08cd 0x11b24b6c401080e 0x12ec4ac496f89b2) (w 0x25c626c857e92b3 0x25ce2bd84630a5d 0xad2431c8630afd 0xac0e64975807e)))) (q (q (q (w 0x7400c863892ef 0xa4c2c749798026 0x25d60b9897492f7 0xf3a4bec1190511) (w 0xc94405497f882a 0xb444bf480b8642 0x12fc233497f81ce 0x15dc2c649818976)) (q (w 0xc8419287809307 0x261632782e28643 0x261e27c81bb0929 0x7400980190c7d) (w 0xe541d749898e7e 0x26361cc83ae9317 0xeba4c7c64d05c5 0x106430d47a18f42))) (q (q (w 0x106430f4991883e 0xb4417d4993883e 0x265e2668510932b 0x1c4a4ccc379088d) (w 0xddc3e5499b8812 0x267606783b08f97 0x126424982210381 0xf243f085fa933f)) (q (w 0xe8c15c43c984ce 0xbe41a484468bf7 0x135c23349a186d6 0x69c13a42c18582) (w 0x17e42fa85a9116e 0x26960d782809347 0xed20c5c2010315 0xf2a4d3c2c901b2)))))))) (q (q (q (q (q (q (q (w 0xf742b243cb80ba 0x16542b549a98a9a 0x26660b189989357 0x18724d6c0e704fd) (w 0x23ea4d7c0fd0206 0x43409e48fb8aa6 0x1224481858c9363 0xbb24d9c56f09ce)) (q (w 0x41c3d349b580aa 0x14c47749b787b6 0x26e608683d091df 0x17c11084910385) (w 0x38c04081409377 0x56604a8158937b 0x26fe08687d507a5 0xbb24e0c4150885))) (q (q (w 0xe8c1e983d106ba 0x40c09f49c38a9a 0x13a416a8482938b 0x4f4028814089d3) (w 0xd601a8140938f 0x9fc0cb88b30ef9 0x22ce3c5829301ce 0x27262a584a50ac5)) (q (w 0x272e24982590929 0x1df24e6c45d08e1 0x117441e49cf872e 0x894480483d8942) (w 0x43c08a861c9203 0x274e0df889693a3 0x272a4eac8b11069 0x275e2a584a108ba)))) (q (q (q (w 0x27662a584a10ac5 0x1c9c07580ef0b59 0xd52393c61f0612 0x13b4169834d869a) (w 0x276e2f0861e86ab 0x20024eec07311c5 0x20241d9480180e6 0xfac1f783b09013)) (q (w 0xac406d83b287df 0x15bc29749df855a 0x278e2cb845093c3 0x252a4f2c0830fd1) (w 0xabc42f494b8812 0xe34229485f855a 0x27a603182fa93cf 0x5824f5c1d30929))) (q (q (w 0xf4a4f6c45506b6 0x229c1df49ef8aa2 0xecc06782af0e2a 0x1cca453c2b1055a) (w 0x229c1ed87191296 0xab415782fb00c6 0xabc3f282fa914f 0xac449388a7055a)) (q (w 0x277c33f48a7855a 0x277e375894b914e 0x27c61e8835d07a5 0x1e9a4f9c3df0279) (w 0x21409c47a787b2 0x27de2a5856093eb 0x27e61ef85970ad5 0x15824fdc24b0a5d))))) (q (q (q (q (w 0x27da4fec54b094a 0x1741e849f78942 0x15409f49ff879a 0x280e17383ce9403) (w 0x124c0de836309fd 0x45c1eb4a058932 0xf642c98560940f 0x14dc5028a098a9a)) (q (w 0x16c1ec83d3079e 0x28162a682e90932 0x230615982af1181 0x79a505c4ab0ad5) (w 0x58c41b4a0d80fe 0xacc15889fa906f 0x284627387ae941f 0x113a501c10b1405))) (q (q (w 0x10441fe4a138826 0x285e2548566942b 0xaa250cc8c10e41 0x23c05a4a1b8486) (w 0x275a50fc38b143b 0x5ec2394a218fe6 0x28961d083d09447 0xf441ae8a0105d9)) (q (w 0xda4229435d87a6 0x33c09c4a01882a 0x28a62aa8288944f 0x26aa4bdc97b04fd) (w 0x17c17649ab894a 0x2306460872a9457 0x26fa516c1b50509 0x26fe2aa805300aa)))) (q (q (q (w 0xa0c517c24904bd 0x28ce2f581ac9463 0x255e45389570cfd 0x17ea51ac79704e9) (w 0x15441e783d105d2 0x104c04781548bf7 0x86e10d84fe946f 0x79a51cc23903f5)) (q (w 0xa0251dc1b10476 0xe5c1df4a3d8aa6 0x125c2a88884947f 0xfac1844a41892a) (w 0xa5c3dc4a438656 0xfc0c94a45852a 0x121c10781a8948f 0x117438d4a498906))) (q (q (w 0x35406e85ac9497 0x21962048864949b 0x4c00c801d0ca1 0x1e5c1394a4f8d1a) (w 0x16b4521479781e2 0x160412f857f0056 0x1aec12f4a5184ba 0x294e1f0813c8d77)) (q (w 0x632525c4a31495 0x16a42f080f5126a 0xefa49ac5f90bea 0x295607a8275009e) (w 0x23b252bc41d0efd 0xa6c4d24a59872e 0x12362468662934b 0x22d2331c3ff0fc5)))))) (q (q (q (q (q (w 0x1ea41de48b58376 0x296e4df813e8f53 0x584113836509fd 0x297619482f886cb) (w 0x297e2b7841d10e1 0x29862b7841d0b15 0x1e6a531c4db0afd 0x20c0a04a658812)) (q (w 0x11d419b84e094cf 0xe642974a6988e2 0x29b61af888494d7 0x1fc09c4a6f892a) (w 0x29bc38d4a718212 0x29d620e89ce94e7 0x159a53bc3df0ad5 0x128c5374a798a9e))) (q (q (w 0x6d42a98a4b08ba 0x24de203893694f7 0x14ba1acc35908ad 0x154c45a4a7d8aea) (w 0xcac1918510916b 0xf0446c87a894ff 0x9fc14080e70a86 0x224a46cc41d0aa6)) (q (w 0xfc1664a818812 0x5ac0b7825c9507 0x13242a3416b8d66 0x19fa064c0c90296) (w 0xacc312416f914e 0x5c615981708993 0x116a2a3c2b30c41 0xacc311445b8566)))) (q (q (q (w 0x188e2a589ca8c43 0x28ea312c54d0f4d 0x12ec521467f894e 0x1e9e206895a8d67) (w 0x246a453c0151385 0xf401a491b8976 0xf62118354806b 0xd561c9830b0721)) (q (w 0xe4624b853b0935 0xc821c9c3231015 0x10743be4321881a 0xf61b6803c892f) (w 0x201a24dc1830f65 0x1dc3f7480b88b2 0x256e2a3852e8fdf 0xb64079826b0b5a))) (q (q (w 0xeec1de828705b6 0xb144e1c16b13be 0xe5c1d783970586 0x28ee0c482609397) (w 0x158a521c3970ff9 0x68413a4a858a9e 0x2a26078877e950f 0x3c4545c077025d)) (q (w 0x2a3e2588a84951b 0x82410388030909 0x2a4616c84829007 0xec24bcc75912f1) (w 0x94c13a4a938a52 0x21441d74a9581e6 0x16e406f4851881a 0x63a54bc16b0b3a))))) (q (q (q (q (w 0x3c451a4a9983fa 0xddc1bc866e9537 0x4c00e801e8cdf 0x114200fc66d0032) (w 0x1024221435986b2 0x3cc07a8a96953b 0x104c2294a9f81e2 0x83c2874aa1870e)) (q (w 0x7fc48d4aa3840a 0x7ea552c50b0a1e 0x88e0ae815b0446 0x9cc138804b01f1) (w 0x14402a83ce954f 0x15d4210858a9553 0x1e4e3c9858c9557 0x5ac21084230f71))) (q (q (w 0x2abe1268786955b 0x2ac61c483830025 0x2ace22383230889 0x1b1a457c16b115d) (w 0x5ac2ce46c782d6 0x2e0b5800a8b3b 0x1fc22d0c16b0b41 0x5ac2d647f182d6)) (q (w 0x168e0b585a28b5b 0x17e22d4c16b0b51 0x5ac1a945f982d6 0x17d60b585f486a7) (w 0x17c22d3c16b0b4d 0x5ac0fa45f182d6 0x24660b5891883eb 0x254a3dcc16b0f71)))) (q (q (q (w 0x5ac49f495382d6 0x22de0b588b6927f 0x1c9a4d1c16b1345 0x5ac522472782d6) (w 0x1aee0b586ba948b 0x2932528c16b14a1 0x5ac49a4a4d82d6 0x24d62578a7882d7)) (q (w 0x1d5255ac0e10e61 0x1cc255bc4a9095e 0x5b255cc0e101c6 0xa1255dc5a90bda) (w 0x128c24a4abd8f1e 0x1b5a55fc45d036a 0x1792560c7390306 0x6a2561c18d0b52))) (q (q (w 0x143a562c5f50bd6 0x643294ac786ee 0x2b263a6801d0026 0x1212565c5ad0611) (w 0x2012566c2750a56 0xf42567c1a5052e 0x2b461d185550226 0x782569c18304c1)) (q (w 0x115a56ac1e70066 0x5d442a4ad787b6 0x2aa409d48558722 0x4341414ad98216) (w 0xf3a56dc5450a7a 0x2b0a56ec5fb05da 0x2b0e12e825f0056 0x13b42c583450a15))))))) (q (q (q (q (q (q (w 0x108c16983ba95bf 0xb6c526854695c3 0x16843d84ae385b2 0x2b960c3825c8f63) (w 0x15440db82e90931 0x106c20b861e95cf 0x2ba610482e2882f 0x2bae13f81af03f5)) (q (w 0xcee19d8333089d 0xb32576c2bf1595 0x154c5164035806a 0x2bbe0cb88d6945b) (w 0x2bc612580f104e5 0x742579c29d0d51 0x20643704af58306 0x6d424e4af78eda))) (q (q (w 0x2bee0e0849c95f3 0xc442378a8308e1 0x2afa541c4c70986 0x1544424afd8aa6) (w 0x13140ed89ea95ff 0x17c24941db898e 0x131c26289eb892a 0x281e1748a069603)) (q (w 0xa12581c8850939 0x6841384b05821a 0x15bc20e89ca960f 0x2c1e1258b069397) (w 0x90c00f85c70ed9 0xc5c18882290482 0x3140a04b098636 0x42430940c5827e)))) (q (q (q (w 0x29d439f4b0b81fe 0xc441ef83dd1592 0x29d63b1831b062e 0x1aa2586c1a1039d) (w 0xb64587c9890232 0x1c3415e827f05f6 0x5ec0cb81a108ee 0xc5c18881d1039e)) (q (w 0x1d426384c30636 0x7c37082a30452 0xc4418d8317048a 0x2c4e06d812e9623) (w 0xa043864b1581ce 0x73c58bc1970342 0x2c44298853900ea 0xc441148245003e))) (q (q (w 0x1b84151831b062e 0x143c17a84889623 0x2c5c0e7876d09ce 0xa8c11485310a72) (w 0x2c5e3ac8b110dc2 0x2c6623d85570969 0xd62af80350d19 0x11dc58c87710b4a)) (q (w 0xc440e5817b08e2 0x1dc637084c70986 0xc4425a80770069 0x1dc52740358dc2) (w 0xd4238803f1616 0x130c18d83170622 0x1c3413f847b098e 0xd60cb86e10342))))) (q (q (q (q (w 0x1a340a0803b1615 0x11dc25a80770abe 0x130c031803508de 0x1c3413f847b098e) (w 0xd60cb86e10342 0x139c3d2841d161d 0x12d42cb87751592 0x11ec18d83170622)) (q (w 0x7440bd84710eda 0x684386827f006a 0x8a458b8771032e 0x2c4415184c70986) (w 0x2a0a01ac6e10eb2 0x208c3ba47718a92 0x2c3e33187749507 0x15bc2878a010b15))) (q (q (w 0x1d343ba8b0f09ce 0x2c443b682291506 0x1ee201ac0350eb2 0x41c3544a0189aa) (w 0x2c4603b86e0961f 0x9fc58888f90d19 0x8a40e581d1032e 0x1b8401a81830546)) (q (w 0x6840e54b118df2 0x1be40c18b110e1a 0x2c2437080350452 0x7440c186f8806b) (w 0x12844bc82291613 0x1dc18b83110636 0xd43b184a90dc2 0x2c5e1ec856a9623)))) (q (q (q (w 0x188c442874d0b2e 0x131458884931602 0x1d8c2a584c7062e 0x27c0634b11806a) (w 0xc5c0fc81c10482 0x16c0b0409f8546 0x1054354809f00ae 0x1cc120866c813f)) (q (w 0x31e41982fd0dc2 0x25e258cc5a50dc1 0x5ec15e84730586 0x1b8403b81d105f6) (w 0x1db41bd866d0482 0x8a406383690a32 0x130c18d83170622 0x28d228cc2d1098a))) (q (q (w 0x1c3439f80f1013e 0x124c0cb85530aa2 0x1d8c26385190722 0x293c26282a3006a) (w 0x27e18883170636 0x8a40cb81d71631 0x1c343c486f88a33 0xc4418b831b149e)) (q (w 0x2c6e21686a89633 0x1be243cc8790511 0x11dc29c8289162a 0x74417d817b057a) (w 0x130c11484b700ee 0x131c28c849d05a2 0xa8c01a87630aa6 0x2c463708b11098a)))))) (q (q (q (q (q (w 0x127c4bc87ef1611 0x8a43708b11048a 0xc6c52780350ec6 0x2c6404f8311062e) (w 0x1db41bd80c68fdf 0x1fbc1208243003e 0x27c28c849d05a2 0xc4418b831b149e)) (q (w 0x2c642a984c7098a 0x27e15380350ec6 0x31e4fc86231591 0x11cc237853103b5) (w 0x2bd20edc4c70986 0xc4424f897900ea 0x11c228cc31b062e 0x12543ac87ef8a62))) (q (q (w 0x7440cb817b0306 0x8a403a8b09839e 0x1b84122801f0986 0x131c01a87630486) (w 0x131418883170636 0x130c2628b089623 0x291c2374b09898e 0x131c2618a4788e2)) (q (w 0x124c0e987ee962b 0xdec17c82d10722 0x130c26281db057a 0x7c01a8763098e) (w 0xc4418d83170482 0x4e40678a3a83b7 0x3d414a85f90b52 0x12e42a8873f152a)))) (q (q (q (w 0x9d407382710e4a 0xb4440647ef8496 0x9c410987ef0926 0x6d40ea870d0496) (w 0x131c01a8763032e 0x1344287809f098a 0x90400f837b0a22 0x1db40ed89790452)) (q (w 0xc5c188831b1622 0x340ca81e49633 0x2c641c88a4100aa 0x1d8c2638317098a) (w 0x2c443b681db006a 0x43451f873e83b7 0xb440e0828301ce 0x14c429c84931602))) (q (q (w 0x205c0bd875908e2 0x130c0fc81970396 0x7e626284c70dc2 0xc5c09c805d1481) (w 0x1314263839100c6 0x1c344bc849b019e 0x12542988553162a 0x76c3708b0903f2)) (q (w 0xc5c18884c50452 0x1d8c15184c70636 0x2ab20edc09f006a 0x2e44e18273052a) (w 0x15bc39284b9073e 0x294414a828683f3 0x15fc19581f902d6 0x92c39284b90fc6))))) (q (q (q (q (w 0x5c4297416b8ade 0xa5423c85f50182 0x5f40c0806b052e 0x72c0e7827504e2) (w 0x2c6c22a40c18496 0x21641b4874d07b6 0x146400f41f985fa 0xc5c1888229048a)) (q (w 0x126e01a87630636 0x13142a888d703f1 0xf40b541f9898e 0x5f40c181f90e7e) (w 0x71c0cf81990302 0x126c3b6809f0eea 0x1d8c125825d0e3e 0x9d20b5c1db006a))) (q (q (w 0x33c0b581cf0fb6 0x92c04f82290e3e 0xf6c5638ac882d7 0x2a5406089890b0a) (w 0x11414a813f08f2 0x5f40c0806301ce 0x73c40b827504e2 0xc6c18b83110396)) (q (w 0x30612587250972 0x5ae37082a702d5 0x9fa0e3c5870a5d 0xa8c0b5870d11f2) (w 0x38c09c416b813e 0x1efa28cc8f903f3 0x27a2c2c6131616 0x1b840e780630a32)))) (q (q (q (w 0x6fc2c28229032e 0xd43b1816b0916 0x1616151809f03b6 0x1c3424d80c10ed9) (w 0x1b840b581970b0a 0x76c04f80350452 0x33c23282608183 0x39c168813905f2)) (q (w 0x13143f78275093a 0xef20b5c24b098e 0x1cfc1cf842101e6 0x17a42a885a10c0e) (w 0x194168816d093a 0x62423282ff05f2 0x13bc276816b0ff6 0x1c9426384b9098a))) (q (q (w 0x1344267837b0ec6 0x7740eb81c5013e 0x7c1bd85110a1e 0x90c3b682290482) (w 0x76c06084a312f2 0x1d8c18b83110636 0x424442401f806a 0x154c13f849d021a)) (q (w 0x3040eb801f0e1a 0x131c18b84c503b6 0x27c01a87630546 0xd603a81ce803f) (w 0xefa00fc01f0df1 0xf6444240658f62 0x3063ea83d0813f 0x131c262855315f1))))))))) (q (q (q (q (q (q (q (q (w 0x626083813882d7 0x1df20ebc11904fd 0x14e414041db8f0a 0xa8e2d6861883bb) (w 0x17021e8c2c31015 0x39c144449b8b42 0xb8407a88ea8b0b 0x186620487748b83)) (q (w 0x1efe2b884050af9 0x26b23edc0d50f61 0x31c53a47ef8526 0x131c18d83170622) (w 0x224a063c56b098a 0xc6e37c80db0c32 0x1866063868d0eea 0x205e16c84e70b5d))) (q (q (w 0x146c3b688210ec6 0x1cfc26184c5003e 0xeca475c56b07b2 0x270e06d89ad8586) (w 0x23ac2a486f90eb2 0xf6439f80f1072e 0x31c34686190e9a 0xb0c3d648eb8ad6)) (q (w 0x1d341ec873f0f5b 0x31c34680db0c32 0x15243ac86f90ad6 0x23ac386854f0ac6) (w 0x18661bb850a818f 0x139c3b88759099a 0x131c26286230ec6 0x165c3a685950eda)))) (q (q (q (w 0x22ba063c0c70eea 0x102440e47718806 0x129457b48eb899a 0x1b8251fc0c70952) (w 0x1db425882c31016 0x28fc3ba4a51818e 0xb644974a3f8df2 0x2bde161846694eb)) (q (w 0xaa257cc459099a 0x2be45284b01803e 0x1dd437c8a3f0ec6 0x128452f8762947f) (w 0x28fc3ac84ab0eda 0x19b2528c775018e 0x36c4494af98466 0x1a32585c6f91613))) (q (q (w 0x294439f89a90636 0x28fc3ac85490eea 0x29460d088a48637 0x2c463868af31601) (w 0x1d343dd873f14a2 0x12bc37085490636 0x12843b184ab0eda 0xc6e0638a3f0eb2)) (q (w 0x1e920ebc29d03ad 0x184c58acaa9082a 0x41c09f88a70062 0x139c530873f0abe) (w 0x165c3a684ab0eda 0x1d6425087630636 0x31e0638775147e 0x1aa40638b0b0d19))))) (q (q (q (q (w 0xc6c2cb874d0812 0x133c3dc40c78eea 0xc42fd431b89a2 0x1ec09f44cf820e) (w 0x16602c82ec947f 0x24cc3704b0b82c2 0x1a3424f84a70eb2 0x131428f83690a36)) (q (w 0x2c6600f84c30eda 0x264c17e806f116d 0x1ebc3c282730902 0x92c39284b9100a) (w 0x35c06889a2963b 0xa5412f8ae5163f 0xb04567852f163a 0x1be412587750ade))) (q (q (w 0x12e4256875908b2 0x1d8c3a683690e4a 0x130c262851f0a36 0x247c2d042c1803e) (w 0xbc4a985ff052a 0xb740fe8803046e 0x20cc0e781cd05fe 0xb0437081a100ee)) (q (w 0xc5c188838f0142 0x147c1b487250972 0x130c262801f0ec6 0x17d2160cb110eda) (w 0xa540c0838f916e 0x73413a8803045e 0x1b840d08b0d160e 0x92c1618759095a)))) (q (q (q (w 0x1c9425c82ff0df2 0x1cc3b183690a36 0x131428f838d0cda 0x97a28dc01f0986) (w 0x2c4648c891f849e 0xb6406d82c5025e 0x1be417e82ff05ba 0xe3433680730a36)) (q (w 0xda458c87630582 0x1c9426184c50a3e 0x7e346876d003e 0x1d32160c17b10b9) (w 0x146e3b685991506 0x62e235818b08cd 0x162a233c24d04b9 0x7a336c41f09e2))) (q (q (w 0xb0c3ee401f8a36 0x10144c6451b81b6 0x10841dd498d8586 0x190a58cc2d9073a) (w 0x93c48c4b1d8b4e 0x25564aa837e9643 0x2c8e0c282c908d5 0x1122592c4230611)) (q (w 0x2c9e1b882ff064e 0x5a2594c0db0fb9 0x1be2595c5f90bb2 0x1014596c7b9155e) (w 0x1604597c7250972 0x13b4277856f0d1a 0x140c2bf4b31803e 0x162c282857e9667)))))) (q (q (q (q (q (w 0xd244194b358ade 0x134c206857c966f 0x167e0d0859e9673 0x1dd42b78b310b15) (w 0x134c00f877509aa 0x7c3ba856f0afe 0x1f8c1f58b2c9663 0x13bc3ba87250972)) (q (w 0x1dd4288850f09aa 0x2cb6598868d003e 0x1f8c597820b0b49 0x1dd428187af09aa) (w 0x2cb42bf868d003e 0x143a596c7750ade 0x2cb259dc34509da 0x15bc5988b3b1672))) (q (q (w 0x2cb6370801f0eea 0x134c59b8b2f0fc5 0x8c41168b350a12 0x15fc00f868d0eea) (w 0xbfa597c7750ade 0x2cbc5964b3580ee 0x82c0e74b2d8dc2 0x15c41f5857c965f)) (q (w 0x3ac07785ac966f 0x2cf62b9857e9673 0x1744424b3f8f72 0xc5c0da816b04fe) (w 0x2afc46a875882d7 0x7fc28543178ec6 0x18b42074b418a1e 0x2d0e193862d8c12)))) (q (q (q (w 0x51a5a2c4070891 0x17c42f4428d851a 0xbc26a818c968f 0x179c13288d50afe) (w 0x12e42b784230612 0x1dd459881c50e4a 0x36c5948b2d003e 0x142a5a4c57f09a6)) (q (w 0x2d2e269857d0646 0x2cc42b784211691 0x7c3ba868d0e7e 0xd2417c4b318df2) (w 0x4645184b49868a 0x1aa62aa82930d52 0x36c3548a11062d 0x1be4596868d098a))) (q (q (w 0x155400f87750ade 0x2d1c0b6401f9662 0x1c343c4868c862f 0x1d8a00fc6f9003e) (w 0xe5c42844c5914a 0x1aa6587801e8d1b 0x184a3b1c2c50b59 0x7c09f80311552)) (q (w 0x184c070801e9463 0x122c29c82828c27 0x64c2398477096a 0x131c2618311059a) (w 0x73a063c27f018e 0x1464031808115f2 0x23543ac86e1018e 0x15bc58085990eda))))) (q (q (q (q (w 0x1dd447c827f032e 0x5ac26240c7803e 0x23e413f8197018e 0x2c042cc876d076e) (w 0x184a063c01f15e6 0x4fc018813d137e 0x31c39f83db021a 0x295456540c7803e)) (q (w 0xe5c20280d515c2 0xac12587250972 0x1c7c2bf825d0656 0x1dd4125856f0b02) (w 0x31e063870d0df2 0x1aa409e80e11461 0x31c39f83db1636 0x97200fc74d003e))) (q (q (w 0x148c24240c783fa 0xc46273887102d7 0x7a245c5310939 0x20c0fc401f9506) (w 0x12e607a85a283f3 0x130e10582130909 0x1316553800b0b89 0x4ba263c0dd0b45)) (q (w 0x73a28cc06701de 0x6140e84613809e 0xd241df41858046 0x1b8617083be8d53) (w 0xeba37ccb390b5a 0x14ba386c2c712d6 0x17ce26081f30be6 0xd24392c34b0f49)))) (q (q (q (w 0xefc03386128e7f 0x17ca309cb390b5a 0x148c2c645f3897e 0x193c1848ae90e1a) (w 0x14ac38686068e9b 0x15dc17182910c92 0x173c1a981451306 0x15c42c0470d8e9a)) (q (w 0x24fa3acc4050e9b 0xb6c1c9898107d6 0xe5c49982c30ffa 0x187a1c9c34901b2) (w 0x2acc22283430802 0x1db61cb84470776 0x1dd62d6898d0611 0x6aa47cc2c7075d))) (q (q (w 0x8140d6493f8516 0x17da4b5c1cd03a2 0x13c0e64a318692 0x3bc03383bf1507) (w 0x17a4094896a80cf 0x19c1c985a1077e 0x2a9e06980d9072e 0x15fa579c4651039)) (q (w 0xb8c4c1893f12e6 0x5a44a482330bf2 0x103c098817f0ade 0x184c31586490392) (w 0x181c30d85db1672 0x108421183090bee 0x3641cb83ad1302 0xeba0e4caa701a6))))))) (q (q (q (q (q (q (w 0x2a9c1cb81c915e6 0xe4c3d641c98f4e 0x3c43bf839710de 0x10844b88a448727) (w 0x21be315840e8c93 0x14bc0c781ed0355 0x17a42f283ed12d6 0x151c03b82d30e4e)) (q (w 0x3c459c85a10b52 0xeec15780ef01d6 0x3c400585f3064e 0xeec15780ef01d6) (w 0x190c2b98a628357 0x17ce20285f70f72 0x6b2321c2d912d5 0x2a640c781cf03d6))) (q (q (w 0xb640d541ad92d6 0x17cc43741ab8776 0x5a4119822f0bee 0x81421e83090bb6) (w 0x1daa0f5c1d1039a 0x2a64033422f8a16 0x19e2f386130b5a 0x16a42f485e50359)) (q (w 0xafc18445f38b42 0x21be227874a8c27 0x24fe0e68a99039d 0xecc1df82f3025d) (w 0xb6c2d64971872e 0x1c9639283089303 0x8ac0e7820d0151 0xfb4297824d0bf2)))) (q (q (q (w 0x103c0458169060e 0xbc4264896b02fa 0x6ac179813305b2 0x18bc2d480f10f5a) (w 0x16842f485d31672 0xabc075859d0b6a 0xc9c3bf80ef0776 0x22e1cb83b10766)) (q (w 0xb4c39384bd0f49 0xecc193808b080a 0xe5c1dd82af0762 0xabc20287248117) (w 0x6ae3f180a98dee 0x12043d2420d8f4e 0x1bfc106893f035a 0x179404580db0252))) (q (q (w 0x2ce42d085a90bd2 0x1dfc07780eb01e2 0x22e1cb83bb055e 0x25aa106c2650dfd) (w 0x2a42f787a50902 0x9940e683970776 0xecc193802f041a 0x22c06c806d0762)) (q (w 0xe5c3bf80f101de 0xd1443783088117 0x2ce441983e506d2 0x105409283b70772) (w 0xffc1f78971055a 0xe5c1d883b3064e 0x2c92054c08b0aae 0x1bac59c820d8842))))) (q (q (q (q (w 0x1be40e445b58dee 0xefc1a484210612 0xe4c37f87a70b6a 0x1bdc37580d3072e) (w 0x1a3418441c981b6 0xe4e21084230ade 0x1bdc0e480670dfe 0x2a406d80d30dd6)) (q (w 0x7aa033c08b072e 0xfbc00286f70846 0xec4193808b12be 0x3641d9802f0592) (w 0x994033806d072e 0x19c06c83b3005e 0x102437f4005872e 0x22e1cb80678762))) (q (q (w 0x168c37b81270ed9 0x3ac077808b01b2 0x1dfc1cb83bb055e 0x2ce416983088117) (w 0xbc13240a9855e 0x101c4b380a90393 0x36c1d883b30802 0xe5c3bf83bb0116)) (q (w 0x1b9a002c005083a 0xc9c36f80a9080a 0xecc3bf83bb0392 0xe5c36780db0762) (w 0x36c3d6408b800a 0x187402b82888153 0x292436e81490aa6 0xbc43382490a56)))) (q (q (q (w 0x1b4c2f78b390042 0x3c436880ef01ce 0x5740b08b250d2e 0xee43688697053a) (w 0xfbc4b880e701e2 0x1b7c369808b082a 0x36c1d883b3064e 0x22e1cb80050d9e)) (q (w 0x151a0e4c2131105 0x17ac0d641eb8bce 0x16d62fb861f0bba 0x9b6297826d127d) (w 0x151c2ee85ef0359 0xfb42da46f988b6 0x17cc05f86f90a5e 0x17941f6826c8b6b))) (q (q (w 0xb4c565426d8a8e 0xb4c2da43ed858a 0x1341938397058a 0xe5c1dd89cf05e6) (w 0x16a413645b58efe 0xe5c16283ed0b5a 0x13407982d905e6 0xe5c1dd85b5064e)) (q (w 0xecc045816f0efe 0x259c3d683970762 0x16d651985f484db 0x1c9618889030f85) (w 0x25da3b6c1bf0931 0xac0e8486f8046 0x12fc29748838046 0x20743b949038982)))))) (q (q (q (q (q (w 0x3743ed495f8976 0xc224bbc16f0fb7 0x16442c7834b0aea 0x1340b787b09467) (w 0x29263bf83970776 0x11e41f682950fa5 0x3cc3d9818302fa 0x1dfc1dd804d0496)) (q (w 0xe5c1d883b3064e 0xfb45718a7c8fa7 0x3541cb82c3057e 0xb416185f294c7) (w 0x2a9e0c182649533 0x1f4e3d981810fa5 0x1ec2321c2f30c85 0x25a2565c04d01ba))) (q (q (w 0x5f423c4969852a 0x17ca571c1830496 0x73416c802b0eea 0x4e413f8063032e) (w 0x17ce06786f70dd2 0x21bc2d687750a8d 0x9bc135852f08fa 0x2144149834b0be6)) (q (w 0x2e42b782870f4a 0x9b433d86f70dfe 0x134073808b02de 0x9ae3bf83970776) (w 0x2922136c18104c9 0x5bc3ed826d123e 0x1dfc1cb83bb009a 0x18604980608be7)))) (q (q (q (w 0x3744b48ae304b9 0x17cc12580f30fa6 0xeec026826b12ce 0x22c0b783970efe) (w 0x18ac16985f684d7 0x13222f9c327081e 0xb4c16c87758c36 0x14ba3edc52f0fa7)) (q (w 0x101430f4a498992 0xbcc54c4af3881a 0x6043d94a9985b2 0x8440484af981ba) (w 0x84602b81c28123 0x2c0615f82db07d9 0x732541c0491505 0x2a0c1df804b008a))) (q (q (w 0x2c3e19485109507 0x64a53fca7f0c59 0x29fa01bc477006e 0xc2253fcb3b07d6) (w 0x246a1b7c36f161e 0x5d414043298652 0x196c0e1491b82ee 0x9fc0b08057043e)) (q (w 0x1c4c35788fd053a 0x9ac20a808b0d26 0x93c2d64b0f803e 0x15a413082c90d66) (w 0x15a60c183b10766 0x93c58dc34900c9 0xecc13085690592 0x15a60c1816f072e))))) (q (q (q (q (w 0x18ac1df80f30b39 0x18ae193840f0be6 0x18aa592c0f30185 0xec41d983ef083a) (w 0x92c52a890315f2 0x108c309462b872e 0xe5c12589030842 0x256a309c16f149a)) (q (w 0x9d413981a10b0e 0x256c1dc82f892b7 0xebc1f5840f0646 0x18ac526862f0c26) (w 0xe5c1258a5504d6 0x1074045816f161e 0xfac207461384d6 0xb1c106440f92ca))) (q (q (w 0x92c481840f075e 0x29343178183072e 0x25b447c420d82de 0x168c106841b082e) (w 0x60c3d980d5149a 0x2be44818a550c26 0x5bc1cb8b0f0496 0x1eba106c26b0116)) (q (w 0xb1e0f884bd0532 0x183c16383ed00c9 0xe5c127824d0016 0xec4206825f02de) (w 0x1961cb83b307de 0x73c116822b06fd 0x1ac314819b05fa 0x108c30387b905b6)))) (q (q (q (w 0x5f40b7824d1276 0x11417e419b9506 0x97a115c3bf068a 0x103420480650336) (w 0x9b41cb83ef0762 0x1ec432183be80cb 0x96c54185a10bd2 0x5bc06a80dd072e)) (q (w 0x168c58d8af28337 0x35406e83971506 0xebc49d826d82de 0x1941cb825b0336) (w 0x96e52683928337 0x194163c3ad0fc5 0x103e045826b041a 0x3de1a480f7077d))) (q (q (w 0x293400583090b8a 0x35406e816f072e 0x68c17088a2882f 0x14bc2bf817109b6) (w 0x2bcc30d86450ade 0xfac1cb890302de 0x5f420b8423081a 0xebc1f5840d04da)) (q (w 0x1940cd8903081e 0xe5c106826b0116 0x15a413687fc80cb 0x1940c189591506) (w 0x834135808b072e 0x5bc12d871e80cb 0x240c106826b0116 0x1941cb824b14aa)))))))) (q (q (q (q (q (q (q (w 0x23b417981ac80cb 0x139c524419b877e 0xd2411541ad8b06 0x24fc02583be841b) (w 0x179416d822b80d6 0x96e000820d0c36 0x2e42f285ed0335 0x1ec454c83be8337)) (q (w 0x9b6016816f072e 0xafc12d861b0336 0x66e0b78397005a 0x2472170c0650dfd) (w 0x94c0e3840f81e6 0xe5c2648763038f 0xbc01381cc8837 0x106a013ca950b5a))) (q (q (w 0x7ea013c0270342 0x7c19a41fb803e 0xa7e00f829e866b 0x20d220dc01f0cb5) (w 0x7c2714569803e 0x183e00f87f489c7 0x230a309c01f1059 0x7c10c4629803e)) (q (w 0x4e00f80128433 0x62315c01f1161 0x7c00e4019803e 0x8fe00f823e803b) (w 0x2752317c01f1189 0x7c51c4643803e 0x196e00f8ab08c8b 0x2baa111c01f0445)))) (q (q (q (w 0x7c42a4763803e 0x1fd619182f8803f 0x1ff654a886f01bd 0x144a087590335) (w 0x19410683ad05c2 0x8361cb81c504d6 0xefc29782f30df1 0xe5c13680b90176)) (q (w 0xb40e28065000a 0x194135819b07e2 0x9b610681c5000a 0x2e60b780b90f61) (w 0x9ac106826d0d52 0x14032802d0dee 0x8aa106c397038a 0x16ec2fb85e30692))) (q (q (w 0x406f86f70b72 0x2782115c16f000e 0x2a5c1df80bb0fa6 0x3da05cc16f0172) (w 0x17a42f686070b56 0xc011802b12d6 0x1bdc115816f0172 0x8341d783eb081a)) (q (w 0x14032839705c2 0xefa05cc1c504d6 0x83607a80f785b6 0x71a115c5ad0725) (w 0xc2430f85ad02e2 0x1dcc210842304b6 0x5bc0328397058e 0x2e40e2826b000a))))) (q (q (q (q (w 0x2ba2136c2bf005a 0x220c556858d0462 0x14bc54b825104d2 0x67c0cc864d038e) (w 0x16f43fe861b02e2 0xe4c2b7840d15e6 0x140b78065072e 0x1bfc0e2826b07d6)) (q (w 0x9b41d781c500ca 0x9ac21183970172 0x15cc4a140b9838a 0x19437b80b8838f) (w 0x1c8c17d40b9838a 0x1a64082813900c6 0x108c0cd867b0dd2 0x9ac03280050842))) (q (q (w 0x2e423d80cf038a 0x1704437822a8337 0x9ac0cd81a1152a 0x2e40e2800502de) (w 0xb840e280650dee 0x4c32a40b9838a 0x5d410f81fa8337 0x9a614e827f02c2)) (q (w 0x1ba434c826d820a 0x96c01343f18cf6 0x1941cb83930c36 0x108c210800502de) (w 0x1bdc20681c504d6 0xe5c3cd83b307e2 0x2e420a8065000a 0x71417081c504d6)))) (q (q (q (w 0x37c05d852e804f 0xe4c40e85bd08c2 0xe5c1d782c90ade 0x140b7806504d6) (w 0x2e63cd8027038a 0x1eba12dc2371255 0x25240e5820f0416 0x25ac03a825b0ade)) (q (w 0x218c46a84d912e6 0x2ec29784590ade 0x25aa003c56f000e 0x8c0158b2308b2) (w 0x181400380df0002 0xe5c1c985ef0b7a 0x194013826b02de 0x2e41d681c5000a))) (q (q (w 0x1e2bd89248003 0x9c1cb80011359 0x60e280650dee 0xb0c522817f12dd) (w 0x3cc20783bf0692 0x1e9c002816f072e 0x9ac1f580270002 0x5bc11540bb838a)) (q (w 0x2ec0e2800504d6 0x5fe01382c90172 0x149c13b83490c91 0x3d452a819f077e) (w 0x140b7839702fe 0x9ac01380010f4e 0x2914386417f838a 0x1e9c002816f072e)))))) (q (q (q (q (q (w 0x29a115c0270002 0x254c2ec80a782ce 0x29c11b425b8bf2 0x17342e486010ba2) (w 0x9bc12d8291017a 0xd241a28351077e 0x61443781990456 0x116454b80230052)) (q (w 0x15ec26c84cd0a56 0x194236846b1506 0xfac204800502de 0x2e405d81c504d6) (w 0x41cb817f0766 0x28c42dc4029804e 0xac54f80df077e 0x2ec0bf83b30052))) (q (q (w 0x9ac1cb80b907d6 0x714002816f00ca 0x1bdc01380010f4e 0xb82000c1c500ca) (w 0x18ea000c001038a 0x643254005803a 0x19e2013c013003a 0xec2014c0010116)) (q (w 0x92c52a406581b6 0x66a05cca4d014f 0x2f600e80bb8032 0x37e009801d0c39) (w 0x5fe37480db0cf9 0x10205cc3970171 0x149c12e4041811a 0x66e1a98546830b)))) (q (q (q (w 0x1600980190009 0x1bc2115c47f02d9 0x160212dc68501b6 0x36c37d4185830a) (w 0x36c343426b8d1e 0x5d408e82848593 0x2b604a80ac823b 0xb8607080e30ca5)) (q (w 0x168c207828d1649 0x2e413083b3005e 0x173c1cb80a70496 0xd460788970851b) (w 0x119410085dd0319 0x149c017857f0b3a 0x3ac594825f04ca 0xfc600080db01de))) (q (q (w 0x7ea115c22b0a5d 0x24c32f440f8542 0xeec02689768127 0x11ae0a4822288c3) (w 0x19521f9c57107e5 0x88c041807f0292 0x1d1a111c6b50272 0x1223fc7491496)) (q (w 0x6406f44d98712 0x13ae275850e81bf 0xc222b8c0010d9d 0x24a45598b390686) (w 0x107409380d9088e 0x1dfc33d8573855e 0x15ee1cb8435083a 0x1dfc33d80eb1601))))) (q (q (q (q (w 0xecc21a82af083a 0xe5c2bd83b10802 0x16e60798b008af7 0xe4a2ddc1b51479) (w 0x3dc2d645bd9672 0xe5c06980d90b7a 0x3de33d86eb0726 0x1bcc16c84a30de9)) (q (w 0xefc32a84cd15aa 0x1664073810f0df6 0x8e40d785691222 0x1ad42b781fb0afe) (w 0x3dc1a886e909ea 0xe5c378867b0d32 0x260207bc57b0ae2 0x1bfa1a8c0d301b2))) (q (q (w 0xa5c11540f781ee 0x8ae13982750b0e 0x1c297847d0991 0x15bc2c58b3d0516) (w 0xd2c15681c8800f 0x16e41cb83bb0b16 0xab41a5861b000e 0x10141d983bb0b16)) (q (w 0xa1c3cd877f081a 0xeea0e4c3970ade 0x1dfc59c868d0356 0x1bfc37583970ade) (w 0x1bfa0d5c67b01b2 0x3dc0d5857b8392 0x1fc081813881ef 0x11ae07e846a8357)))) (q (q (q (w 0x1bec12984cd0fb5 0x842cc82db0b5a 0x19542b483bf0dd2 0x11ac11c80e7020a) (w 0x1a342bf81fb0446 0x5bc1cb856f0726 0x1ad42108415024a 0x15c437886990356)) (q (w 0xefa111c41d01ee 0x16b407982530fb6 0x13d437482c50586 0x38c07086550086) (w 0x33c1c9868d0766 0x1a6437f856f0446 0x5bc2b883970842 0x7ea111c0f7024a))) (q (q (w 0x238c4c742538536 0x84c20283ad0c36 0x7243d287e30d1a 0x4940b7856f050e) (w 0xeec16c8ae101ee 0x197c37f8223072e 0x39c09c8063010a 0x15c407b82230efe)) (q (w 0x3dc067857a81ef 0x83c0b640f78446 0xecc01182fa8393 0xb145764223858a) (w 0x34c06c85ac8ae3 0x1a2452586868af7 0x1706277858c8b73 0xbea2e4c01b08d5))))))) (q (q (q (q (q (q (w 0xb6e16d83bf008a 0xe5c2b784050fb5 0x6a445445cf855e 0x178e2a38a7c8353) (w 0x154c5258579157d 0x10a421780bc8bdb 0x8a453f86aa8c0b 0x5ec0f281df094e)) (q (w 0x6d452586a312ca 0x18c09c81050d4a 0xefc47682ff05a2 0x105c4bb83930646) (w 0xb6c1d980cf149a 0x108420e80f7072e 0x1a4a324c12502de 0xecc06d8417081a))) (q (q (w 0x108407b839705b6 0x105c20687128d53 0x3dc1cb82db0766 0x1aa432481250842) (w 0xbfa324c397075e 0xb6c20b832304f2 0x4141d983af019e 0x22c01486d10d2e)) (q (w 0x3dc00083970c92 0x166431742798842 0x9b620a826c85b7 0x23b41688a4b0d49) (w 0x9245164417877e 0x26cc26486a50a5e 0x39c1dc82db0d56 0xe5c16186a3082e)))) (q (q (q (w 0xc9c30d856f0d2a 0x18b415684230842 0x108420e832704da 0x9b613c82ad0846) (w 0x1b34538846b0c75 0x1e6c0678a270106 0x9b43f18415020a 0x105c3f186ae882f)) (q (w 0x13d4170426d84da 0x4142ab83b714a6 0x9b620e826d0d42 0xab421184211685) (w 0x93c2e74417883a 0x132616182ad1602 0x173e2cc82430ad1 0x4e423580830c81))) (q (q (w 0x98a324c6b70356 0x10c2b88263849e 0x192407180e10c82 0x173c3878831031a) (w 0xb0c26483bf01ce 0x1adc20a8001058a 0x1a3420e87050d36 0x179c21084230ade)) (q (w 0xe5c07b82ad0726 0x1f8c13c83ad04da 0x7ea136c26d0e26 0x16f433b8393920a) (w 0xb1426483bf01ce 0x15bc3468421082a 0x14322dec2ad072e 0x9b42de450d89de))))) (q (q (q (q (w 0x25c22dec0f704f2 0x16f433a83f187e2 0x9e415683ad04da 0x9e22dec7e301ee) (w 0x1a4a20bc5bd082e 0xe5c07b841700ca 0x18b220bc5bd04da 0x5fc032832707e2)) (q (w 0xe5c13684170cfa 0x108c210841d01ee 0xe4a136c279055a 0x105436881050d62) (w 0x413680290d2e 0x3742d18af28053 0x9b61d983af01aa 0x186c30680070531))) (q (q (w 0x15bc34684050c0e 0x1e941a5826d0426 0xe5c4a583bb009a 0x3dc143877f0fc6) (w 0x6d43b440078052 0x5dc51686c284f3 0x36c06a8aca8727 0x252c3bf83b30776)) (q (w 0xfc601480f7072e 0x17cc13c857512f5 0x39c16c8439055a 0xa43bf83970776) (w 0x78213cc3f1000e 0x192a20bcad5032a 0x4fc03f86391496 0x4943d880b70062)))) (q (q (q (w 0xb0c16c83e101ce 0xab42ab83b7058a 0x134168827907e2 0xa43bf83970776) (w 0x100439385b8816f 0x2b8416882d908fe 0xb1416183970776 0x9e405b8327055a)) (q (w 0x1c389802907e2 0xa4230877e800f 0x1c1cb83b100ca 0x1014264400781ee) (w 0x2b842b7868d04da 0x3dc37380b7872e 0xe5c1dd804d0da6 0xa400080070efe))) (q (q (w 0x9e44bb83b084f3 0xeec026808b01ee 0xa4003877f072e 0x14bc5728546800f) (w 0x82c2c382950be2 0x9d413985e90bde 0xe5c1dc82d90456 0x1fd418440298496)) (q (w 0x88c07985ad0ae2 0x29c0008029077e 0x3dc00389df072e 0x11b2014c4230842) (w 0x17d42a384d1030e 0xa5c14a852f05c6 0x18b451985751556 0x22e32789df0496)))))) (q (q (q (q (q (w 0x61e40281c90b21 0x2442fa80c70155 0x1e40c38297052a 0x22c191832d05fe) (w 0x17542d885e902ce 0x168c2ce85a10b6e 0x41d980dd0172 0x2dc16c8ae10496)) (q (w 0x3cc1cb80a71052 0x1c4ef80f70efe 0x15c42d685e28117 0xb6404582c50586) (w 0xe5c053824b15c2 0x1dfc079882913be 0x187a045c00701ee 0x25b42038401051a))) (q (q (w 0x277c1cb8ae10116 0xa400380f71512 0x108421185708053 0x3544ef80a7075e) (w 0x1c1cb80290762 0x298c414408b81ee 0xa41d783b10116 0x277c1cb80a70496)) (q (w 0x1bdc003c00701ee 0x6d424287608053 0x22e25f84bd032e 0x1d845258af70ead) (w 0x12fc25e84bb1522 0x24600080070dbe 0xb442a98585077d 0x12f454880910ec2)))) (q (q (q (w 0x92c385808b0492 0x12fc1cb84c10a5e 0x1c00086df0052 0x130425e858d0526) (w 0x19143144001800e 0xa65378498800f 0x15e424a408b8952 0xf7c4f2872c8123)) (q (w 0x2ae0828698814f 0xeea05bc2250af1 0x2e61cb877f0ae6 0x165c14e86450551) (w 0x31e20e86f10d32 0x1bd2053c0a713e5 0x195412b8a2d092e 0x1bc405581390106))) (q (q (w 0x29e1cb8a71014e 0x1bc2055c597000d 0x29c33d80ab0172 0x1ad437e80cf018e) (w 0x8940fd40a78002 0xa1413f84a90f1e 0x19c37840b98a9e 0x1bf435a83970156)) (q (w 0x2082033c001014e 0x40c39840a78952 0x13e424a40c781fa 0x59e20886d481ef) (w 0x61e1c183890da9 0x1ab20e4c42f0da9 0x20c39842238002 0x1902115c1ab0272))))) (q (q (w 0x1fc4e2427981fa 0x12c42c9856a851b 0xcb62048a428647 0x18ea1d7c4091395) (w 0x1de21dcc08300fe 0xefe22c892f13c2 0x20821f8c19703c9 0x1c22230c4a90b2e)) (w 0x1c4c382870f14be 0x11fe4a4850c88db 0x264c0f114b1 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,991319),(2,119860593524860),(3,140749770662050),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,1071984270166769833),(19,1035947774888738918),(20,74357498236005668575559814),(24,118757524684933),(26,26391030841361),(27,73753182891143743201935501),(30,7584014415),(32,7231862348606625349765),(44,126457663250575),(48,59847953106111429574983815),(50,50583038238745),(51,824251647655600180),(69,616568497025439369822693802118),(72,609139043437913678974176051366),(73,716150964893417488),(79,9187491977934352736390),(83,1153058410180960425),(84,55531176108057),(85,1121520014555685026),(86,6494042131301458346120),(91,131957435982015),(92,75264155491024371621052566),(93,981897982155833396),(94,119860593524788),(96,74357129233564150579642518),(98,118757524660360),(99,9150301217023463555192),(100,74357940935336641227382939),(111,981897982156013608),(123,74357830281905344559308966),(142,74356833937019841216233624),(143,963870386419859607),(145,9076870068535266418886),(166,8117549264022321381516),(167,6493952053811352813704),(172,7010550965365929853073),(179,9150598491985956929656),(181,67627347927078),(182,10847144907794660253702),(183,548888),(184,218259904036963),(191,100065759117333),(194,68725651185700),(195,9150598490336890331256),(196,968361341327933576),(197,88255311515560969450618884),(198,10773348923201055662084),(199,10773348927599370608644),(201,11275640964),(202,15302172804),(205,32040297805993102333558828),(212,727941992360327176379422801926),(213,761195758468890759),(214,122105677245192745599516722),(224,819750800968704134),(225,1035923583082487942),(227,563003834994483255),(228,74961702855362755492569208),(235,118209782268063),(237,56631157776446),(238,1108020211259728038),(245,161085299392611),(250,1806001728584532012),(252,92919001432197),(253,1425570),(262,47834259185671),(264,1035923583082487951),(268,12819243173),(269,131957436039345),(273,16644292695),(277,614069342468181083088527442040),(279,1080924390957080656),(287,16174686370),(297,12819292322),(298,12027736550504854511622),(300,1121523314164293729),(301,123155503644693),(305,29139474219027),(308,122058072907926),(309,131951596797973),(310,309517049381182202645037096966),(316,55011991546214832195797046),(319,104465886920854),(323,8389378110),(326,972870438916137095),(335,12819120287),(337,1472713363241877508),(341,80273342496835),(346,887298196832829572),(347,896305396087570564),(348,950348591616016516),(349,124804368744580),(352,90713400713241),(355,8389173269),(356,1026904284635504661),(358,13691822212),(359,15302434948),(365,132506252140706),(368,1008890439170834528),(369,13503521126143398363182),(373,9003056068993060806820),(374,126457663250566),(375,126458200121478),(388,15053020595190753755202),(390,923326993851793540),(392,62129319952422),(393,932334193106534532),(395,262474118076930293647676858374),(396,986377388634980484),(397,2292182188181463838263381710028846),(398,119860593524899),(400,8389271629),(401,1121528813467664553),(404,307042076661112988413951754284),(406,68726255525975),(410,9445746394416664862917),(413,1067476821644869837),(422,4058707082415199346758),(424,15089828504499086630933),(425,1842030525603495980),(426,131956429430928),(428,1153045214430691535),(430,74357424381469331744301206),(434,8855513637750068994198),(439,8275502924778873322417430557376560),(455,2150098843603716468584700197396484),(456,1071984270166769830),(457,824251651481321574),(466,119861130453138),(471,68725987008567),(476,761192459464155260),(479,8854901081673044639794),(484,69521167678161807717236870),(485,14966907031),(487,999917878962077846),(488,56631627259945),(490,141303955292256),(502,2150158273491089234898790004178950),(503,6376087572),(504,1044928033289469991),(505,4612109407376003186714),(507,67707742001203571594543246),(519,105015642701983),(523,1044960469688066214),(525,127006345191574),(538,53332153090118),(557,213861857525859),(560,1121530463137833129),(563,3959857188),(565,999888188389662867),(566,8855473106452396826678),(569,1062977070777794724),(572,144296340263207871467024375518977994047492),(575,67077793480751),(581,9039976579837755703462),(582,576945348234292206312541716633),(583,9003056068993060470893),(587,56631359103058),(589,25994340200031293565616132),(604,119989097627488584571437060),(609,56631426015279),(610,1744450652739608897723787269685252),(611,14647012061239258005510),(612,56630687752217),(615,69823657410009289765150873),(620,8302016732800855711868),(621,13429734148748914294828),(622,13429788191944442740780),(624,16108069068),(625,9445818464106941546672),(628,62129319985231),(629,508963388110798895),(634,100616656642183),(638,131957436235950),(639,131957436039342),(646,62129655119919),(652,391835709247488007),(653,6778429465),(675,224307217989731),(692,140749300842655),(693,140754200363224),(696,32039854985039649364393990),(700,131957435981998),(701,1842008533156143110),(719,463901000940683289),(721,1787965337157812228),(722,26391030841369),(723,1751958533056086060),(724,1823994134176776196),(725,3318039),(726,1842008532686258180),(727,495452589698629654),(730,262474118076966323544475885574),(733,1040435979809603753),(735,3186967),(736,67077793103919),(737,3252503),(739,62129319575569),(740,122056462246035),(743,1085491216597139615),(748,3318049),(749,3350817),(751,3219749),(752,3252517),(755,3350821),(757,3252519),(758,8855477612800871088297),(760,1769972931565568044),(762,1783483730447679532),(763,14352044320389790793794),(764,1819512527466643500),(765,69823657410009289765077124),(768,3285297),(770,1013432525396369460),(771,14499618272979467206722),(772,14794766178158820032578),(773,3187007),(775,73753330478608783041462468),(776,3350847),(777,77380144857964065150599372),(779,3252551),(780,62129789829217),(781,14942340130748496445506),(782,756685010740740136),(783,14610298737421724516418),(784,216060880781411),(785,9187550532977523703905),(786,9187491976835109216406),(788,140749770719394),(789,11879596177),(791,140753663090850),(793,3318111),(794,80273342496875),(796,1026900988382969956),(797,80273342496892),(798,1080944183911415920),(799,963850593599782998),(800,819735405523927094),(801,140748361293969),(802,11879653538),(805,1035908187637710950),(808,684627416702812184),(809,1008886589873487968),(810,80273342496820),(813,1013429776952729733),(817,1810557),(822,67077122302031),(823,131951059804241),(831,1085494515534733448),(832,55529901039657),(846,86871217586308),(857,15053034108739421585474),(861,262463237560086321246666539012),(867,262463237560086321248075939846),(874,1117012568181407864),(880,463918595878076423),(886,7268841412844082880644),(896,9187581998789004959761),(907,8560329705973257527462),(909,8560329705973257527465),(911,3691421716),(913,126449676247092),(914,824241202765029470),(916,131956831281204),(920,1116972980930379896),(922,62129655119889),(927,8389255239),(934,8389361755),(940,1024091),(945,855784545857061014),(950,74357498236005667501957255),(952,2535576054278599099717986134999084),(954,262474119626695511910847709250),(958,56631157776466),(959,6308945942),(960,68726725247044),(961,68727060865060),(962,6308913214),(963,3557179417),(964,3691421721),(965,56631157776406),(966,131401304367238),(967,1071984270166614182),(968,67077793439806),(969,60477300727830),(970,123710025072692),(971,423386197889835033),(972,34088551882774),(973,6174728212),(974,84122774044758),(975,12950091770787864870978),(976,55531511775268),(977,968378385771675798),(978,8389509214),(979,8389435469),(980,60479448473622),(981,84122707058824),(982,6778707988),(983,8389509182),(985,30240126828564),(986,30240126607365),(987,30239925592079),(988,262470492037476332793191841836),(989,1153058410180911319),(990,1153058410180837559),(991,8389492827),(992,55528894382121),(993,62129319952446),(994,855784546259771542),(995,8412399913481976782872),(996,62129655570512),(997,563012082741321825),(998,83569394032664),(999,127554691555464),(1000,8302007728899599098006),(1002,116010759012502),(1003,6308741171),(1004,1013432526134640680),(1006,4563836948),(1007,118207768879236),(1008,118208439959606),(1009,1024092),(1010,118757524668425),(1011,1024108),(1012,118757524570245),(1013,5570469908),(1014,2271904730338006202848682145497134),(1015,100616454529047),(1016,32039596730626465721270276),(1017,16040017982),(1018,51132458647620),(1019,936832844864536709),(1020,310770916827136005),(1021,3691421732),(1023,68726255525970),(1024,62127104794641),(1025,463901001477644326),(1026,34088551882790),(1027,454917442998018089),(1028,59380406452244),(1029,463926291520200745),(1030,6778650694),(1031,1121531005711491109),(1032,105015642619928),(1033,968374535400382488),(1034,824242304827154456),(1035,62129319895062),(1036,563012082606710825),(1037,50780492797024915648061464),(1038,8389492828),(1039,486444289657053225),(1040,1153058410180968679),(1041,1024097),(1042,10201341976),(1043,113260906021007),(1044,6308945990),(1045,68727060832288),(1047,436896997308817433),(1048,68727664943149),(1049,43985163067417),(1051,508960090515251217),(1052,6778748948),(1053,130300517498972),(1054,1121526065091354820),(1055,563005485268508697),(1056,50581091942420),(1057,8389607521),(1058,1153058410315186405),(1059,6778568712),(1060,117658348167263),(1061,38487470710809),(1062,15301386292),(1063,125356539945014),(1064,68727664689229),(1065,62128917086216),(1067,12818792558),(1068,62128917102600),(1069,508960088904769561),(1070,30240126828569),(1071,7584096323),(1072,68726725246996),(1074,8389402692),(1075,29140413874201),(1076,92368640614409),(1077,53331817504836),(1078,22542136057876),(1080,67077793439838),(1081,1121530463808970977),(1082,50583373783065),(1083,563003285574164505),(1084,609126650398519927660924878935),(1085,563017031214735452),(1086,68727060865116),(1087,247715573369208839),(1088,1765445692438265902),(1090,117661570228358),(1091,30240126844950),(1092,62128917299232),(1093,8191210145025285537832),(1094,391851654179504153),(1095,238708374114467845),(1096,454892702174330888),(1097,68725651185684),(1098,53332488675408),(1099,1121523316177813670),(1100,136905574064343),(1101,454892702174330905),(1102,7748434239112925577363),(1103,9076811514592278274246),(1104,1121524415688736820),(1106,62129319895078),(1107,9187514495383337353363),(1109,1153058409375522969),(1110,1107994922022486151),(1111,33551491928950896100589612),(1113,6751972253422200602687),(1114,8781695141208258961583),(1115,14647012062339038109700),(1116,6510305342),(1117,495452588557656105),(1118,508963387439767593),(1119,62129320009766),(1120,16106971203),(1123,62129655570480),(1124,9445746394417134698655),(1125,9445818456959042117839),(1126,1153045214162190541),(1127,1153054010859258061),(1128,1153045214564933848),(1129,1153045214363582679),(1130,68727664943205),(1131,9076870067985174544455),(1132,8523251546599468048471),(1133,12818817118),(1134,1121531562716602584),(1135,136904701681880),(1136,1121528813870391512),(1137,62126970511368),(1138,62126970707985),(1139,1153056756819443887),(1140,1040435979809603759),(1141,68727060865121),(1142,56630687973398),(1143,9076843046387410083975),(1144,68727060881502),(1145,5030646720749273548753976197185702),(1146,8892371100950437871782),(1147,43985028849681),(1149,1040432131183132807),(1150,100615582834812),(1151,8191210148874180280465),(1152,1108016912255041711),(1153,7181320242),(1154,999899734335545494),(1155,140749770711190),(1156,1116993323170717816),(1157,8855121781692070961176),(1158,1080943083728019497),(1159,9076838540037124833391),(1160,100616455315606),(1161,15301836869),(1162,508967237811044429),(1163,7584178224),(1164,25994340335139282386731012),(1165,135252682399907),(1167,3556933651),(1168,1107986125593763990),(1169,1108003718115508383),(1171,9999892548),(1172,6510305312),(1174,26391030824985),(1176,936845489248206981),(1177,55530706247705),(1178,9187577552925013500073),(1179,62128917159968),(1180,7584178256),(1181,107),(1182,8389533797),(1183,88255274414892394825711620),(1186,7969961827575153287318),(1187,8389361723),(1188,8187682863),(1189,548917),(1190,6308634671),(1191,7248584796),(1192,13355319304),(1194,2271892347914856037619194541916176),(1195,548905),(1198,56631425687559),(1199,876636),(1200,56631426277455),(1201,59380540940356),(1203,876638),(1204,6308716599),(1206,15053020599040051101762),(1208,47830433710100),(1210,108312969494662),(1212,1026940575633997924),(1214,74356870862035935812698271),(1215,972895723387936791),(1217,7382483003),(1218,15053047628335000698926),(1219,74357830281905344559374511),(1220,981902380337037398),(1221,14160724036),(1222,8389435483),(1224,14942340134597927993410),(1225,14610298741271156064322),(1226,13355221000),(1227,563012082606932016),(1228,53332622385169),(1229,100062068449334),(1230,9999974482),(1231,609136625549358428175966994566),(1232,53331616104480),(1233,144296838723706290810476723457673614475268),(1234,1107986125593895081),(1235,55531511422981),(1236,1153058410180829337),(1237,136905372786904),(1238,6778667028),(1239,6198822165229935296552),(1240,972895729294188692),(1242,126457663250569),(1243,9076811512392851906713),(1244,74357129233564152391721113),(1245,131404995559591),(1246,118757524643973),(1247,7969961814377993674887),(1248,122602056810576),(1249,55530840563737),(1251,118757524668551),(1252,1153058410181042407),(1254,9003074085041173471396),(1255,6912983127),(1256,6752265023136403062824),(1257,9187519006128649724039),(1259,1121527164602982497),(1260,1153058410180960485),(1261,10810269458237556883522),(1262,62126970576913),(1263,67),(1265,1121520017173348568),(1266,118758598451333),(1267,9445818456959444811921),(1268,9194487876),(1269,9076870068535266394247),(1270,633893310382795283698187231382),(1271,8523368657784919343254),(1272,9076770979996205965462),(1273,1121520012542263444),(1274,761192459732680849),(1275,9445854496202428293336),(1276,136904768757913),(1277,549493036112338997),(1278,9445854496203099398360),(1279,9076798002144061571207),(1280,20771479616327491572077834781940203566),(1281,8191327264457945718919),(1282,75264192600716641195188359),(1283,74357461301979076927676551),(1284,9187577559523157352663),(1285,1153058409979617496),(1286,8560081976655523029127),(1287,67074706038837),(1288,68727060881470),(1289,1013431976446263501),(1290,9224385468831423414426),(1291,9187586568371612352681),(1292,15435964483),(1293,140753663148201),(1294,936861434247258248),(1295,1085480221950484616),(1296,9187519006123548745790),(1297,1062977070777794597),(1298,9076798003793396162710),(1299,84122706968597),(1300,7932955736241568268438),(1301,126457663250599),(1303,12012920852),(1306,423386197419933718),(1307,1013422626436186257),(1309,454892702778163205),(1310,1040435979809603750),(1311,972861642219069575),(1312,71939646596776409689276550),(1313,6778749015),(1314,262470492037476332793527459884),(1315,9003074085041039229096),(1317,1040457421293019305),(1318,1842008535035191302),(1319,981897982155882520),(1320,508963388580618281),(1321,9150593984534481649812),(1323,6510272534),(1324,6912925718),(1325,7969961814377993781383),(1326,59928753053766),(1328,68726859505751),(1330,68725987008532),(1331,972870438513442949),(1332,9003092099439548711076),(1333,67076786708530),(1334,131406002446470),(1337,4990047236500344315675665480597638),(1338,62129320009815),(1339,1153058409375604889),(1340,1121530463204868279),(1341,8523427204028507168902),(1344,68725986730004),(1346,1153058410180968631),(1347,463901001544704022),(1348,51682885427225),(1349,22541666271252),(1350,391843406902665236),(1351,9445854496203099005097),(1353,6644531220),(1357,423386197419933721),(1358,68725987065936),(1360,1153054010859307213),(1361,62127776063527),(1362,2515298598550835422096582739853378),(1363,55528894308372),(1364,999917878961578119),(1367,3959857177),(1370,9150274193225535225976),(1371,1121524411662123108),(1372,1116976830227726456),(1373,252559716987521837668862312452),(1374,74357719601440899416244374),(1376,8412679160296561352741),(1377,247607957088679772347728805894),(1378,262460819745340580137078677510),(1379,62129789739056),(1380,1008926177124515936),(1382,495452587550883862),(1383,56628540252207),(1384,999917878961954963),(1385,454892702778335252),(1387,9445746396616157954201),(1388,8191327264454321799303),(1389,968389931113570457),(1390,549710667369995814319500083332),(1391,67077793480783),(1393,17613609726801645568886776846857846788),(1395,8560329705974398263431),(1399,9076870067985173766183),(1400,391847256133115929),(1401,14610384314611744227394),(1402,454892702644117512),(1403,7248584802),(1404,30240126869509),(1405,4990062091780815668180820811907206),(1406,1071983720276615337),(1407,117661570228361),(1409,609138438938087858917432672390),(1410,9076766458802244731033),(1411,463904850171043881),(1412,68725651185689),(1413,69521425910060841983795350),(1414,463901001410486280),(1416,212945636025596112050640175108),(1417,29138736037896),(1418,7969961789088018178158),(1419,1153058409375604951),(1420,6912958551),(1422,1643872141999194156),(1423,144296838723706290810587421937615168020501),(1424,212945636025596127444004290564),(1427,53331481591816),(1428,4563836953),(1429,32040076255883895471611920),(1431,283753167957860360),(1433,563017031214817361),(1434,43985028849689),(1435,68726725271643),(1436,15089828501747556081668),(1437,62128782958640),(1439,2535568627544799430176282276905004),(1440,62129789599789),(1442,53331683287072),(1444,6375989316),(1445,563017031214809165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x295a2b9c54b142d 0x134c500458581e2 0x6ac07e86548b3b 0x249c1ef89e513e6) (w 0x1bf41cb86f10d32 0x19ec1d7884d0002 0x1bd22d0c0670dd2 0x16de25485b191da)) (q (w 0x16e635a864503d1 0x656045800d0329 0x1bd42cb856903a6 0x1ad41db85b914b2) (w 0x1a6429a853101e2 0x7542b441d38dd2 0x165c2d888ef0116 0x1ad41db869903a6))) (q (q (w 0x1ba42d080f10b6e 0xe5c00086fd00ce 0xfc20e9c5350a62 0x6540f241d582f6) (w 0x720cac5350a62 0x1bc21f8c4110826 0x118437a41d383a6 0x19c37480f114b2)) (q (w 0x1bc40e980010dfa 0x1ba41d786ff0b42 0x1bc20e9c6ff00ce 0x13fc2494461875e) (w 0x22c44285a18362 0x8a42e345b18a96 0x15a437d865f0b6f 0x29c37a85cf0c86)))) (q (q (q (w 0x152435a86990b2e 0x118400086fd03a6 0x19e37f80670dd2 0x1b520e9c6430cbd) (w 0xb3430744618296 0xb7c21183ba8b73 0x178e1ef83228b7b 0x2ea0b3c41302cd)) (q (w 0x4ba05dc41107e2 0x244c1d943f180d2 0x17ce27283908bdf 0x11aa306c1b50171) (w 0x1b2c09e822b0896 0x33c06d86910457 0x22e0da808a88d7 0x1f72316c40f0ec5))) (q (q (w 0x14ec23a4649805e 0x40c13c464f8a62 0x1a360318a2684f3 0x7e427a8ab50455) (w 0x43a889090d5a 0x4142cb86a08d53 0x1a8435f862c8df3 0x1aa635486f90b2e)) (q (w 0x6c43ae819103bd 0x1d9c15381fb127a 0x16643bb86cb14b2 0x1ab4063808301ce) (w 0x1be600087510002 0x108407985710765 0xe5c4388a590846 0x26b43ae470d8ade))))) (q (q (q (q (w 0x6dc1538a0d0946 0x1cc4021870d0ece 0x7e4235822b01c2 0x16643bb86ad0df2) (w 0x19c1cb87510e22 0x1aa4092816f0002 0x64422e8a6883f3 0x156c2af893d0e8e)) (q (w 0x39c52c89e50e92 0x3f432985950e9e 0x7e42cb86a10206 0x3d42b8826c8207) (w 0x2964211842101e6 0x5bc115c39710e2 0x16c2235c56f024a 0x1d1c22e860f0616))) (q (q (w 0x199c47182bd0586 0x4e44fa81ab00c6 0x11ac3a486a1076e 0x79a0d5c0670e9e) (w 0x4dc0db85b18c8a 0x156c2af81ab05c2 0x1d3c23587490d7e 0x40c2cb87050b2a)) (q (w 0x6ae03386a903f2 0x4fc09e807f05c1 0x7e408185970356 0x205c53d87668207) (w 0xedc08a893d0eba 0x42cc877701ce 0x9d40ea885c822b 0x6ae125875d0946)))) (q (q (q (w 0x24f40d58063025d 0x4543888a590ece 0x1ddc34880db01ce 0x1ab400080670b32) (w 0x1ee208ac1030002 0x4520d5c40d080a 0x1e2403341158b2e 0x7e625788dc83ab)) (q (w 0x1aa63a388df0e91 0xedc1f1893d14b2 0x1d3c07380010ea2 0x408a87510b2a) (w 0x18b435641158206 0x1c4237cc0010d96 0x1a4400086f903aa 0x1aa20eac5970002))) (q (q (w 0xedc52c80a907c6 0x1a1407880010ea2 0x1afc350862d0e0a 0x19c081811503aa) (w 0x40c1ea877a8207 0x39c52b41038002 0x267452941158206 0x102421c8397076e)) (q (w 0x408186910ef6 0x102403241d5822a 0x19c0ea83970ef6 0x136a032c1030002) (w 0x41435541d5963a 0x1654364862c8d53 0x165434786a90d56 0x1be61bb8a9c8d53)))))) (q (q (q (q (q (w 0x194354870d883a 0xebc38746a98206 0x1c9c38681028e4f 0x1942ca81030d52) (w 0x183424b87688d53 0x15dc58e460d8d9a 0x29341d9472789ba 0x101c200896d07da)) (q (w 0x110c169816f072e 0x1dfc1dd820d01e6 0xb4e20e839706ee 0x1de408a860d0e26) (w 0x40c03383970d52 0x1122032c0650b2a 0x1aba1bec16306fa 0x21dc36681150c5a))) (q (q (w 0x456033810300ca 0x107408a8a890e25 0x40c033806510ee 0x40e150828880cb) (w 0x191436585690d59 0x45600080650d96 0x22a150c38708ad 0x104c527408b8a9e)) (q (w 0x12bc2a48a8487db 0x18b6254856a8c1b 0x6520ecc1d90509 0x153c0da808b11de) (w 0x183425480a70a6a 0x1aa62578844832b 0x1cb63a486c30155 0x159409f853903b1)))) (q (q (q (w 0x7662a789f907be 0x39c0ec86770155 0x1afc00341d994b2 0x65439641d983b2) (w 0x15a20ecc3b703b2 0x1b0c352872d8c8a 0x1dfe39686748ec7 0x1ec625489f90cee)) (q (w 0xaa40fd822509c5 0x1afc22f87d38486 0x1afc39686a08fb7 0x4fa3b1c7630f62) (w 0x1f761ef87b193d2 0x173c16c8397077d 0x19dc33e824b0cea 0xb6416181d90fba))) (q (q (w 0x7663b18a5901ce 0x13343a784b10fb5 0x1d8c22c81d915ee 0x1ffc08a806500ce) (w 0x5d40f041d9872e 0x2a40ec43bf82e6 0x15a435041d980ce 0x19d222cc243077e)) (q (w 0x178c12183bf0b9e 0x116625884590962 0x1c223b1c3af0e0d 0x10741cb83af0efa) (w 0x1f762b486748fb7 0x1d8c2a480a70fb5 0x90c25883bf000e 0x76408a806508b2))))) (q (q (q (q (w 0x2ae36080aa88b3 0x1d6a3b1c60d0e8e 0x2adc383868708d6 0x1a1a3edc067095e) (w 0x1d223fec74713f2 0x27e43a7846d08d6 0x1a24115868e88d7 0x1524053846b0cfa)) (q (w 0x11640b787db0ffa 0x19408a81d90ec6 0x1a115c56f00ce 0x11b2235c7070d82) (w 0x11ac2a4860d014e 0x4540328439075e 0x8ae115845903b2 0x1d1c05587890e0d))) (q (q (w 0xefc2e7869a8157 0x116603387890486 0x190c2b485b70cc1 0x1adc384870f0d36) (w 0x29c1f184590f12 0x12bc2a4860d0ad6 0x45403283b70156 0x19c115812503b2)) (q (w 0x2ae033822b10ee 0x12bc3b48a750ebd 0x178c4fc87790952 0x8ae366800683b3) (w 0x188c22cc4f903f5 0x273c3b480a70a6a 0x1d4c20e86cd0962 0x1c4c169877903b2)))) (q (q (q (w 0x1a4c0ec87530456 0x2ac08a806500ce 0x1c4c160864e814f 0x12bc2a4860d0ac6) (w 0xe5c1d982bd1226 0x36c055811500ca 0x17ca032c067014e 0x15d443840a785a2)) (q (w 0x11840ae40ab8842 0x150c07b81fa822b 0x7662a9840f0512 0x1152115c57913ad) (w 0x60457142c187be 0x118607a86e085a7 0x158c410854f0e11 0x11b61bc88f688d7))) (q (q (w 0x267a2f9ca430de5 0x190c351464f94da 0x2a32360c6c10cd2 0x36c54546e181b6) (w 0x15c615685708ec7 0xef23edc09903f5 0xaf442940f581ea 0x16e02d84988ffb)) (q (w 0x241a2d8c7cf0b61 0x24424c47cf820a 0x1ffe14e891a8123 0x2af2410c42f13d9) (w 0x65c053482d8aa6 0x20d624f89cc814f 0x40a42ac40f0835 0x1ac42c41038376))))))) (q (q (q (q (q (q (w 0x21760be825c90b3 0xe92081c5530205 0x73a065c0cb07f2 0x1ec39843a580d6) (w 0x2641138b0287f3 0x41413c409d813a 0x218e2a489f684f3 0x1fc2437c553130d)) (q (w 0x155406042b18562 0x4760bb811c8183 0x1672267c42d099d 0x12ec18d459d8976) (w 0x27610f809c8637 0x260a3f8c1a51005 0x60c3fd4803852a 0xab6156836e9107))) (q (q (w 0xab21b7c3db099d 0x1bdc03342ad922e 0x228e2108570899f 0x7ea0e4c4290391) (w 0x572207c40f11fe 0x60413048a98296 0x230e1c381c89163 0xa0a462c32f0599)) (q (w 0x164246ec53b0a86 0x150c27282890526 0xb4407384990722 0x10742a98435077a) (w 0x19fc57f801e886b 0x5d4142401f89f2 0x154c42a867f82ee 0x55c32d80ae90ab)))) (q (q (q (w 0x7f428840af8296 0x12a454241578402 0x11ec1c980b88cb7 0x17438d40b9836a) (w 0x29ca045c4a90116 0x21e21c9c1b50aa6 0xa4c27283910f1e 0x10d429287850b16)) (q (w 0xe4a21ac553083a 0x234057439391de 0x4763ff811c815f 0x28f23ffc24d04bd) (w 0x1394149849d0a86 0xf043d4878505a2 0xeea43cc553077a 0x16443c284e511ae))) (q (q (w 0xa5c1cf8aba8777 0x277c3cb8a35077a 0x13c1e0439f81e2 0x1e5e02e827e8f0b) (w 0x3c451a8785073d 0xa5c0cc8804873f 0x1e161a989848333 0x2a1a46bc2530835)) (q (w 0x23be07888ed8496 0x22360d082d91119 0x17e2058c0b10cb9 0x41448848f9852a) (w 0x21c4292877c91ff 0x245e0d083109213 0x246e27381a11599 0xb8e2c5821305c5))))) (q (q (q (q (w 0x11dc239845d0969 0x74415e84cb02f6 0x8cc03a88f70a22 0x12e607984b891ef) (w 0x8be25d84bd045d 0x11ba48ec2d10911 0x212a197c333065e 0xe1c527433385b2)) (q (w 0x249e0fe88c6924b 0x24ae2d7826f0911 0x17f2497c41d1211 0xddc11749418b4e) (w 0x10244af422f8ed6 0x26fc31a49438ee6 0x4f4018813f01c2 0x250c3a583db021a))) (q (q (w 0x254e1b081609287 0x250c38549599456 0x12fc25e84849287 0x259627b812292b7) (w 0xf324b5c59908a5 0x184431b496f8a6e 0x7cc18284250532 0x16344b3830703e2)) (q (w 0x7c621c84bd0982 0x120a0f9c39507ad 0x21b2182c4bf097a 0x2a043b9430781b6) (w 0xec2308c6f701b6 0x18443a546378fd6 0x1cf44a1868b03e2 0x184651086f483e3)))) (q (q (q (w 0x1fae3a985930ef1 0x13dc1e388ad1109 0x22b624a8499050a 0x157e0f3855f0551) (w 0x1254249805f0381 0x25ce16283b29287 0x114037824b1641 0x116096813304be)) (q (w 0x258a0eec53103b9 0xa4c3c849638586 0x1394479456d8ada 0x10b4356479185a2) (w 0x25de216869c91e7 0x25ee1ab801905d9 0x16424b7c53112dd 0xbba4c0c41f09da))) (q (q (w 0x19c37742ef878e 0xa743d149858dee 0x100e20183088f47 0x261e15b82b90799) (w 0x13724c7c37b11ed 0x245226ec3530c8e 0x128423a437586ea 0x106c112882c922b)) (q (w 0xf7c470499d8376 0x26fe2ca862e9367 0x27f2191c3d90645 0x12ac42249c58b26) (w 0x272e12183be908b 0x7dc0ba822b112d 0x5d400b802883ef 0xc9c3fa402982f2)))))) (q (q (q (q (q (w 0xc9e3cf84248457 0x92c06a80dd0989 0x131e06a84c6898b 0x1e7e0d382dd0911) (w 0x1fd606a839b0761 0x1b324e6c4090d99 0xbb24e7c9cd0fc6 0x10b40b083cf06c2)) (q (w 0x1afa4eac01707b6 0x11ec14989d5139e 0x5c00d863f0d2a 0x273e33b80110f3a) (w 0x20140d384c50e3d 0xec24e7c6b9139e 0x33c4b985a315e6 0x1b3436286b913e6))) (q (q (w 0x39c079839708c2 0x27564e7867714b2 0x1b344ea83af0d7d 0x273c00086cb139e) (w 0x110c20a83cc939f 0x27861ab82ec93ab 0x16ba13cc2790d39 0x16be2738a110fde)) (q (w 0x6c3f7c29d0d39 0x9fa4f4c0170022 0x273c32089e904f2 0x5d400b80110036) (w 0x19b213cc6b50cee 0x13c416a84830a46 0xf3a4f4c279139f 0x1054211863f0f3a)))) (q (q (q (w 0x27b600b80110036 0x108c4fac7a50d99 0xf6c4f689f493ef 0xbb427889f70c7e) (w 0x4400d89e90d7e 0xd0423d8677002e 0x5cc175427984f2 0x11c427082eb82f2)) (q (w 0x27b608c869c93d3 0x440bb801b1452 0x192a4fac175002e 0x5dc00d8a3d125e) (w 0x1af40ba80170022 0x6c32087ef13ea 0x27a23f7c0170022 0x1cc24f4c17902e6))) (q (q (w 0xa542d349f58002 0xddc4e6844293ef 0x18e447586cc93fb 0x25064a082349403) (w 0x283630e888d04f1 0x142c14a82970635 0x36c553431b8b1a 0x4400d8a00942f)) (q (w 0xa5c2ce4a01802e 0x106420f881d052a 0x6c2a8864b1422 0x288635c80170022) (w 0xe6c035857105f1 0x12740e3861d05a2 0x13942ce84950946 0x16342e086c302e2))))) (q (q (q (q (w 0x134c30f8a451422 0x6c40e856f09aa 0x5e40ba80170022 0x71e22f86c50d72) (w 0x1ae615f84d30f01 0x1e061eb879d07cd 0x71a513c41f13f9 0x1b345108a270832)) (q (w 0x6c39880010c7e 0x1fbc1bb80170022 0x71e4e68a0113fa 0x12bc4e6c0770c39) (w 0x7dc32589e904f2 0x6c28081c70a92 0x71e50080170022 0x27a432584af1419))) (q (q (w 0x4400d854903ee 0x6c28089f5002e 0x28043f780170022 0x14dc3c0896e83ef) (w 0x288440e84cb08ee 0x10e40bc81730812 0x7dc31f8a01082a 0xbf416882ff057a)) (q (w 0x6c00881c70fde 0x1b344fe8377002e 0x192c26587c883ef 0x1e0600b80110036) (w 0x12843c087fd08ed 0x71c0fb854913d2 0x5e40b985011402 0x1c7c32a41c786ee)))) (q (q (q (w 0x1e06204886083ef 0x19523f7c4cd103d 0x6c31c86cd1032 0x19a3fec0170022) (w 0x1b1636283971386 0x15ac25489630c95 0x1334362863f07b2 0x71c35f85970d9a)) (q (w 0x1b1600d80170022 0x9e44fc84a90d85 0x1ff435886c50cee 0x6c31c81c70d7e) (w 0x1afa362c0170022 0x1b142a481c71132 0x19042a7811c8ffb 0x18743fe86bd111a))) (q (q (w 0x9e409289e9095e 0x140436285490c96 0x47600d80170022 0x218c01482e5013d) (w 0x4742a584a1112e 0x5d400b85970d8a 0x114208ec1c70d7e 0x132c40e46c58662)) (q (w 0x225e1d6881c8ffb 0x6c00b811d13e9 0x231423b411d8022 0xb9418e833b1426) (w 0x26dc1e78a250a6e 0x5e40b986950f3a 0x4431f855107b6 0x18fc4bb80170036)))))))) (q (q (q (q (q (q (q (w 0x5e600d8011002e 0x5e419dc93d0c71 0x19dc13c86c30d9a 0x4408e81c70d7e) (w 0x19520bcc0170036 0x5c00d80110f12 0xa74144417982f2 0x1a740e3c5550232)) (q (w 0x5dc0bc82898c82 0x4408e863f02ea 0x103a08ec0170036 0xf641e641798232) (w 0x1274325440f8a9a 0x9dc27284e7032e 0x39c08c86410f26 0xae415b82bb07ae))) (q (q (w 0x41c3e84277823a 0x1e4e34e869587b6 0xadc1eb84151111 0x1ae23e8c11d0572) (w 0x1e741eb46b9881a 0x258e1db82b9056e 0xa3c0ff84e90f71 0x21c4285820b0a46)) (q (w 0xa3e27383110a1e 0xddc22184090c75 0xc6418983db1592 0xc4620a811d061a) (w 0x18d42038401051d 0xddc22183770556 0x192c34e86951592 0xae415b83d30aa2)))) (q (q (q (w 0x47418683190626 0xa3e20a83110fbe 0x110c29184e912d9 0xbfa188c37710e2) (w 0x25b415f83b50d1a 0xd4c188841f1322 0x2b1c28581ff0bf2 0xddc14a829709ce)) (q (w 0x154456486410c96 0xf3c1eb83db0aaa 0xaac31a87df051e 0xc6418982b9056e) (w 0x8d2147c11d061a 0x17fc35981c506fa 0x11bc2f88353096a 0x142c4bc84cb03fe))) (q (q (w 0x14041bb8ac70636 0xc6415586350576 0x4741868313056a 0x107c20c864b09ce) (w 0x143c0ff87b88623 0x14c4188431b8a16 0x19042c38297052a 0x154414786510aaa)) (q (w 0x1cc11a43118a9a 0x17fc41982fd0d1b 0x7fc52285f10692 0xa54285850f0656) (w 0xcae1f584e7052e 0xcac1b9836d064d 0x36c32a432b87d6 0xdb419383ef1387))))) (q (q (q (q (w 0xedc155863506e6 0x34c06c85a893d3 0x2a4c274842493eb 0x17e431989f507de) (w 0x27a4285850f03fe 0x18d4188879f0656 0xa5c14a83b70556 0x192c273828f0ca2)) (q (w 0xc462aa86410aa2 0x2a4c09782f30905 0x18ea179c9c3076a 0x192c18884e991e2) (w 0x107c35943118aa2 0x22da1bec99906fa 0x68403b8b350ff2 0x17fc1be82351236))) (q (q (w 0x7fc2fa85f106a6 0x139c1bb8ac70a16 0xbcc19584e88d67 0x2b2421683d701ce) (w 0xaac31a84e70d66 0xc4c1db82b9056e 0xc4408e830d0632 0xa5c14a828f0ca2)) (q (w 0x168424c42f38d3a 0xcac251833a8657 0xadc15d85010c76 0x4ba195c11d0626) (w 0xcac30e80771386 0x2b2421683d701ce 0xc6418982b9056e 0x1944188811d061a)))) (q (q (q (w 0x2752195c69d051e 0x4bc21c83ad07ce 0x39c1f383d289d3 0x10e408e82b9056e) (w 0xadc1bb885309d2 0x1dc188811d0572 0xf5a274c28f0ca2 0x4bc2d0c0e712ee)) (q (w 0x1dc2748ac91386 0xadc25084a30c3a 0xc3418c83130572 0xc441478651023a) (w 0x124c11084fe89d3 0x49c3e842218932 0x1954125827501ce 0x1944320832b03ee))) (q (q (w 0x7de0cb8311051e 0x187403b88910ca9 0x19440cb81f7036a 0x8842748639051e) (w 0x47415b83130622 0x9fa0fbc5010576 0x1ace0fb829313da 0xd4c2ff837d0469)) (q (w 0x2b1c28581ff0be2 0x18d40e2832b06ee 0x13fc10184e50556 0x194414a81f7093a) (w 0xadc1898311051e 0x190428082bb023a 0x1f0430e41f78d66 0x884274863903ee)))))) (q (q (q (q (q (w 0x47415b83130622 0x190412585010576 0x19020fbc6550d66 0x10541eb82f313da) (w 0x47415c82b70f4a 0x7dc32584e70622 0xa1c31d41f78c76 0xae415b840f082a)) (q (w 0x1a72147c1f7023a 0x1ebc31d427784ee 0x7dc2a8864b09ce 0x92c2d0827285e7) (w 0x36c4e6812e8623 0x127432880e7036a 0x1394325896307ae 0xa1c3d78a11082a))) (q (q (w 0xaec18886410c76 0x7dc08e82b9056e 0x9da188c65505e6 0x97a13bc2f303ee) (w 0x36c13b84150fae 0x192a13bc1f70caa 0x10dc3e1829d0836 0xadc08683d7082a)) (q (w 0xc6418981f70572 0x243c325432b823a 0xf5c20a87c30b22 0x2014139819701ce) (w 0x293c19586410496 0xaec32a831104ee 0xc3418982b70632 0xbcc0fb811d0572)))) (q (q (q (w 0x64c270847683ef 0xbce1ef87bc84ef 0x152430784af04ed 0xc3415a82bb0a02) (w 0x9de31d833b023a 0x127424981b5096d 0xcae00089888623 0xc64186831303ee)) (q (w 0x7de13b8731023a 0x1e9213bc42713fd 0x18fa19dcb3b09da 0x18fa1bec0ff0212) (w 0x18fa21bc08100f6 0x2592274c07f0106 0x165442245a185ca 0x2892359c54f0c3b))) (q (q (w 0xd8c1e647d18862 0x267a3fcc5510926 0x1a443f405b80b6 0x22460da85b090ff) (w 0x2892487c5931415 0x164c226491b884e 0x117448a444d8702 0x7f413249158a92)) (q (w 0x25962168adc92c7 0x1e524bbc10107a5 0x26262288457070e 0x26241c383810175) (w 0x104c3ca499987be 0xf7c4c489990582 0x26262578a768f2b 0x26a437787231179))))) (q (q (q (q (w 0x1ef437488630dea 0x262436783df0a92 0x165c4fc84ab0df6 0x1bec2c987948e47) (w 0x22f620980bc8f2b 0x1c8c4c4c93d0de5 0x266621686988e47 0x1c8c3ca49a98dde)) (q (w 0xf742b947238dfe 0x26742bc882c8ae7 0x46434c4795878e 0x45c0888986905b) (w 0xe1c05e49878bf6 0x2ec22849c38702 0x270a05dc8cb1542 0x27362288457084e))) (q (q (w 0x2ec4e684271179 0xffc22840bb9196 0x165c478841510f6 0x22f637f856f07b2) (w 0x1bcc4e6c5491131 0x158445086f5117a 0xf642a685970a92 0xf642cb80ba9143)) (q (w 0x22f649e86fa8177 0x1bfc45086f30176 0x275616d86e89143 0x1ad44f4c6cf111a) (w 0x1bfa4fec7230cf6 0x27f42a486f3117a 0x228437786f5099e 0x1ad425889e8899f)))) (q (q (q (w 0x74a4f4c7230cf6 0x215c15482290b8e 0x15bc2cb86b50d32 0x1bbc4f486fb0e52) (w 0x215e37f86f51142 0x1ba24c2c8a11309 0x2614367888d150a 0x228437784cf10ae)) (q (w 0x1bd439185970cf6 0x215e039867a899f 0x16ba331c66308a5 0x1622d7c489032e) (w 0xd24193405986c2 0x22860c88a6886c3 0x26161bb8a9d0dfd 0x188a4f4c06f05fd))) (q (q (w 0x152c25285630a6a 0x1654255856093fb 0x188c29a85668ac3 0x153c49145678a96) (w 0x1654258856a9247 0x8fe11f856893ff 0x1bf42ca86b50d32 0x15bc50886109403)) (q (w 0x134c26a8a450dfe 0x1bac43d857d0de6 0x1bfc204856f0dee 0x1bec4c2841f0832) (w 0x2562308c6fd1402 0x151413f83d704b2 0x1a64491829d0232 0x280437d8985082a))))))) (q (q (q (q (q (q (w 0x1bf430886e90a9e 0x21ee18582208c23 0x107450089850df5 0x2762308c6110dde) (w 0x18ac31449598a92 0xb6c46a86fa930b 0x1bcc37f856f0d6a 0x1bc42cb84cf12b2)) (q (w 0x1ba246ac6fd0c22 0x1c8c33d88d51512 0x235630886f10dfa 0x184437886b513a9) (w 0x184405d86f093ab 0xffc40e40bb8dfa 0x1bec266899913c6 0xf6443186f30176))) (q (q (w 0x1bc426785970dfe 0x74a05dc6fd0c22 0x1a6435a82c311ca 0x165c26789590de6) (w 0x74e37e86110de2 0x1bdc0e980670d9d 0x322033c0bb0dde 0x19c37d40c98196)) (q (w 0x2a341a882fa80cf 0x17cc206830913aa 0x1bfc37b86eb00ee 0x1c8c21184210cf6) (w 0x2ec37788d5109a 0x184437886fd00ce 0x2ec2e786ce8177 0x1bc403386990d6a)))) (q (q (q (w 0x152c03388450c22 0x18443788597099e 0x15442d040678dfa 0x32e4bd83ce8177) (w 0x74e08c855507ad 0xd4603780690b45 0xf6c267c0010ddd 0x173e2aa89b88b43)) (q (w 0x263a2f9c11902b9 0x1194379845d0916 0x7444718511032e 0x1b3c1198075039e) (w 0x1bfa245c6fb0aae 0x2892288c3ff0fc6 0x18462a683dd020e 0xf3a46ac1110ca9))) (q (q (w 0xf5a4dcc415105a 0x1a624eac54504fa 0xafc43549d98d2a 0x2ee24f80ba90d7) (w 0xbe2171c2e30b1d 0x107c1b5858b0696 0xbfc02482548697 0xdac221458f85f2)) (q (w 0x14442284a01883e 0x27be17489ee9417 0x155412b81130509 0x284e12280b4941b) (w 0x2352510c55700cd 0x130c2c648d5822e 0x6d44a982ec944b 0x13d6488829d09ea))))) (q (q (q (q (w 0x13fa4a9c3510c3d 0xce41664a27844a 0x133440440398072 0x41c09f48098586) (w 0x27c44da83d29453 0x35c01287b2936b 0x117425b4025911e 0x73c0cb8391093a)) (q (w 0x2cd417d850705a2 0x162a1c8c077038a 0xcfa2c5c7a50e4e 0x21a40974037806e) (w 0x18f60fb863c867f 0x1c9e2a982e90ed9 0x11da08ec11d0d91 0x42447d46c98596))) (q (q (w 0x223e08d88fa8edb 0x1bf247dc1190d2d 0x133c37e45a18b42 0xcf419c883c93e3) (w 0xe6420283f28673 0x2bf42d286ce867b 0x211c17e86f30a0e 0x36448c804b009a)) (q (w 0x4375813301a6 0xbf206cc4e504ce 0x14142d243f39666 0xc9c0cb86cf0f7e) (w 0x2144188849d0bda 0x15141ca85410206 0x1bdc34c811903a6 0x155421c85010dd6)))) (q (q (q (w 0x4c2081c41509ca 0x366280872901b2 0x8ac40e832514b9 0xa1c10987a48457) (w 0x141e4e5811c8623 0xdf2177c05d05dd 0x10c4308437d821a 0xa6e14d87c48bdb)) (q (w 0x1e8a308c54f1241 0xe8413b47a38232 0x15862a4856084ef 0x25f23e2c3a312ed) (w 0x1c8c2d0483d8aaa 0x137625d84dc8b43 0x261a391c2e50ff1 0x42452d47f98aa2))) (q (q (w 0x17ce14e85f2908f 0x1e823c2c4bd0f09 0x3744b947a18586 0x22b62a988ac90a3) (w 0x263a262c16f0989 0x36c37f4921838a 0x94c2dd49738d26 0x125410b89428b77)) (q (w 0x10444b5451d8a3a 0x240c3ba852e92ef 0x1f9c10087fa8eeb 0xe1c1c0897892fb) (w 0x263e29c8610930f 0x194a4e5c3711689 0x2822515c1010216 0x1b144644a2d8956)))))) (q (q (q (q (q (w 0xa344b246c5885a 0xa3608383db0062 0x13f24b2c3ef064d 0xb9c0b08367044a) (w 0x25ec20742e7822e 0xd1c1a287a486cf 0x82c1098488868f 0x13f62098004881f)) (q (w 0xd6422b842709b1 0xe5c1ff874508a2 0x277433989ad076a 0x12c43bc855d01b6) (w 0x15243af85591226 0x189435744d98dfe 0x1aba312c5370ab3 0xb643d8497b8c22))) (q (q (w 0x1524489855d0e8a 0x136434984a90ed2 0x157429b853106ba 0xd7626c86930952) (w 0x40408589e5051d 0x1a4c25887790aba 0x1d12147c35d09b2 0xd74073828f14b2)) (q (w 0x1aba147c4a90ed2 0xf7c0a083b901fa 0xd7637380cf12e6 0x1d141ec83d50ad5) (w 0x1b9c147843914b2 0xf641ea862c851f 0x1eb43a243b98872 0x1da42a4875f0772)))) (q (q (q (w 0x1894373835d051e 0xd763b98064851f 0x1b9c14783b98e8a 0xee40738558851f) (w 0xa3e373828f0a6e 0xd763a2835d0dcd 0x10e41ae83d50f75 0x10a4468428f851e)) (q (w 0x23241ab800486bb 0xf7c34a85ed0d8a 0x4144c782f28773 0x152c380856489b3) (w 0x114420a877d0ed2 0xe24198890d0ce6 0xe5c1ef828f070e 0x1c4a198c3b90e8a))) (q (q (w 0x218c1798769161a 0x1d4521875f0a92 0xd64486867307fe 0xcc400283810706) (w 0xee43a283df051e 0x13f2002c3df06ba 0x115c1608429085e 0xf5435783df000a)) (q (w 0x285c3af40058872 0x32a1acc6ff0663 0x1abc21688c90d8a 0x92c13a80e71236) (w 0x1d142a683d90dfe 0xf540028693111a 0xa3c0d0847b0872 0xf5443183588197))))) (q (q (q (q (w 0xa3c06587690872 0x1bfa065c0050d26 0x32c1ec87450dc2 0x32e0028693051e) (w 0x21121acc4230ae1 0x15c21aec7790fd6 0x20cc1ae836d0156 0x32c389854f0872)) (q (w 0x1a4c199877305b2 0xd62055c28f000a 0x3bc05543598842 0x1d143b48a5901d6) (w 0x2ae002869307b2 0x11ec25083d508d5 0x32c21c85490156 0xe5c37f80db0bde))) (q (q (w 0x1434983d90e8a 0xa3c50b86fe8157 0x163af80050d26 0x882077c3d50f79) (w 0x1524077428f910a 0x32c38980ab000a 0x39c4bd40058872 0x32e0a58a148157)) (q (w 0x2a3a077c4810f51 0x6d4456435d8b2a 0xe26000877a8707 0x1741fb43b9800a) (w 0xd7c04e8225110a 0x342dc409d8af2 0x1174110899f0616 0x275c22e809d07ab)))) (q (q (q (w 0x99c1db85490942 0x1d4c35783890a96 0xf44b643f78772 0xddc1d98a4d0886) (w 0xe5c39987731226 0xfdc1dc8753083a 0x107407a87690a02 0x1bfc1cb83b90ea6)) (q (w 0xfde442899e81eb 0x3d2210c2cd001a 0x3d61dc8753125e 0x1dcc583829508f1) (w 0x6040c1817d0496 0x118454380f30e66 0x1bfc37383970496 0x10be3fd86fe81e7))) (q (q (w 0xcdc21040f381e6 0x117441a891509ee 0x203c0c1875f13ae 0x152c252842f02f6) (w 0x3d43bc80f30ed2 0xee43a983b70dfe 0x3ce13386e70712 0x3d61dc8a570ea5)) (q (w 0xe2407a8a2f0155 0x3cc38986ff01b6 0x3d646b87688157 0xee43a986cd125e) (w 0x23f43bc80f30e26 0x2ac34980f30e26 0x1654366862e8157 0xe2407987130156))))))))) (q (q (q (q (q (q (q (q (w 0x18ea055c77300ca 0x16a079c08100f6 0x154421883d703a6 0x40431d43378742) (w 0x22cc0ed43898216 0x15c20edc2d9083a 0xed41d883990736 0x101420689548773)) (q (w 0xee01d84768843 0x19a217c93d0dfd 0x152451640678002 0x11ae2a4893488c3) (w 0x191c18484db0f7d 0x128c1c9889088f3 0x1a621c9c55308ba 0x6d403386ef03ae))) (q (q (w 0x1a6408c81d883af 0x766379849f0d6a 0x2f429b84df148d 0x127c05d833703a6) (w 0x1e9420a869908ba 0x1bcc0ec84910dfe 0x26e42c541d989ca 0xb4415f822d0462)) (q (w 0x216c4298ac70a16 0x1bdc37883e706ee 0x8c603b8a21024a 0x105434c811906c9) (w 0x1bfc3d787a50526 0x19c37784e503b2 0x104c01b41d983ae 0xfa43df80bd0996)))) (q (q (q (w 0xaf41b4836d064e 0xb9429c884b1066 0x1bdc24e81c705a2 0x1b3c22e85530dd6) (w 0xde34c84390dde 0x142405ec7bf064d 0x14dc23b433786da 0xb4415e84cb03a6)) (q (w 0xcdc17e8b350a16 0x65c2d281cd02f6 0x10e420a8699006e 0x1bac37b82310f4a) (w 0x1ae4367807708ba 0x20ca01bc6ef0de6 0x40c3df82d10a06 0x1b3c37586f7064e))) (q (q (w 0x288437786b90ade 0x75c0ec803709da 0x5a2081c43900ce 0xb4417885db0916) (w 0x50c19e83f30612 0x1a6408c842d02ba 0x36408182870526 0x1dc37586f70872)) (q (w 0xe4427686b90ade 0x154c37d86cf006e 0x1bf403386ef03b2 0x1bc201bca2103ae) (w 0xde37f80371046 0x1bfc2f3834708f1 0x7f415f82c5031e 0x7340e7883305f6))))) (q (q (q (q (w 0x1254249819705a2 0x1dc01b8501093e 0x1bdc379845d03b2 0x75c36785530dd6) (w 0x10fc052837e806f 0x1340278131039e 0x185c31382e304aa 0x186c30f85f70c9a)) (q (w 0x24cc4c6884b0686 0x1e9c2b782c300ee 0x10bc23d86eb0dee 0x75c36780370dfe) (w 0x236c141403780ce 0x19542fd8257082a 0x154c35a88470062 0xdc33d83db021a))) (q (q (w 0x1bf426786ff0de2 0x208c37f40379442 0x15f201bc037009f 0x2962058443064a) (w 0xf5c02b84f50385 0x155456d827f120a 0x36608c829d02c2 0x270c1d083fb0195)) (q (w 0x10b408c815d0cc6 0x1bfc2cc8699053a 0x13c03386ef0de2 0x40e01b872900cf) (w 0x2844149882d04fd 0x1bec37f8489032e 0xdc37a806713e2 0xc9a081c1031442)))) (q (q (q (w 0x1bdc3f188f1080a 0xb5435c80010dd6 0x1bd402786ff0206 0x1bf401b80670df6) (w 0x13c37840379442 0x67c035893e809f 0x1ba437585e10b46 0x1cfc3f64067806e)) (q (w 0x50e20c859c8207 0x20344d682d103e5 0x75e2d0804e831f 0x13c4cc896b009d) (w 0xc7c1ce810283b3 0xf043d2878b0622 0x114c20a8605077a 0x1bbc07886ff0d32))) (q (q (w 0x140437586f703b2 0xdc374804f0b32 0x22dc163812e8207 0x1bdc15f82c50c3e) (w 0xdc37480730dd6 0xbfc17e86ff0e7e 0x270c32f83e900e6 0x13c0818369071a)) (q (w 0x76607683f08207 0x26a2081c5110205 0x16640eb8a0b0002 0x19ec0278a210dfa) (w 0xeb42c041038206 0x7ce03b8b35025e 0x143c118c1ff1281 0x128c4c442558a16)))))) (q (q (q (q (q (w 0x1efa163c1030df6 0xe442d285710a0a 0x12740cb82c70d9e 0x3a41eb85410926) (w 0x139437b80e701da 0xdc374855109da 0x288437f81030df6 0x4bc281889685c7)) (q (w 0x15bc03b839103e6 0x40c37d855109ca 0x48c37942f19442 0xbc4367893d058e) (w 0x1bfc08186fb05c6 0x13a091c55109ca 0x48c33d42c793b2 0x133c0278999058e))) (q (q (w 0x22f2091ca210dfa 0xd0405e42c78206 0x64423882210996 0x19c2ea40bd8946) (w 0x4bc033c16901a6 0x1b3c03b89210262 0x39c0108541017a 0xf3c4b787f9079a)) (q (w 0x10e437586f70d6a 0x1544000856f1696 0x1e9420a82c70de6 0x1a5433d81030df6) (w 0x48c34c804f13e2 0x2f637f8a210dfa 0x25c04a84ff15f5 0xf0c49081610cbe)))) (q (q (q (w 0x40c37d80370a6e 0x71422e85511442 0x4bc1bd806681a7 0xf5c07381f30262) (w 0x10e4006802101a6 0x1bcc2a882930ade 0x19ec03b80bd058e 0x1e9420a89f10d2a)) (q (w 0x1a6402781030df6 0x288437f81230f5e 0x34c490809280cf 0x23541eb81610a6e) (w 0x1bcc2a8829300ce 0x1bec3d28415058e 0x1ebc34c89f10206 0x2f437f8a210246))) (q (q (w 0x24e3ac832680cf 0x1b3c25182210682 0xb1c379845d00ce 0x1bdc00089f10aa2) (w 0x15bc5a584390dd6 0x40c37d87a5009e 0x288437e81230dfe 0x4bc051812c80cf)) (q (w 0x17e42ff89f5046a 0x135413781a70be2 0x2b7c59d88bb0912 0x19ec3ac83270e7e) (w 0x1e9400089f10d2a 0x2d2c14a82970d32 0x19c37a87290f5e 0xdc37486eb0dee))))) (q (q (q (q (w 0x40c37d804f0872 0x1bfc2b78a210dfa 0x2f651089f080cf 0x34e0eb81070275) (w 0x10e437586f70125 0x40c37d84ed009e 0xb4411583b7050e 0x1f8a049c0bd00ce)) (q (w 0x1bac37b84d50356 0x40c37d84ed09de 0x1ba404982950fce 0x14dc01d4093806e) (w 0x75c4db80d30ff2 0x154420a86990d6a 0x18c15e8adf0996 0x1174168834705fa))) (q (q (w 0x1d641938b49109a 0x1bdc02784390002 0x2d2c4f887a50dd6 0x40c37d86fd0ade) (w 0xee0338a210126 0xec33d80770d19 0xbf426a85f10bfe 0xc9c1a38adf1676)) (q (w 0xa5c3d280010eb2 0x24c3d78b4b052a 0x1ba437586f70ade 0x1bf40278439006e) (w 0xb4408186fb1442 0x8c201dc6ff00ce 0x200c287850b1546 0x1bdc05088bb0912)))) (q (q (q (w 0xb4437d80370dd2 0x40c01d87290dea 0x215a049c06706d2 0x13c35a82fd051a) (w 0xda445d86cf06ae 0x1bbc34c80930cbe 0x120c291858d1256 0x1bd4394806705a2)) (q (w 0xdc37481030076 0xbbc1a08b0a8127 0xffc202844f064e 0x1bac37b822b0fc6) (w 0x105414980930872 0x24ac027869910e2 0xb4424185230b1a 0xec37a872900ce))) (q (q (w 0xdc37481030df6 0xa7c34f40378dfe 0x7ec31580ac8077 0x19e0ac81fa809f) (w 0x27bc31e409382a2 0x2b605587448143 0x73205ec0db1501 0x3b416987b30252)) (q (w 0x2014476829501d2 0x10a406540d38342 0xa1c0528a448197 0x852052c56f12fa) (w 0x1edc27981a50fe2 0x9445b40e9852e 0x40e48381fa81db 0x48e08d81130c79))))))) (q (q (q (q (q (q (w 0x4a622a83f508ad 0x4c626582bd1445 0x146029805104fd 0x1f9a029c1290639) (w 0x1cfc3c2413b8996 0x56608c84f482a3 0x6963f3820104c9 0x1dc20d3c7f30a3d)) (q (w 0x17c444041d78816 0x8562ca84fe83e7 0x21ca118c5970e09 0x291a146c7050a92) (w 0xb8e18582c789c2 0x125424981bd110a 0x5820dec45d1286 0x27c11382ef80ba))) (q (q (w 0xd7c2bc869b144e 0x6f44ac844b07aa 0x12842a4854b051a 0xa3646f870507b2) (w 0xa342a582310d51 0xa362a586a88463 0xf740bf42f18b2a 0x6c42d88aff076a)) (q (w 0x10242a582150442 0x188c166830b057a 0xa3445087130462 0x11742a482f111be) (w 0xf1c0b043118942 0x1074113869b0e06 0x8541108a27082a 0xc44307830b0886)))) (q (q (q (w 0xa34178870f06ee 0x237c2a4854b0812 0x117411886230e26 0x1524523428d8942) (w 0x15bc204883b05e3 0x128422e82310e26 0xefc0fd4231851a 0x1284437860d0a2e)) (q (w 0x1e5c4e9428d88ba 0x3445614311837e 0x22c05c432584be 0x11ac52587950173) (w 0xcde250845d036a 0x8c219ec9bb0f29 0xc4444243438d66 0x240417182148623))) (q (q (w 0x117431183370a96 0xb8e2a484a112b2 0x64c185800d051d 0x15242a589150c1e) (w 0xb1a147c4a108ba 0x128422e85490596 0x267427f42cb866e 0xb2c2dc86ed0616)) (q (w 0x47421c83e3051e 0x1174311833711be 0x2752147c5490942 0xcf424c822106c6) (w 0x237c19b82e3051e 0x11742a586230686 0x7ea147c2310942 0xc4411042cb89f6))))) (q (q (q (q (w 0x11742a582cb144e 0xb8e359811d0942 0xf7417188b503f5 0x1acc08e84a10d0a) (w 0xb8e4ac859711be 0xb8c09283e311bd 0x2652188c9590b2e 0xb2c110433d857a)) (q (w 0x11742a5833d0926 0x1b6403b86b3023a 0x25642cb82e30942 0x235c1e382208597) (w 0xc44165860f0616 0x152c359811d11be 0xb2e250845d0a92 0x27a171c0050ea5))) (q (q (w 0x4c2dc431186be 0xa3c1658230867b 0x2bf41468336851f 0x1252118c231051e) (w 0x14d40ee871b016e 0x2de0da84a90a96 0x150c38d83c70171 0x6d42a5828104fe)) (q (w 0x7ea05cc4a914f2 0x2dc05c8225023a 0x1e3c08e85ba816f 0x2de25481b5016e) (w 0x1c4c11888eb0e0d 0x2e605b870f0e0a 0xf64381817f0f59 0x8c438380b907be)))) (q (q (q (w 0x23ac38240b9816e 0x1c1c31687130b2e 0x2e405b870f0462 0x2e650b867c816f) (w 0x1b440bfca17006d 0x77611880b70e0e 0x133401b884f103d 0x1b4411887070156)) (q (w 0x1a6a112c70f016e 0x77433e811d06de 0x1c4a0eec2250e06 0x1c3c0ee870511d6) (w 0x18a20eec2310e0e 0x23a2112c11d048e 0x159411282530a72 0x20408e854b0b2e))) (q (q (w 0x4f407f81f7044b 0x1eb40678141138e 0x195a123c1dd016e 0x165c161898511ca) (w 0x2dc08e82470cf2 0x2b043c1424783ba 0x14dc29c881b091a 0x165c2b2856b006e)) (q (w 0x774118854b048e 0x13643514247816e 0x8c412386870b2e 0x207c01b424783ba) (w 0x1a1c16184cd0cf2 0x2dc118824707be 0xa3647381fa848f 0x2bcc0b8852f0492)))))) (q (q (q (q (q (w 0x1d5c38e8397007a 0xa32147c8930ade 0xa3c39c88990a72 0x36c2a5859708f6) (w 0x8c40ee8809023a 0x1401b824701b6 0x4741b786aa848f 0x3fc112863c851b)) (q (w 0x33c4f989c70282 0xa343a083970766 0x285c161868f07be 0x91c371875b006e) (w 0x3fe0ee80b70462 0x1024112c1830f41 0x1d3c3ad8779048f 0x2dc07f80370dc6))) (q (q (w 0x48c050428f8462 0x1b9c47586da8143 0x48e14780b70462 0x152c3e282591419) (w 0x7dc0df87d484b3 0x23ac34340a18142 0x96401880a08597 0x77414783dd021a)) (q (w 0x19d408c88548143 0x235a050c1dd0142 0x28212cc1dd023a 0x464351812302fe) (w 0x2860ee823104b2 0xddc3af84091129 0x8c40508739051e 0x41434f4123942e)))) (q (q (q (w 0x28440c80ac82ff 0x41446b4259851e 0x48c12c86870d46 0x48e0ee811d0462) (w 0x1b6c36b832d0dcd 0x28405b82310246 0x206436c40a1806e 0x1d1a091c0370e8e)) (q (w 0x48c3a941dd942e 0x3fc0508231051e 0x1afc4df80a1816e 0x14e41c140b78e0a) (w 0xe0430940ff8a6a 0xb6a04fc09f0616 0x27a091c0a10022 0x4a04fc5930622))) (q (q (w 0xda12cc4130822 0xe0412c40b98172 0x2e41e582c108a2 0x21cc29a899f013e) (w 0x164c11881230e0e 0x342a580a1094a 0x2a436b40b9838a 0xf640ca86db0cf2)) (q (w 0x8c401b89b311c2 0x2a605080b90b26 0x1b442f183230241 0x3c05080b90152) (w 0x17404f400f801a 0x1adc11f811e813f 0x2a605b80a10b26 0x281432081110d35))))) (q (q (q (q (w 0x3c0548a090a6a 0x2a605b80a1094a 0xfdc1e583810581 0x16c02e82b70202) (w 0x178c1ef89c50a6a 0x12942a586b70152 0x2dc00780a10b26 0x2a640a865080b7)) (q (w 0x2e6351889b0d2d 0x43c4e8889b0c71 0x65c0df80a90172 0xf6429a808b0e2e) (w 0x26cc4708873013e 0x8c4007805b006e 0x3e05b80a1094a 0x3c2a5867f05b5))) (q (q (w 0x115a007c0b70142 0x7ea02dc12907da 0x7e35b8381003e 0x7c35b84590a41) (w 0x285c36883230486 0x3c1188707006e 0x2dc05084a50b26 0x7c4fc867c803f)) (q (w 0x28425280b7001e 0x165422c89fc801f 0x1adc00fc00f0142 0x196c07f856a8117) (w 0x27e05084a50116 0x12942a58029003d 0x2f433a401f8142 0x3c2b583dd1246)))) (q (q (q (w 0x14e4252808b006e 0x1a4a007c01f0142 0x1d7c3738a171156 0xdc118801f001e) (w 0x272404f80a1094a 0x3e05085950142 0x7e1ec85970c59 0x129427c89d709c5)) (q (w 0x27443d85b88053 0x152422e89d71142 0x2cfa045c4a90a96 0xebc007409f9062) (w 0x22c43e87388143 0x2b420484390d3e 0x22e05680a10a02 0x1654121802903f5))) (q (q (w 0x3c04583af0e82 0xa62548507015a 0x22e34189f90e6d 0x141c34285970efd) (w 0x1d2c03240a98952 0x12a405489f9016f 0xa625480290116 0x2a620884130679)) (q (w 0x9cc138804b0989 0x124420b40b98496 0xb2c34740ff8436 0x1a1434989ab11be) (w 0x1a4a087c029003e 0xa400f86850596 0x89c0b041118d1e 0x289c33a83c7078a)))))))) (q (q (q (q (q (q (w 0x16e41858221042a 0x117435489d71142 0x12a42a581110a92 0xa4087801f0d0a) (w 0x90c33b87dc821f 0x26aa087c10f0b2a 0x446014810f07ba 0x159c08880ff0441)) (q (w 0x14dc39188df0a96 0x43c2b9853507ba 0x4f207fc0290952 0x7c17089e51456) (w 0x15cc29a8ae701fe 0x12a4014810f07ba 0xa608386a0803f 0x1aaa07fc10b0c79))) (q (q (w 0x4741b782c30fde 0x237c35180371356 0x1a5c4d5811d06de 0x43e4d5811d06de) (w 0x239451580810ccd 0x2b4c067813d0282 0x1d3c37882c30496 0x26ac08787470db2)) (q (w 0x43e00f800f11be 0x1a3c465892500b5 0xdc34388d31032 0x19e4342859710c6) (w 0x1a1202dc01f021e 0x16e02d83dd07b2 0x43e2ca823f0d41 0x206437841118d7e)))) (q (q (q (w 0x7c36c81110e9e 0xf5404e86a08223 0x1174250861d037a 0x152c08887470a92) (w 0x16c00f800f04ce 0x47e40c80368223 0x165c32188e30cb9 0x1a5c1618501023a)) (q (w 0x1eb4067814100c6 0xdc40d811f0dae 0x48600f811100b6 0x18c2b4822915e9) (w 0x2a9c06781410d56 0x238408e868f0dc6 0x48401b801f0b2e 0x8fc33a41218222))) (q (q (w 0x48e1ef86770b2e 0x48c33c811f0d1d 0x7c088812107be 0x554064814c8243) (w 0xc2c18783390152 0x5400680e50b72 0x117425081bd0c9e 0x152c1ef86870a92)) (q (w 0x5600f800f04ce 0x5c45268af30771 0x2a64ef89fb0a8e 0x3962b780c9807a) (w 0xdc1cb820d0eae 0x140400a88630e72 0x165c02d800f08f6 0x1d6a00ac1210222))))) (q (q (q (q (w 0x256202dc6871366 0x48400a805b0b2e 0x17ea00ac2e30222 0x4042fd405b81fe) (w 0x47c34b405b80b6 0x1c7c01b40ff8d56 0x3fc083813d019e 0xf744d5801f001e)) (q (w 0x446083894481ff 0x41c01889c100b5 0xddc08e84090d46 0x237c00a80ff0eb6) (w 0xc202dc3dd1356 0x3cc48640ff820e 0x1f9408081d10282 0x26ac55380cf027a))) (q (q (w 0xf7446f875f0306 0x7c02d86e7006e 0x1a7a08ec0ad00b7 0x275c30e83d5013a) (w 0x152c2a4845d0942 0x5402d843904ce 0x1a7a04ec00f003e 0x4862ca811f847e)) (q (w 0x1ce440c81238e82 0x1af436b8037013a 0x5202dc05b003e 0x16e08e805b0142) (w 0x16c34788eb0029 0xbc204ec05b0d26 0x7c1bb850b0996 0x275c27284a108ba)))) (q (q (q (w 0x54347809d0d0e 0x11644eb409d80b6 0x5402d809d0cee 0x1a1c1238692813b) (w 0x7c01b8679013a 0xc9a00ac01500b6 0xd3c193401f8aea 0x276269899080b7)) (q (w 0x8fa050c1630d81 0x146c3af411d8b2a 0x53605e80368253 0xdc00a8789001d) (w 0x5635e8120801f 0x1ce2090c0db12e1 0x16e20aac6a3085a 0x152425941959142))) (q (q (w 0x6f6007856b0aca 0x19720dfc54d113d 0x190c37182290b8e 0x1b74358811d0ad2) (w 0x37a10ac697001e 0x165c10a42218702 0x89e21380de842b 0xbfa118c6b10239)) (q (w 0x233c06f425990d2 0x8c61188696851f 0x1b5c1ee814d0cf1 0x1b6400786dd125e) (w 0x1b9c11886e3042a 0x85405e86d8829b 0xebc36842c1806e 0x1a5c08381050dae)))))) (q (q (q (q (q (w 0x53410a86d90062 0x4f40678a648597 0x85436c82cb135e 0xb861608679029a) (w 0xf4c178c3950761 0x102417086d70a9a 0x3840fb8055019e 0xb2c4d7813f027a)) (q (w 0x1b641608679029a 0x1a5c11886e3042a 0x41c09e40558dce 0x7de1228a1c829b) (w 0x4ba10ac789006d 0x1b5a118c06f01ae 0x253428742c18002 0x208c37342cb89de))) (q (q (w 0xc2e215844c85c3 0x26344d389db0315 0xf3c02f83c88317 0x17e08685cf0182) (w 0x16644b58aa10441 0x13bc4a4850e8183 0x93449e83248443 0x231a187c56f1062)) (q (w 0xadc1e743118402 0x64009801d0fbe 0xecc29688668647 0xcde11981d0865b) (w 0x2b7c3df847f013d 0x1d0219cc56f099a 0x139c401433d85b6 0x14bc2ee845b0b4e)))) (q (q (q (w 0x80c06e83a9031a 0x1c7c3fd8581127a 0x25f42b7824b03f6 0x2b438181c5006e) (w 0xce21a1c73d0d7a 0x166408f43578f4e 0x47e35e83430e82 0x15bc2c6805b050d)) (q (w 0x1ac1d686ba80b7 0x1cf417e82f900e2 0x1cfc08f86d70e2a 0xdc4be81ab068e) (w 0x1c5439e8297052a 0x103402d80ad0e06 0x1c5439e8439080a 0x1cfc17e405b815a))) (q (q (w 0x22dc097411f868e 0x15bc02d85808687 0x171407c405b815a 0x374324826481f3) (w 0xd964b288f086bf 0x39c1b288d70e75 0x1af439e84390ec6 0x36c35c805b0e2a)) (q (w 0xd9439d437f815a 0x10e41bf86d70726 0x1ae402d87150e7a 0x2b406d88090e72) (w 0xb1403486ba86cb 0x1cfc17c822105fa 0x15bc0d28365068e 0x36c05687150e7a))))) (q (q (q (q (w 0x65c3c8847286cb 0x132c28782fd0a6a 0x24840e782bd02f6 0x238c19b873506f6) (w 0x14042ab823300ea 0x2bbc17e4337838a 0x38c020437f839e 0xdf43d5863e8083)) (q (w 0x11dc29c876d0082 0xaf4136404188ba 0x18c03582b10082 0x140c39d845d06fe) (w 0x1c5439e84e509ce 0x1060c0817b0996 0x1ac17b82b104d9 0x10dc315893084db))) (q (q (w 0xa0413f825706fa 0xda413681cf032e 0x1043d7850f0526 0x1c5435e873d0302) (w 0x16d2020c33b0d72 0x9b4110850f09ce 0x72c0e8804700e2 0x27a038c56f08ce)) (q (w 0x1c402087bf0a1a 0x15bc41882670676 0xce439c83370cca 0x10639e87150d72) (w 0x15bc3df8adf013d 0x1a7c0828904813f 0x14143d2841503f6 0x1af439e8949013e)))) (q (q (w 0x27e2b786b90e2a 0x1cec25a848f118d 0x14c429d855302f6 0x27c19d804100e2) (w 0xce441886830e72 0x1c5439e855706ca 0x1ae4280805b04ce 0xdc05681c50ade)) (w 0x83 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991319),(2,16711950460),(3,140749770662050),(5,1805979735667294212),(7,2040039),(9,119860593524869),(10,136905372647510),(12,119860593524871),(14,119860593524883),(15,304565289740626086699383488578),(18,247727118711201797),(19,1035947774888738918),(20,1008924524299870304),(24,118757524684933),(26,26391030841361),(27,52),(28,1613965),(29,117660563292246),(30,7584014415),(32,8301998670017592999977),(34,3173137247392655155220),(39,729670560540360840),(40,104465886683271),(41,77379554463061319026835619),(42,16711483432),(44,15436669071),(45,123709420912726),(47,69521425955105633880834201),(48,59847953106111429574983815),(50,11342266455),(51,7010492418570774036625),(69,9187523501475093987352),(72,74357793388417197140197542),(73,7010492418570505560205),(78,1002769214922476091128368848962),(80,9445759841436422119449),(82,2535563673064706822519151753879605),(83,1044962114592628775),(84,20771662150585075644532651000106229766),(85,1015895),(86,1753212),(87,68007944116079295816859781),(88,515036255277526834930159779856),(91,123156644495447),(92,3173119234095066578965),(93,1085494519158989007),(94,68725986730009),(96,72846082666534655260688424),(98,118757524660360),(99,9150301217023463555192),(100,170161456479579711031014486143908505362438),(101,1126023616599310495),(105,32040334546334672830668825),(108,8486502191233452204185),(111,981897982156013608),(114,20771479608898642779521355672004763654),(116,56628540227631),(118,119988322814696793961603095),(119,3800452665382661316630),(121,689131017068421244),(122,824247802317996134),(123,74357830281905344559308966),(124,14757782581731278340102),(127,972895727683575941),(129,140749770604694),(135,1121528813400113248),(136,7969961827575153287321),(138,614085362469514625425756831864),(142,136905372221599),(143,8389255176),(144,47832312782870),(145,1121513965831979094),(148,125352647499801),(152,1044961014946766885),(157,1941629),(161,2535581007852144979669328259924014),(166,972895727683575956),(167,6493952053811352813704),(168,309518863839930868903740555308),(170,1026944425064693846),(171,62127776047141),(172,8191322752060614844575),(179,1117016417478754424),(181,67627347927078),(182,10847144907794660253702),(183,548888),(184,218259904036963),(188,8191322743263112454289),(191,963870935840120918),(194,68725651185700),(195,9150598490336890331256),(196,968361341327933576),(197,1393940871415229774984755708190020746743185433),(198,10773348923201055662084),(199,74357129229024811320737812),(201,11275640964),(202,73753330478608783041462441),(204,30240126918697),(205,32040297805993102333558828),(210,68723033874452),(211,77380144848943668265959486),(212,727941992360327176379422801926),(213,309517049787010571166598676524),(214,122105677245192745599516722),(222,9445854497302543794344),(223,9187491979034535583942),(224,819750800968704134),(225,1035923583082487942),(227,968374537145335967),(228,9150598493085333971064),(233,8191322758108935544991),(234,277331515939669825596911108140),(235,309518561313305554164122075180),(236,30238247649287),(237,100612226949207),(238,8412724156708201766937),(245,161085299392611),(248,7181353014),(249,3910993502292410744876),(250,1806001728584532012),(251,1085481873164083336),(252,1121531562515169449),(253,1425570),(262,47834259185671),(264,1035923583082487951),(266,450585),(268,12819243173),(269,131957436039345),(272,67077793251375),(273,16644292695),(274,55531511652393),(275,68010305569566948811145256),(277,8389238854),(279,16107004001),(280,29138736037893),(287,140753662918815),(291,563005485268508713),(297,12819292322),(298,279807698249605407915045617680),(300,756683907604709401),(301,123155503644693),(305,29139474219027),(308,122058072907926),(309,131951596797973),(315,9076811514592278274183),(316,10939588632),(319,104465886920854),(323,8389378110),(324,64986330592854370226831414),(326,8855477610603995144304),(327,633898146196763218805274247208),(333,100617059377302),(335,12819120287),(336,9445818456959310561485),(337,1472713363241877508),(341,80273342496835),(342,123314603001751481291939888),(344,3911083585281550499844),(346,887298196832829572),(347,896305396087570564),(348,950348591616016516),(349,124804368744580),(352,117659019452456),(355,73753330478608783041462440),(356,1026904284635504661),(357,62128715857967),(358,13691822212),(359,15302434948),(361,2150098843603716500108249126813702),(365,132506252140706),(368,11275083816),(369,16711123040),(371,4868347824397788202099940827185287),(373,1099005867796832419),(374,126457663250566),(375,8191250689517163757703),(376,14160723988),(377,9445854496202025263257),(386,7181492294),(387,29139809861657),(388,15053020595190753755202),(389,75264524615085071064031439),(390,923326993851793540),(391,309519164410985141246384873478),(392,508963385963290661),(393,932334193106534532),(395,262474118076930293647676858374),(396,986377388634980484),(397,18777576767988830499785230709481226286),(398,119860593524899),(400,8389271629),(401,549711271869839666371032793241),(402,247607957088679772347728863238),(403,262472306053458114634320543810),(404,307042076661112988413951754284),(405,981902380337037433),(406,306273914135453716),(407,9003056068993060839629),(408,1026888888318500889),(409,463918594938707993),(410,9445746394416664862917),(411,9076829475107804356625),(412,4612194983466175660098),(413,68727060684848),(414,8301998704105742008406),(415,756683903913345044),(417,119988322814681399993368580),(419,8389271631),(421,67076719501380),(422,4058707082415199346758),(424,1787965337627672585),(425,1842030525603495980),(426,131956429430928),(427,563012082942648386),(428,3911137633424411607046),(430,1121530463808577705),(431,434181),(432,262472306053458114634186285122),(434,8301998665617734279193),(435,5050889511737605900083867646828748),(439,8523409190178344132761),(442,508967237811183693),(446,824242854582845526),(447,609138438938087785239549386760),(452,968358042658701436),(455,2150098843603716468584700197396484),(463,30831076779902308186267652),(466,26391030841351),(471,68725987008567),(476,477432143270805510),(477,74357461319966529617059902),(487,999917878962077846),(488,56631627259945),(503,6376087572),(508,74959046177398833338679416),(513,1010196854899879905402200621122),(519,56629546967087),(525,127006345191574),(528,2535578531065335141704109979615248),(538,8560329682331609342039),(556,132507192058018),(560,1121528813736173783),(563,3959857188),(565,1121522215793647785),(566,53330877685777),(569,1062977070777794724),(572,8275532637153536987395295413813292),(587,56631359103058),(589,25994340200031293565616132),(604,14647106643980540108804),(609,56631426015279),(611,1787965339506745350),(612,56630687752217),(622,37480722248663321169739820),(628,7895967656007152246870),(629,508963388110798895),(652,391835709247488007),(654,40878649520431437027892218338399928488),(675,224307217989731),(687,75263639013719353637257352),(688,1121531563320582360),(692,140749300842655),(693,140754200363224),(694,138001528004711),(696,3911115110478472429574),(701,1842008533156143110),(706,53332152868889),(711,12027736550504988786756),(718,309519165997544756919495245870),(719,463901000940683289),(721,1787965337157812228),(722,26391030841369),(723,1751958533056086060),(724,1823994134176776196),(725,3318039),(726,1842008532686258180),(727,55312968442354950076031046),(731,97314363203601),(734,56630687973455),(735,3186967),(736,67077793103919),(737,3252503),(739,62129319575569),(740,122056462246035),(743,8191327264458147291289),(748,3318049),(751,3219749),(752,3252517),(753,1121528813467279513),(757,3252519),(760,1769972931565568044),(761,999917327058460826),(762,1783483730447679532),(764,1819512527466643500),(768,3285297),(771,14499618272979467206722),(772,14794766178158820032578),(773,3187007),(776,1121496924475875478),(779,3252551),(780,62129789829217),(781,14942340130748496445506),(782,136905708413157),(784,216060880781411),(788,140749770719394),(789,11879596177),(791,140753663090850),(793,3318111),(794,80273342496875),(795,6174449684),(796,1026900988382969956),(797,80273342496892),(798,131951194325124),(799,963850593599782998),(800,819735405523927094),(801,140748361293969),(802,11879653538),(805,1035908187637710950),(808,684627416702812184),(809,1008886589873487968),(822,67077122302031),(823,131951059804241),(832,55529901039657),(842,1013428126947205273),(846,86871217586308),(852,1153058410315161769),(857,136905372770487),(860,8389533773),(861,262463237560086321246666539012),(866,9445746394417134674079),(867,262463237560086321248075939846),(868,73753182891143743805882501),(874,1117012568181407864),(880,391843407708102681),(892,68727060832350),(902,68727060832343),(911,3691421716),(914,824241202765029470),(915,8560329705974398378119),(918,140748831080607),(920,1116972980930379896),(922,62129655119889),(927,8389255239),(934,8389361755),(945,29139809804310),(954,2474706541639984282934696663859250),(958,56631157776466),(960,68726725287956),(962,33854018585804027250196524),(963,3557179417),(964,3691421721),(966,131401304367238),(969,68010010345071434842292356),(972,34088551882774),(973,6174728212),(974,84122774044758),(975,60480052191239),(976,6778748964),(977,118209782366367),(978,8389509214),(979,8389435469),(983,8389509182),(985,30240126828564),(986,30240126607365),(988,262470492037476332793191841836),(990,1153058410180837559),(992,55528894382121),(993,62129319952446),(995,8412399913481976782872),(996,62129655570512),(997,563012082741321825),(998,83569394032664),(999,1153022121666142361),(1000,9076784491345179041942),(1001,9445818460808137744546),(1002,116010759012502),(1003,6308741171),(1004,1013432526134640680),(1005,89071113330823),(1007,118207768879236),(1008,118208439959606),(1009,1024092),(1011,1024108),(1012,118757524570245),(1014,2271904730338006202848682145497134),(1018,6174449683),(1019,936832844864536709),(1021,3691421732),(1022,15905824860),(1023,3959857172),(1024,62127104794641),(1025,7382458423),(1026,34088551882790),(1027,454917442998018089),(1029,463926291520200745),(1032,105015642619928),(1033,968374535400382488),(1035,62129319895062),(1036,563012082606710825),(1038,8389492828),(1040,77379554463060768196911254),(1041,1024097),(1042,10201341976),(1043,113260906021007),(1044,6308945990),(1045,68727060832288),(1047,436896997308817433),(1048,68727664943149),(1049,43985163067417),(1051,508960090515251217),(1052,6778748948),(1054,7932955736241568268447),(1055,563005485268508697),(1056,50581091942420),(1057,8389607521),(1059,972895729294188679),(1060,117658348167263),(1064,5503361029),(1065,62128917086216),(1068,508960088904769543),(1070,29140413947945),(1071,7584096323),(1072,68726725246996),(1074,8389402692),(1076,92368640614409),(1077,6510231629),(1078,22542136057876),(1079,8892375605650314944687),(1080,67077793439838),(1082,50583373783065),(1083,563003285574164505),(1084,8523220012051395698710),(1086,68727060865116),(1087,30238717452295),(1089,55529028624425),(1090,117661570228358),(1091,30240126844950),(1092,62128917299232),(1093,8191210145025285537832),(1094,463918594066292761),(1095,1040449723704950919),(1097,68725651185684),(1100,136905574064343),(1102,7748434239112925577363),(1105,32040039493017731109896198),(1106,62129319895078),(1107,9187514495383337353363),(1108,999919526551478422),(1111,33551491928950896100589612),(1112,238718270792957957),(1115,14647012062339038109700),(1116,6510305342),(1117,495452588557656105),(1119,62129320009766),(1120,16106971203),(1121,74962293160183062567575672),(1122,14027366532),(1124,9445746394417134698655),(1125,9445818456959042117839),(1126,1153045214162190541),(1129,1153045214363582679),(1131,127005875257494),(1132,8523251546599468048471),(1134,124807321936022),(1137,62126970511368),(1141,68727060865121),(1142,463901001746030614),(1143,3800421122591875735577),(1144,68727060881502),(1145,1117016417613045880),(1146,8892371100950437871782),(1147,5030641768988784073043443722821649),(1148,14905446627756126617644),(1149,968374536474124328),(1151,100616455315609),(1153,7181320242),(1154,999899734335545494),(1156,62129319952471),(1157,8855121781692070961176),(1158,1080943083728019497),(1159,1121528813736173784),(1160,100616455315606),(1161,15301836869),(1163,508963389050380329),(1164,25994340335139282386731012),(1166,109408789782566),(1167,3556933651),(1171,508966138433347621),(1172,6510305312),(1174,26391030824985),(1175,62129319977047),(1179,62128917159968),(1180,7584178256),(1181,107),(1182,8389533797),(1187,8389361723),(1188,8187682863),(1189,548917),(1191,7248584796),(1192,13355319304),(1193,262470492037476332790977019913),(1195,548905),(1197,7181492262),(1198,56631425687559),(1199,876636),(1200,56631426277455),(1201,29140346839060),(1202,262472306053440095837630251028),(1203,876638),(1204,6308716599),(1205,1085491220154384592),(1206,15053020599040051101762),(1209,10201563157),(1210,108312969494662),(1211,1085491220154376400),(1212,1026940575633997924),(1214,68723168157741),(1215,972895723387936791),(1216,62128917176382),(1217,7382483003),(1218,140749770604689),(1219,8892357587952733921380),(1221,14160724036),(1222,8389435483),(1224,14942340134597927993410),(1225,14610298741271156064322),(1227,563012082606932016),(1229,100062068449334),(1232,53331616104480),(1233,144296838723706290810476723457673614475268),(1234,1107986125593895081),(1240,972895729294188692),(1242,74357424381469331744276617),(1243,9076811512392851906713),(1245,131404995559591),(1246,118757524643973),(1247,136905372393634),(1253,6510190624),(1254,136904567431383),(1255,6913007695),(1258,74357129229051205103542439),(1263,67),(1264,126457864577158),(1265,1121520017173348568),(1267,9445818456959444811921),(1268,43985028718597),(1269,9076870068535266394247),(1270,7932924193449842884740),(1273,1121520012542263444),(1275,14352044305544840069164),(1276,136904768757913),(1277,549493036112338997),(1279,136905372663977),(1280,6510313551),(1281,8191327264457945718919),(1283,74357461301979076927676551),(1286,118209782268051),(1287,67074706038837),(1288,68727060881470),(1289,1085481869137510536),(1291,55528894308377),(1292,15435964483),(1293,140753663148201),(1295,1085480221950484616),(1298,549499634591744047),(1300,972895727683575944),(1307,1013422626436186257),(1309,454892702778163205),(1311,972861642219069575),(1312,71939646596776409689276550),(1314,262470492037476332793527459884),(1318,1842008535035191302),(1320,508963388580618281),(1324,6912925718),(1328,68726859505751),(1331,972870438513442949),(1333,67076786708530),(1338,62129320009815),(1347,463901001544704022),(1357,423386197419933721),(1360,1153054010859307213),(1361,62127776063527),(1362,2515298598550835422096582739853378),(1363,55528894308372),(1364,999917878961578119),(1367,3959857177),(1372,1116976830227726456),(1373,252559716987521837668862312452),(1378,262460819745340580137078677510),(1379,62129789739056),(1380,1008926177124515936),(1383,56628540252207),(1384,999917878961954963),(1387,9445746396616157954201),(1388,8191327264454321799303),(1389,968389931113570457),(1400,391847256133115929),(1401,14610384314611744227394),(1404,30240126869509),(1410,9076766458802244731033),(1411,463904850171043881),(1412,68725651185689),(1416,212945636025596112050640175108),(1417,29138736037896),(1418,7969961789088018178158),(1419,1153058409375604951),(1420,6912958551),(1423,144296838723706290810587421937615168020501),(1427,53331481591816),(1428,4563836953),(1429,32040076255883895471611920),(1431,283753167957860360),(1434,43985028849689),(1435,68726725271643),(1436,15089828501747556081668),(1437,62128782958640),(1440,62129789599789),(1444,6375989316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af40fd817f0535 0x1b5c01b83650d06 0x992020c05b0082 0x10419e407182fa) (w 0xe3a020c6bd00b6 0x27e12582750332 0x22c20bfc29505a5 0xa5404f41cb81ae)) (q (w 0x1cf40c0817d100a 0x3c39d81a10e2a 0x48e35e8122813f 0x27c007859f0e75) (w 0x9b60208736813f 0x1ce449e862f0e81 0x1d0c2cb82f30a92 0x1cdc3a286bd04da))) (q (q (w 0x8a42e3866484eb 0xa0635e8629130a 0xb4e2cb800f0e76 0x8a411e80350cc9) (w 0x163414982a903f6 0x139c35e86d70342 0x12bc3c4808a806b 0x24f439c8035006e)) (q (w 0x1cec21c87450ade 0xb4c3818597001e 0x5644ea40358e86 0x4642aa89110f46) (w 0x1694349408b885a 0x8f605689b702b3 0x1b9c11e8adb02b1 0x1abc38985550116)))) (q (q (q (w 0x81c10580ad0ea6 0x254a045c293052e 0xbe4202839b06da 0x5661da83b305f6) (w 0x81e1e9844b07ad 0x82e07180e10619 0x50a11ec40904d9 0x39c47641438442)) (q (w 0xb4e44186d684db 0x178c01ac0350e81 0x1c0c39c803705a6 0xb4e3a1843904ea) (w 0xbce09f8063039d 0xb4c1ef890f0069 0x1f2c39c40358e86 0x3c39d86a905a7))) (q (q (w 0xa0c12b84e885ef 0x1d1417b82a50272 0xd743a080350e6e 0x157c53342a58e86) (w 0x20c13d827d0c8a 0x9ec4d281fa84f7 0x1d0c35e82a506fa 0x22fc4df874084f7)) (q (w 0x1cec35e8285032e 0x152439c8539001e 0x156c533427d8e86 0x9ec13e837d000e) (w 0xdf213dc7430d7a 0x9f613d827d01c6 0x9ec09a829b03f5 0x11ac169427b8d7a))))) (q (q (q (q (w 0xd743a0874504f6 0x1cdc007873b04fa 0x284213dc743006a 0x106420f827d948a) (w 0x23c426a84d30537 0x18743a083770f92 0xd439b87150e7a 0x3c39d827b0e06)) (q (w 0x12c43e9427b8e86 0x1af43e587410b2a 0x1cec39c80350e6e 0x1d1413d8743001e) (w 0x165401d8a1a84f7 0xa6a01dc7430d7a 0xc7c28588f109aa 0x1ce41bb84af032a))) (q (q (w 0x14c438a873d127a 0x1d142a787030a76 0x1d0427380350e6e 0x9ec007873b0076) (w 0x48c3a1403b8e86 0x1e9404e881c8247 0xa54204885d0bf2 0x1d142738b07159e)) (q (w 0x1cdc38a873d0496 0xec36b8123006a 0x2763a1800f0e76 0x9fc482821102c1) (w 0x21240cac29d020a 0x3c39d88f1082a 0x1cdc09187430076 0xda01ac745006a)))) (q (q (q (w 0xd601a8703013a 0xee10782131009 0xe7a04ec22d09d5 0x3c454d882f01de) (w 0x16b206bc0d7083a 0xec2c640ef8092 0x83e02a86e48247 0x25aa108c8f10dcd)) (q (w 0x1b94160842b0702 0xe1c113421380aa 0xf6c56b84511196 0x2fc19f42278b32) (w 0xc242b8852f0af6 0xafc16e847d0562 0xfa417f82fd058a 0xe1c1c680df10d2))) (q (q (w 0x2fe36986df06d2 0x84c05f87d912d5 0x1e9427882270cf2 0x1b8c16086e70ade) (w 0x2fe02a86e50422 0x2fc108c2e10db1 0x1ee40d5874c817f 0x13bc2768aaf04f7)) (q (w 0x36c3d286b9034a 0x1b4c36f80370dce 0x135413d429b8cf2 0xa6c37142a58fce) (w 0x43ec86d68537 0x13944a884928563 0xda41c688690f4a 0x154422e859908a6)))))) (q (q (q (q (q (w 0x1b6400086d70562 0x127c37386791046 0x1b7400786e50536 0x89c36b429b817e) (w 0x1b7400786e50002 0x846108829b017e 0x1be436c836f0d2d 0x1b8c160829b0d62)) (q (w 0x1b7400786e50422 0x1b9a05fc6e7017e 0x2c2108c4cb0fce 0xbe417d837b00c6) (w 0x147410b821f0dc6 0xb4424a89eb0382 0x36c19640b18926 0xdc56883db0cf2))) (q (q (w 0xfc4ba88c50162 0x11c415e803902f6 0x2fc20a821108de 0x11744f582e10db2) (w 0xf6c2e740398aa2 0x2c606d8264807f 0x1f9c058813102b1 0x1b4c36f86e30d72)) (q (w 0xb6c098c67901b6 0x2fc20a86b1007e 0x124c16882e10db2 0x1b9c29b855108ba) (w 0x222a01cc039006e 0x87410f888701ce 0xdc01c86d10382 0x10544f58495032e)))) (q (q (q (w 0xe62a8845d017e 0xe6409883490849 0x26dc06589fb0182 0x17c434b81710c62) (w 0x200c4be82970bea 0x105422f86df0da2 0x154423d83b7017e 0x14dc29982e10db2)) (q (w 0x13943d7856f006e 0x20f201fc6e70072 0xfc34b81d31376 0x2fc20a87af0526) (w 0x14e429b803909ca 0x1454163403f8dce 0xf6c2278451065e 0x4c435c83608183))) (q (q (w 0xfbc36986df0dc6 0x116405f867901b6 0x2fc20a86b10182 0xb8436c845d076e) (w 0xdc373803f0072 0x1ec08581388073 0x1ac40dd81fa807f 0x23ec34b829d04fe)) (q (w 0x1b4412882a48183 0x2fc3d7834f0182 0x1b8c35c856f0b82 0x1b7c3698039093e) (w 0x188453586068197 0x9cc025816d0bd2 0x17041a780cb04e2 0x1b7c35c856f0f5e))))) (q (q (q (q (w 0x11ec05f845f0da6 0x1b4401c849f0dc6 0x36c05c40cb8182 0x32e06586e68263) (w 0x7620acc4c70e3d 0x26dc0ac867901b6 0x17d40b889fb072a 0x1b4c36f86e712fa)) (q (w 0x161c34b80370da2 0xa5414b80bf0aa2 0x117c06086d10196 0x18542c7416d88f6) (w 0x7fc55285f1057e 0x107c30c8ac70b3a 0x5b436c83770832 0x32c2c48297052a))) (q (q (w 0x127c37180c10da2 0x1b4c36f847b0072 0xe61db80bf08be 0x8c05182dd00f1) (w 0xed442982f90256 0x101c15f89cb0b66 0x16740ff8aa50be2 0x106420f8619158e)) (q (w 0x139c36986df06ee 0x7fc2f840798dba 0xdcc318850f0a16 0x113a060c327084a) (w 0x1b7c06040cb87b6 0x30627383b70da6 0x32c33c80db006d 0x2fc1f7841506d2)))) (q (q (q (w 0x7fc13d84dc8197 0xc04065850f0a16 0x139c36986df0182 0x117c05f80790db2) (w 0x30a03cc0390dba 0x9bc01b8147098e 0x17d456285a30b9a 0x7fc023858d03ea)) (q (w 0x14ac29185290a16 0x2cec24482fd058a 0xd245a4896106da 0x1b4c36f80790606) (w 0xe436e84e7017e 0x6fc13b82ec808f 0x260a03cc54d07b2 0x19e2060c6dd09ce))) (q (q (w 0x1a5c01b80d90f0e 0x30414a828b0da2 0x2a8c0b540c1882a 0x139c1bb80c38442) (w 0x139c06140d98dba 0xdcc06583268187 0x1b4c36f80c3068a 0x36436c86dd076e)) (q (w 0x2fc01c80c1008e 0xafc1b882f88073 0xd2415f8326808f 0x21a41f482fd05fe) (w 0xda41c3838d01be 0x1b7c33c821312d6 0xedc05f84150da6 0x30621c80390dc6))))))) (q (q (q (q (q (q (w 0x105406083db08a1 0x208c36c8599017e 0xe601c86e30dce 0x2fe4a4820502d5) (w 0xe610780390581 0x1e6007831500f1 0x15541d1811307ad 0x201402587988183)) (q (w 0xffc3f186e68097 0x37415140398072 0x214c2c7839b0092 0xafc4358047076a) (w 0x131c1dc40cb86ee 0x1b6c49e86e681b3 0x232c14741138072 0x1cfc1a382f88257))) (q (q (w 0x1664469812a828f 0xb8436c81130dc6 0x16643ec8aa08257 0xb8436c81130dc6) (w 0x279c1b4825882d7 0x84c06f842712ee 0x166401c86db0586 0xf6c33c81130dc6)) (q (w 0x5ac17086d90256 0x36c1a0818a8227 0x1b9c06f84d708c6 0x10444a787a1076a) (w 0x19e40b5811307fe 0x1b4c36f812b07b6 0x1b6401c86db0586 0xb04372403985c2)))) (q (q (q (w 0x9a01cc03900aa 0x48a013c6d5001e 0x14c419b4055852e 0x37e0e2855711ee) (w 0xd1c27884230699 0xbe401180ee8227 0x25f447c402385fe 0x438140ef852e)) (q (w 0x1cdc13a805a8247 0x4ae0f4803880b7 0x5ae0858b15027d 0x1c3a0b6c2790d85) (w 0x62e09c810d06ee 0x6ee018807f0c79 0x6fe1ee854d03f1 0x706080810b0e61))) (q (q (w 0xe20f4c2c308d9 0x8cc2e341f583f2 0x1cd4266874683f3 0xe20ffc233066e) (w 0x2a1c01c407f80fe 0x18a434d42058496 0x494007816d0ad2 0x19842e3870e841f)) (q (w 0x1c2434d8643023a 0x846092800f02da 0x26fc2a780070379 0x5b410782290422) (w 0x1e1ef8125001e 0x18a43a785b70ccd 0x1d2438289bf130a 0x494007816d000e))))) (q (q (q (q (w 0x1c3c11f869a800f 0x26fc3be8764841f 0x5b4386841d041e 0x1c1cb8125001e) (w 0x1c3424b8764800f 0x1c2ca8397001e 0x10540ca86a0841f 0x3c3a4890900ca)) (q (w 0x165c2ca874f0e96 0x1c2cb820f0e0a 0x1a8a032c3af000f 0x5b439686ab127a) (w 0x178c2cb8125001e 0x19405b89f9095e 0x474528874e816f 0x3c0b687490d42))) (q (q (w 0x2dc01c8065024a 0x39c1794065800e 0xdc1ef81a1040a 0x3243b241958072) (w 0x12cc22f81950ec2 0x5b42b4823f0452 0x165c2b78125001e 0xe5c106806513f2)) (q (w 0x32605b8037000e 0x33c2de8af30f35 0x81407384b913e6 0x214406486a50d4e) (w 0xe5c007812502de 0x1940038037016e 0xc451f863c800f 0x1961ee800f114e)))) (q (q (q (w 0x2de209838715ad 0x1d2403c88cb004e 0x165401b800f07a2 0xd41ee89ff0072) (w 0x2332013c557000e 0x1e44658979130e 0x15342b080270e8e 0x1c01a83dd0b2a)) (q (w 0x47435140278aae 0x32412380388193 0x5b44ff8561004e 0xf7401b8125001e) (w 0x155c00380350a9a 0x1d244758764804f 0x7140de859707a2 0x15341ee800f006e))) (q (q (w 0x9c2ab8007006a 0x28a445381ba8193 0x6561ee800f020e 0xf740078101114d) (w 0x65449e86aa8377 0xd401380c90072 0xbc2064c557000e 0x28a40a689b5019e)) (q (w 0x1024355814d820e 0x1d6c2a488990e9e 0xd42a683dd001e 0x3240138557000e) (w 0x23c40a686a4840b 0xd42a683dd001e 0x8142048557000e 0xc45548088829b)))))) (q (q (q (q (q (w 0x7e432c40899452 0xf7400780890d4a 0x23b435240898072 0x22407381070d36) (w 0x3c01b803900be 0x654351405f87ba 0x26f43ef4089837e 0x1054044805f00ca)) (q (w 0x1c01a83dd029a 0x81406480270aae 0x1d244e6875480bf 0x3fc31e414d801e) (w 0x6f42cb816b0d42 0x17c0a684e70112 0x9c0dd80c9040a 0x1c01a83dd0a9a))) (q (q (w 0x243428740078aae 0xddc0ca80650072 0x1da427382e30a02 0xd43578107001e) (w 0x9e2ab80070156 0x244c01c880b0ebd 0x9c3bc89ff0ac2 0xd41ee854d0ed2)) (q (w 0x3c01b80070156 0x79401c40078aae 0x10cc2188ac8804f 0x1961a7878480bf) (w 0x1f22044c08b0b81 0x431f40c989a6 0x5364cd87e281ff 0x1c4a0b5c0db0c6d)))) (q (q (q (w 0x12c1dc414d829a 0x10ac18e404b8172 0xbac16640b9884e 0xaf45948036832b) (w 0x23d446283348377 0x19dc0b683db0b32 0xad40ba863d0376 0x15240ca41bb859e)) (q (w 0x4365863d0956 0xb3c15a81bb0c7e 0x219436682b4832b 0x6560ca8653057a) (w 0x275202fc42d00bd 0x21dc05541bb8a7e 0x6fe1c581f6837b 0x1fb20eac4bb03a9))) (q (q (w 0xa7c04941e5897a 0x7de18e83228127 0x108205fc209017d 0xb7c08941f98812) (w 0x81604d82e68227 0xe2104c16f0935 0x8e401c420f8962 0x84e12080388423)) (q (w 0xe210bc2430071 0x128c01c421d895a 0x8a62538038844f 0xe211cc23b0071) (w 0x20c01c4085810a 0x1f603e80388107 0xe20d7c1af0071 0x6dc01c41b18362))))) (q (q (q (q (w 0x6d60da8038836f 0xe20c8c1910071 0x78401c41b38366 0x77e0ef803883c3) (w 0xe20f3c1e70071 0x7140e1403983c6 0x64e0e281928387 0x12ca0f1c1c5096d)) (q (w 0x140406f41c5838a 0x8ee411805e81bf 0x7dc32880d3006d 0xaac31a869d0476) (w 0x18ec1898319061a 0x27b41e941f78c96 0xadc0fb86410aaa 0x208c56441f78572))) (q (q (w 0xc3415b863b0d2a 0x8fa11dc3130632 0x18f411d83e70b32 0x127c34e821d03ee) (w 0x6120fbc63d0956 0x11ca0c2c63b02f6 0x10240c2823b8ffa 0x7dc31d8195006e)) (q (w 0x7de3c48640830b 0x17c34a81d30ca2 0xadc01b81850ca6 0x61634e830d0572) (w 0x64e2a4819308e9 0x1262120c21703cd 0x13cc5124243836a 0x5b411481e0848f)))) (q (q (q (w 0x85c092817302ea 0x194c3c9832a84a3 0x5b424f823a84b3 0x431f818502e6) (w 0x4940ca863d0812 0x14a11dc6390c76 0x11cc52084df0a26 0x5b424f80bb0b32)) (q (w 0x6141ed817302ea 0x8ec32980010c7e 0xaec0ca863d0c72 0xb0c3404053824a) (w 0x14e029803702db 0x61431c82c310c9 0x154c121423b8c76 0x94411d80fe8487))) (q (q (w 0xc4c12c863d00a6 0x94415b830d0632 0x1cc2029c63d00a6 0xa22029c053000e) (w 0xaac069817502ee 0x61402986510c6a 0x64a0bbc16d0c72 0x4ec23941938956)) (q (w 0x18ec0c2849f02e6 0x18e432581950c7a 0x21a09dc17702da 0xe42cc80b913ce) (w 0xffc20482170ca6 0x137c0ba80db10c2 0x6140b984730996 0x18f409d821d032a)))))))) (q (q (q (q (q (q (q (w 0xe631d80530ca2 0x1f9c05884651651 0x14c328863b010f 0x2c5a01cc0390c72) (w 0x6d413f40b18b26 0x9fc0d781fa8173 0x99c08c829d0fc2 0x39c308869c8277)) (q (w 0x153c2b1853914b2 0x3c32580390c7e 0x19440fb863d0b2a 0x5ce31e820f00a6) (w 0x18e201cc03901fd 0x1cc40b98193142e 0xaec0ca863d0072 0xdc01cc0530ca2))) (q (q (w 0x5ce107856a81ff 0xcc0baca0d01fd 0x5d604181748067 0x57a0bbc5551609) (w 0x107c4b6415f812a 0x1a220c2c449088e 0x7ea0c9c00f000e 0xf6418541958472)) (q (w 0x7de10980b4835f 0x94c442805d0835 0x42407f405d8486 0x3fa062c0c5027e) (w 0xeea028c0c500a2 0x9fc14282930a86 0x154c0da887901ce 0x97c015818c818b)))) (q (q (q (w 0x177c2f8824d08ce 0x83e0c881e08213 0xc442380e101fd 0x8e6086821d9362) (w 0x46e0d9811b04fd 0x4ba0d9c0d104c5 0x4fa024c049009a 0x1640b0404d80fe)) (q (w 0x6540f34251879e 0x96627881aa832b 0x79a0bac1b502e9 0x3fa0f3c27f0432) (w 0x5740b081490fb6 0x1c00087508433 0xbc01687b284c7 0x9e0f38026805b))) (q (q (w 0xbe036818103a1 0x1b611481b101ed 0xe207bc3310d25 0x606009801d0032) (w 0x7400c801301fd 0x4a00cc3810027 0x7646588d3016e 0xe603f80830071)) (q (w 0x8a03fc2630e6d 0x4c205bc0d5075a 0x4a434941b18526 0x74604b80128253) (w 0x79e01687b510a5 0x3b64ef80ed0259 0x6c008801701fd 0x5e08080528023))))) (q (q (q (q (w 0x7ea00dc0010e6d 0x1a12029c2a90422 0x5d4013426380fe 0x117439381b5021a) (w 0x3f401c4027844e 0x36c3c040fd8282 0x1a3c49e868682eb 0x1f408b806084cf)) (q (w 0xe92030c2e9036e 0xb7442c407d8346 0x45c0f38208822f 0x87c0e141b791da) (w 0x82626386ba83cf 0xdb403582d705f9 0x168c4a385f4843f 0x732138c94b0fea))) (q (q (w 0xcdc3e3427580d6 0x29a13bc2330e6a 0x1694419850f03c6 0x155c119837b066e) (w 0xc60188050814f 0x752028c0570385 0x15e2c0857f081a 0x21720e1c06b0ae1)) (q (w 0xd0c2fa41e38496 0x16417782ec84f3 0xa2645b8886850b 0x1abc086829d1151) (w 0x1de444484150e26 0x30c401831a8517 0x107c352893709ce 0xff2147c88906ee)))) (q (q (q (w 0x52c45487690ada 0x10541ff828f020e 0xfa41bb88890892 0x8bc14587790742) (w 0x27ec34d428b9046 0x1a8c0b88583004e 0x163c1d382c3154a 0xedc20389930c2e)) (q (w 0x9e20f837708f6 0x9c083829f1151 0x22242248415045e 0x1de400883e906ee) (w 0x190c337428b8516 0x20ac20486ab0892 0x10e42ab828b0b36 0x1f34224428b8022))) (q (q (w 0xa2c34783770537 0xb44060428b82de 0x306031803905fa 0x2a942aa810d031d) (w 0x1a9414784e70d36 0x101c20483eb082a 0x11244b680b71112 0x53c0ad428f86ee)) (q (w 0x81404d83550c56 0xe40c480e30476 0xa3c083809b8b92 0x8bc20a83410872) (w 0x53e0b780111112 0x150c1eb83630939 0x4340da81770faa 0x1c1a0bbc2e50aa2)))))) (q (q (q (q (q (w 0x160c4fd8493044e 0x5c41ca854109ca 0x41c0c783d7154a 0x101c01380b71326) (w 0x11ec1bb8409030a 0x8bc1f584150aa2 0xb940bb88890892 0xddc1a0816f029e)) (q (w 0x26a0a7c3770536 0x1aac08384150872 0x1fdc11d409b8022 0x10cc2e48205012e) (w 0xda433786ab0022 0x1c7a04dc09b088e 0x8162248185816e 0x18404b87f70571))) (q (q (w 0xe8c10283690cde 0x1054355810707ae 0xd0449489cb0612 0x1c3c17285510ed6) (w 0x1de2030c01102ee 0x5dc3878061014a 0x1a3c3b589290136 0x4c1a0816f029e)) (q (w 0x36c02240618516 0x18404bc3b710be 0x1cac13580448137 0x4941db809b014b) (w 0x9c147406180c2 0x10244448419083e 0x2a92013c3770892 0x26e27380c30352)))) (q (q (q (w 0x1c240a7c29d0235 0x1c7c02183770136 0xe418f81890416 0x82a04dc0110b92) (w 0x93c09c85ad0086 0xb141d38aa5035a 0x11ec2a8858f031e 0x41c2e480390136)) (q (w 0x264420a83b7004e 0x10244c986170bd6 0xc241bb8449016e 0x222420f831f0832) (w 0x1024349801102de 0x18411783770892 0x53c38f870e804f 0x1aac34781890416))) (q (q (w 0x2dc2e480390022 0xc2420a868f0892 0x5bc3558929083e 0x7da04dc31f0ed6) (w 0xda43378085011e 0x1de2047c68f0136 0x23c222809b8812 0x25c013c061004e)) (q (w 0xedc0138125014a 0x6545068038804f 0x1c4a030c229036a 0x1c7c357808f8276) (w 0x5bc18480b7012f 0x102420f89cb1252 0x112420487730892 0x53e0868138814b))))) (q (q (q (q (w 0xec42928581012d 0x1f7c0468a12812f 0x5de0c481390cb2 0x21401c85c90cb1) (w 0x105404b80cf02ee 0x2941bc843b06d2 0x5bc1028308812f 0x1a4a052c9cb1252)) (q (w 0x29421d804b01de 0x19d44c8813b0cfa 0xedc20f80970d16 0x25e4e5816f004e) (w 0x2341c481530271 0x29633980851426 0x7e4349844706d2 0x111c222837906d6))) (q (q (w 0x9c280809712ce 0x744059402782de 0x252c1db8044812f 0x287c04b404581b6) (w 0x9e0228026812f 0xe407f80e3029d 0x155408d828304ae 0xee4021823a808b)) (q (w 0x4406780e101c6 0x2ce0a480388087 0x164208dc4090d5d 0x46a01dc2970076) (w 0x221a047c409011e 0xb5c55d800b01f2 0x3741d682f905aa 0x25b401d871f01aa)))) (q (q (q (w 0x10f44b3808f030a 0x9c0b783b70882 0xee060814e8017 0xb44066853f07ad) (w 0xe417e83a30292 0x1a6c0c4810700c6 0xee20a843f0076 0x30633780850315)) (q (w 0xde406087e30149 0x10c01d844306d2 0xee50083b703e2 0x291405182bf10a5) (w 0xa5c5a0850f04aa 0x2cc0ae40a3852a 0x1aac059c1070312 0x12c14985890146))) (q (q (w 0xedc20a843f0832 0x28e500804302de 0x4e401f808d002d 0x19bc0428213016a) (w 0xec051844306d2 0x1dd200bca010086 0x1e7c15f82c30756 0x8e1258a4d0046)) (q (w 0xa4c3f180b30d5d 0x10c1db84150096 0x3bc052403f9402 0xde402581650bb2) (w 0x5c01f844306d2 0x257c01d8a01076e 0x2e41280270016 0x18da00bc13b0d5d))))))) (q (q (q (q (q (q (w 0x1e2400580db011e 0x2614339400b8016 0x166c3bc8555066e 0x155c00584390e26) (w 0x50c37c40278022 0x9a01dc56f06ee 0xd2c4b640279046 0x201c3d080b70a46)) (q (w 0x19a201fc183154e 0xfa021c657142e 0xddc411875f1226 0xedc0f8800b12ae) (w 0x5b43ad403f804e 0x9e013800b007e 0xfe17c81c305f9 0x732025c5711315))) (q (q (w 0x16b2046c06b0346 0xbf416282dd123e 0xde405b807508da 0xd7c03e8208811f) (w 0x28e0f681ef046e 0x95c04980f3009d 0x23c33986af0f46 0x7c44ab840912da)) (q (w 0x273c0a6810d076e 0xf5a027c0110016 0x12e16882dd0096 0x2340fe80bf046d) (w 0xde430180d900fa 0x11c01f89911326 0x273c20a84190096 0x103c14c403f8fea)))) (q (q (q (w 0x36445c80a305ba 0x1754303860b0c02 0x5942e985d10bae 0x110c222837906e2) (w 0x255c4e7804f007e 0x14041db81f10016 0x4340928555004e 0x21bc0fd403f829a)) (q (w 0x1d7c3b4845d093e 0x4408680f4808f 0x12e01f814d0812 0x53401387e3008d) (w 0x2c0258225007e 0xb1458840278022 0x11044198b350092 0x1a4c06d876310da))) (q (q (w 0x5ac349403f8812 0x255c013803f1046 0x9d2013c3b70016 0x25b40be85ad033e) (w 0xfe2038401148a 0x59403584c70ba9 0xfc1b589a105fe 0x35409883ad08da)) (q (w 0x1dcc57c871f01b6 0x2c4ab83b70812 0x6dc065403f804e 0x36c0988589154a) (w 0x280411287f50e3e 0x11e1bb84430832 0x11c40e89470075 0x8c184403b9402))))) (q (q (q (q (w 0x110c20c85890b0e 0xec3bc40239402 0xee3f183b712ae 0x11b41bc82bf0045) (w 0x52407980968047 0x91408380670296 0x105445440478022 0xe141c584430026)) (q (w 0x19cc083804706d2 0xa4c01186af12e6 0x1fd41db871f0262 0xfc01d895f0fc6) (w 0x8e013800b12ae 0x3ea013c10d1025 0x44030403b92ba 0x11e00881fa807f))) (q (q (w 0x5ca025c011137d 0x47408d404f8b2a 0x186008810f0022 0x2a92033c4090ed1) (w 0xddc03b82fd05aa 0x139c3998401080e 0x1440b0406b91e2 0x14608c827f120a)) (q (w 0x105408d807d853a 0x19c22f806a811b 0x982035c00f011a 0x1abc08c86110492) (w 0x23c43af80db0306 0x3c033808d00d6 0x2363c4899a80d7 0x4ec08d406b80d6)))) (q (q (q (w 0x23c04687cc811f 0x1ae04d87cd00d6 0x1d3c00788f10e91 0xa140dd827e811b) (w 0x1a8414e81190c22 0xc9c20a800f0682 0x23438c874b076e 0x1c12046c40d080a)) (q (w 0x1a14171808d0f12 0x712030c06100d6 0x190c338406b8a92 0x4434886ad106e) (w 0x23e008823e811b 0x1dea049c551140d 0x18404bc7510812 0x56c02c83d680c3))) (q (q (w 0x1e2409d87108147 0x86c10740a58d5a 0x283424a82e501fe 0x11740da82430e4e) (w 0x29434840b38aaa 0x2d649e875c814b 0x2ca05bc2c513d1 0x79c0e340b3844e)) (q (w 0x58402c82070a8a 0x71a060c5550232 0x61c2a2835b104e 0x17cc0a581d302c2) (w 0x114c02c829d0232 0x1ab414e80c102c2 0x16607383ff001a 0x1ab4008829d0431)))))) (q (q (q (q (q (w 0x1c443b180e700b2 0x1a44397876f01a6 0x1663b380a500c2 0xdfa060c7890d21) (w 0x19c43c6823306f6 0x1544006817900ee 0x1c4408c829d02c2 0x46410c80110d5a)) (q (w 0x2943bb86ad053a 0x4434880c10e22 0x184479805908ba 0x3450b875c801b) (w 0xb6a006c0a50d22 0x23c35640598022 0x36030800d0b32 0x1a92052c01104a5))) (q (q (w 0x15aa065c6ab11e2 0x1ae00787bd00d6 0x278c20a842d0195 0x341ec800f000a) (w 0x4a002c06107fe 0xffc0d780790542 0x34002859307b2 0x40401c400580c2)) (q (w 0x360028141027a 0x38c55c81c10099 0x1404b83db001a 0xf6c2cc801c801b) (w 0xf3c14286ac803b 0x2c1c20a82931406 0x1c443bd876711e2 0x70455c83db0472)))) (q (q (q (w 0x25c00e877701c6 0x1ab2006c00d000a 0x25c00682e90d2a 0x2782006c0051572) (w 0x10b434a844f15b2 0x341ed83ff0d5a 0xdba006c005012e 0x34356804d8022)) (q (w 0x140038005012e 0x361088046800b 0x15a2030c011053d 0x4431440978022) (w 0x33600886428197 0x5e206ec01111ad 0x444c240f38022 0x3e6008811c81eb))) (q (q (w 0x862081c0110205 0x4402e410f8022 0x46008805280bb 0x3ca029c599011d) (w 0x52405140f3885a 0xe2051c1070746 0x14f40838189113a 0x3404b411b8a7e)) (q (w 0x25604a8046801b 0x4fc09e80e10071 0x143f1877a823b 0x1b60368046827f) (w 0x117424f886f008d 0x4ec3c487088283 0x1c4a0a1c00f0d4a 0x5e00b814b8f12))))) (q (q (q (q (w 0x26442f2818d1081 0x3243e484bb09aa 0x2dc00b887d11e2 0x5e1bb80db0286) (w 0x19d409d827d0cf9 0x1f24336841909aa 0x1a4c2b788f10192 0x286400b868b0d12)) (q (w 0x1aaa00bc00f06ee 0x53638781438276 0x1400b826b0e3e 0x4ec3504017827e) (w 0x36c38f814f8e0a 0x4fc1ec80170d0a 0x224c08b84c682a7 0x45e47880c91326))) (q (q (w 0x5ac34586890d26 0x56e00783771432 0x2fe0ce80bf039d 0x56c34780bd0ef1) (w 0x56e0d18488817b 0x2f43428b090ea5 0x4fc002815307b2 0x54e43e8754817b)) (q (w 0x1a24345816f022d 0x5ac347869306ee 0x4fc0078005002e 0x45e12d8838802f) (w 0xb8c43e81f50e8d 0x2324362836682cb 0x3c1db86a302aa 0x1e643e859700f2)))) (q (q (q (w 0x1e20aac0a50021 0x153444c81f50a6e 0x14171854d02ca 0x1e609f8017017a) (w 0x1d6a0b2c59702a9 0x1a3c06d81f51072 0x2f42a6800500f2 0x2c241714079827e)) (q (w 0x5ae09f8017000a 0x19d4216826d04a1 0x1ac33e8b070526 0x3c34486850b2e) (w 0x5b6149825080d7 0x5ac0354173885a 0x4fc03c8017017a 0x187200bc13f000e))) (q (q (w 0x3e4357406b8a9a 0x2f607c86a280f3 0x5c10b8595012d 0x20fc33a416b827e) (w 0x1ac03c80bd02d6 0x1d1a03cc13f002e 0x1e402783d9022e 0x4fc00b800500d6)) (q (w 0x64c50b8754800b 0x1d5c069404f801e 0xf444ef868700f3 0x28443640bd809e) (w 0x285c050c6870592 0x91406541178b2a 0x45c33e81e90086 0x277c06940438142))))))))) (q (q (q (q (q (q (q (q (w 0x1ae03580bc8143 0x1534035861d0085 0x4fc00b8595000a 0x220c4ef80788087) (w 0x164383406b809e 0x12ac03581dd142e 0x1ac1e8868680d7 0x1c12027c4ab009e)) (q (w 0x1acc3a4874b0142 0x772035c00f08c2 0x1a12035c06b0162 0x10c027806b162e) (w 0x1400b813f0b2a 0x16ba002c13f000e 0x17200bc2d909ce 0x6d4048849509f6))) (q (q (w 0x10e22e82270aa6 0x1d0c02180170ecd 0x2d43bb877b000a 0x1ddc3bd80c10e22) (w 0x10742cd808c809f 0x143bb87430872 0x1d8c0178b3880bb 0xf420283090466)) (q (w 0x5a4436402f881a 0x101430485d7005e 0x1cbc02e80db081a 0x1d0c3bd803d0ede) (w 0x1a4402780050eee 0x1762118870809f 0x143a188750d21 0x484348404f809e)))) (q (q (q (w 0x452035c0050e86 0x1a4203cc5991542 0x143a180ab10ee 0x1e44618456811b) (w 0x1d442cc882102ce 0xa74073804f011a 0x1a4403580f10e22 0x1ab400283e50e86)) (q (w 0x1ae00686ac809f 0x1dea03cc7cf008d 0x184087408d9046 0x28604083f88123) (w 0x11a055c06102c1 0x2ae409a80ab0132 0x65c45287668133 0xa9c09581df044e))) (q (q (w 0x26409c80c70322 0x1d0c22585c90072 0x1d44027800d000a 0x20c3f44099811a) (w 0x13c08e80c70107 0x1ddc04c80b48157 0x26635680ab0ef6 0x1d4404c859900d5)) (q (w 0xe5c072406b811a 0x1dbc20a89091032 0x1c441cb820d0ef6 0x26603580050e86) (w 0x15bc11985c70151 0xf41cb820d1032 0x28dc0e485c8807b 0xf433880a10292))))) (q (q (q (q (w 0x2343a8804f0ede 0x1c443bb806b0d5a 0x242050c0050e86 0x13c09c809901c6) (w 0x2ae405040918d5a 0xf4338809100f6 0x13c3a1876f0ef6 0x1ddc388800500d6)) (q (w 0x1840af804680f7 0x2040578a370392 0x31c01e867101c6 0x1ac3a1876f0d5a) (w 0x1dec0278711000a 0x1ec3bb808d0ea2 0xf40298222807b 0x143a1808d0ea2))) (q (q (w 0x1e42258268807b 0x2343a8803d020a 0xc2029c6ad009e 0x41409e829d01c2) (w 0xf402786ad00a6 0xd601a8682807b 0x7d2027c0070d1d 0x3435540538a9e)) (q (w 0x1e607e811c80d7 0x1c1203dc0050159 0x251c3dc4017802e 0x27421e8419083e) (w 0xddc2b788310192 0x24bc0c9408191e2 0x246006869e811b 0x4204cc0050b2e)))) (q (q (q (w 0x1404f40118b2e 0x1c33a409d807a 0x14c38f8702813f 0x1cec06d87cb0e72) (w 0x1ec01e800f0e6e 0x286002812507c6 0x1d542c280530e11 0x1c12054c00f0e92)) (q (w 0x24bc3a380530992 0x4941f1803d0152 0x54a029c0a1000a 0x117c53a874900ce) (w 0xf400780a100a6 0x23401a405380f6 0x14029806784c6 0x2040994053807a))) (q (q (w 0x1cf439d80db00ee 0xf400787370e2a 0x206002805300f6 0x23600781bd0e91) (w 0x139c530888d002d 0x1ec01e8081011a 0xf4002806700a6 0xf443a804e802f)) (q (w 0x1d3c04d80050e82 0x26401e4017802e 0x2bc43844053802e 0x165c00881550526) (w 0x1a6a008c00f0326 0x442648597001a 0x594029803d002e 0x32008c03d002e)))))) (q (q (q (q (q (w 0x5c04f80538b2e 0x1c0a008c011007a 0x1cec2cb809d0502 0x3c0088017000a) (w 0xbc3cd4067807a 0x165c38480f50cd6 0x3c39087610dc2 0x174451402f81b6)) (q (w 0x3ac199856f1212 0x1ec4468a590e16 0xbc06d80110a32 0x1ec00b801100ce) (w 0x165c081405d807a 0xbc02e8a5901ce 0x5c03d803d00ce 0x294433e402f8022))) (q (q (w 0x205a003c193000e 0x64c2cb810301ce 0x140178035000e 0x1e0088017007a) (w 0x40a008c0530d55 0x23bc52c870f01ce 0x165c00787650022 0x5c00380050e82)) (q (w 0xf4003804f007a 0x1c0028014800f 0x3e401e4005807a 0x25c34d4011800e) (w 0x55400382170f12 0x56003803d0b2a 0x3c00286e10e11 0x1df2007c015007a)))) (q (q (q (w 0xccc28c80eb06b2 0x1c2c1cb80db14b2 0x1400a800f111a 0x1c025803c800b) (w 0x4401e809f000a 0x1e06b871e800b 0x277c2fa83170511 0x40118682801f)) (q (w 0x4600287890d0a 0x1e640a288b70b95 0x25a414a82910832 0x1fec01589df0aee) (w 0x56125825f01a2 0x3444d18201124d 0x92c3fd825f0056 0x3a4273880313be))) (q (q (w 0x12407d40178496 0xd4420e812f05fa 0x217c12f824f0fae 0xab2017c5c306ee) (w 0x2c9c4298163046a 0x186c01780d106a2 0x7cc2fe88b91302 0x17d42fc83530b4e)) (q (w 0x3143b4402f90be 0xba01ac41d0e26 0xdd4184403d955e 0x97401585ad064a) (w 0xca2025c25f01a2 0x12c034885308ca 0x107c293856f04ba 0xb2c11086190832))))) (q (q (q (q (w 0xddc42f803d09de 0x1c0c0218738807b 0x13e002800b0e76 0xd402784d108d1) (w 0x974293852b1062 0xd61bb803d02ae 0xf6034804905f9 0x142ab859b00d5)) (q (w 0x13e0a187408093 0xd600880350091 0xd2021c0b30085 0x1a417e4035845e) (w 0x1064025404985ba 0x15dc12688710cda 0x139c5a080c3005e 0x13a017c3770092))) (q (q (w 0x8bc017870f03b6 0xbe00880351182 0x155c2cd800d0d41 0xbe0178035800a) (w 0x10540cb891d0375 0x1e8c08c872504fe 0x1a0a025c4e7053a 0x204405c88d9004e)) (q (w 0xbc33e81b50d0a 0x9e01786890022 0x1a0c33e804b0ce9 0x1a3c3428027125e) (w 0x12008c011005e 0x208c05680238046 0x1a82017c753004f 0xdec06f404b819a)))) (q (q (q (w 0x220c02587470cce 0x2cbc2e0404b800a 0x1ffc595404f845a 0x15bc027883101b6) (w 0x154c0ff804f80ee 0x1d24183804b0e0a 0x12e002874f0e96 0x105435080510035)) (q (w 0x284447887050526 0x166c025847b01a6 0x9c3a7874b005e 0x1400889570aae) (w 0x1a1a013c6930037 0x242c32b899701be 0xbe3478377000a 0x166c01780cd0ce9))) (q (q (w 0x443428557004e 0x8c2008c01b000a 0x4a2001c00301f6 0x1e243b487130086) (w 0xa7404a81608037 0x1abc21687890e26 0x29c339876301ce 0x6c3b487450aa2)) (q (w 0x3a00dc0050022 0x21fc0128055061e 0x14ba012c56f1062 0x6cc1cd818d03d6) (w 0x1a40378919049e 0x36c49e812d0266 0x6c012856f1062 0x6ac13840259296))))))) (q (q (q (q (q (q (w 0x2dc110803d0e7e 0x15bc418837b1002 0x1e92013c0db0ffe 0x2524277833b12ca) (w 0x9c0b485d30212 0x20c406d86b9127a 0x10e4012894b0ade 0x9e2012c01b0022)) (q (w 0x67c0bf402f8ffe 0x49c44382730ff6 0x92c0e5802f01a2 0x255c013804e807b) (w 0xc1c0088439004f 0xc1a00dc0250036 0x24ec00d4025804e 0xdcc00f87c28037))) (q (q (w 0x30c045808906da 0x258c1888264803f 0x9340f9858c804f 0x139c00b825f0a4e) (w 0x7e06d8439003e 0x4400f80db004d 0x103a00fc01b1182 0x5c0f980c305ea)) (q (w 0x20c450887ff0266 0x632013c0db0ade 0x177c2df80038006 0x5a413085d30ba2) (w 0x103c1bd852b05ba 0x5c0f980c30986 0x13342b788311422 0x36c3ff80270fce)))) (q (q (q (w 0x6c0088439003e 0x9e16e815a802f 0x10e400b8025003d 0x9bc58940178022) (w 0xc142c6848505ea 0x12f425f81f11272 0x400d80170982 0x40024017800a)) (q (w 0x7e00b87788037 0xe540a4809301fd 0x39c297829302ba 0x8c451d8547100a) (w 0xd4c18b842d0042 0x76402a86ab001e 0x3e3b2876b0496 0x1c3c02180870eb5))) (q (q (w 0x15bc3ff800e8043 0x36c3b2802112fa 0x3e00b8011003e 0x1eba00fc1990079) (w 0x860f9828700ca 0x860108203008d 0x1c400f87790ed6 0x1dac39587ff10da)) (q (w 0x5c00780db00ee 0x3c00d8740801f 0xc8423c400f802e 0x28ec17d82ff05aa) (w 0x5a4039802f005a 0x17e41a980ed0bb2 0x10e412580e90bea 0x6943ff876b0e56))))) (q (q (q (q (w 0x36c0a6801f8ef2 0x3c00b80110e82 0x1ee420787ae804b 0x2c6411581a5115e) (w 0xb63ff82d90226 0x9600280010049 0x1c3c355842d00f9 0x1d0200fc47b003e)) (q (w 0x1dac395801f005a 0x3c01280db0ef2 0x99a007c011002e 0x5e349867d0086) (w 0x7e00786890e3e 0x6342ee89f70261 0x7c34587fb0056 0x1a2400b80551062))) (q (q (w 0x3c349856f0d1e 0x3c3478693127a 0x1a4a00bc0050002 0x5642fa401f801e) (w 0x92c07488030f3e 0x1a2c0b7856f1062 0x96007868f09ce 0x9433e813b0ce9)) (q (w 0x5c0078683003e 0x87c13d40178036 0x4c407782950b52 0x1ae457c871f01aa) (w 0x20c4345816f0332 0x1a3c00b801f0ade 0x3cc33a402b801e 0x9dc32b802b0cfa)))) (q (q (q (w 0x443418551003e 0x1a2400b80050d1e 0x460028001001e 0x23c420a80510ce9) (w 0x1a0c012867d1022 0x11ec00b800f0d1e 0x3e00d801f0022 0xcc3938543111d)) (q (w 0x8a410b824103c2 0x52c0078769036a 0x6d421a40118e8a 0x1e3b480070e26) (w 0x1d4c35785990019 0x3c3b48229000e 0x8c3a940078022 0x3c0a0814a801b))) (q (q (w 0x1e003876901ee 0x69400785010041 0x7c400380db0ffe 0x12003c01b042a) (w 0x1d4c3a280118016 0x1e2402c8712802f 0x2c7a00bc017001e 0x15bc507871f0496)) (q (w 0x7e12580e912fa 0x12ec0ba4015802a 0x1ffc00f4015802a 0x5600a874b01b6) (w 0xdc426b80490005 0xa1c0eb8991103a 0x7cc2d585e10f5e 0x1ffc0f885f90bea)))))) (q (q (q (q (q (w 0xec0974003834a 0x17e42fa85ab06a2 0x6cc130852b048e 0x14ac12f401f83e2) (w 0x7c00182470043 0x6943ff80150ade 0x2b12001c017000e 0x241598487048e)) (q (w 0x1ffc0d28003055e 0x5c00a81f10ade 0x1cda001c0db000e 0x1c00a8003029e) (w 0xe1c00c4003802e 0xfa459b84cb034e 0xa1c31984f1084a 0x15bc0f985f90f5e))) (q (q (w 0x130a004c1f10872 0x2427987af0042 0x85c0d287ff0b32 0x3c00180db0f12) (w 0xe00d8017000e 0x260d0895b01a5 0x56363802112b9 0x5e0be89631259)) (q (w 0x7c400b8015025d 0x1dc05f89570012 0x6c06d8003000e 0x1e27884788007) (w 0xc007808f0ce9 0x3c01186850b32 0xe00d80030d06 0x22ea004c40b0805)))) (q (q (q (w 0x3e48b88ed12fe 0x42c01c87e901fd 0xa00ac11d0202 0x74001401780b6) (w 0x6600b8003051a 0xc00c801d0ec9 0x7943d74019802e 0x26341618147148a)) (q (w 0x15bc4be80550f4e 0x1c143a5812502de 0xc3a78749007e 0x5c00c87470ea6) (w 0x7e02080048033 0xc08e808306f9 0x961ed80148043 0x372015c0170006))) (q (q (w 0x1c7a016c003021a 0x238c333402f819e 0x4e2019c063010a 0xa017c003005e) (w 0xcc01780298052 0x1d1c01687050586 0x6400b802b0e92 0x5400140178006)) (q (w 0xc012801e802b 0x1174036874e8033 0x5c03f87490aa2 0xd200bc0030032) (w 0x5e00c80170a02 0x20a200cc0050002 0x1074530896902a2 0x15bc02a897d0032))))) (q (q (q (q (w 0x1e4071879c803f 0xc00f869f023a 0x10e4002855707c2 0x1404056847b0032) (w 0x166c00d8090803f 0x11ec00c84390aae 0x64005801f000a 0x48a00fc00508f6)) (q (w 0x1074002801f018a 0x82015c47b0032 0x155c015870307c2 0x1423d80190872) (w 0x11ec00c800b003e 0x210c03f400b800a 0x6c2b780030082 0x8f43f14019800a))) (q (q (w 0x64056401b800a 0x6200ac0150033 0xf6c3a940118022 0x7e00c8003002a) (w 0x1e944b482590fc5 0x4dc08d80a3082a 0xa4350802f0072 0x25f400a83db0e96)) (q (w 0x4940b780e9003e 0x5c12580030016 0x2e0088019076e 0x2c00880250e09) (w 0x112005c0190006 0xc005810d014a 0x139c007800b8032 0x4601186a0801f)))) (q (q (q (w 0x1da43a98173160d 0xc083800b0046 0x5e0118748802b 0x3600183db0019) (w 0x1a8200ac6af002a 0x660018023003a 0x60440e831f03a9 0xd4c21984310012)) (q (w 0x256c149829504a2 0x68458388830cda 0x6640f1812502de 0xc083856f0016) (w 0x1e9418f80068013 0x9441a9841500be 0x220c4ad8293052a 0x4940b781a1160e))) (q (q (w 0x41c005819903c6 0x743a440078006 0x14040018023000e 0x1cfc27888ba803f) (w 0xa5402b40218016 0x8c3a483d1160e 0x15bc00c801f07b6 0x78c28080030332)) (q (w 0x1aaa00ac00b002a 0x3c3bc4019801e 0x1a9200fc0150ed2 0x1a00cc0150032) (w 0x942003c00f0012 0x1d24216871f0362 0x6408380070046 0x1e1db8003003e)))))))) (q (q (q (q (q (w 0x2600183db002d 0x6ac273802701b1 0x842fa80230e9e 0x344ad829503c6) (w 0xf6c00481a1160e 0x4940b78199000e 0x1e00580150006 0xc011801d0e09)) (q (w 0x3e003869a8013 0x1c4a00ac0230e09 0x5b45084017800e 0x24382870f085a) (w 0x1c38480170046 0x26001800f020e 0x1c00483db0029 0xb9408840078006))) (q (q (w 0x1c02687528013 0x3e00186af0046 0x8c350801d0d55 0xe6452240158006) (w 0x16a40b8821f13f6 0x35414a80ef0bea 0x1ae438f8131002f 0xc092816f06ae)) (q (w 0x78c003847b076e 0x2c0cc8af9002a 0x56353800f0ade 0x1ebc098834f12c9) (w 0xc092816f050e 0x1d40df86668033 0x47c13d401d80c6 0xc7c00c8295003a)))) (q (q (q (w 0xedc001812502de 0x6643a7874b03c6 0x240c0401d8016 0xc08385510fa2) (w 0x4c03088a88013 0x1d1a009c05f020e 0x7400980bb1106 0x1c01180150e9e)) (q (w 0x134005800f0006 0x4e0018015000e 0x1ae438f80170031 0x6642b7835715f2) (w 0xc092816f0e96 0x78c009847b076e 0x2c0038023001e 0x27ec14a819a802f))) (q (q (w 0xce40cc856f0032 0x241ca831f1206 0x4c00b83db136e 0x8c00781e3002a) (w 0xc092816f0496 0x154423d800b076e 0x3e34d8009800e 0x3c011804d0e09)) (q (w 0x1e00180070012 0x1e8c12b800d0061 0x1c08686af053a 0xf6c10e40098006) (w 0xc003810d0022 0x1d1c0bd86c8801b 0x97402f80ff0996 0x24140dc87e70f82))))) (q (q (w 0x95c4db8023008e 0x2b6c46e82490a72 0x3447f829d0f46 0x1c2aa810d0012) (w 0x1d14001c00b0006 0x1400080030036 0x6e 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h42 h44 h52 h58 h59 h63 h64 h78 h80 h92 h94 h96 h100 h106 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1083 21),(R u42 Z2330 42),Z3548⟩,⟨Z178,(R Z1389 u92 92),Z2613,Z3927⟩,⟨Z542,(R u37 Z1875 37),Z2859,Z4052⟩,⟨Z897,Z2045,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z897⟩⟩,⟨⟨Z35,(R u85 Z1168 85),(R u63 Z2394 63),Z3666⟩,⟨Z353,Z1596,Z2675,(R Z3972 u15 15)⟩,⟨Z562,(R u37 Z1906 37),Z2910,Z4089⟩,⟨Z945,(R u121 Z2102 121),Z3319,Z945⟩⟩,⟨⟨Z87,(R u96 Z1225 96),Z2450,Z3774⟩,⟨(R u1 Z421 1),(R u36 Z1724 36),(R u37 (R u21 Z2720 21) 37),Z4002⟩,⟨(R (R Z617 u80 80) u92 92),Z1958,(R u121 Z2942 121),Z4129⟩,⟨Z983,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3424,Z983⟩⟩,⟨⟨Z139,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2547,Z3902⟩,⟨(R u78 Z486 78),Z1785,(R (R Z2803 u86 86) u126 126),Z4029⟩,⟨(R Z775 u80 80),(R u101 Z1997 101),Z3099,Z4148⟩,⟨(R Z1037 u92 92),(R (R Z2270 u100 100) u106 106),Z3491,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u21 Z1133 21),(R u42 Z2341 42),Z3560⟩,⟨(R Z190 u100 100),Z1393,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3933⟩,⟨Z546,(R u37 (R Z1888 u5 5) 37),Z2875,Z4058⟩,⟨Z903,Z2052,(R u63 Z3231 63),Z903⟩⟩,⟨⟨(R u1 Z40 1),Z1182,Z2412,Z3690⟩,⟨(R Z376 u136 136),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2682,(R Z3976 u15 15)⟩,⟨Z567,(R u37 Z1911 37),(R u57 Z2926 57),Z4094⟩,⟨Z957,(R u42 Z2124 42),Z3325,Z957⟩⟩,⟨⟨(R u1 Z92 1),Z1235,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3820⟩,⟨(R u65 Z449 65),(R u42 Z1732 42),(R u101 (R u85 Z2746 85) 101),Z4010⟩,⟨(R u78 Z645 78),(R u37 Z1969 37),(R u121 Z2974 121),Z4134⟩,⟨Z1001,Z2211,Z3441,Z1001⟩⟩,⟨⟨(R u36 Z150 36),Z1352,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3910⟩,⟨Z515,Z1811,Z2812,(R Z4034 u90 90)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z2011,(R Z3103 u92 92),(R Z4152 u126 126)⟩,⟨(R Z1041 u92 92),Z2276,Z3500,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1143 21),(R u78 Z2359 78),Z3612⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1470 u30 30) u157 157),Z2639,Z3937⟩,⟨Z551,(R u101 Z1892 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4062⟩,⟨Z925,(R Z2062 u100 100),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z925⟩⟩,⟨⟨(R u65 Z63 65),Z1195,Z2421,Z3752⟩,⟨Z402,(R u37 (R u1 Z1677 1) 37),Z2691,Z3982⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1933 101),(R u121 Z2930 121),Z4098⟩,⟨Z969,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3351,Z969⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1248 57),(R Z2484 u80 80),Z3854⟩,⟨Z462,Z1765,Z2766,Z4018⟩,⟨(R u94 (R u78 Z705 78) 94),(R u37 Z1973 37),(R u121 Z3039 121),Z4138⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2219,Z3469,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2589,Z3915⟩,⟨Z522,(R u36 Z1819 36),(R u63 Z2823 63),(R Z4041 u90 90)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z2022 36),(R u57 Z3111 57),Z4157⟩,⟨(R u21 Z1052 21),(R u37 Z2290 37),Z3517,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1157 85),(R u63 Z2385 63),Z3651⟩,⟨Z343,(R (R Z1574 u15 15) u32 32),Z2644,(R (R Z3964 u15 15) u90 90)⟩,⟨Z557,(R u101 Z1898 101),Z2906,Z4085⟩,⟨Z941,(R u57 (R u42 Z2070 42) 57),(R u96 Z3310 96),Z941⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1213 96),Z2435,Z3765⟩,⟨(R u1 Z408 1),(R u101 (R u65 Z1703 65) 101),Z2700,Z3991⟩,⟨(R (R Z612 u80 80) u92 92),(R u101 Z1938 101),(R u121 Z2934 121),Z4125⟩,⟨Z979,Z2188,Z3412,Z979⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1282 u90 90) u93 93),(R u57 Z2490 57),(R Z3897 u15 15)⟩,⟨(R u42 Z474 42),(R u36 Z1773 36),Z2771,Z4025⟩,⟨(R Z771 u80 80),(R u101 Z1986 101),Z3089,Z4143⟩,⟨Z1025,Z2255,Z3473,Z1025⟩⟩,⟨⟨Z162,Z1378,Z2593,Z3922⟩,⟨(R Z534 u15 15),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2839,(R Z4045 u90 90)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z2029 36),(R (R (R Z3155 u93 93) u126 126) u127 127),(R Z4163 u126 126)⟩,⟨(R u85 Z1068 85),(R u101 Z2320 101),Z3524,(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1129,Z2332,Z3550⟩,⟨Z181,(R Z1390 u92 92),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3930⟩,⟨Z543,(R u37 Z1879 37),Z2862,Z4055⟩,⟨Z898,Z2046,(R u63 Z3225 63),Z898⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1169 85),(R u63 Z2399 63),Z3668⟩,⟨Z370,(R u96 (R u94 Z1634 94) 96),Z2677,(R Z3973 u15 15)⟩,⟨Z563,(R u37 Z1907 37),(R u57 Z2923 57),Z4090⟩,⟨Z946,(R u121 Z2106 121),Z3321,Z946⟩⟩,⟨⟨Z88,(R u96 Z1226 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3810⟩,⟨(R Z429 u137 137),(R u42 (R u36 Z1726 36) 42),(R u101 (R u85 Z2736 85) 101),Z4004⟩,⟨Z618,(R u37 Z1959 37),(R u121 Z2943 121),Z4130⟩,⟨Z985,Z2200,Z3425,Z985⟩⟩,⟨⟨Z141,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2548,Z3905⟩,⟨(R u78 Z496 78),Z1791,(R (R Z2804 u86 86) u126 126),Z4030⟩,⟨Z795,(R u101 Z1998 101),(R Z3100 u92 92),Z4149⟩,⟨Z1038,(R (R Z2271 u100 100) u106 106),Z3493,Z1038⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1140 21),Z2343,Z3606⟩,⟨(R (R Z272 u5 5) u14 14),(R u21 Z1458 21),Z2629,Z3934⟩,⟨Z547,(R u101 Z1889 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4059⟩,⟨Z904,Z2053,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z904⟩⟩,⟨⟨(R u1 Z43 1),Z1188,Z2413,Z3742⟩,⟨(R Z377 u136 136),Z1659,Z2684,(R Z3977 u15 15)⟩,⟨Z576,(R u37 Z1913 37),(R u57 Z2927 57),Z4095⟩,⟨Z959,(R u42 Z2126 42),Z3326,Z959⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1239 57),Z2467,Z3823⟩,⟨(R u65 Z450 65),Z1757,Z2753,Z4012⟩,⟨(R u78 Z648 78),(R u37 Z1970 37),(R u121 Z3027 121),Z4135⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2214,Z3445,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z151 36),Z1353,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3911⟩,⟨Z516,(R Z1813 u100 100),Z2813,(R Z4036 u90 90)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2016 36),(R Z3104 u92 92),Z4154⟩,⟨(R u21 Z1044 21),(R u37 Z2278 37),Z3501,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1144 21),(R u78 Z2370 78),Z3613⟩,⟨Z331,Z1553,Z2641,(R Z3938 u126 126)⟩,⟨Z554,(R u101 Z1894 101),Z2888,(R Z4063 u126 126)⟩,⟨(R (R Z930 u86 86) u90 90),(R Z2063 u100 100),Z3307,(R (R Z930 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z64 65),Z1201,Z2426,Z3755⟩,⟨(R Z404 u80 80),(R u37 (R u1 Z1678 1) 37),(R Z2696 u100 100),(R Z3983 u90 90)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1934 101),(R u121 Z2931 121),(R Z4099 u126 126)⟩,⟨Z970,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3352,Z970⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1251 57),(R Z2485 u80 80),Z3866⟩,⟨(R u42 Z463 42),(R u36 Z1770 36),Z2767,Z4020⟩,⟨(R u94 (R u78 Z714 78) 94),(R u37 Z1974 37),(R u121 Z3040 121),(R Z4139 u126 126)⟩,⟨Z1016,Z2220,Z3470,Z1016⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2590,(R Z3916 u126 126)⟩,⟨Z528,(R u36 Z1822 36),(R u63 Z2824 63),(R Z4042 u90 90)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2023 36),(R u57 Z3112 57),(R Z4158 u126 126)⟩,⟨(R u21 Z1057 21),(R Z2299 u173 173),Z3519,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1159 85),Z2387,Z3661⟩,⟨Z344,(R u96 Z1584 96),Z2645,(R Z3965 u15 15)⟩,⟨Z558,(R u101 Z1901 101),Z2907,Z4086⟩,⟨Z942,(R u57 (R u42 Z2074 42) 57),(R (R Z3311 u126 126) u127 127),Z942⟩⟩,⟨⟨(R u65 Z69 65),Z1215,Z2437,Z3767⟩,⟨(R u1 Z414 1),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3992⟩,⟨(R Z613 u80 80),(R u101 Z1939 101),(R u121 Z2936 121),Z4126⟩,⟨Z980,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3417,Z980⟩⟩,⟨⟨(R u65 Z128 65),Z1296,Z2511,Z3899⟩,⟨(R u42 Z475 42),(R u36 Z1774 36),Z2776,Z4026⟩,⟨(R Z772 u80 80),(R u101 Z1988 101),Z3090,Z4144⟩,⟨Z1028,Z2256,Z3475,Z1028⟩⟩,⟨⟨Z172,Z1379,Z2594,(R Z3923 u90 90)⟩,⟨(R Z538 u15 15),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2851,(R Z4046 u90 90)⟩,⟨Z883,(R u36 Z2030 36),Z3166,(R Z4165 u126 126)⟩,⟨(R (R (R u85 (R Z1075 u69 69) 85) u86 86) u93 93),(R u101 Z2322 101),Z3525,(R (R (R u85 (R Z1075 u69 69) 85) u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1130 21),(R u42 Z2335 42),Z3551⟩,⟨Z184,(R Z1391 u92 92),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3931⟩,⟨Z544,(R u37 Z1880 37),Z2863,Z4056⟩,⟨Z899,Z2047,(R u63 Z3226 63),Z899⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1170 85),(R Z2404 u15 15),Z3670⟩,⟨Z373,(R u96 (R u94 Z1636 94) 96),Z2678,(R Z3974 u15 15)⟩,⟨Z565,(R u37 Z1908 37),(R u57 Z2924 57),Z4092⟩,⟨Z954,(R Z2112 u106 106),Z3322,Z954⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1228 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3816⟩,⟨(R u65 Z434 65),(R u42 (R u36 Z1727 36) 42),(R u101 (R u85 Z2742 85) 101),Z4007⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1960 37),(R u121 Z2944 121),(R Z4131 u126 126)⟩,⟨Z989,Z2201,Z3427,Z989⟩⟩,⟨⟨(R u36 Z148 36),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2560,Z3908⟩,⟨(R (R Z509 u90 90) u106 106),Z1808,Z2806,Z4031⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z2000 101),(R Z3101 u92 92),Z4150⟩,⟨(R Z1039 u92 92),(R (R Z2273 u100 100) u106 106),Z3495,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1141 21),(R u42 Z2346 42),Z3608⟩,⟨(R u78 Z284 78),(R u21 Z1461 21),Z2630,Z3935⟩,⟨Z548,(R u101 Z1890 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4060⟩,⟨Z906,Z2057,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z906⟩⟩,⟨⟨(R u1 Z44 1),Z1189,Z2415,Z3746⟩,⟨(R Z400 u80 80),(R u37 (R u1 Z1666 1) 37),Z2686,(R Z3978 u15 15)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1914 37),(R u57 Z2928 57),Z4096⟩,⟨Z962,(R u42 Z2135 42),Z3327,Z962⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),Z2482,Z3824⟩,⟨Z455,(R (R Z1760 u100 100) u106 106),Z2764,(R Z4014 u126 126)⟩,⟨(R (R Z670 u69 69) u93 93),(R u37 Z1971 37),(R u121 Z3028 121),Z4136⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2217,Z3446,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z155,Z1355,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3913⟩,⟨Z520,(R Z1814 u100 100),(R u63 Z2814 63),(R Z4037 u90 90)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2017 36),Z3105,Z4155⟩,⟨(R u21 Z1046 21),(R u37 Z2284 37),Z3505,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1154 u151 151),Z2382,Z3644⟩,⟨Z334,(R u63 Z1566 63),Z2642,(R Z3962 u15 15)⟩,⟨Z555,(R u101 Z1895 101),Z2893,Z4083⟩,⟨(R (R Z934 u86 86) u90 90),Z2064,(R u96 Z3308 96),(R (R Z934 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1203 u32 32),(R Z2429 u127 127),Z3756⟩,⟨(R Z405 u80 80),(R u101 (R u65 Z1692 65) 101),(R Z2698 u100 100),(R Z3984 u90 90)⟩,⟨Z595,(R u101 Z1936 101),(R u121 Z2932 121),(R Z4100 u126 126)⟩,⟨Z971,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3372,Z971⟩⟩,⟨⟨(R u65 Z118 65),Z1256,(R Z2486 u80 80),Z3868⟩,⟨(R u42 Z469 42),(R u36 Z1771 36),Z2768,Z4021⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1983 u167 167),(R u121 Z3041 121),Z4141⟩,⟨Z1021,Z2221,Z3471,Z1021⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2591,(R Z3919 u15 15)⟩,⟨Z532,(R u36 Z1825 36),Z2829,(R Z4043 u90 90)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2025,(R u63 (R u57 Z3117 57) 63),(R Z4159 u126 126)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2304 101),Z3521,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1166 85),(R u63 Z2388 63),Z3663⟩,⟨Z346,(R u96 Z1585 96),Z2646,(R Z3968 u15 15)⟩,⟨Z560,(R u101 (R Z1904 u69 69) 101),Z2908,Z4087⟩,⟨Z943,(R u57 Z2076 57),Z3317,Z943⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1216 96),Z2439,Z3769⟩,⟨(R u1 Z417 1),Z1712,(R u37 (R u21 Z2716 21) 37),Z3998⟩,⟨(R (R Z614 u80 80) u92 92),(R u101 Z1941 101),(R u121 Z2937 121),Z4127⟩,⟨Z981,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3420,Z981⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z2516 121),Z3900⟩,⟨(R u42 Z479 42),(R u36 Z1775 36),Z2778,Z4027⟩,⟨(R Z773 u80 80),(R u101 Z1995 101),Z3092,Z4145⟩,⟨Z1034,Z2259,Z3488,Z1034⟩⟩,⟨⟨Z173,Z1381,Z2606,Z3924⟩,⟨Z539,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z2854 u127 127),(R Z4047 u90 90)⟩,⟨Z894,Z2031,(R (R (R Z3179 u58 58) u64 64) u190 190),Z894⟩,⟨(R u21 Z1077 21),Z2325,Z3545,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1131 21),(R u42 Z2340 42),Z3559⟩,⟨(R Z189 u100 100),(R Z1392 u92 92),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3932⟩,⟨Z545,(R u37 Z1885 37),Z2869,Z4057⟩,⟨Z901,Z2051,(R u63 Z3227 63),Z901⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1171 85),Z2409,Z3689⟩,⟨(R Z375 u136 136),(R u96 (R u94 Z1647 94) 96),Z2680,(R Z3975 u15 15)⟩,⟨Z566,(R u37 Z1910 37),(R u57 Z2925 57),Z4093⟩,⟨Z956,(R u42 Z2122 42),Z3323,Z956⟩⟩,⟨⟨(R u1 Z91 1),(R Z1231 u86 86),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3817⟩,⟨(R u65 Z443 65),(R u42 Z1729 42),(R u101 (R u85 Z2745 85) 101),Z4008⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1961 37),(R u121 Z2945 121),Z4133⟩,⟨Z992,Z2205,Z3428,Z992⟩⟩,⟨⟨Z149,Z1341,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3909⟩,⟨Z512,Z1809,(R u63 Z2811 63),(R Z4032 u126 126)⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),Z2009,(R Z3102 u92 92),Z4151⟩,⟨(R Z1040 u92 92),(R (R Z2275 u100 100) u106 106),Z3496,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1142 21),(R Z2353 u14 14),Z3610⟩,⟨(R u78 Z288 78),(R u21 Z1462 21),Z2636,Z3936⟩,⟨Z550,(R u101 Z1891 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4061⟩,⟨Z908,(R Z2059 u100 100),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z908⟩⟩,⟨⟨(R u1 Z45 1),Z1194,Z2417,Z3749⟩,⟨(R Z401 u80 80),(R u37 (R u1 Z1672 1) 37),Z2688,(R (R Z3979 u15 15) u126 126)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4097⟩,⟨Z967,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3328,Z967⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R Z2483 u80 80),Z3825⟩,⟨Z459,(R (R Z1762 u100 100) u106 106),Z2765,(R Z4017 u90 90)⟩,⟨(R u78 Z702 78),(R u37 Z1972 37),(R u121 Z3029 121),Z4137⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2218,Z3449,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z156 36),Z1358,Z2588,Z3914⟩,⟨Z521,(R Z1815 u100 100),(R u63 Z2815 63),(R Z4040 u90 90)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2019,(R u63 (R u57 Z3106 57) 63),Z4156⟩,⟨(R u21 Z1050 21),(R u37 Z2287 37),Z3506,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1156 85),Z2383,Z3645⟩,⟨Z335,(R u63 Z1571 63),Z2643,(R Z3963 u15 15)⟩,⟨Z556,(R u101 Z1896 101),Z2894,Z4084⟩,⟨Z936,(R u57 (R u42 Z2067 42) 57),(R u96 Z3309 96),Z936⟩⟩,⟨⟨(R u65 Z67 65),(R Z1206 u32 32),(R Z2432 u127 127),Z3757⟩,⟨Z406,(R u101 (R u65 Z1698 65) 101),(R Z2699 u100 100),Z3986⟩,⟨Z606,(R u101 Z1937 101),(R u121 Z2933 121),Z4124⟩,⟨Z972,Z2170,Z3385,Z972⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1277 121),(R Z2487 u80 80),Z3895⟩,⟨Z473,(R u36 Z1772 36),Z2770,Z4024⟩,⟨Z761,(R u101 Z1985 101),Z3052,Z4142⟩,⟨Z1022,Z2222,Z3472,Z1022⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2592,Z3921⟩,⟨(R Z533 u15 15),(R u36 Z1831 36),Z2838,(R Z4044 u90 90)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z2028 36),(R u63 (R u57 Z3118 57) 63),Z4162⟩,⟨(R u85 Z1065 85),(R u101 Z2317 101),Z3522,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1167 85),(R u63 Z2390 63),Z3665⟩,⟨(R Z349 u69 69),(R u96 Z1587 96),Z2674,(R Z3971 u15 15)⟩,⟨Z561,Z1905,Z2909,Z4088⟩,⟨Z944,(R u57 Z2080 57),Z3318,Z944⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1217 96),Z2444,Z3773⟩,⟨(R u1 Z420 1),(R u42 (R u36 Z1723 36) 42),(R u37 (R u21 Z2719 21) 37),Z4000⟩,⟨(R (R Z616 u80 80) u92 92),Z1957,(R u121 Z2938 121),Z4128⟩,⟨Z982,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3422,Z982⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2541,(R Z3901 u90 90)⟩,⟨(R Z480 u14 14),Z1782,Z2791,Z4028⟩,⟨(R Z774 u80 80),(R u101 Z1996 101),Z3095,(R Z4146 u126 126)⟩,⟨(R Z1036 u92 92),Z2268,Z3489,(R Z1036 u92 92)⟩⟩,⟨⟨Z175,(R Z1388 u92 92),Z2610,Z3926⟩,⟨Z541,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z2856 u127 127),(R (R Z4048 u90 90) u126 126)⟩,⟨Z896,Z2035,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z896⟩,⟨(R u21 Z1080 21),Z2329,Z3546,(R u21 Z1080 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
