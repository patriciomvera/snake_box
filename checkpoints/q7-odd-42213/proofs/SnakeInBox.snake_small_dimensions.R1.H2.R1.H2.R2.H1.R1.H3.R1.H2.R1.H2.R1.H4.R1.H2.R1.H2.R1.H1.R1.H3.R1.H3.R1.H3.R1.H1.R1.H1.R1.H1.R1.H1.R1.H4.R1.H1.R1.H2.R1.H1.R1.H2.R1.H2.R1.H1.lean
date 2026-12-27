import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2721055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925155) (lf 57349) (lf 57349)) (lf 12685025453) (lf 14966989007) (lf 132507191861423)) (node (node (lf 11342585993) (lf 1925187) (lf 11342585993) (lf 11342585993)) (lf 12550824083) (lf 51682885648454) (lf 16980598971)) (node (node (lf 116558232961156) (lf 17047715966) (lf 116558232961156) (lf 116558232961156)) (lf 11732696719620923932718) (lf 69825498701903) (lf 3244331)) (node (lf 1466531) (lf 14027382981) (lf 57731273252903) (lf 3244399))) (node (node (node (lf 1089541) (lf 14362673238) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 62128917192721) (lf 508967238281003056)) (node (node (lf 44531361882121) (lf 15772319828) (lf 44531361882121) (lf 44531361882121)) (lf 3422871575) (lf 136904298930391) (lf 69827176415294)) (node (lf 2147647496) (lf 35738154827808) (lf 140202699612375) (lf 3326271)) (node (lf 8412490009117514285188) (lf 630851) (lf 66527500755045) (lf 9664225296))) (node (node (node (lf 11074183301) (lf 125356405981236) (lf 11074183301) (lf 11074183301)) (lf 62125695688721) (lf 1728595) (lf 811059)) (node (node (lf 5570207763) (lf 15033262176) (lf 5570207763) (lf 5570207763)) (lf 12819325083) (lf 14832853147) (lf 3326211)) (node (lf 3394345040695296950284) (lf 1613893) (lf 53332622835744) (lf 3342667)) (node (lf 97318121808009) (lf 1794243) (lf 13429734148749317144620) (lf 12885426204))) (node (node (node (lf 10134560903) (lf 15772155968) (lf 10134560903) (lf 10134560903)) (lf 132504104607917) (lf 50583239802900) (lf 16712130775)) (node (node (lf 29139004465171) (lf 136354877866086) (lf 29139004465171) (lf 29139004465171)) (lf 139101174472891) (lf 12839366271999003951132) (lf 3293467)) (node (lf 53330676293661) (lf 56630687948871) (lf 1876069) (lf 3162463)) (node (lf 1532077) (lf 14832738501) (lf 69826572574823) (lf 12080021539)))) (node (node (node (node (lf 548871) (lf 16107462768) (lf 548871) (lf 548871)) (lf 11611185293) (lf 16040714439) (lf 140203773255855)) (node (node (lf 112711552868493) (lf 16107724912) (lf 112711552868493) (lf 112711552868493)) (lf 33538661720085) (lf 119311441748119) (lf 139104127525053)) (node (lf 188423) (lf 140200686117039) (lf 12913288357932669026390) (lf 3178801)) (node (lf 55528357404677) (lf 14564253833) (lf 495453140528414790) (lf 3252619))) (node (node (node (lf 4630585349) (lf 1376363) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 15101206735) (lf 132507192107185)) (node (node (lf 44533509529617) (lf 139652204838996) (lf 44533509529617) (lf 44533509529617)) (lf 3355754518) (lf 16711885013) (lf 1148555360443678910)) (node (lf 1270064576834273307) (lf 869299194305052832) (lf 14967038159) (lf 3293509)) (node (lf 6912598055) (lf 745551) (lf 893035) (lf 123154966773776))) (node (node (node (lf 1105927) (lf 131953475846196) (lf 1105927) (lf 1105927)) (lf 62126769446929) (lf 6107619411) (lf 2023651)) (node (node (lf 10403094675) (lf 16913268832) (lf 10403094675) (lf 10403094675)) (lf 1548349) (lf 16846119067) (lf 3227913)) (node (lf 12819112087) (lf 11953868503918561476612) (lf 123709890961569) (lf 3293521)) (node (lf 92919873962120) (lf 5436448837) (lf 132507057823949) (lf 14362001436))) (node (node (node (lf 11208417415) (lf 139650862661696) (lf 11208417415) (lf 11208417415)) (lf 132504104607889) (lf 119311307530389) (lf 2039929)) (node (node (lf 5704491029) (lf 16108052592) (lf 5704491029) (lf 5704491029)) (lf 139101174472877) (lf 123709890928845) (lf 3195173)) (node (lf 53330676293649) (lf 12027736546106338197510) (lf 59930162274341) (lf 3318163)) (node (lf 1925295) (lf 15906480269) (lf 69826572574767) (lf 548899)))) (node (node (node (node (lf 1335429) (lf 2064547) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 8781650092566125265038) (lf 9372026984762365821102)) (node (node (lf 9731956871) (lf 2064579) (lf 9731956871) (lf 9731956871)) (lf 32988905898004) (lf 9076798002144061571222) (lf 1139548160517701820)) (node (lf 5838659591) (lf 1144019871287689390) (lf 140202833862875) (lf 3326257)) (node (lf 99517413531813) (lf 14564335753) (lf 135805189808295) (lf 3277179))) (node (node (node (lf 4630683653) (lf 2064552) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 15101206733) (lf 1085498367919390896)) (node (node (lf 7674566190327676371080) (lf 14362173526) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094124083) (lf 6376104027) (lf 9408965512754617893054)) (node (lf 14698373275) (lf 565315) (lf 53332690051153) (lf 3227975)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 1941739) (lf 131951059927056))) (node (node (node (lf 4764803079) (lf 12885450816) (lf 4764803079) (lf 4764803079)) (lf 106114751783081) (lf 14698586323) (lf 2056403)) (node (node (lf 12013723795) (lf 15772450916) (lf 12013723795) (lf 12013723795)) (lf 35738221977645) (lf 53332555816989) (lf 3293453)) (node (lf 999903581619536014) (lf 13758931077) (lf 1013431976714698912) (lf 3277139)) (node (lf 483373) (lf 6241755205) (lf 132507057627309) (lf 876572))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 990910679573217476) (lf 16712122584)) (node (node (lf 29139004465157) (lf 2064619) (lf 29139004465157) (lf 29139004465157)) (lf 1564735) (lf 1008927827197329612) (lf 3162407)) (node (lf 15101075617) (lf 15503909063) (lf 486445941139210276) (lf 3342691)) (node (lf 1417261) (lf 6376005711) (lf 110620845065368920025317422) (lf 14228414548)))) (node (node (node (node (lf 1597575) (lf 12886278208) (lf 1597575) (lf 1597575)) (lf 3288719375) (lf 62127843434513) (lf 62129856946225)) (node (node (lf 11745222791) (lf 123159530176596) (lf 11745222791) (lf 11745222791)) (lf 99517749035156) (lf 123709622509781) (lf 69827243532351)) (node (lf 2214764553) (lf 35738289143856) (lf 15101321431) (lf 3277117)) (node (lf 125906229469349) (lf 118760544960648) (lf 1108012517094375590) (lf 10939924496))) (node (node (node (lf 11074084997) (lf 13087703092) (lf 11074084997) (lf 11074084997)) (lf 8781505959783715618958) (lf 16175079633) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 16913186902) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8254906427) (lf 8255168603) (lf 3227907)) (node (lf 51129505521685) (lf 1614019) (lf 53332622934096) (lf 3195211)) (node (lf 8486285992611741450374) (lf 1925325) (lf 1941613) (lf 286748))) (node (node (node (lf 4764917767) (lf 123158187999296) (lf 4764917767) (lf 4764917767)) (lf 132504104607919) (lf 14698569875) (lf 1728691)) (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 11658630518499585720364) (lf 51132995575837) (lf 3277077)) (node (lf 4362346525) (lf 125908377247941) (lf 6913040483) (lf 3244381)) (node (lf 876603) (lf 3984911095072614285324) (lf 8855504637150434525356) (lf 2064412))) (node (node (node (lf 9731907719) (lf 15302418532) (lf 9731907719) (lf 9731907719)) (lf 483379) (lf 990910679573102740) (lf 8523833403)) (node (node (lf 83418980840616371454885892) (lf 16913399920) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8523358271) (lf 53332690034775) (lf 3309863)) (node (lf 417827) (lf 118211393151111) (lf 1062975421309026468) (lf 3309933)) (node (lf 4094009381) (lf 5302181903) (lf 132507192058063) (lf 15033720928))))) (node (node (node (node (node (lf 155653) (lf 1335403) (lf 155653) (lf 155653)) (lf 11879686285) (lf 16040730831) (lf 140203773452495)) (node (node (lf 42333143965709) (lf 1597547) (lf 42333143965709) (lf 42333143965709)) (lf 837768498751226002) (lf 51682885648406) (lf 17114816731)) (node (lf 1237015) (lf 12953575611) (lf 69825364451415) (lf 3260715)) (node (lf 1859747) (lf 14564253893) (lf 61029808365607) (lf 3285391))) (node (node (node (lf 872488965) (lf 15033761888) (lf 872488965) (lf 872488965)) (lf 4228243471) (lf 12396644407632502292496) (lf 4169459615997977296944)) (node (node (lf 26940249612301) (lf 131955623329876) (lf 26940249612301) (lf 26940249612301)) (lf 4228177943) (lf 16711885015) (lf 69826371108926)) (node (lf 1269787) (lf 869299194305052832) (lf 14967070935) (lf 3350935)) (node (lf 8412526040113556504708) (lf 745549) (lf 66528037642343) (lf 13087408144))) (node (node (node (lf 13221666949) (lf 126455917625396) (lf 13221666949) (lf 13221666949)) (lf 35737416605713) (lf 5839167571) (lf 679987)) (node (node (lf 5570224147) (lf 15772418144) (lf 5570224147) (lf 5570224147)) (lf 12550824091) (lf 16846151899) (lf 3350935)) (node (lf 3394471143134332141580) (lf 55531042086981) (lf 53332488618016) (lf 3178833)) (node (lf 792726454291169416) (lf 1925339) (lf 13429734148749316948012) (lf 548892))) (node (node (node (lf 11208302727) (lf 131954281152576) (lf 11208302727) (lf 11208302727)) (lf 106114751733905) (lf 46734747664404) (lf 17114783975)) (node (node (lf 46732801122323) (lf 16913317990) (lf 46732801122323) (lf 46732801122323)) (lf 139100906021045) (lf 123709890978005) (lf 3326235)) (node (lf 4362346513) (lf 56630687883271) (lf 59930162520101) (lf 3211615)) (node (lf 1925293) (lf 15906480325) (lf 62129856897103) (lf 12080930868)))) (node (node (node (node (lf 9518817198302440767492) (lf 16643981347) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 13893165199) (lf 9372026984762366017742)) (node (node (lf 112161729912964) (lf 16643981379) (lf 112161729912964) (lf 112161729912964)) (lf 32988906012708) (lf 119311441649815) (lf 139105000063196)) (node (lf 5838659591) (lf 17114341567) (lf 12913288357932669026382) (lf 3211569)) (node (lf 55528894275589) (lf 14564335813) (lf 495453140528414758) (lf 3187075))) (node (node (node (lf 1409392645) (lf 1925288) (lf 1409392645) (lf 1409392645)) (lf 12819243183) (lf 16174948559) (lf 132507057660081)) (node (node (lf 2951623176328392572936) (lf 123159664394326) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4161060886) (lf 16711950553) (lf 1148555360443547838)) (node (lf 1270064576834265106) (lf 106115624206496) (lf 17114587351) (lf 3342661)) (node (lf 6912532487) (lf 876623) (lf 909419) (lf 126453501706256))) (node (node (node (lf 1006706695) (lf 136351522422836) (lf 1006706695) (lf 1006706695)) (lf 11215908654132681342992) (lf 5839151123) (lf 2023635)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (lf 35738222026805) (lf 9224371956933029675162) (lf 3293449)) (node (lf 999887088542466190) (lf 11953940561512599404548) (lf 1013431976714764496) (lf 3342673)) (node (lf 96768366002312) (lf 6241787981) (lf 132507057823917) (lf 15033171996))) (node (node (node (lf 13355901063) (lf 14227767363) (lf 13355901063) (lf 13355901063)) (lf 7084346957107568115856) (lf 117112149942421) (lf 16712122584)) (node (node (lf 3556941829) (lf 16643981419) (lf 3556941829) (lf 3556941829)) (lf 139100905971885) (lf 139103322218709) (lf 3227941)) (node (lf 10625756967207516209168) (lf 14430101703) (lf 486445941139456068) (lf 3342687)) (node (lf 1532067) (lf 8707854109071898083468) (lf 69826438291535) (lf 1335363)))) (node (node (node (node (lf 1597573) (lf 17046683683) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 11745239183) (lf 17046683715) (lf 11745239183) (lf 11745239183)) (lf 103915996881045) (lf 9076770979996205891734) (lf 139104060407996)) (node (lf 14429642899) (lf 1581121) (lf 15101321435) (lf 3178813)) (node (lf 95119098552453) (lf 118761216065732) (lf 1108016365720846534) (lf 3309947))) (node (node (node (lf 4630814725) (lf 17047027838) (lf 4630814725) (lf 4630814725)) (lf 12819226767) (lf 16174948557) (lf 1085498367919390896)) (node (node (lf 7674638247921714299016) (lf 15772336214) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8254890043) (lf 6241869907) (lf 3162371)) (node (lf 119859250946194) (lf 581699) (lf 53332690051105) (lf 3293511)) (node (lf 127004935774343) (lf 1695949) (lf 1958123) (lf 136349106503696))) (node (node (node (lf 1543626759) (lf 13087801408) (lf 1543626759) (lf 1543626759)) (lf 97318524493969) (lf 14295916691) (lf 2056371)) (node (node (lf 12013756563) (lf 131956697071716) (lf 12013756563) (lf 12013756563)) (lf 35738221977629) (lf 53332555767885) (lf 3326221)) (node (lf 999903581216882830) (lf 15369674949) (lf 1013431976446263456) (lf 3293523)) (node (lf 876589) (lf 7315497029) (lf 139104127590605) (lf 1925148))) (node (node (node (lf 1140924423) (lf 15033172035) (lf 1140924423) (lf 1140924423)) (lf 434227) (lf 990910679573217428) (lf 2040024)) (node (node (lf 46731190509573) (lf 17046683755) (lf 46731190509573) (lf 46731190509573)) (lf 4362592315) (lf 1135030266232520908) (lf 3211559)) (node (lf 1335331) (lf 14430036103) (lf 129757741859012) (lf 3178861)) (node (lf 3288703013) (lf 7449747535) (lf 110621361578709332567638062) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 1376323) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 62128917192781) (lf 62129856716849)) (node (node (lf 13892706439) (lf 125358553464916) (lf 13892706439) (lf 13892706439)) (lf 846776247694688404) (lf 14564384981) (lf 69826438225983)) (node (lf 2147663892) (lf 35738289143840) (lf 140202833862863) (lf 3309885)) (node (lf 125905424130181) (lf 118761216065672) (lf 1108016365720617126) (lf 11275468816))) (node (node (node (lf 13221568645) (lf 116560312827956) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 15101206673) (lf 1007699)) (node (node (lf 1204243) (lf 139652339056726) (lf 1204243) (lf 1204243)) (lf 4501284810151336230938) (lf 6376087579) (lf 3252619)) (node (lf 51131384602653) (lf 1630403) (lf 436900847076114464) (lf 3244363)) (node (lf 1035923583015338118) (lf 1695939) (lf 62129722662989) (lf 1335324))) (node (node (node (lf 4765048839) (lf 125357211287616) (lf 4765048839) (lf 4765048839)) (lf 106114751766697) (lf 1744981) (lf 1126035161941164210)) (node (node (lf 1946329107) (lf 15435915366) (lf 1946329107) (lf 1946329107)) (lf 11658630518499585654812) (lf 12839366271999406669852) (lf 3293461)) (node (lf 6509830173) (lf 125908377182341) (lf 106993846205060452603936802) (lf 3277149)) (node (lf 10994736881380318609442) (lf 14027432133) (lf 9298240007368015970476) (lf 17046683676))) (node (node (node (lf 11342520455) (lf 15435874371) (lf 11342520455) (lf 11342520455)) (lf 417811) (lf 1761367) (lf 13946306040904549089338)) (node (node (lf 117110136283283) (lf 139654083887216) (lf 117110136283283) (lf 117110136283283)) (lf 69823350956079) (lf 69825498701915) (lf 3326247)) (node (lf 811043) (lf 127007486173319) (lf 129757741613220) (lf 3342701)) (node (lf 7315234853) (lf 7449862223) (lf 132507192058031) (lf 15301640227))))) (node (node (node (node (node (lf 548869) (lf 1925283) (lf 548869) (lf 548869)) (lf 15906250925) (lf 14027448463) (lf 140203773452463)) (node (node (lf 9887797121270329483268) (lf 1925315) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482805) (lf 47834259308566) (lf 17114816699)) (node (lf 188435) (lf 140200686117051) (lf 69825364418639) (lf 3309867)) (node (lf 1351717) (lf 13356277897) (lf 56631493189671) (lf 3309935))) (node (node (node (lf 1409359877) (lf 15302197348) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 12396716465226540220432) (lf 508967238012370992)) (node (node (lf 26940249612297) (lf 136353669906516) (lf 26940249612297) (lf 26940249612297)) (lf 4161159206) (lf 15101272277) (lf 572024230268092478)) (node (lf 1270046982634954770) (lf 106115624304816) (lf 17114587355) (lf 3178821)) (node (lf 1368103) (lf 876621) (lf 66528037642341) (lf 116557896908816))) (node (node (node (lf 13221798021) (lf 12080472116) (lf 13221798021) (lf 13221798021)) (lf 62126769446957) (lf 6107603027) (lf 67076786634802)) (node (node (lf 3025491222364862709779) (lf 131956428636256) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16845856923) (lf 14967070875) (lf 3178761)) (node (lf 10805797015) (lf 46734412128261) (lf 123710025212065) (lf 3211601)) (node (lf 96768366002340) (lf 1053962173398220994) (lf 13429720636300764741676) (lf 1597468))) (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (lf 132504104607913) (lf 414377900465750036) (lf 17114783959)) (node (node (lf 1946329093) (lf 139653412798566) (lf 1946329093) (lf 1946329093)) (lf 106115557138605) (lf 139103322218715) (lf 3293473)) (node (lf 6509830161) (lf 12027736550504854511682) (lf 55531981545509) (lf 3244383)) (node (lf 1433763) (lf 15906611405) (lf 62129856897071) (lf 12885426211)))) (node (node (node (node (lf 1106053) (lf 16644333688) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 16040845519) (lf 9372026984762366017710)) (node (node (lf 1215997189231337478) (lf 16644595832) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 32988906012692) (lf 9076798002144061571270) (lf 139105000063164)) (node (lf 712727) (lf 17114325179) (lf 12913288357382577635406) (lf 3244337)) (node (lf 10773132750418740527108) (lf 14027366537) (lf 468430992672604198) (lf 3195259))) (node (node (node (lf 2483134469) (lf 16107503728) (lf 2483134469) (lf 2483134469)) (lf 16040468655) (lf 14027448465) (lf 132507124990160)) (node (node (lf 2951695233922430500872) (lf 125358687682646) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1531963) (lf 1117015867454570708) (lf 1148555359906676926)) (node (lf 12550627475) (lf 106115489988768) (lf 17114587343) (lf 3162439)) (node (lf 10847144907794593103878) (lf 745539) (lf 876643) (lf 9664552976))) (node (node (node (lf 1543577607) (lf 16912908340) (lf 1543577607) (lf 1543577607)) (lf 11216124835161333678124) (lf 102157552558725185994768402) (lf 2023603)) (node (node (lf 14161191059) (lf 126459138850916) (lf 14161191059) (lf 14161191059)) (lf 35738222026781) (lf 1810525) (lf 3326217)) (node (lf 999903581619568790) (lf 14295867589) (lf 8302034753247350751392) (lf 3162451)) (node (lf 96768365985928) (lf 7315529805) (lf 139104396091597) (lf 15301640220))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (lf 8855301943827497320616) (lf 121510599237781) (lf 2040054)) (node (node (lf 5704425477) (lf 16644923512) (lf 5704425477) (lf 5704425477)) (lf 864795044787683500) (lf 139103322218701) (lf 3309861)) (node (lf 12953329809) (lf 15503843527) (lf 486445941139456036) (lf 3162467)) (node (lf 1925307) (lf 1695823) (lf 69826438291503) (lf 1597603)))) (node (node (node (node (lf 1204359) (lf 17046986878) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 62128917192783) (lf 1974385)) (node (node (lf 13892722831) (lf 17047249022) (lf 13892722831) (lf 13892722831)) (lf 103366241173668) (lf 9076798002144061472918) (lf 2089087)) (node (lf 14429642887) (lf 35738356260913) (lf 123710025162959) (lf 3195197)) (node (lf 125905692598437) (lf 972891882010476680) (lf 1108016365720846502) (lf 3342715))) (node (node (node (lf 9463472261) (lf 105565196386356) (lf 9463472261) (lf 9463472261)) (lf 16040583343) (lf 14027432081) (lf 132507124760752)) (node (node (lf 7674638256168252850316) (lf 131955757547606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228341811) (lf 8255152219) (lf 3187075)) (node (lf 33537319477275) (lf 680003) (lf 53332689952801) (lf 3342663)) (node (lf 127005338427527) (lf 1679555) (lf 1925347) (lf 16912613392))) (node (node (node (lf 2617368583) (lf 116561118134336) (lf 2617368583) (lf 2617368583)) (lf 132503030849705) (lf 14698602707) (lf 1859795)) (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (lf 35738221912093) (lf 53332555767837) (lf 3293455)) (node (lf 1318945) (lf 14295801989) (lf 1013430876934635680) (lf 3342675)) (node (lf 483375) (lf 5167947789) (lf 139104127590573) (lf 16107044892))) (node (node (node (lf 1140924421) (lf 15033983072) (lf 1140924421) (lf 1140924421)) (lf 3959857203) (lf 972894631594852500) (lf 2056315)) (node (node (lf 46732801187861) (lf 17047576702) (lf 46732801187861) (lf 46732801187861)) (lf 69823350956091) (lf 1135028616763703500) (lf 3227943)) (node (lf 303139) (lf 15503777927) (lf 129757741858980) (lf 3195245)) (node (lf 4094042157) (lf 6375989319) (lf 110621361574202983892762670) (lf 14362632278)))) (node (node (node (node (lf 1597587) (lf 1597608) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 53331750395921) (lf 62129722499121)) (node (node (lf 927837190414786694) (lf 126458065109076) (lf 927837190414786694) (lf 927837190414786694)) (lf 103366241058964) (lf 136903762043093) (lf 69827176546398)) (node (lf 1476558856) (lf 292768064666468384) (lf 15101321423) (lf 3211583)) (node (lf 125906229436549) (lf 118761216049288) (lf 9076870067985174806694) (lf 98965710602256))) (node (node (node (lf 10000375941) (lf 117659824472116) (lf 10000375941) (lf 10000375941)) (lf 35737416622097) (lf 16174948497) (lf 1007667)) (node (node (lf 1543675923) (lf 125359358771296) (lf 1543675923) (lf 1543675923)) (lf 12819341499) (lf 4501428942933745877018) (lf 3260675)) (node (lf 51131384569877) (lf 1728707) (lf 53332622934048) (lf 3260747)) (node (lf 97318121824421) (lf 1794255) (lf 62129722662957) (lf 1376284))) (node (node (node (lf 2582715319200744800263) (lf 126456722931776) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 132503030833321) (lf 51132995510293) (lf 17114800375)) (node (node (lf 3556941843) (lf 15772467302) (lf 3556941843) (lf 3556941843)) (lf 11658617006051033448476) (lf 12839366271999406604316) (lf 3162395)) (node (lf 35736342732817) (lf 8412670172895966150788) (lf 15504023779) (lf 3293533)) (node (lf 1433773) (lf 14832771277) (lf 9298226494919463764140) (lf 1376291))) (node (node (node (lf 9731907717) (lf 15436636262) (lf 9731907717) (lf 9731907717)) (lf 12550840499) (lf 52232641470535) (lf 17114833147)) (node (node (lf 117110136283269) (lf 16913465464) (lf 117110136283269) (lf 117110136283269)) (lf 8523341883) (lf 53332690001999) (lf 3162411)) (node (lf 1351843) (lf 127008023044231) (lf 1892455) (lf 3162479)) (node (lf 7315365933) (lf 4058707078566841466894) (lf 140203907735759) (lf 15302156388))))) (node (node (node (node (node (lf 155655) (lf 16107044899) (lf 155655) (lf 155655)) (lf 12684992677) (lf 14966972615) (lf 131407143362735)) (node (node (lf 9887797121271134789636) (lf 16107044931) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 29140480991253) (lf 51682885550102) (lf 139105067180221)) (node (lf 5838659603) (lf 12953575599) (lf 12913153249393756520526) (lf 3326251)) (node (lf 55528894341157) (lf 14027382921) (lf 61029808136231) (lf 3342703))) (node (node (node (lf 2483101701) (lf 15436415078) (lf 2483101701) (lf 2483101701)) (lf 4058562945784431820814) (lf 12396716473473078771728) (lf 508966138500743216)) (node (node (lf 44533509398537) (lf 16913170516) (lf 44533509398537) (lf 44533509398537)) (lf 4161159190) (lf 136904298930389) (lf 1148555360443678942)) (node (lf 1270064574820999186) (lf 106115624304800) (lf 140202699579599) (lf 3227973)) (node (lf 3154436103) (lf 647235) (lf 1925227) (lf 117657408552976))) (node (node (node (lf 7231862348606289805445) (lf 15772057652) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695672337) (lf 5704933395) (lf 2056439)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 9224227824150620029082) (lf 14698569883) (lf 3211529)) (node (lf 10805797007) (lf 55531042021381) (lf 123710025113761) (lf 3244369)) (node (lf 792726454291169416) (lf 1679437) (lf 139104396091621) (lf 14227767324))) (node (node (node (lf 13355835527) (lf 16913006656) (lf 13355835527) (lf 13355835527)) (lf 132503030800529) (lf 50583239688212) (lf 16577781975)) (node (node (lf 3557007381) (lf 16107044971) (lf 3557007381) (lf 3557007381)) (lf 139101174472885) (lf 139103053766869) (lf 3178789)) (node (lf 6510092321) (lf 12027664488512300269574) (lf 57731139018789) (lf 3293535)) (node (lf 1532079) (lf 14832738445) (lf 69826572574799) (lf 12886237248)))) (node (node (node (node (lf 1204357) (lf 2064419) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 16040714383) (lf 8855513644349823500462)) (node (node (lf 1216014783430647814) (lf 2064451) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 29140413874196) (lf 8191327264458147414166) (lf 139104999932092)) (node (lf 5838659603) (lf 17114325167) (lf 123710025195735) (lf 3309873)) (node (lf 10773348923200854310916) (lf 14564237449) (lf 495453140528185382) (lf 3219847))) (node (node (node (lf 2483200005) (lf 16644374648) (lf 2483200005) (lf 2483200005)) (lf 12819226791) (lf 132506252353743) (lf 132507124990128)) (node (node (lf 2951695242168969052168) (lf 126458199326806) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 4228358203) (lf 1794139) (lf 1148553160883421374)) (node (lf 14698111123) (lf 1597507) (lf 1843297) (lf 3211591)) (node (lf 96218610196615) (lf 876635) (lf 1007723) (lf 15771762704))) (node (node (node (lf 2617319431) (lf 139650057355316) (lf 2617319431) (lf 2617319431)) (lf 11216124826914795126800) (lf 14430150867) (lf 2056419)) (node (node (lf 10403111059) (lf 15301697636) (lf 10403111059) (lf 10403111059)) (lf 33539064504349) (lf 53332555817045) (lf 3244301)) (node (lf 999903581619568782) (lf 15369609413) (lf 1013431976714764448) (lf 3227987)) (node (lf 385069) (lf 5436448781) (lf 139104396091565) (lf 15435874332))) (node (node (node (lf 7305658333200028598407) (lf 14362001475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8855301943827497320592) (lf 121510330671253) (lf 16712122584)) (node (node (lf 5704687637) (lf 2064491) (lf 5704687637) (lf 5704687637)) (lf 1135012671898730668) (lf 139103053717709) (lf 3326245)) (node (lf 15100813457) (lf 13893165191) (lf 468429893160960036) (lf 3195235)) (node (lf 1053944579064430754) (lf 5436465223) (lf 69826438094895) (lf 14227767331)))) (node (node (node (node (lf 1335431) (lf 12080971828) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 53331750412305) (lf 62129856946257)) (node (node (lf 113811198713999) (lf 117661971955796) (lf 113811198713999) (lf 113811198713999)) (lf 103366241173652) (lf 9076798001593970114710) (lf 69827243663423)) (node (lf 2214780949) (lf 35738356260897) (lf 140202833862871) (lf 3244349)) (node (lf 99517145063557) (lf 114362498449544) (lf 1071983720075411622) (lf 9663905808))) (node (node (node (lf 10000343173) (lf 12080144436) (lf 10000343173) (lf 10000343173)) (lf 16040452239) (lf 132506252353741) (lf 132506990543024)) (node (node (lf 7674638256168252850312) (lf 136353804124246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228341787) (lf 6376087635) (lf 3195139)) (node (lf 51131384569883) (lf 811075) (lf 53332555735073) (lf 3162443)) (node (lf 783718705347707014) (lf 1794253) (lf 2056427) (lf 139647641436176))) (node (node (node (lf 2617434119) (lf 117660629778496) (lf 2617434119) (lf 2617434119)) (lf 106114751783057) (lf 14430134419) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 16913301604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661785629) (lf 53332555702301) (lf 3326223)) (node (lf 2214830097) (lf 15369543813) (lf 1859683) (lf 3178845)) (node (lf 876591) (lf 7315628109) (lf 139104127393965) (lf 16643981340))) (node (node (node (lf 1188959098322862084) (lf 15301640259) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3557187603) (lf 990909030104334484) (lf 8523833435)) (node (node (lf 46732801122309) (lf 136355548954736) (lf 46732801122309) (lf 46732801122309)) (lf 4362592303) (lf 1826911) (lf 3260711)) (node (lf 319523) (lf 127008023109831) (lf 125909249589412) (lf 3260781)) (node (lf 7315267629) (lf 7449731143) (lf 140203907735783) (lf 15033172003)))) (node (node (node (node (lf 873787397950718084) (lf 14228455508) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154436111) (lf 62127843418129) (lf 508967238281003088)) (node (node (lf 1187857) (lf 14227955796) (lf 1187857) (lf 1187857)) (lf 4228276263) (lf 15101272279) (lf 69827176546366)) (node (lf 2147663880) (lf 35738289045536) (lf 17114603743) (lf 3277119)) (node (lf 6641602578041397330052) (lf 647245) (lf 62129454243941) (lf 105562780467216))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (lf 62126769446959) (lf 132506252353681) (lf 811091)) (node (node (lf 3422724115) (lf 126458870415456) (lf 3422724115) (lf 3422724115)) (lf 12685107355) (lf 14967087323) (lf 3293443)) (node (lf 2213753419977885646860) (lf 1859779) (lf 436900847076114464) (lf 3293515)) (node (lf 97318121824393) (lf 1925327) (lf 62129722466349) (lf 12080021532))) (node (node (node (lf 9597689991) (lf 12885778496) (lf 9597689991) (lf 9597689991)) (lf 106114751766673) (lf 50583239802948) (lf 16712130791)) (node (node (lf 5704425491) (lf 131956831289446) (lf 5704425491) (lf 5704425491)) (lf 106115557187765) (lf 12839352759550854397980) (lf 3244315)) (node (lf 53328528777233) (lf 1630279) (lf 8634112179769926238370) (lf 3342685)) (node (lf 1417379) (lf 15906513101) (lf 1957999) (lf 1376419))) (node (node (node (lf 11342520453) (lf 876611) (lf 11342520453) (lf 11342520453)) (lf 12148170899) (lf 52232641372183) (lf 16980599003)) (node (node (lf 98966046916740) (lf 139654620758136) (lf 98966046916740) (lf 98966046916740)) (lf 8523341871) (lf 69825498701911) (lf 3195179)) (node (lf 1368227) (lf 8486466157489704943750) (lf 61029942616103) (lf 3211631)) (node (lf 11879686309) (lf 14027448519) (lf 140203907735727) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x120233dc5af0cf5 0x120a481c36109fa 0xc240f749058886 0x18ec3504907860a) (w 0x242e077828c9213 0x149c246490d84e6 0x3bc08d490f8cca 0x1ad4373818e9223)) (q (w 0x46a489c00b0d66 0x178434f4915821a 0x192c32886a6922f 0x246e31e82a69233) (w 0x247628e85130789 0x11ca48fc6430905 0xa9a490c68b0ca2 0x19f4345492384e6))) (q (q (w 0x249e2218460924b 0x1252494c6650921 0xdac247c48f0c96 0xd5423a44958a2a) (w 0x1944496c0fd1257 0x24c6073828c925f 0x1e0c37b493385a6 0x21342e388408def)) (q (w 0x171c44d49359092 0x219a49bc8a3114e 0x7ba49cc8c902e2 0x162249dc303060e) (w 0x12a441d493d8ab2 0x12a442a493f9096 0x19f4347494190ca 0x231c0b888649287)))) (q (q (q (w 0x251e2ff8238928b 0x1dda4a4c78f0e71 0xb9c4a147778f06 0x253622184809297) (w 0x253e0b8851f0a9d 0x254633e82eb0d1d 0x18924a9c30f03dd 0xc2c35549558b46)) (q (w 0x25661b8859892af 0x1a724adc3710925 0xd34238495d8c76 0x2586221846292bf) (w 0x258e12d81910399 0x7ba4b2c67d0d19 0x5f40c8819911a2 0x25a61b9848e92cf))) (q (q (w 0x22f24b5c2f90d41 0x193414b496d8b42 0x25c612d81ee92df 0xa924b9c273051d) (w 0x11e210fc223043e 0x9941964975869a 0x13342dc869092ef 0x197433088ba92f3)) (q (w 0x14fe27b853e92f7 0x1a324bec5c70d25 0x66414a497f8ca6 0x1c143b4873e9303) (w 0x7ba4c1c1db0762 0xba42d989858bfe 0x9fc14b498785c2 0x994192498981f6))))) (q (q (q (q (w 0x26361b9801e9317 0x1a3a4c7c2e70d1d 0x50409f84cd0592 0x76c36187069323) (w 0x264e48484808e0f 0xb9c0c889070649 0x265e34081ee932b 0x1a8a4ccc25104b6)) (q (w 0xf6c1cd499b8bc2 0x7fc0f7499d8732 0x2034446801e933f 0x26861b98492911b) (w 0x26324d1c65d0cd9 0x9940e6498d8676 0x5f40bf81c8934b 0x26a633b86a0934f))) (q (q (w 0x152a4d5c67f0995 0x190c23149ad89da 0x1c1638281da935f 0x250a4d8c65d0cdd) (w 0x6cc0e549b389d6 0x26de1f1862c936b 0x18da4dcc5df0d45 0x120a4ddc5cf04ba)) (q (w 0x9940e549bd9212 0x104c038839c937f 0x270e17c82a49383 0x19c24e2c3530aed) (w 0x190c14649c78952 0x272e31e896a9393 0x19f435349cd9386 0x27463c486b8939f)))) (q (q (q (w 0x176a4e9c00b0e02 0x27562b985770416 0x176c102820b0399 0xb8c17581ee93af) (w 0x2c4e8873a93b3 0x9cc14549d18762 0x27763c4873a93b7 0x150a4efc4ff0901)) (q (w 0x174c2b949e182d2 0x279617c831e93c7 0x196a4f3c5d30ae9 0xa924f4c2810d02) (w 0x9cc15249eb8c82 0x1b0636186c093db 0x15aa361c27f01ad 0x15ca4f7c45f0c7e))) (q (q (w 0x27b24f8c45f0682 0x18fc23149f385f2 0x27de33f865a93eb 0x27e626a80f508c1) (w 0x19b24fdc52b0d4d 0x59c29e49fd8cbe 0xffc2e883c493ff 0x280619d86350c5e)) (q (w 0x280e31a82050c59 0x1772502c49d0cd5 0x7ba2eec62d1406 0x4342434a078d0a) (w 0x10842a04a0989fe 0x283607487be9417 0x2a507c4130a85 0x243235cc6bb0d72)))))) (q (q (q (q (q (w 0x18ec23046bb8592 0x59421085429423 0x8bc11483249427 0xa3c3218460942b) (w 0x2866081811a942f 0x7ba50dc0d908cd 0x3bc4b94a1d8362 0x274e4e981da943f)) (q (w 0xec2380c70103b5 0xb7c0f7473b8e76 0x288e22b89e89443 0xa3a512c0e90fa9) (w 0x3bc5064a2781de 0x28a62ea8574941b 0x28ae0b3815b0f81 0x2a516c63d0d41))) (q (q (w 0x1182359c6b50d66 0x56c3ec46b589aa 0x28c607487d8945f 0xd7c519c10d0909) (w 0x28de26a853c946b 0x135451cc15b0a79 0x28f627f894c9477 0x14f251fc4431465)) (q (w 0x16dc5034a4189ee 0x290e1648296940f 0x1a0c522c5250d61 0x116622c865a948f) (w 0xc8a524c109023d 0x3a43e04a4b82da 0x293e06c811a949b 0x270a528c0e91229)))) (q (q (q (w 0x19f43544a538c86 0x295e17882aa94ab 0xaa252cc6b50f7d 0x186c2a04a5b84e6) (w 0x121432182a894bb 0x29861ad857694bf 0x482531c10d14bd 0xd7c5314a6581d6)) (q (w 0x13dc2484a67834a 0x1b763c586dc94d3 0x20ca535c0d908ed 0x1ac2536c82109fe) (w 0xbc41524a6f861a 0xa32538c273034a 0x3240a54a7381ea 0x29de06c846094eb))) (q (q (w 0x29e616282c30cb5 0x25261d889490ec5 0x1a145374a7b8a1a 0x29f6124831c94df) (w 0x1efa53fc2490641 0xb945104a8182c2 0x2a0e25588229443 0x1f6a542c5190a99)) (q (w 0x4341544a8781ce 0x2a2e07a87da9513 0x3a4546c1591229 0x2a462dc8574951f) (w 0x11d2549c0e70f95 0x2a3c3e54a95889e 0x18d41ef862e952f 0x121431f85889533))))) (q (q (q (q (w 0xc9c12b8a209537 0x7fc14a4a9d8656 0x2a7e102868d0ca6 0x1a72550c093016d) (w 0x129c3374aa38bc2 0x2a9630281ee8cdf 0x1232553c5150919 0x2882554c4550a1e)) (q (w 0xa5a555c2e711e2 0x147c3554aad81b2 0x2ac62ac858a955f 0xa52559c4ab0ce1) (w 0x2ad60f0827d0342 0x163255bc4f50a95 0x18e42c44ab98c7e 0x2af621885549577))) (q (q (w 0x211c48e4abf89da 0xa4c2bc491d9072 0xcb4130893a9583 0x14642a94ac3864e) (w 0x24ec114832a958b 0x24ea563c2e51442 0x2b26193832d04be 0x24ec12b80930471)) (q (w 0x2b241728a21158e 0x2ae655c8484958f 0x2b2e01b80390539 0x23c2566c5c70d19) (w 0x178444e4acf8d1a 0x8ac4cf4ad19146 0x2b4e0328598933f 0xa5c14e827d133d)))) (q (q (q (w 0x2640a8499f865a 0x2b5e32b829495ab 0xa6256cc6630b31 0x199c2ce4adb8cae) (w 0x2b7e1ef855495bb 0x2a570c4390c69 0x198c2ca46c18d82 0x2b96287848e95c7)) (q (w 0xc9a573c517091d 0x10e431b4ae985e2 0x2bb61ba839a95d7 0x1882577c5171251) (w 0x15642c64af18bc2 0x2bd633a869095e7 0x1aa257bc0950821 0x10e41cd4af9940e))) (q (q (w 0x5c449d832a95f7 0x54006810095fb 0x2c06275847295ff 0x2c0e2e4834f0ae5) (w 0x7ba582c22d140d 0x164a583c2e905c2 0x177c2ce4b098aba 0x2c3625586729617)) (q (w 0x1abc35585ff140d 0xec44ee8726961f 0x254c58749dd8696 0x254e33185f714de) (w 0x29be17282610659 0x2c46345864f0af1 0x281c0f7830d0d55 0x194c2d8868c9627))))))) (q (q (q (q (q (q (w 0xb9c1938297133e 0x1ab432386ae933f 0xa0e0c082828d5b 0x182a309c5b30c25) (w 0xcec1bf460b8b66 0x183e2d9860e86ff 0x157a306c5b30c19 0xce41ae455f867e)) (q (w 0x125624f849486bb 0x6ea0dbc17f036d 0x5fc0dc41bb82fe 0x18462d986108373) (w 0x176a2ecc5b10bb1 0x5f40d045db8b62 0x67e0be819e8343 0x28120d1c17d0345))) (q (q (w 0x16a42e246af8cc2 0x170e2d485c28b8b 0x6b22e0c5a90b81 0xcd422641ad82ee) (w 0xd2e198834a889b 0xd921b3c33306cd 0xccc1b443658666 0x6360ba818c86d3)) (q (w 0xd222f9c5ab0be5 0x16ac2fa43498662 0x17c62d585f08beb 0x63a2adc5ad0ab5) (w 0x1ec4da418f82ea 0x197e32f8ab2936b 0x2802502c2eb153d 0x16c44eb4a0183c6)))) (q (q (q (w 0x7ae0f58ab493af 0x2b1a54fc16d1591 0x5f44ca4ab582da 0x244e0ba8912932b) (w 0x2a35fc6bf0015 0x1af400546b78d6e 0x1af637e81da8017 0x76a37ec6ff03b5)) (q (w 0x1cdc1d841db8e06 0x1c0e39c83b08dff 0xec239bc73d0761 0x1d041d847398e7e) (w 0x1cf63a9844c8763 0x113239fc74f0899 0x1d5422647418ea2 0x11363a6844c8e9f))) (q (q (w 0x156a3a6c7710ab5 0x1db42ad47518ede 0x1d4e3c8867a8ab7 0x19ea3aac7950cf5) (w 0x1e4c33d476d8f1a 0x1bc63c586f08cf7 0x1d82396c78b0e59 0x1e2c3be47618f16)) (q (w 0x1af63c586bc8edf 0x113237fc78b0dfd 0x1e2c2ad444d8f16 0x1ba63c786e88ab7) (w 0x1dd238ac78f0e29 0x1e3c35b47718f1e 0x1bf63c786fc8d6f 0x1d42381c78f0e05))))) (q (q (q (q (w 0x1e3c3b647518f1e 0x1b263c486c88edb 0x1bd2375c7890dd5 0x1e2439346f58f12) (w 0x1cc63c487308e4f 0x2a39fc7890e7d 0x1e0c0ed400b8f06 0x1cde3c1873683b7)) (q (w 0x1b42365c7690d95 0x1da436a46d18ed2 0x1b6e3b486da8dab 0x1b92370c7690dc1) (w 0x1da439446e58ed2 0x1cce3b487328e53 0x1d723a4c7690e91 0x1da43b3475d8ed2))) (q (q (w 0x1afe3b486be8ecf 0x1cf239cc7690e71 0x1c8c390473d8ed2 0x1b5e39186d68e43) (w 0x1b8a377c7230ddd 0x1c8c37d46e38e46 0x1b3639186cc8df7 0x1c42369c7230da5)) (q (w 0x221400f47118e46 0xeee1dd801e8e47 0x7a19ec33d003d 0x220c00f43398672) (w 0xcbe197801e8ed3 0x7a19dc33b003d 0xed400f433f867e 0xf061e0801e876b)))) (q (q (q (w 0x7a3bac81d003d 0x21b400f477d90f2 0x1e26429801e8f07 0x7a3c5c891003d) (w 0x222400f478d912a 0x1e46438801e8f1f 0x7a3c9c87d003d 0x20e400f479590ea)) (q (w 0x1e8e3d1801e903b 0xf1200fc7c5003d 0x1fb41e2401d803a 0x4e00983c48f8b) (w 0x1f1200cc0190789 0x201439143c5900a 0x157e0c1855e8e47 0xcba3b4c8030ed1))) (q (q (w 0x60c19f432f8fd6 0x1d360bd874c867f 0x1d422adc17b0ab5 0x1f7c3ba475182f6) (w 0x1df63fe877c8eeb 0x1e223c1c7f10f05 0x20443c547898fce 0x1e3640a878c8f17)) (q (w 0x1e423c7c8090f1d 0x1ffc3c947918fea 0x1e563fc87948f27 0x1e8a3e2c7e31039) (w 0x1eec00f47998f32 0x114c1aa833c803f 0x1e8e275847308f2 0x274a3f6c2d30fb1)))))) (q (q (q (q (q (w 0xe72402c27704ea 0x223240ec43906a6 0x23b40098019003a 0x214e16983209073) (w 0x18dc340825d05d9 0x21b62e386930d16 0x21c6288851b0031 0x176443ac20f0d1d)) (q (w 0x11e41f1865110f3 0x21f6275892108e6 0x26d40e481ff0345 0x9cc14648838366) (w 0x66413f8298910b 0x22462fb862e9113 0x225642485e11085 0xa62490c249063d))) (q (q (w 0x16944204ac7832e 0x169447d4ac99092 0x169447c4b1591b2 0x16944514b1791ae) (w 0x169446f4b199136 0x21e43454b1b8b42 0x2c76217854a90f3 0x19f423883e310f1)) (q (w 0x2c1258fc4eb124a 0xc9c35586ad0402 0x1994295830b0656 0x2c861a08476960b) (w 0x19d42ce85df0d3d 0x126c23a4b238c9e 0x2c9e20980b8964b 0x9f4594c0410529)))) (q (q (q (w 0x1c941a441eb83d6 0x111c22289d09657 0x1354074846693a3 0x2cbe10585d8965b) (w 0x1a3c14a8b3187ca 0x2cce323864d0d1a 0x265a59ac9af0519 0x265e349868f040a)) (q (w 0x68259bc67d0d55 0xa5414b80410416 0x2ce6349868f0ca6 0x7ae13e81eb052d) (w 0x97e12f825703dd 0x26a259dc1050d71 0x106c1d849a989f6 0x19dc34e4b3d882a))) (q (q (w 0x187a5a0cb3d167f 0x13ec59f4b438b76 0x150c4bc8626967f 0x2d1613c89d292f3) (w 0x2d1e2d485ab0c41 0x115c06bc11301ad 0x1ce43bc85c49693 0x2d3613d82a69697)) (q (w 0x3642314b4f820a 0x2d4e0aa8a1896a3 0x14f25aac4cf08bd 0x2d662678b5789f6) (w 0x2d6e332852b166d 0x25925aec665166d 0x190c1534b5f8b72 0x2d8e340868e96c3))))) (q (q (q (q (w 0x1c625b2c0950169 0x2d725b3c2dd03b6 0x1b625b4c52b0616 0x13445ab46d98016) (w 0x2dae24d847296af 0x2db607d80fd065d 0x1a3a5b7c36f0729 0xdac4874b7187ca)) (q (w 0xf94273883896e7 0x2dd633e89650d1e 0x26325bbc4ef12bd 0x11cc24680c901fa) (w 0x20e427385210996 0x203424d8b7316ee 0x2de6332867d089e 0x2dee29485231071))) (q (q (w 0x16225bec0db0d7d 0x1e225bfc5590bc2 0x2e060098019003a 0x1e325c1c63d0549) (w 0x2e1647a80130032 0x187a5c3c4cd08c1 0xc2c1944b898b72 0x2e3620d85429717)) (q (w 0x2e3e2d485ab0c3d 0x2cea5c8c3fb0c3d 0x4544b44b3b8212 0xc040ed871e92d3) (w 0xbc4194471f855e 0x268608a89a09727 0x1ac25cac2790c89 0x4544464b978cca)))) (q (q (q (w 0x86c34f4b998226 0xcc422f4b9b842e 0x86c3514b9d866a 0x1dcc2e14b9f842e) (w 0x2e6a5d0c5a90dfe 0x2e0e10b82151706 0x10945d1c6ff0e85 0x199c1b8848c974b)) (q (w 0x2ea60fb85c2974f 0xc41a486c10e55 0x126c2484bab8662 0x16b42b64bad889e) (w 0x16cc11889d8975f 0x8541554bb182fe 0x5b45c54bb3842e 0x1b6636c80f8976b))) (q (q (w 0x16325dbc52b10d1 0x8545584bb980b2 0x15642b64bbb8436 0x119c1a189d0977b) (w 0x16225dfcb9d08c2 0x1f625e0c3f507f6 0x15c5dc4bc385ce 0x2ea61e68ba89773)) (q (w 0x18d25e2c52b1201 0x15642b54bc78bee 0x37c06d84de9793 0x1cec39b86b90eb6) (w 0x2dae2278b6a9797 0x2f3614d86530d1d 0x16ac34e4bcf85ce 0x19e43504bd18b5e)))))))) (q (q (q (q (q (q (q (w 0x252c4794bd385ea 0x164a5eac8ef10be 0x2f662fb8bd786e2 0xe5a5edc5591771) (w 0xfcc34e4bdd887a 0x2eba5efc5010a82 0x158c3224baf8b52 0x2f8e022833897c3)) (q (w 0x4c00e80190ef9 0x113c24d895a97cb 0x2fa607e878a97cf 0x2fae17388111555) (w 0x123a5f1c17d17c5 0x2fbe0818bed89ee 0x15c25c0c8611701 0xf344f74bf1830a))) (q (q (w 0xd7c5f649ef8792 0x2fce28086a097db 0x21421286d30e95 0x16b42b543cf879e) (w 0x19e434f44258b52 0x11d41f084f28da7 0x2fde2fe89ce97eb 0x2fe617585cf12c9)) (q (w 0xcea5fdc271052d 0x1cc439d4bfd803a 0x30062fb859497ff 0x7400980190f21) (w 0x19542c94c039166 0x30161b885f7092e 0xe52603c64f0d61 0x111422f4c09869a)))) (q (q (q (w 0x303634086909817 0x303e5cc8b7b091d 0x2be24e5c9cb054d 0x2be61308259120e) (w 0x292a608c30b0d59 0x113c5d34c1384d2 0x177c34e4ba78936 0x305e1b8839a982b)) (q (w 0x306621584331071 0x1a3260dc3bd09e5 0xfc429e4c1d8d02 0x273c11a8b12983f) (w 0x166a610cbf916ba 0x173c3464c238bf6 0x2f8a612c1ef13b2 0x193c2ca4c278032))) (q (q (w 0x30ae1878b0e9853 0x30b628084fb0e71 0x30be28084fb0e75 0x2d52618c4b10a19) (w 0x745c24b55888a 0x14ac4544b8591ea 0x113c24e84729867 0x30de2958892986b)) (q (w 0x288261cc5f50c41 0x2a7c55a8a9d046a 0x10742a14a2182da 0x9640f74a9d89a6) (w 0x5f414a426184c2 0x2fe44834ab58302 0x30f613083249877 0x30fe24b86550b31))))) (q (q (q (q (w 0x2ff61b5837317f9 0x23a400e80190f1d 0x310e07d833a9883 0x1232622c44f1259) (w 0xe62623c36b0a52 0xf12624c99d06ba 0xcfc19d818113ee 0x272e17c89ca93ef)) (q (w 0x16642c98231036d 0x312e2da855e836f 0x31361cd803b0725 0x11d2627c35d0725) (w 0x2ca414b4c5181f6 0x314e11a860e9653 0x259262acb5d139e 0x1841ca4b7196e2))) (q (q (w 0xd4421a839498af 0x115c19e4c5980fa 0x31762fe85dc98b7 0x317e2e684ef1249) (w 0x1aa2630c0930169 0x30f2631c5ff061e 0x100c3084c3d83d6 0x2eee5dd831e98cb)) (q (w 0x1912633cb9d10d5 0x14ac3584c69896e 0x31b60c281c698d7 0xd9a5e0cbc10a81) (w 0x307c2a14c6f80b6 0xbdc0d482a4983f 0x31ce0d582a898e3 0x1c1438086bf1676)))) (q (q (q (w 0xfcc1f7858898eb 0x2d25e0cbc118ef 0xc8263cc0b7006a 0x6940e542438486) (w 0x31f60fd818c98f7 0x119a5ecc66517b1 0x68263fc34701da 0x12a433941a186a6)) (q (w 0x2dc01a808a9903 0x58451b4035816a 0x321604580b89907 0x1474643c4290aa5) (w 0x52c119809c9913 0xf9c045409d829a 0x2c405b8203007a 0x8ce203837e807b))) (q (q (w 0x1a2a1f3c4eb08f1 0x17dc57c4c8b8b8e 0xafc0994af98cc6 0x2b4e0318ad2991b) (w 0x20b2647c5c90c6d 0x2592648c8250b4a 0x17fc58383250c52 0x1084313462994aa)) (q (w 0x6861aa81a09927 0xe5a64acadb0aed 0x1c941a54c978826 0x168c4164c998d66) (w 0x1a4264ec8271937 0x13dc3554c9f8baa 0x328e2ae85749943 0x1dd20d0c1a108f1)))))) (q (q (q (q (q (w 0x18a2652c0fd01f6 0x8ec31046299876 0x32a60778460994f 0x11c2655c5e70d39) (w 0x197459b4cad889e 0x32c65078396995f 0x32ce0b6825f0645 0x129465ac35308e1)) (q (w 0x68625281a0996f 0x15b265cc4eb0d25 0x2d1265dc5590b3e 0xaac1538b4f0352) (w 0x10a462b8494968b 0x138c23784e90032 0x10e42a94c5786e6 0x12dc2304cbd893e))) (q (q (w 0x5e41524cbf8962 0xccc5194cc182ee 0x3bc2314cc3866a 0x1f0a662c331066a) (w 0xcc419a846301d2 0x11c40218472998f 0x332e330866a9993 0x332a666c15b0a85)) (q (w 0x9fc5f14ccb8946 0x46a5f1c29d052e 0x33460ad8ccf81ce 0x11da669c1670235) (w 0xbe44904be397c6 0x335e59687c299ab 0x330c4374cd990d6 0x3376139864499b7)))) (q (q (q (w 0x1f0a66fc337066a 0x332c66d4ce189aa 0x339627f8c8299c7 0x20da673c5ff0d59) (w 0x336a674c86b198a 0x2db42398ceb8932 0x13042638cc710d6 0x10e424f854a99db)) (q (w 0x32402180fe99df 0x1304263847308e2 0x33ce519886e99e3 0x21ac67581710a9d) (w 0x13146768837198a 0x126c6784ceb8982 0x3314661886b10de 0x2db45f14ced850a))) (q (q (w 0x20dc44782e719b2 0x1304263833119da 0x319a5f1cceb10e6 0x33ca670c86b19c2) (w 0x33ae19a83330936 0x33ac6784ced88e6 0x131c6708ced16da 0x254c43d4ce18982)) (q (w 0x15ac17c85a11126 0xcc444087eb0636 0x16e42e38877066e 0x1a3c34582c9041e) (w 0x254e26084c50992 0xcdc19885a50ad5 0x21bc285848099e3 0x224c3838b5d0ed6))))) (q (q (q (q (w 0xbdc17c82f3048a 0xb2418d832105e2 0x1fa419a83a70666 0x15321d6c3ad10fe) (w 0x21bc21d849f02de 0xc7c12487a11986 0xeb44a1889305f2 0x254c44384c1098a)) (q (w 0xeb64478ce110e6 0x222c1d681590f85 0xeb65f1885119c6 0x180c3d0c36d0b25) (w 0x66414e4be38cc6 0x198c2fb86a699c3 0xcd419989de99eb 0x2e561598b9499ef))) (q (q (w 0x7267cc66717ad 0x146c3564cfb885e 0xcba67fc5fd19fb 0x223a680c01d0026) (w 0xb4c1464d0389d6 0x341e1398d0581ea 0x2e72684c1971035 0xd4c23a4d0b899a)) (q (w 0x342c681886a9a1b 0x343e105819e9a17 0xa724adc66712b5 0x34241974d1185ce) (w 0x342406982969a13 0x34264478d1105ce 0x21aa688c51f0d59 0x342406c8b6d08c6)))) (q (q (q (w 0xe62684c331066a 0x14b43564d1386e2 0xf3a68bc5fd1a2b 0x4840a085430142) (w 0x33c40ad8973030e 0x133427585b910e6 0x141d3868f0d1a 0x223c662886b10ee)) (q (w 0x19d407388850592 0xcdc19a82730c8a 0x342441b81230f86 0xf3e6268c4e874f) (w 0x2bac21c849f0b9a 0x19f4174868c95d7 0x3246764c4f8baa 0x113c34782bf0266))) (q (q (w 0x330c4378cc510d6 0xcd433a86449a33 0x1bac0c74d1b866e 0xb5c05080850d9e) (w 0x48414689910a86 0x13ac439815b12e6 0xe840028d19099a 0x1f0c07385610246)) (q (w 0x9cc662886b1a36 0x17842d185888143 0x284447412390f6 0xeb46848837074e) (w 0xe8613989308143 0xe9e661849f10dd 0x330c437849f15dd 0x342607484629323))))))) (q (q (q (q (q (q (w 0xcc419a849910d6 0x124433381229a33 0x330c43785191a32 0x33ea091c3370666) (w 0x33ee345854b0b9a 0x33ec26684eb18cd 0x146468c84910c8e 0x48c4438cdb1102)) (q (w 0x33c06a89911126 0x26461d6888f0f86 0x290e4288a430635 0x224c61b8ceb1251) (w 0x2cb44358a4305f2 0x5641988cc310de 0x15744e24a4390a2 0x34761a9857a99f7))) (q (q (w 0x1f0c4c88a4310e5 0x33c06a80c90142 0x24cc3e1499181a6 0x264441b8a4384e6) (w 0x33224c8c0a110a2 0x113c66d4d1f894a 0xcbc2758d1f1a43 0x348e663886a9a3f)) (q (w 0x347e4c8888f1a3e 0xa5a66bc33119ad 0x9cc4994d2596da 0xafc69288371267) (w 0x21441d681330586 0x347c4398cd710d6 0x2863e180a11322 0x2c4c5b8852d0025)))) (q (q (q (w 0x4cc0f081e7057e 0x19f432e88810fd6 0x36466941e1865e 0xddc2af835b08ea) (w 0x14a4248848d0206 0x13bc099801314f2 0x198424e844f1992 0xcbc4408cf710de)) (q (w 0x1a3a0f0c1e11126 0x3324328855f991a 0x264619784a709d6 0x21ca68fc2d30635) (w 0x11920f0c99103c2 0x1196198833501ea 0x11962328b29106d 0x1192692c67d18c5))) (q (q (w 0x4cc162868f099a 0x7844358c8d0f86 0xcbc050888b075a 0xb0c09941e190a2) (w 0xc9a0f0c3ad03c2 0xf9422d84f102e2 0x127448a886e88cb 0x21cc0ad80e70ce6)) (q (w 0x20dc232886b1322 0xb04594868f0d1a 0x4cc16182bf058a 0xeb419781e10f86) (w 0x124a0f0c0a11116 0x20da161c491080e 0x127424842c5852e 0x3bc48a44658cc2))))) (q (q (q (q (w 0x3236662886a9323 0x12842784d27986a 0x354294849108ca 0x220400e8661019e) (w 0x32414b88371a4e 0x33141624d2781a6 0x34c0648c3510d6 0x13342778c6681a7)) (q (w 0x34e66d8d2701a6 0xc6a162c4ef1869 0x56461b8d2785f2 0x33c06a84910f86) (w 0x21ca61bc6610592 0x30dc250849d19b2 0x245261bccdb0662 0x14a400e4d2982b6))) (q (q (w 0x29cc4358465058a 0x20dc1398cc310de 0x30dc42882e70f86 0x35406780d30592) (w 0xeb444081e10192 0x11ca050c0a11116 0x28444740cf97ea 0x34e27484788143)) (q (w 0x12420f0c16f0aa5 0x123a162c48d00d6 0x13b400c811506f2 0x6d4206861086f3) (w 0x125a1d6c5990b26 0x12843354465822a 0x15d2539c6610943 0x31941cd4bf58b8e)))) (q (q (q (w 0x34ae28e854a986f 0x34b63538c530d55 0xd4c2b94d2f8cba 0x34ce13386349a63) (w 0x2dda592c44f1649 0x282a69ac44f0936 0x34d44474d3782ca 0x25a426285290032)) (q (w 0x7ba262c8810936 0x22043f5893b15aa 0x1a04264813295ab 0x335c262886a8993) (w 0x13160508cc310de 0x123a66bc52912d1 0x6cc56c4d398936 0x157a56cc3750aba))) (q (q (w 0xba4347455f8992 0x4540b8813115aa 0x5428c84c90abe 0xb0404d81508993) (w 0x13b40998019022a 0x26e26083790a92 0x5444085190992 0x5428c809a8583)) (q (w 0x26c00a855e8137 0x48c443409b9102 0x564577889312a6 0x214404d84c70f86) (w 0x1f0c68c81150582 0x191c32882c48137 0x330c04d886e8247 0x338c44584c510e6)))))) (q (q (q (q (q (w 0x2b7c349409b8142 0xb0616988848143 0x25a21bcc1590635 0x223a262c519093e) (w 0x147c2a8409b8136 0x152613286368993 0x18b22afc1990531 0x171c4474953845a)) (q (w 0x2b5640d81990aea 0x21aa56fc35308f1 0x2b5432a8cc7196e 0x346628b854a95ab) (w 0x95435e82ad03dd 0x63431886e704ba 0x16e40fd85df0442 0x15bc2b585890b1a))) (q (q (w 0x305c43d85a11036 0x1fac1998cc310de 0x1443f87e91102 0x10e414283370662) (w 0x2db422984728fd3 0x1ec69dc32f1a46 0x2b5443b87e90076 0x34ea01dc81b074e)) (q (w 0x206c1ce807b00fe 0xee1d384390076 0x9823f4cba710f5 0x646804ad58d02) (w 0x30762e38c1c9a03 0x340201dcd0b0075 0x8ac3194d019102 0x34ee10885da9a17)))) (q (q (q (w 0x15da69ec4531a19 0x315c2384d3f8aba 0xccc5b68cf3089e 0x275262bc3351102) (w 0x34341f384e90caa 0x21ac1a98c5708f2 0xec1d38881198e 0x3484580888e93ab)) (q (w 0x348628789aa99e7 0x2e9c4498b7f10f5 0x348400c851516e6 0x11ac661886f111e) (w 0x2db462b834d08de 0x26c440833319e6 0x275443b85a5074e 0xee691803b110e))) (q (q (w 0xbe418c43a799d2 0x1a3c164893093ab 0x337c33a8273111e 0x340c01d88370f86) (w 0x346c348403b874e 0xe9e13988850592 0x11c4498c6510d15 0x166a62bc3db07be)) (q (w 0xa9a66fc66706e2 0x33ce1398ce985f2 0x147c0f04d03821a 0x346e10785da83c3) (w 0x12ac01d86731115 0x120201dc03b1116 0x18ca6a0c3350666 0x16e440d85df04ca))))) (q (q (q (q (w 0xccc2d0856b0b12 0x338c44583370662 0x307413086369a87 0x21ec6a188770b8e) (w 0x14f420984f7174e 0x13343e1815b0a86 0x330c43788810fd6 0xec4398cc710d6)) (q (w 0x351621586349a87 0x9840f78d478c02 0x1a042e785cd1a02 0x350c34786930cfe) (w 0x18ba6a1c8810fd6 0x352e31b8d498806 0xb9c41b83a10f85 0x21444478d430592))) (q (q (w 0x21cc0ad87c29a87 0x33ac6224d4d8076 0xc6a6a7ccc710d6 0x9fc06b4d518592) (w 0x26c5b68d4f065e 0x35e663886b089e 0x133427b81230995 0x10ac2a185411a02)) (q (w 0x1ec4ce839b0826 0x21cc04d8ceb06e6 0x331c435844f0076 0xec4398d4302ce) (w 0x26e66d881b01ae 0x26c41b8a431a85 0x4844e085428137 0x11c406c84cd01af)))) (q (q (q (w 0x33ac1a9844f08ea 0x330c4378d4d1a46 0x1502091c03b10e6 0x1dc247842109ee) (w 0x46c09086cb0206 0x6341b9815b0dda 0x20dc6758b6d0f86 0x36423183a710d6)) (q (w 0x16e40048005066a 0x330c4378cf10b7a 0xec439856f111e 0x221c2d28331066e) (w 0x222c09188770136 0x113c676400599c6 0x33640028cc310de 0x16198803b10e6))) (q (q (w 0x14f45bf84f70fd1 0x1f0c5b9815b1126 0x34d422784e71a02 0x142668c6719d6) (w 0x1694661888f10de 0x26c443812310ee 0x222c01d88730666 0xd4c1c9400599c6)) (q (w 0x18ba004c36b0856 0x58418d403b8c02 0xcc42d0856a8137 0xdcc6244123866e) (w 0x1b2e1a98cac874f 0x1fa622a85230921 0x15ca4e0c4550921 0x343c2b94a438caa))))))))) (q (q (q (q (q (q (q (q (w 0xe725b6c6550aee 0xbc418c4c678872 0x330e33e8c8a995b 0x2492663c4eb08e1) (w 0x13dc2a64cd989d6 0x338e266869099b7 0x2fda675c5170d4d 0x8240cf4bf78a36)) (q (w 0x4b609682c699db 0x3172678c07d0729 0xaa262ec3b3085e 0x743c14d01923e) (w 0x343e45080190026 0x123c248837d18b5 0x2f44e94c5b8cce 0xa9463882a905e6))) (q (q (w 0x348e116861093a7 0x6646a1c27d0529 0x25c612889709a9b 0x353e0d882550395) (w 0xd726a9c4430909 0x164a6aac04308de 0x12c41d84d578cc6 0x199c5f34d5987ae)) (q (w 0x17dc331859a97cf 0xbf417f89829ab7 0x357e022819e9abb 0x2c1257bc42d15ed) (w 0x3dc3604b0582e2 0x31c53a4d6181c6 0x139422a8d2094eb 0x19443258aae9a43)))) (q (q (q (w 0x10a421880189ac7 0x194456086909acb 0x247c1534ac18caa 0x7ba6b3c10d123f) (w 0x1a3c345820f057a 0x35ae07387d49ad3 0x310647480131881 0x35b602080370385)) (q (w 0x2212402c8050519 0x13a44af4d6f88ba 0x35c625c875492bf 0x8de11b840f0c1d) (w 0x444154805b0909 0x35d61f783689ae7 0x26f617c84ff1379 0x26c26bbc4ff1209))) (q (q (w 0xbc418d4d798956 0x2b1e07e8ac69af7 0x46a622c49b1889 0x5942a04d7d82b2) (w 0x360627b84829aff 0x120a6c1c7310f01 0x5dc4e1495d92ba 0x145c59b4d8582f2)) (q (w 0x204c1788d878cca 0x5e40bb89c31982 0x362e32c82989b13 0x363627685d90d19) (w 0xaa46c7c10d0fe5 0x36260bc81771b12 0xb9c660817115d1 0x204a574cd890fca))))) (q (q (q (q (w 0x19743f7810d1aee 0x332c33684a90fe6 0x1fbe57487f70ce6 0x1fde227849b1a19) (w 0x2ba666082f116b5 0x29526c4c6551389 0x364e2fb8d918cc6 0xbc44098b5b1b1d)) (q (w 0x2d6e0bc81770552 0xc9456682651879 0x30f6400817305ce 0x33025adcb5b1981) (w 0x2b541924d8f85e2 0xb9c4008173187a 0x36143f24ad59b1e 0xc9256acb5b15aa))) (q (q (w 0x5cc6a689711b1e 0x1a325adc2e71002 0xbc42dc83251332 0x1fec2d28cc10ada) (w 0x5d4400817316b6 0x202c56a880702f6 0x5ce3ee82e70fde 0x204c0868ae90fe5)) (q (w 0x5e40bb89c30552 0x1a420b9c1730fca 0x13342dc81778592 0x5a42a186270642) (w 0x2f5a0bdc2490842 0x1cdc3a047dd8aba 0x1fbe27b8aa28fcb 0x203a3f9c4a70ce5)))) (q (q (q (w 0x19744e3417382e6 0x20060868d768ff7 0x308a403c6630d55 0xb7c6a6480b8362) (w 0x204e0ab8120901f 0x1ee24ccc35308ed 0x17f46a247b981ce 0x6cc1ba859895ab)) (q (w 0xfa410885d895d3 0x2e362698b8c96b7 0x1f840ba8179051d 0x1b3459e417582e6) (w 0x364148417980ee 0x2a82611c2c917af 0x10042aa4aa184a6 0x330627f853c987b))) (q (q (w 0x27fa6a2c3cb09bd 0x1ee40ba49ff89fe 0x15520b9c1730fc2 0x277a0bac439094a) (w 0x1ee65ef83ef0c76 0x1f8627b84130a81 0x184a6c2c2050bb1 0x363e31786370806)) (q (w 0x36562e684370c6d 0x2c02050c4ed0141 0x1c926cbc44f0932 0xcdc3a6472d8e5a) (w 0x156e19b855a8e9b 0x34ea19bc3370ea1 0xf846aa475187d2 0x187630e8ba89a77)))))) (q (q (q (q (q (w 0x2072365c49b0d95 0x1684579481d894a 0x2ea62d08ab095e7 0x2ed25edc5a117b5) (w 0xf7462b426984d2 0x2624d8008976b 0x1e8a62bc5a91ab1 0x167c5bf47a3894a)) (q (w 0x30163328c0496ff 0x31725dec5a11779 0x3444143bf877e 0x2d2e2d48b4a9107) (w 0x2c8a62ac66518a9 0xecc60d4b238c8e 0x165c324859a9837 0x166e03d88828b2f))) (q (q (w 0x3082441c3cb13dd 0x10c62449ef8cca 0x2043d94c218732 0x1ec4464c49905e) (w 0x134c1d84c5d905e 0x3945be4d55899e 0x746134b7d82e6 0x35660c5828e984f)) (q (w 0x1a2a64cc1731931 0x34945894d99970e 0x13fc434865d17f2 0x366e43087e709ee) (w 0x366c6cec10d1209 0x128c42b84ab10b2 0x1a4a4a0c6691282 0x25043394d9b87c6)))) (q (q (q (w 0x367e21c85509283 0x368615782b10549 0x86c10b89eb0b15 0x368e086811c93d7) (w 0x31926d2c67d100d 0x23445f24c65845a 0x173c175869297cb 0x10e4252854a9b4f)) (q (w 0x36ae08384829b53 0x36b638187630a15 0x125a621c0fd1885 0xaa26d7c66508aa) (w 0x1ac26d8c10f04f6 0x16cc5524db38c0a 0x1e62552c6630b3a 0x1ebc00c8013003a))) (q (q (w 0x30f661e854e9b6b 0x36de25984b70a71 0x36e610a82210c49 0x331a655c63b1955) (w 0x146c2a84dbb8932 0x7dc5a54dbd8852 0x1d026dfc61f0c4a 0x58c1214dc1896e)) (q (w 0x184032848e8487 0x14640898c5a9b87 0x260a007c01b001e 0x15bc2b683d30b7a) (w 0xdc45544dc582e6 0xd546784aa98cce 0x19dc281869c99e3 0x372648d869e9b8f))))) (q (q (q (q (w 0x118a6e5c73506d1 0x9d44854345868a 0x21e42ea868a9217 0x373e32a84769b9b) (w 0xf2e2a083cb0a79 0x2a359c1730d65 0x5cc35b400b82e6 0x27460b989d08d6f)) (q (w 0x1ae2360c1730d81 0x5cc35f46b982e6 0x1c160b987048d7f 0x1c02383c1730e0d) (w 0x5cc35e470182e6 0x1bf60b986fc8d7b 0x2efa0edc17303b5 0x5cc4c14bbf82e6))) (q (q (w 0x2d9e0b98b669307 0x1b625e5c1731795 0x5cc5d546d982e6 0x1c7e0b9871e9757) (w 0x31d259dc1731675 0x5cc5a24c7582e6 0x274e0b989d2968b 0x20126aec1731ab9)) (q (w 0x5cc6b0480582e6 0x1afc37c81ac82e7 0x374639b875a9ac3 0x374e4568cfb115d) (w 0x63a6eac6bf0e09 0x7fc3184dd78dce 0x1acc36241ff8416 0x1afc37646c580ee)))) (q (q (q (w 0x376e32e89ce9bb3 0x1e526eec5050d45 0x230c00e80130032 0x1734219862c9bbf) (w 0x378e36083b09bc3 0x379615486410b15 0x379e0d482ff13d9 0x10e46f4c5c70c6d)) (q (w 0x366e1f08d9a9bd7 0x1a34349867f09e1 0x72c01c81c49bdb 0x37c607387c69bdf) (w 0x37d61468df381de 0x165c50ec17f1439 0x35426381329bef 0xa34017891281ab))) (q (q (w 0x79c17644c78516 0xdf42cc4df983ba 0x1cea6fdc6670366 0x17c26fec4fd09f2) (w 0xdc1ca421b8436 0xa9a6ffc35508f2 0x380e1398e01821a 0x3816266869311e1)) (q (w 0x16c42d984390c59 0x38162d88e049c0f 0x34c62da85b11a61 0x38262d885b70d19) (w 0x165a705cd3111a1 0x1cc41b44e0d86be 0xdf42324e0f8e76 0x384611081ac86fb))))))) (q (q (q (q (q (q (w 0x384e2da85b319f1 0x150a70ac64d1651 0x47270bc15f09aa 0x2e8c2114e1981de) (w 0x371c27f8505079a 0x1784578895d0c4a 0x325a5d1c8810b4e 0x1a6c1554e1b86be)) (q (w 0xa3407387d29c3b 0x1a3416482731c3f 0x16dc2d888f11c43 0x23c45f58e089c47) (w 0x388c4238e2583d2 0x46c06c89989c47 0x38a60b285429c4f 0xee425584a909e1))) (q (q (w 0x4346804e2b8786 0x372e3608dca9c5b 0x22cc2ca8a670b25 0x299e2d985b519f2) (w 0x357e2ba8d5f0ae5 0x1912099c0c90265 0x13342a14e2f8d32 0x38ce27886909c63)) (q (w 0x38d61cd843b04dd 0x38de02180c90675 0x38e627f810d1395 0x1f4a71dc3f11bc5) (w 0x16dc3454e3d82c2 0x259c2ba4e3f8b62 0x16c40f681e911a2 0x28b415249678b6a)))) (q (q (q (w 0x390e4e788f09c83 0x532722c5b30cc6 0x554081829d0266 0x275418f82ab0592) (w 0x391447a831105f2 0x7b40f481a5037a 0x2184415823b0786 0x2d8451941339c46)) (q (w 0x22cc17c814d821a 0x198c333835f11ea 0x16cc09985950b2e 0x4ce71188610b6a) (w 0xc640f6c2d30fa5 0xc4671188610476 0xbe447a86630d61 0x2d862d985b705e2))) (q (q (w 0x2d840998311108d 0x36ea099ce2310c2 0xbe44c94b61889e 0x1bf24c9c66311ea) (w 0x165a6ddc6f303f2 0x273447a4e458b66 0x16cc72281a51aae 0x13dc71188610b6a)) (q (w 0x16445334e458266 0x264c2ca45919c8a 0xd7c1b888b30b22 0x16cc09984f71c8a) (w 0x4ce71188610b6a 0x260a2c8cafb1c69 0xf340fe8c7718e2 0x1b4c31e86390cee))))) (q (q (q (q (w 0x178448b8af10c4a 0x8ec44085a70b46 0x218417c813311ba 0x5743e949939c46) (w 0x264c47482670f5e 0x8ec17c89d5063e 0x2e8a4c9ce2310c2 0x1a8c31c858908fe)) (q (w 0x23a42d185e1122e 0x237411d87af04ce 0x5643e94a678266 0x434556811a9747) (w 0x388c43082c9062e 0x59c68888c29c6b 0xc8471188610b66 0x193411d82f11c6a))) (q (q (w 0x264c47a86651166 0xc7a688ce2310c2 0x8ec6888e459746 0x1d4a688ce2310c2) (w 0x112c24186450972 0x220415481ab0d72 0x169c0ed87010ab2 0x44415189d28ea7)) (q (w 0xbcc0c3818b0ea6 0x169c18c828b051a 0x9cc638823b1102 0x388c430813311ba) (w 0x1d4e711886103da 0xa2a4e9c4cd08bd 0x23442ba818503da 0x344442382730ea6)))) (q (q (q (w 0x264c47a86651166 0x388c43085b50b62 0x15d40c289da9327 0x21842da85b103da) (w 0x7b44304d119c46 0x104c4f04e479c46 0x16cc133862d0f5e 0x278671188610b62)) (q (w 0x16dc17c8c6b11e9 0x23d2635c2f10b66 0x31ac18c4e4993aa 0x21844c9823b1c8e) (w 0xbe44304e4b9c46 0x22cc18887531c46 0xc4668888d11c96 0x8ec3a9ce3d0641))) (q (q (w 0x147c4618e2310c2 0x264c2d985b70d62 0x388c430823b195a 0x388c430823b1c92) (w 0x299c72188f4995b 0xc7c6b3816309ee 0x218411d85b31c6a 0xbc0c64a679c46)) (q (w 0x38d60c281c89a23 0x13dc28f85411185 0xbe418b88f50d62 0x390e2d985b705e2) (w 0x32b453382711c01 0x264c18888471166 0xd7c22484809c03 0x1ac41cb873909ee)))))) (q (q (q (q (q (w 0x1c1447a841318ee 0xbc417982f91c86 0xd041e981fd1c02 0x16dc71a856f0ada) (w 0x156444085a70b66 0x32b4533827118e2 0x4cc46e89670b42 0x21844c98311108e)) (q (w 0x1c8a700c8b31c46 0x9fc7008acb00f6 0x22cc65682c914ce 0xc4618888471326) (w 0x1c8e0fc81fd0ad9 0x299e7118ba310c1 0x218411d8c6b1c89 0xc4618889931c46))) (q (q (w 0xa524c9c66511e9 0xbe44c94acb84fe 0x8ec18f899398d6 0x382a5d1ce2310c2) (w 0x19946754c6b8b42 0x15b2656c5b30b6e 0x268c4764ceb830a 0x12ac4764e018622)) (q (w 0x128c4594e0b8622 0x388c43088c31c72 0xb2c16887069c6b 0x23d47058e349c87) (w 0x19cc18888ed1c02 0x1cd2188c31111da 0x15d41ae4e018d82 0x382e2da85b10772)))) (q (q (q (w 0x16c42d9843f0c59 0xd8c0888ab8887f 0xc46188882a9573 0xa5271ac167063d) (w 0x38f44614e4b8c9a 0xb245674e4d893e 0x6e2567c5b10b6e 0x15d20dcc063037e)) (q (w 0xc442da85b1037a 0x2bcc1af8590837f 0x69471181e3094a 0x237418881e90372) (w 0x20ac0df88d10266 0x393e38387868b23 0xabc39182250be6 0x5a430a8321063e))) (q (q (w 0x7a40f187af04de 0xfdc2ac823b0b4e 0x16444618af31562 0x23446358e2310c2) (w 0x4cc46e882b037e 0x2a22728c311034a 0x7b4423829504e2 0x22cc0b383210592)) (q (w 0x6f40d2823b0936 0xc444158e2310c2 0x143423e864483db 0xc743b182b9056a) (w 0x12c416487031306 0x16dc2a1854112f2 0xfdc11d88810b4e 0xe6c2098ab10bca))))) (q (q (q (q (w 0x23c42b585bb0b7a 0x6e40f683990682 0x230c579835f03d2 0x31ac71188610b22) (w 0x99c4748311034a 0x6fc46885591ca2 0x38f409988dd1056 0x388c43085911186)) (q (w 0x12c41eb8ba0856b 0x15ac2a1854103f6 0xe6c1a084130ade 0x22040f681690732) (w 0x17ac2ac81e90372 0x99c3d78af306be 0x218455885e111d2 0xc440d28c6b1c46))) (q (q (w 0x237415a81bf11a2 0x2bea0f6c82b0266 0x23a40f688c3094a 0x2ac457985e106be) (w 0x6fc63588d1056a 0xc440dc81a51056 0x7b609988dd03d2 0x382a15ac1bd0af5)) (q (w 0xad60de82b506ae 0xad20dfc1bf1055 0xad60f683110b62 0xad4135843f04d9) (w 0x9ae71181e903c6 0xe5c1ae800d0375 0xd7c703826f0876 0x78c13588d115e6)))) (q (q (q (w 0xc440dc81a50772 0x7b409988dd03d2 0x2782135ce231186 0x8ec31388e91c0a) (w 0x23740df88d10b42 0x9b6209826b0266 0x2e8415ac5e51305 0x1d4a18ec8810b4e)) (q (w 0x2184135823b1c8e 0x38f4135443f9c46 0xc722c8ce2310c2 0x150c39182af099e) (w 0x104c2c88321063e 0x15bc1e98341072e 0x7a40dc823b177a 0xfdc2ac81ed1142))) (q (q (w 0x1684579835f1562 0x2344711886104d6 0x69409988dd037e 0x9b41cb431d8622) (w 0x7a40dc83410ad2 0x6fc4688af306be 0xc440d2813311ba 0x22cc7268ba284db)) (q (w 0x6e4610826d12c2 0xd7c0f688a103d2 0x2344711886115e6 0x69409988dd037e) (w 0x211c14e80d9063a 0x4ce18881bd087e 0x8ec09982c90ea5 0x20ac711886104d6)))))))) (q (q (q (q (q (q (q (w 0x6e60b383208267 0x19b4567865d1c91 0x23b471188610476 0xb2419041338266) (w 0x1a2a0dfc691037b 0x16c42db88f11c56 0xbe435141ed8ce6 0x9b60c2829084d7)) (q (w 0xc462de85bb1305 0x387a18ec44108c1 0x16cc317443f8592 0x380a2c8c1330b62) (w 0x37463a475385e2 0x1644474497981d6 0x23a659d87008b23 0x1d3a4f0c041033d))) (q (q (w 0x31f42b54a898d82 0x4144894acf8ade 0x17ac34e4af38212 0x2f6c35f4ba38a02) (w 0x31ae0778b349843 0x2a1263ec2f50da5 0x56c3e94a85893e 0x41c08586c09c0b)) (q (w 0x382e6ce88a09c0f 0x382c70fc4eb1c7d 0x388e47888c31c17 0x243416481710651) (w 0x387c42388a11c57 0xbc44c988611c4a 0x1a4a71ec8f10266 0xa342668e3f8592)))) (q (q (q (w 0x3bc4848a2d08c2 0x387c47a88471142 0x39144308cad1c4a 0x16c471188b31c7a) (w 0x23c2711c8f11186 0x15c0d64e0b9c16 0x1bf43798e411236 0x1a843518bd30bc2)) (q (w 0x164411f82450b4e 0x38f665688f51326 0x228409982f11c55 0x7d44c14e2b9c3e) (w 0x19e414685e707a2 0x1a8c23184610cee 0x38ac48486a1145a 0x211c45080ef173e))) (q (q (w 0x38f44308e251c3e 0x382c4598cad11ea 0x164444085a71c46 0x23725cfc8f11186) (w 0x2cf42a04e0b9c26 0x38ae0fb861e9c47 0x2f2a71ec34112c1 0x47c2248415004a)) (q (w 0x14f42a083cb0236 0x3814243848300b6 0x164444085a71a02 0x287a722c10d173e) (w 0x15d442388a1030a 0x169446889671a62 0x20ac2da85b111a3 0x259e0f688ed0b22))))) (q (q (q (q (w 0x46c5e080ed1795 0x22042d3853d0796 0x1624151805b1c0a 0x2a8c31c86770b16) (w 0x384c46e85910bc2 0x2e7c4b38e451166 0x16dc33286a891bb 0x332404545b38b66)) (q (w 0x2040b6849b0172 0x282c26684130f5e 0x3814227853d0a82 0x16cc47a88dd1142) (w 0x3914459899310c2 0x4cc1dc81e305e2 0x23765cf85911056 0x5da4b3ce451165))) (q (q (w 0x59c29e831b099a 0x23c45cf85b10b6e 0x266c705417791ba 0xc2c2d94b9f8b22) (w 0x21845cf85b391ea 0x5de46e896702ee 0x137246ec0e90fa5 0x1b243ad807702ae)) (q (w 0x1441e8873b0e6e 0x258449383f50052 0x354c65f89151b46 0x5dc44085a711ba) (w 0x387c45048dd821a 0x237646188f111ba 0x21847128e21108d 0xc6c1648e0892cf)))) (q (q (q (w 0x259c47a82f9173f 0x32b42d885b714ce 0x230c47888dd1166 0x3b402886b89187) (w 0x2454519811f01be 0x169c2218dfd021a 0x38ca46ec1771102 0x16c41e183b90b6e)) (q (w 0x264c18d82c90a5e 0x2e3446e88b302ce 0xf0e22d859102ce 0x30bc6ae8b3b054d) (w 0x5dc28088810b4e 0x7e401385b312cf 0x25cc1398cbf0242 0x389442380ef121a))) (q (q (w 0x299c5c688dd1166 0x23c40bb83c310c2 0x297a1e1c5911186 0x16ce0868051009e) (w 0x169c6fe86c900ed 0x169e01281771102 0x106c2a184d70fa5 0x5ec2d985a68d93)) (q (w 0x434430811b023e 0x381436485b71c4a 0x169e2c888f11186 0x1b267028993173d) (w 0x204496816d1909 0x104c21087af0936 0x2fac34884cd0a86 0x22cc22786c910c2)))))) (q (q (q (q (q (w 0x7a42db81e30b4e 0x20ac09985b10772 0xf0c4508e050b22 0x31ea099c8c311e2) (w 0x78e08f82a900e2 0x106c16b802712cd 0x150c442812112e6 0x23d426680e709f6)) (q (w 0x10fc4b286910fa6 0x3814099884704e6 0x16442d885b71186 0x16c446888f102ee) (w 0x16440f688ed0b6a 0x10ec2a841339056 0x31415b812882ef 0x6b437e86f283d3))) (q (q (w 0xbec17a870483db 0xbd655d8916856f 0x245a1dccbdb1aa5 0x69415543c38cf2) (w 0x164631c858a887f 0x2ae22d3c5e11546 0x8942c545b18356 0x104c1ca45b5843a)) (q (w 0x341432189f88b6f 0x19e033814a8d93 0x71a3d7c1a513d9 0xfc431247d38346) (w 0x58c490482b87f6 0x21867008d74908f 0x381c36083630909 0xd2c2588c0a9103)))) (q (q (q (w 0x1912450c72b0762 0xd8c1dc48b3896a 0x1cdc3ad84dc8773 0x102c048837e8eb7) (w 0x12b2205c397016e 0x12b61cc83970872 0x117a461c0e90f79 0x2d12468c3b10686)) (q (w 0xb9c3e048dd85ee 0x46c7038d5491db 0x110c230853309fa 0x23d638e830091e3) (w 0x7a24b3c2e71671 0x1dc5a7827b02ae 0xec437186cd0d82 0x32fc1e883470b66))) (q (q (w 0x118423189151b46 0x24142218a3307ea 0xc2c6d241e9821a 0x20a446181e88d9b) (w 0x187c47346e39036 0x297e2c286449327 0x3262533c2f90d3d 0xa464c4ab987a2)) (q (w 0xfd401489dc9577 0x4825a2c485023a 0x23c42998b9f8052 0x23c6221846308c2) (w 0xf444828cbf1689 0x2d16221846108c6 0x20a440d8c7b821a 0x161c15546e38dc6))))) (q (q (q (q (w 0x150a656cdc9190b 0x230c3714d318792 0x354e0ed87188dc7 0x59c2a14d7585b6) (w 0x380621c83929b4b 0xcb24dcc9b90b2d 0x16e45f84e0585ce 0x19125e6c693179a)) (q (w 0x187a5f8c5af0b5a 0xec2704c3ef07ee 0x1a8c35083f70cee 0x384e2f486a29c17) (w 0x387e33c82af0d41 0x187a710c5c70af5 0x2ae42314e258b0e 0xacc3aa4ab988c2))) (q (q (w 0x1a242bc44b5896a 0x391615c86449c67 0x21225eacbd51089 0x213c420884d1986) (w 0xb241368b109c8f 0x3936164826c9c93 0x39262e38e4912f9 0x2c3c4e782bd1309)) (q (w 0x15cc0be82070c92 0x19f456685c71c42 0x19fc5c249858266 0xfe01f8cec961f) (w 0x3002676c10f0189 0x15ca600c6630aba 0x18144e74e518c9e 0x43c5a64e538cc6)))) (q (q (q (w 0x39560188dca969b 0x241a72bc55d0ae5 0x4cc0f749078266 0x24ee099893a83df) (w 0x17724cac1331329 0x4cc56145dd8266 0x2a7e0998a9e9587 0x2c1a57ec13315f9)) (q (w 0x4cc4ec4b078266 0x2c4e0998b1293b3 0x265a009c1330025 0x4cc12f49978266) (w 0x66099801884bf 0x21c200ec1330039 0x4cc4f748718266 0x30960998c2493df))) (q (q (w 0x2882314c1330c51 0x4cc1304a218266 0x30ee0998c3a84c3 0x2ff257cc13315f1) (w 0x4cc6594bfd8266 0x35a60998d689967 0x35924b8c13312e1 0x4cc6134d658266)) (q (w 0x37de0998df6984f 0x210a099c1331439 0x1b3641a884f0d9a 0x2faa50ec29f0c89) (w 0xc2c35683270c0a 0x396600987c497d7 0x1c1272dc3f51b59 0x10c42ec4e5d85ee))))))) (q (q (q (q (q (q (w 0x25442a5868b0872 0x743c549518cfa 0x10a46b280131cbf 0x643c94e618862) (w 0xec2731c013003a 0x2e7406f83431102 0x110c63f846108be 0x399e04083949ccb)) (q (w 0x39a63e0816d0f2d 0x1f6a735c5ff1555 0x28c42304e6d81d2 0x3bc4264e6f8886) (w 0x9cc6b94e7188c2 0x2bf273ac1731ce7 0xc9273bc26514de 0xb944834e6b9cd6))) (q (q (w 0xc9a172c32b065a 0x94412d8aab120e 0x66464a42e585ca 0x39e60b887ca992b) (w 0x396273dc0e90f95 0x241a72cc01d0032 0x39f6193832d04b6 0x172e0ca85cb0af5)) (q (w 0xcaa545ca8b109d 0xb9c5fd4e7f860e 0x399472a86cd1ae6 0x110c086845f090a) (w 0x2fee06f80d9000a 0x2fec739817311a1 0x13e449380050886 0x5ce27b8e6f09fa)))) (q (q (q (w 0x39e450687bb133d 0x5cc49380e901b2 0x33843e641739cde 0x3a450682e711a3) (w 0x5cc49386e301b2 0x9f44b841739cde 0x2ad414e8297132a 0x30ec4c5499585ce)) (q (w 0x4c00e877497f7 0x241c4b8832a9877 0x338673e82e905c2 0x2fee1738ab517f5) (w 0x265c40786811b19 0x25dc1288a0512e2 0xe624cbc2e71c0a 0x29344934d738102))) (q (q (w 0x318c589417382e6 0x39561878ce69b1b 0xc3c0f74e6593b2 0x39d62218e749cdf) (w 0x47c36080510909 0x110c0b380df1c0e 0x2e7427c84fd0762 0x2e76221845f0062)) (q (w 0x117c5ce83c91b49 0x5cc5cec9270886 0x381e64a88d69b4b 0x28ca73ec0051b59) (w 0x369473e8e8187ea 0x39841cb4e7d8886 0x4341a0811f00e2 0x1c02741ca3306be))))) (q (q (q (q (w 0x2041cb48dd91ba 0x28cc1af83411cc2 0x232474181630f6a 0x39f4257844308be) (w 0x36966d281730dc6 0xd0c1a080d91c0d 0x3694418844308be 0x6472f4da5924e)) (q (w 0x7cc18c4e078026 0x6b272fc28b098e 0xb443824e7d8b0a 0x36947384e838596) (w 0x108c3134da58886 0x1c8c2de82450486 0x191435c827911ba 0x22042ac83b90e96))) (q (q (w 0x2aba738c10d0886 0x372c331805b14ae 0x90c3cb4aaf8f9e 0x12b446e80810e46) (w 0x191435c87d504f2 0x2abc2ac83b91ce2 0xfd46d684b90f96 0x19f4519810d06be)) (q (w 0x3694334847b08b6 0x3a463f80050dc6 0xd0c1a0846101be 0x5cc5ce844308be) (w 0x110c23080e90fb6 0x177c32489ce8773 0x1f540cc861f0aee 0x36b41e483d30f9a)))) (q (q (q (w 0x110c22f834109ee 0x220455744ad9b4a 0x110c51988a111bb 0x19f41d187cb021a) (w 0x12b44c287cc9143 0x146d284f71142 0x37c0748031173a 0x5cc22f834108c2)) (q (w 0x3a43ed8e810886 0x1b8c22183b908c2 0x6040be829882e7 0x12b62ac856e8773) (w 0x2102371c1af0391 0x283423048a181de 0x5ce2218173173b 0x3696331830f1b65))) (q (q (w 0x2f2a6d9c5df0d59 0x434076811f0b66 0x134c29984b1000a 0x23c2738c17309fa) (w 0x39944a148f1800a 0x23c673888f09ccb 0x28fa738c1e91689 0x1f6472dc4d91cb6)) (q (w 0x3a0600281730962 0x118c07680df11b9 0x1d6c28583d10ed6 0x1f2c51f810d07ea) (w 0x19f40b984b10886 0x140b984b11cb6 0x34fa0b9c8f11d02 0x2834738475b8332)))))) (q (q (q (q (q (w 0x1efa46ec837021a 0x1cc08f48f189aa 0x95412e81ee947f 0x31ea738c1c71cb7) (w 0x39f432241e983d2 0x224c73681e898f7 0x1c42db417382e6 0x36722dbc1210a82)) (q (w 0x1024353417382e6 0x1ef2203c37f080e 0x8b44ec4e7d89aa 0x10cc6f0868d0c6e) (w 0x14b45c04e818b9a 0x17fc3194e858a4a 0xf7417189d91cb6 0x19f42e6868b0d1a))) (q (q (w 0x6bc04c806e9d0f 0x7400c801e9d13 0x14942968e8b8026 0x3a363dd8e871cca) (w 0x364a747c4d50fb1 0x2ae2538cd5b14e2 0x6461d4e918066 0xcc16889129877)) (q (w 0xbdc11f831e9d27 0x3a5e10e81ac9d2b 0x15b274ccdb1169a 0x5ca74dc1850b72) (w 0x267c3ec4e9d9002 0x2f0c73c829d02fa 0x267e52680d901d2 0x7a273cc1551229)))) (q (q (q (w 0x3a744cf8e9f800a 0xbfc63d48dd91ba 0x267e15382a90d32 0x66440789710399) (w 0x3a7612d893a98f7 0xba4170897115f9 0x3a8e55a89969d43 0x3a9637c873306d1)) (q (w 0x88402d8ea7835a 0x12146e482ab0b0e 0x5cc17c85050886 0x3aae67287bc9d53) (w 0xfdc2c382211d4d 0x16417c86a31c82 0x5cc48284430902 0x37c07686c09d5b))) (q (q (w 0x23740868ea89d5f 0x3ac62f4869e9d53 0x237646e8ea91d59 0xa142218a0d08c5) (w 0x3ab62f486209d53 0x3942759c80b1ad1 0x63a75acc8b0b8e 0x3ae61468eb783f2)) (q (w 0x1ccc322858506d1 0xaa415386f90d32 0x267e282847f133e 0xa3c1e880331bc5) (w 0x38443514ebb88c6 0xbfc7054e1193da 0x7e436086b90e02 0x35bc1478e1f0066))))) (q (q (q (q (w 0x3aea6b7c45d07a2 0x267c242810f141a 0xa140b985030a0a 0x142218e7304e6) (w 0x35bc754499f91ba 0x267c4a68905021e 0x142218e7304e6 0x110c65488dd02e6)) (q (w 0x265c477417391ba 0xbe4460885f02e2 0x200c34e869f09fe 0x5cc41485ab0b5e) (w 0x46c0ac87d091bb 0x5cc46e8844929b 0x233c06c855e91bb 0x32622afc42508c6))) (q (q (w 0x364018829919d6 0x142c3b08742933f 0x187c12485310846 0x16a473288e7168e) (w 0xebc1d283ab1006 0x133427b88f30b56 0x157c4cf89270a17 0x21fc1d285a911de)) (q (w 0x9c446e88451052 0x16b42d7864504f6 0x2ab23a1c44302e6 0x142c6d2846113b2) (w 0xd8c46d88ef0cfa 0x200c3a18111090a 0x9c427b88dd11e6 0x110c2d685af0c8a)))) (q (q (q (w 0x2652285c173108a 0x23bc3a1c4cd14ee 0x110c285885f17aa 0x237447988451052) (w 0x1d6c467450b82e6 0xd0446d8dcb068e 0xa84240855f0b16 0x43c088864504e2)) (q (w 0xeac2d78443120a 0x142c43f85ad0b56 0xa860b98829108a 0x16b422185af19b9) (w 0x1f5a0b9c1730542 0x35dc41f42a181d2 0x157e0ca8a288a17 0x30a23b0c5fb0b29))) (q (q (w 0x6c43318da50c0a 0x99473586ac91bb 0x267e0ac87d6924f 0x147441c4a7782e6) (w 0x29dc52887d6955b 0x18043194a5182e6 0x29de4ec868904aa 0x1f5a5eac2a108c1)) (q (w 0x110c5ea8c2989aa 0x231c4a2899697ab 0x14f26b7c865101a 0x25dc27f81551852) (w 0x30a61738bfb11fe 0x23fc33e8b3312ad 0x30a448284f709fe 0x35bc43282e70ac2)))))))))) (q (q (q (q (q (q (w 0x29444abc10d11fa 0x2a3c3eb4a5182e6 0x35b411781ee951f 0x9fc34681010baa) (w 0xa7414a83250ca6 0x2194173880f12e2 0x664406845b151e 0x30a60b988fd11aa)) (q (w 0x30a26b6ca2903dd 0x2b5c6b64a5194a2 0x73411489d91a9a 0x31743714c298392) (w 0x9fc021833903de 0x2b5c14a85771452 0x6644068d4d053a 0x6644d38c288087))) (q (q (w 0x30a635a87da8dc7 0x353603881a50391 0x18826b6c05b1b95 0x2c345284d6f83e6) (w 0x9f40c881ee9b4b 0x121a705c297053a 0x118270fc4fd06c2 0x23242218a311d1e)) (q (w 0x200473d4a319b4a 0x3a3e0ac87ca9cd7 0x2a5c754c1671229 0x268c7364ebb9cd6) (w 0x110c75d88cb1852 0x3a6c3464ebb9346 0x22fc3238e4b0ab2 0x21644fe866d05ce)))) (q (q (q (w 0x191c3364ebd917a 0x133426a87c1131e 0x64449d83249d7f 0x19b45998e4b04ca) (w 0x200440a886905ce 0x28c44d18ebb1d7a 0x346a6d2ca511b4a 0x162a75dc575069e)) (q (w 0x3b062f28ebd8352 0xb9c3e58d7d10b1 0x9fc444829501b2 0x3b0e0cc8795021a) (w 0xee464a88890671 0x3b1606c8ea8992b 0x1e5a565c2e71595 0x1e32763c15b02ca))) (q (q (w 0x14f427f88691596 0x32547628ebf1d8e 0x1fc0408b0d1d86 0x28c437189a300f6) (w 0x28c65288da50332 0x5cc5188b0d1095 0x2b2e67287be94a3 0x212c4d18801109d)) (q (w 0x28c4528883f02e6 0x19e03580669463 0x1b12528c2210d3d 0xfcc3104c95809e) (w 0xa42314da58c4e 0x3b0e0278d609d7f 0x1a7c02d85871b95 0x30ac5894ec59466))))) (q (q (q (q (w 0x3b1e2178a769857 0x3b263018663139d 0x3b2e2e4834f0af5 0x392a766c4bf09e1) (w 0x173c49d4ecf8332 0xc943468ab51da3 0x2504132864705ce 0x13b472c49418cda)) (q (w 0x175449d4ed389ca 0x15ba76ac68d064e 0x8fc7564287850e 0xe741ff837e9daf) (w 0x177c2cb4ed98732 0x66c1ab857a9db7 0x3b7e32485769dbb 0x241415483f51ad9))) (q (q (w 0x6ea6b6c443090a 0x6941544ee18452 0x3b9611d86249dc7 0x1c7a773c56508c5) (w 0x1f5a774c2a9043a 0x1552775c44313f2 0x10cc31b4eed886e 0x5f40bf81c49ddf)) (q (w 0xd8c1b08de29de3 0x3bce0d58dd49bc7 0x118a76dc35f1db5 0x3bd61478ab90066) (w 0x1b9a490c1691241 0x63c26781290dba 0x43c06282d10596 0xa3414784610006)))) (q (q (q (w 0x110c4fc82731dea 0x43e04a80b6818b 0xa3414782d1031d 0x1b7604981ee8253) (w 0x28f435185871c21 0x3a4c5134a3d93e6 0x354a708c0ef051a 0x354e0fc82db05fe)) (q (w 0x28c41398d050fad 0x13b441c4e9382e6 0x9246494ef789ca 0x39761798e5c9927) (w 0x198c302830f14a9 0x322c3278bf49df3 0x3bf62ea89649df7 0x19fc2178437184d))) (q (q (w 0x322c77d886d1d6a 0x2cd4748829090db 0xd3c728868a966b 0x9c1484e918ba6) (w 0x1f5c0ab89909dff 0x5c427b81770f66 0x3bc2218b87118e 0x3c060fc8d749323)) (q (w 0x26444824f03855e 0x3a4c4328a31021a 0x1ad43eb4e9382e6 0x110c0778e931e0b) (w 0x732518ca3102e6 0x2042054e938102 0x6141a08d3e8817 0x3c2616489429e0f)))))) (q (q (w 0x2022683cd070fb5 0xc9a785c17d17ea 0x268c3ed4f0d9276 0x3a7674e83269e1f) (w 0x1ad46ce84ff1e1d 0x1a3a788c0ef0886 0x32a42668f138d76 0x3a741964ca98886)) (w 0x19b43238ca89d3b 0x3a760b88e9c9953 0x16626ddcdbb0359 0xf1586da))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1085493418707820751),(5,1805979735667294212),(7,1040455223477985427),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(26,62871669684270893737582734),(29,1085497266461343919),(30,66800826099900788803485832),(31,98967322140813),(33,76473708707113536146710648),(51,999908529421893767),(77,436884902144081949),(78,67102983767830900373586054),(80,9335065929974206136480),(98,2028481147030061226552083823624198),(103,76170591758970140204089492),(105,8302007727800557535380),(106,14161494171),(107,7969876198701979140116),(135,7674777876553801015432),(145,544994935452770371),(148,88255274473445787856699396),(150,9224227824150620029075),(153,1040433780048076967),(166,5839044670),(185,66527433515093),(186,1085491220020109472),(187,1013431976714305681),(188,18777495616067495222806101935008038916),(189,76473781971626089083576337),(198,1315079681447600132),(199,1315106069726666756),(207,810742502202318980),(208,68010194880076613185478804),(209,1026919682631049348),(214,1324114368627269638),(219,9076838540037124849798),(220,53330676514864),(221,126455515504774),(222,103908211294240),(223,76473782525632612776935456),(237,1806001728584532012),(240,1148541614534819985),(241,792726446505459734),(244,477429394961874964),(245,1026924081684324520),(246,32040297616812779986280454),(247,102266259734690),(255,1085498366040055973),(269,13503521126143398363185),(271,3355828239),(281,1035950524204638342),(283,131957436235919),(289,35738154803217),(303,869296994543485073),(304,1085473625552068770),(308,1148550409084174481),(309,69826371108929),(310,90713736257556),(321,102266662445202),(323,31435797993673398306627605),(336,136347495604245),(346,18777597050402363529304283675741339692),(347,14905541226988472623148),(352,35737684910100),(353,9076770979996205965462),(354,9076798002144061571207),(370,9408708771837098868896),(378,38387564232378275183771710),(392,2292182188181463838263381710028846),(398,116004651442196),(407,80273342496835),(411,216060880781411),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(418,382851053470777349),(420,1459212463857246212),(421,1459221259950268420),(430,1026937276964839556),(434,1468229559387799623),(435,1468220762757849094),(436,1468229558850871302),(444,35738289143837),(446,9076838537839242788999),(447,1035945575865442438),(464,4026966045),(467,68916741679864182729662596),(470,628947897750357090497287733383),(472,15053020595190753755202),(474,923326993851793540),(476,12148039828),(477,932334193106534532),(479,9408974517204422500559),(480,986377388634980484),(481,572019281995743291),(482,119860593524899),(485,53332622811168),(487,8412688191693260423366),(499,9335065929974743072916),(515,77078245480481431196590214),(517,569517103277352646072947966097),(530,58830852235332),(543,11207688214),(550,14351972260597132320786),(556,9224480046622621188243),(562,9076798001593970114695),(583,999917878962077846),(586,123709488226454),(592,136905708282071),(598,468430992873914404),(602,1837537925454864445),(610,15101255815),(611,247607957346947703477347958790),(612,1148541614803255456),(645,67706487298290756358668310),(671,1004356049392238624),(676,1085497266528592041),(685,213861857525859),(687,1139536614974136489),(712,554003234286264358),(715,130857387475110),(717,1040456870329131143),(723,4685981958661636603942),(728,57181517570055),(729,5838544903),(730,468430992672546863),(731,65289300052602024003633172),(736,1639371844329701420),(737,1639371844329504812),(738,1639370194458083372),(741,1085493417432424617),(748,1080994217999302828),(749,1135039063399170220),(750,9298244511516996534476),(760,13503521126143398363182),(761,13503584177088541343790),(762,13503584176538181550126),(773,1144046262788341966),(774,1144046262788341934),(775,1080995317645164718),(776,1144046262788145326),(777,1144045712428351662),(782,200118431785009),(788,77078356160951919358419106),(815,16711999713),(823,136905708282069),(829,1819523526945357882),(854,140203706269886),(855,16711868629),(857,1751936540138848260),(858,436895898602283028),(859,1769950938648330244),(860,1787965337157812228),(861,12684271669),(862,1751958533056086060),(863,1823994134176776196),(864,1842008532686258180),(865,7748447747163028619411),(866,2435051291319650533380),(868,436895897461628957),(869,125908847091925),(870,76472749255711231345950772),(872,3318029),(873,69826370846779),(874,3318031),(875,3350799),(876,207993875794555023565875363844),(877,3318037),(878,837764099563724943),(880,3318043),(881,1139536611954204808),(882,3318049),(884,3219749),(885,3252517),(887,3350821),(888,3186983),(890,3252519),(891,3285287),(893,3350823),(894,1769972931565568044),(895,14352044320389790793794),(896,1783483730447679532),(897,14499618272979467206722),(898,1819512527466643500),(899,1842030525603495980),(904,3350833),(906,3219773),(911,38085074315869460290191404),(912,3350847),(913,468429893160902701),(915,3252549),(916,3318085),(918,2679109),(920,3252551),(921,3318087),(923,14794766178158820032578),(924,14942340130748496445506),(925,14610298737421724516418),(926,14942268070955837972498),(927,14647120165776485146642),(928,14757800630218742456338),(929,631425892747964740318702248018),(932,3318097),(934,224307217989731),(935,15052948535398095282194),(936,138554573168781),(937,12818505781),(938,1837537925454839866),(941,1040457421158785193),(942,3318109),(944,9076883578784056729766),(947,3318111),(948,80273342496875),(950,1769983931044282426),(951,3187055),(952,3219821),(954,92368775725188),(955,3285357),(958,1026900988382969956),(961,954843394345042004),(964,864771401797632064),(965,138548264091780),(966,1143994578694602878),(967,1080944183911415920),(968,963850593599782998),(969,1035908187637710950),(970,1008886589873487968),(972,657604719426961424),(976,1108016365720846543),(977,9335065928322052685958),(983,11207688245),(988,4685909891720273322016),(994,810728206269186100),(1001,564555066070044689668406050948),(1006,1108016365720871127),(1008,122609573044256),(1010,2150158273189152981948456065581074),(1012,1108005919353659542),(1014,138542827675701),(1015,1004372544080191591),(1017,16711950549),(1019,125908511531156),(1021,17114800341),(1024,69825498636373),(1026,2150098844208105591415719610859524),(1027,1148555359436914878),(1029,9076883578782177681577),(1031,1031430430090764457),(1033,15944260919304),(1038,1085493419378909320),(1045,508963938873499696),(1052,1117012568181407864),(1059,62126769553425),(1065,292763116058705949),(1072,30830597092504843537399812),(1078,626470506108656417141031338153),(1080,1148541615004549255),(1082,1139548160584810669),(1084,9335178533160573698252),(1086,76473413554725100480798868),(1088,123616465476733269268643844),(1089,468429892288651341),(1090,4026966036),(1092,1031423831812767891),(1094,1116972980930379896),(1096,1148550411970207920),(1098,8855473082259450224692),(1104,1026919677798555669),(1113,441403896880578610),(1121,11274985493),(1128,6936791016166010945564),(1134,1148544913472086185),(1140,32038969451239472898433028),(1142,1139514621720789020),(1144,810701265482457140),(1146,14462814842529937571886),(1153,463924093772251215),(1154,51682885672982),(1155,1148524020670759074),(1156,69825297276990),(1157,46733271195701),(1158,5704745013),(1159,9408812373322977894598),(1160,46732801212438),(1161,30225580658762184805892100),(1162,5838733332),(1163,572024230469492798),(1164,140203706269907),(1165,8254898198),(1166,1013432525396541492),(1167,51682885484566),(1168,508960088569397265),(1169,4161183766),(1170,140204713017564),(1171,631422266007399389527205552290),(1172,9408839395470833500310),(1173,972894631594459269),(1174,972894631594729605),(1175,1130522268021465221),(1176,139104060408019),(1177,4362510365),(1178,1067452075250319412),(1179,1067469667436363860),(1180,138549270413376),(1181,106115691282594),(1182,495453140528439366),(1183,977380083239649332),(1184,9335174030107547607104),(1185,140204712886460),(1186,1116981226327769152),(1187,77077913186856835860447374),(1188,12950091770787864870978),(1189,1148557007965921461),(1190,58828234342420),(1191,1148541614803321025),(1192,631425893006363295082123821237),(1193,1085497266528460975),(1194,4464621033075656753200),(1195,614072969614426162720410345536),(1196,1108012517094514854),(1197,1040450275608510614),(1198,572017632124526614),(1199,1013428677710069965),(1200,47834460618772),(1201,869294245496037512),(1202,140204713017532),(1203,9335079442971306139816),(1204,122060287959175),(1205,69827176415297),(1206,8412724170455587283040),(1207,135802303979668),(1208,869296994543542434),(1209,3557064724),(1210,990910679573176468),(1211,1085473625686220960),(1212,2150190453584585937947240675246101),(1213,136905774579798),(1214,1139543212245614780),(1215,139104060145843),(1216,1031427680909017257),(1217,262470492037476332793191841836),(1218,9408979020804116955332),(1219,77078356138432821710004386),(1220,117110606307475),(1221,1085473625820594345),(1222,968383332164452484),(1223,1139548159443738805),(1224,614076594583995997694806630453),(1225,8854932610720404930640),(1226,9408978994412616229012),(1227,76472859994752709825937568),(1228,1031445275242807444),(1229,572019281996005438),(1230,118761014739080),(1231,136347495440417),(1232,1108004270019068039),(1233,2089209),(1234,1085473624411111560),(1235,11342733448),(1236,69825498669118),(1237,9335052421375286984858),(1238,9335065933273479381197),(1239,46733808001044),(1240,17114800344),(1241,1148557008301629628),(1242,127005405552775),(1243,1085498366040318149),(1244,8523287566048020906046),(1245,1139543210835943593),(1246,572010484829003798),(1247,1085473624411127944),(1248,9076798003793396162710),(1249,69823350849574),(1250,125909249728676),(1251,16712122581),(1252,45633759518740),(1253,69825297129494),(1254,69825297129510),(1255,1148557009711120606),(1256,262468981064678267941168398340),(1257,121501739794500),(1258,69823350931504),(1259,9298240007366002417800),(1260,1139514621721690274),(1261,4026966052),(1262,262473514794756239832709087236),(1263,572010484829143110),(1264,810742502202318997),(1265,1139536614974398660),(1266,69823350833184),(1267,1139536614974398628),(1268,9335160511064274591891),(1269,468430989384081446),(1270,4161183782),(1271,77078356138423477337497762),(1272,8707894651356564856914),(1273,69823350874150),(1274,54431530385428),(1275,5132058759699407531524040141357188),(1276,436895898602479645),(1277,1148555360443678935),(1278,2040039),(1279,572010485164728385),(1280,8892402620099441590445),(1281,132507124760749),(1282,139100369068205),(1283,1148555905367113890),(1284,69825498636358),(1285,508960090515308561),(1286,12080291861),(1287,114905475416096),(1288,67626139820052),(1289,62128917282833),(1290,106115489980583),(1291,414377898519330836),(1292,10133700628),(1293,81919790981188),(1294,549493036112404519),(1295,5704687652),(1296,106115020112017),(1297,9335160511064610136211),(1298,131948912222229),(1299,46732801359908),(1300,1139536614974136484),(1301,12885696545),(1302,69825297104947),(1303,16912228385),(1304,1116985623300464725),(1305,5839142982),(1306,13355376722),(1307,436900846605959197),(1308,53332622934045),(1309,53332622876701),(1310,48851704951304102679599778414329241606),(1311,17593662578695),(1312,122602056810528),(1313,129757741736132),(1314,9408965512754617868478),(1315,1148553160883396798),(1316,2147549191),(1317,869299194305052817),(1318,105558821044245),(1319,9999482902),(1320,572024227046481959),(1321,69824558932006),(1322,1148557009711120574),(1323,12818104342),(1324,6641264762434041053204),(1325,3557081110),(1326,4169464113549619372064),(1327,4501469469831491633191),(1328,1031448573777313925),(1329,5839044646),(1330,29139205685253),(1331,69827176546369),(1332,9076770979996205498463),(1333,990909030104334357),(1334,1144031964371361887),(1335,1085473625216491680),(1336,9408979020804250976309),(1337,16711950551),(1338,999887088206897294),(1339,5132046383623634482143119891832994),(1340,1108009767241474203),(1341,311992929939422362203222278210),(1342,4169256928723025002513),(1343,508942496047562769),(1344,810701263603138593),(1345,136903761657952),(1346,1013430876867526816),(1347,139646432878613),(1348,222855202075917003446466691076),(1349,1144013269855019029),(1350,47833118122004),(1351,1116958684124717121),(1352,125909249327213),(1353,123151745196053),(1354,972895731307806868),(1355,1008859098928291905),(1356,132507124736176),(1357,4058752127208035762198),(1358,436895898266763281),(1359,106115489874065),(1360,7674633757517434462344),(1361,572024230469492830),(1362,631419243840446821342454792354),(1363,74357239914028594649227462),(1364,1040455223679320279),(1365,869298644079460514),(1366,9150598493086273863800),(1367,347129557198020235519983623911954006032388),(1368,495453140528439334),(1369,16712122593),(1370,12617949347),(1371,623989790068521253647528100044),(1372,247613700556306142509884555268),(1373,30225949706249592599814150),(1374,1013430876934611104),(1375,1139534415280054432),(1376,626468994951359375908892221589),(1377,1085473625686163616),(1378,1013428677844271264),(1379,959366238378991749),(1380,8855464075059792781364),(1381,54406347792550033403420724),(1382,1139548160853319868),(1383,88255422209552704338296836),(1384,8855473099851636269140),(1385,1108012517093875847),(1386,140203907473584),(1387,124807187701924),(1388,1148544913941799047),(1389,124806717800596),(1390,8781690634858913120422),(1391,1031445275444158612),(1392,132507124900016),(1393,1148548762367180966),(1394,8302021240249378193558),(1395,9408852906269715513494),(1396,1108012517094137991),(1397,626470506071762926246175490224),(1398,1040450275138142343),(1399,9408852906269715611798),(1400,4685981960860727042096),(1401,3689646076509055803396),(1402,1139540462862303355),(1403,1071978770998018193),(1404,9408924972108614082722),(1405,1085491219751551112),(1406,1013416030843011234),(1407,14228299911),(1408,9335065929974743187604),(1409,132506520928461),(1410,1148541614467588258),(1411,1139516821281816738),(1412,1108016365720871110),(1413,9076838540037124833391),(1414,2040033),(1415,9372085538152712339582),(1416,9335115476717939490980),(1417,9408947485157673500834),(1418,9372026978707803414633),(1419,1135039062794510441),(1420,8855464092651978825812),(1421,1080990362527146085),(1422,8892344075504718643407),(1423,631425893449098665299034153170),(1424,990909030103941189),(1425,9261305965378909757502),(1426,118211795779732),(1427,6493974569610130817105),(1428,103366241173637),(1429,1747442840008957956),(1430,53332018757661),(1431,1080994217999302821),(1432,1080994217999442085),(1433,9335165022361691324597),(1434,2028451434957260099604201764700166),(1435,1148557009710989502),(1436,9335079442970970595496),(1437,218257487486980),(1438,123314603042287727034376258),(1439,69826371133531),(1440,8275537589216073184804686313168962),(1441,4169459613798752714829),(1442,32040223960462316294815764),(1443,62129588469808),(1444,968371786755506323),(1445,32946918338680239438708780),(1446,5838979091),(1447,507923),(1448,81919321194564),(1449,10805764116),(1450,53332421550148),(1451,572010485097168925),(1452,572010485097603104),(1453,131957302001805),(1454,1148557008100319422),(1455,140204712624237),(1456,1139534415213011140),(1457,139102986404027),(1458,7674777876553801015436),(1459,32038784983802034472189980),(1460,140204712845505),(1461,120960709206164),(1462,8449559153044570308740),(1463,7969930302377627287687),(1464,1148557009979285692),(1465,1148536666665402575),(1466,77078356169943726322843768),(1467,1139529467276443853),(1468,77078356169944826304176248),(1469,1117015317564457080),(1470,1823994134915096582),(1471,572019281996062790),(1472,981897982156210240),(1473,8523227183),(1474,1144034165945630846),(1475,121501739794452),(1476,1067415241476603984),(1477,1148524020469465248),(1478,508960089911697440),(1479,62129588469840),(1480,4169450606599095320655),(1481,869298093987987519),(1482,53881573187643),(1483,9408965508355497582782),(1484,1117010915222388856),(1485,69827176046639),(1486,98962221211730),(1487,37935298805765),(1488,33853944744784538091667500),(1489,572024229798355023),(1490,277330608654923736974124138512),(1491,127008492937429),(1492,544996034964398118),(1493,3099395315889445421062),(1494,1108007568553975958),(1495,58830852235300),(1496,1139542110049312935),(1497,3288719382),(1498,1139529467276435661),(1499,1004420927289540672),(1500,468430992672219143),(1501,31435871794158843363450912),(1502,544994935452770340),(1503,262473817100029646078455365636),(1504,3837386691975785865248),(1505,106115557138460),(1506,138553432137854),(1507,1148550411634475184),(1508,486445941273698372),(1509,2150165702038093121384051967574020),(1510,626464157735272228321751769156),(1511,9335043399330074755220),(1512,8523702366),(1513,69825297129531),(1514,1116958684795822165),(1515,81917643235364),(1516,1148550411634622679),(1517,544992186538844167),(1518,1085476375001964680),(1519,572024229395554336),(1520,4501496501875354517541),(1521,140203236540623),(1522,1026940575633997924),(1523,127008023158934),(1524,9298118379386046660742),(1525,9408879931164538085536),(1526,972895727079120967),(1527,972895730300346391),(1528,7181320242),(1529,572024229395554366),(1530,1139543212245663908),(1531,9408979023553701355727),(1532,1148557009375109293),(1533,9408979020801700700329),(1534,8043748802220791185540),(1535,12064648055249806393410),(1536,1148550411634647206),(1537,981902380337037398),(1538,9408924972110560551062),(1539,9408947493957323702462),(1540,7969952820926124441736),(1541,50583642480708),(1542,1139540462862303419),(1543,74961370777932934717407352),(1544,140203706269889),(1545,1085473625820594321),(1546,131400163344478),(1547,1040450275608494216),(1548,1117025213370474616),(1549,138553499295951),(1550,1139543212245352635),(1551,53332488609824),(1552,1002768005627685544232784904196),(1553,103913848479780),(1554,76473782548131927001776290),(1555,981897982156251301),(1556,9371513496329519775764),(1557,9408947495606255190178),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1560,12913288357382778961998),(1561,1004420928631717972),(1562,1121517267924459668),(1563,76775645059163404664946824),(1564,7423673909982550660257605573017646),(1565,119860593524904),(1566,1013430876934627488),(1567,74357461301979076122427542),(1568,1080983771162443888),(1569,7859209291242790887558),(1570,118211795656837),(1571,1108004270019068111),(1572,136348636741648),(1573,15436906723),(1574,118761216065669),(1575,1148557008569901229),(1576,7969952822025031950483),(1577,1080995317645164735),(1578,77078356133924276226678990),(1579,15053034108739421585474),(1580,972890232742617221),(1581,69823657410009289765077124),(1582,1116972981131706488),(1583,1148557009375371469),(1584,7674638264415596716172),(1585,1148555360443703471),(1586,1144046262788169905),(1587,1085491219751534728),(1588,549493036985049138),(1589,46733808074805),(1590,792726454290939941),(1591,1468220762757849127),(1592,56629211316271),(1593,56628204453895),(1594,2150190453584585924434242635448324),(1595,468430992672694351),(1596,7674638256168252850309),(1597,8449478080004202184840),(1598,69826370871355),(1599,55531511914501),(1600,2040021),(1601,436900846606229533),(1602,499956188252192790),(1603,1013431976446255264),(1604,123709555335328),(1605,1139548160853319900),(1606,14227628085),(1607,1085493418237993136),(1608,1080989266169765993),(1609,4169450606599229415441),(1610,2435145868011806728196),(1611,108864805601361),(1612,30225949706249592599789572),(1613,1080956277666685031),(1614,1080990365681393769),(1615,9335178527112722612397),(1616,1148555360443285599),(1617,129757876101284),(1618,959366237707739270),(1619,797199263834407016),(1620,1139547600761561141),(1621,572019281391935567),(1622,572013782290120726),(1623,1148557009912316094),(1624,7305793433489248059424),(1625,7121298999747663904913),(1626,1031445275444158674),(1627,1031448024491663570),(1628,1139540463198052540),(1629,508966138433806372),(1630,1085491220154343584),(1631,52232909922324),(1632,572010485164728352),(1633,1148557009375502556),(1634,5704802357),(1635,9335065929974743187652),(1636,990910679573217413),(1637,2040023),(1638,53332488618013),(1639,29139205857302),(1640,53329870954518),(1641,53330676203540),(1642,572019279445360657),(1643,118761685901447),(1644,1148557009039925461),(1645,8302025743848535490655),(1646,67076786634805),(1647,130857387614374),(1648,9408978994411810865312),(1649,1139548160517439581),(1650,4685909891720541642781),(1651,1148550411030347951),(1652,69823350849558),(1653,743153319124181090),(1654,3210102791484442050579),(1655,1085491220154384599),(1656,7969952820925654245509),(1657,69823350874134),(1658,1148555360108077278),(1659,69825498636355),(1660,130857387704535),(1661,127008962683044),(1662,1148548761964372158),(1663,1148550411231813822),(1664,51682885287958),(1665,69824827367477),(1666,382841706011574301),(1667,1143983580289441845),(1668,46734747664413),(1669,8892402629995650343087),(1670,1031443076219551892),(1671,981901280825409620),(1672,1315079681447600149),(1673,1040450275608395912),(1674,140203706147006),(1675,140203907473598),(1676,9408852908468806017232),(1677,1135039063399170237),(1678,129757741752484),(1679,292768064196575261),(1680,1139534415481462938),(1681,1144046262788145329),(1682,1148557009711145135),(1683,69823350931488),(1684,53332152655892),(1685,1013430876934635727),(1686,77078245480486929828659406),(1687,77078245493997728710770894),(1688,436899746557763616),(1689,1085498366040023185),(1690,139102651064525),(1691,62128917299217),(1692,999917329072046230),(1693,125359158239381),(1694,1031443076219043987),(1695,127008962543780),(1696,6308945987),(1697,103366643851428),(1698,12839352759550854438940),(1699,132505044123823),(1700,1085497266595815600),(1701,132506990534832),(1702,92919738720265),(1703,1085494515534733448),(1704,103908211408928),(1705,314468808874173379247851479068),(1706,123314344747336099095494722),(1707,1148548762367180998),(1708,454892702778163205),(1709,1148550411634393254),(1710,314468809833471633322033012780),(1711,8707894651362471149736),(1712,30830043577577798159613956),(1713,140202833764542),(1714,123709689569415),(1715,6308945982),(1716,9335178522162974015650),(1717,131948911960085),(1718,252566065287037951859268665348),(1719,4169459615997977010213),(1720,1837537925454880826),(1721,972886384317898897),(1722,32038895677780574146494492),(1723,572010484829167638),(1724,17114800353),(1725,105007723020320),(1726,35736074240020),(1727,53332622835729),(1728,122601385639958),(1729,3006791),(1730,1080994217999302833),(1731,1148557008301646014),(1732,125908377297060),(1733,116010624778388),(1734,77078245480487479047192738),(1735,9372031486712457068718),(1736,1148557009174192318),(1737,1148557009375518910),(1738,1139543211977056432),(1739,1139534415213011092),(1740,9335178530951952744468),(1741,139101979844796),(1742,6308946005),(1743,1085491220154384544),(1744,4094124070),(1745,5838635016),(1746,508966138500735024),(1747,1139543211641315501),(1748,1085491220154384597),(1749,51682885648403),(1750,311992929976338370547801489474),(1751,9408839397120100843670),(1752,5838782483),(1753,140202632265839),(1754,981897982155816976),(1755,53332421533776),(1756,508963937866604583),(1757,262474118187664802384907116550),(1758,1148541614803247264),(1759,2292184663457042605729569818902594),(1760,14757823148216879308818),(1761,999917878961578119),(1762,153825244228829027910474014717492913881124),(1763,69826371084375),(1764,69826370846742),(1765,30830486412040401280090116),(1766,9335178533160036696237),(1767,1022438075987951764),(1768,12876304794493026664514),(1769,7896165820435117408342),(1770,262463237744553761983627837444),(1771,1747451633954234372),(1772,1319590975911280644),(1773,1148557009912447198),(1774,572017631654699070),(1775,1008926177124515936),(1776,139104396099789),(1777,2150190460839210870385628521054212),(1778,495453140527923222),(1779,69825901010991),(1780,1139543212245516464),(1781,1139543212245655728),(1782,9335115473968623616188),(1783,96768366002309),(1784,116553870123029),(1785,14227513365),(1786,116552259510322),(1787,8781690619463803961513),(1788,105565801316527),(1789,1040455773166313607),(1790,119687567288493311217205314),(1791,8117540287063663362181),(1792,1085491219751551172),(1793,5838979125),(1794,1139516820744962208),(1795,138553096519884),(1796,508966138500735047),(1797,6936791018916199809172),(1798,130857387212871),(1799,262474119257666047147430658054),(1800,2028451431028251208374657097023494),(1801,572019281391763503),(1802,135802303979653),(1803,436895898468065297),(1804,46732801130504),(1805,107761266991175),(1806,572018181947047958),(1807,463924093772226582),(1808,1139543212245418148),(1809,1010193228122421062065237540896),(1810,34156139369264186913251367),(1811,8449599694789077630998),(1812,53332488618001),(1813,4169459613797343174701),(1814,6308945958),(1815,4685914399718014181426),(1816,121502545084448),(1817,76473007717346079250292900),(1818,53330676531248),(1819,7342691439533838475398),(1820,69825498636353),(1821,2150170653798360943369593620054020),(1822,108307734503444),(1823,139104060407869),(1824,69825297104934),(1825,15089914069593136472110),(1826,441397847687389234),(1827,8117378109641878962228),(1828,76473450452714097404715028),(1829,135802303979684),(1830,103914922221588),(1831,1652879341253935148),(1832,138004548853956),(1833,1148557008704356527),(1834,140203907596463),(1835,129757876101316),(1836,981897982156111924),(1837,1085469776657326242),(1838,1819512527936544812),(1839,2028404388097684947838993942331398),(1840,138553566380241),(1841,1035947774888738918),(1842,77078356138423477673042082),(1843,7969930297429825233041),(1844,88514981232656),(1845,1008876141358522389),(1846,139646433140757),(1847,1148522920823586978),(1848,72844643581776435227148424),(1849,47834259169287),(1850,15089828512195668254741),(1851,72846082535908822301819040),(1852,10805239828),(1853,123151745458197),(1854,92365487054933),(1855,106114684674208),(1856,9335178533708785688738),(1857,14905446628856040955950),(1858,1148540514217754688),(1859,77078356138414129206861986),(1860,7305698876042572267655),(1861,119860593524764),(1862,77078356138422375544070172),(1863,123151745294369),(1864,139103590645965),(1865,96768365985937),(1866,62126769430560),(1867,1324114369768120326),(1868,1324114371378569222),(1869,1067443828376248418),(1870,1013416031648293026),(1871,58279955439636),(1872,9335065917328748519586),(1873,76472859994756558921998496),(1874,1328617970402385926),(1875,3763487110843433541638),(1876,53332152950804),(1877,6198678019251238510657),(1878,4685981960860726591535),(1879,1842018981268070406),(1880,572024230469156911),(1881,42041906578238223030614424588637249698),(1882,1139543212245614788),(1883,1315106070867517444),(1884,88255274419400942188396548),(1885,76171182104325591295041700),(1886,495453140528414767),(1887,382851049645481989),(1888,508963939410526255),(1889,30830043577577798159638532),(1890,21103969102483537679087273538710814724),(1891,5132046384833039917103665514881186),(1892,1148557008704356559),(1893,132506520756388),(1894,1008928926910283980),(1895,1112515014659842217),(1896,9335137999112310874274),(1897,9335065932723052249140),(1898,76473782494092580233691296),(1899,4685981960860726730799),(1900,8486475169086804394118),(1901,127004733988935),(1902,129757741392005),(1903,135805055565988),(1904,126455716831366),(1905,11207589910),(1906,797199263834374224),(1907,3726688205987186515988),(1908,311992928795602618697516417046),(1909,9150125545847375175733),(1910,8892344074404938490016),(1911,132506990518448),(1912,11812544675),(1913,2150190453584585906418744278794244),(1914,2028451434957260068077355105665030),(1915,9335169517714511872120),(1916,140204712976559),(1917,1139543212245614756),(1918,1148557008569860269),(1919,270245116042616837),(1920,32038895677780574146437148),(1921,32038895686789422668619804),(1922,9150125545847240933396),(1923,127008961503269),(1924,140204712886333),(1925,1139536614974054512),(1926,869298093719568544),(1927,16711139356),(1928,1121449639368368181),(1929,1139548159442853941),(1930,1108012517094449318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721055,get4 s2721055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aac78bcc4f120d 0x241c30286a89e33 0xba43e787bb160e 0x103459b4f1b8cfa) (w 0x24ea78ec67d0d52 0x28167028327140a 0x3b52702ceaf1aa9 0x19fc5c04ed582aa)) (q (w 0x3bf45894f1f90f2 0x3bf659b830f13b2 0x165a786c1711e19 0x173c4834f218bf2) (w 0x2a860408aa09e47 0x3b463468ed10649 0x20ca4a0c9411665 0x2962792c65d1002))) (q (q (w 0x3c9e2218a59941a 0x3c9c4a0c2e71281 0x19b42b08f251e22 0x2504586883e9e23) (w 0x19cc7888a831952 0x2452541c66d0ac2 0xb9c14b80d91daa 0x191c41287df102e)) (q (w 0x25044204ed58c9a 0x213c255850a9283 0x142e08686730cba 0x250428582e71301) (w 0x2a0c654864d1daa 0x35dc42c450b8cda 0x142c434810d161a 0x18d2285c66d0cba)))) (q (q (q (w 0x17e431649418bf2 0x364c791862e9303 0x15da541caf90bee 0x166257cc357033a) (w 0x352c6134ca980d2 0x15cc33f8261069e 0x9b42bb4d4b8aea 0x72a136c9610682)) (q (w 0x352a4d3c9a712e2 0x171c5668c1d0c9e 0x3b5654188329a97 0x22f26c8c6051b21) (w 0x1652788c8c50b4a 0x4cc0e24f238c0a 0x203c0cc855f12e2 0x1644304f258aba))) (q (q (w 0x241429c80bd01e6 0x13fc221846113be 0x66c69f40f389aa 0x4dc676486186ae) (w 0x3d42308ef5051a 0x231a09bc2730886 0x352c41249059dd6 0x27c2775c7df105a)) (q (w 0x25f456684cd0c9e 0x3c144c849f18b8e 0x142c22180ef1b3a 0x3c161b685969323) (w 0x10c46a850b12ad 0x2644425882f0a16 0x241c6c840438a16 0x24124abcb0705d2))))) (q (q (q (q (w 0x2034173884b1d42 0x142c021882f0a16 0x331413b8ab88087 0x23146a588bc920b) (w 0x2ae62218b869323 0xca421c89bb1275 0x1d8457088be9b23 0x9f40f78a15046a)) (q (w 0xa7414b81910cae 0x99419280d912de 0x20b474e88c48ec3 0x3a861328ef09d3b) (w 0x3c9e4b08b9f1931 0x1182794c10b020e 0x3cae2218f2709b2 0x3b54796c5a1104d))) (q (q (w 0x236276ac7df1dd6 0x5545c94f2f9a96 0x287c75b890c9727 0x2c5479288e49d6f) (w 0x208c0b88ac29e63 0x25cc2b389609e67 0x17e47694f3582e6 0x20fc0b88ae11b3e)) (q (w 0x3ccc1328f351086 0x367427b84ff141a 0x1542799c1730b42 0x2e1e21c8171170e) (w 0x264413281711b21 0x230c5c349919dd6 0x39e44bb4b879046 0x13dc2218b870ec2)))) (q (q (q (w 0x3ccc0b985a109fe 0x3a746ce84ff1322 0x21124c8cd9d09fe 0x7a42d785ad19ba) (w 0x3caa5c3c443000a 0xcc408d810b020e 0x28345c34d9192c2 0x20a44618b449cf3)) (q (w 0x36407488d09d3b 0x236c79288ce91a3 0x1474e88d103d2 0x168c2d28e79021a) (w 0x15da468c1731322 0x283479a87fd1c7a 0x2ad40c1817d0fc6 0x3bc5c348d191a2))) (q (q (w 0x158476a8c909323 0x39b46144e9d8b4a 0x1a044c74ed58886 0x26ec2fd84cd03de) (w 0x1d8421c8ae108c2 0x2fec4728ed51196 0x252a3b0c44304ca 0x1d8447d87438e86)) (q (w 0x16842d28e9d0886 0x201c413476182e6 0x209433e85a31e2e 0x3cba403c8331dd6) (w 0x168c79849bb97f6 0x201c4dd874311f6 0x13dc0b984430ec2 0x36744688e79156a)))))) (q (q (q (q (q (w 0xb9c73c40438086 0x168c46640438086 0x17ec583474391a6 0x307413047618c5e) (w 0x25847838972900f 0x26ee1b68f2091a3 0x264602189911069 0x198c0f781331e45)) (q (w 0x278e1a789e2983b 0x18da4a0c42b1281 0x25045c084330b9a 0x1f9c33f86811cb6) (w 0x293455c868e9cf3 0x20642d0885d1cf2 0x10c285886502e6 0x2b840798858949b))) (q (q (w 0x276447685fb04aa 0x26443f38851149a 0x5cc2d0885d1032 0x3ce021850b10ca) (w 0x3cc4348e8519e9 0x206442e8e791d02 0x21940b987e70b42 0x3ce4c8850b0086)) (q (w 0x18dc5d8838d1ce1 0x276417182550c5e 0x38842ba864f159a 0x216c2e388190332) (w 0x264402187e701e6 0x4cc303859481e7 0x19fc3408b8103de 0x1a3a526c7e70c8e)))) (q (q (q (w 0x29343ad834113a6 0x15740cc89e71452 0x279c68488ec93cf 0x216c42e875b0682) (w 0x218c2d285a31032 0x5cc221899101e6 0x10e285804310ca 0x7ba079c5cf03dd)) (q (w 0x17e43d0450b861a 0x2646114862e8f43 0x2642300c6010c59 0x69476d49918462) (w 0x28a61868e6e93cf 0x35ea526c1a50b2d 0x183c52a4ab982aa 0x39be2898c3a9a13))) (q (q (w 0x1502738c4291a55 0x1afc7414e79882e 0x3b562928c3a9d3b 0x247276dc3cd1695) (w 0x3224769854f157e 0x3bae2928e629913 0x3422783c3df10f1 0xaf41764d099e3a)) (q (w 0x3c1e783868a9e43 0x2aa215ac5e30569 0x14846d74aa9893e 0x1f7633387dc9b5f) (w 0x2742785c1831e15 0x14ac4f749d1866a 0x2bc62d18af093df 0x30fa64cc3311931))))) (q (q (q (q (w 0xccc6e54c3f8cce 0x2aee1998aba9b97 0x382a676c27b19d9 0xcc44ee4e0b956a) (w 0x383e1998e0e93bb 0x378a188c5a90621 0x16ac15a4de38666 0x2bae6f58aea856b)) (q (w 0x2faa4f5c1a913d5 0x1c74c4beb82e2 0x3a6617e86d2800f 0x35b26e2cbaf1b89) (w 0xccc5574d6d800a 0x2abe0288aba8667 0x3a8a55dc44b19d9 0x5c473b4ced85ce))) (q (q (w 0x2fae28f8bea9cef 0x394e59b8e531ad1 0xc3c751c30d1849 0x3bf2791c67d0ffa) (w 0x33943e74f258a3e 0x13942a54f2b917e 0x2c344114f2f8a26 0x3aae75588229e63)) (q (w 0x1892799c13b08cd 0x37640c64edb9db6 0x1a4c34080f29e6f 0x23c429e40f38d1e) (w 0x232c35a8f0e9e73 0x3c3e22189a3161a 0x10c6bb8b0d152d 0x6645fa4a97821a)))) (q (q (q (w 0x2a5e54b8f0e9e77 0x1a363468d850659 0x1842556c5131559 0x3a241cd8597080a) (w 0x1be1ba81b300de 0x13341a08e510d21 0x36160fe8620880b 0x2a5c547ca8f0085)) (q (w 0x360e6c185f0952f 0x394621884290025 0x19f477c8ea31b25 0x14b43018af69d13) (w 0x393e72785f49df3 0x3c3e07488010fb5 0x7aa79ec0e90f75 0x12fc35641eb85c6))) (q (q (w 0x3a0431784f10456 0x27642ff8c8b0b8e 0x1f3a740c67d159a 0x3be279fc84301ea) (w 0x16c6e54ef986da 0x3b40868a330556 0x2a827a0cb4d0886 0x3c3c73d4aa1887a)) (q (w 0x1f3a54bc9a3152e 0x2c3454b4f0f81d2 0x3d0e4ec8e0a952f 0x2092547ca97151d) (w 0x10142304a979e5a 0x1182202c44312c2 0x30ea796c4cd1186 0x279c3514f458a22))))))) (q (q (q (q (q (q (w 0x3d1e27f89df1c82 0x274e2e389d30d21 0x10e44ec85ff0c59 0x171c33e8e81159a) (w 0x3d4169826c9d03 0xf2427c89dc84db 0x150c51b803107e2 0x13540b0845f08c2)) (q (w 0x158402184430f7a 0x208a7a4c8291922 0x45c29e4f259e4a 0x8bc6b484cd08c2) (w 0x120c240835f1ab6 0x13dc6c987df0886 0x5cc54b867d19ea 0x2fdc7a24d5b951e))) (q (q (w 0x198c6f08d5b1046 0x2a5c33e85f719ea 0x3d1a6adca8f02e6 0x34143de4f4585f2) (w 0x29327a3c04304e6 0x7bc155835f0bf6 0x3cb46d3810d029a 0xbe454b87df0886)) (q (w 0x7ac6ad88330086 0x2a3c0b98f47102e 0x356e1e48c9883d7 0x120429c80bd00b2) (w 0xd044c284f70906 0x1334230845f0062 0x110c41188331986 0x10c75581eb0ac2)))) (q (q (q (w 0x13b42fe8c3a9d57 0x10e4661862d09ca 0x3aac0f585c71066 0x328c1038d5e9e5b) (w 0xafc0a74d5f8aba 0x7bc20682f102aa 0x184c20783190642 0x18b411d8201045a)) (q (w 0x1f7c6af84391bd6 0xafe16486950b8e 0x276421c89531bd5 0x3aac79689f1057e) (w 0x10c22181eb0b8e 0x3d1c40b41eb8fbe 0x254e2218f44857f 0x2a3c0b981eb1e91))) (q (q (w 0x1f7c41986631e4a 0x7ac6488c9b104e 0xafe15f8a8f02e6 0x2d146afc5051e81) (w 0x1417c8d9d021a 0x326c4148561057e 0x5cc02181eb1922 0x2a2c79a41eb951e)) (q (w 0x307215fc8d9109e 0x355c2928e5b1402 0x364c2fb8cf5061a 0x5fc2ca4a018cfa) (w 0xafc2fb86631402 0x2242545c1eb151e 0xc3472d81ef0b9e 0x2a3c15f8d931a4a))))) (q (q (q (q (w 0x2a2c0c1864903d6 0x23642d088e4857f 0x21042d088429123 0x168479f8f349517) (w 0x2a3c0b98a8b1d57 0x25b64b688be9e4b 0x3aae5478eab02e5 0x3aac73981370f99)) (q (w 0xafc5458cc50886 0x20fa09bca8f02e6 0x357c5c342bf9e8a 0x10c09b82f91ace) (w 0x3aae7928b878afa 0x22f44ef858113e5 0x3aac0b98443119a 0x4dc0b98b871516))) (q (q (w 0x28b2792ca8f0086 0x55418b8d9f09ee 0x41c7938e11166a 0x2d141e884cd0216) (w 0x233c450896108c2 0x2a2c66284431d56 0x10c09b8173170e 0x337209bcf25151e)) (q (w 0x117c145874d096a 0x224c4b082731cea 0x1f2a25ac57d0886 0x110c25a826d1e8a) (w 0x328c0c285610086 0x28042e385730682 0x7ac2ae86151e16 0x12d415f884e896b)))) (q (q (q (w 0x3c2c02184431402 0x4dc0f5855d0c2a 0x309c21c8980896b 0x12d443684e509da) (w 0xc4c2ae8ca30ae6 0x4dc2e381eb0086 0x240c73a8d54896b 0x133466188f311ca)) (q (w 0x4dc221896108be 0x3a72436c005096a 0x31c414580e301ee 0x239413989731ce6) (w 0x2286002844311e6 0x22844b282c913b5 0x21b41a08e21030a 0x10c25a81370b8e))) (q (q (w 0x9cc68287ca90db 0x21b6021886d1143 0x26063df8a0d1b21 0xc8411d8a0f0c6d) (w 0xb243df81611403 0x391c41f8965099a 0x1584021886d109e 0x21b630a81370b8e)) (q (w 0xd0414881851c41 0x110c20284630592 0x8846b044058b8e 0xbe44f986a30b02) (w 0x13fc4ef89cb00b2 0x10c66281730886 0x3a7472f4b35951e 0x27cc1398e730352)))))) (q (q (q (q (q (w 0x2cd445f88c105f2 0x331420280e301ee 0x12d409b85610886 0x20fa25ac04310da) (w 0x12d4021886d1596 0x21b66838042896b 0x28342e3867d1b31 0x21b609b844310da)) (q (w 0xbe41398e731cbd 0x38c4f882c91597 0x110c4368cc5080a 0x101609b85610086) (w 0x1e743df815d1301 0x12d42028deb04ce 0x7ac02181370ac2 0x110c61488ca826f))) (q (q (w 0x13341af8eb2880b 0x7ac22184610902 0x33d427b86631b26 0x60c2ca44818cfa) (w 0x198c24084b582fe 0x372a202c4050bee 0x47c240c4fd0b66 0x59c6ce810d1466)) (q (w 0x21b622180df01da 0x10142be80431196 0x12d47448136880b 0x101620285f70cc6) (w 0x12d626684d51d19 0x21b41e485a11931 0x28cc08f854300a2 0x5cc06f8167021a)))) (q (q (q (w 0x110c230845f0062 0x22444b684b51303 0x2a3c0218173080a 0x7a2202c13703d6) (w 0x10c20289531182 0x357c6ce44b5800a 0x15f425a895385f2 0x1f3225ac043080a)) (q (w 0x339479589f18b42 0x2a3c0b9896d0086 0x39b2202c4b5080a 0x274c4ec89611a4a) (w 0x193c71083410c92 0x4dc221819917ea 0x7ac30a84051e16 0x12d47358960896b))) (q (q (w 0x10140cc8e210682 0x7ba202c13703d6 0x1ffa25ac9d916c6 0x2b8a4e9c7fd0b42) (w 0x5fc0c188150bee 0x17ec51a8df695c7 0x200c0f44a3583ce 0x140f58a35096a)) (q (w 0x110c23084cd1b4e 0xcec6ab4a35826e 0x21c400e8013067e 0x33d474385110a36) (w 0x2b8c736867d0bee 0x15f44a9804290e3 0x101451a81eb10e2 0x27c43e74871826e))))) (q (q (q (q (w 0x21c40218a8d13e3 0x27c251aca8f02e6 0x5cc4388a3501d2 0x4c19f4871951e) (w 0x3b1c4f8c019003a 0x1394276864f159a 0x6647858efb17ea 0x185409b840510e2)) (q (w 0x16943e6413783d6 0x1d0a202c0e9144a 0x193c34747439636 0x28d62828dca90e3) (w 0x10c086894d03d1 0x4dc202894d800a 0x312202ca8f02e6 0x3162218f351ce6))) (q (q (w 0x236c5a281671e51 0x110c23083d10662 0x168c4214a8d92c2 0x168c4624b359092) (w 0x23442024b45917e 0x118426a87bf11a3 0xb2c2634b638886 0xd2c6054b8783a2)) (q (w 0x302e3aa83a3099e 0x1cac3a68cdd170e 0x3d141398e731cea 0x158422180e301ee) (w 0x15f40218005080a 0x116400e4b6396c6 0x2f8c56c87c50502 0x198c60e886113c6)))) (q (q (q (w 0x1f8c15f884f0cfa 0x15742af80430886 0x1f2a15fc40503d6 0x157415f826d16c6) (w 0x3372136c043080a 0xe8c2bb87550aae 0xa2c1a08c99030a 0x3554741845f1596)) (q (w 0x2e1c221890318e2 0x3dc35f856104e6 0x28f215fc0c501c6 0x337460582f909fe) (w 0x1cac37982bf0e9a 0x3dc73a8b870d6e 0x39cc2b080c501c6 0x2d14221827317e2))) (q (q (w 0x5cc002826d166a 0x101409b8a8f0086 0x9b650688d0818b 0x2c4a15fc84503d1) (w 0x198c60e81e70a3e 0x1f8c15f8953109e 0x15f42ae855f04da 0x14062840503d6)) (q (w 0x1ca472e40c58086 0xb441e88b4d0696 0x22142308ef50066 0x2fc4739896112e6) (w 0x1f52136c44304e6 0x3bc13642bf8b46 0x4dc0b980c5166a 0x10c00284050ac2)))))))) (q (q (q (q (q (q (q (w 0x38f43ad40c5951e 0x9b60f58405018a 0x7a609b88e703d1 0x7a42d18a8d117d) (w 0x5cc021826d000a 0x7a62028561151e 0x7a42be886d1cf5 0x22046aa44598086)) (q (w 0x240c4c080df01da 0x110c47388c511be 0x168c43688be8eb7 0x1422c81730eb6) (w 0x4dc547804303d2 0x1a1c1998e6c83d3 0x9c47a0829b05f2 0x3b45198d6d07ea))) (q (q (w 0x367406f810d01d2 0x15742ba857d0886 0x31406c80430332 0x7a413681eb080a) (w 0x4dc512894c8087 0x3142d18f0e818b 0x2a3c0218173129a 0x316083811a8087)) (q (w 0x2472083c10b0235 0x5542aa854f176a 0x19fc43c413789d6 0x139c2778c3a83d3) (w 0x13dc27f86cc83d7 0xcce4ab894284db 0x11e2202c5fb0c69 0x110e1ad8a610082)))) (q (q (q (w 0x251455f8aad0a9d 0x231c27584a5118e 0x19f443a892488b3 0x1d6e0ad87bc8d0f) (w 0x372a436c7b90a81 0x13b4687487587ea 0x1294644488189ca 0x7ec0f9862691a3)) (q (w 0x37bc10581a29207 0x13bc41c491d838a 0x8ac0f7494589ce 0x139c2778e8a8457) (w 0x1f2c4ff87da929b 0x149472c4953899a 0x91415b49618a5a 0x28f627587c69303))) (q (q (w 0x1c12546c20703dd 0xc82565c2cd05aa 0x1c124c0c31b1302 0x2dda56cc2cf05ae) (w 0x394a5a2c5cd1262 0x2d8e33e86630a3e 0x1ba11ec23d1c69 0x9d4146406f80f6)) (q (w 0x217c2d98dba970f 0x368c44282ff05fa 0x25cc15382a919e6 0x532605c10d04e6) (w 0x4346e485df1c1a 0x2d8a21fc10d087e 0x334c6be883f147a 0x213c02187e3021a))))) (q (q (q (q (w 0xbe421f4c27906a 0x302c644c8351853 0x35346d14c0b8afa 0x9cc4b981850552) (w 0x302e6058c27021a 0x1bf2613c44b1ac1 0x3584379844b17e2 0x16cc0fc82af035a)) (q (w 0x368c442821d004e 0x9cc4b98e030552 0x257266ec10d000a 0x279e5048d0113ce) (w 0x554468883f04da 0xc4c086857d0236 0x3fa136c0431076 0x13ac65b847908a6))) (q (q (w 0x302a672c353094a 0x9b62be8cdd04da 0x3964682c30b1e39 0x198c19984e709de) (w 0x20ec3f1826d109e 0x15f40218c0b19ba 0x10ec66d89ca84db 0x9b466e88169397)) (q (w 0xbfc613426d8afa 0x146b38d010906 0x7cc1904c0b821a 0x279a613c2d10522) (w 0x1f5a4f3c4ff021a 0x16c2434cdb82b6 0x349608882a91a0f 0x2b7a43ec4a510f9)))) (q (q (q (w 0x13ac43e8adf894a 0x21f606c887c9a9b 0xce26afc0e70f79 0xd641e28019003a) (w 0x59c18d435b86b6 0x36460218df09adb 0x120a6ccc3cd0c41 0x33cc3e04d9d8882)) (q (w 0x9b464480e7021a 0x153c25287c69913 0x55427b87cb147a 0x16c08f8a09090e) (w 0x140218d61009e 0xbfc139810d0552 0x37407580e71c06 0x36ee136857d1b3f))) (q (q (w 0x11f415585051d89 0x14086814d1ace 0x34046838c0a8a0b 0x5c44684c0b821a) (w 0x20fa468c0431076 0x32246dd88d113ce 0x32261788d5091a3 0x1f2a683c4eb16c5)) (q (w 0x16cc6b04dbb9a9a 0x39c06c8dba9bdf 0x39c02187c704da 0x14447454dbb84da) (w 0x336467a8bf70b9a 0x1f6c3e5867d0cc6 0x23446dd826d01ce 0x9b407380430f8e)))))) (q (q (q (q (q (w 0xaa417b8dee97ef 0x9cc7018dbb823e 0x23443ed4def821a 0x37ba6fbc26d01ce) (w 0x15f419987c11456 0x1f0c3dd80dd01d6 0x1d4c35847c381ce 0x13bc74586030a5a)) (q (w 0x19f407387c309ce 0x120424247538cc6 0x16cc36244818906 0x37da6f7c0050f87) (w 0x1d4e5fb826d0ea6 0x2541b6842d0821 0x9b43a98d908823 0x2fde1f78bca8ea7))) (q (q (w 0x1e726c8c52d1bb5 0x1ac457b82f1108e 0x2124331860306da 0x1104240811e9bb7) (w 0x10c41d834d08ee 0xd5409787c48903 0x266423b84cb0b36 0x25846ed8e5908a2)) (q (w 0x20fc33e857d0902 0x20d4086883b1a0e 0x205c3f180430666 0x9b407280db01b2) (w 0x213c683883f02b6 0x10c41d87e311a2 0x10443ce426d8ea6 0x1ac436682f11242)))) (q (q (q (w 0x13bc72c86030a5a 0x15f4424826d09ce 0x341c41f86630cfa 0x20ec3f188d1109e) (w 0x3962136c7530086 0x1494296841189de 0x364c67a8c631ad2 0x1206331867d0fc6)) (q (w 0x20ec240826d0f7d 0x1d4c468884f0086 0x1046273841084db 0x140c240c4490905) (w 0x166e2258daa8a07 0x1e6a366c0210679 0x100c00c48d18492 0xb4c3e3496187b6))) (q (q (w 0xd4c5218d0c9333 0x3c46ac4a438b8e 0x318e273887881e3 0x341e273845108e1) (w 0x24526d5c2d70e3d 0x37de0ad8ddb81ce 0xa2408d4e0d8faa 0x25943e685b9177a)) (q (w 0x384633e82c9159a 0x31b271ecf0b13a5 0x384408f828b00e2 0x43413282a9034a) (w 0x24c4a34c6d84e6 0x5941948797160e 0xaa40d28c6d02aa 0x434185827304ca))))) (q (q (q (q (w 0x37dc3e787bb0f7a 0x250c4c386ac928f 0x317c61d81eb0a4a 0xbb24c3c30b1a2e) (w 0x132c343868f0262 0x1aac5c0864b09ce 0x19f462f8e851a2e 0x804215863298db)) (q (w 0x2e042e785fd12ca 0x35a418684e703de 0x1f9c7428e5518da 0x317c33e8285128e) (w 0x38461a08bc8928f 0x2b8c5418c5f1d09 0x251c34a867d19ea 0x394e6fb87da928f))) (q (q (w 0x3a2a72fc7df130d 0x2c1c72a85251bee 0x2532735c30b1a2e 0x317c73589431bee) (w 0x994778830b1a2e 0xe2c31a4e5f9cbe 0x39ae178891e8717 0x39640f785251ca9)) (q (w 0xb9c17482e10fc6 0x261a739c30b1a2e 0x139c72c83c517f6 0x317c68b8e731286) (w 0x15845994e738616 0x203c4164e7585ce 0x39d44698c4f03de 0x14b478e86ad0c12)))) (q (q (q (w 0x252c27384ef1882 0xc2c73988491012 0x39d60c88294989f 0x262c768893b0ca6) (w 0x20cc4c5c2e704ca 0x313e627884f102a 0x2e04186c30d1a2d 0xe2c2394e87984a)) (q (w 0x114432d438b88ee 0x3aae0c08183078a 0x11da6c8c5fd1b21 0x4c00c833d01fe) (w 0x174c1ad83c5003a 0x19f41878d689d67 0x3b463278acc9d8b 0x334a787c0e70241))) (q (q (w 0x19fc1ad4f2581ce 0x322a75acc8b1d6a 0x19fc6204f278cfe 0x21e41f184789e53) (w 0x11c2795c67d124a 0x3647244f2d8ca2 0x278423b4e4988ee 0x144467a49e18af2)) (q (w 0xbc427b8d669e6b 0x3d062968e549e7f 0x2c047a2c155149d 0x3d1e27584a502ea) (w 0x19441738b211799 0x2c1c0794b21931e 0x8c41aa87d281e7 0x11cc23b838b071e))))))) (q (q (q (q (q (q (w 0xb241d0438f83ba 0xe3c328868f0f96 0x20fc3fc80f304ca 0x55c55087a8871f) (w 0x3cc086811b02aa 0xe3c06c87cb0ff2 0x345a1c7c7f91316 0x2e4c08d47d38616)) (q (w 0xa32550c10d1c06 0x19f434782c91526 0x2462549c83f04e6 0x3641c584411b02) (w 0x17fc0ac810d0236 0x2a4c25a87cb04aa 0xe2e42c87f90d0e 0x21640ac8ddb107d))) (q (q (w 0x3647a08f429527 0x1fe408681590236 0x139c2778dde9727 0x7ba7a4ceb5179b) (w 0x1a042af8e5b0076 0x2c1a7a5c5c70c9e 0x33f201dc2650076 0xb9c14a4cfd8612)) (q (w 0xaa27a6c17d0302 0x15ac32085591ac2 0x36c2d984770682 0x46c08f80d901ca) (w 0x1bd43c04f4f821a 0x13ac2528e709ea3 0x3d567a58eb49ea7 0x2212767c2e71d9d)))) (q (q (q (w 0x13ac4a182c91abe 0x357e275894b102e 0x21e2794cf2910f1 0x182467e4b0f961e) (w 0x6d41bd859c99fb 0x3845d541b58c0e 0x15ac02188850b62 0x3d14795437b8ab2)) (q (w 0x21e408684a5157e 0xd22303c67d09d6 0x114465b4f578e56 0x33644a586071d66) (w 0x194c14a4f5989d6 0x3d6e173898f0332 0x2c1c3f183a10f75 0x250c4a58cfd0592))) (q (q (w 0x360459b4f5d89d6 0x36423b864b0882 0x434701888505e2 0x56443e811a9b03) (w 0x21f608688630faa 0x53454d82f11b65 0x10a42a54f5f821a 0x1ab27b1c4a51ec3)) (q (w 0x3d966fc8f210c1e 0x32e27b3c0c701fd 0x194c1738e750bb2 0x152a7b4c4eb10f2) (w 0x34aa7b5c4a50862 0x24c46634d2b885e 0x24c6275835b1d66 0x154a759c3c50679))))) (q (q (q (q (w 0x3b227b6c42f0a3a 0x369c25a4ec98a36 0x17e42fd88811b4f 0x13dc2434f6f8fe2) (w 0x343a7afc10d1ebe 0x3d042854f718b9a 0x14b476a450b9a2e 0x317c33e882719ea)) (q (w 0x3bae2968eea9dab 0x139c612830d1cc5 0x210c7758e651caa 0xc3662f867d0ffe) (w 0x139c612c5251cc9 0x3bae7918d1717ca 0x1f3a627c615189d 0x135c2a14f2382b6))) (q (q (w 0x1f7c4c388329ee7 0x1d436049879032 0x41c5d2c3b1174a 0x2d5c0738121018a) (w 0x31627f85410796 0xbfc07285871ac1 0x46c680895d00b6 0x434504815b1ace)) (q (w 0x261c27f87bd0b36 0x3a1473241079036 0x3dd662f894b0fce 0x139c7428e551d0d) (w 0x1f9c62f867d1eea 0x1eea72ac2851ce6 0x41c4114e8582b6 0xb4c178809a820f)))) (q (q (q (w 0x3a1e0f587bd1a2e 0xb242b583411b01 0x3a1c492868f0b72 0x19f476a85a10ab2) (w 0x3a8a743c1071066 0x3a8e33e8d171e82 0x3a8c61d81eb1849 0x1f7c419881718be)) (q (w 0x360c1b44c259d0e 0x277c2c3822107ee 0x24243518a2d054a 0x13fc4de82f90222) (w 0x1ef21b4c6150223 0x28b629e89df82c2 0x209408383691849 0xd4c4f041079046))) (q (q (w 0x193c32882e905ce 0xda62e38c8b12fa 0x13fc1b484cd1471 0x41c40c87bd130e) (w 0x2d4106803486d3 0x19441a98e48930f 0xa4c23b49e19916 0x171c40b83531622)) (q (w 0x27844be8c8b0ca2 0x5846bd8d1693c3 0xb2441981eb0f7a 0x25944194c2593c2) (w 0x28b2612c5c7184a 0x27842668c2509fe 0x41e411810706d2 0xccc3de837b104d)))))) (q (q (q (q (q (w 0x1f7c40c8833102e 0x16e464882c9104a 0xda610785d9078e 0x57c3cd825f18c1) (w 0x20641708b070f7a 0x2d21bdc1550fbe 0x1e6c12f809302da 0x206450582e1160e)) (q (w 0xf7c27f87df105a 0xda410785d907d2 0x17641ef83e906f6 0x9b441340b5841e) (w 0x20cc27f882d1546 0x2d4492868b0cea 0x2d41738818816b 0x182468a40b5820e))) (q (q (w 0x25c01a43698612 0x104c3cd809784be 0x14f429c815502be 0xba4583836914da) (w 0x20640f587bd05c2 0x13bc266847b0fbe 0xb8404b8b0686d3 0xda405a409785d2)) (q (w 0xdee0aa8b8a816b 0x10843cd816d16c9 0x8441bd85430826 0x13340f585d9040a) (w 0x20b44b2894307ca 0x209c59c826c8423 0x20b434786751546 0x11ec1088a6d1066)))) (q (q (q (w 0x57c54f879a87d3 0xfa4266853d0f7a 0x1f7c40c821114da 0x2d608380b508f6) (w 0xf1c108c7391cb9 0x134410843e990f2 0x20b43de8245082a 0x15041e5881b1052)) (q (w 0xb24190831b0a7a 0xfa2108c107016a 0x20b441982450cfa 0x13f427c881b1052) (w 0x2d4190831b0422 0x2d44ef82c9020e 0x106c17989828423 0x206c414882d048a))) (q (q (w 0x13f427c83e9842e 0xc8418d853d0a86 0x84426689df0592 0x1ce2108c107016a) (w 0xc844c0861b1b8e 0x15041e587b9105a 0x277c27f8bd119ee 0x41c05a82c90422)) (q (w 0xc6c11f8aca8423 0x106c39c8e5d063e 0x58429e854309f2 0x17643de83ed03e2) (w 0x1a3c1f284cd03d6 0x20a440d867d12ca 0x19d44b547b9905a 0x278629e84cd0d1e))))) (q (q (q (q (w 0x1ee44198a6d13be 0x41c05a821108f6 0x192c5358884816b 0x2f5c23b421194aa) (w 0x30ec125845103e6 0x8442ef86090c42 0x108459e83530e22 0x206c29e854109a2)) (q (w 0x20643ef8f171052 0x24942e985b90426 0x3846b784c68423 0x22142d885df0516) (w 0x84427b86ad04e6 0x326c1b489250b72 0x255c3de8817104e 0x20cc58382e71e2e))) (q (q (w 0x206c3ef882d1032 0x1f3a108c2c90ac2 0x182678d84c78cc6 0x8423dcc8ed0f7d) (w 0x8463ad80b5020e 0xd6c00e833f1c65 0x13bc27380190026 0x177c653832891db)) (q (w 0x13dc3cd86ad02da 0x28b62a1853d0842 0x8ec310852d1b65 0x209c64d8a2d06f6) (w 0x13340f58f1d0cc6 0x3c5c4b289430b72 0x1f7c41688191066 0x28b60ad87da86f7)))) (q (q (q (w 0x2d4083821106f5 0x174c0cf8b108423 0x24c0b6898718f2 0x104c3cd835304ae) (w 0x2c1c27f85411416 0xb9c1b482e90fbe 0x95c73f43699032 0xda40aa815f0f36)) (q (w 0x20b440c8b070f7a 0x84405a81070fbe 0x2a7c505879a86d3 0x41c27f87df105a) (w 0x1a3a108c3690422 0x6d400c43699e5a 0x8463ad8210836b 0x20621bdcab50fc5))) (q (q (w 0x41c41642118422 0x121c02d8b7c94ab 0x91472e8d011a52 0x1ef408683210636) (w 0x29ae414881b0592 0xbdc179824518e9 0x209c19080eb01ba 0x9b408d82731c06)) (q (w 0x434414881b102e 0xbcc7b9898294db 0xc8418d824507d2 0x29b44ec87bd0426) (w 0x20a453584fd09f2 0x844083881b0fbe 0x8444ef8a550592 0x39406d8dee87d3))))))))) (q (q (q (q (q (q (q (q (w 0x5840868d29023e 0x20cc33e817b0f7a 0x7aa52aca550422 0x209c347855d17c6) (w 0x29544198c9b0cfa 0x2d61f480b5020e 0x2d44ef84ff13c1 0x2d6411821107d2)) (q (w 0x4344ae41078a5e 0x91472e42118bc2 0x4fa1f4c3210636 0x4fe07281210046) (w 0x3dca4f0c143010a 0x374426f4a558836 0x178c1b0893c89bf 0x29b65e888f294d7))) (q (q (w 0x17c255ac4ff10d9 0x18ec484869d044a 0x2c4632a85788be3 0x14f259cc4ff0fb5) (w 0xfa25b2c4f909a2 0x4e44424b8b9596 0x134459e41398276 0x3a4a5ebc5410a7a)) (q (w 0x251c4344c2584c6 0xfa474a8aca928f 0x264a653c73918c3 0x251a4c9c5a90b56) (w 0xb24500494789fe 0x19f46618acd099a 0xc443134a018b8e 0x345652a8ca699ef)))) (q (q (q (w 0x397c70182f118d9 0x120a636c2851c1a 0x105426f8449021a 0x10c2a0853d0796) (w 0x4340f14d6f800a 0x137c1eb86270476 0x78e00280430a86 0x47c07580dd0f85)) (q (w 0x78c210810d0236 0x1f446b784fd09f2 0x9cc00281071bb6 0x16e471241e398da) (w 0x137a3e1c9250f9e 0x1f0a6b7c61f07ae 0x22126bdc539099a 0x1c840758301055e))) (q (q (w 0x106c59e8e0f1bc6 0x120c2248d7b082a 0x14692859b090e 0x31b4142826d0d2a) (w 0x434154821d0fa2 0x78c0ad8e0304e6 0x1f0c216894c8e43 0x3d7c1318081016e)) (q (w 0x30443e78797046e 0x37436042378c2a 0x8dc3e047c381d6 0xaa439084f70a6a) (w 0x5540ad8165021a 0x9cc1368c6d03c6 0x21120f1c107050a 0x2f2a11bc85f132a))))) (q (q (q (q (w 0xf2c24383ef09a2 0x3dca390c5410a7a 0x1c846fe8c11883a 0x1ae435b86c700ee) (w 0x1efa390c02501b6 0x8dc39087c1132a 0x46c08f80d90b66 0x1e5a11bc10d000a)) (q (w 0x3496185832904c6 0x56c0b287b90f82 0x41c0f1823702aa 0x8de0b08dda83c7) (w 0x3512087c42d021d 0x150429e84830892 0x2a6c23e8a5e9a8b 0x19ec362817b0be6))) (q (q (w 0x1d5c6a284fd09f2 0x1adc35986bf0efe 0xbdc17985b31ac2 0x47c15480eb01ba) (w 0x10c0868cd31c06 0x9cc33e8695000a 0x78c0b381e3046e 0x4f40538320846f)) (q (w 0x150429e86d90d8a 0x4f601280050b36 0x6341868bbd119d 0x239c3768e891402) (w 0x16a440181d3108a 0x47c012872116fa 0x1efc4a68e8c8be7 0x2d3c17887d51a2e)))) (q (q (q (w 0x9400285f30db2 0x434669811f0b66 0x10c08381e3046e 0x9406d86c48be7) (w 0x161c26386b08cf7 0x35bc2a144c78bbe 0xbc43e884c702f2 0x112c6d88b4f090a)) (q (w 0x17cc0bd867b0db2 0x4f427b84fd09f2 0x334c08f85b3004a 0x19f40028043021a) (w 0x78c0b3823703c6 0xf2c2248bf6827b 0x121c24185410a7a 0x1c843ed417994da))) (q (q (w 0x940bc84ff11e6 0x43408d811f0b66 0x33720bcc13d000a 0xfdc2c38dcb01d6) (w 0x257472941e380b6 0x434243859b03c6 0x17c47a881ac83c7 0x28b44ae83f70b0e)) (q (w 0x434243805b0906 0x32ac5518ea6846f 0x16c31d82370fb6 0x34042438483043a) (w 0x56c086813d1ace 0x5e40ad8b3902f2 0x11f42c4413d827a 0x1fc3c741798c7e)))))) (q (q (q (q (q (w 0x112c36c423780f6 0x121c01280510e42 0x350408f811b0906 0x9c014857087ef) (w 0x17c60cc8cfa898f 0x26fa2f9ce5f1ce5 0x376c3e7467b9322 0x17cc59a8e0d0b46)) (q (w 0x213a2f9c26d027a 0x78c68047579ca6 0x139c72c41e3821a 0x152401d84331d6a) (w 0x1f8c54589351a96 0x371a01dc5a10b46 0x104c26f86350bbe 0x150429e83cb018a))) (q (q (w 0xec27f886d14da 0x41c02182650eae 0xee09e85a304da 0x2cd4062c4ff03c5) (w 0x4f42d1803b11f6 0xee2f9826d000a 0x210c66e8d9f11c9 0x9b42f9803b0eaf)) (q (w 0x251c63681e28077 0x20d442e85a310c6 0xee09e826d0076 0x78e1ef83db0ae5) (w 0x168c2be81111121 0x28046ed87cc8223 0xf6e09e85a10076 0x396479086491e39)))) (q (q (q (w 0xd4c27385cb0ae6 0x2a2c49a8e47159a 0x1a5433e8c5f07b6 0x9b401d8313020e) (w 0xf6e09e85a10c2a 0xd4c06c8dcf0ae5 0x4346ed8cd312a6 0xec08885c70a5e)) (q (w 0x213a2f9c3db027a 0xec1ed85f31c72 0x3ac06e8dba87b7 0x4341398cdd1246) (w 0x1f522f9c0051086 0xf6c424810d1e4a 0xec13685f30b46 0xd4c710403b827a))) (q (q (w 0x1ff44c543db8332 0x168408383db10b6 0x1ff477545f3827a 0x10044e747d198be) (w 0x23b43248a770bfa 0x3cec7858cc3159a 0x21b633e86150332 0x4f42d081070fa2)) (q (w 0x41c1ed81108fa3 0xec3e885f3027a 0x21743ff898a8223 0x279c627886887b7) (w 0x3954142810707b6 0xc323e8c1110076 0x26f4472430d850a 0x33d2186c10d061a))))) (q (q (q (q (w 0x23b633e8d931e7e 0x112c0038ea51465 0x16cc27e87210db2 0x46c08f83f7004a) (w 0x279c47983f7821a 0xa14021830d11da 0xec00281110fa2 0xb9c56b89c48223)) (q (w 0x1d0c431830d8332 0x1d0a390c57d0b46 0x1c86390885d061a 0x16944318a4f1329) (w 0x1df403d89628fa3 0x3f407d84ef0bb2 0xb9c4ca894b12ca 0x2c523e8c7d110b6))) (q (q (w 0x1c843e888ed93ce 0x1f46083813d021a 0x1f442f8c5f10e41 0x44401d813d020e) (w 0x15f447383f68e43 0x1bec71143f78e86 0xbdc02d81ad0892 0x359c68084870906)) (q (w 0x233c2be87d1821a 0x1f3249ac13d0b4a 0x4f42d288cf1a2a 0xfdc49a84fd09f2) (w 0xa1409e80430e86 0x34042c0848687ef 0x23ea49ac10d0b03 0x24d427b84ff1dfa)))) (q (q (q (w 0x60c1a98edf0b46 0x4f40838199138a 0x13fc77e88e4926b 0x236c46f87d109ee) (w 0x271476f8183126a 0x41c1fb819906a6 0x41c1fb819919f6 0x1401d81110e42)) (q (w 0x21742d0885a8077 0x397c06288908223 0x31609e8a8b0222 0x4462a4843d0f2d) (w 0x1e7c133843d0815 0x56c0b283530222 0x41c23d80c50b8e 0x17cc1ed40c582aa))) (q (q (w 0x31601d8107018a 0x56c72a89e70fb5 0x31601d80c504da 0x31606281670075) (w 0x56c088c2bf0f9d 0xafe062803b027a 0x5940aa8d251455 0x23b40ad82850f72)) (q (w 0xec09e810704da 0x9b21edc2bf018a 0x41c15f83db0be2 0xec0b380c5027a) (w 0x369c12a84048077 0x373c6118690818b 0x168c42e41078c9e 0x60c4e2413d90c6))))))) (q (q (q (q (q (q (w 0x21fc35e42bf82fa 0x42c0c786e70d66 0xa4410b827504ee 0xc6c146811b184e) (w 0x9de16980e70642 0x9dc1edceff0241 0x9b213bc2d301ce 0x3d1a1fbccfb0332)) (q (w 0x13ac6d484f71b3a 0x5c440c4405821a 0x12942758b448817 0x34ac7978c3a8be3) (w 0x13ac25284390be2 0x2dfc41945f3816a 0x2b2a390c82d104a 0x102c2a747d196fa))) (q (q (w 0x357c419821109ee 0x208c40c84eb105a 0xec41184a50076 0xd7c235839290ff) (w 0x3d7c58f8f2b1e0e 0x11ae25284eb0cfa 0xadc3a288470845 0x16f42dd87390e06)) (q (w 0x39ba15bc6210c4a 0xe4c2a68c3d069a 0xadc468843b02de 0x1c842f0835f1b8e) (w 0x2094535846b1066 0x13ac41688291036 0x326c01d8823094a 0x358a15bc5f310fe)))) (q (q (q (w 0x393440b446b9d8a 0x194456085790d22 0x30f2390c0d90caa 0x2bc461d88d102de) (w 0x20cc39085b90ba6 0x32dc56f8d0708d6 0x129443f82b706a6 0x208c3ef882d09d6)) (q (w 0xe4a15bc5f30076 0x209a390c39d00ca 0x5c40ba42b7856e 0x21fe20f861e8e8b) (w 0x3da4173834d06d1 0x23b63fc898a91a3 0x10ac31b86891541 0x1f2c476883f01ce))) (q (q (w 0x2164132838f179a 0x1d121c7c03b056e 0x2e02476c38f09d6 0x10e42528f2f1ce2) (w 0xe3c47684eb0be2 0x39c6d58884871f 0xec46086950f96 0x11f471748ed9c06)) (q (w 0x232c1088b7f126b 0xec1398e0311da 0xb924a3c5591d82 0x28724a9c9951e8a) (w 0x2ac423e89918d32 0x17841088b7f1b92 0x251c41f89531196 0x156401d87f9021a))))) (q (q (q (q (w 0xec45e88c5056e 0x372223ec38f0e86 0x55c3d449479322 0x13dc1088b0e92a7) (w 0x2afc2a78c3d1e52 0x129427588d09323 0x13ac0b8899091a3 0xe3c23e84a50c0e)) (q (w 0xec303885888fb 0x3d8c7b58f1e8c0f 0x181c434821109ee 0xec42c84eb10c6) (w 0x3d92108c38f08fa 0x1a1c28f88790766 0xe3e275867d1286 0xc640f980331e6d))) (q (q (w 0x16e41648cbb1792 0xc662758cd91286 0x2bc223ec1f315e1 0x2e4c5494607848a) (w 0x232c1c58bcd0f96 0x5321c5c03b0626 0x1a1e08682f9195a 0x347a4c8c1630241)) (q (w 0x1a1c1c549bd82b2 0x101610882b7080a 0x28760858363090d 0x5646be8b7d1715) (w 0x293e08685b1145b 0x21cc2ac8ec10f96 0xec462803b1182 0x36b425c864494db)))) (q (q (q (w 0x112c2cd827b17e2 0xcc1a487250d66 0x21e465d8bc9078e 0xec0218cd90b72) (w 0x16c400284eb0ab2 0x293c3ed472594d6 0x21f43928a6b91e6 0x23ea392c0050626)) (q (w 0x14392867d14d6 0x8442ac85b514da 0xe3a392c4050e86 0x16e466c438f8626) (w 0x1f6a091c8930246 0x29b414289bd071e 0x1c9410884050e86 0xc4c18c887c871f))) (q (q (w 0xc665a785b10246 0x23ec4798a2d0fb5 0x16c415581a90632 0x1c941c78123021a) (w 0x10143a1821114da 0x250c1648d808247 0xec45e84eb11b2 0x1f341098a4e8633)) (q (w 0xf8c18c8841096a 0x33644a1820f0bb2 0x233c46988d909d6 0x48c45e88770ffa) (w 0x84420287430076 0x9de0ac82768247 0x48e10886870245 0x3c2c2758f551915)))))) (q (q (q (q (q (w 0x3d747ac42118c2a 0xe3e06c8ade8633 0x101654d82a30b1d 0x66425acd89196d) (w 0x15246a48f488e4b 0x1ff642c85c704ca 0x10144ae85851269 0x6a447688cb0bc2)) (q (w 0x43470182730552 0xec3fe88c50076 0x1014186883e880b 0x2452186c03b10b2) (w 0x10167018885062e 0x158443bc2770f95 0x1f2a43ec30d0076 0x27142ab8ec1145a))) (q (q (w 0x21b4462810d0b62 0x66418688c110e6 0x21b601d887d107e 0xc3443686871195) (w 0x21dc41f430d8076 0x1ff41a98e210332 0xec18685a3118a 0x66c25a430d8ac2)) (q (w 0xa14275868799ca 0x1c9441a47fd861a 0x2a6c34d848690db 0x1a1a43bc10d029a) (w 0x13ac3fe886d1eb6 0x1a1e15b8123061a 0xc34275838f0809 0xe3e15b86870246)))) (q (q (q (w 0x73c11f8edb1dad 0x66409b8914880b 0x129456f84b501b2 0x48c1c7830d09d6) (w 0x35941ce4123856e 0xb241d08608826f 0x13ac4a589431086 0xc3601d8123117e)) (q (w 0x24521c7cd9f19b9 0x1a1e0aa860981b2 0xe3c4218ced1642 0x13ac15b830d11ca) (w 0x48c466803b117e 0xe3e07387ce861b 0x3d3a3fec12319ba 0x27640ac821308d6))) (q (q (w 0x16e43fe88430f9e 0x21ec4728cd91286 0xec45f84eb0ffe 0x48c186885d119a) (w 0x121451a84828ffb 0x1e8c58080490882 0x47c06c802501b6 0x1f3c25281591afa)) (q (w 0xc3442e87fd021a 0xec09188bf0ffe 0x3d6c18c8756861b 0x22fc186821109d6) (w 0x84615b803b0246 0xc342b082770f9d 0x846091821110ba 0xc3410887251085))))) (q (q (q (q (w 0x48c45f84eb056e 0x144c73142118076 0x12946d485f11a56 0xec45f84eb0e86) (w 0x4da108c1230422 0x114c0cd879300f6 0xd4c65b84b51a0e 0x22fc2758211094a)) (q (w 0x4de01d82b70246 0x8463268657036d 0x24ec15382711ce9 0x98c52542b785e2) (w 0x79c0d889a6861b 0x47c06c80711e86 0xc343d48157122a 0xb9c08687cb056e))) (q (q (w 0x4dc42c80b504da 0x2d9a15bc03b0ff2 0x9b409b43198e46 0x3a542d98a2c896b) (w 0xe2c08688c5023e 0xadc460887302b2 0x141205ac03b016a 0x43448a891b01ca)) (q (w 0x2d417c8b4d02b2 0xee01d87cb056e 0x2d632a864b15d1 0xade3488b2f0535) (w 0x6d63d181b513b1 0x19442ec8d9b08ed 0x2f3c4c786930416 0x20621c5c4eb05ce)))) (q (q (q (w 0x2d8c3ed447792ce 0x6d60da82b68a0b 0x1954228834d0fce 0xe2c32586510cb2) (w 0x12942758b0107ce 0x12d42758476856f 0xd340da438b8076 0x194432c865508a2)) (q (w 0x13ac58083e70c96 0x14120dac7df094a 0x58c3dd87971396 0x43448a8d7d02aa) (w 0x17cc0da847781b2 0x129425a84eb026e 0x1f9a0dac38b0076 0x10e4062438b9e9a))) (q (q (w 0x10a469189b4818b 0x2d42cb839b163e 0x1e241ba81b300f6 0x234415b80fb01fa) (w 0x4dc252838b018a 0x6d425a803b09d6 0x5fc78a8eaa818b 0x195405a834d0f46)) (q (w 0x2c041f3864b0ca2 0x3142528477094a 0xec2758137036a 0x35941ba8392818b) (w 0x32dc68380fb067a 0xec27584a50342 0xfdc2ea84b5033a 0x33ec1a9817d0ae6)))))))) (q (q (q (q (q (q (w 0xee09b80c50aba 0x20ca062c2c915e9 0xbf4350413785f2 0x127c24641a18cf2) (w 0x1d0432241b58a2e 0xe2e2fc8b08856f 0x9821f3c9c908c1 0x2b0c57e82df85be)) (q (w 0x2be444643f794de 0x11de21c84c51e0e 0x19fc21c8cb71e0d 0x11dc17644b589ca) (w 0x2704324868f1b9a 0x34840a2812f0262 0x153c0b8867f076e 0x11de272854b0872))) (q (q (w 0x141645284510969 0x14140218477116d 0x1e9a23bc4e50a96 0x25ec42b88b519aa) (w 0x141621c8ab30cc2 0x228c45482f914f9 0x192c25a88550f4a 0x197c21c8d2f1566)) (q (w 0x1a3c1648505151e 0x55433f83bd08ee 0x153c0b781710a96 0x6f4347447789ca) (w 0x1e9421c88a30492 0x19fc021803b10aa 0x29fc45a44b589ca 0x5f40ce83c08a0b)))) (q (q (q (w 0x123c1c089c11dbe 0x14143d34381898a 0x10e4783838110ae 0x5bc0aa8477096a) (w 0x51409782c90a96 0x153c0b8813105da 0x1394347868b041e 0x10e428241458cfe)) (q (w 0x51469088570f4e 0x12d433f868f0592 0x5bc0aa817108ee 0x516272854b0a9e) (w 0xbb642a803b10ad 0x196a0bbc16f02ed 0x1a4a0c0c1810306 0x127c0a2438185d2))) (q (q (w 0x10c41e44778a1e 0xec40f44b59076 0x1e0a2ecc0430a0b 0x1fd42f9c03b0086) (w 0x193600d8011002e 0x12322ecc5d91041 0x14547b0465f86d6 0x1c9602188208d43)) (q (w 0x197e28a849f0cbd 0x1d0624f8515190d 0x310419c8bfd1c01 0x127c00c801d0026) (w 0x1ff6392881e8eaf 0x1fd43ffc0430fe1 0x300c0218d0e90db 0x3b7c32a848c90fb))))) (q (q (q (q (w 0x19944e748ed8aee 0x24d628781449237 0x6d24b3c0f51109 0x55c66741b58cca) (w 0x3a2c21d81031b6a 0x14640b88ac5091e 0x30ea4dec49f126a 0x26f43e2817119da)) (q (w 0xeec4dec49f126a 0x131424f893517fa 0x272e0b887409393 0x127c49a89c9078a) (w 0x27240b88abe9393 0x7400989c9893e 0x1d045a98494946b 0x127c49a8a34949f))) (q (q (w 0x179c35149cb9396 0xddc6ab4a358a02 0x9408d4a6b8c06 0xd8c5314025823e) (w 0x6242b643638356 0x298e5a388e68313 0x46c090804d177d 0xb840964a6d98fe)) (q (w 0x13a4238412d8d02 0x2b6c5304a7786b6 0xa44e84a7d833a 0x4842338461009a) (w 0x1442c64a7f8236 0x1465ed811f009e 0x3752547cbb3063d 0x9408f8279009e)))) (q (q (q (w 0x2d3c54782a70556 0xcec19e848c9527 0x2ace0b988569543 0x2b06383877b0b89) (w 0x2262561c41b1685 0x382a574c0430076 0x60c2cc4af59556 0x199c57ec37102fe)) (q (w 0x148472c4b018fea 0xec25a4b098a4e 0x29cc4364b0f907a 0x1cc4380486d8fe6) (w 0x2bc470481f306ce 0x5fc56e4b159976 0x171c6514add8306 0x19f422781809643))) (q (q (w 0x25264a485068303 0x3722597c5171235 0x2d0e0818b3985f2 0x2b725a2c6831d55) (w 0x14a41e24add86e2 0x6063328180968f 0x15e25a9c67d1599 0x60e0c1817d0b8e)) (q (w 0x11822bcc2d30f75 0x38e0718b93888e 0x2af25a3c523168d 0xb9c1bd4abd89d2) (w 0x1c2c125437b8fc6 0x2d125e7c6fd1767 0x6b25a2c3bd076e 0x10345d34bdb809e)))))) (q (q (q (q (q (w 0x16ec5e54add95ba 0x150c30f877d09f6 0xafc08d80250a82 0x1e640d5842102ca) (w 0x123c0818af71bca 0x18342d185e1168e 0xfb41b58add0f26 0x200c3f581e50c2a)) (q (w 0x60440a849b1a6a 0x6c00885f30f22 0x1b2c43c460d802e 0x18341e284e70cfe) (w 0x17cc3c886151a6a 0x5c00d8011111a 0x150c1f88a7e8c1b 0x3cf426a8a55146e))) (q (q (w 0x44401801f1d0a 0xd9a3f5c0170036 0x31bc2c4480397fe 0x1fac3f84add8b16) (w 0x9ba306c8110c1a 0x1f7c0e48ef10102 0x1fae1bd87e684df 0x77c30a8f4d04dd)) (q (w 0x77e0f2817f02fa 0x19cc3fa84a90ffd 0x9be30688111996 0x2042306c1711589) (w 0x1ffe13787f910da 0x153a0efc1df1021 0x58c190486d89c6 0x17cc4084ac58492)))) (q (q (q (w 0x6c00887ff111a 0x138c1e247ff802e 0x199457e4b4789d2 0x6c00887ff0f22) (w 0x293c3074afd802e 0x79430a830b0d5a 0x1e4413787f90a2e 0x5c00d80110ffe)) (q (w 0x77c3e28afd01de 0x2bf600d8011002e 0x1e2407785791109 0x77c3e287f115fa) (w 0x2bf600b801b0022 0x1e4457e81811021 0x6c00880170ffe 0x2f2e027811c95fb))) (q (q (w 0x9bc3fc89c91021 0x6c00887ff0f22 0x15e418d426f802e 0x9bc0ef87c50f12) (w 0x77e00b801b0022 0xbe40ef81590f75 0x2bf440a826f0f12 0x77e00d8011002e)) (q (w 0x1e4a137c43b1509 0x177c2f081a50b3a 0x125c0818dc90556 0x77c19e833b067e) (w 0xf040ac8e8a8af3 0x1eee0ef83b50776 0x125a3ffc6670f25 0xcec0da4afd8a56))))) (q (q (q (q (w 0xe525fbc1df067a 0x2a4a3f0c48d0fc2 0x2bf25ffc32f0ed2 0xcf419d8bff0206) (w 0x1eec18f82450cca 0x168c3c94bff83be 0x9140fe8aa50c42 0x1afc38283e903e2)) (q (w 0x47c0d2804f01be 0xcfc154802519a6 0x77c19d832f0ed2 0x7c424d878283e3) (w 0x2234138827d0bbe 0x19f4657865b0d62 0x125c55081030f16 0xcfc17b82f30a56))) (q (q (w 0x19943dd833d0676 0xed41dd8bf71bbe 0x2ffc17881df0782 0x199424d8aa083e3) (w 0x24443c14aa583be 0x7c43e287bb154a 0xcec57e81030a56 0x7c60ef8665067a)) (q (w 0x9243cc84a31ae5 0xcec19c877513ca 0x7c43c687bb03be 0x2bf621d8e66954b) (w 0x17844cd8bef1b91 0x1a8c52e8dde97ef 0xd9a52ec4f70a32 0x1c142c4873307ea)))) (q (q (w 0x266c48b86d30c72 0x199c3c985a30bc2 0x40c0848a5d092e 0xc7c122823f1526) (w 0xf04197876905f2 0xcf41da83bb0676 0x1e343dd847b03be 0x7c6552888d03e2)) (w 0xf4c56e863f08bd 0x1c146ae87330f77 0xbf430f895503ee 0x29762f085a305fe)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,161635055099923),(4,1085493418707820751),(5,1805979735667294212),(7,1040455223477985427),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(18,2147663877),(26,62871669684270893737582734),(29,139102516093015),(30,66800826099900788803485832),(31,98967322140813),(33,16979255381),(40,36573843430036157654892551),(51,999908529421893767),(55,76775645023134605699629191),(75,5131964675349653641390788703420561),(77,436884902144081949),(78,67102983767830900373586054),(80,9335065929974206136480),(90,127007754363015),(98,1139540462861770813),(103,76170591758970140204089492),(105,8302007727800557535380),(106,14161494171),(107,7969876198701979140116),(113,50583239565331),(120,454892702778236933),(121,9335137989766461898914),(131,626468994877572400713564594212),(135,932341890627543176),(136,1080990362527146012),(145,9335088446317437706327),(148,88255274473445787856699396),(150,9334921800491271078035),(153,1040433780048076967),(155,139649251549247),(156,51130847731741),(158,8855473088856117289024),(159,270233571774644229),(162,1139534415682822360),(166,5839044670),(185,66527433515093),(186,1085491220020109472),(187,123709958094993),(188,4058752127208572772435),(189,76473781971626089083576337),(192,1148557007630540963),(193,1139543212245418147),(196,3984965149814423920645),(198,1315079681447600132),(199,1315106069726666756),(207,810742502202318980),(208,8523595835),(209,1026919682631049348),(214,1324114368627269638),(218,1148541614467727558),(219,9076838540037124849798),(220,53330676514864),(221,126455515504774),(222,103908211294240),(223,76473782525632612776935456),(237,1806001728584532012),(239,1335409),(240,1148541614534819985),(241,125909249695949),(244,9335133490566693347532),(245,1139532216055480488),(246,32040297616812779986280454),(247,102266259734690),(248,7932757550916841644097),(255,1085498366040055973),(264,1040440377587597446),(269,13503521126143398363185),(271,3355828239),(277,860289795288826018),(281,1035950524204638342),(283,1080956829100482672),(286,436884902143975441),(289,35738154803217),(303,869296994543485073),(304,1085473625552068770),(308,1148550409084174481),(309,69826371108929),(310,139103724535895),(311,1013430876867133585),(315,450407795855368221),(321,102266662445202),(323,31435797993673398306627605),(336,136347495604245),(346,279808000370424893023302664236),(347,990388907281769675807300927506),(351,15369674915),(352,35737684910100),(353,9076770979996205965462),(354,9076798002144061571207),(367,8892199942172083364002),(370,9408708771837098868896),(374,9335016377178527531072),(378,38387564232378275183771710),(390,869299194304995473),(392,279807395833728110513388732462),(396,2150192940044241205894887984447516),(398,116004651442196),(407,80273342496835),(409,9408979015305954599074),(411,216060880781411),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(418,382851053470777349),(420,1459212463857246212),(421,1459221259950268420),(429,1031444175731146949),(430,1026937276964839556),(433,6912925703),(434,1468229559387799623),(435,1468220762757849094),(436,9335043411976606220476),(444,35738289143837),(445,139101174259764),(446,9076838537839242788999),(447,1035945575865442438),(448,1139540462862344365),(453,9076883578784258318534),(455,126450682732565),(464,4026966045),(467,68916741679864182729662596),(470,628947897750357090497287733383),(472,15053020595190753755202),(474,923326993851793540),(476,12148039828),(477,932334193106534532),(479,9408974517204422500559),(480,986377388634980484),(481,572019281995743291),(482,119860593524899),(485,53332622811168),(487,8412688191693260423366),(493,270245116848013317),(499,414377898989232148),(500,14905478176593689411616),(507,8892344059559182352544),(514,21103786617748996524953665551452348463),(515,77078245480481431196590214),(517,123706333732928),(520,9335047913926496256052),(530,58830852235332),(543,127002116546622),(545,8449626720235536687237),(550,14351972260597132320786),(556,9335169511110663209024),(562,9076798001593970114695),(565,9408979012007419863202),(571,139103322202327),(574,38387859393796452441759781),(576,51683154124822),(583,999917878962077846),(586,123709488226454),(592,136905708282071),(598,468430992873914404),(602,1139528367697461300),(610,15101255815),(611,486445941138726917),(612,1148541614803255456),(623,262471399174598936929398964252),(641,69825095983126),(642,1139503072822354004),(645,1148550410023567522),(671,1004356049392238624),(676,1085497266528592041),(685,213861857525859),(687,1139536614974136489),(700,4990022472860903490243846715875390),(704,472934592031678486),(712,554003234286264358),(715,130857387475110),(717,6308945939),(723,4685981958661636603942),(728,57181517570055),(729,5838544903),(730,468430992672546863),(731,65289300052602024003633172),(736,1639371844329701420),(737,1639371844329504812),(738,1639370194458083372),(741,1085493417432424617),(748,139102583586937),(749,1135039063399170220),(750,9298244511516996534476),(760,1139543211977121997),(761,9334710100518767632471),(762,13503584176538181550126),(768,1085497266528706735),(771,38387859393796452441923629),(772,9999933472),(773,1144046262788341966),(774,1013428677844271297),(775,1080995317645164718),(776,1144046262788145326),(777,1144045712428351662),(782,200118431785009),(788,77078356160951919358419106),(806,139102583545977),(815,1108009217821393103),(823,136905708282069),(829,8892393599154680832136),(835,10805747799),(838,626473226597592421681140826272),(848,1013430876934693071),(854,140203706269886),(855,16711868629),(857,1751936540138848260),(858,436895898602283028),(859,1769950938648330244),(860,1787965337157812228),(861,12684271669),(862,1751958533056086060),(863,1823994134176776196),(864,1842008532686258180),(865,7748447747163028619411),(866,2435051291319650533380),(868,436895897461628957),(869,125908847091925),(870,950348591616016389),(872,3318029),(873,69826370846779),(874,3318031),(875,3350799),(876,207993875794555023565875363844),(877,3318037),(878,837764099563724943),(880,3318043),(881,1139536611954204808),(882,3318049),(884,3219749),(885,3252517),(887,3350821),(888,3186983),(890,3252519),(891,3285287),(893,3350823),(894,1769972931565568044),(895,14352044320389790793794),(896,1783483730447679532),(897,14499618272979467206722),(898,1819512527466643500),(899,1842030525603495980),(904,3350833),(906,3219773),(911,38085074315869460290191404),(912,118761216049287),(913,468429893160902701),(914,139102583586901),(915,3252549),(916,3318085),(918,2679109),(920,3252551),(921,3318087),(923,14794766178158820032578),(924,14942340130748496445506),(925,14610298737421724516418),(926,14942268070955837972498),(927,14647120165776485146642),(928,123709488226464),(929,1080990369707925609),(930,1085491220020109505),(932,3318097),(934,224307217989731),(935,15052948535398095282194),(936,138554573168781),(937,1139537711398051893),(938,1837537925454839866),(939,68010121102126211715580016),(941,11275083809),(942,3318109),(944,626470506366937840927120949410),(947,3318111),(948,80273342496875),(950,1769983931044282426),(951,3187055),(952,3219821),(954,92368775725188),(955,3285357),(958,1026900988382969956),(961,954843394345042004),(964,864771401797632064),(965,138548264091780),(966,1143994578694602878),(967,1080944183911415920),(968,963850593599782998),(969,1035908187637710950),(970,1008886589873487968),(972,657604719426961424),(976,1108018014988288207),(977,9335065928322052685958),(983,11207688245),(988,1139514613868953628),(989,54168272163194087940543309825207550029),(993,1842008535035191302),(994,810728206269186100),(1000,262463238002875734110222065670),(1001,140203907473601),(1006,130857387729111),(1008,4990007617582793537187543876640800),(1010,2150158273189152981948456065581074),(1012,1108005919353659542),(1013,139099160182836),(1014,138542827675701),(1015,1004372544080191591),(1017,16711950549),(1019,125908511531156),(1021,17114800341),(1022,139102583947432),(1023,9113659926605745651814),(1024,69825498636373),(1025,262470492332633250670230126598),(1026,2150098844208105591415719610859524),(1027,76473450452699253461885090),(1029,9076883578782177681577),(1031,1031430430090764457),(1033,15944260919304),(1038,1085493419378909320),(1045,508963938873499696),(1052,1117012568181407864),(1059,62126769553425),(1065,292763116058705949),(1072,127008962322565),(1078,8302034752697594978464),(1080,139103456428220),(1082,3763563672035219521540),(1083,572014334193623110),(1084,9335178533160573698252),(1086,9335034403677772824780),(1087,4169459615997977272337),(1088,9335065932723455115348),(1089,468429892288651341),(1090,4026966036),(1092,1031423831812767891),(1094,1116972980930379896),(1096,9371981942711529709673),(1098,8855473082259450224692),(1104,1008859098793910325),(1113,441403896880578610),(1121,11274985493),(1128,626470203840308021488094978217),(1134,1148544913472086185),(1140,32038969451239472898433028),(1142,69219194500201977594020004),(1144,810701265482457140),(1146,14462814842529937571886),(1153,508963937866588197),(1154,247613700556247612757293187076),(1155,1148524020670759074),(1156,69825297276990),(1157,46733271195701),(1158,5704745013),(1159,9408812373322977894598),(1160,46732801212438),(1161,30225580658762184805892100),(1162,5838733332),(1163,572024230469492798),(1164,140203706269907),(1165,1148557009174118615),(1166,8744783610621226983590),(1167,51682885484566),(1168,508960088569397265),(1169,4161183766),(1170,140204713017564),(1171,631422266007399389527205552290),(1172,9408839395470833500310),(1173,972894631594459269),(1174,972894631594729605),(1175,1130522268021465221),(1176,626466879183592093268825456820),(1177,4362510365),(1178,1139534415481471191),(1179,1067469667436363860),(1180,138549270413376),(1181,106115691282594),(1182,495453140528439366),(1183,977380083239649332),(1184,132506654990512),(1185,140204712886460),(1186,9335169515514951745656),(1187,38387453497865688186150934),(1188,262472306053458114634320543810),(1189,1148557007965921461),(1190,1139532216055480348),(1191,1148541614803321025),(1192,631425893006363295082123821237),(1193,1008885487810912285),(1194,4464621033075656753200),(1195,9408979015304142626978),(1196,1108012517094514854),(1197,1040450275608510614),(1198,572017632124526614),(1199,1013428677710069965),(1200,1076480171736342663),(1201,869294245496037512),(1202,140204713017532),(1203,46733271146525),(1204,122060287959175),(1205,69827176415297),(1206,8486529217774857560160),(1207,135802303979668),(1208,869296994543542434),(1209,3557064724),(1210,990910679573176468),(1211,1085473625686220960),(1212,2150190453584585937947240675246101),(1213,136905774579798),(1214,1139543212245614780),(1215,139104060145843),(1216,122106193763037305243140128),(1217,262470492037476332793191841836),(1218,9408979020804116955332),(1219,62871669742819887916654734),(1220,117110606307475),(1221,9335137974922249576610),(1222,968383332164452484),(1223,1139548159443738805),(1224,35735470219272),(1225,131948576833616),(1226,9408978994412616229012),(1227,76472859994752709825937568),(1228,954809304853487669),(1229,572019281996005438),(1230,118761014739080),(1231,136347495440417),(1232,1108004270019068039),(1233,2089209),(1234,1085473624411111560),(1235,869296994006646920),(1236,69825498669118),(1237,9335052421375286984858),(1238,9335065933273479381197),(1239,46733808001044),(1240,17114800344),(1241,1148557008301629628),(1242,127005405552775),(1243,1085498366040318149),(1244,8523287566048020906046),(1245,132506654990502),(1246,42041399441235270206015358934413525124),(1247,1085473624411127944),(1248,9076798003793396162710),(1249,69823350849574),(1250,125909249728676),(1251,16712122581),(1252,9335065929423644672132),(1253,1139534415212937409),(1254,69825297129510),(1255,1148557009711120606),(1256,32039670540121858879045636),(1257,1035953269560516713),(1258,69823350931504),(1259,9298240007366002417800),(1260,1139514621721690274),(1261,4026966052),(1262,32040223973969267557703684),(1263,92365486825505),(1264,5435913577717680563731221985837072),(1265,139103590695117),(1266,69823350833184),(1267,127002116628567),(1268,9335160511064274591891),(1269,57181517258799),(1270,4161183782),(1271,9408979020803177095330),(1272,124809201172684),(1273,69823350874150),(1274,54431530385428),(1275,5132058759699407531524040141357188),(1276,436895898602479645),(1277,1148555360443678935),(1278,2040039),(1279,572010485164728385),(1280,77078356138427317708398624),(1281,132507124760749),(1282,9334921799391356666016),(1283,1148555905367113890),(1284,69825498636358),(1285,508960090515308561),(1286,12080291861),(1287,114905475416096),(1288,67626139820052),(1289,62128917282833),(1290,106115489980583),(1291,414377898519330836),(1292,10133700628),(1293,81919790981188),(1294,56631157776391),(1295,5704687652),(1296,106115020112017),(1297,9335160511064610136211),(1298,131948912222229),(1299,46732801359908),(1300,140200551743650),(1301,12885696545),(1302,279806487847978706796485459974),(1303,16912228385),(1304,1116985623300464725),(1305,5839142982),(1306,572019281593229374),(1307,436900846605959197),(1308,53332622934045),(1309,53332622876701),(1310,1139534415614607388),(1311,17593662578695),(1312,122602056810528),(1313,9335137994715808047252),(1314,9408965512754617868478),(1315,1148553160883396798),(1316,2147549191),(1317,869299194305052817),(1318,130857387474983),(1319,123709488226324),(1320,572024227046481959),(1321,69824558932006),(1322,508960089374457885),(1323,12818104342),(1324,810701264945561652),(1325,3557081110),(1326,11602018595223797224466144238757017494034844237887),(1327,4501469469831491633191),(1328,1031448573777313925),(1329,131948576833584),(1330,29139205685253),(1331,69827176546369),(1332,9076770979996205498463),(1333,1148544913740849359),(1334,32040260876468462656159764),(1335,1085473625216491680),(1336,9408979020804250976309),(1337,16711950551),(1338,999887088206897294),(1339,567044548113810799563835556045),(1340,1108009767241474203),(1341,311992929939422362203222278210),(1342,1031441424804118661),(1343,32039928803546090067722260),(1344,810701263603138593),(1345,9408979020804250935458),(1346,1013430876867526816),(1347,139646432878613),(1348,222855202075917003446466691076),(1349,8486529193585601749044),(1350,851282595832701090),(1351,292768063793922070),(1352,125909249327213),(1353,32038969482773466383122454),(1354,972895731307806868),(1355,1035953269896061033),(1356,132507124736176),(1357,4058752127208035762198),(1358,436895898266763281),(1359,106115489874065),(1360,609133602681357510002217107588),(1361,572024230469492830),(1363,74357239914028594649227462),(1364,127008694296791),(1365,869298644079460514),(1366,1117016417612955768),(1367,3689691127350883926025),(1368,495453140528439334),(1369,7896071221203576725568),(1370,572010484829118496),(1371,623989790068521253647528100044),(1372,105014165512252),(1373,47830500802579),(1374,1013428677710028960),(1375,1139534415280054432),(1376,32947139744644019507281964),(1377,4169459613798752854093),(1378,62126769537041),(1379,959366238378991749),(1380,8855464075059792781364),(1381,14905446628856040898589),(1382,1139548160853319868),(1383,88255422209552704338296836),(1384,8855473099851636269140),(1385,1108012517093875847),(1386,140203907473584),(1387,124807187701924),(1388,14905446626656480772125),(1389,124806717800596),(1390,98531513050719486512644174),(1391,1031448024491663508),(1392,132507124900016),(1393,132506654630014),(1394,8302021240249378193558),(1395,9408852906269715513494),(1396,1139533859148005463),(1397,76473450434696951191093424),(1398,1040450275138142343),(1399,9408852906269715611798),(1400,4686017992406793510960),(1401,3689646076509055803396),(1402,7121258459653295325332),(1403,1071978770998018193),(1404,125909249466501),(1405,1085491219751551112),(1406,8302007719553616126097),(1407,14228299911),(1408,15503482966),(1409,132506520928461),(1410,1148541614467588258),(1411,1139516821281816738),(1412,9408843898519966613556),(1413,9076838540037124833391),(1414,2040033),(1415,1139528365549494324),(1416,1062975420302393508),(1417,9408947485157673500834),(1418,11602018595224129592342033769185424412645834211334),(1419,1135039062794510441),(1420,8855464092651978825812),(1421,1080990362527146085),(1422,8892344075504718643407),(1423,631425893449098665299034153170),(1424,1139543212379906212),(1425,9261305965378909757502),(1426,118211795779732),(1427,6493974569610130817105),(1428,103366241173637),(1429,1747442840008957956),(1430,53332018757661),(1431,1148557009174143191),(1432,1080994217999442085),(1433,9335165022361691324597),(1434,8855473082259047522356),(1435,1148557009710989502),(1436,69826370871318),(1437,218257487486980),(1438,123314603042287727034376258),(1439,69826371133531),(1440,8275537589216073184804686313168962),(1441,83021651624001),(1442,1148553159608279203),(1443,1013431426489106595),(1444,968371786755506323),(1445,32946918338680239438708780),(1446,5838979091),(1447,507923),(1448,81919321194564),(1449,1148557009375502524),(1450,53332421550148),(1451,572010485097168925),(1452,572010485097603104),(1453,131957302001805),(1454,1148557008100319422),(1455,140204712624237),(1456,1139534415213011140),(1457,9408979015306290364578),(1458,436899197472735261),(1459,32038784983802034472189980),(1460,140204712845505),(1461,120960709206164),(1462,8449559153044570308740),(1463,7969930302377627287687),(1464,1148557009979285692),(1465,1148536666665402575),(1466,77078356169943726322843768),(1467,1139529467276443853),(1468,77078356169944826304176248),(1469,1117015317564457080),(1470,1823994134915096582),(1471,572019281996062790),(1472,981897982156210240),(1473,8523227183),(1474,1144034165945630846),(1475,32989308690452),(1476,1067415241476603984),(1477,122105677222655502720434205),(1478,508960089911697440),(1479,62129588469840),(1480,4169450606599095320655),(1481,50583239294995),(1482,53881573187643),(1483,9408965508355497582782),(1484,1117010915222388856),(1485,69827176046639),(1486,98962221211730),(1487,37935298805765),(1488,33853944744784538091667500),(1489,572024229798355023),(1490,18611342099260499994968268330653261830),(1491,127008492937429),(1492,544996034964398118),(1493,3099395315889445421062),(1494,1108007568553975958),(1495,58830852235300),(1496,1139542110049312935),(1497,14462535611105562427408),(1498,1139529467276435661),(1499,1004420927289540672),(1500,468430992672219143),(1501,31435871794158843363450912),(1502,544994935452770340),(1503,262473817100029646078455365636),(1504,3837386691975785865248),(1505,106115557138460),(1506,138553432137854),(1507,1148550411634475184),(1508,486445941273698372),(1509,21441953300487),(1510,9335061429123894853728),(1511,32038895664264827462058000),(1512,8523702366),(1513,69825297129531),(1514,1116958684795822165),(1515,1010193228122421062063626649629),(1516,1148550411634622679),(1517,1324114368627269641),(1518,1085476375001964680),(1519,572024229395554336),(1520,4501496501875354517541),(1521,140203236540623),(1522,1026940575633997924),(1523,127008023158934),(1524,9298118379386046660742),(1525,1148544913673560245),(1526,972895727079120967),(1527,972895730300346391),(1528,7181320242),(1529,572024229395554366),(1530,1139543212245663908),(1531,65289927250924223333195838),(1532,1148557009375109293),(1533,9408979020801700700329),(1534,8043748802220791185540),(1536,1148550411634647206),(1537,981902380337037398),(1538,9408924972110560551062),(1539,9408947493957323702462),(1540,7969952820926124441736),(1541,572013234078015492),(1542,1139540462862303419),(1543,74961370777932934717407352),(1544,436891497200328721),(1545,1085473625820594321),(1546,131400163344478),(1547,1040450275608494216),(1548,1117025213370474616),(1549,138553499295951),(1550,77077544414110445611589794),(1551,53332488609824),(1552,1002768005627685544232784904196),(1554,106114214822033),(1555,292763115857379348),(1556,127002116546625),(1557,9408947495606255190178),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1560,12913288357382778961998),(1561,1004420928631717972),(1562,1121517267924459668),(1563,76775645059163404664946824),(1564,7423673909982550660257605573017646),(1565,119860593524904),(1566,1013430876934627488),(1567,8523395679381877997718),(1568,1080983771162443888),(1569,7859209291242790887558),(1570,118211795656837),(1571,1108004270019068111),(1572,136348636741648),(1573,15436906723),(1574,118761216065669),(1576,7969952822025031950483),(1577,1080995317645164735),(1578,77078356133924276226678990),(1579,15053034108739421585474),(1580,972890232742617221),(1581,69823657410009289765077124),(1582,1116972981131706488),(1583,1148557009375371469),(1584,14905478176593689182237),(1585,76473782543651419669045452),(1586,1144046262788169905),(1587,1085491219751534728),(1588,549493036985049138),(1589,46733808074805),(1591,1468220762757849127),(1592,56629211316271),(1593,56628204453895),(1594,2150190453584585924434242635448324),(1595,468430992672694351),(1596,7674638256168252850309),(1597,8449478080004202184840),(1598,69826370871355),(1599,55531511914501),(1600,2040021),(1601,436900846606229533),(1602,499956188252192790),(1604,105016044560416),(1605,1139548160853319900),(1606,14227628085),(1607,1085493418237993136),(1608,1080989266169765993),(1609,4169450606599229415441),(1610,2435145868011806728196),(1611,108864805601361),(1612,3689691126247949647876),(1614,1080990365681393769),(1615,9335178527112722612397),(1616,1148555360443285599),(1617,129757876101284),(1618,959366237707739270),(1619,2292174755704676234238833056808989),(1620,9076838540037124710535),(1621,572019281391935567),(1624,7305793433489248059424),(1625,7121298999747663904913),(1626,1031445275444158674),(1627,1031448024491663570),(1628,1139540463198052540),(1629,508966138433806372),(1630,1085491220154343584),(1631,52232909922324),(1632,572010485164728352),(1633,1148557009375502556),(1634,5704802357),(1635,9335065929974743187652),(1636,990910679573217413),(1637,2040023),(1638,53332488618013),(1639,29139205857302),(1640,53329870954518),(1641,53330676203540),(1642,572019279445360657),(1643,118761685901447),(1644,1148557009039925461),(1645,136347495702561),(1646,56080931921940),(1647,130857387614374),(1648,9408978994411810865312),(1649,1139548160517439581),(1651,1148550411030347951),(1652,69823350849558),(1653,743153319124181090),(1654,9335065917328211648672),(1655,1085491220154384599),(1656,7969952820925654245509),(1657,69823350874134),(1658,1148555360108077278),(1659,18777455061151808196908878778887176238),(1660,130857387704535),(1661,127008962683044),(1662,1148541613930717359),(1663,1148550411231813822),(1665,69824827367477),(1666,1148557009710866625),(1667,1139531116745236676),(1668,77078356160951372085706926),(1669,8892402629995650343087),(1670,1031443076219551892),(1672,1315079681447600149),(1673,1040450275608395912),(1674,2292174757820739149429402396524573),(1676,9408852908468806017232),(1677,1135039063399170237),(1678,129757741752484),(1683,69823350931488),(1684,53332152655892),(1686,77078245480486929828659406),(1688,436899746557763616),(1689,1085498366040023185),(1690,139102651064525),(1691,62128917299217),(1692,999917329072046230),(1693,125359158239381),(1694,1031443076219043987),(1695,127008962543780),(1697,103366643851428),(1699,132505044123823),(1701,9335137994714264338594),(1702,1139542662221308052),(1703,1085494515534733448),(1704,103908211408928),(1705,314468808874173379247851479068),(1706,123314344747336099095494722),(1708,454892702778163205),(1709,3689713644246086500356),(1710,314468809833471633322033012780),(1712,30830043577577798159613956),(1714,123709689569415),(1716,9335178522162974015650),(1717,131948911960085),(1718,53330676531260),(1720,1837537925454880826),(1722,32038895677780574146494492),(1723,572010484829167638),(1724,17114800353),(1726,35736074240020),(1727,53332622835729),(1730,4169459613796068098093),(1731,1148557008301646014),(1733,116010624778388),(1734,77078245480487479047192738),(1735,9372031486712457068718),(1736,1148557009912471759),(1737,1148557009375518910),(1738,1139543211977056432),(1739,1139534415213011092),(1740,4169459613797410512944),(1741,139101979844796),(1744,4094124070),(1745,5838635016),(1746,508966138500735024),(1748,1085491220154384597),(1749,311992928795602618697717760029),(1751,1148538315932745878),(1752,5838782483),(1755,53332421533776),(1756,508963937866604583),(1758,1148541614803247264),(1759,2292184663457042605729569818902594),(1760,14757823148216879308818),(1761,999917878961578119),(1762,18777455061154226417482989511427604516),(1764,69826370846742),(1769,7896165820435117408342),(1770,262463237744553761983627837444),(1771,1747451633954234372),(1772,1319590975911280644),(1773,47832312840221),(1774,572017631654699070),(1775,1008926177124515936),(1776,139104396099789),(1777,262474421489161483201370275844),(1778,495453140527923222),(1779,69825901010991),(1780,1139543212245516464),(1781,1139543212245655728),(1782,9335115473968623616188),(1784,116553870123029),(1785,14227513365),(1786,116552259510322),(1787,53332152852509),(1788,105565801316527),(1789,1040455773166313607),(1790,119687567288493311217205314),(1791,8117540287063663362181),(1792,1085491219751551172),(1793,5838979125),(1794,262472608211103519599786893318),(1795,138553096519884),(1796,508966138500735047),(1800,887268507200053349),(1801,572019281391763503),(1802,135802303979653),(1803,436895898468065297),(1804,46732801130504),(1805,107761266991175),(1806,572018181947047958),(1807,463924093772226582),(1808,1139543212245418148),(1811,8449599694789077630998),(1812,53332488618001),(1813,4169459613797343174701),(1814,6308945958),(1816,121502545084448),(1818,53330676531248),(1819,7342691439533838475398),(1820,69825498636353),(1821,2150170653798360943369593620054020),(1822,9335088418829647085673),(1823,139104060407869),(1824,69825297104934),(1825,15089914069593136472110),(1826,441397847687389234),(1829,135802303979684),(1831,311994441502579288907440308268),(1832,123709689569413),(1835,129757876101316),(1836,981897982156111924),(1837,1085469776657326242),(1838,1819512527936544812),(1840,138553566380241),(1842,77078356138423477673042082),(1844,88514981232656),(1845,105009669398550),(1846,139646433140757),(1851,8892344059559182409890),(1852,436900846203306001),(1853,123151745458197),(1854,92365487054933),(1856,77078356138427325426868386),(1857,14905446628856040955950),(1860,9408979020804250837154),(1861,119860593524764),(1863,123151745294369),(1864,139103590645965),(1866,62126769430560),(1867,1324114369768120326),(1868,8523726907),(1869,1067443828376248418),(1870,2150098845719558045365482201071620),(1871,58279955439636),(1872,132504104542371),(1876,53332152950804),(1878,4685981960860726591535),(1879,1842018981268070406),(1880,572024230469156911),(1881,65894242622850078675615876),(1883,1315106072478261252),(1884,88255274419400942188396548),(1885,76171182104325591295041700),(1886,495453140528414767),(1887,382851049645481989),(1888,508963939410526255),(1889,30830043577577798159638532),(1891,5132046384833039917103665514881186),(1892,1148557008704381135),(1893,132506520756388),(1894,1008928926910283980),(1895,9335165016312028504233),(1896,1139543212245672124),(1897,9335065932723052249140),(1899,4685981960860726730799),(1900,8486475169086804394118),(1902,129757741392005),(1903,135805055565988),(1904,126455716831366),(1905,11207589910),(1906,797199263834374224),(1907,3726688205987186515988),(1908,311992928795602618697516417046),(1910,8892344074404938490016),(1911,132506990518448),(1913,2150190453584585906418744278794244),(1914,2028451434957260068077355105665030),(1915,9335169517714511872120),(1916,140203236384913),(1917,1139543212245614756),(1920,32038895677780574146437148),(1921,32038895686789422668619804),(1922,130857387548838),(1923,9335178533160573698257),(1924,140204712886333),(1925,139103590178928),(1926,1013416031648317602),(1927,29139205857288),(1928,8855464099249048592480),(1929,1139548159442853941),(1931,9408979014204631015586),(1932,631425893818114613765943599266),(1934,1148557009710866622),(1936,864796144500637868),(1937,126450683093025),(1938,436884901539848214),(1939,1139543212245614811),(1944,16711483488),(1945,3136252770842604445716),(1946,9408965510005369086171),(1948,6641264767382044704800),(1950,10939441173),(1957,76473819441643715665666210),(1960,3006759),(1961,139103322153167),(1963,1837514832556367876),(1967,1148475086497046598),(1971,98966181159044),(1974,1085491219751624864),(1975,626470506477618322963107848276),(1976,76473450488741795987046484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14d453f80e91d15 0xcbc3b48a5d0836 0xed41e083bb08f6 0x140427d879303be) (w 0x2234333849b0f06 0x7dc4c14aa58cc2 0x14c4269861f12aa 0x140424d8783154a)) (q (w 0xbf4197876909f6 0x1e4c2d185e105fe 0x2a96330888d0cce 0x2ffe06f80ed0d7d) (w 0xeec552849f1bbd 0x2a960ef83b50782 0x77c19d83390731 0x1e640ab8e8a9847))) (q (q (w 0x308c0388081023e 0xed41dd83c10eea 0xcec247810303be 0x2a9655284f703be) (w 0x1bf44aa81651765 0xc442de84151782 0xcfc2dc85730efa 0x77c19c832f0ed2)) (q (w 0x106c4014bb38b46 0x377c5d9861f1c12 0x18e433b89c90b12 0x169c55181ab0f16) (w 0x2e0423d832f0ed2 0x168c17f82fd03e2 0x1e4c2f08661111a 0xeec1e08aa50cce)))) (q (q (q (w 0x1842401c1df076a 0x2a962cc85930462 0xcec1dd86951006 0x308e30a833f03be) (w 0x2e0419d89bd0f15 0xed41e083bb03e2 0x7dc6ae49bd83be 0x255425883d70a02)) (q (w 0x168c5098a0b0c3e 0x282e21081650bc2 0x1e645058ccb1071 0x2e0419787691442) (w 0x377c611879303e2 0xf041da83bb137a 0x200c3384a2183be 0x1cc456e4c4f8946))) (q (q (w 0x2972643c73b18db 0x1e0c48885350a66 0x1da427d85010936 0x28843e2847b065e) (w 0x26f46ef8c230f26 0x40c1e083b50776 0x2a8419e833b092e 0x118252ec1df1006)) (q (w 0x37cc30f89110a6e 0x7c424d8bb30f06 0xeec4de8ddf0bc2 0x125c08183c1076a) (w 0x200c550833d0676 0x18e42d3821d03be 0x2a8c33b82b90c76 0x168c51087c514ba))))) (q (q (q (q (w 0x187a401cc230f26 0x1dd40408bb3192e 0xae433b8a0b0f32 0x169c551821d0c72) (w 0x26f46ef880309ee 0xf0419787690b46 0xed41dd833b0672 0x1e4c2f081f103be)) (q (w 0x313c41c45a79846 0xed41e083bb0b4e 0xb9c3c545a783be 0xf041dd81f11702) (w 0x164a401c1df076a 0x177c2f087930cce 0x169c19d833f0d3e 0xc4465d4a0b83be))) (q (q (w 0x3b3c725877d030a 0xa943c981a90eea 0xcbc27b85790cce 0x1e2c40181f11702) (w 0x18f42d389a9146a 0x26f46ef8a0b0cf2 0x77c1e083bb076a 0x16740d28e40854b)) (q (w 0x1a8c3c985df0cce 0xcec19f82a51336 0x1e4a152c1df0b4e 0xcfc30a85a3154a) (w 0x1ffc0ef83bb0676 0x332c44686950b46 0x1ffe0818d388af3 0xcec34f863d054e)))) (q (q (q (w 0x77c2f0899b09ee 0x200e2d386670f26 0x3bc77a8bb31629 0x11ec1978769169e) (w 0x19dc31d86d303e2 0x6ac31c85891d82 0x18f415287c513da 0x1e4c2bc85e10d3e)) (q (w 0x332c44685a70cce 0x377a2bcc8030f06 0x2e043c585791392 0xed41e083bb03e2) (w 0x2c2c3c9457983be 0x125c27b899b0d46 0x27b415381a50206 0xcfc15287c504e6))) (q (q (w 0x169c0ef833d0676 0x1c43f042a58af2 0x124e2498103023e 0x7c45c08b690f15) (w 0x77c1da83c10776 0x1e2a152c2a50f1a 0xc322bcc88d0be6 0x21f43c545a78616)) (q (w 0xf0415286730952 0x15e40ef83b50776 0xeec1e082a51806 0x3282152c1df076a) (w 0xc24177457985e2 0x1ada177c2bd03ba 0x2f415345f381ba 0x1437e86b705e6)))))) (q (q (q (q (q (w 0x2d3470186d8817b 0x16d45dd47e1800a 0x4c15245b58ab2 0x359400e88039882) (w 0x320445449bd8862 0xddc1c549c991fe 0x282e038839a8717 0x2886686835316d9)) (q (w 0x98c19582071275 0x132a103c16d153e 0x4543c64a5d825e 0x2e1424a8b0b8226) (w 0x126c227895f09c6 0x16dc5f7811a962b 0x3644b945b782b6 0x1e341b985b69703))) (q (q (w 0x2e0442780fb0fb6 0x126c0c28b151196 0x10406c86cb06a6 0x123a58ac8a90fee) (w 0x6da5d9c409081a 0xddc5534bbb9952 0x22442564aa78cce 0x113c0c2895b11ca)) (q (w 0x114585834111b2 0x27244548b150936 0x113c0208474808b 0x2ff42db87da962b) (w 0x2d846838b771196 0x2c5423a80d91202 0x22a4022844f102a 0x16de2748eec808b)))) (q (q (q (w 0x116454849b0089 0x314258ac3d31755 0x1c07c4bab88a6 0x16cc08f8da302b2) (w 0x1b6c3798e970002 0xbcc1548e5d0dfa 0x1e08682a705ee 0x93a07cc45308e9)) (q (w 0x1afc385810b147e 0xc6c10b87050dfa 0xec480410b8642 0x22a402288bb0db7) (w 0x3ba415340459392 0x2fbe1b88e009393 0x308e22980fb08e5 0x4a2e8c5d11ddd))) (q (q (w 0x4ca5fecbfd06d6 0x157c4ac87c51446 0x15744308dfb0cce 0x157e5648817166a) (w 0x12d42af8ccb1095 0x2e9c59a4a238c2a 0xf7472c4c4f8c2a 0x34a628c4bf0802)) (q (w 0x138c72c40d386b2 0x19a449f867286b3 0x8d40f7493f88b6 0x2ecc0a48552992f) (w 0x213466584b49767 0x19dc55144b5927e 0x1cbc3988703185e 0x2e345e08c86927f))))) (q (q (q (q (w 0x31b66368700990f 0x3684122823f16cd 0x2a8264dce350636 0x2a8662d81150226) (w 0x29a262dc00d01fd 0x134c4e84a698882 0x18d41078c969943 0x251a64bc2bd0c6e)) (q (w 0x1a8472c49478b0a 0x2bc40f98cba9953 0x5b41954cad8b7a 0xdc45bf8842995f) (w 0x24fc56e4cbb86be 0x34060b2879c99cb 0x323a687c15b0f7d 0x2c1c4034c8f8866))) (q (q (w 0xd3472c425984b2 0x113c5538bef1552 0x244af8358900f 0x113c4038a8b0d96) (w 0x29dc72c43598932 0x1244261865a900f 0xe2a065c0c70196 0x172472b438b8cce)) (q (w 0xdc462883928987 0x38c436545c9974e 0x10f43ce87bf02be 0x5940904a778826) (w 0xe7403880810f3a 0xd4c3fb80d914ee 0x1b2c2e48b35102e 0x59408f45c986a6)))) (q (q (q (w 0x305c03880810f3a 0x29de227895b0206 0x10cc20085231cb1 0x2a2c40b8ba714ee) (w 0x100624d85c91592 0x313c553850f100d 0xd644248b351592 0x113c200883f0932)) (q (w 0x1006584892886b3 0x11e22e4c23b0c61 0x594718438d871a 0x10a4216883f0f3a) (w 0x57c2a148078826 0x20fc66687be94ef 0x133420988071da6 0x246648c890e900f))) (q (q (w 0x2a9e2098a810a85 0x2462403c8071099 0x4821ffc40307fe 0xae03a80ab0056) (w 0x29fa055c5e105e9 0x1efc4228a0d02b2 0x24665dc8c7285eb 0xdac72c8ed31d21)) (q (w 0x2fbc1c989351516 0x2c3c2af8439093e 0x150a564c4b51096 0x2c2467a4b3591e2) (w 0x313e5838d4a9773 0x135451b850114d9 0xc8411d8aeb107e 0x28341648841108a))))))) (q (q (q (q (q (q (w 0x1efc0ac83591076 0x2c3c2af8a8b06e2 0x2ee2628c4b51096 0x157c33e85f71bc2) (w 0x2ee625a884b161e 0x2a2c5dc8c51109d 0x2cd2628c4b51096 0x2c3c1ac883b0826)) (q (w 0x38d2639c4b51096 0x40c59c82f90436 0x12d44258b0f092e 0x345c328868e9a2f) (w 0x13dc2808c2d0f0a 0x150c2a084cd09a6 0x16845118845106e 0x20ec1b886671082))) (q (q (w 0x213c0b38b0f06b2 0x12d44258a8b1772 0x1fc1f083968f0b 0x1e843e28e590d1e) (w 0x195422b8455016a 0x199c40b855f0ca2 0x212c5878a8b06e2 0x13c1554d1f896a)) (q (w 0x47c3c086b905f2 0x29b40818d1701be 0x31fc27b8501092e 0x2c3c42288370a7a) (w 0x1e060b384b51096 0x21c42cc81a51399 0x347c3c084cd0a62 0x288c0b38c730f0a)))) (q (q (q (w 0xdc433388410b42 0x2c3c1ac883b18a2 0x212c5458bb9109e 0x366c1e74781896a) (w 0x20fc21c849f1592 0x157c1ac8c510f02 0x212c5878a8b06e2 0x343c50c4781896a)) (q (w 0x148c24b8785941a 0x152468f85cd1cb2 0x199c40587e3160e 0x2bac41f883b1282) (w 0x205c3c0883504ca 0x2c3c1b883590abe 0x202e25a884b1516 0x202c21e8d0118e5))) (q (q (w 0x20d41328aeb107e 0x205c1ac855f0f02 0x212c5458b0f06e2 0x3c9c72c4359896a) (w 0x18dc6a388070f03 0x964405cc4f191e 0x157c1ac85c70fc6 0x273625a884b161e)) (q (w 0x18dc403842b0f01 0x157c1ac85c7191e 0x1e0625a884b161e 0x3962511c63b14cd) (w 0x205a545c5230a52 0x157c1ac85c71dba 0x2b2625a884b161e 0x20fa5dcc169063d))))) (q (q (q (q (w 0x212c587847788ee 0x28044274c4f896a 0x5a60b48bb905f2 0x370c3e2c1130f89) (w 0x39641cd840d092a 0x127c21c87e317fa 0x322c5dcc62d09da 0x2b2441f8c4f0872)) (q (w 0x171c40b8e5b0d02 0x2c3c2af87e306b2 0x5a43c084b51096 0x8ec40b82670f3a) (w 0xd644e688350f02 0x12d44258b0f0abe 0x1b2c004841086b3 0x157e25a884b161e))) (q (q (w 0x5a20dfc5c7037d 0x1f8c12c88350476 0x2ee20b4c2670f3a 0x201c587883f189e) (w 0x6fc0b484b51096 0x396c3ce868102c6 0x20d440b8edd04ce 0x171c3f1823b04b2)) (q (w 0x37ac540883e82d3 0x20fc79c81bf82d2 0x157c41d81691bd6 0x273601889dc8f03) (w 0x288c22f84610792 0x104c29886310bbe 0x2772511c501108a 0x2cd24eec45d173e)))) (q (q (q (w 0x213c3c08b591446 0x171c2b081bf1402 0x20ec0b48deb107e 0x202c41a41bf8abe) (w 0x1f8c2e38169037e 0x6fe26a8ccc82d3 0x157e403867f0d15 0x20fc3c0c1651669)) (q (w 0x396421684290f3a 0x201c365883b0826 0x202e25a884b161e 0x1e743488e170f71) (w 0x10c421a864f107e 0x104c2af880b13c6 0x2c3c40386cb1076 0x22522afc4b51096))) (q (q (w 0x1efa500c5df0fba 0x2c3c365883b037e 0x202c23b84b51096 0x104c403855f07be) (w 0x6fe25a884b161e 0x127c49a8e911951 0x11de25a884b161e 0x157e3328f171e39)) (q (w 0x1a7c12f82f11495 0x1f8c34786750d02 0x202c0b680969017 0x2d2a04bc8350fc6) (w 0x187c5c68b59048e 0x1e7421081650c4a 0x157c4278a01012e 0x6fc2b087e3106e)))))) (q (q (q (q (q (w 0x11dc41f81691092 0x2c3c36583591076 0xfb441a84b51096 0x24c4c340979cb2) (w 0x1f8c583825702da 0x4c436e4247906a 0x2a2c0b689ab006a 0x175450086210476)) (q (w 0x250c348884f0b72 0x5a442487e3048e 0x2c3c22a883506b2 0xd633f84b51096) (w 0xd43ce84210f01 0x11dc41f8e91012e 0x212c58786cb1076 0x6fc0b48849096a))) (q (q (w 0x1efc2668ccc806b 0x273422f4097806a 0x157455242478d6a 0x210c12bc66706e2) (w 0x2da453d8a0115ba 0x12d44258b0f08f6 0x1cbc1de816906b2 0x20dc42284af0e06)) (q (w 0x1b763328f1888ef 0x343c31f8477146d 0x25c20d8415048e 0x12bc27387bf1076) (w 0x133441a8561108a 0x25e0b48849006a 0x155c2ae8ce51085 0x20dc22d84f113c6)))) (q (q (q (w 0x14bc1ac847b108a 0x12d44258b0f1402 0x5a442484150836 0xd4c5fe8392848f) (w 0x333223bc49b1a6a 0x11dc41d84cd048e 0x12d442587e3161e 0x1e408982a4848f)) (q (w 0x2c3c1cd8c4d091e 0x1efa3c0c4b51096 0x27342304247848e 0x2da4427480b88be) (w 0x2c3c04b8247130f 0x6fc41a84b51096 0x127c3064035806a 0x2c3c0df8035107e))) (q (q (w 0xd641a84b51096 0x36fc31f85311015 0x1a7404bcb8d190e 0x2d64643863917be) (w 0x260456587be837f 0x2a941f684050e72 0x210c33383710aba 0x20dc34a8b59037e)) (q (w 0x2e342b0847b108a 0x212401a816706b2 0x20fc24d883b02d2 0x12d44258b0f093e) (w 0x84443082a4837f 0x36bc32d806901a2 0x180c4f18e5908aa 0xdc43ee855d0b32))))) (q (q (q (q (w 0x2c3c33281691092 0x84633e84b51096 0x212c5878b0918a9 0x135417a4247896a) (w 0x91c1f684058f7e 0x126c41d8167171a 0x212401a849f107e 0x2c3c4f1821102d2)) (q (w 0x6fc42784b51096 0x3abc08482a8848f 0x321c23186410b0a 0x2e342678d5513ba) (w 0x2abc5248c989017 0x29fc22f803101be 0x2f042228b8d1016 0x20dc2ab8589190e))) (q (q (w 0x20ec2b0847b108a 0x127c41f81670936 0x212401a8359161e 0x213c108884302d2) (w 0x91c25a884b037e 0x210c2f1840481bf 0x2e3406f85df0fba 0x126c41f883b02ce)) (q (w 0x212401a8b0f093e 0x37e25a884b02d2 0x19942e98b09139d 0x2c3c2ef8a01109e) (w 0x6fe25a884b02d2 0x13343588c890d21 0x19f42a0854309ee 0x1ac42668a40848f)))) (q (q (q (w 0xc7c16482f10d26 0x6fc123861b0642 0x2cbc41f867d0cca 0x2c3c2ef8a01109e) (w 0x212c0b48849006a 0x2cbc41f8a81096a 0x2c3c2ef8a01109e 0x12d44258169006a)) (q (w 0x1b2c5b98410837f 0x12d44258b0f089e 0x105404b424781be 0x1efc0b08a370a86) (w 0x11ec4228837095e 0x20ec0df8561161e 0x5a44248035048e 0x12d442582111086))) (q (q (w 0xbd204bc4cd06b2 0x1efc0b08543082a 0x133404b8e59078e 0x212401a82471076) (w 0x212c5878b7302d2 0x1ac204bc0df096a 0x28dc10684f71e42 0x1a443df83eb02c2)) (q (w 0xc4c2e9834f086a 0x20ec33e8b0f0cca 0x12d44258035048e 0x162432082a6841b) (w 0x123408182f106be 0x83458484010d62 0x19940df80df012e 0x19f40bd879d161e)))))))) (q (q (q (q (q (q (q (w 0x210c0b48849006a 0xd6425a884b0422 0x2ff42168780841b 0x37c3f18b091cb2) (w 0xd433e817b0f3a 0x11541ac81691092 0x12d44258b0f041a 0x836106865513c6)) (q (w 0x11841238a0d1075 0x20ec26680970882 0x20440b4097848e 0xd433e817b0f3a) (w 0xbd61ac81691092 0x2a9c17a80df0739 0x91c41d845f0682 0xd7c2c442f5806a))) (q (q (w 0x110431f848d07d7 0x186c47882f48c37 0x199410888431612 0x2c3c1ac80df037e) (w 0x91c41d84b51096 0x183c6fc869085eb 0x25c17a83b30ba6 0xd433e8313041a)) (q (w 0x2e7204bc21102d2 0x314c350861b099a 0x20fc5978d870a2e 0x19940df80df012e) (w 0x5a4123883b161e 0x12d442582111086 0x8c42cc409786b2 0x184433383710aba)))) (q (q (q (w 0x2d0c247420d8c16 0x210c17c80aa8423 0x13dc108835f06e2 0x6fc04b884f04d6) (w 0x5a4424803501be 0xd6425a884b161e 0x212c1088b0e806b 0x2e342024097896a)) (q (w 0x20fc41d850102ce 0x2c3c04b849f0936 0x32ec27b84b51096 0x212c01a8841161e) (w 0x390204bc26b096a 0x22541b885df149a 0x185417c8b0f012e 0x326a06fc4b51096))) (q (q (w 0x13ec0b38d15034a 0x127c32a883f0b3a 0x211441b848f092e 0xdc433385e70bbe) (w 0xbe45878097112a 0x13dc25a884b0c2a 0x293415540df81be 0x177c17c80df0206)) (q (w 0x185404b889506e2 0x25e25a884b161e 0xa940e681931625 0x14ac08a811311ba) (w 0x9243ce88170102 0x213c33287e30476 0x12d44258b0f012e 0x3a42de8b6681bf))))) (q (q (q (q (w 0x59c66986210642 0x361c358883f0bbe 0x211417882f305ee 0x19f458786651082) (w 0xd6401a8097109e 0x7820b4c4b51096 0x6fe41f849f0876 0x211c71a81e18f3a)) (q (w 0x14ac5d3883b02d2 0x40c04b884f161e 0x37e06f84b51096 0x1dc05f80bd0d8d) (w 0x47c01280510d8a 0x40c42288370236 0x37c42188410ab2 0xd41ac84b51096))) (q (q (w 0x1de124823f048a 0x1e7403b8167037d 0x12d44258b0f0492 0x78203bc097109e) (w 0x212c587816702c6 0x2df45b340bd896a 0x14415787230e0a 0xc7c19085b50236)) (q (w 0x210c2ac8077017a 0x211441b810301be 0x212c01a884106b2 0x1de04b884f096a) (w 0x15642ef8cf91085 0x16f439186210aae 0x2f5c4158404817f 0x211441b870716ce)))) (q (q (q (w 0x105420240df971a 0x2e3406f82250c4a 0x2fc1578be71076 0xc7c1788d87107e) (w 0x25c42780770642 0x2c3c1ac80351082 0x2eb20b4c4b51096 0x37c5eb883b09ee)) (q (w 0x210c2da870716ce 0x361c41f80bf02d2 0xc7c19082f1055e 0x19944208845106e) (w 0x25c4278077161e 0x12d44258359006a 0x126c69a8400817f 0x12d44258b0f089e))) (q (q (w 0x186467581c681bf 0x15642c6893d034a 0x125c1af83711086 0xd442083591612) (w 0x2c3c04b884f0cca 0x8ec03b84b51096 0x9243ce88170102 0x15645e0840482d3)) (q (w 0x1dc06f883b1082 0xd6401a8097109e 0xdc46cd8396837f 0x84628b8c5483c3) (w 0x210c123c1bf107e 0xecc1e3843503c2 0x25c4278b0f02d2 0x20425a884b0c2a)))))) (q (q (q (q (q (w 0x2fc124879d102e 0x15f412341698592 0x185425a884b161e 0xf1c1d98097109e) (w 0xe5c1a8833c83c3 0x7844218371016a 0x205c04087e3086a 0x115c05f82490f3a)) (q (w 0x12d44258b0f02d2 0x6fc5358842816b 0x396424a883f171a 0x5a432a8455016a) (w 0x1dc06f883b161e 0x12d44258097109e 0x2fe2208a58816b 0x24f44214169907e))) (q (q (w 0x1ac41af83710bbe 0x361c0b4852b092e 0xd6405a831b05e2 0x2c3c33280351082) (w 0x20ec33e84b51096 0x25c427807701be 0x2d64038f0680ef 0x25c42780bd00ed)) (q (w 0x113c05f883a80ef 0x25e25a884b161e 0x20fc24f80b50c19 0xd45878651012e) (w 0x20d430a84b51096 0x10c4306409780ee 0x12d44258b0f093e 0x12d44258b0f1396)))) (q (q (q (w 0x321a05ac077106a 0x13ec6ae40bd96b2 0x2fdc656853d1586 0x21e44218895099a) (w 0x20dc62386470cce 0xd44208359108a 0x2ff405a883f0c2a 0x2dcc42783ed0fc6)) (q (w 0x212c04b8b0f1cb2 0x3ce441d40bf896a 0x2d4687883e81bf 0x20ea05fc0bf02d3) (w 0x34b20dfc67f18c6 0x32ec42786651612 0x123a0f0c61506e2 0x212c5878a8b0f0a))) (q (q (w 0x6fc05a883f096a 0x78401a8615017e 0x2c3c05f83bd0cfe 0xd442084b51096) (w 0x210465d8986817f 0x2c3c03b8835006a 0x1a4a0dfc4b51096 0x16e426684d50f72)) (q (w 0x10542808e090a72 0x213c5bf889519ca 0x20dc421855916d2 0x20d430a847b108a) (w 0x21041ac83c700ee 0x2fc69a883b006a 0x212c05a883f161e 0x340424941e1896a))))) (q (q (q (q (w 0x44c152835118b2 0x20fc05f81bf1342 0x7844ad8667016a 0x12d44258b0f012e) (w 0x6fe2088cc8817f 0x18946dc8679179d 0x2f420a8ba302ca 0x32b42c58ac319ca)) (q (w 0x20dc5b4884f112a 0x20d430a847b108a 0x2c3c24d883b00ee 0x2d441f88430ab2) (w 0x212c01a884106b2 0x37a03bc0bf096a 0x20fc05f84f70936 0x12d44258b0f016a))) (q (q (w 0x2d605a883f1a1e 0x40c0b48a0d0235 0x20ec04b80b5092e 0x1dc33380bf0936) (w 0xdc425a884b161e 0x12d44258b0f00ee 0x127c769854a80ef 0x212c587883f0872)) (q (w 0x25e03b8849096a 0x304205ace371355 0x2c3c1b5809702be 0x2ff205ec4b51096) (w 0x113c69a8471016a 0x2c3c1b987e31076 0x29fa05ac4b51096 0x211406c80b509aa)))) (q (q (q (w 0x2c3c1b580970f7e 0x29fa05fc4b51096 0x20ec26a80df941a 0x211405f8b6b02d3) (w 0x2c3c1b580970f7e 0x20ea05fc4b51096 0x2114266841101be 0x2fc24d816881bf)) (q (w 0x57c42280bd01be 0x17ac1b584f7012e 0x212c58783711086 0x213a05ec7bf096a) (w 0x2c3c2ef80bd1236 0x24f427b84b51096 0xd7c01a884106b2 0x212c58783711086))) (q (q (w 0x2d45b540bd896a 0x14f441d84cd0936 0xdac04b815f146e 0x2d625a884b161e) (w 0x20fc41d815f146d 0x2d454585191a6a 0x212c58787bf017a 0x34ca05ac79d096a)) (q (w 0x3a6c0e340bd887a 0x205c13380810c62 0x24f42c685df034a 0x210c2ac835f06b2) (w 0x12d44258b0f06e2 0x2d421e80351082 0x25a05ac0771092 0x2c3c41f83b30a32))))))) (q (q (q (q (q (q (w 0xf3a04bc4b51096 0x25c72c86a109d6 0x10e462780b5006a 0x20fc24f80771092) (w 0x25e25a884b161e 0x24f45d4805b13a1 0x220c52c8c7f1782 0x1334208883b1c62)) (q (w 0x177c04b8359108a 0x12d44258b0f1236 0x19f467a88430ab2 0xd442080771092) (w 0x173c0b0831b1c7e 0x1efc5b48d8d106a 0x25c3f18b5d05e2 0x12d44258b0f0cca))) (q (q (w 0x1dc424884f0cfa 0x212c587884f0a56 0x25a43e240bf896a 0x57e27b80df891e) (w 0x1efa0b4c52301bd 0x91e04b81e19476 0x91c41d844f037d 0x6fe25a884b161e)) (q (w 0x396469a81e11075 0x2d458781bf02d2 0x5a625a884b012e 0x3ce40dfcd0f012d) (w 0x2c3c0b4849b1076 0x5a625a884b012e 0x126c5b58cc901fd 0x13544d5883b025e)))) (q (q (q (w 0x1efc22a84f7099a 0x5a425a884b161e 0x31340af41e1812e 0x20ec5068a6c82bf) (w 0x150c209815f0936 0xd4420884503c2 0x2fc0b481bf0a02 0x212c58780b5012e)) (q (w 0x135453641e1896a 0x20ec3df8a0d048f 0x6fc0f08e591a6a 0x211405f81690a02) (w 0x212c01a8841161e 0x91a05fc097096a 0x21143df8a0d02b6 0x57c24d883b02d3))) (q (q (w 0xfb405a8841161e 0x1dc42480bf0856 0x12d44258035012e 0x6fe2fe891a82bf) (w 0x20ec24d8dff01bd 0x59429e84cd02d2 0x2d44208af70f3a 0x2fc01a842b07da)) (q (w 0x212c58780771092 0xf2a01ac097096a 0x2b7439787031a1e 0x1a7442186390cee) (w 0x20dc01a85df0bf2 0xfb41ac847b108a 0x212405f81bf109e 0x12d44258b0f00ee))))) (q (q (q (q (w 0x2c3c294815f012e 0xd605f84b51096 0x1de2fe85271235 0x25e25b80c10fc9) (w 0x213205ac1671a4d 0x7e42b84035806a 0x37e00a8c5a817f 0x57e2388e370995)) (q (w 0x2d40b4c1f5063d 0x6fe0b382f91526 0x2a4a0f0c6831a59 0x8d44e7424783ea) (w 0x8d633e86ab1ad2 0x8aa135c0eb0be5 0x25ca100c2bd0402 0x8ae53280eb004e))) (q (q (w 0x20f417ac0e70f91 0xd66014834886a3 0x100635e87730b81 0x101627083a309b5) (w 0x1046447803b10d5 0x124e2bb8a610671 0x67425ac2a50f1d 0x77c40444938926)) (q (w 0x136e01d8820896f 0x22da1adc35b0ae5 0x11d2270c8a50086 0x2a4a2b8c45101be) (w 0x56417c831b05aa 0xec44f84110f8e 0x207a2c6c10d0086 0xec02187f1132e)))) (q (q (q (w 0x1a2a2ccc17104da 0x1a9c44085111ee2 0x22a433e86631d92 0x3dbc2cc88550b1a) (w 0x163601d804304da 0x16660b882e71409 0xe022cec0e71025 0x1a1460e43818bae)) (q (w 0x2b8c40445c18c9e 0x77c71e45f383be 0x77e0ef8f0a8c17 0xaa2308c1170635) (w 0x20e2363c2a71d2e 0x12da3c0c4e309d2 0x13ac5e641838306 0x48e2be81228f0b))) (q (q (w 0x5123c7cea1096d 0x3f453e479d8a22 0x1f16252895e8f7f 0x4b2350c49f0d41) (w 0x5bc137412d8606 0x1f8e24f8bee84df 0x3d2a1ffc52707fd 0x16a456047e583be)) (q (w 0x81e0be8206900f 0x325a404c6671541 0x16a4200480b8402 0x205e1698daa8803) (w 0x2a3a3abc3c50ead 0x1684028483585ee 0x20de0b08d1480a3 0x20ee47185a111ad)))))) (q (q (q (q (q (w 0x20f647c85a311c5 0x3cd2261c34f0985 0x3a474f483f8d06 0x1772420c04311de) (w 0x10c3ec45dd936e 0x8a42ca48419082 0x8a6331864f140e 0xe2c554834f0ead)) (q (w 0x20221c5c6150fc6 0x127c30685191ca2 0x145c11a45959552 0x2026021889a846b) (w 0x48408f81091d5d 0x27941228a929087 0x210442b484585f2 0xd5c2bb484990aa))) (q (q (w 0xac415782a69097 0x199c2ae89588563 0x10c01d889c909f 0x2206403861e90c3) (w 0x1f62441ccbf1291 0x20c2091c7c70246 0x144c43645058a0a 0x1fb41d087d890db)) (q (w 0x1fb61ff85528743 0xf3a44ac16319a9 0x2d3a46ec39307c2 0x1acc13c80c11c8a) (w 0x7ec56786e70d7a 0x15642568bc9005e 0x1e2c57c884c8183 0x381c3ec836f01ce)))) (q (q (q (w 0x34f468684e30caa 0x129406c8adf01a6 0x34e45c8841114e 0x23c622884e3196d) (w 0x39841a984a50739 0x246e42088a711e2 0x34c48d80711b45 0x3d7c48040d39172)) (q (w 0x53454d84870d36 0xd7c069883b1237 0x2c3447e810d0afa 0x43448d40d39172) (w 0x2c3447e857d1076 0xbcc1248cf69237 0x257e188861e92b3 0x253c48085e105fa))) (q (q (w 0x253e447895910ce 0xaac13c858712bd 0x12bc447894f054e 0x156447c8ec109c6) (w 0x398421d84390f6a 0x229c252810d0826 0x15f441d88d71082 0x246c1b08b0d11fa)) (q (w 0x554505811e86c3 0x43427185130a9a 0xd8442088a7094a 0x47c0388afa8a27) (w 0x1294086855302aa 0x253e1b08841114e 0x1c41ca83410181 0x30608d811f199e))))) (q (q (q (q (w 0x1f6406081550aa5 0x1294086888f11de 0xd841b18841114e 0x15644a788f91d82) (w 0x2c3447e883b11ae 0x16ec70840c18afa 0x940388de3072a 0xbc6d1494f823e)) (q (w 0x15ac2dd8de3004e 0x1f624acc5590ade 0xd0457e87b502ae 0x1294477894f12b2) (w 0xd8448d8841114e 0x43424184490b36 0x13dc418857d1076 0x235c58688fd0182))) (q (q (w 0x17742068e068893 0x112447c8393069a 0x12941b085130182 0xe4a060c841114e) (w 0x3041a988f11cc2 0x210445384a501a6 0x25c40e240c19172 0x1ed2069c199101e)) (q (w 0x20408f836182ca 0x161c4ae444980e2 0x43443b84ff0a27 0x1adc51780248bbb) (w 0xc4c180871d111e 0x12143b68a5e9237 0x246c180844b0e3a 0xc4c0d4810d053e)))) (q (q (q (w 0x235c6e288f8853f 0x21342248c7b124e 0x13e427e85851246 0x223c48f814d09ee) (w 0xc2c0d4810d1022 0xaac27f82791202 0xc06086891f054e 0x246a14fc4f9053d)) (q (w 0xd8c086829f0b36 0x12b214fc5dd0352 0x235c2ac856d162a 0x47c03881c30332) (w 0x1f640ad8d2901b6 0xabc4b889db109a 0x20440d2829f055a 0x20c41b1810d02e6))) (q (q (w 0x13fc13c891a853f 0x89471682a91b62 0xd8c086829f1bca 0x35c214fc8310602) (w 0x11244d343018572 0xa9c0d282f310ce 0x20c413c82ad0552 0xbf45f589008897)) (q (w 0x238c00382a710ce 0x5cc22588c90182 0x213413c81d903a2 0xbf421f400788f6) (w 0x396c21c8bc71202 0x4ca21fc811055a 0x396c22481cb12c6 0x2a4a099c811055a))))))))) (q (q (q (q (q (q (q (q (w 0x4cc433816705e6 0x2c5c41d843f1192 0x7640e88005000e 0x1aaa003c84d1062) (w 0x24b2099c6830a4a 0x2f5a0e8cac70cb2 0x1b6435c86c11bfa 0x33e09780ce887f)) (q (w 0xc82097c4530d86 0x28d441b444b82aa 0x1c240908075049e 0x2b2c35e86bf16fa) (w 0x4144f289a91706 0x6fc16682d50212 0x121617c8167016a 0x1b0e002822b1d39))) (q (q (w 0x1447784850fb1 0x121600284848db3 0xdb400e801913ed 0x191c328867f1646) (w 0x2cf42a184cd0d1e 0x1c0c3c383c70436 0x6b401086f30df6 0x31f45f981a51ac2)) (q (w 0x1b645b382b31b42 0x1b0c0fa89a90592 0x2e0c00281bf0212 0x2d417c8b4f13ca) (w 0x6fe2be848502ce 0x6fe0df84850f9d 0x2f221e3cc7d18d9 0x1bfc59546c38b42)))) (q (q (q (w 0x1c765ff87048dff 0x19545b680391389 0x20de17b86bc8edb 0x6ea426c0310695) (w 0xef40f0492780c6 0x18940fb8bce83c3 0x3874716494f8c3e 0x29408d4959821a)) (q (w 0xfcc6ae40a5823a 0x2214484869d05ae 0x119c31d84450792 0x135429c80f513f2) (w 0xc9c16f832a87e7 0x14e612c8dea85bf 0x30f41ef879d1805 0x13ac66c84a50aaa))) (q (q (w 0x1cbc1e4870287bf 0x177c11d8add0c46 0x21bc45886ad0652 0x18fc222830b16be) (w 0x168c074846708c2 0x133458388af0f92 0x36f428d8cfd1d92 0xf7c44b87f507da)) (q (w 0x1394784828c8c47 0x252c01a827301de 0x22d43118c0309ca 0x13221efc3df112e) (w 0x22ac1ef84ed0862 0x1a4c100863287bf 0x2aac01a42018b9a 0xb2417a88848863))))) (q (q (q (q (w 0x188e41089770993 0x18ce01a8ced1041 0x802381c3f50b11 0x33d460185470a8a) (w 0x364c41f85f71d92 0x300a100c67d0fea 0xd22a2c4e509da 0xd44442454785ce)) (q (w 0xb243fa8aab006a 0x144428d8c0286a3 0x1e2c07d8888907f 0x1efc06981cd00c6) (w 0x20440cc880f12e2 0x26245f440d38076 0x1efe4088aab15ea 0x310c1c4838501f1))) (q (q (w 0x17ec03f85970f16 0x26d43df8d4f0362 0x204441d8b1704ca 0x47c0ab87b481f3) (w 0x2f0c4d380710102 0x79c0868989070b 0x17ee01d881115ea 0x9444b88aab1a85)) (q (w 0xa7c22481850386 0x34c06080f91192 0xec408847b021a 0x17ea14fc03b11c6) (w 0xc8c0e284b50526 0x94418381b1136a 0x1ac61b85968893 0x1efc03d806f00d2)))) (q (q (q (w 0x129447181d10892 0x232449c8e770182 0x204423d890109fe 0x2452035c03b0626) (w 0x169c06c87b502ae 0x20443ec8aab15ea 0x6c43df406f8076 0x1bc03541d18366)) (q (w 0x1ac73544499c5a 0x55c3da806f061a 0x2bd406c87d90236 0xec408810d1556) (w 0x5541c2832280df 0xbc402d8d61004a 0x247c2438e2d0b36 0xc36086857d111e))) (q (q (w 0xc2430285c10d61 0xc3427b806b0cc6 0x7740f3821304a2 0xec40881d100de) (w 0x30448d88c880d7 0x256400382ab1b62 0x11ec07c83631bca 0x4340d288e3050a)) (q (w 0x1ac14f82130076 0xa7c0d2844901a6 0x41463a400780d6 0x1be01886fe80d7) (w 0xc02060c4d5114d 0x34e15c86990e0e 0x2f9207cc03b1011 0x35720e8c5290a46)))))) (q (q (q (q (q (w 0x32ba0eec9091956 0x210445341e784be 0xb7a14fc8b904bf 0x40216fca6f1276) (w 0x441dc86730952 0x20b216fc2df0036 0x12dc6bb88fb05ca 0x128c46288b5021a)) (q (w 0xb9633980350956 0xb7c1728c811145 0x14840f042df806a 0xc0642088a285cb) (w 0x128c2548309916a 0x8bc546430d8ce6 0x202c1c889bf134a 0x19cc195832d057a))) (q (q (w 0x22e2117c2650f1e 0xaf617886a309fe 0xaf4185890d1151 0xba4107862f0bbe) (w 0xcac19682c91276 0xaf633984a31902 0xc0c19382e1053d 0x128c64082bd04c2)) (q (w 0x21043fa42618ce6 0x128c13082bd8fe2 0xc3416f8c810ce6 0x9841178f3084c3) (w 0x332c392422f861a 0x984640881e84c3 0x19cc251829e84c3 0x2692130cc8104c2)))) (q (q (q (w 0x68e006807b0346 0x1f1a148c0e70521 0xc0e3e482df8086 0xe444d281850522) (w 0x285411882c90c6a 0x24742e781a30376 0x27f43398265050a 0x19ea0d1cc811996)) (q (w 0x99431b8d8f0722 0xa442e381a28523 0x320434a829f13fa 0x68e13086731996) (w 0x268c4bd80431151 0x320414f82918cda 0xc2c19243859996 0x68e0d183848723))) (q (q (w 0x226212fcc8104bd 0x10c26688a91982 0x19b4323825f131e 0xd46408b0d1346) (w 0x8be11781a302aa 0x20843fa898b053d 0xd41178ccb1902 0x8be18681a38346)) (q (w 0x310212fc4c50969 0x24d42758d350d42 0x13fc2ee8e2c861b 0x6a44f582268773) (w 0x112617f821f0bda 0xa32243cd6b12e5 0x228a2d3c2731ad6 0x170647b803b1462))))) (q (q (q (q (w 0x33442eec22b1675 0x293c62045fb82b6 0x127c49a8171157e 0xb3c2fd87008c5f) (w 0x22d431788c50faa 0x169c0fc82890b82 0x221c4738449090e 0x170641688df04e6)) (q (w 0x56c1158af30235 0x89a317c28903f2 0x17b40d4867b9706 0x3a62392c2ff043e) (w 0x1c947808da10afe 0x239c24385a70c5e 0x31022bfc273110e 0x127c49a87410142))) (q (q (w 0x228a317c1710143 0x228a3dfc03b0086 0x127c186862f0d76 0x15fc46287bf116a) (w 0x23ec47c85c11636 0x8bc46f88f70626 0x17065b488b48aff 0x23dc2bf88f90f7e)) (q (w 0x1d4c2e0457f845e 0x17062bf828511f2 0xa143a9830d1169 0x165445a430d91f2) (w 0x12dc18688a31082 0x127c2528308861b 0x8747804309861a 0xa9e15482a70562)))) (q (q (q (w 0x1c5c61781a105b5 0xf4401982a71676 0x9cc4fc846308c2 0xa9a158c1f90512) (w 0x2422186c11b02b6 0x13dc0d083f31aa6 0x228c1588441092e 0xdc4186810317ce)) (q (w 0x169c45a82890cce 0x221c4738753090e 0xc4c47c8273050a 0x170447d8309118a) (w 0x344c3a142b18afe 0xaa410e8ef28613 0x23e2186c2731246 0x121e45a83f38f7e))) (q (q (w 0x23da2bfc4e912e9 0x165611783f387e6 0x2822d3c1130929 0x165445a88f905ce) (w 0xe4a050c2b1006a 0x5c4050436f86de 0x8bc24388f68143 0x310469a88f8890f)) (q (w 0x12d44b485290a46 0x4ba2cac035188a 0x3ec4c4811305ce 0x29b2097c0350b2a) (w 0x237c3a185591782 0x222408988d312b6 0x56c51288e708ae 0x12d22cac7d509aa))))))) (q (q (q (q (q (q (w 0x31ec14e8197074e 0xb9c47c43a7896e 0x165411b83a70b83 0x29a429d42379146) (w 0x1b145df84170d6a 0x48408181050212 0x4040108e150236 0xe9e06c815b09aa)) (q (w 0xfb463b853f0139 0x27c1d38a6d0192 0xc2436288d311be 0xd040148c7b12b6) (w 0x42403884410c7e 0x48435a8b2d020a 0x221c47384b70236 0x13540ad8aff01b2))) (q (q (w 0x170441682370faa 0x4bc45188c5006a 0x23dc15880a1090e 0x56c08d8103045e) (w 0x20b411b80d90faa 0xac401a8487025e 0x8bc47b80a1118a 0x11141e48e3a813b)) (q (w 0x150c082810900ea 0x48435a8b2d146e 0x228c26a80e90236 0x1f540b687b1025e) (w 0x221c473809d02aa 0x28446284870562 0xf240848e3a813b 0x48422384450052)))) (q (q (q (w 0x2cb451b811b0a86 0x56c26a80e90d6a 0x4be1f88542813f 0x1f5211bcc1f14d9) (w 0x126c45182b1813e 0x221c05088c5013a 0xa7204ec48711ce 0xb9c4b2894b1662)) (q (w 0x127c21c860c8143 0xd45068df08613 0x22ec42088a8874f 0x1f2442087c6890f) (w 0x14fe19c83928a77 0x22722bfc4a50afd 0x20c22cac8af1082 0x1e45c829f000e))) (q (q (w 0xeea2e0cbfd092d 0xf2c26f462f806e 0x1aee43088ae8d6b 0x22b23d8cae91155) (w 0xf4c1ac40f981f2 0x242a1accbbd095a 0x2c3446443d38596 0x202602188aa8f7f)) (q (w 0x202e1bb8529092d 0x165a407c7fd1061 0xa6a1bbc5f906ee 0x12022fcc27f01f6) (w 0x25841cd448189f2 0x30fa27cc3990b2e 0x27cc0818861834a 0x202444c488999e6))))) (q (q (q (q (w 0x740f8887c9013 0x13b427580130032 0x234e5698aec83e3 0x12c62a084b109bd) (w 0x3aca26fce511899 0x1a427c48df8026 0x80c045406980c2 0x200a045c0b70162)) (q (w 0x2522101c01d0032 0x10c42b44f98cee 0x2104455480390aa 0x180c29389ce9217) (w 0x24765a786b89237 0x225a46fc01911bd 0x29fa48fc4a90946 0x135411b495f8a02))) (q (q (w 0x15145b1423782b6 0x13bc10149619d92 0x24cc3e4496389ce 0x377a4bac85712e3) (w 0x32419c49778a46 0x3262388cc90996 0x46a241c8750905 0xffc5d9487581ba)) (q (w 0xffe28b8211165e 0x1a9c1d98403156d 0x21e24c0c1e11a5a 0x261e2758cb716ee) (w 0x1e224cbc9330f8d 0x20da4d2c113022a 0x19940f0483785e6 0x139c0af847283c3)))) (q (q (q (w 0x27bc01a49a78cfe 0x26d630a81a29357 0x21b42db8f6d1875 0xdfa2dbc3130816) (w 0x101c6ff406780ce 0x7a61db81e8880f 0x7a21dbc75b1045 0x32d443c41e989ce)) (q (w 0x21e627f8a388eb7 0x149c4878409139d 0x116c407490f8cca 0x20bc5b485d8936f) (w 0x230c08d45d984c2 0x17662ec8830937f 0x20ca4e5cb290069 0x6ac38e45d98bb2))) (q (q (w 0x12942db471d8352 0xc244108841103e 0x13546988a7e8b6f 0x20a43de88c3165a) (w 0x208c40f83ed139b 0x16dc1db49dd8b6e 0x245d38a96876f 0x27bc1db89dc93df)) (q (w 0x14121dbc261105e 0xedc4eec8211082 0x27742948261105e 0x14121dbc261105e) (w 0x27be130882f02e6 0x1dd624781130ee9 0x27de24d8c4512d2 0x207c4fcc09f0f79)))))) (q (q (q (q (q (w 0xdac414881b13ee 0xedc4f788210a52 0x207a4fbc5b71046 0x1ef404f8cd10ffe) (w 0x20a440d89f7006a 0x27bc410852906d6 0xede2db8823076e 0x1ffe414881b13f1)) (q (w 0x3222dbc5b71046 0x30ec33f852312d2 0x113c24d8d3516d6 0x20c428281eb1042) (w 0x16dc064c81f0fbe 0xede130882f076e 0x21dc0bc89471bc9 0x5e608685e11546))) (q (q (w 0x13ac35089351875 0x14144108d350936 0x20c422d8261105e 0x20bc22d80c88d43) (w 0x126c66b40c984c2 0x98441785051042 0x17ec39d494788b6 0xd40ad8a5516ae)) (q (w 0xfb44a38ca50f7a 0x20a440d8b6b0192 0x20842ec83b7105a 0x116c130882f0a0a) (w 0x123a064c6a11046 0x13dc3ba45fb8226 0x10843cd853d19e2 0x20b40ad85430826)))) (q (q (q (w 0x1a84411849b076e 0x20840f5836b099a 0x116c130882f0a0a 0x251c41880c90f7a) (w 0x32641880c903d6 0xd0422f8e0508c5 0x2b4c4118441072e 0x6dc24a85c10092)) (q (w 0x1f7c414881b1776 0x199c1b880c9103e 0xecc201840d0aba 0x1f7410683ed077a) (w 0x9844178c91193a 0x14162ec8695076e 0x190431f8ee7144d 0x3bc53f46a181de))) (q (q (w 0x209c4fe882e8eeb 0xd449987bc928f 0x10dc4d649ef994a 0x17fc68586a8886f) (w 0x27e62958c2a93ef 0xd2500c5291875 0x2e6c312427f84fe 0xec44f4a058bd2)) (q (w 0x16641364a0791de 0xec23d87b10fe2 0xd41d3888484db 0x21da173c2c905ce) (w 0x22a41788dc9190a 0x55c3d282691826 0x1aea134c043021a 0xb9c23d82690b1a))))) (q (q (q (q (w 0xd44c5881e84d3 0x1fc416f82691bb6 0x10c23d83b90f62 0x257434c817884d3) (w 0x9a44518ad11b92 0x5e6021889d021a 0x200c59c858712b1 0x43423d887702f2)) (q (w 0x2ce20bcc043113a 0x1ec421c862d0bbe 0x9a6086847b1c72 0x14e440484ff0b01) (w 0x3e449b82691006 0x5e42d185a11146 0x10c3f8847b113a 0x279c1364179821a))) (q (q (w 0x200a134c1790086 0x5e423d82691852 0x5640738c2682f3 0x9b6515811a84d3) (w 0xa0a0c8c1910069 0xa5401a4283850a 0xa6614c8034852b 0xd214bc2970069)) (q (w 0xa7401a429b8536 0x3fe14280fe853b 0xd207dc0fb0069 0x65c01a40fd81fa) (w 0x9f613e8034832f 0xd216fc2e30069 0x67401a41998332 0xb8e4978034833b)))) (q (q (q (w 0xd20cfc285033d 0xbac01a42938526 0xbae4ec803485cf 0xd21d3cad70069) (w 0x2ccc01a43b995b6 0x16065bc80348a73 0xd22c6cbf90069 0x252c01a4599925a)) (q (w 0x21de5d880349007 0xd2314c6290069 0x311401a492d931e 0x24de7258034925f) (w 0xd24a5c2851bf1 0x254401a49599cca 0x263e63d803492a3 0xd24b7c96f0069))) (q (q (w 0x2fec01a4995932a 0x1b8e371803493b3 0xd2505cec70069 0x2be401a4a0d9d12) (w 0x288e7678034942b 0xd23a9c2850ea5 0xa147904a2f9d02 0x262e4c580349463)) (q (w 0xd2498c2851261 0xfdc01a48d191a2 0x29261428f6687ef 0xd2525cc230069) (w 0x262401a4a4d9756 0xfe142803e9313 0x15c2249c4930069 0xa1406f4571850a)))))))) (q (q (q (q (q (q (w 0x1db6142876c81bf 0xd252ccd8b0069 0x17e401a4007800e 0xa161428a208bf3) (w 0x356201ac0a10069 0x289a050c347135e 0x9c4d7c4630c86 0x27f444e4a218052)) (q (w 0x15744254a5f914a 0xd0c4a481dc9097 0x188c45a8d3f01f2 0x22c42978ec9090e) (w 0x6142a283ed10de 0xd044b38a1703f2 0x3d4230844508ce 0x14ec44b84cd0c66))) (q (q (w 0x121c3e983de8687 0xd0c4578c751bce 0x151443788b10a5e 0x285c01981f904e6) (w 0x111c4b382cf08ce 0x14ec31980f508c2 0x15421a1c897099a 0x3c321efc4290a3a)) (q (w 0x1a3a1c0c7f50702 0xb241c0887d0cfe 0x225c1a183df121a 0xd0e14f81710c66) (w 0xcac196830706a1 0x208445a826502e2 0x81e1038c24860f 0x13541038a130f4d)))) (q (q (q (w 0x20843e48673123e 0x2c344554207845e 0x10c4574207840e 0x3bdc11a438194be) (w 0xf7e59786650c06 0x15466c3849f07fd 0x361c24f83df07fd 0x23f46a684b709c2)) (q (w 0x10a44de43df961a 0x10a624f8c1687ff 0x32f41ff8aa903c1 0x2c420f0c5170aa6) (w 0x11c23a86238ea2 0x2934446819d01fa 0x6761dc8576808f 0xee6227849b16e5))) (q (q (w 0x18ce3ab86150405 0x29223a8c44f0f89 0x57c00e47579992 0x3fc24a848f0036) (w 0x127c3238cc91492 0x12d20afc751089e 0x178459c47d39b52 0x12545728018923f)) (q (w 0x27024b3c373093e 0x125400e850f02be 0x127c00a8a4b018e 0x33243e940c78ea2) (w 0x1464262844f093e 0x113c24f8473018e 0x138c2d3801c818f 0x18ba0afc0c709d2))))) (q (q (q (q (w 0x11be23783951b86 0x97a287c09d10c5 0x1454237847506aa 0x12dc10183ff17fa) (w 0x13a4271844f093e 0xeea12fc15f018e 0xdac227846f1256 0x11bc275881088df)) (q (w 0x57c21c8515098a 0x11be12f849f018e 0x2d1c009833b0a7d 0x97c21c846f0032) (w 0x31c27184e902be 0x13b45fe40c7893e 0x288c29c415f89ca 0x338212fc5470cda))) (q (q (w 0x5e445489950d0e 0x225c12f88a50fe2 0x22a40bc88a484bf 0x97c30a89d9045e) (w 0x1fc44c5425f912e 0x97c40f446f903e 0x1a0c29086a684bf 0x151c6a5453f8cca)) (q (w 0x2afc0a282028b4f 0x1fb20a2c49f0e82 0x1074015462f8a2e 0x35f2015c24f011e) (w 0x1f22047c7c901b2 0x1a9e42b868785a6 0x375a3a8c1990af5 0x8944f647d3906e)))) (q (q (q (w 0xb5c47442218442 0x10c41c84225859e 0x37458a47ed84ca 0x289c2b68973095a) (w 0x20de13985590b42 0x2bc0568157010d 0x2b741cf8c7707f2 0x1c3c3678735049a)) (q (w 0x2ec35f86b90d82 0x20403d87a70f22 0x62c0e3807100fe 0x1fb441b8185030e) (w 0x24f40d281a90356 0x1fd42d085591752 0x177c42b826510de 0x22d42fb88af0bfe))) (q (q (w 0xd445a988b8815f 0x17fc05788ad116a 0x35fa057c8b510ae 0x2f431a87a70826) (w 0x22ac18586ad09ee 0x215c13280af060e 0x22da057c821116a 0x22d442b80af0346)) (q (w 0x2f60b883f6815f 0x2dba0d4c3dd09e5 0x554033424d885a 0xd6a033c8230a86) (w 0xd4627989f10b8e 0x1ed21adce290f2d 0x16743d443f78b3a 0x1c41fb43f98f96)))))) (q (q (q (q (w 0xd4427383f906b6 0xf7421c843d0856 0xe641c980710826 0x34321adc4cd06a6) (w 0x61427984511702 0x306c1bf8cfb0986 0x14bc1ad847b0076 0x244a687d887ef)) (q (w 0x34d4683835087f3 0x35a004c00906a6 0x3641fc80d782b6 0xfe626683530fee) (w 0xfe417a80d70f91 0x35e266835307ee 0x23241fbc4eb0f61 0x102431a43f981ae))) (q (q (w 0x3fc0cf801d0382 0x15cc68680390416 0xd4c324864b1dbe 0x207427488f10872) (w 0xe400e833a8417 0xafc2ae8cfb0f42 0x16760aa81208987 0x36403884390aa6)) (q (w 0x8cc15f833b1a7a 0x23c4274820b0986 0x82e1ad83f9103a 0x1fc01b876d1a19) (w 0xfe440e820b06a6 0x67e0e0819e806f 0xdc06380091191 0x1abc47e403781ae)))) (q (q (w 0x2601b80c70012 0x18c206bc03711f9 0x102476c81ff033e 0x25143a98c190082) (w 0x35c6838a430b8e 0xdc45b835b06a6 0x388447e40418012 0xdc1a9804101af)) (w 0x6f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,1135024766794539060),(4,596756318093160006332558917685),(5,1805979735667294212),(7,1040455223477985427),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(18,2147663877),(21,3390080793744088858916265813238012479551881221),(26,77078356133923174768345140),(27,614091105715784597795916267573),(29,139102516093015),(30,66800826099900788803485832),(31,92370050850869),(33,16979255381),(34,139649050722388),(35,343045836792520650267388683169013607366708),(40,4464575992131244785671),(51,38219848688277611895172508946900156496),(52,8523377665533124206727),(53,2150190453584585924434242635489284),(55,262470492258846274375257702421),(59,1148557009375387855),(69,62871669612198455084646532),(71,963852239645450262),(75,2150170652589545835751205056823317),(77,436884902144081949),(78,16107708528),(79,477434892520013853),(80,454910295165534213),(82,26939511439377),(85,4685981958661636407358),(87,1148535560240545856),(90,69825498456124),(94,1085491218207752244),(95,3984965149812410785837),(96,1135023660840230941),(98,1139540462861770813),(99,15101255893),(100,14295769256),(101,609134811717862121814629720211),(103,623989487615682899805222371475),(105,4538376475924081524780),(106,14161494171),(107,9150670553977369952376),(111,10000326709),(113,50583239565331),(120,454892702778236933),(121,9335137989766461898914),(124,1139536064412590180),(125,117107988783156),(126,117107988668468),(127,81923415244853),(131,626468994877572400713564594212),(133,152464114416257645017047235912217445679108),(135,932341890627543176),(136,1080990362527146012),(145,544992185599819804),(148,88255274473445787856699396),(150,1139516821147631763),(151,436901396831920160),(153,140204243116222),(155,139649251549247),(156,51130847731741),(158,8855473088856117289024),(159,270233571774644229),(162,9335133488917560090784),(166,5839044670),(175,9335065932723656384674),(180,292768064733552672),(185,66527433515093),(186,1085491220020109472),(187,123709958094993),(188,1139527262481096791),(189,76473781971626089083576337),(192,1148557007630540963),(193,139103590449315),(196,3984965149814423920645),(198,1315079681447600132),(199,1315106069726666756),(200,95119098552372),(203,92919806599220),(204,125905424130100),(206,1031432077814431796),(208,8523595835),(209,136905372475504),(212,1135030266232520913),(214,1324114368627269638),(218,1148541614467727558),(219,9076838540037124849798),(220,53330676514864),(221,126455515504774),(222,103908211294240),(223,572015433638223937),(232,1026943325017047140),(237,1806001728584532012),(238,2576145826152643252826559937527852),(239,16980418723),(240,1148541614534877344),(241,125909249695949),(243,869299194170720401),(244,1139542662422683861),(245,1139532216055480488),(246,32040297616812779986280454),(247,102266259734690),(248,76472860120873842840051777),(256,631425893486005664245200724054),(257,131956026753228),(259,136903560536150),(262,9372026984762030350542),(264,77078356133924276428005582),(269,13503521126143398363185),(271,3355828239),(272,7449518127),(274,262463237855265752723526705156),(276,77078282337941328869294242),(277,3557031941),(279,16711688304),(282,77078356160943125077614754),(283,3911164660520807800852),(286,436884902143975441),(289,35738154803217),(291,262463238002880245957528911894),(294,7969925792727263412359),(299,9372026980363983839438),(300,9335137994714264248482),(303,9335016388178475647028),(304,2039976),(308,35737685041181),(309,1769950940997263366),(310,105559626006548),(311,123709823836305),(315,450407795855368221),(318,12550823988),(319,12013690932),(321,102266595065909),(322,69218973125736452318068789),(323,31435797993673398306627605),(328,139104932757630),(329,103914923008052),(330,103366039732276),(331,103366039601204),(332,97867541938228),(333,846774597487591476),(334,103365100077108),(335,16913187028),(336,136347495604245),(338,80273342496881),(339,32038895677776175495872534),(344,8854941616819476799554),(346,279808000370424893023302664236),(347,990388907281769675807300927506),(350,14363033763),(351,15369674915),(352,35737684910100),(353,9076770979996205965462),(354,9076798002144061571207),(367,139100906020916),(369,1130522268021071924),(370,9408947495057036632279),(371,139100905906228),(373,1139514621251829812),(374,9335016377178527531072),(375,1148556456263917743),(378,117653515968533),(384,131955623329879),(385,139102583947292),(387,1013427576855461974),(388,132506252402881),(390,2150190453584585937943940529537028),(392,279807395833728110513388732462),(396,2150192940044241205894887984447516),(398,116004651442196),(407,80273342496835),(409,9408979015305954599074),(411,216060880781411),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(417,8301998720050741059670),(418,382851053470777349),(420,1459212463857246212),(421,1459221259950268420),(424,596756318203862990422221111500),(428,802221719300356454291347898377),(429,72846230235981445951176757),(430,1026937276964839556),(432,138548129570849),(433,6912925703),(434,1468229559387799623),(435,1468220762757849094),(436,9335043411976606220476),(439,972891882614456455),(443,1085494518219399334),(444,35738289143837),(445,139101174259764),(446,9076838537839242788999),(447,1035945575865442438),(448,9335088446873300566118),(450,2039934),(453,1085494519159070935),(454,8117540287063730061449),(455,126450682732565),(456,140200686092464),(464,16911966261),(467,124807187562548),(470,628947897750357090497287733383),(472,15053020595190753755202),(474,923326993851793540),(475,16174817448),(476,140202162692303),(477,932334193106534532),(479,9408974517204422500559),(480,986377388634980484),(481,572019281995743291),(482,119860593524899),(483,172881721430971722681350956225606350913580),(485,53332622811168),(487,8412688191693260423366),(489,46733606740021),(493,270245116848013317),(495,1148549861475516536),(499,414377898989232148),(500,14905478176593689411616),(501,896276805966422114),(505,136355548889175),(507,9335047914476721348704),(511,131956496613585),(512,4132561619849797025836),(514,1567305453124878364),(515,347129557624267792768942578900394090479749),(517,123706333732928),(520,66526292639811),(530,58830852235332),(532,1040455223410819208),(536,869298643609600052),(539,9335137992517187469517),(543,10323037385189039406528903849940698339921562222596),(545,8449626720235536687237),(548,572014334193319983),(549,88515048603696),(550,14351972260597132320786),(556,9335169511110663209024),(562,9076798001593970114695),(565,9408979012007419863202),(567,9335137985368414650420),(571,76473007681313984837451938),(574,38387859393796452441759781),(576,53332421566486),(577,252566065176379990021716885508),(578,572015433302417437),(579,139652339761278),(583,999917878962077846),(585,594280438199043146579419643956),(586,123709488226454),(592,136905708282071),(598,468430992873914404),(600,17614238568163927229129579126329704476),(602,131951194325124),(603,1966243),(610,15101255815),(611,486445941138726917),(612,117660428451893),(621,1139528367764471929),(623,1013429777422925957),(624,1139547059529613432),(636,2576170584953502769928000296812610),(641,69825095983126),(642,118210453373033),(645,1148550410023567522),(647,16107044928),(649,38387195225429858958237718),(668,9335165022361691324468),(669,14363033628),(671,140203706245335),(674,9335065932723589333078),(675,139101174472756),(676,1085497266528592041),(680,9408979020254428274903),(685,213861857525859),(687,77078356084376432981581986),(696,8080646798915438436405),(700,1148555360442507327),(703,123709353992340),(704,77078356169944826303676468),(710,1148557009375043636),(712,554003234286264358),(714,126458200227942),(715,130857387475110),(716,972894631594336308),(717,6308945939),(718,10804690952),(723,9335137994714264125492),(728,57181517570055),(729,5838544903),(730,3837386693622905561120),(731,132504104534101),(736,609133602755144512689226924182),(737,1639371844329504812),(738,1639370194458083372),(740,1085498367919390769),(741,1085493417432424617),(744,132504909906093),(748,12953387134),(749,1135039063399170220),(750,1787965339506835479),(760,1139543211977121997),(761,15503483006),(762,13503584176538181550126),(764,959370085729984564),(765,999917878962077843),(768,1085497266528706735),(771,38387859393796452441923629),(772,9999933472),(773,1139537160501665897),(774,1013428677844271297),(775,1080995317645164718),(776,292768064666263573),(777,1144045712428351662),(781,609133602681357481412095959123),(782,200118431785009),(785,76171182104317344890519693),(788,77078356160951919358263348),(791,9408852906269715587232),(793,1013429777355882700),(806,139102583545977),(815,1108009217821393103),(823,136905708282069),(829,4685968424769251753998),(835,963817603619856437),(838,626473226597592421681140826272),(848,55531981676597),(851,963875879145414709),(854,140203706269886),(855,16711868629),(857,1751936540138848260),(858,17614238570642527759756376763237924892),(859,1769950938648330244),(860,1787965337157812228),(861,1139537163924217958),(862,1751958533056086060),(863,1823994134176776196),(864,1842008532686258180),(865,544994935452770372),(866,2435051291319650533380),(867,1324114368895565830),(868,436895897461628957),(869,125908847091925),(870,950348591616016389),(872,3318029),(873,69826370846779),(874,3318031),(875,3350799),(876,138546988720193),(877,1144031411797172311),(878,631425893818038048723517841570),(880,3318043),(881,1139536611148628020),(882,3318049),(884,3219749),(885,3252517),(887,3350821),(888,3186983),(890,3252519),(891,3285287),(893,3350823),(894,1769972931565568044),(895,262470492258846274375257702404),(896,1783483730447679532),(897,4058752127208774164559),(898,1819512527466643500),(899,1842030525603495980),(904,3350833),(906,3219773),(910,262474421304599456974683562005),(911,38085074315869460290191404),(912,118761216049287),(913,468429893160902701),(914,69825900986415),(915,3252549),(916,3318085),(918,2679109),(920,3252551),(921,3318087),(923,14794766178158820032578),(924,14942340130748496445506),(925,14610298737421724516418),(926,14942268070955837972498),(927,14647120165776485146642),(928,123709488226464),(929,1080990369707925609),(930,1085491220020109505),(932,3318097),(934,224307217989731),(935,15052948535398095282194),(936,1062975419295539252),(937,139103723774005),(938,1837537925454839866),(939,66498890031626626620629045),(941,626473226597556399482533986508),(942,3318109),(944,626470506366937840927120949410),(947,3318111),(948,80273342496875),(951,3187055),(952,3219821),(954,32039928803546090067894304),(955,3285357),(958,1026900988382969956),(960,9150598491986426708088),(961,954843394345042004),(962,1139532216055480416),(964,864771401797632064),(965,138548264091780),(966,1143994578694602878),(967,12953395363),(968,963850593599782998),(969,1035908187637710950),(970,1008886589873487968),(972,657604719426961424),(974,1148557008301678808),(976,1108018014988288207),(977,9335065928322052685958),(983,11207688245),(984,1139533865389334624),(988,1139514613868953628),(989,54168272163194087940543309825207550029),(991,16913473632),(993,1842008535035191302),(994,123709354033357),(1000,262463238002875734110222065670),(1001,32040223861371028388487172),(1006,130857387729111),(1008,26297235908861139223625732),(1009,1085494518890553540),(1010,9335183037310023884969),(1012,1108005919353659542),(1013,139099160182836),(1015,1004372544080191591),(1017,16711950549),(1019,125908511531156),(1021,17114800341),(1022,139102583947432),(1023,11275083861),(1024,69825498636373),(1025,1148557007965921332),(1026,2150098844208105591415719610859524),(1027,4021840609816753848364),(1028,1139533865390080096),(1029,9076838533990616522902),(1031,14363033768),(1033,15944260919304),(1035,38085074311364760614322205),(1038,1085493419378909320),(1045,508963938873499696),(1050,35737282281494),(1051,4464575992128224919558),(1052,1117012568181407864),(1053,1135033565236371561),(1054,1135039062928728169),(1055,9408852910117939150934),(1056,712789),(1057,1842018981268160520),(1058,38387564214342983402913814),(1059,62126769553425),(1060,117661972824128),(1061,127008962281605),(1062,1459221259950268437),(1063,127008962699430),(1065,292763116058705949),(1072,8523395679381877866535),(1078,1013430327178862752),(1080,139103456428220),(1082,29139205799955),(1083,1139542110049198132),(1084,572010485164728349),(1086,9335034403677772824780),(1087,4169459615997977272337),(1088,2292184663457042560691373179519020),(1089,2150173131189781296628164591108116),(1090,4026966036),(1092,69823657405496341939363893),(1094,1116972980930379896),(1096,9371981942711529709673),(1098,69826572197905),(1104,1008859098793910325),(1113,441403896880578610),(1121,11274985493),(1128,626470203840308021488094879796),(1129,9076838540038333137031),(1134,8412710711890688999622),(1135,981900731069595794),(1140,32038969451239472898433028),(1142,69219194500201977594020004),(1144,125909182669013),(1146,14462814842529937571886),(1153,508963937866588197),(1154,247613700556247612757293187076),(1155,1148524020670759074),(1156,69825297276990),(1157,123159664394325),(1158,5704745013),(1159,9408979007059281985743),(1160,46732801212438),(1161,30225580658762184805892100),(1162,5838733332),(1163,572024230469492798),(1164,468430992672440327),(1165,9408979023553030185167),(1166,1787965340110602244),(1167,572019281995767830),(1168,508960088569397265),(1169,4161183766),(1170,140204713017564),(1171,126455515504777),(1172,9408839395470833500310),(1174,1139548159443738676),(1175,118211795263540),(1176,626466879183592093268825456693),(1177,4362510365),(1178,1139534415481471191),(1179,135802303840308),(1180,138549270413376),(1181,106115691282594),(1182,495453140528439366),(1183,6632662411320140293001569326694466),(1184,132506654990512),(1185,140204712886460),(1186,9335169515514951745656),(1187,11275272294),(1188,262472306053458114634320543810),(1189,105565801275445),(1190,1139532216055480348),(1191,2292184664061653044444680373518352),(1192,631425893006363295082123821108),(1193,1008885487810912285),(1194,4464621033075656753200),(1195,9408979015304142626978),(1196,77078356138423477672886324),(1197,1040450275608510614),(1198,572017632124526614),(1199,2576128492272047065866241891893268),(1200,77078356093389130263969878),(1201,1139542661952872654),(1202,140204713017532),(1203,1013428127349784711),(1204,122060287959175),(1205,69827176415297),(1206,8486529217774857560160),(1207,135802303709236),(1208,117653516066869),(1209,3557064724),(1210,117660629778485),(1211,8265145765950108827744),(1212,2150190453584585937947240675246101),(1213,136905774579798),(1214,1139543212245614780),(1215,139104060145843),(1216,42374254151908691105825228902404653268),(1217,262470492037476332793191841836),(1218,9408979020804116955332),(1219,76473782543649770200277202),(1220,117110606028852),(1221,9335137974921444212788),(1222,968383332164452484),(1223,8449478073406662443060),(1224,35735470219272),(1225,131948576833616),(1227,116553870221365),(1228,954809304853487669),(1229,572019281996005438),(1230,118761014739080),(1231,136347495440417),(1232,1108004270019068039),(1233,2089209),(1234,968379483135443008),(1235,5131999341297973902823682334802054),(1236,69825498669118),(1237,9408979020803176939572),(1238,9335065933273479381197),(1239,382843355278901268),(1240,17114800344),(1241,1148557008301629628),(1242,16712081601),(1243,14362673237),(1244,8523287566048020906046),(1245,132506654990502),(1247,92364681248790),(1249,69823350849574),(1250,125909249728676),(1251,16712122581),(1252,38085074315868360040349718),(1253,103366039478324),(1254,756658069417082912),(1255,1148557009711120606),(1256,32039670540121858879045636),(1257,1035953269560516713),(1258,69823350931504),(1259,9298240007366002417800),(1261,4026966052),(1262,14362673273),(1263,92365486825505),(1264,5435913577717680563731221985837072),(1265,139103590695117),(1266,69823350833184),(1267,127002116628567),(1268,9335160511064274591891),(1269,57181517258799),(1270,4161183782),(1271,959359089606967361),(1272,124809201172684),(1273,69823350874150),(1274,54431530385428),(1275,77078245480487479987011759),(1276,9408947495605785428130),(1277,1148555360443678935),(1278,2040039),(1279,572010485164728385),(1280,1004422578101125288),(1281,132507124760749),(1282,4686022496006152257583),(1283,66527634841684),(1284,69825498636358),(1285,5132046384833039917103664709517364),(1286,9408979020804250681396),(1287,114905475416096),(1288,67626139820052),(1289,62128917282833),(1290,125909249073204),(1291,414377898519330836),(1292,10133700628),(1293,81919790981188),(1294,56631157776391),(1295,5704687652),(1296,382835106726879237),(1298,131948912222229),(1299,46732801359908),(1300,140200551743650),(1301,12885696545),(1302,279806487847978706796485459974),(1303,77078356138427325426712628),(1304,864796144500572213),(1305,5839142982),(1306,572019281593229374),(1307,436900846605959197),(1308,53332622934045),(1309,53332622876701),(1310,1139534415614607388),(1311,17593662578695),(1312,122602056810528),(1313,9335137994715808047252),(1314,9408965512754617868478),(1315,1148553160883396798),(1316,83023128199221),(1317,990910679572701236),(1318,972894630654926900),(1319,123709488226324),(1320,572024227046481959),(1321,69824558932006),(1322,508960089374457885),(1323,12818104342),(1324,116009483796532),(1325,3557081110),(1326,9224371956933029675155),(1327,116556286443604),(1329,131948576833584),(1331,69827176546369),(1333,1148544913740849359),(1336,9408979020804250976309),(1337,16711950551),(1338,999887088206897294),(1339,436899746758762513),(1340,1108009767241474203),(1341,311992929939422362203222278210),(1343,32039928803546090067722260),(1345,9408979020804250935458),(1346,1013430876867526816),(1347,139646432878613),(1348,222855202075917003446466691076),(1352,125909249327213),(1353,32038969482773466383122454),(1354,972895731307806868),(1356,132507124736176),(1358,436895898266763281),(1359,106115489874065),(1361,572024230469492830),(1362,76775866424604137023455430),(1364,127008694296791),(1366,1117016417612955768),(1368,495453140528439334),(1369,7896071221203576725568),(1370,572010484829118496),(1372,105014165512252),(1373,47830500802579),(1374,1013428677710028960),(1375,1139534415280054432),(1377,4169459613798752854093),(1378,62126769537041),(1381,14905446628856040898589),(1382,1139548160853319868),(1385,1108012517093875847),(1386,140203907473584),(1388,14905446626656480772125),(1390,98531513050719486512644174),(1392,132507124900016),(1395,9408852906269715513494),(1397,76473450434696951191093424),(1399,9408852906269715611798),(1400,4686017992406793510960),(1407,14228299911),(1408,15503482966),(1409,132506520928461),(1410,1148541614467588258),(1411,1139516821281816738),(1413,1144032512986611838),(1414,2040033),(1419,1135039062794510441),(1420,8855464092651978825812),(1422,8892344075504718643407),(1423,631425893449098665299034153170),(1424,1139543212379906212),(1426,118211795779732),(1427,6493974569610130817105),(1430,53332018757661),(1431,1148557009174143191),(1435,1148557009710989502),(1436,69826370871318),(1437,218257487486980),(1438,123314603042287727034376258),(1439,69826371133531),(1440,8275537589216073184804686313168962),(1442,1148553159608279203),(1444,968371786755506323),(1445,32946918338680239438708780),(1446,5838979091),(1447,507923),(1448,81919321194564),(1450,53332421550148),(1451,572010485097168925),(1452,572010485097603104),(1453,131957302001805),(1456,1139534415213011140),(1457,9408979015306290364578),(1458,436899197472735261),(1459,32038784983802034472189980),(1460,140204712845505),(1461,120960709206164),(1464,1148557009979285692),(1466,77078356169943726322843768),(1467,1139529467276443853),(1469,1117015317564457080),(1470,1823994134915096582),(1471,572019281996062790),(1473,8523227183),(1474,1144034165945630846),(1475,32989308690452),(1476,1067415241476603984),(1477,122105677222655502720434205),(1478,508960089911697440),(1479,62129588469840),(1480,4169450606599095320655),(1481,50583239294995),(1482,53881573187643),(1483,9408965508355497582782),(1484,1117010915222388856),(1485,69827176046639),(1488,33853944744784538091667500),(1490,18611342099260499994968268330653261830),(1491,127008492937429),(1492,544996034964398118),(1494,1108007568553975958),(1495,58830852235300),(1498,1139529467276435661),(1499,1004420927289540672),(1501,9076838540037124849815),(1502,544994935452770340),(1503,262473817100029646078455365636),(1504,3837386691975785865248),(1506,138553432137854),(1507,1148550411634475184),(1509,21441953300487),(1512,8523702366),(1513,69825297129531),(1514,1116958684795822165),(1515,1010193228122421062063626649629),(1516,1148550411634622679),(1517,1324114368627269641),(1518,1085476375001964680),(1519,572024229395554336),(1520,4501496501875354517541),(1521,140203236540623),(1523,127008023158934),(1526,972895727079120967),(1528,7181320242),(1529,572024229395554366),(1530,1139543212245663908),(1534,981902929958592674),(1535,1824004582758588422),(1536,1148550411634647206),(1537,981902380337037398),(1538,9408924972110560551062),(1539,9408947493957323702462),(1540,7969952820926124441736),(1541,572013234078015492),(1542,1139540462862303419),(1543,74961370777932934717407352),(1544,436891497200328721),(1546,131400163344478),(1547,1040450275608494216),(1548,1117025213370474616),(1549,138553499295951),(1552,1002768005627685544232784904196),(1555,292763115857379348),(1556,127002116546625),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1560,12913288357382778961998),(1561,1004420928631717972),(1562,1121517267924459668),(1564,7423673909982550660257605573017646),(1565,119860593524904),(1567,8523395679381877997718),(1571,1108004270019068111),(1572,136348636741648),(1573,15436906723),(1574,118761216065669),(1578,77078356133924276226678990),(1579,15053034108739421585474),(1582,1116972981131706488),(1583,1148557009375371469),(1584,14905478176593689182237),(1586,1144046262788169905),(1587,1085491219751534728),(1588,549493036985049138),(1589,46733808074805),(1590,18279035134983241956655650267629731884),(1591,1468220762757849127),(1592,56629211316271),(1594,2150190453584585924434242635448324),(1595,468430992672694351),(1596,7674638256168252850309),(1598,69826370871355),(1599,55531511914501),(1600,2040021),(1601,436900846606229533),(1605,1139548160853319900),(1606,14227628085),(1608,1080989266169765993),(1609,4169450606599229415441),(1610,2435145868011806728196),(1614,1080990365681393769),(1615,9335178527112722612397),(1616,262472608211103522349371146244),(1617,129757876101284),(1619,2292174755704676234238833056808989),(1622,4686017992406457950253),(1624,7305793433489248059424),(1625,7121298999747663904913),(1628,1139540463198052540),(1630,1085491220154343584),(1631,52232909922324),(1632,572010485164728352),(1633,1148557009375502556),(1634,5704802357),(1635,9335065929974743187652),(1636,990910679573217413),(1637,2040023),(1639,29139205857302),(1640,53329870954518),(1641,53330676203540),(1643,118761685901447),(1645,136347495702561),(1646,56080931921940),(1647,130857387614374),(1649,1139548160517439581),(1650,1416251146015577968656245512340924377781076034),(1651,1148550411030347951),(1652,69823350849558),(1655,1085491220154384599),(1657,69823350874134),(1658,1148555360108077278),(1660,130857387704535),(1661,127008962683044),(1662,1148541613930717359),(1663,1148550411231813822),(1665,69824827367477),(1666,1148557009710866625),(1667,1139531116745236676),(1668,77078356160951372085706926),(1670,1031443076219551892),(1672,1315079681447600149),(1676,9408852908468806017232),(1677,1135039063399170237),(1678,129757741752484),(1683,69823350931488),(1684,53332152655892),(1690,139102651064525),(1691,62128917299217),(1693,125359158239381),(1694,1031443076219043987),(1699,132505044123823),(1701,9335137994714264338594),(1704,103908211408928),(1706,123314344747336099095494722),(1708,454892702778163205),(1709,3689713644246086500356),(1712,30830043577577798159613956),(1718,53330676531260),(1722,32038895677780574146494492),(1724,17114800353),(1726,35736074240020),(1730,4169459613796068098093),(1731,1148557008301646014),(1735,9372031486712457068718),(1736,1148557009912471759),(1737,1148557009375518910),(1738,1139543211977056432),(1739,1139534415213011092),(1740,4169459613797410512944),(1744,4094124070),(1745,5838635016),(1746,508966138500735024),(1748,1085491220154384597),(1751,1148538315932745878),(1755,53332421533776),(1756,508963937866604583),(1760,14757823148216879308818),(1762,18777455061154226417482989511427604516),(1764,69826370846742),(1769,7896165820435117408342),(1770,262463237744553761983627837444),(1772,1319590975911280644),(1773,47832312840221),(1774,572017631654699070),(1776,139104396099789),(1780,1139543212245516464),(1782,9335115473968623616188),(1785,14227513365),(1786,116552259510322),(1787,53332152852509),(1793,5838979125),(1795,138553096519884),(1801,572019281391763503),(1804,46732801130504),(1805,107761266991175),(1807,463924093772226582),(1808,1139543212245418148),(1811,8449599694789077630998),(1813,4169459613797343174701),(1814,6308945958),(1818,53330676531248),(1820,69825498636353),(1824,69825297104934),(1825,15089914069593136472110),(1831,311994441502579288907440308268),(1837,1085469776657326242),(1838,1819512527936544812),(1844,88514981232656),(1846,139646433140757),(1852,436900846203306001),(1853,123151745458197),(1854,92365487054933),(1857,14905446628856040955950),(1863,123151745294369),(1866,62126769430560),(1868,8523726907),(1870,2150098845719558045365482201071620),(1876,53332152950804),(1878,4685981960860726591535),(1879,1842018981268070406),(1880,572024230469156911),(1883,1315106072478261252),(1884,88255274419400942188396548),(1885,76171182104325591295041700),(1886,495453140528414767),(1887,382851049645481989),(1888,508963939410526255),(1889,30830043577577798159638532),(1892,1148557008704381135),(1893,132506520756388),(1894,1008928926910283980),(1896,1139543212245672124),(1899,4685981960860726730799),(1900,8486475169086804394118),(1903,135805055565988),(1904,126455716831366),(1905,11207589910),(1906,797199263834374224),(1916,140203236384913),(1917,1139543212245614756),(1920,32038895677780574146437148),(1921,32038895686789422668619804),(1922,130857387548838),(1927,29139205857288),(1928,8855464099249048592480),(1929,1139548159442853941),(1931,9408979014204631015586),(1934,1148557009710866622),(1937,126450683093025),(1938,436884901539848214),(1945,3136252770842604445716),(1950,10939441173),(1960,3006759),(1961,139103322153167),(1963,1837514832556367876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c3460d85c70c59 0x3b641bf83870812 0xd6c004803713fa 0x2074279400986a6) (w 0xa1432a807b1606 0x37c2b88d0d1486 0x261a98009001a 0x1954229844301fd)) (q (w 0xd4c004847108f2 0x64215836e8013 0x11c421c8350806f 0xed41dd833d0726) (w 0x2452682bf0676 0x10cc390404186a6 0x19542cc4037806e 0xdc020419f942a))) (q (q (w 0xde004819f06a6 0x23c41de841300cd 0x157439084c1099a 0x67c1e08649058a) (w 0x11c425f8a4d057e 0xdc22883530012 0x1d4431581ca8083 0x1c84032806d0082)) (q (w 0x293415f819f0782 0x1061a98009006e 0x17c09081550295 0x1041cc807100c2) (w 0x130425f8d0d01b2 0xdc1e0845108e2 0x2452682bf033e 0xcb4515404186a6)))) (q (q (q (w 0x18ac411854302aa 0x27142b981990526 0x133439084130082 0x11441e08d0d08e2) (w 0x29340cf803711e2 0x261a982bf0012 0x2424d84db1061 0x1062738350806f)) (q (w 0xd8401d81650f4d 0x15cc0c2810680bf 0xd4c2e38e210ea2 0x4c467381ee80c3) (w 0x24043418a290996 0x18445c8e0709fe 0x150c2a084cd09ee 0x10ac2198413057e))) (q (q (w 0x17c1a980370b96 0x196004849b087a 0x19e229845111bd 0x194036c7b11191) (w 0x126c219842b00ce 0x1b2032c009094a 0x4c600484a50936 0x22e20a5c27f0cb5)) (q (w 0x67e2e380090936 0x28244ae858711c5 0x13fc08689e71c5a 0x67e09885c7033e) (w 0x38b450485131815 0x1a9a0e0c4ff021a 0x3ac0e041ff8a92 0x25cc14581ff0417))))) (q (q (q (q (w 0x2424d875104e6 0x15ec0c2813100ca 0x20620cfc353033e 0x67c41080c91c72) (w 0x4c609880090936 0x1020cfc03b1061 0x2614661862d081a 0x12941a985c718be)) (q (w 0x192460340418012 0x8ce2fe852d03ff 0x126c45d80411171 0x19609880650012) (w 0xdc2e582bf1451 0x27c2119c23306a6 0x192476582330266 0xd4c01b85cb1452))) (q (q (w 0x48c4714233857e 0x6142ae897301ce 0xdc22d82330332 0x4c448080650076) (w 0x23d2119c0650076 0x31d40d582d104d6 0x69460088ef11c6 0x296c145821d055e)) (q (w 0x25cc06e80eb1c06 0x1140c2803b000a 0x664139845b0262 0x4341198037138a) (w 0x177c2e4403780ca 0xf2c5d2854080cb 0x56c5ab8121156a 0x263a098c4ff0b36)))) (q (q (q (w 0x9ae417823380f6 0x23fa142c0fb0531 0x66441742939982 0xcb630082ea8533) (w 0x23f42e38751105d 0x24254803706a6 0x1040ad829286a3 0x231c4a2842b0fae)) (q (w 0x12a401b88b7094a 0x23f426680090936 0x10600484a9006e 0x23f42e381070ae5) (w 0x24254803706a6 0x1060c2804106a2 0x24254803701ad 0x2192004c3530082))) (q (q (w 0x9ac4464037933e 0x114c22182bf01fe 0xd4c23884790caa 0x10601b88c7094a) (w 0x98c686803f0c45 0x31e4023803d0162 0x5541a9800d00fa 0x129401b831308b2)) (q (w 0x25400488f107fe 0x1ecc46380410f02 0x34f201bc7d702ae 0x22c03c84b514ea) (w 0x1e045568095006e 0x55c3d9804109d2 0x129447883ff0fae 0xde0aa8009118e)))))) (q (q (q (q (q (w 0xda01ec0790499 0x1c4787803799b6 0x6f42fc403f8fae 0x1fc0cc824918ba) (w 0x2447b882f1892 0x10601f8865006e 0x66444680fb0339 0x104064823300fe)) (q (w 0xfe1a982bf007e 0x12d2020c0db087d 0x243fb892f01f6 0x1e63048478808f) (w 0x389c234829914b1 0x1b2c45b8037021a 0x22dc01b835300f2 0xf944eb40798d96))) (q (q (w 0x1e441787510dc6 0x1e601f800906a6 0x1f5a03ec36b0731 0xde01b80791bb6) (w 0x1b2c24d807d1289 0xfe47e803f06a6 0x1f627f85e112b9 0xde01f8037116d)) (q (w 0x277201fc4af0405 0x148c500408b818e 0x208c4148484812b 0x1ef406488190116) (w 0x20c40f583b91066 0x27ba045c19f1042 0x22c5b5809512d2 0x32424d8b771032)))) (q (q (q (w 0x67c410844f1062 0x2561ff854a8117 0x12a40458673105d 0x24b2045c08b105e) (w 0x2c6045881f1e26 0x2c2064c93f06cd 0x1a8a058caa30cea 0x35e2f08695026e)) (q (w 0x20ba083c2cb170d 0x35c40c419d9996 0x1ef2058c8310162 0x22c40f819f9906) (w 0x7ae045880e837b 0x6f4411851919dd 0x8ce058882d03d6 0x8cc126c5b71031))) (q (q (w 0x22c40f80b1105a 0x17640de88188163 0x199411a41bd8162 0x8ce04587df0ffa) (w 0x20cc0de88231062 0xbec70940b18162 0x8d60f989da837b 0x27c69b8e6902a1)) (q (w 0x39044b382f11046 0x6940db8bbb075a 0x213c1b8820d081e 0x1ff44f186670fba) (w 0xc4c2ae881b1052 0x22c40f85b7105a 0x9ae41885d90d2a 0x22c40f819f1045))))) (q (q (q (q (w 0x2c4413826b1032 0xffc46981b6833f 0x1574554849f0716 0x67c0dbc3710cce) (w 0x2c6058882703d6 0x67e04587ff103d 0x26ba0dbc1b71046 0x15cc2ba8341030a)) (q (w 0x36e42c841eb81de 0xc6a135c5e1140a 0x25f4418416982d2 0x1cbc63785908527) (w 0xfc437e869f0156 0x187c76b8607062a 0x31f434985b915e2 0x1784164847b1052))) (q (q (w 0x1cbc56e4299905a 0x1b4c34f86fd0c72 0x161402c8a5a862b 0x1c6456e836705b2) (w 0xabc37e81db0e5e 0x8542c84059862a 0xa8c4df41db9736 0x1bf4385824b0152)) (q (w 0xc5402c82af0b1e 0x187c0fa83f103b6 0x207c23d882915e2 0x1a4a02cc5e10116) (w 0x20b414c80590b72 0x209c05882c90526 0x1eea02cc831036e 0x1c1c403872f18ae)))) (q (q (q (w 0x102c54242938dfa 0x104c21088230533 0x1c2c578861f0496 0x206c74c86fd0526) (w 0x11ec045881f0bc2 0x20a418a81371052 0xa4e2f0869508f6 0xfc430f8e99100d)) (q (w 0xa4e2f08293073e 0xb661f88e2b1055 0x18fc22f884d08c1 0x14c46178ce50e4e) (w 0x112c14c43518bc2 0x104c1a88823150a 0x20a42df81f712aa 0x178416c847b1036))) (q (q (w 0xd420fbc08b103e 0x104c14c88230836 0xb640fb861f0c0e 0x207c23d881b1052) (w 0x1a7a0fbc5e10116 0xf345a584b905fe 0x9ac0ed83f115e2 0x206c2f081f70526)) (q (w 0x14d409b831a83b7 0x20b41db88190d2a 0x7de73e8542826f 0x33bc411813713be) (w 0x76c41683b71032 0x2c427b856100b2 0x22c40f81b7104e 0xc7c032869e80b3))))))) (q (q (q (q (q (q (w 0x141417c881880cb 0x314032413780b2 0x171c20981370636 0x33bc41189df1062) (w 0x141440c80b109ee 0x7dc0db8059193a 0x2064677882313be 0x207c02c8c9d0a0a)) (q (w 0x6dc05884f70116 0x78c5fe4059833a 0x15dc01c8399073a 0x1f7c1ab84550caa) (w 0xe44b4833c8073 0x2c427b87df08ae 0x208c4618cd28073 0x40c40c88310466))) (q (q (w 0x1764494808b103e 0x20cc05884f70072 0x1354097403980b2 0x22c40f87bd139a) (w 0x176440c816700cb 0xe424f882300b2 0x22c40f89b70162 0xbfc0d389ec8073)) (q (w 0x27b402b892280b3 0x31617c809a8163 0x4be23383c914fd 0x186a09bca1b0535) (w 0x6762f0863b0fde 0x69e0458841103d 0x2084189840b0e81 0x13b42728c3b034e)))) (q (q (q (w 0x20c401c819f1046 0x139424a8c3a836f 0x35f4418810309da 0x1ef446181b71032) (w 0x2084045881f0072 0xe60cf8823034e 0xecc01c808b079d 0x167c4a3419f86d6)) (q (w 0x20b401c88251922 0x28607b80a0836f 0x26b205fc1fd017d 0x20c449a8c3b0a32) (w 0x56408d8103092a 0x1ef4045881f1186 0x10e40d38821093e 0x320a07bc3b71032))) (q (q (w 0x584045881f00ca 0x3dc41180658f7a 0x3de045881f049a 0x2dfc2f083f5078d) (w 0x156406b8cad0b6a 0x69c01c88251052 0x20bc07b81b7105a 0x256c41340d784c2)) (q (w 0x118406b81030882 0x207c46181591afa 0x208c24f87bd0116 0x6de0d3882100ca) (w 0x69c4108403033d 0xffc0f8854a833f 0x20c4597879d033e 0x20b40db88330a2e))))) (q (q (q (q (w 0x20840328823093e 0x2520cfc0f7034e 0x25624f85170f3a 0x2aa40ae80d7104d) (w 0x20cc21d83ff0f36 0x13343de8831012a 0x3dc0328823033e 0x35f20aec1a71042)) (q (w 0xdc424781031186 0x15340aa80d7104e 0x20c404a8833093e 0x13343de808b103e) (w 0x3dc0328823033e 0x14640ae81a71042 0x19441181a71042 0x35e27281f080cb))) (q (q (w 0x24d40aec3ff0c19 0x230c11b8823093e 0x3dc03288191062 0x20943de81a71042) (w 0x20a4045881f0072 0x1d0455f8b848073 0x23fa032c49f126a 0xc240ae408b961a)) (q (w 0x22a07bc49f126a 0x22ec02188a90076 0x101c19e408b81ee 0x1f1406f864b08a6) (w 0x33f441c8bb50afe 0x200c1998b070f3a 0x203427589b3094a 0x37e6bc867d09c2)))) (q (q (q (w 0x57622d80430685 0x13ac4d984c91005 0x37cc442419f8686 0x69e4a188030592) (w 0x296c442821d102d 0x28f412f8df31246 0x57401d810d140e 0x3dc04580df033e)) (q (w 0x37c0cf803b034e 0xd0a06fc0f70116 0x37e07b80df02f2 0x3dc06f8b0d09c1) (w 0x2b84206801881bf 0x234413283391b52 0xd341a980390fd6 0x24b41b4867f05c6))) (q (q (w 0x13ac18985471496 0x37a07bc0df094a 0x23c4498415d9ea6 0x5c42aa419f894a) (w 0x129427581e907fe 0x13ac0ae819f0e8a 0xe206fc0f701be 0x2c40f640f784a2)) (q (w 0x67e0588d6082bb 0x19f4684894b0d1d 0x16ec3608f56834f 0x6de2b7856d0052) (w 0x27b20edc66513f1 0xe20f1c2ff14a2 0x4243594195832a 0x13c36341e9820a)))))) (q (q (q (q (q (w 0x1bc40f48a5b1c32 0x1f620f8ceb70dce 0x10c45d40c18182 0x108453b41f79152) (w 0x6d61b881b48467 0x1e9a0f8c27303e1 0x3542126c7a50086 0x7ba128c2f902ce)) (q (w 0x173c72d8c031a8e 0x1a4c33f86810b9a 0x97e01c87f50d1e 0x23c0848501177d) (w 0xa4406c853d18fe 0x22c4343866d12de 0x22ac640889702ce 0xb2412f84cd161a))) (q (q (w 0x1f945818c02811f 0x22b4566864f0cfe 0x23e01c82c9011e 0x22ac33680c512f5) (w 0x23e0478b0d0f92 0x97e1d983bd09e1 0x185404781a310ad 0x2c3412888aa811f)) (q (w 0x24da0d1c9a31176 0x215a128c5390332 0x19b412885470346 0x25d2047c039011e) (w 0x300a047c08f040e 0x68e52286b10a5a 0x13ac62f883f1b51 0x215c17c8d50840f)))) (q (q (q (w 0x1e8435d425181be 0x19fc1a08c030d86 0x1a3c1b485b90c8e 0x5541288cb910e2) (w 0x22b40ba84a50be2 0x5d610388bb09d6 0x13ac0ba80610071 0x5d60ac87c880c3)) (q (w 0x3a441083e71415 0x151426682c90fea 0x81e27588970f92 0x1f9472d8d951805) (w 0x322c33f86811042 0xe2103c7f5040e 0x25f456685450fca 0x65c01c4207840e))) (q (q (w 0x9463148034832f 0xa5a0e6c1cd0071 0x64401c42618a8e 0x6ce0d980388323) (w 0x151c40183e512c9 0x6660cc803884d7 0x682148c657052d 0x9f4163429389ee)) (q (w 0x70e0e180388533 0x23520d8c1b10071 0x168c0b942c7806e 0x7260e4803885c7) (w 0x149c535864f19e9 0xd6e15786d286a3 0x27ea1b0c52912ed 0x2ff21b3c67d0cca))))) (q (q (q (q (w 0xdcc2278d35134e 0x41408486c486d3 0x3ac21b7c11b0242 0xf3427c437f85fe) (w 0x18dc12a8612870f 0x85c40243b78c5a 0xc84026831b04d2 0x39c16981210236)) (q (w 0x1f646be886684d3 0xf1e0b38e8e877b 0xf2e3d388410f49 0x1ea21e7c8410f91) (w 0x19f45b843e582ce 0x1484293820287f3 0x3cf42ce8abe880f 0x102e69a83b50f06))) (q (q (w 0xecc4d68517076d 0xf8c21c849f0f16 0x12d458080c706ba 0xd7601c833908f6) (w 0xce41ae81df0f15 0xec586880c86bb 0xce41ae87911022 0xecc42087828767)) (q (w 0x7a1aec35d0f22 0xd743ca8341165a 0x9a400f43b38f06 0x12d413287e702ce) (w 0xd743ca832f0ed2 0x79425a8d8f0672 0x12b40c586c30b72 0x1df41a083390f26)))) (q (q (q (w 0x13ec5e986bc83cb 0xede2e18ba10ee6 0xedc1e683d70a85 0x1fac0b385b51782) (w 0x12b40fd803903ca 0xa943c985590d86 0x1df41a0832f0ed2 0x1e441d981810f1a)) (q (w 0xce4408835d0f2a 0x182a0c0c3391602 0xce440881811602 0x79658089d28303) (w 0x60440686af0765 0x1e2a0c0c3390f22 0xede0c083b30076 0x20341d987fb1029))) (q (q (w 0x1f9a1ebc339076e 0x1e54152822f1c72 0xedc406818106ba 0xeca0c0c3d70672) (w 0x60619c8181057e 0x1c8c157807511d1 0x99c1908e350f32 0x48403881c70476)) (q (w 0xcbc3b484b50236 0x2c943f841c782ce 0x71a157c0d91e7a 0x71e2ac81670b6a) (w 0x1c41b5840b0789 0x10e463389350726 0xabc0e38795093e 0x332c3c9888d03ca)))))))) (q (q (q (q (q (q (q (w 0x5fc0be84b51602 0x11ec0c081830efa 0x5f601c87e70f16 0x317c5a28d910789) (w 0x2c343ca417f8cba 0x1fc40bf878d1c72 0x1e443268043101a 0x1e2c25a87e702fa)) (q (w 0x2c920bec0390f1e 0xe20bfc18101fe 0x5f425a817f1316 0x5fe3c5803b0f22) (w 0xa940bf822f1071 0x5f41da83c10776 0xec640883882ff 0x5f41da83c10776))) (q (q (w 0x290424741838f16 0x364266826d0206 0x59c19d8a9508e2 0x2d843ca817d067a) (w 0x1e2c0c0817f0f12 0x1e4424d81830f22 0x27c00f417f8306 0xcbc3b486330f2a)) (q (w 0x1e2c0bf887d0f06 0x5f41e083b50776 0x5fe4208410803f 0xffa0c0c841140d) (w 0x6c0be41838872 0x4b6140812c8037 0xe020bec517107d 0x14641b041c78d76)))) (q (q (q (w 0x9b60b183e483cb 0x48a0efc1df1a95 0x199417241239082 0x34e2d780d28503) (w 0x246a152c4a51579 0x127c0f042af8cc6 0xb960048a2e83c3 0x5e2190c67d0db9)) (q (w 0x16ac727432f8076 0x51665e81448673 0x32a1aec0c715d5 0x12dc24940cb819a) (w 0xafe15f8476819b 0x1bfa04bc335012d 0xcc403743618662 0x9461bd825080df))) (q (q (w 0x2882196c6890659 0x156402840ed81da 0x77619a81dc80a3 0xe212dc25b0071) (w 0x64c01c425d84ba 0x98e13180388327 0xe2132c2650071 0x95401c426784ce)) (q (w 0x94e129803884ab 0xe2040c0810071 0x6bc01c407b80f6 0x66e0cd8038835f) (w 0xe203fc07f0071 0x72c01c41c5838a 0x72e07482368073 0xc6a11bc10510e9))))) (q (q (q (q (w 0xe4a123c31f048e 0x15da198c49f0306 0x2045ee43358332 0xe061108ebc86f7) (w 0x17dc2f9833b0b25 0x198c3c6833f096a 0x9c147433b8f1a 0x241208ec0eb023a)) (q (w 0xf441a5433f8c86 0x10e4214434b88c6 0x9b613681208767 0x9a21dac0e91025) (w 0x56407382d307b6 0x1f5c4cf8cce84d3 0xc3c30286ac876f 0x2ffc5c986be8777))) (q (q (w 0x125c1c184908783 0xd3c3248b7b0707 0xd5c5cc857b0aea 0x3bc1f3434f8af6) (w 0x30bc2f786a4878b 0x1ae459683d50eea 0xf4635f8ad905fe 0x4ac1d483a30ee9)) (q (w 0x1b7c07783d10282 0x2cec0778a11059e 0x3c21e8c1050212 0xf441e243d584e6) (w 0x3a41ea811b02b6 0x9540f743c582b6 0xec0e3425584ba 0x63a0e3c47b0ea6)))) (q (q (q (w 0xfac24743d1805e 0xf5608184f70c72 0x100c4698c4d003d 0x199c3ee855d041a) (w 0x243c3c243d786e2 0x113c16488c91286 0xdd40d9859687b7 0x39c1ed888487cb)) (q (w 0x2fb405543db8f96 0x3b840e443e79336 0x9740e643eb839a 0x100e420889887ff) (w 0x25ca205c47b00d9 0x23d2018c0330062 0x8c40e244118dfa 0x10ce27f8a1c8857))) (q (q (w 0x25b42d180091189 0x9941c8443d917e 0xbac1ee89f6887f 0x19f42e683f90d16) (w 0x216449987ca8887 0x4400b801a8897 0x7bc0c881cc8023 0x20ea00bc1af00c6)) (q (w 0x1d840ef401b8012 0x18ca031c2590b8e 0x2c7212cc4ed09ca 0x37c42a44518a2a) (w 0x11667688bf488a7 0x17dc5e38a030451 0x10c412d83248453 0x1ab4342860503de)))))) (q (q (q (q (q (w 0x5c0e2445f8d56 0x64009801e802f 0x21b428e8013803a 0x153c27181828033) (w 0x4a00ec4a50aa6 0xa9400e851b0a22 0x17540ca857488d3 0x11e6559885488ef)) (q (w 0x24f2248c1050d71 0x12cc459449387ea 0x1f4c610830c8953 0xa6a186c2f31cba) (w 0x2ae431744b38cb2 0x4a25fc2111b0e 0x2322260ccff0266 0x4458244c396d2))) (q (q (w 0x132e45088588993 0xeac2d58add11b5 0x1cd4350831f1cba 0x1b0435f81290476) (w 0x13408286e7039a 0x309c0f4818500e2 0x8ac50f81210236 0x9cc23d816701de)) (q (w 0x236c72e44db800a 0x4a411d85a1063e 0x1c437386bf039a 0x7a40c28109020a) (w 0x287c4888c270242 0x136c0b380ef0456 0x63a094c00504e6 0x1b9c6aa83fb0926)))) (q (q (q (w 0x7a43608a131a6e 0x8ac026810506de 0x3bc00281210236 0x124e4868a1f03f2) (w 0x217c26dc09f0f81 0x4a6002812909cb 0x13b600285dd0235 0xc72094c1290995)) (q (w 0x25432f84cd01de 0xe84108c6650422 0x132e03b8258863b 0xc7428b8cef0742) (w 0x844433431d8252 0x33bc26588668423 0x4a428b831d0422 0x8464cc88548253))) (q (q (w 0x26c07081f30619 0xbc3e3816110a6 0x227c108888513b6 0x227444c885510d6) (w 0x5643e3409b8252 0x127c25f88a681c3 0x7ce09488550136 0xb4c4538a3d0129)) (q (w 0x26c094885503e6 0x346426588a6812b 0x26c24f80950872 0x210445a40958252) (w 0x26c2d185948137 0x1b436483ce8137 0x2434169853a8253 0x254424809503e7))))) (q (q (q (q (w 0x84612186c4812b 0x254169c99710a9 0xc360c883fe812b 0x2ffc1f48b950e09) (w 0xd1c2de836f13a2 0x156400284ad177a 0xdba18ec0511d2a 0xf3e0028121004e)) (q (w 0xffe01489f51781 0x263225fc3410669 0x174c24b85c114ba 0x133423186930882) (w 0x29fc08180210052 0x14090811b06de 0x4541c144cb896e 0x9fc19a8a15003e))) (q (q (w 0x132a279c6570cb2 0x364090836f07fe 0x13cc0cc80050536 0x2e5c43b81c287ff) (w 0xffc175830f04a6 0x1f343cb81990102 0xf1c5c6852b013e 0x185425b80050cca)) (q (w 0x34421ffc67d02f6 0x2ffc37683e90e46 0x2f04028831d079e 0xffc2ac83c7171a) (w 0x25433e817b000a 0x320c16e8d6c863b 0x1d9408d850d0546 0x1cd439887151d5e)))) (q (q (q (w 0x2b740b381ab0e5e 0xebc2d585ad0b16 0x5cc1d581d903a6 0xbcc18c41ab800a) (w 0x1f620eccac5108e 0x6ac18e82dd813e 0x6ae00280950d2a 0x188420f81fd100d)) (q (w 0xbcc5cb85df12aa 0x211c1248e9505e2 0xff20fec163158a 0x14241af85e318ee) (w 0x111426c84970e72 0x118c23384410c7e 0x40c0848029011a 0x46c1b786d50ece))) (q (q (w 0x39ec74a8b8b0242 0x1a540fe83c70f96 0x19f4002866502e6 0x236460852b1192) (w 0x28b438080750921 0x14439182cd076a 0x140b18ac503b2 0x12b20ecc5591d82)) (q (w 0x4841b783cf0052 0x7641e380051cf6 0x2540d588c1011a 0x6ae04f87ce811b) (w 0x23445f81d991b6 0x239c158408d800a 0xac600289ab03fb 0xac418cc8ef05b9))))))) (q (q (q (q (q (q (w 0x2322158c011000a 0xac43fc88c51356 0x1a4a046c095011a 0x133c53d83fb1712) (w 0x136c42c42b1899a 0x14046831d90be 0xebe04f87c8811b 0x124643783ff9162)) (q (w 0x5cc45584ad82e6 0x195c09b408d811a 0x4de2bd85750682 0x2bbc35f84411d7d) (w 0x2e2c0818109020a 0x3a474a83bd0242 0x23bc00287d902b2 0x23430a8551093e))) (q (q (w 0x23430a855110ce 0x2544d585508997 0x110457744cf8022 0x3a41de84610206) (w 0x23e467784cd0fb2 0x145c24f84cb099e 0x13340bb43bd811a 0x1d401483cb08ce)) (q (w 0x2e2c08481050d7e 0x3a546be81210a3e 0x22c429d815901d2 0x15120bbc17310de) (w 0x163428f89590a16 0x11e40bb88b5053e 0x5cc04683bd057a 0x27c088408d812a)))) (q (q (q (w 0x22fc46d887b02ef 0xaf604686150b46 0x320c2a183f1025d 0x59c0888a2509aa) (w 0x44609e88c511ce 0x4f600283191191 0x23415e81111356 0x1fa2088c0950022)) (q (w 0x174427a84c10292 0x33bc0f081db04ba 0x1994008808d107a 0x444267849f0a2e) (w 0x1aec2d188b48223 0x26c04641498086 0x1684456409b8222 0x4402186bb05ca))) (q (q (w 0x23404a809b053e 0x155c548408d8222 0x10542f18bc10c3e 0x50c12280848137) (w 0x58452a81b9027e 0x2bfc2598496810b 0x502088c373022a 0x8e090836f0046)) (q (w 0x39414d827118e9 0xb3401180d901b6 0x1b4404282c905aa 0x12ec0b08e951716) (w 0x26c65384d10a7a 0x227c0cc8a5502f6 0x58445185a310d6 0x4841e783588047))))) (q (q (q (q (w 0x1ca40bd805116fa 0x8c44d85b51716 0x21ac44f80950cfa 0x58444e88a30b46) (w 0x23442a88990f8e 0x229a011c08d114e 0x8e0468023099e 0x25401189ab114d)) (q (w 0x2d92011c08d0fe2 0xbdc549409582c2 0x4342d88a2d039e 0x90a04dc1590b46) (w 0x91c3628e5d1596 0x3945be8835023e 0x1f1c0ac8d7d01b6 0x227c42a810d06c6))) (q (q (w 0x2274011889710d6 0xfe40094023811a 0x23625b855f0502 0x18fc0c789191bb1) (w 0x119c2308b930062 0xb240fc808d0182 0x168c139888512e6 0x15840028023013a)) (q (w 0x39600281d901de 0x2214164808d1191 0x23601180ef01ca 0x8ac1b784211325) (w 0x1f62072c0ef0926 0x274072815b16d2 0x7643a180050046 0x8c04684c3000a)))) (q (q (q (w 0x3960b983fe811b 0x20f209fc08d0959 0x4fe046813f0292 0x50e45f82e31155) (w 0x8c04e808d027e 0x194450c8aee811b 0x7840aa80ef1302 0x19942a88517093e)) (q (w 0x8c04688410686 0x4fe4208342811b 0x52613180810399 0x9ac401828109e1) (w 0x8c046813d02e7 0x5de46d8176811b 0x23601184c90119 0x1407285a302ed))) (q (q (w 0x8c04e808d0286 0x236011808d027e 0x48a072c453114d 0x2da444b810d19a2) (w 0x22740118899114e 0xc4c072808d0247 0x229a0a1c023011a 0x8c0a1808d02e6)) (q (w 0x2954012804082e7 0xd8c3e3815b1a52 0x22640b98897021a 0x27444e886b113e) (w 0x39404680230286 0x10604680230626 0x2ba046c15b14a9 0x174400941439082)))))) (q (q (q (q (q (w 0x2b5418581db0266 0x8c02082650cca 0x8c18981430022 0x48c099c0410c2a) (w 0x4cc011831301ca 0x4ce29280128247 0xbbc2ff8ce71532 0x50e2a38ad50862)) (q (w 0x1040918265087e 0x150a011c0110046 0x1065c685410562 0x27a419d819b1095) (w 0x11dc00981ef08aa 0x6c40d9855d13c6 0x9c0904123909e 0x23244b981f102ce))) (q (q (w 0x2f8c09180ef000a 0x15f434a85610aba 0x20413641738cc6 0x298c380417780e2) (w 0x27b417b831709da 0x7240e681a50476 0x25cc0fc818502ee 0x73e07783d3121a)) (q (w 0x27b42d288e71cb9 0x3b40d286bf03e2 0x4840e481050212 0x5dc0fc81850236) (w 0x3c44486897302ce 0x140b980ef039e 0x48c43341738afa 0x198c34a855d17c6)))) (q (q (q (w 0x30fc03f89a482ef 0xb6a0e7c3710392 0x296c6d08b3b0e2e 0x216c6ac81cf034a) (w 0x7e40c28bb702ee 0x9cc4868973013e 0x3bc42f88510d2a 0x8c008817310b2)) (q (w 0x1c02094c12902e7 0x4a4424417789da 0x1a419e412982e6 0x6d457384df08ae) (w 0x1a624f8aa906e2 0x4a4008802303e6 0x4409480691092 0x40c60241298046))) (q (q (w 0x1a541b38a5b178a 0x4a42fb8cdf034a 0xdb409941738046 0xa7c4e78de114e2) (w 0x4a401185f70cc6 0x28a4354412982e6 0x198c21c82291406 0x148427841338bee)) (q (w 0x255c190833307f2 0x4a40b9c13d0022 0x368416d41b58046 0x2cec61f8717034a) (w 0x2f1415381f90206 0x27c4868a270142 0x2da413988ef11ae 0x141898695036a))))) (q (q (q (q (w 0x130c011812906e2 0x98c3d341b58252 0x22c404f8302839f 0xa7c45581d990de) (w 0x6d60da81e19082 0x17dc29f83510025 0x1a6008806883e7 0x8c09481b5027e)) (q (w 0x15745f18122827f 0x4a091c6630d2a 0x1de03b84430a7e 0x14467809f0f99) (w 0x8a65ed8da0836b 0x1e5c22e80811961 0xd041a3809f06de 0x8a44c14243800a))) (q (q (w 0x1bec42183e9017e 0x10420a8b3d0e72 0x2d5429583bb05d6 0x59c74a8b8d0486) (w 0x1423d857d0d2a 0x19f40bd81b506e2 0x4fc00880230246 0xd0404083968083)) (q (w 0x264c21287ad0826 0xdc40bd81b50082 0x4401181230cfa 0x1042d281b48083) (w 0x10600880230246 0x210c72e80a7063d 0x1420b83b10e72 0x7f2053c41d02ce)))) (q (q (q (w 0x1427280050082 0x6cc22b86cc8083 0x41461f84970d7e 0x2e2c08d81030212) (w 0xf1c3e58e7b1d2a 0x230442c88c50a56 0x1433180110082 0x10609e802306e2)) (q (w 0x30140ff810314ad 0x337c5ec81a50a56 0x10601180410bee 0x10442081d9053d) (w 0x8a020c04100da 0x36ba036c04102e6 0x4c06c81551432 0x151c128868d055e))) (q (q (w 0x1b409e867d04d6 0x8c1b8813f0cc6 0x17dc54c81f280db 0x8c020806d04ca) (w 0x1a4011404183c2 0x444b0406d8082 0xa7c02088410046 0x1b6169804180da)) (q (w 0x329c20a84fd0a81 0x2560b0809514aa 0x2fe435889f0f8e 0x1044538b6900d9) (w 0x225c3a988a680db 0x1b6020802300da 0x188430f823b164d 0x29ec1f0803e827f))))))))) (q (q (q (q (q (q (q (q (w 0x14f42098415072e 0x21201fc4cd0a86 0x187c2988b3d0976 0x1ab438385df17ae) (w 0x35b412282f105e6 0x2160b38e950372 0xe5c25783e30025 0x30c20b0c413167a)) (q (w 0x5842a1861f07f6 0xb54166870717ae 0xfc34985b9010a 0x29545c586d10ece) (w 0x3be404082eb0f8e 0x5ec61987a50776 0xdc40918b191d2a 0x8c00886950cfa))) (q (q (w 0x228c036886b113e 0x10444c816708f6 0x117a01fc041114e 0xfc42a8c330616) (w 0x8c33180110d2a 0x2fa01fc04100da 0x226401f88970082 0x2cda01fc0411146)) (q (w 0x9ac401830b1d9a 0x8c331803f10aa 0x8e201fc04100da 0x6c4187809304a6) (w 0xfc45340858c0a 0x35c5b1403f8082 0x228c01180111d92 0x1044538041007e)))) (q (q (q (w 0xfe020803f01ca 0x1b401f8a0d114d 0x8e02080110046 0x278a01fc2b51101) (w 0x369421140418aba 0x12d44c6846480db 0x9ec2238644817f 0x5ce20d85c482c3)) (q (w 0x41466941d98c42 0x78600286bf17fe 0x34d420383690919 0x126c25b844f0cca) (w 0x12d403d839483e7 0x11c452681a9131a 0x126c25b844f125e 0x4a0d4c203069a))) (q (q (w 0x34414141fd89ce 0xc14204865b092e 0x157c59b89cf1896 0x4422786650cfa) (w 0x7fe66887d881a3 0x126c1ed802303e6 0x31c3328bad0206 0x312c0a542298046)) (q (w 0x6a4023898d0d06 0xb142468229125e 0x31c24d83b903e6 0x44011844f0cca) (w 0x1fc0cd81cc8297 0x8a625885428353 0x52e0118ba70295 0x1fc1f5819303b5))))) (q (q (q (q (w 0xb142468113131a 0x113c332849b175a 0x52e00880230296 0x52e0a58ba70045) (w 0x31520c9cb3b14b5 0x14ac0a540d181a2 0xf74524838c8297 0x2f9c1cc839300fe)) (q (w 0x76e1a6849b06e2 0x8e64b98f011109 0x90e2d785ab14cd 0x94617f82210d45) (w 0xa3a129c35b1ae9 0x303a12ec28d1e06 0x34d46648b7b06d2 0x9b6008844f0936))) (q (q (w 0x167c163427b914a 0x135413d428191c2 0x332c141c4cd0fae 0x4c62580ca855f) (w 0x3fc1618d350d96 0x23f2065c44f1492 0x271c06040ff855e 0x3fe15780ff0cc2)) (q (w 0x7aa157c5230025 0x32a0f5c55d0b8e 0x113c24e8c351992 0x2262065c66113fa) (w 0x32e3df80cb14e6 0x13340658a731141 0x114400940cb81fe 0x11ca158c437126a)))) (q (q (q (w 0x24cc3eb42b58eae 0x3d46cb88a4857b 0x231c3eb82c101b2 0x32c47e80ff0196) (w 0x3d612086248197 0x3fe6658283118d 0xdf2120cb6911fd 0x3fc47e42838cce)) (q (w 0x37c47e40ff9996 0x3fc06582c390ca 0x1eca065c0ff14e6 0x32c0b680ff9426) (w 0x113c15a895a858b 0xb1447b42c7914a 0x87c6dc867a858b 0x126c163421f85fe))) (q (q (w 0x122453c42c7914a 0x24ec0f78151029e 0x2a945bd81b1081e 0x10442787dd08ee) (w 0xdc433388d50aba 0x20460b40418022 0x284c2a187b30826 0xb1416383c50082)) (q (w 0x23ac06582410d2a 0x1f5c0ad88f71116 0x7a020c8fd118e 0x66c0f7814f825a) (w 0x2440dd81c3032a 0x5b413180b70126 0x23543d98c490826 0x32c1e28a130a86)))))) (q (q (q (q (q (w 0x440ad888b11d6 0x23dc13d80918482 0x23f402087d7118e 0x34629380d08083) (w 0xb3c0a8cec118d9 0x9cc073828d05ae 0xdc46a85590bc2 0x23ac23d80d111fe)) (q (w 0xfb447b828111c2 0x229201bc7d712c6 0x23dc46380370122 0x311a01bc0410fae) (w 0x258c22786670936 0xf1412b88d48123 0x222c47580cb0d2a 0x244452825f0482))) (q (q (w 0x1043eb88c7006e 0x44c24b403791fa 0x3134607404188ae 0x2dec27383691832) (w 0x4424d8d3504da 0x23542098de88123 0x222c0ad83c50a86 0x24445280cb11d6)) (q (w 0x23f412087d704ca 0x219201bc037118e 0xb0c01b87d71266 0x2460088906806f) (w 0x24ea065c01103dd 0x4454f40d18022 0x66e0088b06832b 0x1e8a0ddc01105d5)))) (q (q (q (w 0x4419e41ef8022 0x95e00889aa8483 0x32ca12fc01117f9 0x444ac426d8022) (w 0xb160088a8284f7 0xb92163c0111e2d 0x4419942d38022 0xb8e0088b6285af)) (q (w 0x11aa079c01101e5 0x4451442e58022 0x2f600880bc85d7 0x57a177c0110b4d) (w 0x44196415f8022 0xc16008898c8607 0x142a0f3c01103cd 0x441b4430b8022))) (q (q (w 0x50e0088142861f 0x5a12ac01104a9 0x4403140178022 0x48e008812280c7) (w 0x4ca03bc01100ed 0x4405f41338022 0xde15e80368023 0x24d46ca825f06b9)) (q (w 0x57c46e40bf893e 0x2d3c1e98c7482bf 0x13a400942bd84e6 0xde66580368633) (w 0x732120c4570481 0x1f2190c1c5124e 0x37dc463407d821a 0x219447e80df0fae))))) (q (q (q (q (w 0x11a2196c037116e 0xedc196433382e2 0xcb601b88b7021a 0x36a219dc165147d) (w 0x2ab219ec4e109d6 0xcf6270833d0be2 0x66a12dc25b0195 0x66e193832b01ee)) (q (w 0xe2193c4e111f9 0x3c12195c39b18ca 0xba4068434d8c06 0x22e20cdc19b032a) (w 0xcb401b8351811e 0x192c5bb875a86b3 0xd621adc9c70c8e 0x82c08d435d9bee))) (q (q (w 0x4343e387fb0fb6 0xdc3e4832d1082 0x3b8c01c420b86ba 0x9cc086808104c6) (w 0x82c51581650f2e 0x82e01b835d0f92 0x1ea442c819b0f7d 0x66e6ed815502ae)) (q (w 0xf1c01b8ddb1155 0x82c45587cb0336 0xd6a0cdc32d006e 0x10c255845309d6) (w 0x14bc3df8037011e 0x7da105c19b065a 0x191c32589871a06 0x23c255866b1362)))) (q (q (q (w 0x14bc3df832d006e 0xde105832d0336 0xf6683803d0025 0x14f20cdc42d0025) (w 0x1ec00f420b8d6a 0x320442a435b80fe 0xcb401b8615045e 0xcb44da803686bb)) (q (w 0xd640218866806f 0x340c01bc35d006e 0x3c943ed435d86b2 0x1fec1ac810d1196) (w 0xd621b3c32d006e 0xd9c44c8df31d52 0x721aec35d006e 0x2a1c48a81550032))) (q (q (w 0x26c43258d030f8a 0xcb41ac84a70cde 0x37cc08d432d806e 0xd741968359021a) (w 0xd7401b832d01c2 0x7a01bc3591082 0x2c3440440e18042 0x2362196c7bf1902)) (q (w 0x6b46d043598012 0x1adc16d86f303aa 0xa9c0f481050e26 0x64a0f4c1f9000a) (w 0x64e002870103da 0x20ac75685bb1291 0xdfc1288b830972 0x9cc0f482cf0326))))))) (q (q (q (q (q (q (w 0x87a1aec1f9000a 0x70210fc2730442 0xa3444b88a9005e 0x706139890d13b6) (w 0x90c4f28b8302b9 0xd9e0b382f913e6 0x1b7a1b4c6110519 0x13ec49181271676)) (q (w 0x19e40d082fd0576 0x39c4ed802f000a 0x49e139828d01ba 0x37463a81fb08f9) (w 0x9cc4ed828d005e 0x3612017c005006e 0x36dc22641fb83ea 0x63c373855b0c8a))) (q (q (w 0x92c38887348577 0xba406881e686db 0x31aa0cac19505c2 0x238a0f3c0e71e66) (w 0xec3e442e18d76 0x37c42f42e98fb2 0x16ac47988ef14ce 0x37c42b436f8b5e)) (q (w 0x365c454437d9172 0x96a1c6c0d901de 0x52c457425b81ee 0x2bc45d439391ca) (w 0x23240f588bc815f 0x24040a588b88733 0x21a40a58856876f 0x22ac0a588ca8773)))) (q (q (q (w 0x26a45448b948777 0x13ac15843bd969e 0x9cc4bc42b18932 0x2c474e8368878b) (w 0x9cc22482f919d2 0x1aa1e5c0dd01d6 0x23ca035c27318e2 0xe321e7c8b10296)) (q (w 0x219a1c6c0370296 0x19dc28343db85da 0xedc1c6844a87bb 0x7e44b943e1806e) (w 0x8d44ea41f9910a 0x13bc0fe423585a2 0x276c1e8888483fb 0x12a451c8d7485a3))) (q (q (w 0x189c59e827305a2 0x201c6168d370496 0x1c2c383874d0e0a 0xf4638086eb0dfa) (w 0xf440468d7505a1 0x2e521e8c7010dd6 0x14cc19b84670e7a 0xc407586f30df2)) (q (w 0x2c46b081ad0456 0x49c27d8b4f13da 0x1721f4c1a105fa 0xf421f6c119022e) (w 0x1b431343d187d2 0x36644a7406d900e 0xe8c3a786450d2e 0x119c0f689ed00da))))) (q (q (q (q (w 0xc00080310496 0x13b40c781570272 0xb446ba80e712e6 0x1c1c3a6874b04e6) (w 0x1c0437586fd0e16 0x11146e0400387a2 0xcdc3b386450a0e 0x6b437986f90dee)) (q (w 0xfec5a789ed0162 0x9d40d082fd1d32 0xe1e880030cf2 0x1404310841b1695) (w 0x9445c1821f0cee 0xc036c5e903c6 0x20ac1e689488273 0x17a45c1821f0c42))) (q (q (w 0xdfc17f86770d46 0xc2f48139043f 0x3c411288848007 0x4e613980e719a2) (w 0x356412e80b103d1 0x8961398973110a 0x189a0cfc19f13d9 0x189a19bc311167a)) (q (w 0x12f21e8cdb717c2 0x185c29b856b0c7e 0xcdc1d1834907a2 0x1a6c34b8d370496) (w 0x1c2c383872b0bce 0x30b45a043378dfa 0xcdc19d8ac3129e 0x49452d804f023e)))) (q (q (q (w 0x35d43708b3b13b6 0x1c1c38287010326 0x3ac06e819f05fa 0x9cc09c822501de) (w 0x9d4167828c866f 0x1c146168bd6851b 0x56c046828d0e0e 0xcdc00142cf81ce)) (q (w 0x4245e58a5a866f 0x3c44b9888506ba 0xf6219dc27301ce 0x189c32280a30aca) (w 0x260c188873d083e 0x186405640a38e0a 0xd2431f856b0c2e 0x28c1d184bd010e))) (q (q (w 0x1cac2f3869b0d2e 0x21e38286d10e0e 0x28e4c1831110fd 0x2a630f80a90c41) (w 0x19dc34e80970c89 0x34c32240978146 0xea420c873d07fa 0x2a42dd8563012e)) (q (w 0x47c0b5808700b6 0x49452d8055009e 0x1b9459d89db080a 0x64c6ba875f0dc2) (w 0xbf438387050e02 0x3bc07580dd033e 0x156139833b044a 0x333c043c04d0241)))))) (q (q (q (q (q (w 0x21c08d409781ce 0x28e5f0828a810f 0x22aa054c641050d 0x39444c40ad86fa) (w 0xc19b805481a7 0x356448e8c2e80ab 0x9cc12882ff00b2 0x3d621080f4824b)) (q (w 0x5ae2f48ac30249 0x14e02b8053044d 0x47c027804b044d 0x12e114861d00a6) (w 0x36e4312821900b9 0x12c08c81170a6a 0x1de43e1873106ca 0x1ce41d8873b0ad6))) (q (q (w 0x26a4351806f0c72 0x17a45618a351d62 0x82a025c0e701de 0xd94051869907da) (w 0x1cc439f80a905b6 0x1cec037871b0f86 0x39c07787390762 0x189420a8b3f01ba)) (q (w 0x87411182170c42 0x754561816b0096 0x17a410f804b8bd2 0x2f5a001c00300aa) (w 0xa34383833907f6 0x6b44f6405382b6 0x1bec147818f0002 0x1dfc3c382750dd2)))) (q (q (q (w 0x3692000c5f50672 0x1dc438685c50496 0x2c40d686f30dea 0xe7c1fd8d3713da) (w 0x9cc12e40018002 0x92a000c0530002 0x187c310870b0842 0x23414688070dfa)) (q (w 0x18840b9862480a7 0x1dc4386824b00ab 0x8ac37986f502ca 0x3684084819f035a) (w 0x2214153810504ba 0x4029823912e6 0x171461c400184e6 0x1dbc3bd870d0496))) (q (q (w 0x1bac21084150836 0x276c15d86e70dde 0x104438f82b905a2 0x3bc07580dd033e) (w 0xba2000c2730002 0x1f6c029c0230296 0xdc000813900af 0x52c04588ca8003)) (q (w 0x1b1202ec3b7015a 0x762037c1210456 0x152051cdb9042a 0x1ddc05189ed042e) (w 0x1bc0ad82db0e32 0x3d44e48109020a 0x7541398221110a 0x15601b805d0002))))) (q (q (q (q (w 0x4140f4815b00dd 0x356407a89c90212 0x9cc1108973110a 0xdc02e800100aa) (w 0x407380568003 0x94a000c0370006 0xb3c3e040038bbe 0xd6a02ac0370772)) (q (w 0x1464246839b08ae 0x199c24f8aa90306 0x12c036405786e2 0xee402b885900aa) (w 0xdc000885d10ae 0xbe40ae89f28003 0x67a02ac1070097 0x15407580dd05f2))) (q (q (w 0x1b6083817680ab 0x28e3ed814b0f91 0x27b2054c0371266 0x2214036831702ba) (w 0x52c456406d820e 0x4a43ed411991b2 0x154054412988b6 0x3ac471a838680ab)) (q (w 0x6f417d86251056 0x2a611f8ed70bd2 0xada0aec1671d29 0x1d1c21183a90eaa) (w 0x158c59d86c10016 0x2e1e682731ab2 0x119c3ac844509b9 0x15a40058b3b08c6)))) (q (q (q (w 0xf3465181191ab2 0x188431281850b72 0x2c45a78973108e 0x24cc17b82211246) (w 0x57411f81d504e6 0x39c051400b806e 0x15405483930016 0x1ba000c0370002)) (q (w 0x25c11b81251822 0x1f3c79180e70272 0x2272005c009119a 0x143c00580558356) (w 0x8ac11b89128017 0x25cc0ad8139012e 0x8941f482388153 0x20c0a040a98152))) (q (q (w 0x1b7c617812b09ae 0x20e0ad84ed00de 0x20c0f4818b0f99 0xbfc02c8677169e) (w 0x2a40ea81e304a2 0x25cc44281851642 0x65402f408384e6 0x26ec4a68b6b10ae)) (q (w 0x296c0d2804f023e 0xbf438081931676 0x3ac06c8037033e 0x2c04180dd01ce) (w 0xbd2027c0010a1e 0x13c12884f7174e 0x4005850f0106 0x13c6f98082809f)))))))) (q (q (q (q (q (q (w 0x13e000800b0a1e 0x229c5f3810303fd 0x4005804f1172 0x13dc43089ec809f) (w 0xbfc1b8810300bf 0x2a445c82a704a2 0x20c04f890d143e 0x356a041c0ef04e6)) (q (w 0x285c2a180e30066 0x72c26a8b2d012e 0x143a054c0ef02b6 0x4005804f0106) (w 0x217418488be8017 0x2e9c69a81e4809f 0x1f8c1bd87a88107 0xdc40ab81e70682))) (q (q (w 0xbfc02f825081bb 0x13b408d87010206 0xa3404180d301ba 0x13a02fc37101ce) (w 0x37c45e40dd8106 0x4240f480a110b6 0x243450f81eb054e 0x9cc02f80dd01a6)) (q (w 0xc24433404f809e 0x2c056804f1192 0xad2005c0010a1e 0x113c5f3849b03fa) (w 0x22a405487da809f 0x99402e8941009e 0x2bc1db83b90296 0xdc287800b0726)))) (q (q (q (w 0x9a43e7400b8002 0x3642668b6a809f 0x40c27b811b0a7a 0x231202fcbe7174e) (w 0x1ea2054c8b500ae 0x99c3da87a7028a 0x45c4b98185038a 0x13dc18f815502c6)) (q (w 0xb2c02582511706 0x27cc6798369034a 0x1f3c054827305f2 0x2c0008269037e) (w 0x22d40a588fa8097 0xbdc11e86c48153 0x4840368087046e 0x8ac02f88a901de))) (q (q (w 0xe4c01b814b02ce 0x1a9c6b6405f806e 0x17c45d8d9305e2 0x17e01b83930626) (w 0xecc03280710b39 0xedc225814b07c2 0x8042344065806e 0x112c03288bb0046)) (q (w 0xe4c1db80a900be 0xdc00583130096 0x47476140018002 0x40c0b08a5b1c32) (w 0x13dc5d38497113e 0x199c32284410d3a 0x22c41e7827306e2 0x75c2d585ad11b6))))) (q (q (q (q (w 0x601b80010b5e 0x139c7918a0f057d 0x772005c6cb099a 0x118c23384d30a66) (w 0x7c4018822b16aa 0x257c51b404b81de 0x3bc0ad808d09aa 0x1d0c005889d0f9e)) (q (w 0x37c45f80370c2a 0xbfc3d7400b90ba 0x614380805f8386 0x46c4b98b3b00e2) (w 0x39c14680f10242 0x2446687cf1e46 0x9cc13280df117e 0x22fc005850f00aa))) (q (q (w 0x14000885d01be 0x2e002804f11c6 0x8ac11b80591225 0x39c0ad82cf12e6) (w 0x69442781d0809f 0x2e9c69a810314b6 0x15601b85a517ce 0x16601b85a5009d)) (q (w 0xdc2d2804b0f8d 0x156002805500b2 0x10340258ba7114d 0x15458b87dd041a) (w 0x52c00286150b4a 0x7f45b54055806e 0x9740d280d906ee 0x9cc4918a5b05fe)))) (q (q (q (w 0x1665f3810319a2 0x1c40c9826500bd 0x4840848855030a 0x334404f89730456) (w 0x17e073815b051a 0x18e03181eb10a9 0x4240f480a10f99 0x1f1c4868a1f054e)) (q (w 0x164031827300be 0x4a02cc50f000a 0x2e9c294852303b6 0x18ec2998c1480cb) (w 0x235c23184670fba 0x7a405080310456 0x243450f82a70212 0x194453805f01de))) (q (q (w 0x154287805904e6 0x15600580050002 0x1541b382cb024d 0x125c1498d7480ab) (w 0x18ec220813b06fe 0x47423184670206 0x24340f880310456 0x9cc04180d301de)) (q (w 0x142d283710cce 0x37c42d4059806e 0x64a036c39900bf 0xa3409d811b0212) (w 0x78c4388cf90006 0x118c233863b099a 0xb2403680a10ace 0x18c077890d143e)))))) (q (q (q (q (w 0x164287808301a6 0x3864081895a8007 0x10a423180710882 0xcc40c180ef0682) (w 0x127c0638aa901a6 0xe1b880031192 0x22240d284f71371 0xc1b882f913e6)) (q (w 0x14000800b00aa 0x4740b28c948007 0x40c4888e1914b6 0x110444f849702c2) (w 0x13dc4608bf1174e 0xdbc333827306e2 0x16bc2d688db17a2 0xdc0a580050006))) (q (q (w 0x2e04f87da8007 0x1403280559152 0xc1c9814b079e 0x26443db4059806e) (w 0x60c21480710102 0x22c1c68aa90772 0xe4c1db80591196 0xe01b814b0006)) (q (w 0x24287804f0f91 0x13e45880050ac2 0x42407982130325 0xa3466880f103fa) (w 0x9943e482f51282 0x13c45685a50a1e 0xdc45788b104e6 0x7ac287404f90ae)))) (q (q (q (w 0x7a405088ad0096 0x27c50f82a70212 0x9cc02788970382 0x22bc45880050002) (w 0x12e34a80031172 0x12c027c2690f91 0x12e00188b1000a 0xc02589710159)) (q (w 0x4641638f1c8097 0xb1416b85a512c6 0x8c33183b9015e 0x22c402740599176) (w 0x22e4025803700b2 0x140008003115e 0x337407382e88003 0x12e23d8003853e))) (q (w 0x12a027c26905d1 0x601b8001038e 0x37ca025c38f03f1 0x402581f900ca) (w 0x417a81f88097 0xdc02582e10ea6 0x3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979378229),(1,9298122849997170597941),(2,67),(3,1135024766794539060),(4,16175112405),(5,9371513501278127431746),(7,1040455223477985427),(8,74357793343372403699499140),(9,14631420108),(11,837766298721116212),(12,8302039254647753506976),(13,9298244507117942677609),(14,123709958037664),(15,9798992004),(17,17114497145),(18,2147663877),(21,3390080793744088858916265813238012479551881221),(23,314470926044064350475848687662),(24,4630945797),(26,77078356133923174768345140),(27,983093),(28,11812520072),(29,139102516093015),(30,76472528043444021796937863),(31,153824911901545193779554964463298999074860),(32,1108007568553853075),(33,16979255381),(34,139649050722388),(35,1031442526463115316),(37,14429241397),(39,64685390207351894573588533),(40,544992186538917895),(41,17113751580),(42,9371900821841801650242),(43,15503990999),(46,7121010732531832242240),(47,1139536065150615616),(48,76473450434696401501757526),(51,117112150016204),(52,140203236532439),(53,2150190453584844214883919878873092),(55,19949231522639378995347462),(59,77078356160951922378596404),(60,1117018615964434484),(61,1122439),(62,572019281996030039),(63,1122437),(64,1187977),(66,140203236122769),(67,2147647495),(69,1144053408674095230),(70,62128917159965),(71,139104932773974),(72,140200686117036),(74,34156065550753897650855965),(75,29139205857287),(77,299615645572639802021003141149),(78,16107708528),(79,477434892520013853),(80,55531041890309),(81,69277353426972),(82,26939511439377),(83,262472608100423056806730104849),(84,1080933187922559062),(85,4685981958661636407358),(86,117654187327552),(87,963839597006733376),(88,4161183751),(90,69825498456124),(94,132506252222516),(95,1139543211977138352),(96,138552692973661),(98,572010483352567837),(99,15101255893),(100,172882219891467664330893237083095238721542),(101,12483674284),(102,72543998803594133030092852),(103,623989487615682899805222371475),(104,12953575596),(105,116554675683392),(106,14161494171),(107,9335065932723051700289),(111,16980385985),(112,9798991877),(113,50583239565331),(114,123709285892160),(118,46732801024005),(122,4169459613798484008977),(123,12953460911),(124,1139536064412590180),(125,117107988783156),(126,117107988668468),(127,9150233644884560715868),(131,35738087759892),(133,152464114416257645017047235912217445679108),(135,932341890627543176),(136,609133602644450525350775021620),(140,1026889992394014806),(145,1148557008704413911),(147,572010483017015349),(148,7084117244383674671132),(150,139101174456467),(151,32039928803547739469381652),(152,2576143350272675349010304511148038),(153,140203907670241),(155,71335072812815776356147252),(156,32040260898976013754941469),(158,16913268821),(159,396184641297983610593089519720),(161,9408924951217624711220),(164,12953354385),(165,17114521721),(166,5839044670),(167,1139516821147271300),(168,18777576767993062588794186793142927404),(175,626466576952150700410548158672),(176,67076786659347),(180,35738289020960),(186,117653516066849),(188,1139527262481096791),(189,76473781971626089083576337),(190,1148541615004549206),(191,8120885315),(192,8121049175),(193,15101280465),(196,3984965149814423920645),(198,1315079681447600132),(200,11611185204),(203,11074052148),(204,15369281588),(205,119860794851473),(206,609131789255338256202973634643),(208,8523595835),(209,631424986976139913159822000214),(211,5172640920948847739929596324724789),(212,15369371781),(214,1324114368627269638),(215,11745419399),(216,15503581351),(217,15503515783),(218,125351037247573),(219,18777455061154226196068000936025464838),(220,53330676514864),(221,139100905914420),(223,572015433638223937),(225,96768164659336),(228,11141415048),(230,11812503688),(231,963876435008339984),(239,1139543212245393596),(240,14942299595602198052868),(242,122609976574048),(243,382843355278876701),(246,32040297616812779986280454),(247,1139534415078260870),(249,1148557009308278997),(251,1144053407936053374),(252,3557138452),(253,508967238012215341),(254,139103053717710),(257,131956026753228),(259,9335137994716412035158),(261,2150175606767775981934046473355292),(264,163427732444050894735359918084),(269,13503521126143398363185),(277,3557031941),(279,16711688304),(281,508960090381066257),(282,69823350874157),(284,32038895664267026485182484),(288,118211661054084),(289,8523702337),(291,3911007016940120309782),(294,1139528367697166352),(297,314470019349523999667450642460),(298,16174760113),(299,1148557009375387700),(300,1139534415615680718),(301,12953534641),(302,262462633466142923903941705748),(303,119861197504711),(304,1139516820543406132),(305,12953460881),(306,16174817457),(308,477417848747499549),(309,1148557006959288372),(310,869299194305134737),(311,123709823836305),(315,450407795855368221),(317,9408979020803647176756),(318,12550823988),(319,12013690932),(320,9150621005580275163241),(321,1040453574143393927),(322,959364588171845684),(326,32439150026772),(328,124807187431476),(330,103366039732276),(331,103366039601204),(332,9224227824150619832372),(333,846774597487591476),(334,103365100077108),(335,16913187028),(336,136347495604245),(338,123709353992352),(339,32038895677776175495872534),(343,122609976590540),(344,9335137992517187461333),(350,17614360242809067790923380129114980356),(352,35737684910100),(353,136354542321728),(359,2576145826152753825188116450082845),(361,1148557009375502388),(364,4169459613798350053421),(366,1134965386723893314),(367,139100906020916),(368,126458199482470),(369,1148557008704381148),(370,1148557008301686995),(371,139100905906228),(372,117662039351324),(373,17114325164),(374,9335016377178527531072),(375,1139543212245393460),(384,131955623329879),(385,76473450416678704055296052),(386,118210855846020),(387,1013427576855461974),(388,132506252402881),(389,140203907473580),(390,132502762094644),(391,9335052419175995318471),(392,279807395833728110513388732462),(394,21103725760616665366321801553984733228),(396,1013431426824708302),(398,1008911875352051776),(400,126455649779876),(403,136353804877944),(405,76775645059163404664881288),(406,16711860320),(407,139096744730711),(409,140202833780929),(410,125909249589300),(412,38085258954455229361668140),(414,9335169526510873395320),(415,30226281675577079130800132),(417,8301998720050741059670),(418,382851053470777349),(420,1459212463857246212),(421,97926681156481205154250756),(422,140203236384934),(423,74962108710752326002180216),(424,16711860310),(428,1144046810798473316),(429,1196169),(432,32039855012066195602448388),(433,6912925703),(438,12064458881523320717328),(439,17047494763),(444,35738289143837),(446,123709420126272),(448,468430992672464943),(449,9076798001593970106518),(450,2039934),(453,1085494519159070935),(456,140200686092464),(457,1035897191648772182),(464,16911966261),(467,124807187562548),(470,628947897750357090497287733383),(471,7895683898440275370050),(472,15053020595190753755202),(474,46731190476808),(475,138546921807958),(476,864760405808562240),(477,1008875593884500054),(478,172879727406391787289683950123651000483844),(479,9408974517204422500559),(480,14942277077604128309252),(481,572019281995743291),(482,262474420603587150628056825877),(483,15032918049),(485,314468810350093051878959390741),(487,69277353599062),(489,46733606740021),(490,534855081272483060347640209431),(491,76775645023141755679858834),(493,963875881494413376),(494,105785695243270312113651790),(495,1148549861475516536),(498,15973802119),(499,534855082268683806469490794558),(501,126454844162182),(505,136355548889175),(507,9335047914476721348704),(512,4132561619849797025836),(513,123159530176599),(514,1567305453124878364),(517,123153423269975),(533,131403452113060),(537,572013784035155975),(542,8486511197329034125408),(548,572014334193319983),(550,14351972260597132320786),(556,1139543212245352612),(564,140202833780896),(567,9335137985368414650420),(571,139103590695085),(576,53332421566486),(577,252566065176379990021716885508),(578,572015433302417437),(579,139652339761278),(583,999917878962077846),(584,117654254436437),(586,123709488226454),(592,136905708282071),(607,125909248548916),(610,15101255815),(611,486445941138726917),(624,1139547059529613432),(626,864744460473876544),(630,218256615145492),(641,69825095983126),(647,16107044928),(668,9335165022361691324468),(669,14363033628),(674,9335065932723589333078),(675,139101174472756),(680,9408979020254428274903),(700,1148555360442507327),(704,77078356169944826303676468),(710,1148557009375043636),(728,57181517570055),(729,5838544903),(730,3837386693622905561120),(744,132504909906093),(749,1135039063399170220),(764,959370085729984564),(765,999917878962077843),(775,1080995317645164718),(857,1751936540138848260),(859,1769950938648330244),(860,1787965337157812228),(862,1751958533056086060),(863,1823994134176776196),(864,1842008532686258180),(865,544994935452770372),(866,2435051291319650533380),(872,3318029),(875,3350799),(876,138546988720193),(877,1144031411797172311),(890,3252519),(894,1769972931565568044),(896,1783483730447679532),(897,4058752127208774164559),(898,1819512527466643500),(899,1842030525603495980),(910,262474421304599456974683562005),(914,69825900986415),(916,3318085),(918,2679109),(920,3252551),(921,3318087),(923,14794766178158820032578),(929,1080990369707925609),(932,3318097),(935,15052948535398095282194),(942,3318109),(947,3318111),(974,1148557008301678808),(984,1139533865389334624),(988,1139514613868953628),(991,16913473632),(994,123709354033357),(1000,262463238002875734110222065670),(1008,26297235908861139223625732),(1017,16711950549),(1024,69825498636373),(1025,1148557007965921332),(1029,9076838533990616522902),(1050,35737282281494),(1051,4464575992128224919558),(1054,1135039062928728169),(1056,712789),(1057,1842018981268160520),(1058,38387564214342983402913814),(1059,62126769553425),(1060,117661972824128),(1084,572010485164728349),(1089,2150173131189781296628164591108116),(1090,4026966036),(1096,9371981942711529709673),(1098,69826572197905),(1142,69219194500201977594020004),(1153,508963937866588197),(1156,69825297276990),(1157,123159664394325),(1158,5704745013),(1160,46732801212438),(1162,5838733332),(1163,572024230469492798),(1164,468430992672440327),(1167,572019281995767830),(1168,508960088569397265),(1170,140204713017564),(1172,9408839395470833500310),(1174,1139548159443738676),(1175,118211795263540),(1177,4362510365),(1179,135802303840308),(1180,138549270413376),(1185,140204712886460),(1188,262472306053458114634320543810),(1191,2292184664061653044444680373518352),(1192,631425893006363295082123821108),(1193,1008885487810912285),(1194,4464621033075656753200),(1204,122060287959175),(1205,69827176415297),(1207,135802303709236),(1208,117653516066869),(1209,3557064724),(1215,139104060145843),(1217,262470492037476332793191841836),(1220,117110606028852),(1225,131948576833616),(1229,572019281996005438),(1230,118761014739080),(1231,136347495440417),(1232,1108004270019068039),(1233,2089209),(1236,69825498669118),(1249,69823350849574),(1250,125909249728676),(1251,16712122581),(1253,103366039478324),(1264,5435913577717680563731221985837072),(1266,69823350833184),(1269,57181517258799),(1273,69823350874150),(1278,2040039),(1279,572010485164728385),(1289,62128917282833),(1290,125909249073204),(1295,5704687652),(1298,131948912222229),(1299,46732801359908),(1302,279806487847978706796485459974),(1304,864796144500572213),(1305,5839142982),(1309,53332622876701),(1315,1148553160883396798),(1319,123709488226324),(1321,69824558932006),(1322,508960089374457885),(1327,116556286443604),(1329,131948576833584),(1331,69827176546369),(1337,16711950551),(1353,32038969482773466383122454),(1358,436895898266763281),(1361,572024230469492830),(1362,76775866424604137023455430),(1368,495453140528439334),(1373,47830500802579),(1385,1108012517093875847),(1390,98531513050719486512644174),(1407,14228299911),(1409,132506520928461),(1413,1144032512986611838),(1414,2040033),(1420,8855464092651978825812),(1423,631425893449098665299034153170),(1430,53332018757661),(1436,69826370871318),(1437,218257487486980),(1438,123314603042287727034376258),(1444,968371786755506323),(1446,5838979091),(1447,507923),(1448,81919321194564),(1452,572010485097603104),(1453,131957302001805),(1459,32038784983802034472189980),(1460,140204712845505),(1461,120960709206164),(1466,77078356169943726322843768),(1470,1823994134915096582),(1471,572019281996062790),(1473,8523227183),(1479,62129588469840),(1480,4169450606599095320655),(1482,53881573187643),(1484,1117010915222388856),(1492,544996034964398118),(1495,58830852235300),(1502,544994935452770340),(1503,262473817100029646078455365636),(1504,3837386691975785865248),(1512,8523702366),(1514,1116958684795822165),(1515,1010193228122421062063626649629),(1519,572024229395554336),(1523,127008023158934),(1529,572024229395554366),(1530,1139543212245663908),(1535,1824004582758588422),(1540,7969952820926124441736),(1542,1139540462862303419),(1556,127002116546625),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1567,8523395679381877997718),(1572,136348636741648),(1583,1148557009375371469),(1584,14905478176593689182237),(1588,549493036985049138),(1594,2150190453584585924434242635448324),(1595,468430992672694351),(1599,55531511914501),(1600,2040021),(1606,14227628085),(1609,4169450606599229415441),(1615,9335178527112722612397),(1616,262472608211103522349371146244),(1617,129757876101284),(1619,2292174755704676234238833056808989),(1622,4686017992406457950253),(1631,52232909922324),(1634,5704802357),(1635,9335065929974743187652),(1637,2040023),(1639,29139205857302),(1640,53329870954518),(1641,53330676203540),(1643,118761685901447),(1649,1139548160517439581),(1652,69823350849558),(1655,1085491220154384599),(1657,69823350874134),(1660,130857387704535),(1661,127008962683044),(1666,1148557009710866625),(1667,1139531116745236676),(1677,1135039063399170237),(1678,129757741752484),(1683,69823350931488),(1684,53332152655892),(1690,139102651064525),(1691,62128917299217),(1693,125359158239381),(1706,123314344747336099095494722),(1708,454892702778163205),(1712,30830043577577798159613956),(1718,53330676531260),(1724,17114800353),(1726,35736074240020),(1744,4094124070),(1745,5838635016),(1748,1085491220154384597),(1760,14757823148216879308818),(1762,18777455061154226417482989511427604516),(1764,69826370846742),(1769,7896165820435117408342),(1770,262463237744553761983627837444),(1774,572017631654699070),(1782,9335115473968623616188),(1785,14227513365),(1786,116552259510322),(1787,53332152852509),(1805,107761266991175),(1807,463924093772226582),(1818,53330676531248),(1820,69825498636353),(1825,15089914069593136472110),(1844,88514981232656),(1846,139646433140757),(1852,436900846203306001),(1853,123151745458197),(1857,14905446628856040955950),(1866,62126769430560),(1868,8523726907),(1879,1842018981268070406),(1884,88255274419400942188396548),(1885,76171182104325591295041700),(1888,508963939410526255),(1903,135805055565988),(1906,797199263834374224),(1916,140203236384913),(1917,1139543212245614756),(1920,32038895677780574146437148),(1928,8855464099249048592480),(1960,3006759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x401b80031171 0x10d40cd40018096 0x7ec16782528007 0x11242f08e99005e) (w 0x179407a402f84e6 0x41411586c50e02 0xa340fc812109da 0x39c668815b012e)) (q (w 0x12e01b85a3000a 0x140a5802f0fb6 0xdb202cc0370b46 0x264c5318add0842) (w 0x74c0eb85ab0b5a 0x18542d180590756 0x8ac6ea4059806e 0xa340fc8109020a))) (q (q (w 0x140738cd102b6 0x8e412e83bc80c7 0x18c0028273110a 0xf14144812680cb) (w 0x20dc0c3818b00ca 0x142d085591232 0x19601b82730e4a 0x116c39280630f9a)) (q (w 0x4e43ed406d84e6 0x22441ac85590702 0x1401b857d00da 0xd243968adc80db) (w 0x2ef436185a10316 0xe942d585ad119e 0x2403685a90756 0xdc0a580590a1e)))) (q (q (q (w 0x1ba02cc00108b6 0x246407784210a6a 0x2f4444f899302c2 0x168c01785af0b5a) (w 0x9cc01b8c8d0c2a 0x2846508bbe80db 0x77c2c186450f9a 0x19e46d080b117e6)) (q (w 0x8e412e82c904a6 0x37cc6fa87c103f2 0x9cc39280630f8e 0x164036850f0002) (w 0xa8c55840638002 0x55446789110b42 0xbc4164832903be 0x217c34f890d04ca))) (q (q (w 0x18c2d785ab113e 0x401b806d0a1e 0xf3c02a406380b2 0x164646814b00c6) (w 0x168c0174055806e 0x19445680090a1e 0x116c458886f006e 0x2bc02587c880b3)) (q (w 0x15400088b100b2 0x12c24888968097 0xcbc0fb404b80aa 0x12c23d803b0046) (w 0xb2c035404b806e 0xbe467982350636 0x1f6c02ac0050486 0x52c0b389330456))))) (q (q (q (q (w 0x166000804b006e 0x40b3822b00a9 0x60445840558096 0x13e01b804f00c7) (w 0x13a035c02303ed 0x154035803b10de 0x12e025803700b2 0x1f2c0018953199d)) (q (w 0x7c1aa83951a0e 0x123c081811306b6 0x126c0f2830f12d2 0x31d2027c0c71a6a) (w 0x79c09d803101c6 0x1c04486827309da 0x22f202ac0ef051a 0x1d8c22c86b70142))) (q (q (w 0x95465f8507017e 0x17ac15681a10a1e 0x3c0408481050bc2 0x61402a82a704a6) (w 0x287c0fc87250592 0x3bc23d8273121a 0x289a02cc04f01a6 0x1b6077833f1d72)) (q (w 0x1ca41e080c30695 0x1b437386ed0d66 0xdbc460406d81de 0x16634a805900df) (w 0x2b4420803b01c9 0x331406940838f62 0xdc041804f00b2 0x16602e83b8809f)))) (q (q (q (w 0xdc041847b009e 0x19dc634896a809f 0x160c21383d90762 0x1764f982730bd6) (w 0xc5435186390e05 0x25e17c824314ce 0x100402e81630455 0xb420280970bc2)) (q (w 0x1d243ae80311ab2 0x41c7418e430d7e 0x22142248b4f0162 0xbe411a83cb12e6) (w 0x13c23d824304e6 0x4025804f1266 0x141c3988764805b 0x19dc2c483f515ba))) (q (q (w 0xbec34f86a30c72 0x141c48440318bda 0x17ac3b38463088a 0xaf404b87050066) (w 0x90c17c8235143e 0xc61e980ef0062 0x12c027847b005a 0x25c4027402d8002)) (q (w 0xec13487c68067 0xdc031804f0066 0xcc42080308067 0x4025804f005a) (w 0x12c160804e805b 0x10f444c40318002 0xc607380308067 0xcc01880c70f8d)))))) (q (q (q (q (q (w 0xdc016804b0afa 0x13403640318002 0x3bc08d812101da 0x293c12c85548067) (w 0x1f2c24f87d50872 0x90c134803302aa 0x12c027803101de 0xdc01685a30b42)) (q (w 0x81c45a40318002 0xec13b853a8067 0xc43d880f90066 0xdc01685a10b46) (w 0xb6000804b009e 0x21cc43780c710d5 0xc601b817f198a 0x22a2016c04b005a))) (q (q (w 0xce0a588cb018e 0x1f143258a31034d 0x60c2a5817d18be 0x24944a1879d041e) (w 0xec1fb84a51176 0xdc019806b0f62 0xc413481288067 0xcc01b8841079e)) (q (w 0xb42be804f0626 0xba016c0010096 0x24017c50f107a 0x23bc447857d006e) (w 0xc403288d68063 0x229c23d800111de 0x9a43ec4031805a 0xb41d080308067)))) (q (q (q (w 0x223c2be802e8063 0x4c2017c03711de 0xbc30a87d901ce 0x22e421988ef111e) (w 0xcc000802d0062 0xb7401688ef111e 0xbe016888f11de 0x55c0138abb0d89)) (q (w 0x24546d185b1026a 0x223c0738973110a 0x6e00d883c804f 0x232406380271171) (w 0x1f6401b857d0036 0x7415280188037 0x6c4534019894a 0x6e016802f0002))) (q (q (w 0x9cc0fc872500a9 0x76477888f01de 0x94c18485e10a1d 0x9cc48681f90e4a) (w 0x116c14f80ef11de 0xcc464801d10ce 0xbc00d88ef111e 0xeda000c02d0002)) (q (w 0x43ec80371bee 0x24e4234401b805a 0xcc46480370046 0x2404477888f0036) (w 0xaba000c02d0002 0x8c454401b8a52 0x9e59d811a803b 0x215a00cc1710031))))) (q (q (q (q (w 0xf5a016c8ab060e 0x99431a400f801e 0x217402b8856805f 0xefc27183188063) (w 0x215a019c0091b52 0x17ec00f40378686 0xd5412f852919ae 0x2dac23a84e703fa)) (q (w 0x3a025c44f0936 0xec433400f893e 0x266c23f80aa809b 0x15612c826e809f) (w 0xeda025cd350095 0xf0c5b3405d8db2 0xbe424280b5037e 0x38e402e40658002))) (q (q (w 0x3b7c327857880db 0xd4c4e287e10416 0x46c012809b0902 0x223c22d83631c3e) (w 0x1b4480816711de 0x174086800911f2 0xb82036c0010332 0x664036809799f6)) (q (w 0x176000805d08f6 0x17446480c71171 0x23e448f809680bb 0x174086847b0012) (w 0xba2036c0010332 0x11ec477888f0136 0x6cc56981c2812f 0x346c10285f9019a)))) (q (q (q (w 0x198c19a83e30bb6 0x25c170855d1946 0x1b4480800911f2 0x402e847b0332) (w 0x126c76f89a080bb 0x6642278353008e 0x1b645c80478002 0x219c036847b000d)) (q (w 0xf9a02ec00100ba 0x178417c8b390206 0x27ac03287d480db 0x59c0df8e3502d2) (w 0x26e242824305f2 0x187a050c4a5198d 0x68c2ef85891c36 0x324c3d382eb0102))) (q (q (w 0x168c031809b1176 0xe9a031c03b116a 0x22ac03182ed0a8e 0x193c32a85570142) (w 0x27142dc85d50ba6 0xd4c68e8edf1ba6 0x66422d85610012 0x402e803b008e)) (q (w 0x11e333880a8013 0x17600081991df5 0x26000800900f1 0x6641a98edf138d) (w 0x19b2004c0090002 0x18e0008547126e 0xa1203cc0010179 0x4da04dc00104fe))))))) (q (q (q (q (q (q (w 0x32a050c00119c6 0x27c05140ab981a 0x22a2058c8f3015b 0x240205ac0231c72) (w 0x8c05a80431002 0x227c24287c68087 0x2d600480231152 0x6b403a85e1049d)) (q (w 0x1bd435c870f1086 0x2f7c6178c2d1aaa 0xacc0d08e991b42 0x40fa84d316ce) (w 0x2cf4387824e817b 0x4bc0538eaf17fe 0x2f429e85430a02 0x27c5c181f50212))) (q (q (w 0x2d64123831b169e 0x59c17c824313ca 0x2d401180b1014f 0x2400280430012) (w 0x2c6297813c8087 0x402005c8f30015 0x2406580f70352 0xa5413e827f053a)) (q (w 0xe9c23b80010332 0x240cc88a70a8e 0x10c00488550002 0x5a058c0b1016b) (w 0x7a00bc0010332 0x32c07b80170352 0x194c13f827d193e 0x13543dc87c1052a)))) (q (q (q (w 0x5e0008199099a 0xe9c06c84bf08cd 0x5c2728547053a 0x2d405880010332) (w 0xd3a00bc043000a 0x23f42e38bf50caa 0x23dc4ff88b70332 0x2445284d50002)) (q (w 0x416988fc8087 0x10e47b804311fe 0x23f4058c00105dd 0x1f5c021886511ee) (w 0xa45964043802e 0x48408281090d8a 0x248405ac1671afa 0x219417c87d70542))) (q (q (w 0x3fa05ec009114a 0x22943eb814909aa 0x2fe00081990012 0x195c32c83830aed) (w 0x196a061c0010332 0x3360008a150482 0x8c411683890385 0x97c1758a470c1e)) (q (w 0x125c2ea85d306d6 0x33432a834f1252 0x48c33e81990186 0x22dc295866511fa) (w 0x400488a51082 0xe7424583968187 0x150c03f83570826 0x2640a9407f9732))))) (q (q (q (q (w 0x6ec16f80d505d6 0x34088801105ce 0x14ac03f80c3002a 0x210447e88b70cca) (w 0x22943eb84d50332 0x59c47f80010012 0x1405f8865017a 0x360218615002e)) (q (w 0xaba008c14f0195 0x285400f896919ae 0xd4200ac0011606 0x22a200bc8411996) (w 0x2444b8e391346 0xd42021c00d1996 0x24243407f9002 0x332c021807f1346))) (q (q (w 0x21041a84043801a 0x1f1c060887880ff 0x6640318ccb112e 0x400489a31152) (w 0x10c00b800910aa 0x414a400d801a 0x18e00082968087 0xa7204cc0010535)) (q (w 0x407d40bd8002 0x30600080fc817f 0x632061c00104fd 0x413e40cd8002) (w 0x376000854681ab 0xe9a071c0010375 0x429c40e78002 0x3b6000858081d7)))) (q (q (q (w 0x95a077c0010b19 0x45b340f18002 0x3d6000880281e7 0x24b207bc0011395) (w 0x449740fb8002 0x3fe000893681fb 0x25ba083c00104f5 0x450a41118002)) (q (w 0x4760008988822f 0xd2003c001000d 0x44a840358002 0x496000846e8247) (w 0xcd2093c0010605 0x40cc41298002 0x4be000826a8257 0xa62098c00104c1))) (q (q (w 0x414841358002 0x4e60008196826f 0x50a09dc0010321 0x418641418002) (w 0x600080768287 0x127c32b80c30029 0x3fc75d8ede802b 0xb2405040778c92)) (q (w 0x2fd43e5864f06f2 0xbe42e388990256 0x3400480231196 0x28405888588143) (w 0x3446288c9001a 0x28466588c68143 0x3420140a1801a 0x3405088ab0012)))))) (q (q (q (q (q (w 0xde416480428143 0x5609580150fb2 0x17422c812704b1 0xbe40958439002a) (w 0x9642178126802b 0x176095805d08b2 0x23f423d8015076d 0x560508a7300ba)) (q (w 0x8c2438179040d 0x284004829f0012 0x2c3419340b1802a 0x28400a80b10012) (w 0xbc2158320802b 0xe2c21c886704ca 0x28400a805d0256 0x1e40048848805f))) (q (q (w 0x560508015005e 0x1afc3858075049d 0x4245c187050dfa 0xc7c09082d5059a) (w 0x28940ac83791afa 0x239c0028b4f0faa 0xbe400480151146 0x1282017c0150a1e)) (q (w 0x2a447d88f70cba 0x54050847b005e 0x22d40048300805f 0x118a00ac015005e) (w 0xa40d2802f94a6 0x42411d86c50386 0xf1c6be89e50242 0x1ea404087cb1cf6)))) (q (q (q (w 0x22640028895169e 0xbe400a812b0012 0x45c0804029801a 0x2f402180c30012) (w 0xa442c80dd01ce 0x34464800d0256 0x1a7c1ea8dc88053 0x168c036405d8d46)) (q (w 0x125402a87aa80f3 0x46c18f81030492 0x1f3c44e80e902b2 0x127c17c807911c6) (w 0xd7c1a088ec80ab 0x18e431d858908c6 0x106416c803e80f3 0x136413788830f3e))) (q (q (w 0x32fc3e0847b099a 0xd0476f819c807f 0x2a8c01f846708c2 0x15843e080e900f2) (w 0x24069849f000a 0x178434a800d00de 0xed201fc519002a 0xfac3ec87b500e2)) (q (w 0x131401f80df0292 0x168c74c805d05fe 0x34c24f812b0bc2 0x2400a802900aa) (w 0x37c471403f801a 0x2402a803f10ba 0x35a01fc029002a 0x8ec137816f021e))))) (q (q (q (q (w 0x22544f28c490f66 0x23f406f8865133e 0xa4539801500bb 0x3abc1a2403f807e) (w 0x141c3b1876b0d6e 0x19dc2c483f51292 0x266c08486390c76 0x17846e4869f169e)) (q (w 0x1854007803e80f3 0x3e0148695002a 0x229a01fc7bf11f9 0x2860048897065e) (w 0x8ec18f81590a75 0x20417c812b0386 0x210401b8895049a 0x2d4404c40b18012))) (q (q (w 0x6c409480e30682 0x190c48b88af0aba 0x6944e182710c7a 0xdc17c829f0162) (w 0x5400480a11082 0xde095800f0052 0x2660048b0d1149 0x1de09580770ce1)) (q (w 0x28614f807f09c1 0x26203bc4ab00ed 0xa400480370142 0x74452400f801e) (w 0xa61dd88c6803b 0x96403a826f0f6d 0x318409084950d7e 0x56408181050212)))) (q (q (q (w 0xedc73680a31afa 0x8c01bc3cf00b2 0x5400680050012 0x154401f4059801e) (w 0x1a400680150c2a 0x7402c800f11fe 0x3c00680290012 0x22dc01188ba80b3)) (q (w 0x2104007800900b2 0x166004800f003a 0x197433884a31215 0x3400488991196) (w 0x1da006c00f00b2 0x345398d7903ee 0x5430a800900b2 0x1ac0504009801e))) (q (q (w 0x25a400f400d853e 0x6c007c0fd0936 0x560258d35017e 0x1d4090401b8db2) (w 0x2cec38487d1049e 0x2a4c38086bd0212 0x2e0c12181f5059a 0x12e17c89e50636)) (q (w 0x1cda02cc01511f9 0x1c2436b86c10056 0x59c226874f1b82 0x156467c889c8057) (w 0x177c0158b950aae 0x19e474c81a117be 0x26a408481f501e6 0x91c18d8b4f1706)))))))) (q (q (q (q (q (q (q (w 0x227c17c8e350096 0x59c002801b1136 0x3d4410d401b8012 0xac5ca8559035a) (w 0x368474c81a117be 0x4240fa80f30cf2 0xc6c5a78b831352 0xbe471a804b048e)) (q (w 0x59c00d88ad1162 0x215200dc009000a 0xae42b8867002a 0x54464401b8036) (w 0x1de455806b9132 0x30400f401b8036 0x1b44714099817e 0x126c00a8be70e86))) (q (q (w 0x7a036c0090c2a 0x1b408a811301fa 0x19202cc0590036 0xbe40b381691d2a) (w 0x6c02c889f00cb 0x164458806480b3 0x6e01580770036 0x39e2015c005014d)) (q (w 0x12c3e540598a02 0x6c0158005078e 0x7b41a3802e80cb 0x39ec63082cd0d7e) (w 0xbe418d88bd0f96 0x21140b481090012 0x141e382f91d2a 0xbe403c82f9169e)))) (q (q (q (w 0x19430a802b1e22 0x24002801b0486 0xb3454e89828057 0x2e0c05a82d502ce) (w 0x28ec28080c5063e 0x59c4d487d70542 0xac47588c705f2 0x1418e80050036)) (q (w 0x994192401b8036 0x4ec068402b81ba 0x19609c80bc805f 0x150400984131811) (w 0x3c27b85290a46 0x126c07e835b060a 0x2fc0678b48801f 0x1f640ad800f0186))) (q (q (w 0x1b6227849b002a 0x15645bf8bc10191 0x7c060806480ef 0x19641d6828280cb) (w 0x4c40888137113a 0x12457f837300ee 0x21ac44f889b0d2a 0x2458c88a301ba)) (q (w 0x1b046178bd68143 0x21c08d81051676 0x8409c80bd01b2 0x2a92010c08d02b6) (w 0x22743338371008e 0x4840db80770aae 0x10c06c8185010e 0x30c22b811300c6))))) (q (q (q (q (w 0x284010801f0176 0x4944518b19011a 0x229c06e87c702b6 0x1b444d889f10d6) (w 0x7e004801b0d2a 0x1aa010c11d00c9 0x3b9401c401f803e 0x11e1f281b30bbe)) (q (w 0x98c0a4802f0645 0x18e00481b4805f 0x3442e785d11bd9 0x19606e82650056) (w 0x9a023c07b008d 0x210c03980751d5e 0x2a7402c8d55185e 0x140b28a131a6e))) (q (q (w 0x1e5c734802e804f 0x14189809f004e 0x6140a487ac804f 0x9c5c78baf0842) (w 0x18c032809d0b4a 0x116c00d813d01ba 0x25fc0214027803e 0xac068813b0b9e)) (q (w 0x9c464402b81ba 0x6cc0d88010805f 0x73401c813b0272 0x2041da87a88023) (w 0x3dc080404380e2 0x37406a812d0262 0x46c0ab894e80b3 0x2ea40a882a318ee)))) (q (q (q (w 0x32b403c8ec11d32 0x22fa031c5590bc2 0xc4c02180630022 0x23144608873117a) (w 0x96c004802b1e22 0xbc3e58e7b00b2 0x6c013801f08b6 0x73a013c8b9003f)) (q (w 0xd6c02380110842 0x16940468077115e 0x1f2445a804902b6 0x374015811d0042) (w 0x22ac458886f004e 0x2400d801f115a 0x441d788968023 0x7c45588b110de))) (q (q (w 0x73200fc8fd0023 0x9b405c80d10412 0x104c3d98c4902da 0x13540ad85431426) (w 0x229402c80dd04b6 0x231c01588f7002a 0x1f5c00d801f116e 0xd4466580118022)) (q (w 0x38e41ed40118022 0x219200dc84108f6 0x6e008801b1c72 0x38e442a401f9902) (w 0x11ec00d807f003e 0x134432401b8022 0x9e00388fc803f 0x9c01d802b11ed)))))) (q (q (q (q (q (w 0xae008801b08f6 0xbe23d832f053d 0xac0088841114a 0x235a015c01b045e) (w 0x10e00488d501f2 0x3ea023c0e30155 0x96c43c8681099a 0x23840d9807b0072)) (q (w 0x1f5c06e802100fa 0x4423d80270076 0x271a01cc01b0056 0x1f447180dd01d6) (w 0xe400489fd0c2a 0xe600d802b0022 0xbc45280eb0cd9 0x11ec420829f01ba))) (q (q (w 0x6c01586150022 0xcb200dc0090072 0x4420588c708f6 0x57c67740118036) (w 0x24158849f0872 0xae0ac804a8037 0x1f62017c5190035 0x1401585190036)) (q (w 0x6c43340398022 0x4401c85190612 0x14bc06380d28037 0x21bc015853a8073) (w 0x6c45c801100c2 0xb2025c01b10ae 0x44297804b0626 0x2640f7402d8036)))) (q (q (q (w 0x221c01587d48097 0x22da015c02d0a1e 0x14bc01f801b011e 0x23da00dc02b0022) (w 0x6c45a802b1996 0x161c61482e08037 0xbe46e482ab029a 0xae00d847b021a)) (q (w 0x3940418027003d 0xb6420847b0a5e 0xae00d80110056 0x44297833d007d) (w 0x2c3400d802b08f6 0xfcc00d402b8022 0x2c34008401b8056 0x15200dc01b0057))) (q (q (w 0x4400d80c700ae 0x6c02e8010809b 0x80a026cccb009a 0x1a44023867f0112) (w 0x2dc2a28b5b0126 0xb2411d810f0172 0x10ec30a831b063e 0xbe442387a702de)) (q (w 0x24008804d0036 0x211c3d3808102ea 0xbe4026801b1172 0x1361f78150808f) (w 0x156004805f11ad 0x266c34f83f507b9 0x6c2f080110a5e 0xe438e80a480b3))))) (q (q (q (q (w 0xe637e870b0496 0xdf401c804d12a9 0x15647608b7f0bc2 0x15400d8cad0b3e) (w 0x1641518011008e 0x3b0474c87050ece 0x14bc0378cad0ab2 0x167c5588b7f0d2a)) (q (w 0x1784008804700aa 0xc201cc0050036 0x332018c011008e 0x238a026c6bd0dce) (w 0xdf401880df00ae 0xb0c00880470072 0xdf45398011008e 0x13a018c011008e))) (q (q (w 0x16940188b3905f2 0x44016801b0bc2 0x19a4018847b0086 0x6c2f38ddc8073) (w 0xc440c440478062 0x190413c81ed1ac2 0x33a4155805b0bd2 0x4340a685031672)) (q (w 0x2d3401c818102fe 0x10c00d85a5008e 0xbe4334803108f6 0x19a40188011005a) (w 0x4458688d4805b 0x46a01cc009005a 0x142ac8ec10fa2 0x1f5c08688eb0072)))) (q (q (q (w 0x12c024801b133e 0x349c008802d0062 0xdd419583e48073 0x6c30a86950366) (w 0xa0401c404780f6 0x12c252804711c2 0x6c00887f3133e 0x44297803f005a)) (q (w 0x138401f401b805a 0xc423d80110a5e 0x6e015801b005a 0x210416187f301a5) (w 0xb401880110a5e 0x147c01940118036 0x23640a580428037 0xae008800911aa))) (q (q (w 0x7f40098525020d 0xb662f80ef0616 0x2b740908617098d 0x1ccc5be86bf0a86) (w 0x329c630810509a2 0xf3c3e48a2d14aa 0x59c5e080510b6a 0x168401680a90ab2)) (q (w 0x4400a87b11176 0x12940914031800a 0x22ec018851f09d6 0x4400483b7002a) (w 0x1f44108810a802b 0x9466987d901b6 0xc6179810d02ce 0x1b0c48183c906c1))))))) (q (q (q (q (q (q (w 0xc46e28311009a 0x91c08f802505e6 0x59c24085b51782 0x60401d845b0ab2) (w 0xc608685a106c6 0x25c205801b11f1 0x4401d89010062 0x560158005002a)) (q (w 0x1400dc0ad0051 0x23ea018c01111e6 0xc4297802f006e 0x74420800d000a) (w 0x4400a80231202 0x22dc07688fc801b 0x56008800d11fe 0x782017c00d0fad))) (q (q (w 0x31846be810918fe 0x23ac01780e909aa 0x15440148167003a 0x5407888f70afa) (w 0x22dc47f88fd0056 0x23fa00ac011001a 0x4423d84e1005a 0x31845be8d288057)) (q (w 0x141b1802f02ce 0x23f401583f311d6 0x2c7a017c015001a 0x231c27584a505ca) (w 0x138447f802b005e 0x3447e801508f6 0x6a006c0110012 0x4445d88f300ae)))) (q (q (q (w 0x2f9a00ac00d11ca 0x3447280fd1616 0x7200dc0111176 0x14008801b002a) (w 0x7400886da802b 0x5600880151082 0x2e4200dc0110145 0x4d2015cca7167a)) (q (w 0x32c17580b3028e 0x4fc31085d70476 0x12bc19c80030026 0x1c1c5eb802b0752) (w 0x38c33e82d5059a 0x8c0168b5b0b72 0x2782001c0090022 0x2f5c01584d10976))) (q (q (w 0x6e417982450e0e 0x1a4c2dc80031ada 0x3be404281fd01c6 0x5ec36887a70102) (w 0x16940468e9518c2 0xedc33e802d0152 0x8c0a581670036 0x4640068393079e)) (q (w 0xb8a001c0090022 0xc1dd83b707ee 0x540a58023000a 0xe008800d0726) (w 0xaa432184831465 0x9406d85b31ac2 0x5646be811f106a 0x34002810d00a6))))) (q (q (q (q (w 0x23f2001c0150006 0x238433185f70002 0xc45b88ff001a 0x6cc07040018022) (w 0x40c0848c3f03c2 0x318429580411afa 0x1a452f80290542 0x198c475837103e6)) (q (w 0x22dc47f800d11c2 0x267c3eb800111ee 0xc47e80110006 0x23fc01688fc8003) (w 0x1f5a009c0110006 0x4c47b88eb012a 0x1600180050002 0x14009c84114bd))) (q (q (w 0x1600680030002 0x23fc006813311c1 0x440018005118e 0x19c58f88fc802b) (w 0xdd403d834d133a 0xf7c25280990366 0x231c00688e111fe 0x240018015000a)) (q (w 0x400680130022 0x6bc07140018006 0xd6c1f581c901fe 0x240404d89fd138e) (w 0x22a402280110002 0x268c00040038022 0x600080170006 0x22ec001c03b000d)))) (q (q (q (w 0x1f6c0ad809b001e 0x440008869008a 0x1600888ff003a 0x1400888930015) (w 0x232c0458900800b 0x440008869000a 0x74000801e800b 0x5041c840078022)) (q (w 0x52c057800704ca 0x44000850f000a 0x1ec0a18090800f 0x9940a08021064a) (w 0x4287800710ca 0x1e008801d000a 0x74000801f10ad 0x2e00880050296))) (q (q (w 0x34ec119803d0f4d 0x28c01084cd08da 0x37401a812f01ea 0x140a58615004e) (w 0x1c00e80110012 0x2c00180110016 0x4400e80050296 0x2dd40758d048007)) (q (w 0x219400288fd01ba 0x185400180090002 0xe008801d000e 0x44001840b0775) (w 0x1400e800b0666 0x6400e40078022 0x44328003118e 0x23f2001c011000e)))))) (q (w 0x116c011886516d2 0x1e00280010006 0x231c0038bd5116d 0x14001845b0046) (w 0xc22d80230586 0x441c28001000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h44 h58 h59 h62 h64 h76 h78 h79 h91 h92 h100 h116 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2721055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4006,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1104 85),(R u101 Z1986 101),Z2842⟩,⟨⟨(R u100 Z186 100),Z4092,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 Z1280 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4167 u62 62),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,(R Z1577 u15 15),Z2390,Z3521⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1845 100),Z2604,Z3821⟩⟩,⟨⟨⟨Z35,(R Z4024 u20 20),Z35,Z35⟩,(R u21 Z1142 21),Z2031,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z366,Z4119,Z366,Z366⟩,(R u27 Z1355 27),Z2255,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2420,Z3612⟩,⟨Z932,(R u37 Z1874 37),Z2649,Z3904⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4042,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1192,Z2064,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z415 1),Z4135,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1487 85),(R u101 Z2311 101),Z3327⟩,⟨(R Z693 u142 142),Z1712,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨Z1027,(R u101 Z1898 101),(R Z2775 u62 62),(R Z3946 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4074,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1223,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨⟨Z465,Z4151,Z465,Z465⟩,Z1530,(R Z2355 u62 62),Z3447⟩,⟨Z793,Z1782,Z2541,Z3750⟩,⟨(R u85 Z1062 85),(R u101 Z1936 101),Z2811,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4010,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z2852⟩,⟨⟨Z289,Z4096,Z289,Z289⟩,Z1305,Z2200,Z3204⟩,⟨(R u27 (R u12 Z520 12) 27),Z1588,(R Z2405 u15 15),Z3545⟩,⟨Z902,(R u100 Z1853 100),(R (R Z2615 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4028 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),(R u100 Z2042 100),Z2889⟩,⟨⟨Z373,Z4123,Z373,Z373⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u100 Z2263 100),(R Z3259 u128 128)⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1656 u128 128),(R u79 Z2426 79),Z3639⟩,⟨(R u27 Z954 27),(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37),Z3909⟩⟩,⟨⟨⟨Z88,Z4046,Z88,Z88⟩,Z1202,(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z437 65),(R Z4139 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1500,(R u101 Z2322 101),Z3353⟩,⟨(R u79 Z756 79),(R Z1734 u36 36),Z2474,Z3694⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1906 37),Z2791,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1228,Z2147,Z3052⟩,⟨⟨(R u12 Z472 12),Z4155,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1541,Z2366,Z3489⟩,⟨Z797,(R Z1788 u36 36),Z2560,Z3756⟩,⟨(R u85 Z1068 85),(R u101 Z1941 101),Z2815,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4014 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),Z2009,Z2856⟩,⟨⟨(R u79 Z331 79),(R Z4100 u62 62),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2219,(R Z3209 u122 122)⟩,⟨(R u27 Z532 27),(R Z1601 u91 91),Z2411,Z3551⟩,⟨Z920,(R u100 Z1862 100),Z2640,Z3870⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4032 u20 20) u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1168 85),(R u100 Z2048 100),(R Z2908 u116 116)⟩,⟨⟨Z401,Z4127,Z401,Z401⟩,(R u21 Z1452 21),(R u37 Z2278 37),Z3263⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1666 1) 37),Z2437,Z3645⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101),Z3914⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4065,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1213,(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1511,Z2333,Z3378⟩,⟨(R u79 Z775 79),(R u100 Z1751 100),(R Z2485 u128 128),Z3703⟩,⟨(R u21 Z1046 21),(R u37 Z1910 37),Z2795,(R Z3955 u78 78)⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,Z1235,(R Z2164 u122 122),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z476,(R Z4159 u62 62),Z476,Z476⟩,Z1553,(R Z2377 u78 78),Z3498⟩,⟨(R u79 Z813 79),(R u100 Z1799 100),(R (R Z2567 u58 58) u178 178),Z3774⟩,⟨Z1076,(R u37 Z1960 37),Z2829,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4019 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1132 21),Z2021,Z2863⟩,⟨⟨(R u79 Z343 79),Z4115,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1338 u92 92) u122 122),Z2250,Z3227⟩,⟨(R u12 Z576 12),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2415 79),Z3602⟩,⟨Z924,(R (R u100 Z1868 100) u116 116),(R Z2644 u116 116),Z3899⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4037,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1180,(R u100 Z2054 100),(R u57 Z2923 57)⟩,⟨⟨Z405,(R Z4131 u62 62),Z405,Z405⟩,(R u21 Z1462 21),(R u37 Z2290 37),Z3321⟩,⟨Z684,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨Z985,(R u101 Z1892 101),Z2753,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4070,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1217,(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,(R Z1522 u62 62),Z2347,Z3417⟩,⟨(R u12 Z789 12),Z1755,(R u57 Z2490 57),Z3745⟩,⟨(R u21 Z1057 21),(R Z1931 u166 166),Z2802,(R (R Z3959 u62 62) u78 78)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4088,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2169 u122 122),(R u57 Z3118 57)⟩,⟨⟨Z484,(R Z4163 u62 62),Z484,Z484⟩,(R u27 Z1560 27),Z2383,Z3505⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,(R Z2592 u122 122),Z3816⟩,⟨(R u21 Z1081 21),(R u37 Z1971 37),Z2838,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4007,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1105 85),(R u101 Z1987 101),Z2849⟩,⟨⟨Z262,Z4093,Z262,Z262⟩,(R Z1282 u91 91),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z512,(R u79 Z1582 79),Z2394,Z3522⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1846 100),Z2607,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4025 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1143 21),(R Z2033 u36 36),(R Z2882 u184 184)⟩,⟨⟨Z367,Z4120,Z367,Z367⟩,(R u27 Z1358 27),(R u100 Z2257 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z618,(R Z1653 u92 92),(R u79 Z2421 79),Z3613⟩,⟨Z934,(R u37 Z1875 37),Z2652,Z3905⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4043,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1196,(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z421 1),Z4136,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1490 85),(R u101 Z2316 101),Z3328⟩,⟨(R Z695 u142 142),Z1729,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689⟩,⟨(R Z1036 u92 92),(R u101 Z1901 101),(R Z2777 u62 62),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4075,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1225,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨⟨Z469,(R Z4152 u62 62),Z469,Z469⟩,Z1533,Z2356,Z3449⟩,⟨(R u12 Z794 12),Z1785,Z2548,Z3752⟩,⟨(R u85 Z1064 85),(R u101 Z1937 101),Z2812,Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4011,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z2853⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4097,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2205,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u12 Z521 12),(R u79 Z1589 79),(R Z2406 u15 15),Z3546⟩,⟨Z903,(R u100 Z1855 100),(R (R Z2616 u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4029 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1157 85),(R u100 Z2043 100),Z2901⟩,⟨⟨(R Z375 u136 136),Z4124,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u100 Z2266 100),(R Z3260 u128 128)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1657 u92 92) u128 128),(R u79 Z2427 79),Z3641⟩,⟨(R u27 Z956 27),(R u37 Z1880 37),(R u37 (R u21 Z2716 21) 37),Z3911⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4047,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1203 u20 20),(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1501,Z2325,Z3357⟩,⟨(R u79 Z772 79),(R Z1735 u36 36),(R Z2482 u128 128),Z3696⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1907 37),Z2792,(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1229,Z2152,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 Z473 12),Z4156,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1544,Z2367,Z3491⟩,⟨(R Z801 u15 15),(R u100 Z1796 100),(R (R Z2562 u58 58) u178 178),Z3757⟩,⟨(R u85 Z1069 85),Z1957,Z2823,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4015,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,Z2011,Z2858⟩,⟨⟨(R u79 Z334 79),Z4101,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1331,Z2220,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u79 Z551 79),Z1606,(R u79 Z2412 79),Z3598⟩,⟨Z921,(R (R u100 Z1865 100) u116 116),(R Z2641 u116 116),Z3871⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4033 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1169 85),(R u100 Z2049 100),(R Z2909 u128 128)⟩,⟨⟨Z402,Z4128,Z402,Z402⟩,(R u21 Z1456 21),(R u37 Z2281 37),Z3317⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1672 1) 37),Z2439,Z3649⟩,⟨Z972,(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101),Z3915⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4066,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1214,(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z449 65),Z4144,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1512,Z2340,Z3380⟩,⟨(R u79 Z776 79),(R u100 Z1752 100),(R Z2486 u128 128),Z3704⟩,⟨(R u21 Z1048 21),(R u37 Z1911 37),Z2796,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4085,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2166 u122 122),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z477,Z4160,Z477,Z477⟩,(R u27 Z1554 27),(R Z2379 u78 78),Z3500⟩,⟨Z830,(R u100 Z1800 100),(R (R Z2588 u116 116) u122 122),Z3810⟩,⟨(R u21 Z1077 21),(R u37 Z1961 37),Z2830,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4020 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),Z2025,Z2869⟩,⟨⟨(R u79 Z344 79),Z4116,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1339 u122 122),(R u100 Z2251 100),Z3231⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2416,Z3603⟩,⟨Z925,(R (R u100 Z1869 100) u116 116),(R Z2645 u116 116),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4039,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,(R u100 Z2055 100),(R u57 Z2924 57)⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,(R Z1470 u157 157),(R u37 Z2291 37),Z3322⟩,⟨Z687,(R u101 (R u65 Z1698 65) 101),(R (R Z2457 u44 44) u176 176),Z3665⟩,⟨(R Z988 u91 91),(R u101 Z1894 101),Z2765,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4071,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1219,Z2117,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z460 12),Z4148,(R u12 Z460 12),(R u12 Z460 12)⟩,(R Z1524 u62 62),(R Z2352 u62 62),Z3418⟩,⟨(R u12 Z790 12),Z1758,Z2511,Z3746⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),Z2803,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4089,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u57 (R u27 Z1251 27) 57),Z2170,(R Z3129 u62 62)⟩,⟨⟨Z495,Z4164,Z495,Z495⟩,Z1562,Z2385,Z3506⟩,⟨(R u21 (R u1 Z849 1) 21),Z1810,(R (R Z2593 u116 116) u122 122),Z3817⟩,⟨(R u21 Z1083 21),(R u37 Z1972 37),Z2839,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4008,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1106 85),(R u101 Z1988 101),Z2850⟩,⟨⟨(R Z270 u5 5),Z4094,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1288,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R u27 (R u12 Z515 12) 27),Z1583,Z2399,Z3524⟩,⟨Z883,(R u100 Z1848 100),Z2610,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4026 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1144 21),(R Z2034 u36 36),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z370,Z4121,Z370,Z370⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u100 Z2260 100),(R (R Z3237 u59 59) u191 191)⟩,⟨(R (R Z639 u5 5) u15 15),(R (R Z1654 u92 92) u128 128),(R u79 Z2424 79),Z3632⟩,⟨Z936,(R u37 Z1876 37),Z2658,Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4044,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1197,(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z429 u137 137),Z4137,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1493 85),(R u101 Z2317 101),Z3351⟩,⟨(R u79 Z751 79),Z1730,Z2465,Z3690⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 (R Z1904 u69 69) 101),(R Z2778 u62 62),(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4076,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1226,(R (R Z2142 u58 58) u170 170),(R u121 Z3037 121)⟩,⟨⟨(R u12 Z470 12),Z4153,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1537,Z2358,Z3473⟩,⟨(R u12 Z795 12),(R Z1786 u36 36),Z2551,Z3753⟩,⟨(R u85 Z1065 85),(R u101 Z1939 101),Z2813,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),(R u101 Z1998 101),Z2854⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4098,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2217,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u27 (R u12 Z522 12) 27),(R u79 Z1595 79),(R Z2408 u15 15),Z3547⟩,⟨(R Z904 u20 20),(R u100 Z1857 100),(R (R Z2618 u59 59) u179 179),Z3867⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4030 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1159 85),(R u100 Z2044 100),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R Z376 u136 136),Z4125,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1447,(R Z2272 u76 76),(R Z3261 u128 128)⟩,⟨(R u79 Z656 79),(R (R Z1658 u92 92) u128 128),(R u79 Z2428 79),Z3642⟩,⟨(R Z959 u20 20),(R u37 Z1882 37),(R u37 (R u21 Z2719 21) 37),Z3912⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4048 u62 62),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1204 u20 20),Z2086,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z441 65),Z4141,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1503,Z2329,Z3359⟩,⟨(R u79 Z773 79),(R u100 Z1749 100),Z2483,Z3697⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1908 37),Z2793,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1230,Z2156,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 Z474 12),Z4157,(R u12 Z474 12),(R u12 Z474 12)⟩,(R Z1547 u78 78),Z2369,Z3495⟩,⟨(R u79 Z811 79),(R u100 Z1797 100),(R (R Z2563 u58 58) u178 178),Z3765⟩,⟨(R u85 Z1073 85),Z1958,Z2824,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),Z2019,Z2859⟩,⟨⟨(R u79 Z335 79),Z4102,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1336 u92 92) u122 122),Z2221,Z3211⟩,⟨(R u79 Z556 79),Z1608,Z2413,Z3599⟩,⟨Z922,(R u100 Z1866 100),(R Z2642 u116 116),Z3872⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4035,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1170 85),(R u100 Z2050 100),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z403,Z4129,Z403,Z403⟩,(R u21 Z1458 21),(R u37 Z2284 37),Z3318⟩,⟨Z674,(R u37 (R u1 Z1677 1) 37),Z2444,Z3651⟩,⟨Z981,(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4068,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1215,(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1514,Z2342,Z3388⟩,⟨Z777,(R u100 Z1753 100),(R Z2487 u128 128),Z3706⟩,⟨(R u21 Z1050 21),(R u37 Z1912 37),Z2797,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4086,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u57 Z1242 57),(R Z2167 u122 122),Z3105⟩,⟨⟨Z478,Z4161,Z478,Z478⟩,Z1557,(R Z2380 u78 78),Z3501⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1801 100),(R (R Z2589 u116 116) u122 122),Z3811⟩,⟨(R u21 Z1078 21),(R u37 Z1969 37),Z2832,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4021 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),Z2026,Z2875⟩,⟨⟨(R Z349 u69 69),Z4117,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1340 u92 92) u122 122),Z2252,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1630 u64 64) u160 160),(R u79 Z2417 79),Z3608⟩,⟨Z929,(R (R u100 Z1870 100) u116 116),Z2646,Z3901⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1190,(R u100 Z2056 100),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z408 1),Z4133,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1475 85),(R Z2299 u173 173),Z3323⟩,⟨Z690,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666⟩,⟨Z1016,(R u101 Z1895 101),Z2766,(R (R Z3943 u20 20) u78 78)⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4072,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1221,Z2135,(R u121 Z3026 121)⟩,⟨⟨(R u12 Z462 12),Z4149,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1525 u62 62),(R Z2353 u62 62),Z3441⟩,⟨Z791,Z1763,(R u121 Z2516 121),Z3747⟩,⟨(R u85 Z1060 85),(R u101 Z1933 101),Z2804,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4090,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u121 Z1268 121),Z2181,(R u121 Z3132 121)⟩,⟨⟨Z505,(R Z4165 u62 62),Z505,Z505⟩,(R u27 Z1566 27),Z2387,Z3517⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,Z2594,Z3818⟩,⟨(R u21 Z1085 21),(R Z1983 u167 167),Z2840,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4009,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z2851⟩,⟨⟨(R Z272 u5 5),Z4095,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1296,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3193⟩,⟨(R u12 Z516 12),(R u79 Z1587 79),(R Z2404 u15 15),Z3525⟩,⟨Z901,(R u100 Z1851 100),Z2613,Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4027 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1154 u151 151),(R Z2036 u36 36),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z372,(R Z4122 u62 62),Z372,Z372⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2261,(R Z3258 u128 128)⟩,⟨(R (R Z640 u5 5) u15 15),(R (R Z1655 u92 92) u128 128),Z2425,Z3635⟩,⟨(R u27 Z953 27),(R u37 Z1878 37),Z2700,Z3908⟩⟩,⟨⟨⟨Z87,Z4045,Z87,Z87⟩,Z1198,(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1496,(R u101 Z2320 101),Z3352⟩,⟨(R u79 Z752 79),Z1732,Z2470,Z3691⟩,⟨(R Z1038 u116 116),Z1905,Z2790,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4077 u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1227,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨⟨(R u12 Z471 12),Z4154,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1539,Z2361,Z3488⟩,⟨(R u12 Z796 12),(R Z1787 u36 36),Z2557,Z3755⟩,⟨(R u85 Z1066 85),(R u101 Z1940 101),Z2814,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4013 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),(R u101 Z2000 101),Z2855⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4099 u62 62),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2218,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u27 Z528 27),(R u79 Z1599 79),Z2409,Z3550⟩,⟨(R Z906 u20 20),(R u100 Z1859 100),(R (R Z2619 u59 59) u179 179),Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4031 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1166 85),Z2045,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R Z378 u136 136),Z4126,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1449 21),Z2276,(R Z3262 u128 128)⟩,⟨(R u79 Z657 79),Z1659,Z2435,Z3644⟩,⟨Z968,(R u37 Z1885 37),(R u37 (R u21 Z2720 21) 37),Z3913⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4049,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1205 u20 20),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1506,Z2330,Z3375⟩,⟨(R u79 Z774 79),(R u100 Z1750 100),(R Z2484 u128 128),Z3701⟩,⟨(R u21 Z1044 21),(R u37 Z1909 37),Z2794,(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,Z1232,Z2161,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R u12 Z475 12),(R Z4158 u62 62),(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1550 u78 78),Z2372,Z3496⟩,⟨(R u79 Z812 79),(R u100 Z1798 100),(R (R Z2565 u58 58) u178 178),Z3767⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),Z2826,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4017 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1131 21),Z2020,Z2862⟩,⟨⟨Z336,Z4114,Z336,Z336⟩,(R (R Z1337 u92 92) u122 122),Z2222,Z3226⟩,⟨(R u12 Z566 12),Z1609,Z2414,Z3601⟩,⟨Z923,(R (R u100 Z1867 100) u116 116),(R Z2643 u116 116),(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4036,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1171 85),Z2051,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z404,Z4130,Z404,Z404⟩,(R u21 Z1461 21),(R u37 Z2287 37),Z3319⟩,⟨Z681,(R u37 (R u1 Z1678 1) 37),Z2450,Z3661⟩,⟨(R Z983 u91 91),(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101),Z3917⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4069,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1216,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨Z455,(R Z4146 u62 62),Z455,Z455⟩,Z1517,Z2344,Z3390⟩,⟨(R u12 Z788 12),(R u100 Z1754 100),Z2488,Z3742⟩,⟨(R u21 Z1052 21),(R u37 Z1913 37),Z2799,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4087,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u57 Z1245 57),(R Z2168 u122 122),(R u57 Z3117 57)⟩,⟨⟨Z479,Z4162,Z479,Z479⟩,(R u27 Z1558 27),Z2382,Z3503⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R (R Z2591 u116 116) u122 122),Z3814⟩,⟨(R u21 Z1080 21),(R u37 Z1970 37),Z2837,Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4023 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1141 21),Z2027,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z353,Z4118,Z353,Z353⟩,(R u27 Z1352 27),(R u100 Z2254 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2418 79),Z3610⟩,⟨Z930,(R u37 Z1873 37),Z2648,Z3903⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1191,Z2057,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z414 1),Z4134,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1481 85),(R u101 Z2304 101),Z3325⟩,⟨(R Z692 u142 142),(R u101 (R u65 Z1704 65) 101),(R (R Z2459 u64 64) u176 176),Z3668⟩,⟨Z1021,(R u101 Z1896 101),Z2769,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4073,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1222,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3027 121)⟩,⟨⟨(R u12 Z463 12),Z4150,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1527,(R Z2354 u62 62),Z3445⟩,⟨Z792,Z1765,Z2537,Z3749⟩,⟨(R u85 Z1061 85),(R u101 Z1934 101),Z2806,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4091,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 Z1271 121),Z2188,(R u121 Z3137 121)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4166,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u27 Z1571 27),Z2388,Z3519⟩,⟨(R u85 (R u65 Z868 65) 85),Z1817,Z2601,Z3820⟩,⟨(R u85 Z1103 85),(R u101 Z1985 101),Z2841,Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
