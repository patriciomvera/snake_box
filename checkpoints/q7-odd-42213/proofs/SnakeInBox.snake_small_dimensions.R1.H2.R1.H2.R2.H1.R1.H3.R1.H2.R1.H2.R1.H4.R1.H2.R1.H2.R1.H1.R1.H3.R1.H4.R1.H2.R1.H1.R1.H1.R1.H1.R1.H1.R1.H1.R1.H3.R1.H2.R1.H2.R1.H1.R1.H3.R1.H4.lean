import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2649786 : Store4 := (node (node (node (node (node (lf 155653) (lf 8389369933) (lf 1490998) (lf 155653)) (node (lf 3691323431) (lf 202317723697200) (lf 3691323431) (lf 3691323431)) (node (lf 34638307581975) (lf 3260675) (lf 34638307581975) (lf 34638307581975)) (node (lf 13826056326) (lf 3539285) (lf 13826056326) (lf 13826056326))) (node (node (lf 11208302727) (lf 23623090268) (lf 136351522422836) (lf 11208302727)) (node (lf 385069) (lf 1728691) (lf 385069) (lf 385069)) (node (lf 16711622837) (lf 3326235) (lf 16711622837) (lf 16711622837)) (node (lf 6375989319) (lf 3490145) (lf 6375989319) (lf 6375989319))) (node (node (lf 12147925139) (lf 196819964149798) (lf 136354743648356) (lf 12147925139)) (node (lf 11879702695) (lf 2056315) (lf 11879702695) (lf 11879702695)) (node (lf 16980091067) (lf 3506485) (lf 16980091067) (lf 16980091067)) (node (lf 1744981) (lf 3285391) (lf 1744981) (lf 1744981))) (node (node (lf 155037179535378) (lf 139104396091621) (lf 155037179535378) (lf 155037179535378)) (node (lf 12148170899) (lf 1139548160517701820) (lf 12148170899) (lf 12148170899)) (node (lf 21475328048) (lf 3547567) (lf 21475328048) (lf 21475328048)) (node (lf 999917878962176198) (lf 3539321) (lf 999917878962176198) (lf 999917878962176198)))) (node (node (node (lf 9798992004) (lf 16980353237) (lf 1966192) (lf 9798992004)) (node (lf 100617059377319) (lf 1007667) (lf 100617059377319) (lf 100617059377319)) (node (lf 1396149973036613654) (lf 3350935) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 22012280840) (lf 3473751) (lf 22012280840) (lf 22012280840))) (node (node (lf 11342520455) (lf 1876069) (lf 125356540198966) (lf 11342520455)) (node (lf 3288703013) (lf 2039929) (lf 3288703013) (lf 3288703013)) (node (lf 4228341811) (lf 3375401) (lf 4228341811) (lf 4228341811)) (node (lf 14966972615) (lf 3391845) (lf 14966972615) (lf 14966972615))) (node (node (lf 12147925125) (lf 132506789388457) (lf 138555109113976) (lf 12147925125)) (node (lf 7583703085) (lf 1007707) (lf 7583703085) (lf 7583703085)) (node (lf 1564735) (lf 3424567) (lf 1564735) (lf 1564735)) (node (lf 1531270608053633044) (lf 3457393) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 29140078370853) (lf 1957999) (lf 29140078370853) (lf 29140078370853)) (node (lf 1482805) (lf 210014908956734) (lf 1482805) (lf 1482805)) (node (lf 6778691653) (lf 3457353) (lf 6778691653) (lf 6778691653)) (node (lf 1108007568553951430) (lf 3391869) (lf 1108007568553951430) (lf 1108007568553951430)))) (node (node (node (lf 13221666949) (lf 778331) (lf 100066832859176) (lf 13221666949)) (node (lf 22542605918217) (lf 1666398938913718322) (lf 22542605918217) (lf 22542605918217)) (node (lf 1107989974287311014) (lf 3547567) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1794253) (lf 3440987) (lf 1794253) (lf 1794253))) (node (node (lf 1812127763) (lf 1603340847750348836) (lf 117661971955796) (lf 1812127763)) (node (lf 7315365933) (lf 3080313) (lf 7315365933) (lf 7315365933)) (node (lf 4094124085) (lf 3522857) (lf 4094124085) (lf 4094124085)) (node (lf 5704933395) (lf 3539301) (lf 5704933395) (lf 5704933395))) (node (node (lf 117110136283269) (lf 1941613) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030849705) (lf 2072701) (lf 132503030849705) (lf 132503030849705)) (node (lf 516143) (lf 3391803) (lf 516143) (lf 516143)) (node (lf 972894631594852500) (lf 3391859) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 99517145063557) (lf 7584211023) (lf 99517145063557) (lf 99517145063557)) (node (lf 1387141674136125460) (lf 17249042680) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 125358017388676) (lf 3244363) (lf 125358017388676) (lf 125358017388676)) (node (lf 16711885013) (lf 3383707) (lf 16711885013) (lf 16711885013)))) (node (node (node (lf 4764803079) (lf 6376087639) (lf 138549740404776) (lf 4764803079)) (node (lf 1333091880732491784) (lf 2023603) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12416639145) (lf 3227927) (lf 12416639145) (lf 12416639145)) (node (lf 14832771277) (lf 3375457) (lf 14832771277) (lf 14832771277))) (node (node (lf 46732801122323) (lf 1062977070778040484) (lf 138552693194836) (lf 46732801122323)) (node (lf 4228259887) (lf 1153058410315186360) (lf 4228259887) (lf 4228259887)) (node (lf 8389107765) (lf 3326251) (lf 8389107765) (lf 8389107765)) (node (lf 14698586323) (lf 3457383) (lf 14698586323) (lf 14698586323))) (node (node (lf 1252047976952643590) (lf 68726792429645) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 3691405331) (lf 1711436585126035516) (lf 3691405331) (lf 3691405331)) (node (lf 12819316910) (lf 3408193) (lf 12819316910) (lf 12819316910)) (node (lf 1540282755446358038) (lf 3424633) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 810742502202318980) (lf 1974385) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 846777897163571348) (lf 3187075) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 712775) (lf 3391829) (lf 712775) (lf 712775)) (node (lf 6241869909) (lf 3506559) (lf 6241869909) (lf 6241869909))))) (node (node (node (node (lf 141838207991812) (lf 12839492372788973043788) (lf 1736788) (lf 141838207991812)) (node (lf 3691372583) (lf 9445818464107210014928) (lf 3691372583) (lf 3691372583)) (node (lf 1396149973036711974) (lf 3293443) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 4765294601) (lf 3359063) (lf 4765294601) (lf 4765294601))) (node (node (lf 13355786375) (lf 2883678) (lf 138550545711156) (lf 13355786375)) (node (lf 163831125229612) (lf 16712130775) (lf 163831125229612) (lf 163831125229612)) (node (lf 16711622825) (lf 3178789) (lf 16711622825) (lf 16711622825)) (node (lf 7449731143) (lf 3514795) (lf 7449731143) (lf 7449731143))) (node (node (lf 12147925139) (lf 196819158614054) (lf 138553766936676) (lf 12147925139)) (node (lf 12819226791) (lf 1024123) (lf 12819226791) (lf 12819226791)) (node (lf 12685058221) (lf 3522869) (lf 12685058221) (lf 12685058221)) (node (lf 51132995510293) (lf 3375473) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 12550627475) (lf 139104396091597) (lf 12550627475) (lf 12550627475)) (node (lf 12550856883) (lf 1153060608667254972) (lf 12550856883) (lf 12550856883)) (node (lf 1613893) (lf 3375433) (lf 1613893) (lf 1613893)) (node (lf 1108007568621101266) (lf 3187075) (lf 1108007568621101266) (lf 1108007568621101266)))) (node (node (node (lf 1409359877) (lf 16980353229) (lf 2031736) (lf 1409359877)) (node (lf 96218610196615) (lf 811091) (lf 96218610196615) (lf 96218610196615)) (node (lf 855785096552530086) (lf 3416479) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 22012264456) (lf 3490135) (lf 22012264456) (lf 22012264456))) (node (node (lf 11342520453) (lf 1603340847750594628) (lf 131953610063926) (lf 11342520453)) (node (lf 4094042157) (lf 3080313) (lf 4094042157) (lf 4094042157)) (node (lf 94905178124558541550665754) (lf 3408169) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728595) (lf 3424613) (lf 1728595) (lf 1728595))) (node (node (lf 14295670933) (lf 136904835899561) (lf 14295670933) (lf 14295670933)) (node (lf 401449) (lf 1007675) (lf 401449) (lf 401449)) (node (lf 516155) (lf 3473719) (lf 516155) (lf 516155)) (node (lf 1531274456545656852) (lf 3482023) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 55528894308389) (lf 925807) (lf 55528894308389) (lf 55528894308389)) (node (lf 29140480991253) (lf 210014103650366) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704818693) (lf 3490121) (lf 5704818693) (lf 5704818693)) (node (lf 136903762043093) (lf 3416479) (lf 136903762043093) (lf 136903762043093)))) (node (node (node (lf 13221798021) (lf 6376054863) (lf 125355600674856) (lf 13221798021)) (node (lf 1333091880732508196) (lf 2056439) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 101717107974313) (lf 3383707) (lf 101717107974313) (lf 101717107974313)) (node (lf 14631420108) (lf 3178845) (lf 14631420108) (lf 14631420108))) (node (node (lf 3422740499) (lf 128108474179749) (lf 125358553464916) (lf 3422740499)) (node (lf 12684992677) (lf 3080313) (lf 12684992677) (lf 12684992677)) (node (lf 8389107771) (lf 3162411) (lf 8389107771) (lf 8389107771)) (node (lf 6107619411) (lf 3359079) (lf 6107619411) (lf 6107619411))) (node (node (lf 47832446984211) (lf 68727060930661) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691421747) (lf 1711436586065690716) (lf 3691421747) (lf 3691421747)) (node (lf 4228341815) (lf 3178813) (lf 4228341815) (lf 4228341815)) (node (lf 990909030104334484) (lf 3252619) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 125906229469349) (lf 7584210991) (lf 125906229469349) (lf 125906229469349)) (node (lf 1387137825643986964) (lf 17249042672) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1630279) (lf 3293515) (lf 1630279) (lf 1630279)) (node (lf 104576584825608357357961242) (lf 3408255) (lf 104576584825608357357961242) (lf 104576584825608357357961242)))) (node (node (node (lf 2617434119) (lf 6376054863) (lf 100067638165556) (lf 2617434119)) (node (lf 8560118009301034123428) (lf 2056403) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 136901614297257) (lf 3277079) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832738501) (lf 3408225) (lf 14832738501) (lf 14832738501))) (node (node (lf 46732801122309) (lf 1044961022799544484) (lf 136353804124246) (lf 46732801122309)) (node (lf 7449485359) (lf 1153058410315055288) (lf 7449485359) (lf 7449485359)) (node (lf 8389107757) (lf 3227955) (lf 8389107757) (lf 8389107757)) (node (lf 14295916691) (lf 3506535) (lf 14295916691) (lf 14295916691))) (node (node (lf 1777849) (lf 68726792429613) (lf 1777849) (lf 1777849)) (node (lf 11289668611578937106450) (lf 1153060609606910172) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 175926021685296) (lf 3440961) (lf 175926021685296) (lf 175926021685296)) (node (lf 1540278906820018198) (lf 3449251) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 1368103) (lf 62129856946225) (lf 1368103) (lf 1368103)) (node (lf 828761849185206420) (lf 3195139) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5839052807) (lf 3424597) (lf 5839052807) (lf 5839052807)) (node (lf 8389369947) (lf 3539327) (lf 8389369947) (lf 8389369947))))) (node (node (node (node (lf 1106053) (lf 14832853205) (lf 1753174) (lf 1106053)) (node (lf 3691307015) (lf 1007715) (lf 3691307015) (lf 3691307015)) (node (lf 1396149973036711958) (lf 3318163) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 22012280900) (lf 3408215) (lf 22012280900) (lf 22012280900))) (node (node (lf 2751537159) (lf 2883676) (lf 116560447045686) (lf 2751537159)) (node (lf 12483674284) (lf 16712130743) (lf 12483674284) (lf 12483674284)) (node (lf 4228358203) (lf 3309861) (lf 4228358203) (lf 4228358203)) (node (lf 14027448519) (lf 3539297) (lf 14027448519) (lf 14027448519))) (node (node (lf 1482901) (lf 196819963920422) (lf 136355548954736) (lf 1482901)) (node (lf 7583703087) (lf 8389615707) (lf 7583703087) (lf 7583703087)) (node (lf 16980091061) (lf 3359031) (lf 16980091061) (lf 16980091061)) (node (lf 1531274456545771588) (lf 3408241) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 1810621) (lf 139104396091565) (lf 1810621) (lf 1810621)) (node (lf 12282388627) (lf 210014909087838) (lf 12282388627) (lf 12282388627)) (node (lf 5704884293) (lf 3408201) (lf 5704884293) (lf 5704884293)) (node (lf 1108004270019068102) (lf 3219847) (lf 1108004270019068102) (lf 1108004270019068102)))) (node (node (node (lf 2483101701) (lf 1826911) (lf 2064508) (lf 2483101701)) (node (lf 100616656707719) (lf 811059) (lf 100616656707719) (lf 100616656707719)) (node (lf 1107989974287311026) (lf 3449251) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 181425459019852) (lf 3539287) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 1543675923) (lf 1603340847750594596) (lf 136351656640566) (lf 1543675923)) (node (lf 7315267629) (lf 3080313) (lf 7315267629) (lf 7315267629)) (node (lf 12819341499) (lf 3424553) (lf 12819341499) (lf 12819341499)) (node (lf 5839167571) (lf 3457381) (lf 5839167571) (lf 5839167571))) (node (node (lf 12147925125) (lf 136905372803241) (lf 12147925125) (lf 12147925125)) (node (lf 7583703081) (lf 16980599003) (lf 7583703081) (lf 7583703081)) (node (lf 4228309039) (lf 3506487) (lf 4228309039) (lf 4228309039)) (node (lf 990910679573217476) (lf 3506545) (lf 990910679573217476) (lf 990910679573217476))) (node (node (lf 10773348923201055662084) (lf 7584211023) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 33538661720085) (lf 1720442135247568958) (lf 33538661720085) (lf 33538661720085)) (node (lf 6778560517) (lf 3539273) (lf 6778560517) (lf 6778560517)) (node (lf 14564384981) (lf 3441021) (lf 14564384981) (lf 14564384981)))) (node (node (node (lf 1105927) (lf 778327) (lf 131952670539816) (lf 1105927)) (node (lf 1333088032240467976) (lf 2023651) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12416639157) (lf 3178773) (lf 12416639157) (lf 12416639157)) (node (lf 6241755205) (lf 3293533) (lf 6241755205) (lf 6241755205))) (node (node (lf 945853788618653843) (lf 130307497435301) (lf 131955623329876) (lf 945853788618653843)) (node (lf 1433647) (lf 3080313) (lf 1433647) (lf 1433647)) (node (lf 68723570860085) (lf 3244331) (lf 68723570860085) (lf 68723570860085)) (node (lf 5839151123) (lf 3408231) (lf 5839151123) (lf 5839151123))) (node (node (lf 47832446984199) (lf 68727060930637) (lf 47832446984199) (lf 47832446984199)) (node (lf 3959857203) (lf 1711436586065690684) (lf 3959857203) (lf 3959857203)) (node (lf 4228309039) (lf 3350935) (lf 4228309039) (lf 4228309039)) (node (lf 1761367) (lf 3375481) (lf 1761367) (lf 1761367))) (node (node (lf 125905424130181) (lf 909391) (lf 125905424130181) (lf 125905424130181)) (node (lf 1387141674136010772) (lf 17249009904) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 5839118407) (lf 3342667) (lf 5839118407) (lf 5839118407)) (node (lf 14967087323) (lf 3441023) (lf 14967087323) (lf 14967087323)))) (node (node (node (lf 4764917767) (lf 14967062734) (lf 125356405981236) (lf 4764917767)) (node (lf 8560118005452542083208) (lf 2056371) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16711622839) (lf 3293463) (lf 16711622839) (lf 16711622839)) (node (lf 15906480325) (lf 3440993) (lf 15906480325) (lf 15906480325))) (node (node (lf 1243022085866012676) (lf 7449665575) (lf 138552827412566) (lf 1243022085866012676)) (node (lf 4228243495) (lf 1121531562716496056) (lf 4228243495) (lf 4228243495)) (node (lf 11658900734477227950124) (lf 3375413) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 14698602707) (lf 3178861) (lf 14698602707) (lf 14698602707))) (node (node (lf 118759605043336) (lf 13429734148748914294828) (lf 118759605043336) (lf 118759605043336)) (node (lf 12282405043) (lf 1153060609606910140) (lf 12282405043) (lf 12282405043)) (node (lf 21475344444) (lf 3506497) (lf 21475344444) (lf 21475344444)) (node (lf 1540282755446259734) (lf 3473785) (lf 1540282755446259734) (lf 1540282755446259734))) (node (node (lf 30239724216359) (lf 202317723713644) (lf 30239724216359) (lf 30239724216359)) (node (lf 846776247694688404) (lf 3227907) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 581639) (lf 3473749) (lf 581639) (lf 581639)) (node (lf 6241820749) (lf 1376296) (lf 6241820749) (lf 6241820749))))) (node (node (node (node (lf 1204359) (lf 14832804045) (lf 1867876) (lf 1204359)) (node (lf 10846928735012546469894) (lf 1007699) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1396146124410372118) (lf 3326211) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 180324605132808) (lf 3424599) (lf 180324605132808) (lf 180324605132808))) (node (node (lf 335881) (lf 827491) (lf 117659958689846) (lf 335881)) (node (lf 1417261) (lf 16577650871) (lf 1417261) (lf 1417261)) (node (lf 4094124083) (lf 3227943) (lf 4094124083) (lf 4094124083)) (node (lf 14966989007) (lf 3375461) (lf 14966989007) (lf 14966989007))) (node (node (lf 1745045) (lf 136905372803301) (lf 138554572243056) (lf 1745045)) (node (lf 3288703017) (lf 8389615675) (lf 3288703017) (lf 3288703017)) (node (lf 16980091053) (lf 3408183) (lf 16980091053) (lf 16980091053)) (node (lf 1531274456545771540) (lf 3441009) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 1351717) (lf 139104127590573) (lf 1351717) (lf 1351717)) (node (lf 12550824083) (lf 210014909087806) (lf 12550824083) (lf 12550824083)) (node (lf 6778626117) (lf 3424585) (lf 6778626117) (lf 6778626117)) (node (lf 1108007568621101254) (lf 3375485) (lf 1108007568621101254) (lf 1108007568621101254)))) (node (node (node (lf 2483200005) (lf 6376087639) (lf 98967321215016) (lf 2483200005)) (node (lf 1384489) (lf 679987) (lf 1384489) (lf 1384489)) (node (lf 1107986675685277862) (lf 3514795) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1695949) (lf 3391835) (lf 1695949) (lf 1695949))) (node (node (lf 1812111379) (lf 1603336999258325028) (lf 138550679928886) (lf 1812111379)) (node (lf 4094009381) (lf 3080313) (lf 4094009381) (lf 4094009381)) (node (lf 1548349) (lf 3457321) (lf 1548349) (lf 1548349)) (node (lf 6107603027) (lf 3506533) (lf 6107603027) (lf 6107603027))) (node (node (lf 14295670933) (lf 131957033566376) (lf 14295670933) (lf 14295670933)) (node (lf 925745) (lf 16980598971) (lf 925745) (lf 925745)) (node (lf 516151) (lf 3522871) (lf 516151) (lf 516151)) (node (lf 990910679573217428) (lf 3539313) (lf 990910679573217428) (lf 990910679573217428))) (node (node (lf 99517413531813) (lf 7584210991) (lf 99517413531813) (lf 99517413531813)) (node (lf 1387141674136125476) (lf 141304224751857) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 116561924366468) (lf 3162443) (lf 116561924366468) (lf 116561924366468)) (node (lf 16711885015) (lf 3359103) (lf 16711885015) (lf 16711885015)))) (node (node (node (lf 1543577607) (lf 778319) (lf 136350717116456) (lf 1543577607)) (node (lf 1333091880732508168) (lf 2023635) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 136901614297269) (lf 3211543) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315628109) (lf 3318163) (lf 7315628109) (lf 7315628109))) (node (node (lf 1220629) (lf 1062977070778040516) (lf 136353669906516) (lf 1220629)) (node (lf 3288719399) (lf 1153058410315186392) (lf 3288719399) (lf 3288719399)) (node (lf 4094074925) (lf 3309867) (lf 4094074925) (lf 4094074925)) (node (lf 14430150867) (lf 3424615) (lf 14430150867) (lf 14430150867))) (node (node (lf 1252030384766599174) (lf 68727060930605) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 3959873587) (lf 1711436586065559612) (lf 3959873587) (lf 3959873587)) (node (lf 105015844192430) (lf 3375425) (lf 105015844192430) (lf 105015844192430)) (node (lf 1540282755446358086) (lf 3408249) (lf 1540282755446358086) (lf 1540282755446358086))) (node (node (lf 125906229436549) (lf 909359) (lf 125906229436549) (lf 125906229436549)) (node (lf 846777897163571364) (lf 3162371) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 647239) (lf 3375445) (lf 647239) (lf 647239)) (node (lf 1810525) (lf 3473791) (lf 1810525) (lf 1810525)))) (node (node (node (lf 4765048839) (lf 23623090268) (lf 131953475846196) (lf 4765048839)) (node (lf 8560118009301034107016) (lf 1859763) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12416622761) (lf 3293467) (lf 12416622761) (lf 12416622761)) (node (lf 1695823) (lf 3473761) (lf 1695823) (lf 1695823))) (node (node (lf 1243039678052057092) (lf 196819964149830) (lf 131956697071716) (lf 1243039678052057092)) (node (lf 7449600047) (lf 1153058409375531192) (lf 7449600047) (lf 7449600047)) (node (lf 12685107381) (lf 3391797) (lf 12685107381) (lf 12685107381)) (node (lf 14430134419) (lf 3309933) (lf 14430134419) (lf 14430134419))) (node (node (lf 155035032051730) (lf 13429788191944442740780) (lf 155035032051730) (lf 155035032051730)) (node (lf 12550840499) (lf 1153060609606779068) (lf 12550840499) (lf 12550840499)) (node (lf 21475344432) (lf 3522881) (lf 21475344432) (lf 21475344432)) (node (lf 9076798002144061571270) (lf 3506553) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 30239321546759) (lf 202317723713584) (lf 30239321546759) (lf 30239321546759)) (node (lf 846777897163456660) (lf 3252619) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5839118407) (lf 3490133) (lf 5839118407) (lf 5839118407)) (node (lf 8389369941) (lf 1474612) (lf 8389369941) (lf 8389369941))))))
set_option maxRecDepth 65536 in
private def p2649786 : Prog := (q (q (q (q (q (q (q (q (q (w 0x442225c17903ad 0x432085c10b0532 0xb0c174411181ba 0x113e0d681d8889b) (w 0xea2228c28705d1 0x114e1e283a987d6 0xd8c22ac3f10705 0x11661f8834488af)) (q (w 0xe6c22dc3eb07d1 0x117e11082d308bb 0x412230c26b05cd 0xfd41a682e90512) (w 0xe1c1c5830d061e 0x1196069810488c7 0x39607380e502ad 0xf9c073c3f107dd))) (q (q (w 0x78414b81e682af 0xb4c22d83c483c3 0xa1417641e784fa 0x108c130841c85db) (w 0xa4c16d4467883e 0xfbc1f883d488d3 0xf64158446b855e 0x11be1ce846d861a)) (q (w 0x11c61c183f106ed 0xd62176c2ed047d 0xfc41cc447387d6 0x88c23bc3ef08eb) (w 0x11ee23881c888f3 0x11f608f8121082d 0xd5c18983ef05d1 0xee41e5838887df)))) (q (q (q (w 0x1206145822e88ff 0xe6c241c3eb06f1 0x11d623a8382890b 0xcfa1d0c3a30741) (w 0x2c079447388e6 0x12261ed837a890f 0xdfc187834101e5 0xc2c1cd82248683)) (q (w 0xf5c158437f86f2 0x103c09184208917 0x53c174447d88fa 0xd6a247c2c3091b) (w 0x15a236c15f08da 0x11641ab4057862e 0x124e02283fe8923 0xc7224ac29901f1))) (q (q (w 0x11bc1114305860a 0xcdc1cb8372863b 0x3e2237c0a3031a 0xc2419c449781c2) (w 0x6dc0e743398146 0x126e22881d68933 0xb7a24ec28d045d 0xf4c18c449f828a)) (q (w 0x128610481ce8633 0xb8a251c3eb067d 0x722105c20b04c6 0xf2c1be42638682) (w 0x8bc0e48341875a 0x3740a280f8894b 0xdfe1bf81ca894f 0xba21d9c3f10765))))) (q (q (q (q (w 0xcdc05144a98592 0x12ae22881d8866f 0x572256c2a7021d 0xf6c1f644af8922) (w 0xd640a7815c8963 0x34c078833f0616 0x12d616182d68967 0x106a25bc2c305a9)) (q (w 0x40a25cc11d0242 0x12bc08144bb829e 0xfac19544af829e 0x3340778093067e) (w 0xf6c1ad433f80d6 0x8540eb432d865a 0x12fe1898383097b 0xc3c1fa838b0935))) (q (q (w 0x40c1a4834d061a 0xe1a187c14f042a 0x75c1fa838787b6 0xa24147848d0937) (w 0xd9a187c215061e 0x6241ce836787b6 0xd22246c223073b 0xbf21a4c3f507b6)) (q (w 0xc19a84c187a6 0xc26083708987 0x117416b44c1831a 0x34c077445d844a) (w 0x131e25f8376898b 0x40a264c28d0205 0x51c05244cb81a6 0x1ac11741418282)))) (q (q (q (w 0x133623b82e8828f 0xf9a183c309060d 0xe8c1c5430988aa 0x125a267c34d0717) (w 0x1ac04944978086 0xc4c1cc822089a3 0x6b4189c1d70706 0x53c26544d383fe)) (q (w 0x3c4239815c89ab 0x133e267810689af 0x4e426cc25705a9 0xdae1d1836a89b7) (w 0x71213dc27b05a9 0x12241f643a382d2 0xbfc17e80028913 0xc341bd81c685fb))) (q (q (w 0x6b426381c685ff 0xdee10a8404861b 0x10a2263c1690839 0xc4419844dd82d2) (w 0xd3e188834e8663 0x28a188c3110685 0xcd405143438986 0xdc61b8818c866b)) (q (w 0x50e0a1813f0149 0xfa40e2828705ad 0xf22185c30b06f2 0xe7e1cf83c98796) (w 0x6121f4c2250502 0xa7407e44c382d2 0xea41b244df893e 0x134606684d089c3)))))) (q (q (q (q (q (w 0x4421b4c3cb06d1 0x99c11c44e3822e 0x13960fe81c484cf 0xbde17c82f70005) (w 0x12f217cc3cb065d 0x854269432f835a 0xc4e10a831289a7 0x56223ac4750445)) (q (w 0x7c415e406380c6 0xd141f8832889cf 0xd160db81e28653 0x48415e44e983e2) (w 0x13b610a848e89d7 0xb6616c84890389 0xfc41d344ef82d2 0xfc60f582bc874f))) (q (q (w 0xed2278c26b05c9 0x9dc23743b587d6 0xa2c12144f384ea 0x115e22b818689eb) (w 0xeaa27bc285047d 0x94416e43ab87b6 0xee61e583b889f3 0xb521bcc3b506f1)) (q (w 0xf2c1d643b584a6 0xf2e02280fe875b 0xdc16f829d01f1 0x13ee0e281c903ee) (w 0x19c14e84f90461 0xf6227cc0ff01f2 0xb0c15582d70962 0x77422a83d487b3)))) (q (q (q (w 0x1132258c1790556 0x98416e446b88d6 0x13f6135843485bb 0x76c11783a70705) (w 0xe0e113817902d2 0x3da1d3c04b03a1 0xa7c07d44ff853e 0xe9e0db83a6853f)) (q (w 0x62a183c3070005 0x4b40ac4501804e 0x56603b80fa825b 0x37408880c3021d) (w 0x140e1ea82aa8187 0x4b608880c30259 0x141603d81490215 0x90a1afc36106bd))) (q (q (w 0x3e21b0c179044e 0xeda283c0dd025a 0x5a422143b787b6 0x138e15284e287b7) (w 0xe9a1f8c2a307e1 0xc0c00143a783da 0xbee17d80028607 0x28a001c3010005)) (q (w 0xcec06d40a38666 0x4ae1a8812a81b7 0x632180c36f0319 0xdd40c6433386e6) (w 0xcee1c781f2831b 0xa420f9c39103e5 0xfac095429187a2 0xcee1f5833a8257))))) (q (q (q (q (w 0x28a148c3eb0521 0xf8c18040a387c6 0xbee1f282fa8603 0x36a193c3d3064d) (w 0xf0400140db87a6 0xc7e1cb831e8007 0xc0a1a8c3970729 0xe5c1994303872e)) (q (w 0xc861aa83208667 0xea4035849d01dd 0x9ac20f43558946 0x3fc033822e86df) (w 0x72c0e280370516 0x12a21b9c4830752 0xc403043758422 0x18614e82e08063))) (q (q (w 0x4f605183530279 0x97e19983bf04bd 0xf721a9c4770441 0x71215ac2b505f2) (w 0x844110438f83f2 0xe4c101439183f2 0x20412143018602 0xe5616382d68727)) (q (w 0xe5e05c80bb05cd 0x36e09480db0669 0xe52094c28d0485 0x7412143958266) (w 0xf4611383c18036 0x88a1e9c25105b5 0x4c00443dd842e 0xad615a809687c7)))) (q (q (q (w 0x9721f2c2cb05cd 0x25a1dfc333077e 0x89204bc15f065a 0xfbc0ae432d873a) (w 0xfae0aa8336873b 0x73c0e8819b02e1 0x12761a9844c87df 0xcca240c4810389)) (q (w 0xdc2254c2170422 0xe3a284c2170422 0x7ac0e7438f835e 0x7fc110450b836e) (w 0x143e0ff842e8a1b 0xc2e1b9812f0615 0x14461108485038d 0x144e110847705c9))) (q (q (w 0x1456027814301f1 0x8aa28bc4770899 0x5c20b3c16704b2 0x20c0814519833a) (w 0x7bc15d4083829a 0xe841ef451b8546 0x147e02280f88a3b 0x79e13582c303cd)) (q (w 0xbaa16dc26105b5 0xc2c245452187f2 0xf2413f448b82d2 0x12360bc848c8a47) (w 0x14961cc845503b1 0x43e087802100b9 0x112a292c5250441 0x6a40c0452788aa))))))) (q (q (q (q (q (q (w 0x6fc0f281e30303 0x5dc11f41bf8546 0xe7c112452984da 0x13d4225452b84fe) (w 0x11541d9807b09eb 0xaac0a483d50216 0x1482296c17908d6 0x1486225826b0716)) (q (w 0x11c622584710745 0xae2297c17909a5 0x6dc0f24531848e 0x14c617785308a67) (w 0x8fa110c4cd0441 0x11a4298447f88fe 0x5a4252446984c2 0x11641ea44cd844e))) (q (q (w 0x34c0784535855e 0x14e60a781048a6f 0x3fc07c80e107c5 0x53c23143e383a6) (w 0x9ec1734463842a 0x47c03980fe84f7 0x14f611a81d28a77 0x79229fc3110761)) (q (w 0x7420d4c1e30352 0x57a2a0c1cf0336 0xa8c27445438196 0x8ac229827c89d3) (w 0x14e6069853888a7 0x1282187c081061d 0x6dc0f684a1808e 0x151e0a7815a8a8b)))) (q (q (q (w 0x78a26cc13b09b1 0x33413f41bd837a 0x152623c82ea83c7 0x1262285c0470a15) (w 0xaf224cc04b03da 0x7dc1e9454b823a 0xbbc15c422b8456 0x15360fa821c87a7)) (q (w 0x3ea2a7c2a10219 0x64410e404b8096 0xa9408e84e68323 0xd1615383448aa3) (w 0x106039804101f5 0xa9c12381ef0a95 0x1cc06f80f68a97 0x5e4048818681ef))) (q (q (w 0xb0c22f455386c2 0x4c03c445f83fe 0x1e611c82370166 0x2ce0ff82c30a25) (w 0x144e01c803b060d 0x14b21c1c1ad0705 0x14d425d452d842a 0x133e26781d88a6b)) (q (w 0x5ba28dc1210a35 0x834278419d833a 0x139c14c804a8aab 0xb0c10a82e489cf) (w 0x15660fe82248aaf 0x142a2adc215043d 0x6dc250455d83ee 0x5ba0f5c1eb0abf))))) (q (q (q (q (w 0xbbc23445618026 0x10608f804088d3 0x6fa273c12109cd 0x3840204007800e) (w 0x6fe10a85208083 0x14860fc81fd0319 0x14f20a3c227028d 0xb7c17184df0536)) (q (w 0x14f602781450412 0xa6c0e980130a31 0x51424f84df05c6 0xd0a14dc209009e) (w 0x2e4092802d0782 0x41c04980f301de 0xd3c19883110996 0x3ba05cc08101a6))) (q (q (w 0xc4405c80930156 0x121c04080d30662 0x8ba055c0d30622 0x25405583b10306) (w 0x2ae11380810486 0xb94058812509e5 0xcec1fc82d3089a 0x113c1c2838b08b6)) (q (w 0xbe0d68053005e 0x1134058812507d5 0xe2c22d83f905a6 0xc0c22580b9870a) (w 0x17c0f9410780aa 0xef412e82710666 0x2c409281550146 0xc7c169844d05ca)))) (q (q (q (w 0xe1c05c845b07f2 0x41c22783850716 0x5ac0b481ad005e 0xddc16b81c702ca) (w 0xbe0d6852707ce 0xbc0e2852706ed 0x46c15c402f835a 0x9341e9405f854a)) (q (w 0x41e1bc83608173 0x15820aac553045d 0x11a411b82390336 0x93402f418384c2) (w 0x3cc29f822e83e7 0x97626482408487 0x4e009823302e1 0x89c119c179047d))) (q (q (w 0xc7e08f851e85a7 0xcee155851d0449 0xf617b83150079 0xd0e0698139095d) (w 0xde602980550079 0x1621d8c47909e1 0xef608281030036 0xf0615182ef056d)) (q (w 0xf9e0f881ed0875 0x10d21f5c1ef0861 0xbbc0f9443b83e2 0xaa41f383ea83e7) (w 0x11e6289818c87d7 0xc9603683030649 0x21e19a8327010d 0x612193c21506a5)))))) (q (q (q (q (q (w 0x964237435382ea 0x30e08a80c284b3 0x3bc078800f0649 0x15e17d8056864b) (w 0x126024811502b1 0xba0acc1650981 0x132a017c2c3042a 0x6b40df44878102)) (q (w 0x12be1618460893f 0x77212bc25708dd 0xd2264c21508c6 0x2c4116403580c6) (w 0x4dc19c4063815e 0x114422540af8262 0x56a058c45501ce 0x4a425d422d88e6))) (q (q (w 0xecc1f0834f0102 0x5a40a3412987aa 0x11ce0bc84f4828f 0x11ca02bc03900ad) (w 0x582239c4550766 0xecc11940ed81da 0x88c1d88399050a 0xd0a26fc21504d6)) (q (w 0xb419243438102 0x34c24380f1020a 0x135426c83b5010a 0xc441a782c30272) (w 0x12bc1f9845b07f6 0x5c40e64085829e 0x112c145823282e3 0x155c1fa8387076e)))) (q (q (q (w 0x12241d141cd842a 0x122624d84f0876b 0xfd414583b70465 0x5e413584f10912) (w 0x126e0b481c88913 0xb92245c1ff0915 0x75a26cc21704ea 0x8660bc81b30432)) (q (w 0xbf21f2c14b07c9 0x4d416a41b5836a 0x3240ad4135858e 0x6860d0818489eb) (w 0x14760a8814b066d 0x8340f081730251 0x149e14282408a3f 0x2f605e80bf0481))) (q (q (w 0xe1de80030635 0xb5205fc03b05f9 0x7c04a424184b6 0x11540d6844a85ab) (w 0xb9a158c2b107aa 0x4ec120431b829e 0x11408a84a68277 0x5ac0ba84c08483)) (q (w 0x15e01d805682eb 0xba40d182c90319 0x4040ad41a385d6 0x5940bd817485d3) (w 0xb5600c82d482eb 0x76c00d80170129 0x854158401785aa 0x5ec0128186812b))))) (q (q (q (q (w 0x76e113822e82f7 0x78a158c2410801 0x2a40ad42d584d6 0xcda0adc0ef064a) (w 0x8c2192c131026e 0x5ac0ac423184a2 0x6b410a844a82b3 0x5e422b81d682d7)) (q (w 0xc6e073831a866f 0x102a22bc39f04fd 0x4b418f44a7812a 0x4b625382a501ba) (w 0x5240f9849f083d 0xc7c2978422863f 0x42c04a812d0842 0xeec1c5832e863f))) (q (q (w 0xdbc03d8179048a 0x108c04a842103e6 0x1ee096831f0a5e 0x1ec08d81130841) (w 0x34404f407b812a 0x854231844e825b 0xc7e0a283ca848b 0x8e21ddc26b09ed)) (q (w 0x2921e5c2610492 0x66c0b7426784ce 0x3dc27f826682df 0x27404f80c1028a) (w 0x66e1da82d681ef 0xb14163825b04b1 0x50c0cd84ef016a 0x66e02280ff025e)))) (q (q (q (w 0xd4c0cd806703b5 0xdf41d6830b06ca 0x13740ff81ad0746 0x66e114807b085e) (w 0x123a096c24d0259 0x7fc017415782ae 0x220edc19b005f 0x111a12cc02b0052)) (q (w 0x53c12c812d037e 0x3fc07d814301c2 0x2c1bc412d808a 0x6b41c184cd066e) (w 0x6b410a812d00ce 0x66c0ed822907b6 0x94416c412d894e 0x8ec11c81ff02c6))) (q (q (w 0x1cc29d829f025e 0x1140d684290496 0x4b4253807b005e 0x1140a180fe82c7) (w 0x27c04e80c10337 0x92c039804104b2 0x129c09681630886 0x3061af83ce813b)) (q (w 0x5e411784e10985 0x13ea096c4dd044e 0xf20b1c4f90682 0xebc1b581870016) (w 0xe0c117805300aa 0x6b41138179099a 0x4b4033803d82d2 0x1ec04e831f00ce)))))))) (q (q (q (q (q (q (q (w 0xe8c242855a825b 0x76e0a28494837f 0x2e605c84df087d 0x4b405c804503b5) (w 0x3da05cc09d094e 0x92c020825900e6 0x10604e84a70172 0x67204ec14502c5)) (q (w 0x4611d82390022 0x106a05cc25504ad 0x104211807b005e 0x306060815e81ef) (w 0xda40bc84c70309 0x10410a844f0712 0xe8c1a98520825b 0xe24183848306d2))) (q (q (w 0x112c19b800d070a 0x15401ec1ad007a 0x106c10a812d00a6 0x104263841d00f6) (w 0x8dc03a816e80f7 0x11a429882950796 0x8a4168841f08ce 0xdbc11940758496)) (q (w 0xee41fc84f1050a 0x8540b583890716 0x254210807504f2 0x10407b807b0382) (w 0x1d611581c48083 0x10404a808f08f9 0xee41fc82ec8083 0x9d40eb83890716)))) (q (q (q (w 0x27203dc17f0436 0x3ac1174045808a 0x120c1d482910392 0xd7c188815a813b) (w 0x12d4184844e81d7 0xbfa07bc1ff042a 0x12d400e83ed00ae 0x7fc09c81ad09a6)) (q (w 0x85407b84b502ae 0x3de0ff80410272 0x1032096c1ad08e1 0x11ec22540f781ee) (w 0x7120abc1ad02d2 0xdd419c81590a42 0xfe409b81310106 0xe2c075834f0906))) (q (q (w 0x14c02a838d070a 0x53c264832f00f6 0x104069808f035a 0x9c4237408382f2) (w 0x112c142847e81d7 0x8540adc48902f2 0x92c02f416384d6 0x6b423a844a80bf)) (q (w 0x340c3416b842a 0x3cc09b806c82df 0x8f425f406d81e2 0xc9c0e282eb06ee) (w 0x1ec29040f3835a 0x53c0d684d501e6 0x10412280550a26 0xcbc0fe81a280f7))))) (q (q (q (q (w 0x120c1c583fb038a 0x6b41a3834d069e 0x154289814f00f6 0xbaa03dc041048a) (w 0x1154073832f047a 0xe041bb834f09aa 0x3ce0a781ad0392 0x3ca03dc16900f5)) (q (w 0x6b40b140f382d2 0xbbc0bfc40902c7 0x88a0c3c0f7094e 0x33e067819d88ae) (w 0x10020adc26b02b5 0x20a0d1c40903e6 0x3dc25381a300f6 0x10fa03dc163042a))) (q (q (w 0x17e0ab81f300be 0xc3421481f705b5 0xae4149817902ae 0x48c215824d042a) (w 0x129c03d818700be 0x3ca02fc21501ee 0x10402f8083042a 0x1d2020c16300f6)) (q (w 0x120c1d4809d0582 0x9f41cf822280bf 0x89c0b4805e80eb 0x1ee0d681be80bf) (w 0xea41b483b902a9 0x12f411383850712 0x6b4207841d098e 0xa34252408382f2)))) (q (q (q (w 0x3ce16682de813b 0x1fe02a807f099d 0xd2c17c83b90155 0x99405240f780d6) (w 0x53c07b848682ab 0xa5403c82dc81ef 0x91c17782610526 0xe1402f840680f3)) (q (w 0xbbc10a81ad0896 0x5e4187405f8106 0xae402d82b68107 0x17c03c82ef048e) (w 0x47415d405b8816 0x115400b405f854a 0x132a03cc5130662 0x53403e84d10652))) (q (q (w 0xd64174844e80fb 0xcfc19e84a308aa 0x1fc181832501de 0x34c03580cd035a) (w 0x148c1c4407d80fa 0x15c29081d904e2 0x15e10a81ad0a26 0x1fe1958385002d)) (q (w 0xfd41988387002d 0x9cc075401787f6 0x4c4142801705ca 0xea41aa822f026e) (w 0x7f40fc805700fe 0x1f406681ad0386 0xec01c821500d6 0x5e4189401780f6)))))) (q (q (q (q (q (w 0xd4c23c4057835a 0x70c0fe81f902f6 0x96012818880f7 0x84c107815902ea) (w 0xe8403d81c5043e 0xf1c1e6848306ce 0x1f601c81ad078a 0xdb41b1806900f1)) (q (w 0x1ec138825f031a 0x78c14081fd03f2 0xb440d6807d00ae 0xc9200bc017019a) (w 0x16c0bf4057818a 0x53c11680f080d3 0x7b41a2407981a6 0x12606e804880f7))) (q (q (w 0x2aa03ec2470305 0x51424b407f80d6 0xf8c00285188157 0xb8415081d3046a) (w 0x3fc10480f9053a 0xa6a075c145009e 0xa5403e40f18a7a 0x41c24d407d8a62)) (q (w 0x6b42668091035a 0x10a426e8215066e 0x6b40e0807d0482 0x41e0b1842a8123) (w 0x3a425c80910482 0x126c20940918106 0xe1420a848300fa 0x70410a844b02b6)))) (q (q (q (w 0x1a40488121035a 0xb8c16781548123 0x10aa0a6c14105be 0x104048415580fa) (w 0x9040344091894e 0x10a426e804482af 0xbbc0418045835a 0x58e0e0812100fa)) (q (w 0x104c02a81690079 0x3a401681630822 0x704090807d042a 0xf41228044807b) (w 0x4840e082ef00fa 0x1160418106807b 0xf4022815b0829 0x1a40ab81ad042a))) (q (q (w 0x5c222403d8122 0x105c048842100b6 0x904041842c802f 0x5e01e8417002e) (w 0x5a01ec52708c1 0x31419c40178082 0x25400b40458192 0x57402b815e802f)) (q (w 0x32428e40578a3a 0xc9202dc15d02c2 0x15e02b805b0142 0x4dc07a80a902c1) (w 0x4dc064807880b7 0x1e6076809880d3 0x14e423183490955 0x1e2048c215029e))))) (q (q (q (q (w 0xfa03cc35f0662 0x3ba01fc2f7062a 0xfa04ac03f001e 0x25429b403f805a) (w 0x2660f8805e812b 0x12c4225810108a1 0x3c41ff40a188e6 0xe8410a82228153)) (q (w 0x141a064c2af07be 0x115405040e9822a 0x28615983d501ce 0x1292076c047039d) (w 0x1ac0b48243051e 0x36006809281df 0x24e23985050161 0x2e616382c50171))) (q (q (w 0x792078c1950309 0x6dc153807b0302 0xec00140f583da 0x2fa001c0d30072) (w 0x30413f403b8072 0x53c13d8546817f 0x14a423740c18586 0x150400981d08203)) (q (w 0x120c1d484808027 0x55e06680be820f 0x73a0adc1ef09d5 0x7fc19d4161840a) (w 0x5d60d281e082c7 0x9720bdc2a908f9 0x14420bfc34f076e 0xfd20c0c1ff035a)))) (q (q (q (w 0x5fe17383fb02fe 0x8fa0c1c2a703d1 0x6ac14581df02e6 0x6260c78190830f) (w 0x87a0b2c16509c9 0x6d41b8418f842e 0x64610a82750896 0x6420d1c14f0a85)) (q (w 0x7740b681b307a2 0xedc0b3822f0896 0xfcc1fa83a9070e 0x7340bc8227042a) (w 0x6440b6816e834b 0x7740b3801b0366 0x6941b0844b05a6 0xfcc1d4821502f2))) (q (q (w 0xfd41db8367070e 0xa2429a4167844e 0x3e4070800882db 0x56a03bc0ff00ee) (w 0x5a4083415b8546 0x49c0928104820f 0x49e09082ba824b 0x25a04ec09d04c5)) (q (w 0x9c24640978196 0x64610a841902df 0x64208bc1170579 0x85404940418082) (w 0x6c40ac40938a06 0x5660e581c7035e 0x146a0c8c0dd0959 0x18c25b41a585e6))))))) (q (q (q (q (q (q (w 0x18e22d83a904b6 0x5fa0d5c201043d 0x5b60a7808102da 0xb2c06b81530255) (w 0x3a614b80e88257 0x54e23780c5077d 0x12a0d7c3bb09e1 0x1132025c0dd022a)) (q (w 0x10421c41b182ce 0x8540c041b3887a 0x6d625480568303 0x9c280807906d9) (w 0x3bc145809c837f 0x141a035c16900d6 0x6c001409d809e 0xa1418d83c28007))) (q (q (w 0x40a077c45304fa 0xe06981050006 0x416280810706c9 0xffa083c1b902c1) (w 0x32c0df4161834a 0x6e61388548834b 0x5620a1c14307fd 0x4c426b41bf8906)) (q (w 0x496092813c838b 0xffa027c04f07fd 0x3841ff413d89c6 0x43e08e810e81c3) (w 0xffa037c06f07fd 0x3ec1ff411d8242 0x44608883fe81f7 0xffa07cc0f907fd)))) (q (q (q (w 0x3fc1ff40fd81fa 0x13602683fe81ff 0xffa021c04307fd 0x47c1ff405180a2) (w 0x1c603883fe823f 0xffa089c11307fd 0x3741ff4115822a 0x37e06f83fe81bb)) (q (w 0xffa090c13f07fd 0x5141ff407380e6 0x5161d383fe827f 0xffa0e4c50707fd) (w 0xdcc1ff41cb89fe 0x74628a83fe839f 0xffa0e9c51b07fd 0x139c1ff41d78932))) (q (q (w 0x30e06183fe83b3 0xffa024c04907fd 0x9041ff41db8916 0x78615883fe83bf) (w 0xffa0cdc19b07fd 0x3ac1ff41e9863e 0x2ae05583fe81d7 0xffa0adc15b07fd)) (q (w 0x6441ff407780ee 0x12e02583fe8323 0xffa08bc11707fd 0x3a41ff409d813a) (w 0x49e09383fe81d3 0x3f20dac35f0369 0x64a06fc0df0242 0x442090c1f50332))))) (q (q (q (q (w 0xa341c94111822a 0xf541a783b30206 0x5c020410387c2 0x10614c80fa802f) (w 0x492081c0810205 0xd7c1a7815d0a72 0x1040934125829e 0x53c0bf4199823a)) (q (w 0xa5c00941f38102 0xdec06741998332 0x124c07c40cf84d6 0x36402c420f827e) (w 0x40c25d8109003a 0xd3c19a83190102 0xc1a00ec14f07c2 0x45404e40d98032))) (q (q (w 0xa9408b409d854e 0x7e00f80868207 0x21e1cb80b70a4d 0x56205bc0bd0201) (w 0x6c2324015802a 0xec0ac401b8996 0x4060f783c0817b 0x61a017c02f002d)) (q (w 0x45e13582870aaa 0xec1b881a10445 0x62c0fe81850032 0x45c0e34019871e) (w 0xecc073803c8077 0x9c04b403d84d6 0x61400580d8812f 0x143c212400b8316)))) (q (q (q (w 0x6740da83ce81b3 0xff20acc0cd03c6 0x1cc1fe409f813e 0x3e615080f880e7) (w 0x38602180e101f5 0x792082c1690209 0x8e02e802301f2 0x1a014c02907f9)) (q (w 0x2dc257400783de 0xecc073813509b6 0x7ec1e283c308b6 0x89c0f3827d0402) (w 0x2de13582c304a6 0x109a007c00f007d 0x69c090403f8192 0x4860c0801681f3))) (q (q (w 0x43a09ac50d002d 0x2ec043410f854a 0xd60728034810f 0xff2056c0ad02a5) (w 0x39615f80bb8246 0xff2091c24d07f9 0x92c1fe406f80de 0x60612483fc82a7)) (q (w 0xff208dc11b07f9 0xac1fe40d181a2 0x1c603883fc8057 0xff208cc11907f9) (w 0x2241fe41138226 0x22e04583fc8113 0xff2046c08d07f9 0x26c1fe411f823e)))))) (q (q (q (q (q (w 0x23e047824e8137 0xa8c0f780bb0579 0x61e09c8536830b 0x62e1068173035d) (w 0x2ea0cec13709e9 0x23e15d82b7011e 0x220c2c1530309 0x43e15081bb021e)) (q (w 0x49c0278199057d 0x1cc0ec4199823a 0x13403880fe8343 0x12c0878012834f) (w 0x1260248103009e 0xf4a025c1530341 0x1bc04f41038246 0x26c0458021014a))) (q (q (w 0xae01580088043 0x2340c840298052 0x1140c6406f8226 0x660e18018808b) (w 0x2e01c81c30015 0x344010802b013d 0x604249819b01be 0x86039811f01c2)) (q (w 0x42012c17d0049 0x3415a40118396 0xae0cf8192801b 0x6dc0f6804f0a81) (w 0x11b404380ae8073 0xd7c02d851d02ba 0x39c1d983e10622 0xe440c6800b07aa)))) (q (q (q (w 0xdac19d83a10ab2 0x156425482ab07be 0x85c15583df0742 0xb4036405b863a) (w 0x16c201406d85fa 0x21e06a81c480b7 0x22e022826b017d 0x11bc254827100e9)) (q (w 0xb8405382510a3a 0x38c0448141014a 0x524086810b053a 0x6e2046c1510296) (w 0x21c045409b842e 0x15c1ad83670016 0x7e404d85210666 0x7e40fb808d03fa))) (q (q (w 0x102408c82a703fa 0xd9c1d080188017 0xd641ad835d0906 0x11bc13980be8033) (w 0x640438069008a 0x7e404d833300ae 0x100200cc40103fa 0x10240058019029e)) (q (w 0x82c015846e8017 0x66079812f026e 0x2d404384b3025e 0xa015c14f029a) (w 0x1160a7815d0922 0x2d409781310031 0x1140154019829a 0x48c08040198032))))) (q (q (q (q (w 0xf72005c00b0816 0x151421b402b874a 0xd7c02b40458016 0xc04101802b06a2) (w 0x48c1f582b68057 0xa8c00581d505de 0xb241d84069808a 0x1b2015c02b0422)) (q (w 0x3bc1de83230002 0x7c09280a3066a 0xf40ce80c50512 0xc441a780bf05ce) (w 0x5f41e180e707ca 0xf3c1af8057060a 0x153c0c1400184fa 0x5240a784250236))) (q (q (w 0x3c40b980010546 0x9f410683c706ce 0xac0ca819700ea 0x13f421a82d103aa) (w 0x1514005804500d2 0x7541f380ec8003 0x10dc0fb800b836e 0x7e000844903fe)) (q (w 0xae2005c00b086d 0x1094219811b02a6 0xa8c04280b705e6 0x7c2ae81ff086a) (w 0xae000840d0002 0x100c09180bb07e1 0x10340ff802b003e 0x142c20140018002)))) (q (q (q (w 0x2e0fb81ff0016 0x7e0fe826b02b1 0x7dc2a2850b0871 0xae205800b0806) (w 0x4015801f0811 0x7dc00c8428803f 0x1aa00cc1fd03f2 0x6407b84dd034a)) (q (w 0xbbc1e0805f048e 0xac20681ef03aa 0x4005840b003e 0x111c0ff84348003) (w 0x81c10281928017 0x7e0b4837e8033 0xae26c8477031d 0x5f40bb8079037d))) (q (q (w 0x89419683a50736 0x1432013c0270196 0x62c27440458a2e 0x15e1d980e70a66) (w 0xea034c1eb0815 0xe6424183b301ce 0x17401b82250736 0x2ec0f782a30806)) (q (w 0x102c00080070052 0x17401b801e8077 0x1a401d8435087e 0x2ec0c281ef0002) (w 0x1e20580070052 0xa8c00382f3011d 0x1e205818503de 0xa8c16a80570785))))))))) (q (q (q (q (q (q (q (w 0x2f4284401f83de 0x9410f818f02ca 0x39c1b383a1022e 0xf1c1e684830766) (w 0x100c16a83c50786 0x1c0f782a3003e 0x2200fc0010816 0xd5c0d14015802a)) (q (w 0x34c04084bb08b2 0x2642af82f2804b 0x9421580270806 0x102c000801f03de) (w 0x15340b84007800e 0x1ec0d480050312 0x7bc15181b701ea 0x2ec09182bc800b))) (q (q (w 0x101a00fc1ef0546 0x12d41f683ab028e 0xd0c20640258272 0x152c00240278802) (w 0x1600f81eb004e 0xbe41dc807f080d 0x10040a784870696 0xbbc1e0805f048e)) (q (w 0x100a014c01f03de 0x9c206854b004a 0x1c0148005003e 0x33c000c0010816) (w 0x7c407240058812 0x960698094800f 0x102c0028123000d 0x15419e8024800f)))) (q (q (q (w 0x53c04880b100a6 0x420282150272 0xbbc2a8840d0802 0x102c0028123000e) (w 0x8540b740058806 0x42028005000f 0x6000840502d6 0xf841a7814f0005)) (q (w 0x6c0078001055a 0x53c29c8187098a 0x32400040038272 0xc2004005880a) (w 0xab41f08311069e 0xe000800503aa 0x14007c5450819 0x16c00040038006))) (q (q (w 0x11c08340038006 0xa9c0db81a9043a 0x402d800300f6 0xc0f6805a8007) (w 0x32420240018002 0x600080048007 0x16169821909e5 0x1cc08f80410351)) (q (w 0x40db81ed009e 0x31c00682fa8037 0xcc02c801d062e 0x12ec084817d01ae) (w 0x5b4040812904ee 0xacc1f08331069e 0x3c001400d829e 0x7617a80a88007))))) (q (q (q (q (w 0x7a2012c0010095 0x9e000811f00e6 0x7c40cc40298106 0x10b2019c00105de) (w 0x4019802903be 0x76000801d0053 0xce00081f10091 0x20c01984df0855)) (q (w 0x10140138029003a 0xe206800f0006 0x3e0a7826b02ad 0x1040c981f50379) (w 0x47c00d81ed03ae 0xe40008073009e 0x8200dc4050002 0x53c1ce401d8002))) (q (q (w 0x3fc09782150586 0x1cc001804f023e 0x3f200dc01b0002 0x640d4829900ca) (w 0x6dc0f681d7009e 0x3e40ba40218002 0x8400982350506 0x2040bf82690032)) (q (w 0x75c0a7804f0586 0xc0db81ed028a 0x147c23540138002 0x7b400cc14f055a) (w 0x9ac0f940218006 0xb0c0098021088a 0xbc400d84050006 0x6c041800305a2)))) (q (q (q (w 0x6e000809c8027 0x8600984050802 0x24a009c0130801 0x840098001022a) (w 0x40ad40138816 0x49a010c013048e 0xc168802105e6 0x101400080130546)) (q (w 0xe00981c107d6 0xa009c0250025 0x47a001c013000e 0x7a420640138002) (w 0x86000801300e6 0xf6406c80c10015 0x124c07f812f05a2 0x116c1f0835f0006))) (q (q (w 0xaac1ea80e707ae 0x2b413f400b8002 0x84422d83c9072a 0x118402283f307ee) (w 0x79c12a802b04d6 0x11140ff814f0586 0x840058437085a 0x4c03980030452)) (q (w 0x1002005c001003a 0x20404b401d801a 0x742168021829e 0x40f4400b8016) (w 0x1340218014803b 0x2a00ac001006e 0xbc21640258192 0x2c0018025086e)))))) (q (q (q (q (q (w 0x9600b84048017 0x54c03e843502b6 0x4206800302f6 0x552013c00b0042) (w 0xc20680270972 0x100a013c0010016 0x1014014c16b0006 0x4005824702b6)) (q (w 0xbc0b084048057 0xac21584350067 0x2c001802705a2 0x4407f40278002) (w 0x10c400781848023 0x2c013800309be 0x40018010801f 0x1cc0bd8153027e))) (q (q (w 0xf2008c001081a 0x57c1ab814f0102 0x9c0a78011019a 0x9e401940118016) (w 0x3c00882d10002 0x784007c00b004e 0x8c03b40118002 0x120c00a845d025e)) (q (w 0xe6c137826d0172 0x364112852b07d2 0x12e42128011081a 0x3340f782a30006) (w 0x3c013800b030a 0xe01380cf0002 0x13a005c00101f5 0x4028400f8002)))) (q (q (q (w 0x5600080dc8023 0x4f2013c001027d 0x40a1402b8002 0xde00081ce8067) (w 0x74201cc00101b5 0x40e9403b8002 0x10600081d6807b 0x77a021c00103b5)) (q (w 0x40e440458002 0x126000819a808f 0x3a2025c0010155 0x4075404d8002) (w 0x1460008114809f 0x124a029c0010239 0x410740558002 0x8e000802280af))) (q (q (w 0x66202cc00100e1 0x4061405b8002 0x17e00081a680bb 0x442034c00100dd) (w 0x52401540018002 0x14402a80468057 0xa42028003054e 0x100400c840a8007)) (q (w 0x7b4104840d0033 0x17a014c0410026 0x3c0db83ef00ca 0x64001804103da) (w 0x7b4250840d03da 0x100c2028029036e 0x2602f80088033 0x2a00dc01b0805))))) (q (q (q (q (w 0x62005c01100b2 0x182008c4050036 0x15c0fb80670462 0x9c0b48037003a) (w 0x101c15783d70752 0x103200cc0030026 0x101c00980190086 0x44200800d0006)) (q (w 0xcc004400d8816 0x17402a804d006a 0x1a408c82a70002 0x58c022840c8003) (w 0x41200cc00d0022 0x124206806703fe 0x144220801500ae 0xc00082a700ba))) (q (q (w 0x1014008800d0032 0x882006c01f0003 0x1012008c2c30056 0xf4202400d801a) (w 0x36000800d05e6 0xa8c0f780550045 0x2ec013804b0012 0x26000800d080a)) (q (w 0x2006c00f07dd 0x84200400f80a6 0x241518055008e 0x6202800f0002) (w 0x2600180c90881 0x10da007c013009d 0x3c00082150142 0x3e000840d002e)))) (q (q (q (w 0x3c000816709d9 0xfa004c0010012 0x3e20681d5008a 0x103400780450859) (w 0x10a2007c0090002 0x5e00180130a5a 0xecc1d081ab0009 0xf7c0a5806308aa)) (q (w 0xaac23583d707aa 0x1600b8215044e 0x22408581490361 0x4c01d8013042a) (w 0xe41484013802a 0xb41cd827704b6 0x2cc22f849d0a4a 0x6b40ff8121026a))) (q (q (w 0x8541138013086e 0xc21684410586 0x24000800f000a 0x2ec027840c800b) (w 0xa6402b4009800a 0x240d984350206 0x75400280250176 0x2c00640098002)) (q (w 0xaf414b82990006 0x2e0f881230176 0x2c21d82f300b5 0x70400482d1000a) (w 0x4ac19080308017 0x13cc0ee818d0266 0x5e410c813b04ea 0x6ac0178433039a))))))) (q (w 0xfe422d83870742 0x85424783f307ea 0x2c00080030586 0x4b4214400d8012) (w 0x7fc10a80110006 0x3400580010806 0x2001c0050012 0x426f8003000e))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2649786 : (runProg 5 (evenMask 217) (s2649786,get4 s2649786 0) p2649786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h51 h52 h58 h59 h63 h64 h75 h76 h78 h80 h96 h100 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u8 := (R (R (R Z3897 u15 15) u72 72) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u40 := (R u48 (R u36 (R u8 Z2029 8) 36) 48)
  have good : Claims4 f s2649786 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u48 Z2343 48),(R (R Z3965 u15 15) u79 79),(R u1 Z5 1)⟩,⟨(R u51 Z945 51),(R (R (R Z2885 u40 40) u52 52) u64 64),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1358,Z3323,Z1358,Z1358⟩,⟨(R (R (R Z1814 u97 97) u100 100) u115 115),Z3715,(R (R (R Z1814 u97 97) u100 100) u115 115),(R (R (R Z1814 u97 97) u100 100) u115 115)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z4047,(R u65 Z117 65)⟩,⟨(R u21 Z1044 21),(R u121 Z2944 121),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u76 Z1436 76),Z3449,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u37 Z1969 37),Z3762,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R u51 Z2616 51) u52 52) u59 59),Z4145,(R u76 Z488 76)⟩,⟨(R u85 Z1156 85),Z3105,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u78 Z1536 78),Z3569,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2117,Z3823,Z2117,Z2117⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z2790,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u121 Z1271 121),(R Z3209 u122 122),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3620,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,⟨(R Z2218 u75 75),Z3864,(R Z2218 u75 75),(R Z2218 u75 75)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u78 Z2374 78),(R (R Z3977 u15 15) u79 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z967,(R u57 Z2925 57),Z967,Z967⟩,⟨(R (R Z1366 u28 28) u59 59),Z3328,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),Z3721,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52)⟩⟩,⟨⟨(R u76 Z175 76),Z2541,Z4057,(R u76 Z175 76)⟩,⟨(R u21 Z1077 21),Z3052,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u21 Z1458 21),Z3508,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u101 Z1995 101),Z3776,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u76 Z499 76),Z2686,Z4165,(R u76 Z499 76)⟩,⟨(R u32 Z1197 32),(R u63 (R u57 Z3117 57) 63),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1553,Z3575,Z1553,Z1553⟩,⟨(R (R Z2141 u44 44) u58 58),Z3829,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩,⟨⟨Z894,Z2806,Z894,Z894⟩,⟨Z1288,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z1288,Z1288⟩,⟨(R u36 Z1726 36),Z3656,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2222 u75 75),Z3874,(R Z2222 u75 75),(R Z2222 u75 75)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 (R u48 Z2385 48) 63),Z4018,(R u65 Z70 65)⟩,⟨Z992,(R (R (R u57 Z2929 57) u58 58) u59 59),Z992,Z992⟩,⟨(R Z1392 u75 75),Z3339,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u101 Z1891 101),Z3737,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z2567 u52 52) u58 58),Z4114,(R u1 Z417 1)⟩,⟨(R u21 Z1085 21),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u32 Z1501 32),Z3515,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 Z2074 57),Z3783,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨Z505,Z2753,Z505,Z505⟩,⟨Z1215,Z3158,Z1215,Z1215⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3591,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R Z2167 u122 122),Z3835,(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩,⟨⟨Z923,(R u63 Z2814 63),Z923,Z923⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R (R Z3313 u96 96) u112 112) u127 127),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R (R Z1761 u97 97) u100 100),Z3665,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u76 Z2265 76),Z3881,(R u76 Z2265 76),(R u76 Z2265 76)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z2394 63),Z4032,(R u1 Z92 1)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 Z2938 121),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨(R u76 Z1428 76),Z3425,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u101 Z1933 101),Z3758,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z469,(R Z2589 u122 122),Z4122,Z469⟩,⟨(R u21 Z1131 21),(R Z3100 u122 122),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u32 Z1513 32),Z3525,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 Z2096 121),Z3789,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z2770,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u57 Z1251 57),(R (R Z3184 u58 58) u64 64),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z3615,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2193 u44 44) u59 59),Z3860,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩,⟨⟨(R Z930 u81 81),Z2859,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1337 u122 122),Z3318,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u51 (R u36 Z1773 36) 51),Z3708,(R u51 (R u36 Z1773 36) 51),(R u51 (R u36 Z1773 36) 51)⟩,⟨(R u48 Z2330 48),Z3885,(R u48 Z2330 48),(R u48 Z2330 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z2354 u14 14),(R (R Z3970 u15 15) u79 79),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u51 Z954 51),Z2906,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1363 u28 28) u59 59),Z3325,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u36 Z1822 36),Z3716,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨(R u65 Z118 65),(R (R u48 (R (R (R Z2460 u16 16) u40 40) u44 44) 48) u64 64),Z4048,(R u65 Z118 65)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z3028 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u76 Z1440 76),Z3488,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u37 Z1970 37),Z3763,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u78 Z491 78),(R (R (R u51 Z2618 51) u52 52) u59 59),Z4146,(R u78 Z491 78)⟩,⟨(R u85 Z1166 85),(R u63 (R u57 Z3106 57) 63),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u78 Z1543 78),Z3570,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2135,Z3826,Z2135,Z2135⟩⟩,⟨⟨(R u78 Z650 78),Z2793,(R u78 Z650 78),(R u78 Z650 78)⟩,⟨(R u121 Z1274 121),(R Z3210 u122 122),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1712,Z3652,Z1712,Z1712⟩,⟨(R Z2219 u75 75),Z3866,(R Z2219 u75 75),(R Z2219 u75 75)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u78 Z2375 78),(R (R Z3978 u15 15) u79 79),(R u1 Z37 1)⟩,⟨Z968,(R u57 Z2926 57),Z968,Z968⟩,⟨(R Z1388 u75 75),Z3331,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),Z3722,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z2562 u52 52) u58 58),Z4061,(R u76 Z181 76)⟩,⟨(R u21 Z1078 21),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1470,Z3509,Z1470,Z1470⟩,⟨Z2064,Z3778,Z2064,Z2064⟩⟩,⟨⟨(R u76 Z501 76),Z2688,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u32 (R u8 Z1199 8) 32),(R u63 (R u57 Z3118 57) 63),(R u32 (R u8 Z1199 8) 32),(R u32 (R u8 Z1199 8) 32)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3577,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R Z2143 u44 44) u58 58),Z3830,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩,⟨⟨Z898,(R u63 (R u51 Z2811 51) 63),Z898,Z898⟩,⟨Z1296,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z1296,Z1296⟩,⟨(R u36 Z1727 36),Z3658,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2252,Z3875,Z2252,Z2252⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u48 Z2387 48),Z4026,(R u65 Z71 65)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2935 121),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1422,Z3341,Z1422,Z1422⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3742,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R u1 Z420 1),Z2583,Z4116,(R u1 Z420 1)⟩,⟨(R u85 Z1107 85),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u32 Z1504 32),Z3517,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 Z2076 57),Z3784,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨Z528,Z2764,Z528,Z528⟩,⟨(R u57 Z1239 57),(R (R Z3179 u58 58) u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 Z1566 63),Z3598,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2168 u122 122),Z3854,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩,⟨⟨Z924,(R u63 Z2815 63),Z924,Z924⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z3314 u96 96) u112 112) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1765,Z3668,Z1765,Z1765⟩,⟨Z2299,Z3882,Z2299,Z2299⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z2399 63),Z4034,(R u1 Z102 1)⟩,⟨Z1037,(R u121 Z2940 121),Z1037,Z1037⟩,⟨Z1429,Z3427,Z1429,Z1429⟩,⟨(R u101 Z1936 101),Z3759,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z479,(R Z2591 u122 122),Z4130,Z479⟩,⟨(R u21 Z1133 21),(R Z3101 u122 122),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u32 Z1515 32),Z3557,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u121 Z2100 121),Z3791,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z2771,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R Z1256 u17 17),(R Z3205 u122 122),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3616,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R (R Z2194 u44 44) u59 59),Z3861,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩⟩,⟨⟨Z936,Z2863,Z936,Z936⟩,⟨(R Z1338 u122 122),Z3319,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u36 Z1774 36),Z3710,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u48 Z2332 48),Z3886,(R u48 Z2332 48),(R u48 Z2332 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u78 Z2362 78),(R (R Z3971 u15 15) u79 79),(R u65 Z19 65)⟩,⟨(R u51 Z956 51),(R u57 Z2923 57),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3326,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),Z3718,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52)⟩⟩,⟨⟨(R u36 Z151 36),(R (R u48 (R (R (R Z2461 u16 16) u40 40) u44 44) 48) u64 64),Z4054,(R u36 Z151 36)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z3029 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1449 21),Z3495,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z1985 101),Z3764,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R (R (R u51 Z2619 51) u52 52) u59 59),Z4162,(R u78 (R u76 Z497 76) 78)⟩,⟨(R u32 Z1191 32),(R u57 Z3111 57),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u78 Z1545 78),Z3572,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2138 u44 44) u58 58),Z3827,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z2794,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u121 Z1277 121),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z1723 36),Z3653,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2220 u75 75),Z3868,(R Z2220 u75 75),(R Z2220 u75 75)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2382,(R (R Z3979 u15 15) u79 79),(R u1 Z38 1)⟩,⟨Z970,(R u57 Z2927 57),Z970,Z970⟩,⟨(R Z1390 u75 75),Z3333,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3724,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2563 u52 52) u58 58),Z4062,(R u1 Z408 1)⟩,⟨(R u21 Z1080 21),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u85 Z1475 85),Z3510,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u57 Z2067 57),Z3780,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R u78 Z502 78),Z2691,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u32 Z1200 32),(R u121 Z3137 121),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u32 Z1558 32),Z3578,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2164 u122 122),Z3831,(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩,⟨⟨(R Z906 u17 17),(R u51 Z2812 51),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1305,(R u63 (R Z3237 u59 59) 63),Z1305,Z1305⟩,⟨(R u36 Z1728 36),Z3660,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u76 Z2253 76),Z3876,(R u76 Z2253 76),(R u76 Z2253 76)⟩⟩⟩,⟨⟨⟨Z88,(R u63 (R u48 Z2388 48) 63),Z4030,Z88⟩,⟨(R (R Z1013 u28 28) u52 52),(R u121 Z2936 121),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨(R u76 Z1423 76),Z3412,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u37 Z1910 37),Z3747,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R Z455 u75 75),Z2586,Z4120,(R Z455 u75 75)⟩,⟨Z1129,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z1129,Z1129⟩,⟨Z1507,Z3521,Z1507,Z1507⟩,⟨(R u57 Z2080 57),Z3786,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨Z532,Z2767,Z532,Z532⟩,⟨(R u57 Z1242 57),(R (R Z3180 u58 58) u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z1571 63),Z3613,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2170,Z3858,Z2170,Z2170⟩⟩,⟨⟨Z925,(R u63 (R u51 Z2823 51) 63),Z925,Z925⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R (R Z3315 u96 96) u112 112) u127 127),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u36 Z1770 36),Z3670,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u101 Z2304 101),Z3883,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z2432 u79 79) u112 112) u127 127),Z4042,(R u1 Z103 1)⟩,⟨Z1039,(R u121 Z2941 121),Z1039,Z1039⟩,⟨(R u76 Z1430 76),Z3428,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u101 Z1937 101),Z3760,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R u51 Z2613 51),Z4131,(R (R Z480 u12 12) u14 14)⟩,⟨(R u21 Z1140 21),(R Z3102 u122 122),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R Z1525 u14 14),Z3563,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u121 Z2102 121),Z3810,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R u76 (R Z615 u75 75) 76),(R Z2776 u53 53),(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨(R u121 Z1265 121),(R Z3206 u122 122),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3618,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,⟨(R (R Z2195 u44 44) u59 59),Z3862,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩,⟨⟨Z941,(R (R (R Z2880 u40 40) u52 52) u64 64),Z941,Z941⟩,⟨(R Z1339 u122 122),Z3321,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u51 (R u36 Z1775 36) 51),Z3712,(R u51 (R u36 Z1775 36) 51),(R u51 (R u36 Z1775 36) 51)⟩,⟨(R u48 Z2340 48),(R (R Z3963 u15 15) u79 79),(R u48 Z2340 48),(R u48 Z2340 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u78 Z2373 78),(R (R Z3973 u15 15) u79 79),(R u65 Z25 65)⟩,⟨(R Z957 u17 17),(R u57 Z2924 57),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1365 u28 28) u59 59),Z3327,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z3719,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩⟩,⟨⟨(R u36 (R u8 Z160 8) 36),(R u57 (R u51 Z2490 51) 57),Z4055,(R u36 (R u8 Z160 8) 36)⟩,⟨Z1076,(R u121 Z3041 121),Z1076,Z1076⟩,⟨(R u21 Z1452 21),Z3501,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u101 Z1986 101),Z3775,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z2684,Z4163,(R u78 (R u76 Z498 76) 78)⟩,⟨(R u32 Z1193 32),(R u57 Z3112 57),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u78 Z1546 78),Z3574,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2140 u44 44) u58 58),Z3828,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩,⟨⟨Z883,Z2797,Z883,Z883⟩,⟨(R u121 Z1280 121),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z1724 36),Z3654,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2221 u75 75),Z3873,(R Z2221 u75 75),(R Z2221 u75 75)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u48 Z2383 48),Z4017,(R u1 Z43 1)⟩,⟨Z989,(R u57 Z2928 57),Z989,Z989⟩,⟨(R Z1391 u75 75),Z3337,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u101 Z1889 101),Z3735,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z2565 u52 52) u58 58),Z4063,(R u1 Z411 1)⟩,⟨(R u21 Z1081 21),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1500,Z3512,Z1500,Z1500⟩,⟨(R u57 Z2070 57),Z3782,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z2696 u100 100) u115 115),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u32 (R u8 Z1202 8) 32),(R u121 Z3138 121),(R u32 (R u8 Z1202 8) 32),(R u32 (R u8 Z1202 8) 32)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3579,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R Z2166 u122 122),Z3832,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩,⟨⟨Z920,(R u51 Z2813 51),Z920,Z920⟩,⟨(R (R Z1310 u28 28) u58 58),Z3301,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R Z1760 u97 97) u100 100),Z3661,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u76 Z2259 76),Z3880,(R u76 Z2259 76),(R u76 Z2259 76)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u63 (R u48 Z2390 48) 63),Z4031,(R u1 Z90 1)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u121 Z2937 121),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1424,Z3424,Z1424,Z1424⟩,⟨(R u37 Z1913 37),Z3756,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z459,(R Z2588 u122 122),Z4121,Z459⟩,⟨(R u21 Z1130 21),(R Z3099 u122 122),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u32 Z1511 32),Z3524,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u121 Z2093 121),Z3787,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z2768,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u57 Z1248 57),(R (R Z3181 u58 58) u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z1601 u96 96) u127 127),Z3614,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2191 u44 44) u59 59),Z3859,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩,⟨⟨Z929,(R u63 (R u51 Z2824 51) 63),Z929,Z929⟩,⟨(R Z1336 u122 122),Z3317,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u51 (R u36 Z1771 36) 51),Z3707,(R u51 (R u36 Z1771 36) 51),(R u51 (R u36 Z1771 36) 51)⟩,⟨Z2329,Z3884,Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z4046,(R u1 Z104 1)⟩,⟨Z1041,(R u121 Z2943 121),Z1041,Z1041⟩,⟨(R u76 Z1434 76),Z3447,(R u76 Z1434 76),(R u76 Z1434 76)⟩,⟨Z1958,Z3761,Z1958,Z1958⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R (R u51 Z2615 51) u52 52) u59 59),Z4144,(R (R Z481 u12 12) u14 14)⟩,⟨(R u21 Z1144 21),(R Z3104 u122 122),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u78 Z1532 78),Z3564,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 Z2106 121),Z3816,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z2778 u53 53),(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u121 Z1268 121),(R Z3207 u122 122),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3619,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩,⟨Z2217,Z3863,Z2217,Z2217⟩⟩,⟨⟨Z944,(R (R (R Z2884 u40 40) u52 52) u64 64),Z944,Z944⟩,⟨(R Z1340 u122 122),Z3322,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u51 Z1782 51),Z3713,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2341 48),(R (R Z3964 u15 15) u79 79),(R u48 Z2341 48),(R u48 Z2341 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2649786 ok2649786)
