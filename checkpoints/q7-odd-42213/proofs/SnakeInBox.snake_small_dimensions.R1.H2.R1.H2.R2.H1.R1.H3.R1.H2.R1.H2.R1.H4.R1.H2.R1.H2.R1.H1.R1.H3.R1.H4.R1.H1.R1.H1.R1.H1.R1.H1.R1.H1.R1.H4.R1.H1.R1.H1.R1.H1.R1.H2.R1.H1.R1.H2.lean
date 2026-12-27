import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (lf 57349) (lf 128104984289445) (lf 14966972559) (lf 3383707)) (node (lf 42333143965709) (lf 11879686313) (lf 1810525) (lf 3342667)) (node (lf 1237015) (lf 139100906021045) (lf 131407277777063) (lf 13087408144)) (node (lf 8117414157133615890572) (lf 6912860231) (lf 811059) (lf 16644472884))) (node (node (lf 11074084997) (lf 4094042157) (lf 6107619411) (lf 3522841)) (node (lf 9961593105863934074886) (lf 1482805) (lf 16980386013) (lf 3318163)) (node (lf 1253401) (lf 1564735) (lf 136355080093864) (lf 10201423896)) (node (lf 123708011454617) (lf 1477237857080344584) (lf 8523849851) (lf 2031811))) (node (node (lf 13355786375) (lf 3288719375) (lf 1761367) (lf 3195179)) (node (lf 7674638256168252833928) (lf 12752044182) (lf 140202699579599) (lf 3457383)) (node (lf 972865490711134356) (lf 1581121) (lf 15906480301) (lf 15771861020)) (node (lf 55528088969221) (lf 1679437) (lf 139104127525053) (lf 139653010145376))) (node (node (lf 1677860873) (lf 35737416622121) (lf 14564384921) (lf 3375425)) (node (lf 29139004465157) (lf 68723570860061) (lf 8302034753247350751392) (lf 3375485)) (node (lf 1286173) (lf 106115624206496) (lf 9372022478413690945710) (lf 105564391079976)) (node (lf 11745435815) (lf 1695823) (lf 140204511576254) (lf 17047683198)))) (node (node (node (lf 1597573) (lf 1044931881915957384) (lf 6510223437) (lf 3326223)) (node (lf 112709673787525) (lf 106114751733905) (lf 68725987057741) (lf 3408215)) (node (lf 5838675991) (lf 139101174472885) (lf 1044962122311188646) (lf 139647641436176)) (node (lf 157231907782670) (lf 56630687948871) (lf 2056403) (lf 123158187999296))) (node (node (lf 11074183301) (lf 12685025453) (lf 1728659) (lf 3522847)) (node (lf 927837190414786694) (lf 11363464594523139899412) (lf 139103322218653) (lf 3473761)) (node (lf 153933305790484) (lf 69823350956079) (lf 1007723) (lf 139648178307096)) (node (lf 1008911880453062808) (lf 745551) (lf 8523833403) (lf 14362116182))) (node (node (lf 11208417415) (lf 4228243471) (lf 188022327394326) (lf 3326251)) (node (lf 10134659219) (lf 4228341787) (lf 1843297) (lf 3342701)) (node (lf 1269787) (lf 175926223028284) (lf 69826438291503) (lf 12080021539)) (node (lf 99517413531813) (lf 7315497029) (lf 1139548160517701820) (lf 16912449636))) (node (node (lf 92918464454791) (lf 26941055115281) (lf 16711950553) (lf 3522881)) (node (lf 10268876947) (lf 35738221912093) (lf 1013430876934635680) (lf 3506557)) (node (lf 33537050976269) (lf 680003) (lf 16040927409) (lf 123156577386536)) (node (lf 15503581351) (lf 7449731143) (lf 3187075) (lf 15503581351)))) (node (node (node (lf 106662426886276) (lf 1433773) (lf 123709085573265) (lf 3277077)) (node (lf 95118293049477) (lf 1466419) (lf 12839492372788972978204) (lf 3539287)) (node (lf 10268893331) (lf 103915996946589) (lf 7047274597) (lf 98966247473176)) (node (lf 88521223381137) (lf 127008023044231) (lf 1728691) (lf 16644571200))) (node (node (lf 1543626759) (lf 15906218149) (lf 14564352149) (lf 3309863)) (node (lf 10035389073414974177288) (lf 103366241173652) (lf 139103053652125) (lf 3375461)) (node (lf 88520954929301) (lf 12953575611) (lf 2056427) (lf 105563585773596)) (node (lf 417827) (lf 1794253) (lf 17114816731) (lf 16644751446))) (node (node (lf 1122313) (lf 12819226791) (lf 122609976533143) (lf 3391797)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 193520556802128) (lf 3309935)) (node (lf 102814874558611) (lf 106115691421873) (lf 17114718439) (lf 15033172003)) (node (lf 94569275629700) (lf 14832771277) (lf 210015244730430) (lf 16644882534))) (node (node (lf 92919001325701) (lf 11215908654132681342992) (lf 1794139) (lf 3424585)) (node (lf 10537345173) (lf 68723570810925) (lf 13134568226422340206628) (lf 3408255)) (node (lf 121506840682651) (lf 1859779) (lf 1071986469257216176) (lf 15771959336)) (node (lf 26940786647049) (lf 14027448519) (lf 3260675) (lf 26940786647049)))) (node (node (node (lf 4630683653) (lf 1925295) (lf 14027432081) (lf 3408153)) (node (lf 918828892453707908) (lf 12550840499) (lf 16980353243) (lf 3178845)) (node (lf 14429659287) (lf 7084401006900703232156) (lf 16712016103) (lf 117657945423896)) (node (lf 123705863938193) (lf 4765294601) (lf 2040024) (lf 819267))) (node (node (lf 4765048839) (lf 8707709976289488437388) (lf 120960776290452) (lf 3457321)) (node (lf 7674566190327676371080) (lf 12819161239) (lf 123710025162959) (lf 3539301)) (node (lf 119307817394325) (lf 140200686117039) (lf 13429720636300764741676) (lf 123155772080156)) (node (lf 24741763391493) (lf 1925327) (lf 1711436586065690716) (lf 126458870415456))) (node (node (lf 22541666164741) (lf 16040583343) (lf 999917878962077846) (lf 3359035)) (node (lf 29139004465171) (lf 35738222026805) (lf 123710025212065) (lf 3252619)) (node (lf 102265051635858) (lf 869299194305052832) (lf 17114718383) (lf 2031651)) (node (lf 56628003282983) (lf 15906480325) (lf 140204578693311) (lf 2031851))) (node (node (lf 756688309476966532) (lf 12953460911) (lf 14832853147) (lf 3195211)) (node (lf 10537312389) (lf 106115557187765) (lf 13208364209916567371846) (lf 3539327)) (node (lf 8117288054694580748428) (lf 13758931077) (lf 1007715) (lf 117659824472116)) (node (lf 10920940892388331929608) (lf 14966972615) (lf 3416479) (lf 10920940892388331929608))))) (node (node (node (node (lf 9518817198302440767492) (lf 792726454291169416) (lf 16040714383) (lf 3244301)) (node (lf 9887797121271134789636) (lf 106114751766673) (lf 68725987057755) (lf 3391821)) (node (lf 1677910035) (lf 139100906021021) (lf 128108608413863) (lf 117657408552976)) (node (lf 1812127759) (lf 6912925767) (lf 679987) (lf 139650057355316))) (node (node (lf 13221568645) (lf 7315267629) (lf 5839151123) (lf 3490077)) (node (lf 96216999387271) (lf 1387141674136125476) (lf 15101304989) (lf 3375457)) (node (lf 13745439023113) (lf 4362592315) (lf 893035) (lf 15771828248)) (node (lf 123708011454609) (lf 1477237857751449608) (lf 8389615707) (lf 17046683715))) (node (node (lf 10134610055) (lf 7449485359) (lf 188022327492678) (lf 3244331)) (node (lf 1204243) (lf 104465551376534) (lf 1008928926708973774) (lf 3539303)) (node (lf 972861642219094152) (lf 35738356260913) (lf 1135037413930401964) (lf 16644276252)) (node (lf 55528894341157) (lf 6241787981) (lf 139105000063196) (lf 15435874404))) (node (node (lf 2751602697) (lf 26941189333009) (lf 136904298930391) (lf 3408193)) (node (lf 10182728842672787832836) (lf 35738221977645) (lf 1013431976714764448) (lf 3391869)) (node (lf 33537051025429) (lf 106115489988768) (lf 16040960233) (lf 11274838056)) (node (lf 96218610196615) (lf 5436465223) (lf 140203706269886) (lf 139654889193596)))) (node (node (node (lf 1204359) (lf 1044931881915941000) (lf 5436448785) (lf 3457297)) (node (lf 95118293082253) (lf 12953460905) (lf 53332555702301) (lf 3424599)) (node (lf 47830433718279) (lf 106115557073053) (lf 1071984270166769830) (lf 85772107743256)) (node (lf 157234323734550) (lf 56630687883271) (lf 2056371) (lf 12885721152))) (node (node (lf 13221666949) (lf 15906250925) (lf 14698602707) (lf 3326245)) (node (lf 113261375774854) (lf 1387141674136010772) (lf 16980353229) (lf 3490145)) (node (lf 1261021641035644936) (lf 8523358271) (lf 1941739) (lf 10469269532)) (node (lf 1008911880453062800) (lf 12175328519692063703106) (lf 17114833147) (lf 126458199326806))) (node (node (lf 13355901063) (lf 7449600047) (lf 122610110882003) (lf 3178801)) (node (lf 10403094675) (lf 94905178124558541550665754) (lf 193520556802128) (lf 3211631)) (node (lf 1946378259) (lf 1441187619047702576) (lf 69826438094895) (lf 12885426211)) (node (lf 95119098552453) (lf 7315496973) (lf 139104060407996) (lf 17046683748))) (node (node (lf 92919001325703) (lf 35737416605713) (lf 15101272217) (lf 3547567)) (node (lf 10537312403) (lf 68723839311917) (lf 6913040483) (lf 3539325)) (node (lf 10478164998020038606868) (lf 1614019) (lf 15906709713) (lf 11275108392)) (node (lf 15503515783) (lf 5302181903) (lf 3195139) (lf 15503515783)))) (node (node (node (lf 1089541) (lf 1532077) (lf 14027448465) (lf 3293461)) (node (lf 112711552966797) (lf 3959857203) (lf 15101305051) (lf 3359067)) (node (lf 118207768879251) (lf 139100905971885) (lf 57731273498665) (lf 105563317338136)) (node (lf 106113677893785) (lf 963883583311200390) (lf 137454121795762) (lf 139650862661696))) (node (node (lf 2617368583) (lf 12684992653) (lf 14832836757) (lf 3375401)) (node (lf 10035389090457605750792) (lf 99517749035156) (lf 9298167940976811278492) (lf 3391845)) (node (lf 119307280507029) (lf 140200686117051) (lf 1941613) (lf 10469531676)) (node (lf 811043) (lf 1925325) (lf 17114816699) (lf 138552827412566))) (node (node (lf 22541666164743) (lf 11745419407) (lf 999917878962176198) (lf 3473717)) (node (lf 1220629) (lf 16845856923) (lf 23623114832) (lf 3342703)) (node (lf 120407060603027) (lf 106115691421857) (lf 16040911055) (lf 819235)) (node (lf 98967322140804) (lf 15906513101) (lf 210015244632126) (lf 138553901154406))) (node (node (lf 92919001391241) (lf 106114751783081) (lf 6241869851) (lf 3457353)) (node (lf 99516071190661) (lf 68723570810909) (lf 13134550210374361710628) (lf 3441023)) (node (lf 103914654638229) (lf 1613893) (lf 130857723101360) (lf 16644374568)) (node (lf 10920940892388331929636) (lf 14966989007) (lf 3293443) (lf 10920940892388331929636)))) (node (node (node (lf 78582687194285503361908741) (lf 128655344124076) (lf 15101206673) (lf 3424537)) (node (lf 1140973575) (lf 12148170899) (lf 14832853149) (lf 3277149)) (node (lf 14429642899) (lf 9298023808194401697964) (lf 15638257833) (lf 123155503644696)) (node (lf 123708011454621) (lf 7047094343) (lf 16712007896) (lf 15435874371))) (node (node (lf 9597689991) (lf 1433647) (lf 118761350267028) (lf 3506473)) (node (lf 7674638247921714299016) (lf 12752142502) (lf 140202833862871) (lf 3359079)) (node (lf 119307280490633) (lf 17114325179) (lf 13429788191944845393964) (lf 10469802012)) (node (lf 55528357437477) (lf 1794243) (lf 1711436586065690684) (lf 15772418144))) (node (node (lf 1677795333) (lf 16040452239) (lf 999917328870719638) (lf 3391803)) (node (lf 15944596496389) (lf 35738222026781) (lf 123710025179297) (lf 3449251)) (node (lf 119857237680274) (lf 106115624304816) (lf 16040714415) (lf 16912449571)) (node (lf 56627600613383) (lf 13758931085) (lf 140203773386943) (lf 16913358972))) (node (node (lf 1155085) (lf 11879702673) (lf 14967070875) (lf 3244363)) (node (lf 12147990677) (lf 106115557187741) (lf 13208364209916567371814) (lf 83572547584016)) (node (lf 8117414157133615939732) (lf 112163408068740) (lf 1007699) (lf 123157382692916)) (node (lf 10920940892388331913224) (lf 16040714439) (lf 3457285) (lf 10920940892388331913224))))) (node (node (node (node (lf 1106053) (lf 1044931881915957412) (lf 1712209) (lf 3211535)) (node (lf 86321394720901) (lf 12953460909) (lf 53332555816989) (lf 3457359)) (node (lf 47830433718291) (lf 106115557138605) (lf 1071984270166999238) (lf 15771762704)) (node (lf 4228079639) (lf 5839052807) (lf 1666398938913718322) (lf 12885450816))) (node (node (lf 11074117765) (lf 7315365933) (lf 1761491) (lf 3522845)) (node (lf 113811198713999) (lf 1387141674136125460) (lf 139103322218701) (lf 3408225)) (node (lf 1261021641035644936) (lf 69823350956091) (lf 909419) (lf 16644243480)) (node (lf 864779649611399312) (lf 1477237857751433224) (lf 8389615675) (lf 17047249022))) (node (node (lf 11208351879) (lf 4228243495) (lf 188022327492630) (lf 3260715)) (node (lf 1543675923) (lf 4228358203) (lf 1144037465621479630) (lf 3178861)) (node (lf 972865490711134344) (lf 1441187619047702576) (lf 1957999) (lf 139648446742556)) (node (lf 55528894275589) (lf 7315529805) (lf 139105000063164) (lf 1925220))) (node (node (lf 2751668233) (lf 35737416622097) (lf 123709622509721) (lf 3440961)) (node (lf 10182836931262867980292) (lf 35738221977629) (lf 1013431976714698912) (lf 3416479)) (node (lf 51129237069845) (lf 565315) (lf 16040960177) (lf 13087604776)) (node (lf 11342766215) (lf 7449747535) (lf 1148555359906676926) (lf 11342766215)))) (node (node (node (lf 1597575) (lf 483373) (lf 6510223377) (lf 3522833)) (node (lf 112710479126669) (lf 11879653521) (lf 68725987057693) (lf 3473751)) (node (lf 5838659603) (lf 139101174472877) (lf 1071983720075411622) (lf 10200834072)) (node (lf 157234323734542) (lf 127008023109831) (lf 1859795) (lf 126456722931776))) (node (node (lf 13221798021) (lf 12684992677) (lf 14430134419) (lf 3211559)) (node (lf 1187857) (lf 103915996881045) (lf 14832738461) (lf 3514795)) (node (lf 153933305790472) (lf 8523341883) (lf 1958123) (lf 92369446043676)) (node (lf 303139) (lf 1695949) (lf 16980599003) (lf 14362173526))) (node (node (lf 13356032135) (lf 11879702695) (lf 122610110881991) (lf 3211569)) (node (lf 10403111059) (lf 12819341499) (lf 193520556802128) (lf 3244399)) (node (lf 3959660571) (lf 175926223028272) (lf 13503516619794991923246) (lf 1597475)) (node (lf 99517145063557) (lf 100344827939109294114897932) (lf 2089087) (lf 15435915366))) (node (node (lf 84122371432581) (lf 35737416572945) (lf 16711884953) (lf 3375433)) (node (lf 12147925139) (lf 68723839311901) (lf 128658297348290) (lf 3359103)) (node (lf 10478164998020038557708) (lf 1630403) (lf 130857723298000) (lf 126455112319016)) (node (lf 1035923583082487942) (lf 7449731087) (lf 3227907) (lf 1035923583082487942)))) (node (node (node (lf 2483101701) (lf 1925293) (lf 15101206733) (lf 3326229)) (node (lf 918820095555379332) (lf 3557187603) (lf 139103322218715) (lf 3391835)) (node (lf 10268893319) (lf 139100905971869) (lf 7047274537) (lf 10201096216)) (node (lf 123705863938201) (lf 1035941177349128326) (lf 16712007896) (lf 14362001475))) (node (node (lf 2617434119) (lf 15906349229) (lf 14564237461) (lf 3408169)) (node (lf 114909770817673) (lf 846776247694688404) (lf 123710025195735) (lf 3424613)) (node (lf 88520954929289) (lf 12953575599) (lf 68726792429645) (lf 13087506460)) (node (lf 1351717) (lf 1695939) (lf 2072701) (lf 139652339056726))) (node (node (lf 1677795335) (lf 16040452263) (lf 999917878962176150) (lf 3506485)) (node (lf 15944596496403) (lf 9224227824150620029082) (lf 193520556802128) (lf 3482023)) (node (lf 120409073885339) (lf 106115691323553) (lf 16040911023) (lf 15435874339)) (node (lf 98967590576260) (lf 14027432077) (lf 1720444884832075838) (lf 139653412798566))) (node (node (lf 684626317392527492) (lf 11879702697) (lf 12765696388745191374874) (lf 3539273)) (node (lf 10268876933) (lf 68723570745373) (lf 13134568226422339960868) (lf 3473791)) (node (lf 121506840682645) (lf 6778626117) (lf 130857454665904) (lf 138549740404776)) (node (lf 89464347790445215167578120) (lf 16040730831) (lf 3326211) (lf 89464347790445215167578120)))) (node (node (node (lf 9463472261) (lf 1417261) (lf 1008921229322190992) (lf 3473689)) (node (lf 3154255887) (lf 1532083) (lf 139103053766813) (lf 3293533)) (node (lf 14429642887) (lf 9298023808194401632412) (lf 136904835915945) (lf 10201366552)) (node (lf 106113677861009) (lf 7047094281) (lf 16712007896) (lf 15436636262))) (node (node (lf 10134560903) (lf 3288719399) (lf 120960373522580) (lf 3522857)) (node (lf 7674638256168252850316) (lf 12752142486) (lf 140202833862863) (lf 3408231)) (node (lf 720660063086346376) (lf 17114325167) (lf 16980484301) (lf 126454307012636)) (node (lf 29139809902597) (lf 1925339) (lf 1711436586065559612) (lf 16644833376))) (node (node (lf 2751537157) (lf 8781505959783715618958) (lf 15101272279) (lf 3277117)) (node (lf 29139004497941) (lf 68723839311931) (lf 123710025113761) (lf 3187075)) (node (lf 119859250954395) (lf 106115624304800) (lf 140203773452495) (lf 17046683683)) (node (lf 10846892702916925472774) (lf 15906611405) (lf 140204511707358) (lf 17047576702))) (node (node (lf 15944059559941) (lf 106114751766697) (lf 16846119067) (lf 3260747)) (node (lf 12147925125) (lf 139101174472891) (lf 13208337187768711561254) (lf 9663963152)) (node (lf 8117414157133615939724) (lf 1630279) (lf 1007667) (lf 126455917625396)) (node (lf 128104447402149) (lf 13893165199) (lf 3514795) (lf 128104447402149))))) (node (node (node (node (lf 1204357) (lf 1044928033423917192) (lf 6510223439) (lf 3293455)) (node (lf 95117487743109) (lf 11879686289) (lf 68725718605853) (lf 3359063)) (node (lf 1677910023) (lf 106115557138589) (lf 1071984270166999206) (lf 16644177936)) (node (lf 4228046863) (lf 6912794631) (lf 2056419) (lf 117660629778496))) (node (node (lf 13221601413) (lf 11879686309) (lf 1794259) (lf 3359007)) (node (lf 113259362508934) (lf 1387137825643986964) (lf 123709890863261) (lf 3440993)) (node (lf 1261021641035644936) (lf 4362592303) (lf 876643) (lf 138548666662936)) (node (lf 1008894837687255184) (lf 647245) (lf 8523833435) (lf 123159664394326))) (node (node (lf 13355835527) (lf 7449468967) (lf 1540278906820018198) (lf 3309867)) (node (lf 1812111379) (lf 4094124059) (lf 1144036915530088654) (lf 3309933)) (node (lf 972865490711117960) (lf 1441187619047702576) (lf 69826438291535) (lf 11274616867)) (node (lf 88255274378863047984037892) (lf 6241755205) (lf 139104999932092) (lf 2031716))) (node (node (lf 84122371432583) (lf 35737416605737) (lf 136903762043033) (lf 3506497)) (node (lf 86321931657363) (lf 68723839311925) (lf 1013431976446263456) (lf 3441021)) (node (lf 51131384569883) (lf 581699) (lf 16040927441) (lf 117659019165736)) (node (lf 15503532199) (lf 5436465167) (lf 3162371) (lf 15503532199)))) (node (node (node (lf 1597587) (lf 10994736881380318609442) (lf 15101206735) (lf 3178773)) (node (lf 112711552868493) (lf 12953460881) (lf 68725718491165) (lf 3490135)) (node (lf 5838659591) (lf 139101174472861) (lf 1908841) (lf 92369177608216)) (node (lf 157234323701774) (lf 127007486173319) (lf 1859763) (lf 15772155968))) (node (node (lf 1105927) (lf 11611185293) (lf 14698569875) (lf 3227943)) (node (lf 44533509398541) (lf 103366241173668) (lf 16980353181) (lf 3539297)) (node (lf 153933305774088) (lf 8523341871) (lf 1925347) (lf 98966515908636)) (node (lf 319523) (lf 1679555) (lf 16980598971) (lf 15772336214))) (node (node (lf 7305658333200028598407) (lf 12819243183) (lf 122610110881943) (lf 3375413)) (node (lf 12013756563) (lf 12685107379) (lf 23623114844) (lf 3285391)) (node (lf 6107144219) (lf 175926223011888) (lf 13503584176538449985582) (lf 14362001443)) (node (lf 98967590600869) (lf 14027432133) (lf 210015244730478) (lf 15772467302))) (node (node (lf 92918464454789) (lf 11215841098488869093392) (lf 1117015867454570648) (lf 3408201)) (node (lf 86321931657349) (lf 33538661785629) (lf 13134568226422340206660) (lf 3383707)) (node (lf 88521223397525) (lf 1728707) (lf 130857723297968) (lf 11275165736)) (node (lf 1384489) (lf 12322920481182758518798) (lf 3252619) (lf 1384489)))) (node (node (node (lf 1409392645) (lf 1532079) (lf 123709085556881) (lf 3375385)) (node (lf 918828891648401540) (lf 1482931) (lf 123709890977949) (lf 3490139)) (node (lf 118207768879239) (lf 139100905906333) (lf 7047258153) (lf 13087473688)) (node (lf 106113677893777) (lf 5436399685) (lf 2040040) (lf 14362894422))) (node (node (lf 4764917767) (lf 15906218125) (lf 120960776290500) (lf 3424553)) (node (lf 6493974569610265067656) (lf 103366241058964) (lf 140202833862875) (lf 3457381)) (node (lf 119307817394327) (lf 17114341567) (lf 68726792429613) (lf 117658213859356)) (node (lf 29140078370853) (lf 1794255) (lf 68726792364093) (lf 15033204832))) (node (node (lf 2751537159) (lf 12819226767) (lf 972895731106496662) (lf 3522869)) (node (lf 29138736029715) (lf 1548349) (lf 123710025212113) (lf 3391859)) (node (lf 120409073868947) (lf 106115557105825) (lf 17114718415) (lf 1925155)) (node (lf 1368103) (lf 14832738501) (lf 140204578824415) (lf 2031723))) (node (node (lf 756683911430455428) (lf 106114751783057) (lf 14967087323) (lf 3162443)) (node (lf 12147957909) (lf 95509714816837451367415836) (lf 1892455) (lf 3506559)) (node (lf 121506840682637) (lf 6778560517) (lf 129757943038128) (lf 139649252048936)) (node (lf 10920940888539839889416) (lf 14027448463) (lf 3350935) (lf 10920940888539839889416)))) (node (node (node (lf 10000343173) (lf 3288703013) (lf 1728595) (lf 3490073)) (node (lf 5301739535) (lf 1466515) (lf 15101305037) (lf 3342685)) (node (lf 963853893275631750) (lf 9298010295745849426076) (lf 16712016041) (lf 126454038577176)) (node (lf 123705863905425) (lf 1477224662940811272) (lf 2056315) (lf 2031683))) (node (node (lf 11208302727) (lf 4228259887) (lf 120960776175764) (lf 3162411)) (node (lf 7674638256168252850312) (lf 11946737814) (lf 140202699612375) (lf 3424615)) (node (lf 7969714099905612644488) (lf 1144019871287689390) (lf 16980484269) (lf 10469859356)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 1711436585126035516) (lf 138553498501216))) (node (node (lf 22541666230281) (lf 1450033) (lf 16711885015) (lf 3350935)) (node (lf 29138736029701) (lf 68723570860085) (lf 1013431976714764496) (lf 3219847)) (node (lf 119859250946194) (lf 869299194305052832) (lf 140203773452463) (lf 98967321215016)) (node (lf 10847144907794593103878) (lf 8707854109071898083468) (lf 140204511707326) (lf 16913465468))) (node (node (lf 24740152582149) (lf 97318390276241) (lf 9224371956933029675162) (lf 3293515)) (node (lf 6641530511650192507012) (lf 103916399665309) (lf 128108608643239) (lf 92368640737296)) (node (lf 8117414155484147122316) (lf 5839118407) (lf 811091) (lf 15772057652)) (node (lf 128104984289447) (lf 16040845519) (lf 3547567) (lf 128104984289447))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x110a3f2c3830885 0x12bc3a147e78712 0xb5c17285c90fd3 0x186c36d86a68fd7) (w 0xaf23f7c4cf0fdb 0x16842e847f1852e 0xccc19c821a8fe7 0x1fd62bd85d08667)) (q (w 0x1122359c6e50d65 0x1fde30b86010d0e 0xf6c04b47f9825a 0x1fee2608452812f) (w 0x19b43fec6ef0d0d 0x200637286e28fff 0x20162dc88038d4a 0x14d42448807899e))) (q (q (w 0x202e2c785069013 0xdea406c5890bb9 0x109c21b84390056 0x5bc0658158901f) (w 0x604168815e8197 0x1ff430b416f82f2 0x1112409c4451023 0x162421c48158b06)) (q (w 0x170a40cc5c3102f 0x1bbc376481b8b56 0x174440fc6e1103b 0xa92410c5a10b7a) (w 0x160c172882381ba 0x209e0848448904b 0x171a414c4eb09f1 0x3dc21c482b8b56)))) (q (q (q (w 0x20be3728662905b 0x1a8a418c6df0cf1 0x20d637688338dde 0x1b54346483789a6) (w 0x20cc34348398d82 0x1aae35686aa9067 0x20f6269883b8cce 0x173a41fc82f0ca1)) (q (w 0x16ac2e248418af6 0x211637786609087 0x86a397c0f70e5d 0xa2c1b1484784fa) (w 0x212e07b875e9093 0x1712426c0f70f01 0x17f4311484f8b16 0x191c350867e8bfb))) (q (q (w 0x86a311c20f0756 0xac2428c52d0ab2 0xd6a429c0ed0536 0xc8415e48558516) (w 0x216618485c690af 0x192610785f70c91 0xaf242dc4250871 0xa7c15e485d866e)) (q (w 0x21862c084f290bf 0x86a431c3150b8d 0x3c439748658b5e 0x219e25784388e5f) (w 0x86a434c2970561 0x1b94328486b844e 0x1e863d0801090db 0x12c4437c53d0b95))))) (q (q (q (q (w 0x3ec18a82b090e3 0x21d60f082c090e7 0x1bb243bc33b0435 0x21e61a68845908a) (w 0x172a43dc83f069d 0x1bbc35d487d8a66 0x22062d385d090ff 0x11fa441c591057d)) (q (w 0x129426f48858b5a 0x191e323820e910f 0x1a1c37687f50889 0xc3c1b146ed8c02) (w 0x1b6c37348898326 0x222e24685bc8dcf 0xd2240fc81f0b75 0x20bc371488d8cc2))) (q (q (w 0x18d2447c349105f 0x1992448c6510dca 0x1b2a449c6370db6 0x20c62a683ab1062) (w 0x1b6c34548958652 0xd3244bc6f30d17 0x1b6c33848998656 0xe8c44dc6a70ce3)) (q (w 0x177244fc4d3113b 0x1b642f648a18b56 0x86a451c0030c86 0x1b6c31b48a58626) (w 0x229618088a48c6f 0xcac3f948a78562 0x201640284ca9153 0x22ae2fc86e30b79)))) (q (q (q (w 0x1354401c8030b79 0x15e62bc84f0915b 0x86a457c2970565 0x13ca181c303062e) (w 0x20d42e848b1837e 0x22d619584d31167 0x3422fac5f70be9 0xa742c945f78536)) (q (w 0x1a3e356868e916f 0x86a45cc1bf03e5 0x1a8c26748bb853a 0x110c45ec6870c02) (w 0x140e2818596917f 0xd72460c5a10b79 0x20ec1a448c38662 0x223c2de48c5899e))) (q (q (w 0x20fe41f8348911f 0x200c26748c7854a 0x15d4115856c9007 0x22f645e88269193) (w 0x86a465c45f0b29 0x20bc2dd48cd8b66 0x2346173834f119f 0x194469c1090ff1)) (q (w 0x235e400861891ab 0x4b2310c5ff0c41 0x17b400148d98202 0x186409745ed8bde) (w 0x944126835a8bdf 0x23763f7812e91b7 0x17c09648df80ca 0x7a445d82bc91c3)))))) (q (q (q (q (q (w 0x239614b82ae91c7 0x195a31ec5ff0c79 0x228c10745ff8bfe 0x228e44d84d48caf) (w 0xe82321c643041d 0x19ec1d548e780ca 0x23a617c821a8cf7 0xbfe18882ff0435)) (q (w 0x23ae32886e50c31 0xac2476c6b30c69 0x8b415848ef8052 0x19ce36a867291e3) (w 0xd32479c0850301 0x18437f48f58cca 0x15f42e848f780ca 0x17a42f3800291f3))) (q (q (w 0x17a636a86388bcf 0x42409446398c3a 0x1804343882691f7 0x1a1e08084488c03) (w 0x186a466c5311199 0x23f6332861b8db6 0xa9a47fc5ab0bbd 0x4ba480c12f11d6)) (q (w 0xa5c453490380b6 0xd3c47e812c914f 0x194096490580ca 0x242606f812e920f) (w 0x242e0df851703ed 0x16f2486c08b0179 0x2446152890f8afa 0x17e62fc86510dc6)))) (q (q (q (w 0x134a328c0650ff1 0x242a371c4491066 0xa7c2c9491380ca 0x195448849158852) (w 0x11b42cd49118dd2 0x245e37786328b37 0x200a41fc83f0545 0x109422a491985e6)) (q (w 0x2476168831a9237 0x23a2054c2530151 0x8b418e48e9860a 0x24861b9843e923f) (w 0xd3a491c4250875 0xcac2e8492585da 0x24a62c084f0924f 0xf4c2b7492b854e))) (q (q (w 0x94c055492d8aea 0x24be03281f884a7 0x1662498c3830891 0x89c157493388c6) (w 0x24d611585c50b16 0x24c4408c811024d 0x24e613c8360926f 0x24ee30b80d3024d)) (q (w 0x24f60a6814f0c45 0x166249fc6db0de5 0x14642cb494188d2 0x844109833e9287) (w 0x1c002811e928b 0x7441168868928f 0x1ad24a4c94703a6 0x114a35ac5bb0dce))))) (q (q (q (q (w 0x18f40fa46e78972 0x23be47788e49297 0x46c3d0494d852e 0xbec185821a929f) (w 0x254e142821a92a3 0xaba4aac28506c5 0x255e109829903a2 0x2566025804d057d)) (q (w 0x239406480290f41 0x188a4adc2970562 0x13f24aec5470a92 0x14642ce495f8afe) (w 0xd8c19a895092c3 0x2544461496386c2 0x258c14282790436 0x259613c88e89187))) (q (q (w 0x1afa4aac30512a9 0x24fe27c85d5127e 0x139a360c6d50d81 0x12e42734967881e) (w 0x125c2714969881e 0x245c35d496b896a 0x245e04e893c8d77 0x52c04d809d0cad)) (q (w 0x26e0c5818f029a 0x52e2a2837d0a19 0xcdc2ef85010575 0x75c08082be8a03) (w 0x1ade36a86b692db 0x25be0a2801f0281 0x247a4b8c481087d 0x247e15982b1059a)))) (q (q (q (w 0xac24b9c24d06c1 0xcd44a949758b16 0x254e1ae83630662 0x86a4bbc1e90575) (w 0xcdc15d49798662 0x25f622e891a92f7 0xada4bfc37309e5 0x21aa4c0c01f0042)) (q (w 0x104284486b849e 0xadc14c886a9307 0x10ea4c2c3630562 0x161c2ef498781ee) (w 0xccc49c49898a1a 0x26362a885dc9317 0xe922fac5f50005 0x25cc15d498f80c6))) (q (q (w 0x7ac15f4973866a 0xd8419a88e89323 0xb3419f499386c6 0x15642a881ec932b) (w 0x20824cbc5df0576 0xcf443b49998656 0x266e10b831c90ef 0x177c4cec2550575)) (q (w 0xafa4cfc5ab067a 0x268614b87f104a2 0x26524d1c4eb09f5 0xaca4cac7f11342) (w 0x19ac33448f191e2 0x269637c834b0cd3 0x13f24d3c8770fe1 0xac24d4c38309d6))))))) (q (q (q (q (q (q (w 0x1fc24d5c297132a 0x267c45249ad866e 0x23342ef499f852e 0x26c602482ba935f) (w 0x10e235fc6db0d7d 0xcd449c46db8942 0x24e618682fd0436 0x26ce18682fd0435)) (q (w 0xc7a4dac50d0fa1 0x177a18fc211042e 0x1ffc1d149b78b16 0x26e6011843a8fff) (w 0xcac2d089a5124d 0x18a63358628934b 0x233240fc81f0fe5 0x26ee2f185e10ab2))) (q (q (w 0x26f63e982ed0e79 0x21e6454832b10f1 0x25964c9896512a5 0x26142c5852b0b89) (w 0x2616184835d0562 0x264e012822f03a1 0x94a04bc027012d 0x1140544253808a)) (q (w 0x2a62968560808b 0x13b21cac36d0729 0xdb41c944ed86e2 0xdee1b5837a8727) (w 0x14ea2a1c52b0a85 0x148c29c453b8a46 0x7760d781dc8a73 0x153a0efc1af03bd)))) (q (q (q (w 0x14942a6454f8a4a 0x71e0d681c68a9b 0x24c22b0c5111351 0xc4c49a49a98212) (w 0x203e1dd880e926b 0x257248cc48d1231 0x17cc001495d8a4a 0x17ae2f580028be7)) (q (w 0x6a001c5f10005 0x18fc107401b8bf6 0x17ee320820e8be3 0xb2a107c645041d) (w 0x196c165463f8cb2 0x190633b83aa8597 0xeaa322c6790755 0x19fc1d546598cfa))) (q (q (w 0xeae34083aa8cb7 0xfba1e6c6830799 0x1a4c23a43ef8d0a 0x19e634a84748cef) (w 0x161223ac69708e9 0x1bbc31345858dae 0x18fe377863e8c4f 0xb2a33bc6ef0ced)) (q (w 0x1b941e642cb8dca 0x19e63728678879b 0x182a2c2c6e50b09 0x1b5400d460b8daa) (w 0xfbe36a83ee8037 0x11d230fc6ad0c3d 0x19ac31244758d5a 0x1836335860c8c4b))))) (q (q (q (q (w 0x19022f8c6dd0be1 0x1b7c2f546418dba 0x17ee36f85fa8bd7 0x18ba322c6df0c89) (w 0x1b3c001462f8db2 0x83e367820e8007 0x181a32cc6cf0cb1 0x1a8430946078d42)) (q (w 0x19ae350869c8c27 0x196a2f9c6a10be5 0x197c304465b8d42 0x18ae32f862a8c13) (w 0x4230ac65f0c29 0xdbc00843b5876a 0xdae1b5801086df 0x4232fc74d0021))) (q (q (w 0xdc4008436d86da 0xebe1d7801086e3 0x421ddc3bb0021 0x1e94008467d8eca) (w 0x1a063cb80108cff 0x42341c79d0021 0x1c0400846858e2e 0x4639a80108d27)) (q (w 0xefa007c00f077d 0x341df40098012 0xefe47182c0801b 0x24aa34ac3b1101d) (w 0x6fc27a4697837e 0x6fc43082a28d3b 0x23c401081d08d43 0x1acc35046ad8566)))) (q (q (q (w 0x3c3d046a190da 0x1b3e3ec8009001a 0x1b5608a811106d5 0x1b5e08a81110f41) (w 0xac236cc1e70a11 0x162c2d988f1063a 0x1b7643b82bc863b 0x148c11183c90c45)) (q (w 0x17b21e4c4f109e6 0x11142248423070a 0x20420583cc8dbf 0x20629a848f06ea) (w 0xa5c1e6c1cd0565 0x220c0f2836e8817 0x1bbe20784de8dcb 0x10a41b54701897a))) (q (q (w 0x62c48b818e8e2f 0x172a39ac18f013e 0xce41b0474d895e 0x1e5e43d82a28ecb) (w 0xd7413b828312f1 0xcd41b0479d86c6 0x1e744d982770f4b 0x203e1b9843c8f3b)) (q (w 0xd3a43dc4050181 0x95c05b48e385ae 0xa41574917849e 0x86c495c9570532) (w 0xd8c1ae8935049e 0x228c1d24935930a 0x171c11588649147 0x117c2cc48658b96)))))) (q (q (q (q (q (w 0x7640ed865692af 0x76e2d585e083b3 0x74232bc3091269 0xabc15880290462) (w 0x24d62e585c70b16 0xa6614c892b0561 0x25e614182770435 0x7ca4c2c0db025d)) (q (w 0x256a0f9c1af035a 0x20d426749bf823a 0x270e25f86ce9383 0x271647f81db07fe) (w 0x271e06981b50569 0x16bc2e349c9852e 0xbdc107865c9397 0x4bc4e381fa841f))) (q (q (w 0x184217bc6370c36 0x121426740038006 0x19761ed80988c23 0x10e24e6c02d06f5) (w 0x171a4e7c4af01f6 0x16ac42189c507ba 0xf7424c86ce938b 0xf762d588430b8e)) (q (w 0x17ca4e8c0fd0871 0x3433f49d381aa 0x174233fc7dd0012 0x41c096432d865a) (w 0x13c43a949d580a6 0x185a4ebc1ad0366 0x18a40c549d9903a 0x13ac0ef49db8df2)))) (q (q (q (w 0x277e2d285bc93bb 0x4ba4a7c11d129d 0xa5c15a49e181a6 0x4b401a81f693c7) (w 0x279631e862100a6 0x148c32086c50a75 0x17c432546c58446 0x88c29d49e784e2)) (q (w 0x6600c812e8a77 0x26ea293c52709e1 0x27a619b835b060a 0x27ae0d781ad03ed) (w 0x277a4f6c2210b7d 0xc07249ef85ba 0x7dc4ee84f28007 0x27c601b84fc93bb))) (q (q (w 0x27ce121823d1345 0x17d200cc0590031 0x704097812d018a 0xc2443441f183e2) (w 0x27c601a89f093eb 0x7da4fbc5510ae9 0xc2447249f980ca 0x7c64ea81f093f7)) (q (w 0x17b434d80d50921 0x1b224fec67b0cb2 0x14ee291853b0c92 0x14a629485250b9d) (w 0x1b2619285a90ba1 0x63a4ffc99f0b8d 0x27c2120c23f0482 0x109421e4a0189d6))))) (q (q (q (q (w 0xd24163818c9407 0x27542f686430646 0x281e29985c2940b 0x173a504c0650745) (w 0x149a505c4d307ca 0x8842dd45278a46 0xc941a44a0d8a6e 0x284620383a2941f)) (q (w 0xdaa509c0c50005 0xc8c2fd4a15805a 0x16dc0ef83490c5a 0x7dc27984f509d6) (w 0x13d629380590032 0x149e16e83230691 0x15e629b85791419 0x4ba2dbc1e90585))) (q (q (w 0x188402989e5138e 0x279611189ec938f 0x27b60e0805903f5 0x4b409780351425) (w 0x4a20f9c1f303f2 0x18e40fd4a0d8c3e 0x15442854a13825e 0x4bc4e481fa942f)) (q (w 0x109407d843c9393 0x286e19085d09433 0x272250ec9ed03e5 0x15324e4c6210c7a) (w 0x18bc0ef4a1f8d9a 0x10ec1eb84b29443 0x28962ab88a09447 0xc4c513c53f1085)))) (q (q (q (w 0x4040eb82c29453 0x196c36385389457 0x1b1e369854c8a73 0x133c369c7ed0259) (w 0x2292517c101145b 0xb745074a318ab2 0x9841338646941f 0x15540f485069467)) (q (w 0xc1c07d8868946b 0x27a414289ba946f 0x3434049e9866e 0x28e63d7800f0012) (w 0x13d251dc33506b5 0x9841338003036a 0xa844e489c713c6 0x19bc359863d0cd2))) (q (q (w 0x1884096812f018a 0x2ac05d40038cea 0x1c1c0af800b00f2 0x84c11383ad0762) (w 0xdec202840d0422 0xb41d2817f03a2 0x4844f180031326 0x1f1c3cf875903de)) (q (w 0x28641b982970f22 0x12343a180fb00ca 0xe92001c7b10902 0x7da27ac4d31136) (w 0x18dc09681f11456 0x188c29386650c36 0xcf411d875904ce 0x7c63cf87d70756)))))))) (q (q (q (q (q (q (q (w 0x199430d86371439 0x101c27a489b869e 0xa5c3c887e103e2 0x28641b984830912) (w 0x1204246874300ca 0x19a450741f18f62 0x198440e85d0938f 0x188c1928a0f13c7)) (q (w 0x7c42d084f5080e 0xbfc11d889b04ce 0xdcc032800305ae 0x122424187431432) (w 0x1d641508481091a 0x1f1c3cf87d90fae 0x2362001c7910f62 0x15c427f82c300ca))) (q (q (w 0x179425f86cf0832 0x10942c984ed0aa2 0x14cc29a862307c2 0x16fc2cf85a30642) (w 0x1e7c3ec88030692 0x188433487e1052e 0x9b4383825f0d5e 0x1a9440089ef04c2)) (q (w 0x1d643eb87c7099e 0x644ee41f184ce 0x3144ea80e50382 0xbb4032812d025e) (w 0x17ec309862d03e2 0xa8413082671466 0x18843d887d70eb2 0x27bc35986af0c7a)))) (q (q (q (w 0x1f1c26786a51002 0xbb403281f28033 0x18f400c834f13da 0x133c35786690c42) (w 0x663e3879f0542 0x3961a6889303f1 0x207444c83430fe5 0x200c35786a30cd2)) (q (w 0x640f8c5a1099e 0x1792001c7910006 0x145c3e340198b0e 0x1152001c00303e7) (w 0x19a41a44343929e 0x19a447189c889ff 0x184e212845a8b7f 0x191a44dc89d09a9))) (q (q (w 0xd3c192832905d2 0x28c44e2489d869a 0x1f64514887711fe 0x278c1a448d98fbe) (w 0x12444e2c2db11c7 0x188c34c83250b52 0x75c0fb49c98c82 0x251431e82c313ab)) (q (w 0xb41d081d10cea 0x286415a8373036a 0x12143a1831501f6 0x227c1e184071392) (w 0x1d640f7845b06fa 0x145c3ef879f0fae 0x23643f082970f8e 0x1e4413382610902))))) (q (q (q (q (w 0xb1c1074675884a 0x19940c5834902ce 0x185c30d832b0c4e 0x1f5c3ac8101025a) (w 0x18844f08a02841f 0x134c27a86af06e6 0xad41d689cc858f 0xc5407d8a19098a)) (q (w 0x272423884850e86 0x19d416383c3080e 0x1e7c3eb87590992 0xa5c3e385170fbe) (w 0x984133820f0902 0x1e4403288d90fc2 0xd44fe420f8542 0x4b409789ed03f2))) (q (q (w 0x2274332861b0c6e 0x190432d86990922 0x23d233ac0650a2e 0x1d0c18a82f70656) (w 0x1f5c3ac8675090a 0x1f1c28b87df0f3e 0x134c1e1840700ca 0x145c10785bf0d5e)) (q (w 0x1f8414b80650f8e 0x282107c79111b2 0x17ac502860507d6 0x228c44d8377006e) (w 0x31431486690a2e 0x1abc310812d025e 0x188a01bc065099e 0x52433b42f78d92)))) (q (q (q (w 0xcac4c987f502fe 0x207418a84af056a 0x58c33b43eb8b4e 0x19a419587f50692) (w 0x194310812f103a 0xfac3a141638b4e 0x101c20482f702c6 0x98413380d3006e)) (q (w 0x16fc40e812f04da 0x133c35786a30c42 0xa5c46c87e1041e 0x1e7c3eb875903de) (w 0xc3ef87910f62 0xe03287c70a2e 0xde30d86650691 0x174a0b1c8fd025d))) (q (q (w 0x21142e9420f903a 0x127436743eb869a 0xcac1f544b18962 0x7a4290892c87d7) (w 0x175c4ad88e906ae 0x12fc26089970d9e 0x27a44b2897b023a 0x1f6414b8337135a)) (q (w 0x175e19989ba8b7f 0x1f843d881ef0b7d 0x19cc1d245bf8006 0x19d6096840d0c3a) (w 0xa1413c8333135d 0x1b261c6850c8cef 0x1d0a44ec3770741 0x2752451c48d146e)))))) (q (q (q (q (q (w 0x40415b82bf036a 0x18f4097812d01a6 0x200c35782d70c42 0x168414b88a3099e) (w 0x1943e385170006 0x26fc15f45bf8b7e 0x18742f481f703ae 0x27ec06981b5025e)) (q (w 0x1f7c184829713ea 0x1f1c28b80650b7e 0x173a001c0030f62 0x21405e45bf8a8a) (w 0x10ec1eb837a9147 0x1c07688d98872 0x23f64e087f291eb 0x26ac4ca892b067d))) (q (q (w 0x742495c7f11342 0x17124adc8e5129a 0x265610d88a50a7e 0x200a4cbc9570005) (w 0x17642c949af8b42 0x112c22784ed0fe2 0xa5c2cb85990a32 0x14bc22585928bb3)) (q (w 0xa5c2ec85990a62 0x1234176888e8897 0x223e46783488bb3 0x13ca467c8930689) (w 0x6b40d989eb11da 0x1f74007867e91db 0x83e10786a28cff 0x26fe212845f0871)))) (q (q (q (w 0x4b24e0c83b099d 0x7e60fc89c98c72 0xaec3f881d70202 0x59c26749d5852e) (w 0x1994353818b0692 0x59e30b861b0c4e 0x4924eec481099d 0x123426749e18c36)) (q (w 0xa1413c821a93c7 0x4bc3f684d293db 0x27be14783628fdb 0x13b2417c82f069d) (w 0x10b41b744ed8a5e 0x133c41a85ce93fb 0x283e2d085ce940b 0x177a50cc08d0301))) (q (q (w 0x12ac40d4a1d8ab2 0x165c0014a2b8a7a 0x28f62cf88029463 0x1b7251fc48d05da) (w 0xa5c45788f11292 0x1cdc51f85929483 0x1ebc52080fb0862 0x166414b87b30f0e)) (q (w 0xc4cb81ef0242 0x28c4001851909da 0x28a44cf895a947f 0x1ebc0f78a3f1483) (w 0x25244574a3f932e 0xcac2ec873701f6 0x1ed42d087871256 0x3ec17f82b09293))))) (q (q (q (q (w 0x7bc09089489487 0x4b24a4c997147e 0x24ac195810102ce 0x28fc3da806503de) (w 0x21cc39b89970f0e 0x265c14b89490f66 0x4b446b85bc82cf 0x26b2439c10105ae)) (q (w 0x21cc1ad48d7945e 0xc8447e48738fe2 0x275412f88729257 0x235c3da85a11256) (w 0x143c51b8737091a 0x265c0b38a3100ca 0x27d4219859890e7 0x21cc3d98309126a))) (q (q (w 0xc0b3899703de 0x59e20384d28007 0x13ba439c9f30699 0xdea277c3750a6a) (w 0x1b2c2a7453587b2 0x235e0f082ba8a9f 0x141a4a4c4bf08a5 0xe4a281c5050a06)) (q (w 0x114602583f908a2 0x134a233c4670b31 0x7404c4997881a 0xb0200ec0bd017e) (w 0x2aa4eac1d70202 0x10fa4f9c4010086 0x24e44a94a2f8942 0x28c62a886769273)))) (q (q (q (w 0x227a4c1c03f1305 0xfc0a14a3f8706 0x15ec2224a45857e 0x133c4198444948f) (w 0x292e08c84549493 0x26cc1ad85651085 0x24622b2c8ff0ab2 0x14fc2e549198b42)) (q (w 0x4644418456949b 0x29461fc8394949f 0xd72529c45708aa 0x292252ac9550666) (w 0xb40e84a578902 0x50401e814694b3 0x200c2bd8a4894b7 0x297e47881d094bb))) (q (q (w 0x109c21e4a618566 0x257e4af87e494c7 0x1112532c405017d 0x9644ce4a678ffa) (w 0x29a62128456933b 0x29ae07e80ed0cf9 0x26c614b89b10fe1 0x299a4ffc5ab13fd)) (q (w 0x134c45a86a30af6 0x47c01e80ba916b 0x299e22781a713e6 0x1d9a536c4050ae5) (w 0x26dc4bd4a6f92ae 0x7b2538c1e90abe 0x22cc2674a738092 0x1714240859f1167))))))) (q (q (q (q (q (q (w 0x41408585f494eb 0x29de33d83ab0dbe 0x13e2115c22b06b5 0x13f253cc4491072) (w 0x4040eb84491072 0x2ea53dc2bd0576 0x260612b81d11302 0x216a53ec27906b5)) (q (w 0xcc4435485b88ba 0x19b41d14a7f91ca 0x2a0e25085ca9503 0x29a23cec1a30f39) (w 0x10845244a85823a 0xd3a544c483150f 0x19524f2c2eb13ca 0x2a2e1528a0d941a))) (q (q (w 0x2a3621b802b0871 0xadc158829b1429 0x2a4606e8128951f 0x1392549c46b1059) (w 0x12f42f14a958836 0x64c0ad4a978aae 0x2a6618785ca82b7 0x171a54dc55d0a19)) (q (w 0x12bc2e44a9d861e 0x2a7e18685c48b93 0x1ae2550c41109cd 0xfe422b4aa38bfe) (w 0x117c22a43f988aa 0x2a9e334834e954b 0x10ea554c63503f5 0x10e2555c43907ae)))) (q (q (q (w 0xe343fd4a239446 0x2abe2608aa4955b 0x2ac6229804b08a9 0x115a559c42508be) (w 0x10542744ab58092 0x2ae629e837a956f 0x219a55dc0610259 0x2af6212846101e2)) (q (w 0x137a55fc5890b8d 0x10a421c44df8976 0x221625a88849583 0xf4c21b85890b85) (w 0x68427343d3879e 0x167628f859c9587 0x1992562c42b1561 0xb9c1514ac78ce2))) (q (q (w 0x2b2e43f84fc9593 0x302566c8370ba5 0x2b4620c8acf811a 0x114a569c1ef0a41) (w 0xc841614ad5872a 0x2b6614f82be95af 0x291256dc1e7040d 0xd9c2214a45822a)) (q (w 0x11b42cc4add86d2 0xb02570c79f15bf 0x128421b4ae3866e 0x2b9e0f382be95cb) (w 0x293a574c0f70565 0x1312527c03f0082 0x163c15f4aeb8762 0x2bbe07b89f495db))))) (q (q (q (q (w 0x2892115c22b1085 0x54c0684a25897a 0xb9c1a44153885e 0x11541c889fc885f) (w 0x9cc42349fd88b2 0x16562348594908f 0x13e427e824703b9 0xa5c07d82b295e3)) (q (w 0x34007868495e7 0x17da57ac7230012 0x22122fbc42901da 0x23fa442c4950856) (w 0xb3410d4af790ee 0x2be62e385c3046a 0x1141608043014d 0xa400f8202808b))) (q (q (w 0x29e2158948803f 0x222e2d082f31115 0x252608c846508b1 0xc6e10882170635) (w 0x2b260d681b11591 0x1122041c3cb0105 0xf2e1c185611072 0x16bc1188a3b0435)) (q (w 0x171c2e589350402 0x165c4fd85990866 0x2bee3ab89f50612 0x4b406981011355) (w 0x2bf631d861f025e 0x147c3a3806503ee 0x17340d681af0a1e 0x1234176880295ff)))) (q (q (q (w 0xd0457f85969603 0xac4064865e95ff 0xaec0f088a5129a 0xa5c3ab87f11362) (w 0x7e00f840a9607 0x1d4c205c3cb0ea9 0x474104874f0a3a 0x2c1608081af007a)) (q (w 0x165c0d7851d0815 0x197c08d874f0ea6 0x7e080801f160a 0x9405d840d0df9) (w 0x3cc20288af0d5a 0x4443a7865f116a 0x2bfc3868119022a 0x1d7400f89410ea2))) (q (q (w 0x93c19e874b0202 0xcd44d0825104ae 0x724520401f852e 0x7c45282af10ee) (w 0x1c32079c2970eae 0x2bec3a580f715fe 0x7c45282b10eba 0x7e07982970eae)) (q (w 0x1d1c0328afd13d5 0x7c58187571482 0x1d3a079c5970a1e 0x4040d781190796) (w 0x102c079870c8817 0x27d445381e90eaa 0x1d4c14b82bb0fe2 0x3ca205c01f0eae)))))) (q (q (q (q (q (w 0x197c386894d0612 0x166420580c90266 0x7e00f87f11362 0x2c1201bc0370251) (w 0xda079c0490402 0x1cac17680d30202 0xc8400f875b01f6 0x3f432f41339362)) (q (w 0x29ea099c0c90266 0x2bfc1c1875d10ee 0x6cc3ab89570e9e 0x143c099829711e2) (w 0x14643aa41338b2e 0x27aa099c5970266 0x27aa100c0651392 0x143c100440b8c72))) (q (q (w 0x1d761c188d28403 0x8042cb48a780ca 0x29fc10442018202 0x26c401e804901e6) (w 0xac415780c90cbe 0x3ce14b8757129a 0x3cc474833511ad 0x4cc3a582010e8e)) (q (w 0x165a079c2970eae 0x2b2c33041338a3e 0x1d3c1a485150706 0x8060d981af1196) (w 0x102e032840b025d 0x7ac3aa82010a1e 0x1d1c07680fd0cbe 0x1d2c48f80d30266)))) (q (q (q (w 0x1d5c16b88e905fe 0xa5c15f89a1003e 0x7e07987f10642 0x1d1c28780d30815) (w 0xabc15f859703fa 0x3cc14b801f0562 0x7c56f870c803f 0x6bc1c184fc803f)) (q (w 0x46422b40f38366 0x6b40d789f883fb 0xabe07e83cc8403 0x4aa00fc01f0eb1) (w 0x33408f43cd8212 0x102e15d82d503ca 0x13c232fc81d0fe9 0x210422248d78a66))) (q (q (w 0x253652781449083 0x23fa4f5c5910565 0x40422d49f98aa2 0x25544c588e894f7) (w 0x2b7c3ac495594aa 0x18436989969317 0x230c0cb86fd0212 0x166423487510eae)) (q (w 0x6b415380dd0e56 0x6c400f874910da 0x7c56487488dfb 0x1d4437e874a8ea3) (w 0x262c386875910da 0x1d2e28c859a8dfb 0x1af407989430ea9 0x1d62079c7590dfa))))) (q (q (q (q (w 0x3ce079850f0b2e 0xa8a37ec29d0575 0xb5c43e47518bfe 0x21f62c4843c8eaf) (w 0x1cae39584af0b92 0x1582490c0d31241 0x14643aa82010d76 0x165c28781af0ea6)) (q (w 0x1caa100cadf0e1a 0x37416b853306e6 0xa8c4eb84f301a6 0x1af42ff86b3054e) (w 0x1d4c3aa85610d86 0x6b40d881af0a3a 0x1d6c00f87490366 0x3ce2cb850f01e6))) (q (q (w 0x1c3407982010e8d 0x12bc2e340f395be 0x1aee1f984e88403 0x1d62395c3c30921) (w 0x15ec22140f381e6 0x134a1f1ca0b07c6 0xe6427e475b880a 0x17a435b81f709e6)) (q (w 0x6bc327865310fe 0x10ea0d7c1b3035a 0x23b4153837301a6 0x1d4c3aa8065035e) (w 0x119c28785190e1a 0x1d1c212845f1196 0x1d240d681b10266 0x7e079874f003e)))) (q (q (q (w 0x2a2079c1190281 0x6b62b7857707ea 0x6be0cf841b09cd 0x6c6212845d0db5) (w 0x23fa0d9c30f10e1 0x7c3ac43998ab2 0x1c365708714803f 0x2aba38ac4251549)) (q (w 0xf441e94747884a 0xf4e24c869487a3 0x15e218ec5ab0639 0x136c5334579843e) (w 0x1a5621488f489b7 0x136a3a4c33d14e1 0x7244fd44db826e 0x1d4e27588b08e9f))) (q (q (w 0x1d5600f80db13a5 0x3ec18a897510c5 0x7141534759895e 0x14fc143857690c7) (w 0x232e1ec85ca9163 0x1e343ae89570f0d 0x147c3b080650a32 0x23b62cb8adf0e26)) (q (w 0xe0c2118105088d 0x1ab4035836e91eb 0x13e2356c5910042 0x25d627584f98706) (w 0x172a4c5c5ab0b25 0x11124e9c53f0626 0xe0c22349d7820a 0x3dc52f8ae894ab))))))))) (q (q (q (q (q (q (q (q (w 0x299e08083ca94bf 0x29c623581a1028d 0x80a157c297055d 0x14b4474884704aa) (w 0xdac259843c84ab 0x10f2259c3af0776 0x26bc3f04aa586f6 0x1f7c3a18955091a)) (q (w 0xc1c18482d70fb2 0x15ca4aac13708da 0xecc1dc852b083a 0xd5c10181e311d2) (w 0x1ac09e8255033a 0xacc2c8829b0966 0xbe418482af01ee 0x11b43ec4255860e))) (q (q (w 0x12cc0f182c08537 0x23a418383090dca 0x4f41a982af0536 0x2a920f1c0f712aa) (w 0x17dc0ae83b108f2 0x3dc0f183b18852 0x255418382f9055e 0x3dc35684b283c7)) (q (w 0x9540f1806b0762 0xc2417c830712aa 0x11220f1c2af01ee 0x78c43442559066) (w 0x4dc16041e381ee 0x11b40f187bc85f3 0x1ac08a814283c7 0x12ca1d8c1e301ee)))) (q (q (q (w 0x164446c441d86de 0x78c15780f70562 0xec434a841c8967 0x78c2598309060e) (w 0x1a4a0f1c0f7055e 0x1c140068009001e 0xec635d84e2855f 0x107620a84a709c9)) (q (w 0x1a5a259c45d15c9 0x169c2e745f78d66 0x1ab608484448d27 0x4b22c6c58d0879) (w 0xf0c26746bb8212 0x7c04d46e589a6 0x1c1600f893c8137 0x76249ec01f12b9))) (q (q (w 0x7c1e441d9803e 0x179e00f85e68793 0x17d22f5c01f0bd5 0x7c2f645f5803e) (w 0x17ce00f85f28bdb 0x1cd2323c01f0c8d 0x7c3244735803e 0x190e00f86428c93)) (q (w 0x17ea2f8c01f0be1 0x7c36f45fb803e 0xbde00f82f68dbf 0x28ca311c01f0c45) (w 0x7c4f34955803e 0x14ee00f853a92bb 0x130a00fc01f14ed 0x101c31149e788ee))))) (q (q (q (q (w 0x29de19583489467 0x2a9639284610f61 0x2a9422f846d0e31 0x39c07787a0954b) (w 0xcac47c88c6955f 0x196632c869a9593 0xc42fa469b8e56 0x59406c818b031a)) (q (w 0xc40c64acb81c2 0x2b2c39540318316 0xf941d586410d32 0x149426784d30dca) (w 0x199c35586610c4e 0x1a6623b84c487cb 0x174c1a4879f07c9 0x2b2419588810fe6))) (q (q (w 0x2b2e2f986468e57 0x2b8606280c70315 0xe142a685ed0d99 0x1b363f2844307d2) (w 0x133c3ca8481137d 0xf943fe86ab15ba 0x1cac1a486610cce 0x1fcc4408ac901a6)) (q (w 0xafa1f2c32b0ba6 0x6fc3b3472b9016 0xe5c27e4ac98f52 0x1acc28884eb09e6) (w 0xe5e37986bf0de2 0xcac1f284ff0df1 0x13fe0af817e87cb 0x2bee321862f03b9)))) (q (q (q (w 0xd7a57ec5f50755 0x46c22a4aff832e 0xf5c4654b03885a 0x232e0df82a687af) (w 0x2c1610480210409 0x13a2583c58b0b85 0x602584c1a108ca 0x246a585c237046a)) (q (w 0xe5422c491b8232 0x21c05b445993fa 0xc624bcc06d12f2 0x17b24fec211042e) (w 0x90c2a64b0d820e 0x1b740f088ba961f 0x21dc2f248bb8582 0x2c4614587708bcb))) (q (q (w 0x7ea589c0410725 0x250c3ec4b15837e 0x2c6608c82be962f 0x253258dc5970fb1) (w 0x3240a3494d822e 0x16643ec4b1d828a 0x255c51c429b8536 0x18cc3fe89a9163f)) (q (w 0x256c3bf81bf03f6 0xef41dc83b3042a 0xa2c157877100be 0xa6c57a825f051e) (w 0x1f3c1d983b9077a 0x8561a887d9162e 0x1f3c10a85131621 0xaea10ac7c5162e)))))) (q (q (q (q (q (w 0x4640a2429b83da 0xaec53982bc92b7 0xee41de8b1e94e7 0x2c7e3ec8b118766) (w 0x8644d882970535 0x29c214dc4f7042a 0xe0c3284a7181ea 0xee41d9811515ea)) (q (w 0x47a328c101077a 0x1946220865108da 0xabc36180631295 0xecc12f828f0ac2) (w 0x1f1428983bd0772 0xb040eb8b1f0ee2 0x29cc14f85990ca2 0x13dc10a82190fb2))) (q (q (w 0xa6c3bf81bf163e 0x51a10ac7c50ee2 0xa2c10a429b81ea 0xabe0d184e8842b) (w 0x140c10a85190f9d 0x8543e7852f0a5a 0xece32486c6842b 0x14be161837d0d0d)) (q (w 0x17243a046518a1a 0x8543ec46878fb6 0x16162118584842b 0x44e08980e90285) (w 0x1aea363c6691131 0xa5c52f474180ca 0x252e25184e48fb7 0x2a32259c4250965)))) (q (q (q (w 0x10f252fc4a1084a 0xb9c343497f92fe 0x14ac29882d705ca 0x9c015816e8d0f) (w 0x2c7e12586228057 0x2c8616c82e30c91 0x1ff440e87f50fc9 0xa4c14a81d89647)) (q (w 0x39603280e4964b 0x188a593c1bd0545 0xe0c4af4b2985d6 0xee423384c292bf) (w 0x14b429885dd077a 0x112c3bf4b2b8992 0x18dc0fd84c3037e 0x97c1de83b90cca))) (q (q (w 0xd3403287c50992 0xc8410a878f04be 0xee459587228773 0x14b429885df0bba) (w 0xee63ec8b1b0a1e 0xee43b8851f0fb1 0x25043ec43b99636 0x1be21dcc3b90f76)) (q (w 0x110c3fa86870ea2 0x19a43438346877b 0x1dfc0df83bd0d22 0xafc1908291052e) (w 0x1f741c1825f0582 0x1e3c58b87cf0772 0x1b1c3484347842a 0x97c1a381010892))))) (q (q (q (q (w 0x1f3c1dc87dd0706 0x1f1410a878f162e 0xb0210acb110ee2 0x147c10a43478232) (w 0x1940fd42159636 0x85610a87d88773 0xef60f6804d1509 0x257a225c04d1569)) (q (w 0xe52298c7fd10fe 0x7fc58d4687809a 0x117c1de41ff842a 0x24bc56f8722877b) (w 0x1ebc2b086c30c7a 0x2c6c28787c5077a 0x1dc40eb87cf04be 0x2c5c10a821903fe))) (q (q (w 0xb9c1f241ff8fb2 0x8662f98630842b 0x120c49e43bd95e2 0x1d4628c8b1a8d8f) (w 0x1dc42028065147d 0x14ac296851f0ae6 0x7fe58d850f03fe 0x1c8c0ff845f0f5d)) (q (w 0x1d443e7859915be 0x7fc4a087ba83ff 0x1f942bf84f883ff 0x283c379868b0d7e) (w 0x14b64e0834e8a57 0x1c8e069837312e1 0x7ea3a8c1bf0545 0xe523b8c34f1126)))) (q (q (q (w 0x35c57e477f808e 0x1ebe14982a28f1f 0x2b2a3ddc5470b9d 0x108422147c58af2) (w 0x17cc4aa47cf8706 0x224e4aa834e8fbb 0x6ee0dd826703f5 0x10241d283c709a9)) (q (w 0x1542f5864c874b 0x1f62326c26f00b6 0x108c2f641ff83fe 0x24be40a82a68fb3) (w 0x257e082810b0be9 0x25c62d282df0b75 0x191a165c2930595 0x10fa4e0c329064a))) (q (q (w 0x12a454c4a3f8046 0x2b2e20d8572956b 0x916122824b09f5 0x16ea27dc0f50285) (w 0x8f40ef4b118a6e 0x24d20efc1f703f6 0xbac5884b178612 0x288651086429623)) (q (w 0x2c6e2cf8a1b0579 0xaf419883350435 0xa5c15f4b2b83fe 0x2cbe31681de965b) (w 0xcb2131c2630c85 0x88c0fd432d8b52 0x2cce2aa850c9663 0x174249cc1ff1271))))))) (q (q (q (q (q (q (w 0x2bda59ac5a9058a 0x7fc43b4af783fe 0x98e134826290ef 0x190a134c2df0f5d) (w 0x111a3d7c323064e 0x15442ef4447821e 0x2ce619b85e0966f 0xcca223c385088d)) (q (w 0x7fc10d433383fe 0xefe0ff83be8437 0xbfa181c1ff0605 0x7fc47442ff83fe) (w 0x25460ff895091d3 0x25924b1c1ff12c5 0x7fc435496583fe 0x254e0ff895290d7))) (q (q (w 0x22924d9c1ff1365 0x7fc4cf48a583fe 0x269e0ff89a6933f 0x2236ec1ff0db9) (w 0x7fc32b400983fe 0x21960ff88648caf 0x3a006c1ff0019 0x7fc33b400f83fe)) (q (w 0x26560ff89948cef 0x290a2ebc1ff0bad 0x7fc2b24a4383fe 0x27b60ff89ec8acb) (w 0x27fa520c1ff1481 0x7fc51849ff83fe 0x230e0ff88c29463 0x29fa3cec1ff0f39)))) (q (q (q (w 0x7fc57c4a7f83fe 0x211e0ff884695f3 0x25e22f2c1ff0bc9 0x7fc45d497983fe) (w 0x3c006868283ff 0xcdc1b048bb8012 0x26ee43b89ba9677 0x2cf6004800f0cf9)) (q (w 0xbf44d988470f49 0x13ac27847a59092 0x86c14e840a967f 0x27c457841ff83fe) (w 0x27c62be82a28817 0x2d0616c82e30c8d 0x16f25a1c2ed0e59 0x156445249f193e2))) (q (q (w 0x2d1e27584f2968b 0x2d2613a82810435 0x2bc25a5c1091521 0x9f40ff4b4d89d6) (w 0x7fe19b835b04e6 0x76c47f83ff0985 0x130e29f881a84fb 0x24007800d0021)) (q (w 0x19e62d18678969f 0x15ba5a8c29f15cd 0x2d4e28d85510502 0x86a59ec00d1679) (w 0x146c36c4b558662 0x2d525abcae70b1e 0x7541014b55866a 0x2d6e125854c96b3))))) (q (q (q (q (w 0x8125aec40f09c9 0x230a582cb0503aa 0x9cc4a84b5f8336 0x1582424c84912c6) (w 0x1f5252aca551072 0x2cac4d54b619286 0x21225b1c29711e2 0x14742cb48498336)) (q (w 0x2c4e589820896cb 0x9641fd821b0502 0xb0428e880b0db2 0x2d9e15f829d0b1e) (w 0x1b3a5b4c21d0c45 0x105c3674b6b892e 0x106c27444118822 0x2dbe2ad857296db))) (q (q (w 0x2a5241cc83912e9 0x96457c4a958332 0x2daa12cc1db1142 0x12f43674b6b894e) (w 0x2d245894b71896e 0x2d5c14e880b07f6 0xe4a573c1e715ce 0x20e43f243938aba)) (q (w 0x2c4e4ac836c9073 0x1f825abc3fd0d9d 0x17b43d74b73842a 0x2dde12b836096eb) (w 0x133a0b1c1630691 0xe0c45f4b798d4a 0x64c4a8836296f7 0xe2c1c48afc96fb)))) (q (q (q (w 0x5600a83a08713 0xe2e24a84a50d9d 0x172c1d0c53f0435 0x2dfe43b827c95fb) (w 0x14fc5c0cb5506b5 0x16ac0ff4b838516 0x2e1618185c683ff 0xd8c1ae824f10c9)) (q (w 0x165c28c871e970f 0x263e206898e9713 0x15922b4c5690ced 0x76a33bc30d0666) (w 0x76e2d585df07fe 0xc5c18188770731 0xaec46d8a72862f 0x159619b85648733))) (q (q (w 0x1d5e15587570d2d 0x1b3a095c8eb0255 0xcdc4fc447788ee 0x2e2e0d0893891b7) (w 0x79c104813515cd 0x2e362af88fe95cf 0x2e3e5aa8111077d 0x1f1a5c8c5650fc1)) (q (w 0x2d5415d4b938a22 0xc341998b8c972b 0x6fc3e34b8d9366 0x1d3e3a78b54972f) (w 0x2c6a5ccc28b06b6 0xf403a4b1b8b16 0x2c160f08b049737 0xaea5cec8eb0555)))))) (q (q (q (q (q (w 0x2d265a482cf059a 0x2bda5a9c53f16a5 0x12742e34b9f8a7e 0x2e7e5cf88429743) (w 0x16bc28185550435 0x19fa281c53f0b0e 0x2bf233fc5510aa6 0x171c2c385af146a)) (q (w 0x14fc114856e95fb 0x14fc2b18af69747 0x144c59f45639086 0x15b25d2c6b7167f) (w 0x211447c4ba78ab6 0x155c23b85e09753 0x14fc29e8af710ee 0x11de2d588430b8e))) (q (q (w 0x24f25d5c3e50fc1 0x2eb62e885cf064a 0x161c2d78a350435 0x2ebe3fe87e4946b) (w 0x4b22afc55f15ed 0xa4c311405380a6 0x2ece16683189763 0x23ca5dac1b70545)) (q (w 0x2ea446348f381de 0x11ee23d815e9753 0x246a32ec0270cb9 0x117452f491b88c2) (w 0x1d4e289875294bf 0x14ea089c4610225 0xd4453f453b8446 0x1ab621086ac86a3)))) (q (q (q (w 0xe22281c5190a05 0x14444ba436786ce 0x25d60ce89788713 0x171c2e585af0741) (w 0x194a181c3030743 0x162c1614979974a 0x11dc5a28af694ff 0x6f41534a299452)) (q (w 0x2e965d48348968b 0x4fa180c3010531 0x4045b14ba980da 0x2ee651487e0976f) (w 0x21da5ddc32b0ba5 0x174a5a9c9f916a6 0x163c2a282c30642 0xdf408085090a16))) (q (q (w 0x1ff440e8443088a 0x22944e5821a977b 0x2efe2c385c69397 0x21dc2cb8ba308ed) (w 0xf925d1c9f90aa2 0xcac5d24bc185ca 0x23ec08488129787 0xe9416c853a978b)) (q (w 0x19cc35782ab0d2e 0x1884130886d0d66 0x4bc50986190c3a 0x173c50588948d2f) (w 0x1be437285290fea 0x22561b4857b0d5e 0x194480c1bf1201 0x1da43db877b1417))))) (q (q (q (q (w 0x6fc0328696978f 0x21b435987568d2f 0x204c0944757837e 0x41450682a69027) (w 0x4144094a0d852a 0x1fdc09448138846 0x17de43685f68fef 0xe94149823d0a75)) (q (w 0x19cc35782a71216 0x188443685f70bd2 0x4bc50986190c3a 0x76a153c1bf00ca) (w 0x1d5c2f743a5866e 0x1dee4a0877a8bef 0x2a62303c6070c61 0x15542ba4a13895e))) (q (q (w 0x16d428b82a69793 0x1dcc39287810f8e 0x21b43fe892e854f 0x10fa497c6190c2e) (w 0x250c1534bcb8052 0xd7c13b8864854f 0x1d5c30c83cc979b 0x1e043e380650a2e)) (q (w 0xa9c3de84a10ee6 0x1c2a153c9430e4a 0xfa458f42018402 0x2c7e0de81de879b) (w 0x2f3e04280f90301 0x2d9a5e8c3f3017d 0x108444a4b6783ce 0x2d4c3c887e1088a)))) (q (q (q (w 0x4a430b86210ffa 0xa9c27b81330212 0x126425586ce912b 0xa942c18bc497a7) (w 0x2f5e127821a97ab 0xa9c44a81330f79 0x20742a28840912b 0xdf4351850b0ffa)) (q (w 0x171a5ecc6e309a6 0x21b45ea45038a06 0x1f825eac1290c32 0x2d4c16b8bdb94ee) (w 0x249c3f04b5395fa 0x12842e3882b0b3e 0x2f7416b8bd497bb 0x42447d8617103a))) (q (q (w 0x2f7e5b287810f22 0x23ec5e2865f0c2d 0x2f7c44a465f8656 0x2e0c2bb4895854e) (w 0x2f642028bdf8516 0x79c22081ff0fc2 0xd5c58241ff96ca 0x1e940ff830d1366)) (q (w 0x42428d8b650f7a 0xc3458289b283ff 0x146c2508afd0516 0x7fe153889503fe) (w 0x225624c84ab169d 0x1514285880b0a5d 0x15ec3fa85cf0642 0x14be40e87fd177a)))))))) (q (q (q (q (q (q (q (w 0xdc61b8836d0db1 0xb6e16d82e90c8d 0x714431837710c1 0x21861e7837a8db3) (w 0xa92523ca47124d 0x163c15d4b058526 0xdf42a283210a1a 0x111422488410fea)) (q (w 0x1c925a7c7fd103a 0x7fe15381ff0266 0xb8c155821f069d 0x2d9617e89ec854f) (w 0x80616b82e50401 0x19425c2c4af1709 0x161c2c5859f0b7e 0x167c3fe881d1436))) (q (q (w 0x286e13681fa8b7f 0x42435d8b4f0c2d 0x2f660f48302977b 0xc0c0f480651779) (w 0x2f860f3852e977b 0x1d0c3c884af16a5 0x37428d8be10cc2 0x185c3a04b5383fe)) (q (w 0x1dcc2578bbc97c3 0x7fc06e8b530e86 0x1b7c1f48a1e96a7 0x1fe21f4c4491082) (w 0x1b3250fc055070a 0x108434988810652 0x2e1a349c407003e 0x17ac59746cd8336)))) (q (q (q (w 0x25c5aa8bcc965f 0x25e18781811616 0x219c04b819b08dd 0x284c2e38589087a) (w 0x11043a1830f095e 0x2d4c0ff80dd01a6 0x14e0858052812f 0x1fd250fc10b143d)) (q (w 0xfa442084450496 0x25e04b878087d3 0x77a366c30f0d99 0x25a420c1bf0a2e) (w 0x20741f440979286 0x140c50943e98ffa 0x2582281c4af061e 0x185c096496188d2))) (q (q (w 0xc944aa4b0b87d2 0x2e125a9c34f0692 0x16ac25784c30abe 0x21c618b88708abf) (w 0x25c3f0855f0e85 0x7522afc1ff01ba 0x82456d827f128e 0x1c2428e8b6703ce)) (q (w 0x14403280610eee 0x134c3578621025a 0x2f2228ec1090882 0x1c2428c830304f6) (w 0x1f0428e8405081a 0x1d14257855f12c2 0x7fe0ff80dd012e 0x7fc28ec5191745))))) (q (q (q (q (w 0x14743c081ff8abe 0x25e04b81ff0f06 0xdec01380230171 0x179c30780e283ff) (w 0x43c36f451d8e1a 0x25c392455f8bda 0x52c22140979286 0x179e0888b508297)) (q (w 0x13a307c101148d 0x13e1c7850d0806 0x52e3fa814b0ba5 0x1054006800906e1) (w 0x128427483b107a6 0xdc62f3851b08d6 0xdc457e8b4915cd 0xdc6250851b03ce))) (q (q (w 0x2b922f3c2d70d41 0x24007836f06d6 0xec41e98415001a 0xdae23584a109d2) (w 0xdc43b987510f8d 0x198c40e886d11f2 0xcac17283490cc2 0x11043f087910e86)) (q (w 0x25c1b581950342 0x6fc494875086e3 0x1a84069880e87a7 0x248415547098eae) (w 0xa2c57346a18d42 0x2d541df47f58a36 0x1e041b887bc901f 0x24861bd8ae486e3)))) (q (q (q (w 0x7ec448c8910555 0x5140a0805101a6 0x25c3a583709253 0xb943f485c686e3) (w 0x25e43a8474b85ae 0x206c3e38533037e 0xd8c12889b28fd3 0xd5c5b7425186c2)) (q (w 0x2d5240dc9b30b82 0x291e1ad85770a7e 0x2c08881ed0581 0x16bc14e82d502b6) (w 0x24e413c89ed06aa 0xe961d283dc95b7 0x21b441243dd971a 0x3745a58bc50c32))) (q (q (w 0x22841f98572904b 0x14fc1148bd30aae 0x11dc2d5887715f2 0x20aa57ec33d15cf) (w 0x155c4d98af50932 0x29b42664b498ab2 0x952536c4810b82 0x2f4c2ad8a6d0706)) (q (w 0x14449b4a6d8fa2 0x1c944a380dd16b2 0x4043a182a10882 0x80c016843e926f) (w 0x4d409886d714da 0x78443a8101126e 0x2d544d987d10f4a 0xc3c17e89ed061a)))))) (q (q (q (q (q (w 0x1ff440a82a4926f 0x2a4430c861710da 0x2d460848a6d81ba 0x27542244b678e4a) (w 0x19b4346853113ab 0x18c20683a30ce6 0x67438383830a2a 0x24dc3b98b671272)) (q (w 0xc3c186874316aa 0xe2249bc7d105ae 0x17543e386f30d7e 0x11225c3c5730a8a) (w 0x143c3fe853112da 0x13342b786a30706 0xc845c3840507ea 0x12045e9858b0b3e))) (q (q (w 0x2e0c2e585c506b6 0x1ff44d443f58516 0x4245488617170f 0x2a3429a4b8d8e4a) (w 0x2a642e38589086e 0x12644324ba3895e 0x112256dc27915b6 0x1454031840d0ffe)) (q (w 0x8e23ffc7730706 0x7b4002809503a6 0x162c3ff8101057e 0x14fc2e585c50956) (w 0x2b6c1ad833516aa 0x2e3449c819d0e0e 0x24dc1fa8ba30e86 0x2563e887e10542)))) (q (q (q (w 0x163c02283fd0a19 0x24e415d825d033a 0xb5c5b38b5503d2 0x27b41878743061a) (w 0x1164d9855505fa 0x2f7c0d380b50411 0xa2c26481e70f4a 0x1fd41b140b58a36)) (q (w 0x2e8c14580b504bb 0x24ba05ac0450882 0x3743e38b4b037e 0x1fd63b987250212) (w 0x1b2c04d810d0bd5 0xe8c5878377070a 0x19c40fa85d5131e 0x6fc31e8629103a))) (q (q (w 0x1abc35186a703ae 0x18c266850d0f8e 0x15bc20283f10a1e 0x167c1f085530ae6) (w 0x17142408bd30b0e 0x2d5410e853f0b96 0x1f5c27b835b0642 0x56c16a450d8f3e)) (q (w 0x21942d7829d0932 0x9e44f68355171e 0x674383850d050a 0x2d43b987f51272) (w 0x1143f08ba30e86 0x2d62c882ba808b 0x1e940f08b5505f1 0x29320adc30d1366))))) (q (q (q (q (w 0xb042408b5506a6 0x14c435481d7099a 0x18c1d1866d0ce6 0x67409b8707081a) (w 0x11bc1c185151272 0xb5626484410ee6 0x56e16a815b07e9 0xb5c1878a6d0e85)) (q (w 0x56c1fa87250212 0x4dc1df415b85aa 0xc344d98939066a 0xd541df42d58fa2) (w 0x1d0c383850d050a 0x24e40c9819d026e 0xbe60ad82d50fa2 0xbe43b9828b04b9))) (q (q (w 0x56c3e8844105aa 0x1324220846f0fc2 0x107c2bf897e82b7 0xb563ab861884bb) (w 0x13b418c82cf1315 0xbe624c84270986 0x1fa43e385831071 0x9f447f84990a8a)) (q (w 0x145418b89fd15ce 0xa8426484410ee6 0x1f442d587910e96 0x2efc59989ca86ab) (w 0x1c1a1dfc30913a6 0x148452343f580c2 0x2d544e98bd30826 0x25940d3828f06b6)))) (q (q (q (w 0x1436184875909ee 0x14fc20985530ae5 0xd6c1df8b5517a6 0x1e8414781eb12b2) (w 0x259407680fd034e 0x14343e889f5052e 0xc243ac84c915de 0x19dc5138332877f)) (q (w 0x27e417c827c8667 0x22545a88af485f3 0x27f417c8af90932 0x2b7c2648441062e) (w 0x143616b85ab1456 0x2dfa33bc0070a69 0x210c2e3853f0932 0x16ac26484410a1a))) (q (q (w 0x14fc11485728a1b 0x1a9c18b83188d4f 0x22841f981db059a 0xbe218cc50d0aae) (w 0x12642ac85c7170a 0x9f62d5827d11fe 0x185a17cc3f30d4d 0x23ac46546018c02)) (q (w 0x1db2353c0dd1522 0x185c4a187fd1352 0x1cb438781091522 0x1d442c184428d53) (w 0x1ae435885ff0ffa 0xaf40eb8a668fd3 0x104c40d47f58576 0x2c1c24c84ab15ea))))))) (q (q (q (q (q (q (w 0x1fa459f85330fea 0x24e40df82d706a6 0x151449f47ff8706 0x167c57a84130ae6) (w 0x172c2e284990956 0xd6c1908b550a7e 0x69c14783830ffe 0x1c7427585131272)) (q (w 0x20523ffc4c90e52 0x42430b86a70ffa 0x229c3ff46a79696 0x1a9c39e47ff8d52) (w 0x250c3e146a79286 0x1ffc5c486a71037 0x2d541cc46a78d52 0x2a642e3853f0b16))) (q (q (w 0x1a9c2578503061e 0x8f44ae450395be 0x1aa645387288d4f 0x3743ffcb9d025d) (w 0x12bc54e484385ca 0x15ac4c081a690cb 0x264c2e289950a7e 0xd6c15882b70b16)) (q (w 0x24d42cb89ed0866 0x2b7c3ac86570602 0x23b4180c3090b32 0x10f41b9869c8ad7) (w 0x170a2e2c5890a66 0x1d442c4858111ae 0x6fc35984a10e12 0x2a0c2e285c68caf)))) (q (q (q (w 0x1d5c069865705ae 0xaaa2e2c6b30942 0xffc2b946579546 0x26cc4f68b6e8d3b) (w 0x21dc13e42fd85fa 0x228213ec4410986 0xbe62ab8af705f2 0x171244ac4b71319)) (q (w 0x23bc0e845c590da 0x232e184829713f6 0x16443ed802d15d1 0x3dc2358a93145e) (w 0x12844ff492f8942 0x7041bb84f2926f 0xe8249fc5170383 0x25b42b043a19366))) (q (q (w 0xe0c3fe887f0892 0x251c5cd8b5892bb 0x1e745aa81e110ea 0x24823cec2110516) (w 0x3fa43ac4a1151a 0x3742fb49218192 0x1c6c18780650e72 0x8445aa8adf06b6)) (q (w 0x25b63b483a104f2 0x210a13ec9ff04f9 0x374097497f837e 0x263e4e989ca9303) (w 0x24e24cac2d7173d 0x14f400e49cb833a 0x102424584d4803b 0x27f6130834c93f7))))) (q (q (q (q (w 0x27fe0da80631435 0x21f250dc533167d 0x1d5e3ab85c301a6 0x29fa43ec32913f9) (w 0x27f6190810103ae 0xd82513c27b0435 0x16245034a47833a 0xf4e359870907a6)) (q (w 0x157e36f810d0abd 0x261232cc6590921 0x164484470980b2 0x1ff41f184d2930b) (w 0x99c1a743e3903a 0x2d6c2e74a0785d2 0x15fc20584488b9f 0x1b62205c7e50706))) (q (q (w 0xcbc2e946d981c2 0x18bc3dd867a94cf 0x1f94205857b0842 0x2074294887f0ffa) (w 0x14a626188768817 0x29b629283890f99 0x158432282470a9d 0x17d22a7ca6d0712)) (q (w 0x2e62322c0df01ae 0x1aac3ad4aa38612 0x239e1c188e68eb7 0x1ff4493857b0fc9) (w 0x1e741d04adb903a 0x2b9e17283488f3b 0x275a44ec05b1139 0x23d41de44238846)))) (q (q (q (w 0x240c2f943bd8706 0x85c4c749038eaa 0x15940ad8094842f 0x2b7c3de87810f22) (w 0xd561aa8476812b 0x27f422444778682 0x1ff42988b230e96 0xe0c28986b10fd2)) (q (w 0x167c37889268fd3 0x1d5e28985c30eae 0x14b419283290a75 0x12bc3a182e5118a) (w 0xdd429987570902 0x1fa42798b3f06e6 0x13ac2da84770fc2 0x1dcc3e88513037e))) (q (q (w 0x14ee56d86b088ef 0x1a442a386c5154d 0x22fc2218839090a 0x11dc3c047e98706) (w 0x2542cd87bd0f8e 0x25456f8520812b 0x14b421086c4812b 0x1e3223bc7e907c2)) (q (w 0x166e3e887b90a06 0x1dcc3b085650a05 0xccc47f46c58ed2 0xcce4538a2b1692) (w 0xccc3f4c8a70e25 0x1e32199c6c5012a 0x1c92199c3330aca 0x140c3f44927914e)))))) (q (q (q (q (q (w 0xccc3628095124e 0x185c148895c8a07 0x1ce406e8981178e 0x1c6c032896d095e) (w 0x140c3db87bd0f12 0x166c36280950a2a 0x229c3af43338666 0xccc281c77d0e22)) (q (w 0x21fc1de4333812a 0x15402d86a30ffa 0xef61c1889f09a6 0xc8424089951189) (w 0xc640ed85571056 0xccc1a083550a1a 0x1ce4257827c8633 0x1da438d806512fe))) (q (q (w 0xd0404a83190f6e 0x17c4325427d8666 0xc94194826f84de 0x13c41a4834f0386) (w 0x170c2e3853305ae 0x196434587ce8633 0xd242e882e50de6 0x162c2cf87f50642)) (q (w 0x1ac426784810632 0x103420586610d46 0x14441de84070812 0x1d8c387877709d6) (w 0x16d43b6876f0ed6 0x2bd417284768633 0x12bc24c84ab0e16 0xdcc1ba87570902)))) (q (q (q (w 0x14ec59f84f30a66 0x1c7439484eb037e 0x229c28a85b50e1a 0x18d443683d286ab) (w 0x17cc3188b411082 0x12bc181810b0476 0x35c06f873d1616 0x145c34b80651086)) (q (w 0x1f0c3ea871f037e 0xc641aa879b0f9a 0x229c38d410b8b6a 0x9f408587b90ed2) (w 0x22fa085c0950666 0x257c1d58421090a 0x42c281427d81b6 0x2b7c3b94095812a))) (q (q (w 0xc664a087908217 0x171413680631551 0xcce3e38707037e 0x42c28a831915be) (w 0x42e5c5836b033e 0x42c18cc9410e49 0x25043b9410b812a 0xdd630c874086ab)) (q (w 0x14544a087c70b8a 0x42e085809506aa 0x25408589410fa1 0x42c4a087808217) (w 0xc844464095812a 0xb5c085c7f512ba 0x1e443ed829711de 0x1ef43e38725077e))))) (q (q (q (q (w 0xf403c440b812a 0x93c0d48947017e 0x263c37d89a104ae 0x134c2408405081a) (w 0x1fd44ae86a3099e 0xc0438d871d052e 0x1d64220840b15be 0x704349424f812a)) (q (w 0x185c35987fd103a 0x41413e812f0c32 0x22c446587910ff2 0x101c204840d0e0e) (w 0x28a43f0889f080a 0x1d0c275851300ca 0x1f5c3e387730a42 0x1d641c187bd0f3e))) (q (q (w 0x24d20e0c24f012a 0x42c16b86a313ba 0x1da43b5829712ba 0x70412788a70ad6) (w 0x404585410b812a 0x70606980db16c6 0x21f4308840705ed 0x17a433386af0376)) (q (w 0x187c3108409103a 0x4bc3f686170c3a 0x15ac52087d50382 0x1f0c28b87cd0f36) (w 0x1943ac873d0f72 0x1db43e88adf0e3e 0x1c92085c10b012a 0x23540858095125e)))) (q (q (q (w 0x25043e883830ee6 0x56c02240958216 0x27e2022c78107ba 0x17fc1e9410b95fa) (w 0x1d2a0adc6af0d4a 0x56e351815b0b7e 0x2942c481ff0879 0x14f41f286cf0e96)) (q (w 0x11c413d81910ae6 0x101c206869b0e0e 0x134c37284cf080a 0x2f64181855502b6) (w 0x2f043a184af01e2 0x1e043eb879f0b6a 0x1f843e38517012e 0x25402287910216))) (q (q (w 0xfa444640458ee6 0x2d8c16b81010656 0x3dc3ed80130562 0x29614b87e10f3e) (w 0x42432f80db1615 0x1f84052872500ca 0x13dc1df87911452 0x1d643a187730f3e)) (q (w 0x1163de8095008a 0x1c1a052c2db0691 0x11206dc40d122e 0x252022c0951286) (w 0x1e02085c04512c2 0x1e440cf892f0666 0x1f1c28b8b8b06d6 0x29dc5dc415b8ee6)))))))))) (q (q (q (q (q (w 0x20743338bdd05ae 0x1e443a086170c3e 0x56c04b87250ee6 0x2c5c022810b012a) (w 0x128404a815b012e 0x2b5a04ac10b008a 0x267c2b1415b83ae 0x255c3eb41c18b2e)) (q (w 0x117422941ff8f5a 0x26742b9424f884a 0x19ec243851c84fb 0x1ec216dc70d0bda) (w 0xb4406543018b32 0x16b421386db08fe 0x138c2d685c7092a 0x13416140cb892a))) (q (q (w 0x56416885c68667 0x16dc10d41598b5a 0xc3452642d196aa 0x116c1ca82d1077f) (w 0x2c0668157019e 0xedc0cd80cd82b2 0x12d42158885092a 0x10ac1db80cc819f)) (q (w 0x33625a8495110a 0x14fc0abcb5506bd 0xc3c55a815513da 0x3360678885019a) (w 0x334067c9410f61 0x5564a08742819b 0x2d440acc77b0f01 0x171c16b81550632)))) (q (q (q (w 0x16b424a88590992 0x2a7449c80cd0342 0x1e72066c5ad092a 0xb520aac4a11546) (w 0x5543b988fb0a26 0x25c0ac87d101ba 0x66c3a184a10882 0x24e439284c90f8e)) (q (w 0x211c1ad41599282 0x2c5c184874f0b5e 0x12840ac82d190b2 0xb562508b1682b3) (w 0x12cc18cc5351505 0x1c08d8b2b061a 0xd7e0ac80cf053e 0x117452f80ff0db5))) (q (q (w 0x1b343d883d3884a 0x5641af84a11282 0x8f40fd415985aa 0xb560df80651216) (w 0x3a0aac15502b1 0xaf425c835307ae 0xf4c14f811b1606 0x12cc55188490f4a)) (q (w 0x564066815508ba 0x5561fd8572819b 0x2a82066cb8b0199 0x105458441598972) (w 0xf4e25a80ca86bf 0x14121eec0650da5 0x1dc2205c55d071a 0x2ed223bc26705d6))))) (q (q (q (w 0x1644555447f85e2 0x140e24183aa892b 0x342282c0fb10b5 0x10b6216829f0236) (w 0xac2286c66314ed 0xa8416b82ed0e5e 0x4dc09c8b628a27 0x233416785008273)) (q (w 0xd841ae82290436 0x260a167c3370e92 0x1234462450195da 0x18c46781fa8a43) (w 0x64c461453b84da 0x15ae14e89ec8ac7 0x1a8a2cdc40d113d 0x16fe26985b78a62))) (w 0x2e1c3830ff1 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,815204864639705113),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,12101532525202183069701),(12,1148548762098712766),(13,128450877253388956818538501),(14,5132036476173130536090726915252366),(15,6936846554941240811728777253167108),(21,66498963746517840032841861),(24,157234323734535),(27,2398355985746165415956),(34,139103254675543),(39,69823804943402543954854023),(41,1261055727171215367),(64,15385147562957692182545),(65,9887945740058838016004),(74,16979918935),(75,1139537711398584407),(77,5801031609882269859948041848627204),(82,122113314174702019548659741),(83,1148538315999994054),(84,1144045712428351662),(90,14161526950),(101,1139534415682822360),(102,16980385985),(103,15101247574),(109,614075992150516293606721724497),(114,31434469665959508711882777),(121,972895727750684820),(133,139104932397143),(137,118207768846472),(149,1391626030229389320),(153,2039977),(156,1144033614511743129),(165,945889561695021247654955507774),(169,8080475631340185878675),(170,1062963875161890992),(171,869298093988085920),(172,8302007728900203085969),(173,97866601717799),(177,2398355985746165399560),(179,23623114831),(183,66498963579883003948712076),(214,9372008966515296960686),(215,1013431976445812881),(216,139103322169492),(217,139101979811997),(221,89464348029149190027550728),(224,140204713124021),(227,10773348923201055662084),(236,2150190453584585897409895756611588),(237,140204712779966),(238,1324083581899038726),(239,732949363142068955020605325318),(241,1008912431551160473),(248,572025878663102529),(249,16643858473),(252,31433842382079911780335624),(254,972895731106496665),(255,876630),(256,76473782147245031658266648),(263,194072326029374),(266,572025878662881333),(267,139102986395829),(268,1328598175166021636),(269,12483674284),(277,9408978994413220364461),(288,157233451491350),(290,13208337187768711503919),(295,123709958054086),(296,1139516820409344160),(297,13825794191),(298,194069641347094),(300,1148557009979424988),(302,107602515179684354985713700),(305,14610298719827592028177),(308,1387177408666705956),(311,32038674262801896899411984),(318,1062963873215545519),(332,103366643851432),(333,972865490711019653),(339,11807303351597028188180),(343,8302025743848535761041),(355,66498852647183992645427208),(357,126035017979635242799374362),(359,1148546013587841184),(360,139102986444981),(362,89464348029142593092001817),(365,20771337599837721755763337266649415684),(379,63473212927219888730776961222961381420),(380,140204712779965),(382,9335115465172194959549),(383,103915996954781),(384,14497267798),(385,139102986289309),(395,140204712632477),(396,1139534414004846724),(397,1135012671898681519),(398,9408969986663605567636),(399,1135011022027219100),(406,25636626491),(409,896320791397974151),(417,9150584978438899777668),(419,118210252030105),(424,106115691356337),(426,15100870696),(431,8302025743298578620569),(435,262474421489161483201370275844),(437,139103321718937),(438,109411205955716),(439,116008275722372),(440,9372085527155850346583),(442,228704257384473),(445,13691822212),(452,1612349146651205719),(453,1139547060267884750),(457,9408915964910768808070),(458,126457663250566),(459,14130669886753909030948),(460,8486371573100698812584),(464,139102986444974),(466,1148557009844969660),(469,15053020595190753755202),(471,112709740839044),(472,1013430876934627488),(473,33551602663459632861003820),(474,113809252466820),(476,10920940892388331913241),(477,120406322233476),(478,2109625644050128153193010262507545),(479,139102986444973),(484,484579372508127609298420768501293839138852),(485,463926292795146262),(486,2251609936497299083896645445173292),(488,139102718140621),(489,1139534415481471191),(491,139101979844796),(494,194066553970710),(497,15238595941778422685775),(498,572010483352567861),(500,124826276807620179691487236),(501,69826370871344),(503,15680227902597896912910),(506,136349105725449),(508,972895731106570390),(517,9408884439714182652111),(520,1117016417277452433),(526,1013431975707672733),(529,188022327025683),(534,118207835963539),(535,1441220604597878837),(547,188022327492615),(549,972895731106242695),(552,14966907031),(556,67103352950438941372235908),(563,16711868569),(570,15827855904980976943130),(571,37782769078483210838769672),(573,122608030015634),(575,11363757328498919055401),(586,118761014583444),(600,1139547059999326365),(601,139103322169540),(609,140204712886445),(621,37056632180424777868648959363538632844),(623,9408852908468806017232),(630,1884387),(631,13134644787616005505101),(634,468427692929744904),(636,13208364209916567371863),(637,972861642218995845),(639,544759510679549845812714553484),(640,8560329672984687091847),(641,1010196854899879905402200621122),(642,1013430876867305629),(646,228706941935676),(649,6678523079537558298685),(654,1033125766064871882756),(656,4612122903329531985949),(659,175930249584699),(660,140204712886463),(661,4686036005155767115863),(662,436899745752383536),(663,15238055567002373709911),(664,1860043827621584934),(666,15906414724),(668,269902968788186869195566759980),(669,31434469665966105781633041),(673,138554371571884),(678,1648378493358686254),(679,59487618077575848663061454480952885314),(687,1788117074393448452),(688,1612345298226176038),(689,12953297049),(690,17114833089),(692,140203370487985),(693,12953477297),(700,114861087508177387602190381),(706,15385134050510213890067),(710,124809335308436),(714,16712007905),(717,468427692258238472),(718,16711876777),(731,1589827849979355174),(735,3837386691425358970918),(737,463918592052871176),(740,1139548160517439645),(743,115465919361883271307313215),(747,140202632290476),(748,4612235510912603635741),(754,1148555359906676908),(755,126037490032514844821200937),(756,3481897),(757,1769950938648330244),(758,1787965337157812228),(759,228700096462856),(761,1823994134176776196),(762,1842008532686258180),(763,5131994354776955975576179978698760),(764,15385147558008749203476),(765,1769972931565568044),(766,3514653),(767,3547445),(768,154487222747161),(771,2416911),(772,3350799),(773,3481873),(774,3547409),(775,14094852786408309579841),(776,193520556793885),(777,122060220711062),(778,3350805),(781,3449113),(783,3514649),(784,3547417),(785,262470492037476332793191841836),(786,3547421),(787,3383583),(788,3547423),(789,3350821),(791,3252519),(795,3449129),(796,2433305),(798,3547433),(799,124826092160020613624643610),(800,14352044320389790793794),(801,1783483730447679532),(802,15089733919008555704326),(803,1819512527466643500),(804,1842030525603495980),(806,1338760365869130634451910846971913),(808,846822926480880858502045941847),(811,1607818055877165076),(812,307041169708493860410606764060),(813,14942340130748496445506),(814,108313439338637),(820,3547457),(821,3318109),(824,3449161),(825,3481929),(826,31435650284589178228449288),(827,15906414739),(828,15385147558010829815834),(829,14610298737421724516418),(830,756685010740740136),(831,1076487319165960318),(832,963850593599782998),(833,1035908187637710950),(834,684627416702812184),(835,126457663250599),(837,3449175),(839,3514711),(842,14496997523),(844,1144037465621504206),(845,2515281262251981717995589676318748),(846,1062972121566273712),(848,69292256807205567706805693584414941220),(851,32038895664264827327799312),(852,9371630605863958011945),(853,3514721),(854,188022595969049),(857,3416421),(858,1607853794636169276),(859,3481957),(861,153937466564616),(863,3449191),(864,3481959),(867,21104030009139818081447655068085469228),(868,8781690634858913194150),(871,136354073264332),(874,108312164229252),(875,136349710737540),(876,107605761608481291773386757),(877,1139534415280095380),(878,140199679328406),(879,14648255073431129866244),(881,436896997980028950),(882,23623114829),(883,8302007728900404797638),(886,1860056470931357718),(887,1013431976714764495),(894,12752216230),(896,1148541614803321039),(898,262466865186185465618499870747),(900,1261030437598470149),(902,548888),(906,136904097587350),(907,116011698274436),(913,118753497489429),(917,1071984270166507670),(922,5801031612904732064010244561485841),(928,153937466695705),(931,1148554808607236246),(934,139104060145821),(936,11363649245956354228265),(937,13134545706772720951337),(938,14942159953224739758086),(940,16980025501),(941,28791414881),(942,56630687506440),(946,1148524019664150688),(959,126457663250575),(967,17614096554156082120614521895129235460),(971,2398346974700297912356),(976,136349240836228),(983,1783483730917580844),(989,1720444884832018511),(994,34714633589413080599290772618992969846256446783492),(999,188023401308247),(1004,14647106653327127003140),(1006,2150098845719447346883892655210500),(1010,188023401275474),(1011,1540287703248683087),(1013,76473782579684604398510133),(1014,436893145997934600),(1015,18858385500),(1016,12752167062),(1017,210015244755006),(1018,855781792648306775),(1019,391851652166107156),(1020,391851652166107144),(1021,9408812373322977894598),(1022,3383639),(1023,2213847999418284015624),(1024,3416445),(1025,563017030140919868),(1026,4612235516962065317968),(1027,563017030879158364),(1028,563017030409396301),(1029,1071984270166614182),(1030,140203706269907),(1031,127006546428054),(1032,1544748417559986184),(1033,47830433693715),(1034,188022327238678),(1035,138003475005588),(1036,1139540462862532756),(1037,16710942820),(1038,3383679),(1039,4686036011753104982076),(1040,572025878327312444),(1041,11363464594523139842073),(1042,391848905266143257),(1043,188022327394329),(1044,13208364209916567396422),(1045,140204712886460),(1046,990910679371653273),(1047,209461327659056),(1048,274854729019115366590001463342),(1049,2892119),(1050,3137889),(1051,25703489616),(1052,4058752127208975425618),(1053,2892097),(1054,21542740048),(1055,2398355985748044693540),(1057,2398315440155648008200),(1058,3137857),(1061,756688860037414952),(1062,136349710721076),(1063,139104060145843),(1064,140203773083820),(1065,12617949331),(1066,106115624304809),(1067,11946606655),(1070,140200686010518),(1071,12751913107),(1072,14027366532),(1073,11363649242107861958661),(1074,139104999710877),(1075,1139529467074683028),(1076,12617949332),(1077,105015844151461),(1078,3416373),(1079,139102986543292),(1080,140204712763549),(1081,886461786031288140784655122479),(1082,1139534415280095436),(1083,17114325164),(1084,69827377504304),(1085,6493974569610130817105),(1086,1441221704109383721),(1087,3383655),(1088,210015244476478),(1089,14161330326),(1091,9335065933273479381197),(1092,1139516820409262233),(1093,14020097521897922011165),(1095,4612235516959917588540),(1096,1337602078234935316),(1097,122113314174702019414540329),(1098,1148555359436939483),(1099,3137879),(1100,175930383802416),(1101,3837359667078345834504),(1102,12101532542244747419653),(1103,468427692929761288),(1104,140204713033950),(1105,62870636594536924620898437),(1106,139100905971886),(1107,56630687637529),(1108,210015244755009),(1109,1878069772278267964),(1110,4612235510914415722556),(1111,12148048020),(1113,572024229395660862),(1114,4685909891720206098454),(1115,137454121795771),(1116,89464348029142593159110694),(1117,1035947774888738918),(1118,436899747228860441),(1119,436899747228958790),(1120,1711437685778513980),(1121,12953321629),(1122,436899745752399932),(1123,2398355985748044693524),(1124,130857454665901),(1126,140204578291884),(1128,4612235516959917514800),(1129,47833453633544),(1130,47833453764633),(1131,13135149190774271000612),(1132,118761349873796),(1133,140204712976577),(1134,436899743067701256),(1135,436899744141484052),(1136,1261030437330010129),(1137,572024227247931452),(1138,12617949348),(1139,99135754595085518851350553),(1140,106115557138606),(1141,2531609),(1142,16711680064),(1143,103366241173637),(1144,99517749108884),(1145,66497856775238581711151237),(1146,1540287703248216083),(1147,92368640614409),(1148,210015244238899),(1149,153937466564628),(1150,572025878663102526),(1151,140204713033918),(1152,30527332525343722908581896),(1153,122414069709916001290829830),(1154,2398346971950914674710),(1155,153934379556886),(1156,1261037034399662085),(1157,10920927384338228887560),(1158,62870636653085369849487502),(1159,1711436584052031539),(1160,15790975927630359339028),(1161,10920927384338228887577),(1162,16779067539),(1163,7047444454062500708488),(1164,572025878662783005),(1165,14899929241),(1166,9298023808193998979227),(1167,76169411045732989051043988),(1168,6641530511650326749316),(1169,118761685811348),(1170,1441220604597764125),(1172,35892401450584303412425547350467223588),(1173,860257356205531228),(1174,130857454641328),(1176,188023401275414),(1177,16711950551),(1179,140204712927413),(1180,16980123808),(1181,1855564961770815496),(1182,314470321470415540720478142508),(1183,1603336999258103813),(1184,2040033),(1185,2040039),(1186,139650863194285),(1187,117657945956485),(1188,1013431976379072665),(1189,1013431975908999325),(1190,972895727750684807),(1191,136353871487108),(1192,106115557081245),(1193,12953551008),(1194,14905446628855839596585),(1195,2040023),(1196,13356122247),(1197,972895727750684808),(1199,15089828501747556081668),(1201,106114684551325),(1202,12953493664),(1203,1013431976446255264),(1204,1013428677844263072),(1205,8302021240249377882269),(1207,972865490711134341),(1208,1711436585125765173),(1209,106114818891936),(1210,58337533764408135539343493),(1211,127006345150639),(1212,11400574282943886073892),(1213,140200686010534),(1214,123709958054038),(1215,30527775260712291088408584),(1216,1261037034668236808),(1218,1261037035473543173),(1219,972892981387763865),(1220,9408911461310067622054),(1221,1148557008368713906),(1222,140204511650014),(1223,139102986346670),(1224,127005539614855),(1225,11275640973),(1227,23623114769),(1228,572025878327337020),(1229,9298023808193663434908),(1230,16040476847),(1231,140204712632501),(1232,12148138134),(1233,13208364209916567396390),(1234,572025876515356720),(1235,140199880654998),(1236,188023401275417),(1237,1144019870616305812),(1238,140200686035094),(1239,572025878663102524),(1240,12752167047),(1241,139101174472878),(1242,9150657041529354633318),(1243,140203706007731),(1244,972892978166177925),(1245,17114579116),(1246,9298194926832661831741),(1247,136903963369620),(1248,14905541226988472623148),(1249,9408956492909435797708),(1250,4686022469615054446621),(1251,1950128466028929083),(1252,163279154626568),(1253,139101174177937),(1254,13691822245),(1255,1139529467074879645),(1256,990910679371653253),(1257,139102986346669),(1258,1540335532004392999),(1260,3137817),(1261,210560637681686),(1263,1711436584052031547),(1264,1896029188494884872),(1265,193522435891229),(1266,14020966716625669070893),(1267,1008928926910300366),(1268,140202632290485),(1269,116010624778388),(1270,12953534641),(1271,106115489857681),(1272,114859316620739711664037924),(1273,122607224676495),(1274,139101174407316),(1275,1148545463832150192),(1276,140204712976574),(1277,193520556679197),(1279,10921215642753537744913),(1280,13208337187768912502791),(1281,120960709066900),(1282,572024230268117084),(1283,1441187617906696221),(1284,12101532530699875459097),(1285,3726481021160122425364),(1286,3209972179398599802899),(1287,210015244755054),(1288,12101532540046328512520),(1289,139104060186781),(1290,108312969494662),(1291,1148545463832068262),(1292,66498484090639526938181777),(1293,13135149190224514719780),(1294,140204511314095),(1295,5838675975),(1296,32040297616812779986280454),(1297,76170591758970140002320532),(1298,140204712927439),(1299,102266461061265),(1301,17114833101),(1302,436899743067717640),(1303,1139534415279980692),(1304,140203236270257),(1305,2150175605558518084890695901233196),(1306,1139548710005170348),(1307,12953493661),(1308,981902380337037398),(1309,106115489988783),(1310,1130472232457044028),(1311,990910675210543237),(1313,99517749117085),(1314,972875386315767943),(1315,869299193499558033),(1316,436899747228958742),(1317,999917878962176153),(1318,139102986404013),(1319,972895727280791687),(1320,126458804101254),(1321,8486475169637499846790),(1322,3800484190580791099414),(1323,995348849801969686),(1324,108313439436965),(1325,972865490711117959),(1326,4612122918174616682518),(1327,139103322169477),(1328,815249400364433540),(1329,120960977502356),(1330,6493974569610265034833),(1331,210015244632111),(1332,118761685827734),(1333,815243901531111464),(1334,1612415117617307735),(1335,136900472651816),(1336,1013416029299212421),(1337,1035932379846656168),(1338,76473265949226966474039358),(1339,175930383802428),(1340,33249297426094277419122710),(1341,999917328870719511),(1342,106115624304815),(1343,138001461330070),(1344,1855540226450571272),(1345,139104060448956),(1346,118761685827719),(1347,436899747497435158),(1348,563003285842878486),(1349,2213848007114865426452),(1350,120960776290437),(1351,887312492832915590),(1352,1261037034668236822),(1353,1013430876531761305),(1354,1013431976714281105),(1355,140202833731774),(1356,1139540462862344349),(1357,9408879933364501004454),(1359,1139548160517480621),(1362,14563328024),(1365,118761350340756),(1366,9408879927867479834831),(1367,1116979029519540358),(1368,999917878962176135),(1369,136904097587335),(1371,1013430876934611104),(1372,139104127328388),(1373,153933305790481),(1374,139102650605721),(1375,139102986592444),(1376,120960775782547),(1377,8302034751047790502041),(1378,999919528296767623),(1379,2695489),(1380,963862685005815845),(1381,1071986468787191953),(1382,572017632325795902),(1383,62871706577752443885592712),(1384,7563957791726800871560),(1385,136355080093737),(1386,69521425955105635693084806),(1387,97867676172351),(1388,11141300371),(1389,1860056472005304385),(1390,22951944259),(1391,2039961),(1392,157234323693587),(1393,140200685912214),(1394,1139534415280095428),(1395,1441187619047645213),(1396,99517749035161),(1397,1144037465621381325),(1400,886453928013460644046087454726),(1401,12148048029),(1405,32038674249289998237229062),(1406,140204713115839),(1407,7121298999746992775313),(1408,563017030140698653),(1410,1387141674538803220),(1411,139104060407987),(1414,14647012045846229434372),(1416,14020088513049668362285),(1417,109413353537668),(1418,89464348029142593159110664),(1420,118209446723737),(1421,210023566459007),(1422,972865490711109768),(1423,6004321182859828933574743132520453),(1424,15089914069593136472110),(1425,1860056472005304382),(1426,2150190453584401461496005454520324),(1427,11363464594523139940357),(1428,20771337592410081520240230993746149422),(1429,106114818867350),(1430,12148064406),(1431,49183545467200383874201322732220628996),(1432,89464532510089730620424200),(1434,210015244230715),(1435,140204511649982),(1436,140204511576257),(1437,140200685994144),(1438,981897982156013608),(1439,13134568225872583925796),(1440,14905446628856040955950),(1441,6198808639032118452264),(1442,11363433067675876753413),(1443,13134550211474074664996),(1446,886453928013460645695354896390),(1447,15238051027666000863254),(1449,122113314269300151913250857),(1450,12953575596),(1451,1117012568047149199),(1454,1013431976714690720),(1455,15101075613),(1456,139654687866982),(1457,139650124660884),(1458,139101174472881),(1460,428359293447726618612752400430),(1461,1117016417478754461),(1462,1013430876934242449),(1464,1148554259522642124),(1465,9372062950878026932277),(1466,262463238002884740209226858500),(1467,869291496851112079),(1468,27918082140),(1469,463924094107836498),(1470,869291496783978649),(1472,106115489988780),(1473,1139541010806177961),(1475,227056064061465),(1480,139104865493118),(1481,16643858535),(1482,106114818867366),(1483,136342998949925),(1487,140204713033916),(1488,1139548159376588957),(1490,4685765762786892619796),(1491,1062977069368598703),(1492,65287897906426778783719557),(1493,9372062935482716618805),(1494,7748194942240954521428800699899948),(1495,227056064061522),(1496,2150158270771006118239079124811820),(1497,7084410015749225414812),(1499,139650124644375),(1501,210015244632129),(1503,139103456428220),(1504,572010483352510493),(1505,571992890830921748),(1509,990910678431998085),(1511,8117414157133615865989),(1512,67405252188283597323616392),(1513,139104865722574),(1514,3210003713941840248852),(1515,105015844151468),(1516,1139537714083061917),(1517,1441291535378817084),(1520,226505234128921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46448d8a5108ad 0x116a22bc461084a 0x178c2c48557072a 0xfc41ca45c58bc2) (w 0x17c6251843e8b8f 0x13a232fc4bb12f9 0x138a1ebc3d702e6 0x1412349c4b50926)) (q (w 0x117c21d45058946 0xa5c47482b08d2f 0x1b3622e84368d8b 0x17c21dec57f0779) (w 0x106c15745f188d6 0x26b4024897a855f 0x3dc1584049852e 0x17ae06b85ea8da7))) (q (q (w 0x916275824510e5 0x1cbe55589cd0875 0x1d4239cc80113e1 0x1d264368801121e) (w 0x28239cc86d0e71 0x15403081dd0c0e 0x77457082188c0f 0x19cc0198127113a)) (q (w 0x63c1f686070c42 0x1a3419082470c52 0x1fd41e58a790d22 0xe0c14b8109104e) (w 0x1ca43d184eb0a22 0x1ed43e5878303de 0x2b7c2ce8b6108be 0x250c3f040338fc2)))) (q (q (q (w 0x1945db85c2831f 0x1ca421d84250f6a 0x8b4156877714b2 0x117c35487b483bb) (w 0x63c3ea877703ba 0x1804093418f8fc2 0x185c09341dd8202 0x75c3da81090a62)) (q (w 0xac406981dd057e 0x1ed428a8383052e 0x7763bb806508be 0x135210cc9c903f5) (w 0x2d82156c4090912 0x6b20eec72903ba 0x6b610882270462 0xcc0c781dd0b31))) (q (q (w 0xce3f0878315be 0x2f2a0c7c5990fc1 0xb9c3ff41dd805a 0xa8401481d28797) (w 0x167635487d48877 0x10f40bf842702bd 0x3041fb80b682bf 0x19fc2b745c3832e)) (q (w 0x6b61188227035a 0x12b40d685190b39 0x6b622f87b50936 0x1d1406e82f30ffd) (w 0x1140e787e3035a 0x1ed44a082a1036a 0x1ddc394806508be 0x19406e88dc835b))))) (q (q (q (q (w 0x9dc4a842278e52 0x89e24682268a33 0x8b4003802d02bd 0x264c0e781d30426) (w 0xa843f182270e8a 0x10ec4a087c10eee 0x117c3da8045035a 0x2b7c3f08941031e)) (q (w 0x101c37140458fc2 0x63e212869682bf 0xcc02281330fc1 0x2cac14e821a8067) (w 0x1944e4890a808b 0x12b424d8008835b 0x89e1c686e6839f 0xaaa21dc49f156d))) (q (q (w 0x6022b7c0dd05e6 0x27b22cec179123a 0x126c21c42998532 0x17c607885f08c03) (w 0x51c21c80230e2d 0x65425185f114b6 0xf761ee84d2828f 0x266212dc25b0155)) (q (w 0x67c5b6460785da 0x1a5e13688788cff 0x42a354c1330ebd 0x1407f410b8266) (w 0x1b9e49088d881ff 0x2a238bc45f0ef1 0x2a12054c56d04f2 0x15ac1ad47458722)))) (q (q (q (w 0x64c3b28b7c8ad7 0x2a605485768e97 0x14664b1851913dd 0x29e0538ac50729) (w 0x17b212dc40304b5 0x1fea201c05b00aa 0x1094229474f901a 0x1f9c311475788be)) (q (w 0x1d961f887568ebf 0x2bfa3b8c3ad15d5 0x13044504779851e 0x173c2e8477b8aae) (w 0x1e0e20384ca8b9f 0x1e7614f811b057d 0x19ea3d2c28f1595 0x1f062a387e50fb2))) (q (q (w 0x28fa3e5c0f51371 0x8dc2a147d981ea 0x1c54064836c846f 0x3fa064c7571566) (w 0xc9c594400b8016 0x3fe293834d069e 0x26fa12cc5ab04b1 0x109422f8a8d0192)) (q (w 0x1d5e0cc84e08e2b 0x17923edc1670cf5 0x2a9421c47e390a2 0x17ae06f85ea8fd3) (w 0xb36166822917ad 0x203638c80dd0e6d 0x1f022a7c4f70a9d 0x11241bb84211402)))))) (q (q (q (q (q (w 0x1afc27784f30fca 0x1bc437986b30d16 0x1444295838309d6 0x1f041bb801489e7) (w 0x112427780350842 0x14442b087e50712 0x1bc4359838309e6 0x1bcc35f86710d16)) (q (w 0x1c3427b8a6d09d6 0x2dd200ac6f30d7e 0x2c32277c103020e 0x4744c844f38206) (w 0x23c436e89aa8ac3 0x12b4005468b852e 0x1f062c88495086e 0xe3e0f5838f1535))) (q (q (w 0x2492420c29d10d5 0x68c0ac484784da 0x1c2402985ec82b3 0x134c2418a329093) (w 0x283a428c6e5099e 0x1b3a42cc7f30496 0x25d242dc493093e 0x64447948738426)) (q (w 0x22162548a9490f3 0x1d3a446c51511cd 0xfcc3b2474f8982 0xece29283b28ecb) (w 0x1b7a0afc37f02bd 0x35c50646df95ba 0x157e56e855e913b 0x14821e1c3c30d35)))) (q (q (q (w 0xda41de452185da 0xef62d8889486d3 0x1bf20a9c29f02a5 0x934283469b90ee) (w 0x266a126c587119a 0xdbc0fe46fd8422 0x211453b41fd86da 0x15041ef436d9152)) (q (w 0xbcc41143df8126 0x5f6045817c9047 0x2b0244ac4bb1561 0x147c2ca48a181d6) (w 0x147e3d587d1012a 0x12e445d83d107ad 0x12a42598715137e 0xf4628f846307a6))) (q (q (w 0x1f421ebc4b90ddd 0x145c58a43d187a2 0x25cc0f6897a88c7 0xf8a167c115059e) (w 0x12a630b86210d5e 0x298228fc9410fbd 0x4dc16746ef928e 0x165c2cc8297135a)) (q (w 0x1c5656f87de859f 0x22c621384931525 0x27aa28fc51f0f7d 0x1f2e07b87cb0042) (w 0x1a2a115c30d0455 0x2842186c2970dde 0xde421f46ef86fe 0x232e4ce8a729177))))) (q (q (q (q (w 0x2362467c287144d 0x1be2064c4250192 0xbde17b8623138e 0xbac133882f1621) (w 0x21f44228858905f 0x199c35583e2908b 0x6e423b43e38cc2 0x95612a84ce8373)) (q (w 0x22fc352857b1155 0xdfc44f48ab899e 0xbde17b88dd880e 0x153a473c421117d) (w 0x229c35448f38d82 0x250c3be8adf0e22 0x2522354c5990e2e 0x22da388c38d0972))) (q (q (w 0x2ea238bc21b119a 0xdf412a40ef81de 0x28406381888efb 0x132c1e285b8818f) (w 0x1aa43c043c58912 0x1d5e25187568d53 0x2623bfc3fd0efd 0x9dc48b80bf07aa)) (q (w 0xc2414c40998422 0x12f44b342778516 0xf5625e8b5c8533 0x1aa23c0c8e90d51) (w 0x12f451c43098612 0x117434948e9896e 0x243e12383b28d27 0x8940b480170105)))) (q (q (q (w 0x20e26089c2802f 0x1aa20b4c49f1175 0xa5c5744225863a 0x25941678138863b) (w 0x543f941398266 0x245e4b286a8859f 0x76240fc5a1103d 0x23ac4c0491d81ae)) (q (w 0x25e42b749259046 0x15ec45949278a66 0x3b453048b39492 0x26b40248947023e) (w 0x2a3c491492f852e 0x161614a85849247 0xe6249ac4bb1375 0xf416043998ad6))) (q (q (w 0x27a4354403f807e 0x112e2258ae28ad7 0x13fa4a4ca370d51 0x11f4169843d0cee) (w 0x188a0bfc17f0b12 0x1c5439342d3865e 0x13fe372865888fb 0x1e3a33bc4890d8d)) (q (w 0x2d045a946c781be 0x1ce4352478f90fa 0x25043df495d899e 0x108e21188488f7f) (w 0x15762ae838d0e9d 0x192220bc41709d1 0x21b435042eb85d6 0x12043a44649837e))))))) (q (q (q (q (q (q (w 0xcf44bb46a18c92 0x258619a89768e9f 0x2114404848305ed 0x214217bc5a1135e) (w 0x149c1a7826704c2 0xee42c083c892c7 0x1d4424186ef05aa 0x1d24338863704d2)) (q (w 0x198c332886d0d66 0x19ea1dcc065037e 0x35c091840302be 0xf2641e88988247) (w 0x1aa2115c3370455 0x4241ee40038006 0x145c350850c8b03 0x9a416a88508a1b))) (q (q (w 0x188443685e90d5e 0x19423b86190c3a 0x21b413446718a2e 0x20f60e78a8c8ddf) (w 0xe362a9838d0a15 0x1c9a285c24b0765 0x8d42a14553842a 0x3bc033836e8a87)) (q (w 0x117c21b4067827e 0x17fc41140ef884a 0x208e3558910827f 0x22ea41ec83d11b1) (w 0x22b20e7c009039e 0x1aa2456c4830b46 0x109c30048bb9246 0xac615886a88c03)))) (q (q (q (w 0x1dd246cc00906dd 0x7744f549239686 0x1d824b2c9d101fa 0x66420b49239246) (w 0x236600688d8882f 0x133a4b3c485150d 0x23ac431420f841e 0x2b32431c05b1212)) (q (w 0x37c431454b8a96 0x4b406b840290c7 0x23462d088d091d7 0x105a450c4a31141) (w 0x23dc33a4417894e 0x162c3fa46758dfe 0x1cb237fc3370bbe 0x254436186a9027e))) (q (q (w 0x156427c8291052e 0x13ac37f85451196 0x250c19b83990eda 0x29bc09fc5650eea) (w 0x1aa22b2c76b0a1e 0x15942cb4307860e 0x4fa2b2c4670e1e 0x250c3b6876b0a22)) (q (w 0x2b7c387413f8ece 0x4fe2b2813f0d87 0x29ba17ec41305f9 0xb8449e4565812a) (w 0x200c40488e70a6e 0x1d9c1c1852b100e 0x4fc3bb85a10ec6 0x250c3b68511091a))))) (q (q (q (q (w 0x1cb43b489570ed6 0xb862b28774827f 0x1c3c0cb88f711a5 0x1d9c1c18adf1186) (w 0x4fc4a1876d12ae 0x218421b413f85c2 0x4fe4a0813e85c3 0x15960cb828f159d)) (q (w 0x1aa237fc29f10b9 0x2d941ae48c391de 0x904063435d86c2 0x15420184f30252) (w 0x8dc05d40c780b6 0x1aa211bc8cf0ae6 0x3ec35442418a0a 0x16d449182e701f7))) (q (q (w 0x53431f45058ec2 0x221e20a88868c7f 0x1d9c332861b11f5 0xd2419089b091df) (w 0x212c535870f11de 0x4fc3b080d30a0a 0xc3435448ef8d52 0xc3609f812111de)) (q (w 0x23de09f81010d15 0xc364ab830d0ee9 0x12b448f86fd14e5 0x2ba44788a59087e) (w 0x1c3c23684950da6 0x1aa409f8943061a 0xc363ba895711de 0x1daa47dc5110ed5)))) (q (q (q (w 0x100c06f87ff038a 0x1d8c1d5867b12be 0x248e17383c10ede 0x1f9c20388fb06d1) (w 0x4fc3b089311246 0xda64a1876d11ea 0x24223f3c48311cd 0x1f9c1b448e78806)) (q (w 0xda64a1876d0706 0x23d609481230259 0x59c47a81051245 0x1a443fe86210d46) (w 0x1d8c1c187e706d2 0x250c3b683c10ede 0x1d7a082c13f0ec2 0xd3c2c18293047e))) (q (q (w 0xa941538483085e 0x21b42fc87fd0cce 0xb9c30c86170c3e 0x17e435289e286d3) (w 0x1b0a3afc2e7091a 0xb9c4554105820a 0x23d609f87610d87 0x23d41b385a31601)) (q (w 0x1dbc24680d901c2 0x4fc3b089430eda 0xc34082876691eb 0x1cb2082c9570eea) (w 0x1dd442580f10ebe 0xc36069813f0ec2 0x2f5419087f10d51 0x1d9c3b08109006e)))))) (q (q (q (q (q (w 0x1cb609f80d30a0a 0x18641b484890bf1 0x1db43b7876311de 0x14143b387611286) (w 0x1cb21b4c13f01a6 0x34c1b481290202 0x1dd4186870f12ae 0xedc25f80a6861b)) (q (w 0x32622f80c8814f 0x19d411b85b30bb9 0xff41fd81010eca 0x3243b585110046) (w 0x1d1c26084250ff6 0x1db41b980a7167a 0x414186845f031e 0x46438740239286))) (q (q (w 0x29c59e87470046 0x8e22f81051286 0x4fc3b081f10ee9 0x1ddc18689bf0902) (w 0x23dc12a40238046 0x1aa44a1876d0706 0x12041c186c30193 0xc3409f87610eea)) (q (w 0x250c3b680230ece 0x20b42c88a60831f 0x7c6354846d12ca 0x188431480c701fd) (w 0x103434886090cd2 0x1fe422483ab0cf6 0xe0c0af84890dc6 0x1c3c47b8a890192)))) (q (q (q (w 0x1dbc3b186a903e2 0x250c3b6813f0ec2 0x4240918bd4818f 0x48c3fc40c991a6) (w 0x1224064412397aa 0x1c3c1c187e71156 0x1db43b7876308da 0x4fc3b082e71286)) (q (w 0x12241b381228193 0x2f5452480d701be 0x1dbc3b181091512 0x1d8417389430eda) (w 0x13ac2c24123827e 0x87c31181c70b4a 0x18ac07182950546 0x19f20e3c3ab0c2a))) (q (q (w 0x71c10fc013148a 0x250c3b6876f0ec6 0x1c3c09f876105ce 0xa9c5d882a4838f) (w 0xd3c11f81c7046f 0x1a2433485ff0692 0x111424684890d22 0x1dbc3b18a891492)) (q (w 0x71e09f876105ce 0xd241a7823f046d 0x8dc5d7864e846f 0x250c3b6876f0ec6) (w 0x107c3b3813f0ec2 0x2ebc33042378872 0x10e420f89430eda 0x168c2418802847f))))) (q (q (q (q (w 0x1d9c11f8236852b 0x4fc3b082e7052a 0x122441186e4846f 0x4fc3b082e7046e) (w 0x1db42448b7a846f 0x87c071423f9286 0x8fc1d588f50c2a 0x71c14a8237018a)) (q (w 0x1d84173876f0ec6 0x1c3c1f08591027e 0x10e420f84290246 0x10e42138b3d0ece) (w 0x1dd40c780c70192 0x8c3b3830d020a 0x17642be88c68047 0x3d40b440c585ca))) (q (q (w 0xc4435440c788d6 0x38e0e486a88193 0x1aa2082c2b30d51 0x3dc3544123860a) (w 0x4fe15a86a881ef 0x1aa20c7c2b70d51 0x3f435440ed81da 0x71e0e686a881fb)) (q (w 0x74a0e4c2970d51 0xa840ea41cd8542 0x75618a86a883a7 0x1aa210fc3130d51) (w 0xbfc354423791ca 0xa5e45786a8847f 0x1aa2159c9ad0d51 0x23c435442b5930e)))) (q (q (q (w 0xbfe48f86a8856f 0x1aa2182c8a50d51 0x269c354430d933e 0xc4e4d086a88623) (w 0x1aa218ac2a1063d 0x27d4354431f939e 0xda643486a886cf 0x1aa21fec6950d51)) (q (w 0x26c4354445f9486 0xd461a886a88a0b 0x1aa218dc2a10635 0x274c354458595e6) (w 0x78e0f186a88b47 0x1aa22d9c7590d51 0x2d8c35445d9965a 0x185649b86a88c13))) (q (q (w 0x2eca315c6d30d51 0xa841b846758542 0x85e10b86a886e3 0x1aa233ec98f0d51) (w 0x70435445138a26 0x25e15080968383 0x167234ac2a11241 0x1b14354459d8542)) (q (w 0x1b1642986a88d87 0x1aa2369c2a10dcd 0xa843e040498092 0x1a2e34586a88dcf) (w 0x1aa2005c2a10015 0x1f2c35442a19162 0xc7618e86a88e1f 0x1aa213bc2770d51)))))))) (q (q (q (q (q (q (q (w 0x4e435442d185a2 0x1cb649786a88273 0xaaa354c9650d51 0x37c5a24747836e) (w 0x57623c815c8eb3 0xbaa0a3c46b028d 0x125c54a42eb85ba 0x186c2114479896e)) (q (w 0x108e33086650ffa 0x108c1a48a071381 0x122c242865b0cf6 0x17b43aa88128847) (w 0xc944e0864300a6 0xd24503887d0e12 0x108e21183e30952 0x25206ac0d51025))) (q (q (w 0x1abc4f187df03de 0x3543cf88490c42 0x125e2bd8b00890b 0x12a640e87fd0c1d) (w 0x1772307cbc30fc1 0x12ca2eec5b1097e 0x1c265418a5f1572 0x245a3aacb5f0f79)) (q (w 0x18f4597475f8342 0x1d8e0db8b308ec3 0xe2e4b4838b09d1 0x16623b2c3e50f69) (w 0x1dae3d88121154a 0x1662180caa50601 0x21541cc41398272 0xa444068a0a8edb)))) (q (q (q (w 0x1564465878112a2 0x1dbe19b87670e32 0x75c08081ad0e59 0x177c2c5897b057a) (w 0x250c19b835b0ede 0x1d9c2cb85690f52 0x1dac3d887190266 0x12342fc472d8f0e)) (q (w 0x109c46c476f85e6 0x12c19944278852 0x1dd65d383048667 0x28623bbc4f30259) (w 0x255c3b947c1895a 0x8c04a87668f97 0xd543b487cb0ee6 0xe601c8afa8047))) (q (q (w 0x21ba1aac4651495 0x24c43d844a5894a 0x12d625a86ce8ecf 0x77421f86d50d15) (w 0x2520eec31d01ee 0x17cc3c7409580e6 0x18c45a64769930a 0x16640858aa48ee7)) (q (w 0xb3c38c410b8e4a 0x1c944a189570e3e 0x1c9c19b87290642 0x1422085c71d0216) (w 0x1a821c9c5070726 0xc5c3b246a18a2e 0x1943d4897f0e6e 0x1e9c3b587190006))))) (q (q (q (q (w 0x20ac3b2478f9282 0x25fc39b84af0f1e 0x25043d3800300ca 0x1d963b587190f52) (w 0x4bc4c2891d1215 0x13c435c86210c7a 0xb6417185cb0a66 0x1cdc257876505ae)) (q (w 0x13ac564806512fe 0x1eb428787a90006 0x1e9c4a187ab0f2a 0x1dac38c81ef1282) (w 0x37c02c87fe8b97 0x172e2e5859680b3 0x172c3b2c1330045 0x9e41df8b808b97))) (q (q (w 0x1e3e2e587870742 0x8c56480650ffd 0xc3c40681330f97 0x1e1c3c782d70612) (w 0x1e3e3b587190b96 0xbbc36c8b251225 0x21b435985e91416 0x186430e87a90f96)) (q (w 0x1e543d6880d025e 0x14543b5871900ca 0x1cdc4a187ab0046 0x1664219836685df) (w 0x1e3c2e5878705de 0x4ce3c784af0266 0x1742177c09f0319 0x1cb43da45cb93b6)))) (q (q (q (w 0x1cb60208a688db3 0x118407b81170286 0x82e10580228f1f 0x22ea145c28b0045) (w 0x1e3e07b84610f1e 0x1e3c3c081190625 0x18a404d478f8ed6 0x1d0c24081f08137)) (q (w 0x29543e341f1891a 0xacc4bd810103ae 0x1e3c2bd85a10fc2 0x7241b483090e2a) (w 0x78c0f882d71006 0xda418383090e2a 0x1e044b081390fa2 0x4e43de81c906d2))) (q (q (w 0x8a09cc0f70ebe 0xfdc055406b80d6 0x84414188730182 0xd7a0f1c06d033a) (w 0x224423141f1894e 0x3c40a34211837e 0x7f408b844a828f 0x1a641bd84368507)) (q (w 0xa0c55883f90ee2 0x7f408b81450342 0x81c01141138226 0x102c2c3898c822f) (w 0x46418841fd8982 0xa0e1428238840f 0xe62183c53f153d 0xe845c18b5512c2)))))) (q (q (q (q (q (w 0x1b542f84311877e 0x4608881150022 0xeec1da8adf0d9d 0x12ec474435f875e) (w 0xebe09c868a8733 0x15920e7c0f9039d 0xce453e43b58832 0xce619c8a1c8777)) (q (w 0x146216ac51705a9 0x7245ca43f7832e 0x78e00281e28897 0x144a253c5111071) (w 0x1494418451385ce 0x148e29185388a33 0x77204cc2570131 0x1c01541dd8272))) (q (q (w 0x19e0c880668057 0x8a292c5c10ee9 0xa04011427f84fe 0x72e0e580228503) (w 0x8a071c0e30045 0xa24011427384e6 0x146e28d80228513 0x8a146c28d0045)) (q (w 0x1cc011427584ea 0x1c6038802280e7 0x8a037c06f0045 0x71c011406980d2) (w 0x7860f08022838f 0x8a0f3c1e70045 0x81401141e583ca 0x80e1018022840b)))) (q (q (q (w 0x7b2011c2090045 0x7bc0e841ed83de 0x7360f781cc83a3 0x1e203bc1ef00ed) (w 0x145c17b407983de 0x82624184ce83df 0x8a17bc1e70a11 0xcdc3b645098516)) (q (w 0x15964db82ba8a73 0x18aa02bc0570fb9 0xd43e2457b8392 0x244c16a846304d2) (w 0x59a01ac065037e 0x100c3ed462b8d56 0x7dc2bc86a68807 0x255c3d041f783f6))) (q (q (w 0x97c231828a83f7 0x1a0c45387648af3 0xd7c34287a11286 0x1e740fdc1fb0d02) (w 0xc3c5d046818042 0x2b7c38f45ad8b5a 0x9d410d46839286 0x15c45c46858502)) (q (w 0x1ec202bc5171216 0xb9c30746a79352 0x12e425a46d58fbe 0xde407c843c896b) (w 0xeb42588379884a 0x12c60f3897a875b 0x3c006800903f5 0x3621286cc8013))))) (q (q (q (q (w 0x3e060803b0179 0x29c2060c0e90281 0x4540fd46cd80e2 0x3020a2cb1d028a) (w 0xfc0fd40c18222 0x5440fd4715828a 0x5460f481eb0436 0xafc190858f0295)) (q (w 0x79c5a781010582 0x7ea0a5c81d0ffa 0x2c7a3afc14500d6 0x18bc2af800100ba) (w 0x253407381fa8003 0x64c02ec0f312de 0x72c10140e78232 0x79408e82c081e7))) (q (q (w 0x15f40c285d08c5f 0x7ea0c2c2a502d6 0x17462c88429148a 0xc723bac1ed0575) (w 0x1c427d478f838e 0x1e8620c80ba89f7 0x23e0d5827f011e 0x44a0d5ca8d0d29)) (q (w 0x44e2128005149e 0x2c64011829d0d09 0x51614d814484ff 0x3dc18e85d10e5d) (w 0x2c4c54281fa8537 0x1a562128a528ba3 0x8a396c03d0e59 0x1f1616082bf1082)))) (q (q (q (w 0xa7416081e10435 0x7ea3e5c6dd10ee 0x50a08ac1150222 0x304088819d00ee) (w 0x2b7c3de47db83f6 0x79c28d80228fbb 0x78e04381e28047 0x80a3f8c2df1609)) (q (w 0x44437f47fb8e5e 0x45e3e281168dff 0x283a095c12b0555 0x70c27842ab927a) (w 0xbc429b86b50a6e 0x5561f8815489e3 0x554209869d08b5 0x1ad614588888d3b))) (q (q (w 0x48c3c081e10895 0xe561ca86128247 0x288a225c3370c5d 0x6b23e2c4bf089e) (w 0x15440f6480d83ae 0x21742c583390bbe 0xd1e19b83470232 0x1592409c0e30409)) (q (w 0xeea2b2c55903c2 0x9c0bf43bb862a 0x5fe0808a8a804f 0x1a12411ca4d1375) (w 0x15b62b6857315a6 0x2b520aac15508a5 0x1572229c4bb112a 0x2324126455d88ba))))))) (q (q (q (q (q (q (w 0x7a126c55113ee 0xfec229401f927e 0x109422e824f0bc6 0x2b4c2ba43fb8976) (w 0x1392416c40f0aae 0x2225bc493096e 0x15042b94831881e 0x11ac5614839882a)) (q (w 0x212e21d80089083 0x138c20784930011 0x11ac0d088410876 0x1414e87749083) (w 0xd8438a828b13da 0x1b343af47158182 0x30623581a10182 0x11744b486931095))) (q (q (w 0x8dc0718b548d9b 0x1d7e145812306b6 0x25a44b581f10011 0x1c40fd41f18342) (w 0x1dd614f806b80d6 0x1762425c0e3046d 0x212a08ec1e5023a 0x221c004421f843e)) (q (w 0x212e042887a8bb3 0xcdc29c856512a1 0x12fc24e88228acb 0x1dec43883170012) (w 0xae41668202893b 0xa261448afe897f 0x8a3eec7dd0e35 0x44419d806b0d0a)))) (q (q (q (w 0x79c405872b0576 0x22395c5510a36 0x161c126840b082a 0x102e1de84bb131a) (w 0xbde258858f05ed 0xb0417b804b0725 0x12c42c781e7066e 0x17740fe80088097)) (q (w 0x146c49681fd8aa2 0x2dd217bc28b0aa2 0x1a144094393888e 0x79c15d833b10ee) (w 0x22223c51b0392 0x89e2c485b1044e 0x196a258c337148d 0x32c2ec45dd82ce))) (q (q (w 0x22065c4bb144a 0x12ec54b85e10b62 0x204e09c871c8bb3 0x1e2a411c2df13bd) (w 0x105c1cc478b9026 0x21421ccc19909ce 0xf8431144178646 0x1936030864c89cf)) (q (w 0x25c224cc4990011 0xb0a106c20d0a46 0x1f8c2ab829d0d0e 0x78446645e58bca) (w 0x102a2f2c5e514fe 0x1bc05d440b8a36 0x69436980870d0f 0x21dc19b891b0d0a))))) (q (q (q (q (w 0xfec366865f0676 0x93c44a85c70efe 0x102c22987010946 0xd7a043c45d084a) (w 0xa3c25840f581ea 0xd7e0f38a16849f 0x79c13f879d00d5 0x7844d9427f8a36)) (q (w 0x102e146802287f7 0x23e23f1c19306b1 0x188a409c29115ae 0xa9a429c93d14ce) (w 0x2b32153c6690bfe 0x20a42ac4070a8e 0x152a12cc2591456 0xf941718b211382))) (q (q (w 0x1244203869f0cd6 0x152e3cf87d70cb2 0x265c17182d904dd 0x19a43558349069a) (w 0x1a7e44086f90dee 0x1c1c1fa840d058d 0x1afc12287c6858f 0x1a7c37c86f30cd2)) (q (w 0x29fa122c7d71102 0x253c2d78555067e 0x10641d687eb0ae2 0x79c1c686cf0a7a) (w 0xf9412287d10a36 0x11c4163828d0656 0x1c941a082590fc2 0x15241374245957a)))) (q (q (q (w 0x2b3417182d9015a 0x1f5c1f283c9058e 0x1f8455e87250656 0x90c1d9426f84b2) (w 0x2b3417182d9067f 0x155619583e50792 0x152c1d3840904de 0x1f840b085b5048a)) (q (w 0x1552122c48104b2 0x1f841d384091726 0x9be2408259048a 0x1fac51a894514fd) (w 0x253c3f0834107ca 0xe34367853d075a 0x11c45c987d103ce 0x914287826f0a96))) (q (q (w 0x16d424082590fc2 0x1f82122c76502c2 0x1d0c12c826f9782 0x1d941228481071b) (w 0x115c4ac8a84848b 0xeb62208aa50e4a 0x11c639280f10fd1 0x152e21287430882)) (q (w 0x10bc1ef875b0ccd 0x15b21efc32110ee 0x2a2a2aac33b0bb6 0x10ba2b6c8c709de) (w 0x1ebc0b385719076 0x15b406b85ed0cf6 0xa7410d8863043a 0x2ec16180a30522)))))) (q (q (q (q (q (w 0x7ec017806903ca 0xb1c146855510be 0xf3c1ed87c70a22 0x1e7c3eb8a0307b2) (w 0x20c3e887df05ce 0x1aac201812e8aab 0x2a2c32a81030c3e 0x7941618291054a)) (q (w 0x10d407583df03f6 0x113c1bc855501a6 0xb9c3cf87d70106 0x23ac01b42a58fbe) (w 0x40c47384f2806f 0x1aac0b3867b006e 0x10bc33286670c36 0xf845b4403785ce))) (q (q (w 0xe5630983950bca 0x16c427884e70d9d 0x13ac28885e10b3e 0x1e7c3eb83790f8e) (w 0x29fc2f043df8fa2 0x253c3098395009a 0xc84193832307be 0x1e7c3eb82a5006e)) (q (w 0x152c3a184830912 0x120412287df091a 0x1f1c28882c6809b 0x1a141ed83cf0176) (w 0x1cb4199829d0dce 0x253c53486950efe 0x48404184c1039e 0xd0a0e7c0a70fa2)))) (q (q (q (w 0xdc19081cf151a 0x12243cf87d7009a 0x152c21287430906 0x9143ef848d0fc2) (w 0x1144161404d8902 0x285c283880b0032 0x1f5c01b832103ce 0x1342a8851b0f3e)) (q (w 0x122424087e10a96 0x9143ef848d0906 0x1d9412287df042a 0xf744c284ee8033) (w 0x188c35784070c42 0xdc1918327082e 0x40414886dc806f 0x99c0db89050f2e))) (q (q (w 0x1f5c1738037043a 0x6dc23b404d8f3e 0x11c40268b72839f 0x1363a184250882) (w 0x6dc0df8799006d 0x1d4a122c0650796 0x912152c1bf0cae 0x26fc069844103fe)) (q (w 0x12342448483009a 0x1c7a0ffc4810032 0x1cea122c73d01e2 0x914152871d01e2) (w 0x3bc4df837301a6 0x1340ff894305ce 0x120424684890906 0x25541e4404d8032))))) (q (q (q (q (w 0x196424884070cd6 0x2b3419f83c881df 0x7fe19583a70812 0xcac1f5890f01c9) (w 0x18a401881de81cb 0x2eec31686f90c7a 0x394130833f0bf6 0x1f5c3e38517037e)) (q (w 0xb64171832b00ca 0x11cc12c87e107ca 0xb640ff80ef0752 0x1e7c3eb83e505c6) (w 0x1343ef82590fc2 0x13d2072c0190902 0x3be07783c3078e 0x77e33486210ed1))) (q (q (w 0x172c37c81070206 0x3bc2d384731102 0xf9419582d910aa 0x9643f0851500ca) (w 0x1f7c3cf87d70902 0x3960728019009a 0x394032897f0f8d 0x2af41c640198032)) (q (w 0x1c9402684810fbe 0x1c2200cc9570032 0x1360d886cd02e6 0xdb2072c3d10f71) (w 0x1343ef80ef85ce 0x5ce4ab80190f7a 0x114c20a82271319 0x12ec0ffc70109be)))) (q (q (q (w 0x109424081730fc2 0x644ab87bd08ba 0x1f8425d808682e7 0x138c20a84b4844f) (w 0xdb43f042458716 0x9143ef82e70976 0xd52122c465032a 0x103c20a86cf0856)) (q (w 0x11940ca824509c2 0x17608c805c848b 0x183a152c9450ce9 0x1c9406e82e50976) (w 0x11743de42c38e86 0x22163c9570032 0xcce44383d307ae 0x1154332810113c1))) (q (q (w 0x1c9406e82e514ee 0x109400c87bd0586 0xcfe4ab81730e86 0x19419f81ff0fc1) (w 0xb0c39282c7084a 0x255c00c87bd02e6 0x21c36a41ff8902 0x1d0c39280dd0666)) (q (w 0x643de81730586 0x11740ff848112ae 0x21e4ab80190f7a 0xaf20d5c1ab0871) (w 0xa9408c853d160e 0xd0419984b5094a 0x12042e681ff88ca 0x255c3de808702e6))))))))) (q (q (q (q (q (q (q (q (w 0xfb416d42c78032 0x20740c680310ba6 0x3840b286610c4e 0xcac5d28ae701b2) (w 0x21c09082e50fae 0x1d0c16387df091e 0x29a018c95702e6 0x1c0420a8009077a)) (q (w 0xc43f0816589be 0x255c3de808708ca 0xd200cc4810032 0x18f42ff86b31002) (w 0x1abc35280df01ae 0x10344cb87ed07ba 0xd617887468063 0x21e1c083870d8d))) (q (q (w 0xfcc1f88a7b120d 0x2b4c35c85750c42 0x1b220b9c4f7167e 0x156c0b987d117b2) (w 0xe840d989ed0d9e 0xc3c5df85ad084a 0x21942d78a130a66 0x12043e381bf0f8e)) (q (w 0x17da0b9c0190f22 0x3743e380650a2e 0x1c9424081730e86 0x9cc51d417392ae) (w 0x284c187831084e7 0x1e4424088650b16 0xa440bf42c78032 0x78416b82bb0582)))) (q (q (q (w 0x1d0c06e8b5504e6 0xefc3928173058e 0x255c3c884810742 0x20dc3dd41738032) (w 0x104284417f880e 0xfd42cd42c783ca 0x65c45142db8e0e 0xdf43bf85c705b6)) (q (w 0x13c41554005800a 0x16842758511065a 0x8410242ab903a 0x1f4428d81e70046) (w 0x1c1c4cb86a30556 0xc46145879f07ee 0x8bc16d8197016d 0xb1c1018b550a1e))) (q (q (w 0x18bc1be80470082 0x253c0fd845b03ca 0x2de14584250622 0x5f6185819702f9) (w 0x1a8c2a282ab1369 0x1c1c2068997159a 0x11ec21b844d02fa 0xc845aa83310b1e)) (q (w 0xdec0f2862f057e 0x1e7c188894f03f6 0x1dc43e380b7084a 0x1f1c3de85cd016e) (w 0x17d40e28396816f 0x63426983e70756 0x1bdc08386290d56 0x1f443f985cb0df2))))) (q (q (q (q (w 0x75c0f381490642 0xa7c3ce842d057a 0x2dc06180eb0236 0x16843cf87d70f8e) (w 0x1e4424087df0f7a 0x1d0c24184890032 0x2de3de87df091a 0xc602f85170061)) (q (w 0x227c0cb828f14c9 0x1043e8851505b6 0xdf403280470722 0x116c40780048083) (w 0x9a40fb40058616 0x21b435988010bd2 0x40448386190c3a 0x65c1478bcf000a))) (q (q (w 0x19428b80310e0e 0x1f5c00c87910902 0x1f1c0df84250f3e 0x163ef848d0e86) (w 0x54c1da8b57017d 0x65c147840501d6 0xb6c44f81fb00f2 0xdf402080650a2e)) (q (w 0x1f1c002894f08b6 0x12343a180190f22 0x1ef439280b7084a 0x164ab81730fbe) (w 0x20743f8803510a5 0x4bc30c861710da 0x16840bf83ab0c8a 0x11ec0bc403580ca)))) (q (q (q (w 0x65c5e7808505f6 0x1c1a020c0f9000e 0x1e7c3eb80410062 0x4bc4ec8812810b) (w 0x18ac31d40c39202 0x35c3228b2f0756 0x1f440f580c301be 0x1e7c3eb802f006a)) (q (w 0xd628b8065037e 0x54c262840117a1 0xd40fd807901d6 0xc43838197051e) (w 0x253c2e6879f0fae 0x1f1c04287bd0e4a 0x643c88481000a 0x12343a184830912))) (q (q (w 0x1c940b987df016e 0x14e2002c9570f7a 0xbdc2eb80358616 0x2141bc8082810b) (w 0x5cc3ef848d0e86 0x143f084810f7a 0x2164ab80190f22 0x1f2a01ac2f70069)) (q (w 0x1d0c0428035129e 0x1ef40b987df091a 0x643c880050fc2 0x734141403592ae) (w 0x1b3c049854106f2 0x2ce42f185b10aae 0x2162eb830b066e 0x1abc08380870ec1)))))) (q (q (q (q (q (w 0x19426983dd113e 0x6fc3f680d701be 0x12243cf87d70f8e 0x1e2043c0650906) (w 0xed404680bd0076 0x1c1c0cb828f0082 0x20c0438405081a 0xd400c8791010a)) (q (w 0x1f8424687430e4a 0x1ef40b987df000a 0x24b201dc9570902 0x1f442a881fd1462) (w 0xd401d850f0a2a 0x255c3c880050fc2 0x2c22c40058032 0x109454684390356))) (q (q (w 0x120422e83d7006b 0x1401dcb5f000a 0xe2020c0190f22 0x268c41485d5065e) (w 0xa4c43f881d127a 0x4bc49281c30c2e 0xbcc06e85a10ffe 0x121c1e0879f0fae)) (q (w 0x1d0c22e82af07ea 0x1c9424080cd0fbe 0x1f1c3e885110fc2 0x1e440028041096a) (w 0xf6400640398032 0x120401c851b0aee 0x105400c87910516 0x2d7c0028041096a)))) (q (q (q (w 0x3600280190f22 0x1400684bb0075 0x2a2006c0190f22 0x1f1c56981bf124e) (w 0x1c943e8803509ba 0x1b343a180cd0fbe 0xd622e83d702ca 0x2cbc03e83770035)) (q (w 0x194c0928103020e 0x19242b786190c6a 0x13dc0f987c7037e 0x11741578707006a) (w 0x12043a180dd05e6 0x19406687df0f3e 0x1400c8791001a 0x643c88b5f0e4a))) (q (q (w 0x160028941000a 0x2a34074811303f5 0x11042128aa50fd2 0x1e4400281210902) (w 0x158c3a1400d8032 0x6e0d086cc8033 0x3201ac46503e1 0xd6a002c00508ce)) (q (w 0x2f4a006c2c107f6 0x2d541df853f0d3a 0xe6212828b001a 0x280c5e985c105f9) (w 0x7841018029005a 0x253c037828b1366 0xae4079403b8072 0x1bc01d835b16aa))))) (q (q (q (q (w 0x69c1458039129e 0x2ac34340399272 0x20c26081fb0832 0x1f2c2e2829f0466) (w 0x22405d403b857a 0x10604189f30832 0x155c12d87a10d9d 0x175c2f185b10466)) (q (w 0x253c03780411672 0xcdc1dd81a70076 0x1f8459d85390896 0xe43ef828b1232) (w 0x1a0201cc7430f7a 0x24e410281a700d2 0x146c14581e70046 0xa442b0403b8072))) (q (q (w 0x8140da86810552 0x1bac2ff81e70046 0xec3ef82f31116 0xe417b851b0fc2) (w 0x1ef4392874301ba 0x79415f40398516 0x10b40e5894f03f6 0x5dc0b8884f0472)) (q (w 0x2d541df853f02ea 0xa2c187893906b6 0x126c004403b8072 0xbc43214041895a) (w 0x72c11c406985be 0xa7c02281fb0122 0x18bc16082bd03c2 0x188409381011256)))) (q (q (q (w 0x134c16b85330d5e 0xa2c2d089af100a 0x1be17b8564808b 0x1c1c1fa840d0089) (w 0xa22022c06f0fc2 0x1e603787e11256 0x1f844d782d7008a 0x2c2022c00500de)) (q (w 0x180c0348017013a 0xfd42068abb09e6 0x37c383879f0fae 0x18843068079008a) (w 0x133c40382d70d5e 0x1f842d08005135e 0xe401d87df00de 0x96200bc7bd0e4a))) (q (q (w 0x1fba01cc77b17a6 0x13bc1a4403b800a 0x133c3578669054e 0xec094812f00b6) (w 0xb943cf87d7000a 0x5c3a1879101ba 0x96201dc7bd0e4a 0x40c3264045895e)) (q (w 0xd34094812f0486 0x83c35786690c42 0xf9419584cf05c6 0x190a037c79f000a) (w 0x2264121864d0eee 0x83c35786690c42 0xcac26782e305b2 0x1bc06f80d707ca))))))) (q (q (q (q (q (q (w 0x1e443cf87d7000a 0x17e45bc406f8f7a 0x4b203cc00505ce 0x2794193864d09de) (w 0x19a4400842f069e 0x35c26786af0d4a 0xb9c3f7807901be 0x1bc3f0849d0fbe)) (q (w 0x1e443cf87d7000a 0x1c9400b803b0f7a 0xee00288de802f 0x1c9406e87bd002e) (w 0xec392406f8e86 0xdea01dc0170f7a 0x2a645018865004e 0x9e0d984af061e))) (q (q (w 0x241c279885900d1 0x1abc3518621103a 0x1e606f84cf135e 0x1a432381b70e71) (w 0x17cc13180b3013a 0x241c411810709e6 0x1a94310860d1002 0x37c20684d50d5e)) (q (w 0xce2034c06501ae 0x1de416b8951147a 0x1f8419b80690e0e 0x1401387df00f2) (w 0x1e44069879f0fae 0xb9c4d740278f7a 0x1abc08381de80d3 0x224a03cc4cf145a)))) (q (q (q (w 0x41c33485f30a4e 0xb9c26789070d5e 0x1f8402287df0fde 0x1f5c002806500f2) (w 0x8543ef40458f3e 0x35c022802680f3 0x1c94037803b01be 0x2ca00bc0170f7a)) (q (w 0x494279818304c6 0x9e0a6805f00fa 0x1a4c42d841109d1 0xee0d1845d02b2) (w 0x1c9406e81851521 0x1bac31285ff0c42 0x16842de86e1103a 0x3343ef82f3000a))) (q (q (w 0x2d7c3a180170f22 0x1e92022c0170f22 0x8d400780bd04b6 0x27bc1b08b550466) (w 0x89a037c41b0346 0x9a022c017008a 0x17f40b5816d015e 0x194c32a860b0c3e)) (q (w 0x1940df82110ade 0x1d0c3e382f301ba 0x1b3401d819b0e0e 0x1c943cf87d7000a) (w 0x5c3c880cd0fbe 0xb0c22a4027808a 0x109422e8a5f0da6 0x266201dc027002e))))) (q (q (q (q (w 0x9c3a182e5000a 0x1f7c00b8227008b 0x13400b407d8076 0x5944cc87e0810b) (w 0x5c002845d0946 0x2143ef802705ce 0x20b203ec07d010b 0x157443b81a5050e)) (q (w 0x1b3424f885b0bb2 0x1f7c02287e102ca 0xd0400b845d0076 0x5e042807d004e) (w 0x80c4d980290131 0x9441ae8363027a 0x9e145819d00e6 0x1104552811308ad))) (q (q (w 0xefa014c0170242 0x215c47c403b97a6 0x1a643ec40458522 0xaa406987db0286) (w 0x1b842ff881d008a 0x1ef43f0888b0dd6 0x48455283f90226 0x246c08c84250882)) (q (w 0x1f7c1a382f3002e 0xfe43e381bf0076 0x11042128aa50226 0x203c13f87430242) (w 0x1e4400b81190052 0x6e00b87910036 0x7fa014c03904dd 0x5c23280cb0942)))) (q (q (q (w 0x1d0c014801a8077 0x6c5e087428053 0x256c04787ca808b 0x101c382407d8232) (w 0xc9c0b584d1140e 0x3142fe86ab0cc6 0x21617289110ede 0x1f404280d31445)) (q (w 0x1f8405380830782 0x11c01487df008a 0x115c48d8a690e5a 0x142208425154a) (w 0x1d0c090879f0fae 0x5c08c801b0682 0x9fc00b40298f7a 0x9bc00d40298052))) (q (q (w 0xe601c87bd0e86 0x1ef400d800500d1 0x15a022c0390fbe 0xd24293849502b6) (w 0x18d406980d901c2 0xf043a480850cc6 0x118448d80830f8e 0xb943eb879f000a)) (q (w 0x5c08c80290e86 0x1ef400d80390fbe 0x1f7a014c0450fc2 0x197c01d87e11332) (w 0xa43a182e5000a 0x1600b81190036 0xeb424a80831235 0x1400b812101e2)))))) (q (q (q (q (q (w 0xa623080168037 0x1e44002801701ce 0x5c55e80788073 0xee01c87e1000a) (w 0x1ef401d80290035 0x11940ca805c8037 0x6e00d8005002e 0x8543f08aad1079)) (q (w 0x3c423084250fbe 0x6c0028017157a 0x2daa014c0390f7a 0xd43c882450e22) (w 0x6c00280170052 0x25fc39e400592ae 0x1cf200bc7c301ca 0xfd4093401b9782))) (q (q (w 0xd63fe86ac8053 0x287c0968639165d 0x19145ea403980ca 0xee50f815f0756) (w 0x32022c28f00dd 0xe743b9400d8516 0x1b8c4b387c70cb6 0x1f5c3cf89fb02be)) (q (w 0x37409380550706 0x143d887250212 0x12bc1398302808f 0x1c8c1cf4055861e) (w 0xfd42068127099a 0x14dc3e340578e0e 0xcb433b82f10b76 0x1f842678a0f0b42)))) (q (q (q (w 0x1543ef81971676 0x1e7c14580470e86 0x1bdc02b88a70f22 0x200433986c10d46) (w 0x1a343fe868f0c42 0xe0c35386910d12 0x1ec439281090fa2 0x11e00284c908de)) (q (w 0x1b4436f88970b9d 0x49c32d867b01be 0x1b8430b86a3078a 0x1684297815f1512) (w 0x12c01187e100a2 0x1e7c145851b03ce 0x1c9408487910fae 0x11c04b87df09ee))) (q (q (w 0x1f1a025c0050f62 0x154419b8989101a 0x20543ac83e90fc2 0x185c1be886d0ffa) (w 0x19448388d30c32 0x1e7c02384f70096 0x1ec439281090f22 0x1ff43b34047800a)) (q (w 0x1d0c06e80290c2e 0x4243e88b5f00de 0x1ef439280050f62 0xa63c8828b008e) (w 0x8403a803d0a01 0x79c011806f040a 0x1ef414580290a36 0x4aa014c791008e))))) (q (q (q (q (w 0x42406e82f3172e 0x3343ef80050f62 0x1943c880470f7a 0x1d52014c7250052) (w 0xa43a18791008e 0xe1423f8a208053 0x112440a890b05aa 0x21b43fe85e904d2)) (q (w 0x19430c86170c3a 0xbcc5ea4047837e 0x282025c10901ba 0x11cc0c4818b0492) (w 0x57c12a86e50cb2 0xea02ac7d70f3e 0x1541738a890dca 0x17ac31486a30c0a))) (q (q (w 0x1fdc34887fd00c2 0x209441388d3143e 0x1e7c3e883830212 0x1ef400287b10fae) (w 0x285a02ac7250052 0xec0f384890efa 0x4241b682950fc2 0x25c28d87df05ce)) (q (w 0x1ec43eb879f00aa 0x1c9401487bd000a 0x15618b882a8077 0x25c02bc8a70fa1) (w 0x1c9400287b10fbe 0x99c01b405d8076 0x160448282950812 0xec02e82e70212)))) (q (q (q (w 0x1ec43eb879f0f7a 0xee39280050052 0x8ec5b88b4117b5 0x6641468ad10be6) (w 0x35c1818669110a 0x1a4402883f500b6 0x287c3fc87f70e86 0x1e7c08488250d4e)) (q (w 0x128439280290fae 0x25c3e883830076 0x235400287b10fbe 0x1f7c04b87d10706) (w 0x16e39280050f62 0xd7a02ec5b10d9d 0xdf41c187d10a36 0x4241b687f90fc2))) (q (q (w 0xb9c39280050f62 0x16a030c02900b6 0x1f1a014c02901de 0x1d043fc8383008e) (w 0x1ec43eb80610212 0x11e02d8725000a 0x143d8804b0e85 0x252a025c72500b6)) (q (w 0x12c0cc8ad116e2 0x106c14680290fc2 0x11c02883f500ca 0x152014c7250076) (w 0x20543a8403b895e 0x185c023c86d0ffa 0x1b5c09e404b8c32 0x16e039887900ab)))))))) (q (q (q (q (q (q (w 0x1cc0ce8b77017d 0x134c1d08707080a 0x22cc3518481132e 0x1fea030c28b0dda) (w 0x4dc09a8131016a 0xd6c4d9800d03c2 0xa2c030832106ba 0x1401487b10f22)) (q (w 0x1b04204854e80c3 0xe0c4b3868d0dc6 0x1ec43cf876702be 0x1f8446d87d100d3) (w 0x1ad43e3874300c2 0x18600287910052 0x20540de80e10551 0xe0c2ff87fd07d2))) (q (q (w 0x265c37186af0d46 0x64c3838743081a 0xa43cf89391396 0x1845c880050f62) (w 0x265a030c7910fbe 0xa2c3a5406f906a 0x14542988a8080eb 0x123400c40798706)) (q (w 0xa400287b114ba 0x1f2a030c79100c2 0x1f63ef81010456 0xc840a58b230fa1) (w 0x1c1c4cb800d0d46 0x1f43f086b5004e 0x18408087910fbe 0x3600287b10052)))) (q (q (q (w 0x61c311807f0161 0x2c8c106855f10b2 0x183440087fd103a 0x1a8c244867b0a22) (w 0x5fc44f86af0d4a 0x10344cb88ad135e 0x4f402880730e0e 0x24643a1819301e2)) (q (w 0x4043eb879f0b42 0x1ec43e883830052 0x143c2db4027800a 0x1234206820b099a) (w 0x1ac0eb8707045a 0x1f2c258876d0e86 0x1d419b86ff15c6 0xa43e880270fc2))) (q (q (w 0xa2c00287b10202 0x79c56c806a804f 0x3414580270046 0xa403081010f22) (w 0xe0c28a889e801b 0x1f44183880e8047 0x1a8c40e8b1b0046 0x1c1c031840d132e)) (q (w 0x1f843c887df1396 0x1d62068078804f 0x16ec0fa822304e1 0x14c405686e10c66) (w 0xb0401f81d700ee 0x148a01fc51500a2 0x1fcc40f821d002a 0x6f401f832116aa))))) (q (q (q (q (w 0x19042f6864b0026 0x14ac2a385490cf6 0x1c1a00ac5a10a2a 0xc8404587f300de) (w 0xa1418583590302 0x43c00a87d1101e 0x64c078813d021a 0x120c244848d0e86)) (q (w 0x4843eb879f0902 0x343c880270fc2 0x1ec401480610202 0x14542984015800a) (w 0x87416485fa807f 0x203c21084750d96 0xfc3e885190a9a 0xc8420482c103ae))) (q (q (w 0x283c42c84cb0f06 0x1ba440e86ab0fe6 0x168400a85bd0dc2 0x1f5c3cf87e1004e) (w 0x143d881010052 0x563c88061001a 0x1c1c3e8806300e9 0x93c2c581d7166e)) (q (w 0x5442e8ae3066e 0x1e4401480050f62 0x3600680610202 0x29d200ac3b31409) (w 0xc845aa83a10a7e 0xa2c3ef835b04e6 0x78c02a40618f22 0x265c078870700e6)))) (q (q (q (w 0x2d543f986f70d56 0x1d0c0c987e30642 0xa4145806105e6 0x1f8400682d70f22) (w 0x8c1f486a280ab 0x4c031840d132e 0x272c08086d70e0e 0x1e443cf87df004e)) (q (w 0x22c0ab40278fc2 0xb4c2e54061851e 0x61c3f9406f82be 0x1bc306881d0162) (w 0x10344cb86af0d46 0x1ec030870700c6 0x3c40bd81810292 0x1e7c24084830912))) (q (q (w 0x1be0c985a10fae 0x1d60af850b0b95 0x23f430681870161 0x8c50286af00ea) (w 0x1c1c031840d132e 0x6040a4807b00c2 0x64c2d080f102f6 0xbc4179874300de)) (q (w 0x1f8402a802705be 0xa43c8800d05ae 0x23f203ac0050f62 0x10340118a050a16) (w 0x8e203bc5a100c6 0x20042dc8533039a 0x2d5403687f30de2 0x1841ac85c30642)))))) (q (q (q (q (q (w 0xf8403b8707051e 0x64c03780750082 0xbcc16f82f10e86 0x1f8402a80270b42) (w 0x3416b87910052 0x1f7a013c0050f62 0x3416b8791074a 0xbcc00c4027804e)) (q (w 0x343c88029004e 0xafc3ba8116801b 0x3d200cc51b03ce 0x2f04006402781d2) (w 0x64402d40418fc2 0x1a8c25789970e0e 0xf9456d87df05ae 0x1f8400680f1042a))) (q (q (w 0x1d0c01480050f62 0x102c38340558082 0x1a8c36b899700e2 0x1543e8814b0032) (w 0x143d887e10052 0x18c206802280ab 0x1865d5800c80b7 0x1b6206826d0791)) (q (w 0x10a4213804f06dd 0x2541bd843d0b1a 0x60436b808b02a2 0x6443e0887902f6) (w 0x1543f0806d0e0e 0x3c425787b105ae 0x3403082e70fbe 0xa40208743000a)))) (q (q (q (w 0x1f3c44b8880809f 0x1a8c26784d30786 0x1f441958adb10aa 0x10403082e7009e) (w 0x1f8400687d70f3e 0x22fa020c0050f62 0x1a2027c48d092e 0x130c3e387cb0202)) (q (w 0x155c5cf40558b9a 0x1f7c02a8bd305f2 0x1cac3e88383009e 0x1ec400680410052) (w 0x1ff41c94055800a 0x1a8c0868267037a 0x148452e852d12ba 0xb94246849713c6))) (q (q (w 0x13b445b821a80c3 0x2f4c21385590986 0x16ac4fc81db11fe 0x120446240699456) (w 0x1f7c03483210a52 0x1e7c172805500c2 0x1ec400680410fae 0x75c2df4055800a)) (q (w 0x18610582030a1e 0x14742888377168d 0x4840da82a90f8e 0x2e4c44f406d8052) (w 0x160c036806100a2 0x1ff43e584430502 0x43408785ff0d66 0x1abc35286a30202))))) (q (q (q (q (w 0xb9c20689970dc6 0xe0c006803b0fbe 0x1d0c020872b0fa2 0x143d8802900aa) (w 0x1b5c42586e280a3 0x1cc146813d0202 0xe0c02887070322 0x1ec4020872b0fa2)) (q (w 0x1543a180f1000a 0x6f42af40518052 0xd24151847f0f5e 0x1a8c33485ff0ffa) (w 0x157a030c2e70d5e 0x19ec3fe886d164e 0xab40b386610cc6 0xb9c14a806112c6))) (q (q (w 0x1f941cd800080c3 0x19ec3fe86370886 0x134c0b386610cca 0x6173829512c6) (w 0x984133837f0c45 0x19a43fe834f0886 0x122400086af0d46 0x15f42c182931006)) (q (w 0xb9c028829500c2 0x1f5c3cf803b0fbe 0x143d8800d0082 0x1a2006c0550e86) (w 0x53c33c404195fa 0x1ef4060802880a3 0xa9418c4055801a 0x79444182c115ca)))) (q (q (q (w 0x65427d8143004e 0x1a42034c46b028a 0x1b5c3b380130136 0xd2c13580690202) (w 0xcac3e88b230cc2 0x1e7c02087e106e2 0x1c1c00287b10fae 0x6543a182e5033e)) (q (w 0x343de846b028a 0x4e02a87910052 0x269412f81d30405 0x1a63c887e1128a) (w 0x91c57d85a50c7d 0x193c43f84f909fa 0x1f1c0da84eb0552 0xa04148850f0406))) (q (w 0x1f2c15f8117043a 0xe0c160832100d2 0x9c3e8802f03ca 0x13ec0a1801901a6) (w 0xb9400287b10fae 0x11ac0a281950e86 0x1e44014800d0f7a 0x1980aa))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,479138343962291100518806182917118431240233),(1,436896446344929305),(2,1761333),(4,14631420108),(5,702645114753835061),(6,16643792949),(7,7674638256168252833927),(8,1013394038932406300),(9,1139547054293819432),(10,2576168107864535259525770471915564),(11,5132019112973094359983419950309384),(12,9150260675279222906920),(13,69518990584005409204871221),(14,5132036476173130536090726915252366),(15,3969998169230718473194931624643291646999732249),(17,3800466176182147424264),(20,16644243509),(21,8117549285463603519621),(24,2535563674273743214498086555688977),(25,17047003262),(26,227055258755097),(27,170158797699029965600312514390597807972377),(28,17282032966404994442607700993246380036),(29,17114833053),(31,1860043276791652390),(32,17114833144),(34,15101075601),(35,1032566818081516508773974614038),(36,140200685658164),(37,84930765462076745339707414),(38,139103322169501),(39,4612122915424696803357),(40,15385147558010829815837),(41,1261055727171215367),(42,136352394289192),(43,1117019157263884313),(44,2213848002167801323525),(45,463924093771915281),(46,1148555910333448396),(48,2535563673064448460008581065228329),(51,534853873601235722806479700113),(53,84122438541352),(57,84122371432488),(64,15385147562957692182545),(82,122113314174702019548659741),(99,123708816695429),(100,103915459944500),(102,16980385985),(103,15101247574),(106,47830702170131),(109,614075992150516293606721724497),(113,95118829191208),(118,10000425012),(123,10268876852),(125,10537312308),(126,10000310324),(127,6490680590218210865775342848057392),(130,97867541938228),(133,106115691118616),(138,10268893316),(142,118206560108584),(145,106115556081704),(149,18135842811234582790307848),(153,139104932773974),(156,12953264180),(159,846774597487591476),(162,118757994471560),(163,15100780697),(165,1860113648220561448),(170,71334814684527579455152304),(174,121508518396059),(175,53332153065494),(177,2398355985746165399560),(178,1148541614803321047),(180,1013428677172691077),(183,66498963579883003948712076),(191,572024229798355023),(199,103365100077108),(214,3726481016212118773782),(215,1013431976445812881),(216,139103322169492),(220,37782769078483210838540293),(221,89464348029149190027550728),(224,140204713123892),(227,90718635196456),(228,1466420),(229,95118829854760),(231,37782769078487609153757192),(232,94569074032681),(234,139100905775156),(236,2150190453584585897409895756611588),(238,120960775823412),(240,11745419304),(242,11208286248),(246,1035923583015108649),(247,1416267478904474746426018125508525269551751176),(249,16643858473),(252,31433842382079911780335624),(253,9798992004),(256,76473782147245031658266648),(257,792724804889280552),(259,1148536114023440436),(260,193522435891291),(266,572025878662881333),(267,139102986395700),(268,31433842382078812268707848),(269,12483674284),(271,139099831173160),(274,9408969986661927780404),(283,12617809972),(287,103915527053364),(288,123709487816756),(294,1148555909259911376),(297,13825794191),(298,436899747228860438),(302,107602515179684354985713700),(314,11879702568),(315,139101174374452),(318,1062963873215545519),(320,11879686184),(326,11879456808),(331,11007066164),(332,1148541614534811808),(333,118757524537396),(336,123709756219444),(344,103366039601204),(345,140200685781044),(346,972892981387534388),(347,97868145918004),(357,126035017979635242799374362),(358,12819341489),(359,38388006922709196480167960),(360,139102986444852),(365,9150233636087393730585),(368,990910679371882628),(373,15089999660526313381934),(375,1288072928298221585),(380,140204712779965),(383,76169411045731338307141684),(384,14362001432),(386,139100905914420),(388,139101174472756),(390,140204712632372),(393,11745280052),(394,1135011021691519029),(397,1135012671898640437),(398,11007107124),(399,1139529467074682932),(412,140204511338671),(424,106115691323444),(435,139101174136884),(436,12617678900),(437,139103321718937),(438,69827377504316),(440,9372085527150213128245),(442,228704257384473),(452,1612349146651205719),(455,1148544913740783751),(460,77077323008157658444341334),(469,15053020595190753755202),(471,84122707066932),(472,1013430876934627488),(476,436943330423539818384857645227898281730073),(478,140203236532443),(486,2251609936497299083896645445173292),(489,1139534415481471191),(490,1148541614803247264),(497,1445725305884565583),(498,572010483352567861),(503,15680227902597896912910),(507,12953297041),(510,14496718900),(526,1013431975707672733),(529,172881056634404904272801227475779668123673),(531,14161658060),(541,123709555318944),(547,140203235115048),(559,97868213100596),(561,10920927384338698674184),(572,1148541614735728785),(574,16912449560),(578,119995037618709500889636889),(588,139103053660364),(595,495452590638293074),(596,1860069667755450433),(601,139103322169540),(603,1148541614736146592),(607,7047507506656709771304),(621,37056632180424777868648959363538632844),(630,1884387),(631,262463238002884740209696759812),(639,7139715221655244070559828821950492),(641,1010196854899879905402200621122),(642,12751790132),(646,534828484978197960960625778729),(649,801724854700613693),(652,33551455035463848864268334),(655,16912449632),(657,32946918338680239438708780),(658,76473118375285377283366964),(659,175930249584699),(661,4686036005155767115863),(662,436899745752383536),(666,15906414724),(668,140203169161404),(669,31434469665966105781633041),(673,138554371571901),(681,76167935017930529062690840),(686,1148544913673740495),(692,140203370487985),(693,140202632290356),(696,1589839392301105205),(700,10921341783677694550024),(701,12617719860),(704,436896997979791385),(706,11007139892),(714,16712007905),(718,5111711971772292256281481385705525),(721,139102986281012),(729,16979828788),(740,1139548160517439645),(744,972895728958587012),(750,122416726221243988318978114),(755,126037490032514844821200937),(756,3481897),(759,228700096462856),(760,123708212748441),(761,1823994134176776196),(768,120411020042388),(771,572025878327336989),(772,139648044269620),(776,193520556793885),(778,140204712927284),(781,3449113),(783,3514649),(784,3547417),(785,262470492037476332793191841836),(788,3547423),(795,3449129),(801,1783483730447679532),(804,1032508491653547823603615440937),(808,846822926480880858502045941847),(813,14942340130748496445506),(814,108313439338637),(824,382498151756754483437246281128165345886233),(829,14610298737421724516418),(830,139102986289204),(831,1013430876934185105),(833,16710942744),(837,105563183808564),(843,572025876515201041),(845,140200283308198),(848,126038486251270416774897705),(852,120960775659572),(853,3514721),(857,3416421),(859,3481957),(861,153937466564616),(864,3481959),(865,106114550235188),(866,12617670708),(870,15101255840),(871,136354073264332),(875,136349710737540),(876,117656200593472),(877,1139534415280095380),(882,23623114829),(886,1860056470931357718),(887,1878069768050090020),(894,1135012671898640540),(900,139103322169532),(902,548888),(903,972861641346555956),(906,69521204490580213437300889),(907,1148542163887702188),(918,118761685328007),(919,118761350013076),(922,5801031612904732064010244561485841),(930,127008090284167),(934,139104060145821),(935,140203236147375),(936,11363649245956354228265),(939,8302034751047790207121),(942,56630687506440),(943,12952436776),(945,89464532510094128935411720),(946,2039848),(947,1540367426364694550),(949,14362550358),(951,15385147560757058314260),(960,106115557081140),(965,54979876782104),(967,84121565429800),(971,2398346974700297912356),(991,138555176222816),(994,5172638438419049904430585555902612),(997,140199276494888),(1004,990910675546087557),(1006,15033171992),(1010,188023401275474),(1011,563003285842878534),(1015,18858385500),(1017,210015244755006),(1018,855781792648306775),(1020,391851652166107144),(1022,3383639),(1024,3416445),(1028,563017030409396301),(1032,1544748417559986184),(1035,138003475005588),(1036,1139540462862532756),(1037,16710942820),(1038,3383679),(1040,572025878327312444),(1043,188022327394329),(1045,140204712886460),(1046,77078171621444793071435817),(1047,4612235513111626752041),(1048,123709689569484),(1049,2892119),(1052,1071980420131061933),(1055,2398355985748044693540),(1056,123709957873817),(1057,2398315440155648008200),(1058,572025876515250217),(1059,11806479192864413949969),(1060,983009019209995691254937231378),(1062,136349710721076),(1064,871547570499917299768749309996),(1069,136354543149262),(1072,14027366532),(1075,1139529467074683028),(1077,105015844151461),(1082,1139534415280095436),(1083,17114325164),(1086,1441221704109383721),(1088,210015244476478),(1089,14161330326),(1094,12101528030948404568089),(1095,4612235516959917588540),(1101,3837359667078345834504),(1102,391842307055493139),(1104,123709554925715),(1107,56630687637529),(1108,210015244755009),(1109,4612122918174616764476),(1113,4685909894469454905366),(1114,4685909891720206098454),(1118,436899747228860441),(1119,436899747228958790),(1120,1711437685778513980),(1121,103366039478324),(1124,130857454665901),(1127,12483698833),(1128,4686036004053637832752),(1129,47833453633544),(1130,47833453764633),(1131,13135149190774271000612),(1134,468427693399597064),(1136,1261030437330010129),(1137,572024227247931452),(1142,16711680064),(1145,8620336073575426348758247408238658),(1150,572025878663102526),(1153,122414069709916001290829830),(1155,153934379556886),(1158,62870636653085369849487502),(1162,16779067539),(1163,12953321524),(1172,35892401450584303412425547350467223588),(1177,16711950551),(1178,140202833797292),(1181,1855564961770815496),(1183,1603336999258103813),(1184,2040033),(1185,2040039),(1187,117657945956485),(1188,12953296948),(1191,136353871487108),(1192,106115557081245),(1193,12953551008),(1194,14905446628855839596585),(1195,2040023),(1199,15089828501747556081668),(1203,436899197472710678),(1211,127006345150639),(1215,30527775260712291088408584),(1221,1148557008368713906),(1222,140204511650014),(1227,23623114769),(1228,572025878327337020),(1230,16040476847),(1234,572025876515356720),(1239,572025878663102524),(1245,17114579116),(1246,9298194926832661831741),(1248,14905541226988472623148),(1250,4686022469615054446621),(1258,1540335532004392999),(1265,193522435891229),(1267,1008928926910300366),(1270,12953534641),(1277,193520556679197),(1279,10921215642753537744913),(1282,572024230268117084),(1284,12101532530699875459097),(1290,108312969494662),(1293,13135149190224514719780),(1295,5838675975),(1296,32040297616812779986280454),(1301,17114833101),(1303,1139534415279980692),(1314,972875386315767943),(1323,995348849801969686),(1326,4612122918174616682518),(1329,120960977502356),(1339,175930383802428),(1354,1013431976714281105),(1355,140202833731774),(1362,14563328024),(1367,1116979029519540358),(1375,139102986592444),(1379,2695489),(1385,136355080093737),(1389,1860056472005304385),(1391,2039961),(1400,886453928013460644046087454726),(1408,563017030140698653),(1425,1860056472005304382),(1431,49183545467200383874201322732220628996),(1434,210015244230715),(1435,140204511649982),(1436,140204511576257),(1450,12953575596),(1455,15101075613),(1464,1148554259522642124),(1475,227056064061465),(1483,136342998949925),(1494,7748194942240954521428800699899948),(1504,572010483352510493),(1520,226505234128921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x123c13586290e69 0x22a44cc89a50df2 0x1742f040278656 0x72c10182b9152e) (w 0x1f845b889bb0502 0x40436b80c7004e 0xb9400987df0032 0x67c0ca87070e86)) (q (w 0x1e443eb879f028a 0x343de846b00aa 0xb2c31140138052 0x994135862905de) (w 0x1be43788487091e 0x22a44cc85a1134a 0x10e200cc2e70656 0x1f843e5821302ba))) (q (q (w 0x5240ca87430032 0x1b6c06881410fbe 0x10a4088829f0e0e 0x4c035807301d2) (w 0x1ef43eb879f08d6 0x1543c88029001a 0x10ec5b888408027 0x2aa00cc46b0342)) (q (w 0x8a4045890d001e 0x9e0c0859d0636 0x343de846b0051 0xd1456d866080ab) (w 0x1c1c172832b04da 0x1ec40d0819f0f22 0x1ef40098029000a 0x151c1f7405d801a)))) (q (q (q (w 0x16ec2028523013e 0x123c400864909d2 0x1bc437a8481090e 0x2d543f98821043a) (w 0x254c18a87150642 0x14541c180550f3e 0xdac3ef85a105e6 0x17400287b10026)) (q (w 0x343de87430fa2 0x2eb2034c7e10052 0x23043b18487091e 0x199440e88010c6e) (w 0x211c46886610cc6 0x1684034879104da 0x1e7c1b587df05e6 0x145400687bd0052))) (q (q (w 0x1d0c3f087d100ba 0x1a6383801300c6 0xdac3ef82f306d9 0x1d0c3f087d100ba) (w 0x1ef403480450f22 0xb8202ec029001a 0xec427487d9084e 0xa40d081450876)) (q (w 0x11a034c00d0f7a 0x24a431a86330202 0x145c2b9825f0af2 0xffc3e38543037e) (w 0x210421d885b09ae 0x254c00980050f62 0x343de80290342 0x1f7c179805500d2))))) (q (q (q (q (w 0x143d8800d06e2 0x11e009870700c6 0x211c33186a10f8d 0x4c38380470f22) (w 0xdc43ef82f300aa 0x11e00287b1001a 0x11c022836d0f21 0x1741b887df05e6)) (q (w 0x1ef400287b10fc2 0xa2022c743001a 0x6600687bd0032 0x198c23586490f8d) (w 0x343de8029069e 0x4c136851505ca 0x1d0c02280190f22 0x118c3248634808f))) (q (q (w 0x1d0c17287c700ab 0x1e44009826d00c6 0x232202ec0450032 0x103c2ab89bb15a6) (w 0x114009885b097a 0x343de87d1008e 0x10ec5b881ae808f 0x1a6383819f08d6)) (q (w 0x343de8029008e 0x7cc02e4047808a 0x343de846b0026 0x2e5c29d405d8052) (w 0x2634190824d0a1e 0x4c25e840f152e 0x343de804705ca 0x1d0c02280190f22)))) (q (q (q (w 0x6442d805c8033 0x114034800d0f7a 0x6600687bd0052 0x6541b586970fbd) (w 0x645af87910026 0x1f84014800d0f7a 0x22840338438808b 0x5841db802b0022)) (q (w 0x3c42f8846b032a 0x4430084c68023 0x64235875701e2 0x1ef420d80050052) (w 0x460228707001a 0xb9c00884811331 0x1e440ca836b0fbe 0x343de801916be))) (q (q (w 0xd12008c7e10052 0x145419083a3158e 0x16c43e885e10706 0x107420286cf077a) (w 0x13a2015c3d509ca 0xac5b8841508d6 0x4c3d8806304da 0x141b587df05ce)) (q (w 0x6540088b5f0f22 0xa400687bd0032 0x233c129869a8027 0x4ec00780b9050e) (w 0x1b3c0468027155e 0x1c1c20d84790cfe 0xdac5af83d50026 0x640088029032a)))))) (q (q (q (q (q (w 0x64251800d0f7a 0x17ba006c00d0f7a 0x4606e80650ede 0x1c72009c1bd00b1) (w 0x4cc3d9401995be 0xa627f84ce804f 0xae24484091135 0x1c0a022c7650019)) (q (w 0x1cdc1fb87a90062 0x9c3d687950022 0x4600680050f0e 0x1400889410f4d) (w 0xda008c045001a 0x1e543d684890906 0x1eac28a8065039e 0x9c02280111286))) (q (q (w 0x15c2018c005001a 0x1fbc48384cf09de 0x19400981cf0062 0x1eac3d687950a2a) (w 0x4417380451286 0xc6002800d004e 0xb9c234850d0f51 0x1e9c0228011004e)) (q (w 0xde002800d0062 0x9b4381841b0731 0x9c17384a300aa 0x250c3d5851508d2) (w 0x1cda013c005001a 0xdc3da80271086 0x443d481bf00ca 0x11400280310f4e)))) (q (q (q (w 0x207459a8a208023 0x8f430b804b0442 0x1940d689070432 0x42013ca1f037e) (w 0x9c00840318212 0x250c3e187cd008a 0x165c2878031001a 0x23540224027801a)) (q (w 0x9c00880378706 0x11e20c8008804f 0x4ac06f80d70071 0x1f0c16b850f037e) (w 0x1e3401885390b2e 0x3400889430faa 0x229c0228065004e 0x1e62018c011008a))) (q (q (w 0x145433785390bce 0x1e6c3c287a3111a 0x114008894306ca 0xc60188027001a) (w 0x255201cc81b0019 0xd3c2f986350dde 0x4c1dc8053165e 0xec3e982e70ce2)) (q (w 0x145c4bf889d0e7a 0x1f343ea8039037e 0x4400689430f36 0xc40228065004e) (w 0x4e0228011114e 0x1cf4251864906e9 0x143c3df897f05ce 0x165423480170f86))))) (q (q (q (q (w 0x3400889430f72 0x4c02280650062 0x762008c011006e 0x275401f4013927e) (w 0xb5c3a8864f0ffa 0xa4414e89ed06b6 0x1c4c08580190fea 0xc0400686830706)) (q (w 0x3456f80050022 0x12bc55f4017808a 0x3c43e982d710ce 0x6c236821507ca) (w 0x4400689430e3e 0x1d340df8a1a8037 0x1c2c16b86b10e3a 0x154c5e083e515b6))) (q (q (w 0x6c00280110602 0x6c56f800c8037 0x1ca200bc017008a 0x5c006801115be) (w 0x7b4005825c802f 0x136c35e82c10d66 0x8cc1c484a713ce 0x25442a285570ace)) (q (w 0x2ce419c85df0436 0x1fd42c5829d053e 0x642b481bf06c2 0x166408585970a72) (w 0x1418089430e26 0x3434185150992 0x3400b8adf0022 0x44341400b808a)))) (q (q (q (w 0x20cc0004019801a 0x22ac2c184890fca 0x639382e700c2 0x57c346848b11e5) (w 0xe0c224825512ce 0xfc35b80128037 0x193c329832304ce 0x1c343a8883f0f2e)) (q (w 0x6fc00280110602 0xbe4415401389d6 0x262c45f84270902 0x43400982910b06) (w 0x28ac38582010036 0x1734386803b0b56 0x1c8400283010706 0x1c74006894309da))) (q (q (w 0x1c3439080010022 0x1400883010706 0x2c006801715be 0x1c4a000c019008a) (w 0x2504006400595be 0x600880010fba 0x20c2005c1e10575 0x18442ee400d882a)) (q (w 0x12e40aa401193f6 0x1262009c0090a86 0x122428140178956 0x10ec25b80088033) (w 0x464304401b8532 0x40ea85c8804f 0xc7c2c8813e8063 0xde00080fb03aa))))))) (q (q (q (q (q (q (w 0xc201cc0011291 0x407d84af102e 0xee176836c8063 0xfe210848700a1) (w 0x9e00080f7004d 0x11624683831179 0xbac47181b91381 0x152432d83ab12be)) (q (w 0x5fc3f3802b0ff2 0x14541c180650a56 0x4064402b8b42 0x14600081048097) (w 0x4fa029c0010561 0x40c740558002 0x17600080fa80b3 0x3f2030c00101d9))) (q (q (w 0x40e440638002 0x1a6000830880cf 0x8da035c0011099 0x411f406d8002) (w 0x1c6000829680df 0xaca039c0010f01 0x415a40758002 0x1e6000891680ef)) (q (w 0xbfa03dc001056d 0x4182407d8002 0x20e000830c80ff 0x892042c0010625) (w 0x41b340878002 0x22e00083688113 0x15aa046c00107f9 0x4001408f8002)))) (q (q (q (w 0x246000845e8007 0x230a049c0010a09 0x41a840958002 0x2660008584812f) (w 0x16ca04dc0010b45 0x4304409d8002 0x2860008614813f 0x19f2053c001042d)) (q (w 0x40e040a98002 0x2b600082408157 0x1b12057c0010d85 0x402440b18002) (w 0x2ce000868a8093 0xc7205ac0010e1d 0x41d740b78002 0x2f600082768173))) (q (q (w 0xa82060c00105a1 0x407b40c38002 0x31e00086a8818b 0x4e2064c0010a49) (w 0x40e340cb8002 0x35e00081dc81a3 0x38a06cc001040d 0x414d40dd8002)) (q (w 0x386000857a81bf 0x1d7a071c001043d 0x408e40e58002 0x3a6000812281cf) (w 0x1e2a075c0010f1d 0x422340ed8002 0x3be49987248003 0x11e05d8413008d))))) (q (q (q (q (w 0x14a05dc3210125 0x1bf40f640f185ae 0x1c94065879081e7 0x3de065872481eb) (w 0x7ea064c4130191 0x7ea07cc0b1012a 0x14207dc06100c6 0x2ca07ec06301a2)) (q (w 0x3f44a781fb00c2 0x9c392800301ce 0x1ef43d885cd00ce 0x166068805880c3) (w 0x19c07380e901f1 0x7ec031805881a3 0xb40e840598162 0x1ef400180d08163))) (q (q (w 0x18406587250f62 0xafc0f280fa80c3 0x39e3b2806081a3 0x1c62030c95700c1) (w 0x1e9c073876b0006 0x31405c406180c2 0x39e39280eb022a 0x197416d828d001d)) (q (w 0x10dc1c1851103f6 0x484441846f011a 0x110407e809d0f8e 0x162007c0e300ce) (w 0x1660f081e500fe 0x22cc2028481001d 0x6a41908109116a 0x2743c881210582)))) (q (q (q (w 0x2bc2007c06100b2 0x47c31886c1005e 0xe0c28880110d1a 0x1a8c2378767011a) (w 0x13ac00781010952 0x1f1c3eb879f0242 0x110404e87430f22 0xa3405f400f80c2)) (q (w 0x47c3838043007a 0x1014237808d132e 0xafc35181a909a6 0x16400787d10296) (w 0x11043ef8067013a 0x3e03080e70242 0x10fc29a886104f9 0xb5c4d7848108de))) (q (q (w 0x174048805304ea 0x19c030844101fa 0x16843c88b010e86 0x1d940738121001e) (w 0x10fc29f80b0801f 0x462578031006e 0x50c20f810114ad 0x1fd2017c43f00ee)) (q (w 0x19c531804704ae 0x32400b403184f6 0x16c56987070062 0x38403f87c709ee) (w 0x4dc06d88b4802f 0x1f4404289770202 0x94010802f002e 0x1ec03f81d1005a)))))) (q (q (q (q (q (w 0x1ac03380e1016e 0x3c23e87910e4a 0x212433d401780c2 0x14b2010c6e50052) (w 0xa613382e90846 0xc619483250c85 0x8201bc5a91389 0x207430d86ab1102)) (q (w 0x1984332866707c6 0x35401b864310fa 0x121401480310052 0x42010c7d70f3e) (w 0x843a1805d08de 0x18409084410fbe 0x4600780170f22 0x298c05c813702dd))) (q (q (w 0xb40128481087e 0x144c0e889af000e 0x1d0c03380b700f6 0x1684392806b1602) (w 0x1e008800f0f22 0xb7417580190029 0x145c01581ef11ba 0x1f1c417884500ca)) (q (w 0x1842d0879f0fae 0x4400780070f22 0x4603d81d0800f 0x95c0d4801d0ae5) (w 0x29c05488cf133a 0x134c24084050136 0xc8459186a3099e 0x27437d80670fea)))) (q (q (q (w 0x2b7c38e871f00b6 0x250c007806108fa 0x229c3e94015800e 0x251c0e840179286) (w 0x1c400cc09f00f6 0x19c09084410b9a 0x238c16b806c803b 0x26c190859f03a2)) (q (w 0x10c421980930b26 0x742cc806301f6 0x5c4a184ed00ce 0x1c0078061002a) (w 0xba00ac00711da 0x291406f8a15016a 0x3140468067016e 0xc84167401788da))) (q (q (w 0x1c7438f80670fea 0x1c4a18061002e 0x295c0634017802a 0x1cbc0e88101083e) (w 0x19c038807b013e 0x1cf439f802a803b 0x862d08b010e66 0x6602e80190131)) (q (w 0x5c09080670042 0x3c03084410b9a 0x5e00a80071286 0x173423680c50039) (w 0x1cc40338018803b 0x1e3400e8713008a 0x11042e68015002e 0x1c4a1800f00c2))))) (q (q (q (q (w 0xc8408488b2800f 0x30405e848106b6 0x32c39287df00d2 0xf32007c061000e) (w 0x281412a82c505ea 0x259c52e880911fa 0x1d0c08485a1091a 0x1e7c3eb87c70072)) (q (w 0x184003800f01ee 0x19c08587f4801f 0x32c1a0868301da 0x3042198088802b) (w 0x663e48599002f 0x2c8c04581091275 0x1f4c3fa832106a6 0x1e400b806700ca))) (q (q (w 0x5e00c89430b32 0x1d9200cc0d31021 0x1c0078015002e 0x11439d401780c2) (w 0x15ca00ec7c30072 0x2d54202806d0462 0x8c2a2809706a6 0x19c28b852b0fea)) (q (w 0xd428c402180f2 0x23f450286a30496 0x1e6c39e848d13c6 0xe440488dd0042) (w 0x7428b80650b42 0x5c4a180150eca 0x1e0308007001e 0x27a007cadb00c1)))) (q (q (q (w 0x29da00ac06701a2 0x40409480d301e2 0x3c3308617002a 0x250c3dc87dd0b9a) (w 0x1ee44538067000e 0x1f743c487bd1286 0x1ef2007c00700c2 0x2e1c3ee4015800e)) (q (w 0x1f7200bc061000e 0x235c2b9401d8212 0x1c413c899d036a 0x7409380d3015e) (w 0x19b43588a09080a 0x1d9403280170c2e 0x13ac1c1851100ce 0x3c00a89430f72))) (q (q (w 0x1c3db80610fba 0x1c4a087c6800f 0x3bc2e68026801f 0x11a00ac0070602) (w 0x69439680a304f6 0x21d403f83db01f6 0x1c2425981b10d9a 0x5e22e83d3084a)) (q (w 0x5a00ec8ed0f21 0xd04264851f009a 0x7200bc0070242 0x147c00a8017019a) (w 0x1ec200ac0070992 0x132428f80150266 0x2b40034015800e 0x1d145d687d0802f)))))))) (q (q (q (q (q (q (w 0x109422e843901f6 0x121c29b8661103a 0x223c1a48481091e 0x1c19582ed0c0e) (w 0x4a00ec79f0b42 0x31c0b483570926 0x2342e8809500c6 0x1e4403c842508ba)) (q (w 0x19c00b8743003a 0x542da800f000e 0x1c06780071266 0x206406385348027) (w 0x31423584a1145e 0x5401d847c802b 0x1e4400381470e86 0x29200ac7250196))) (q (q (w 0x287c33086171206 0x42419586ed01aa 0x2a404e823b0e86 0x147c06684a10f22) (w 0x1e7c3eb80070992 0x14c02e8742802f 0x19c1b682d705da 0x5e0098015002e)) (q (w 0x5c00ec0e50f21 0x2f8419586ec802f 0x142010c7910212 0x20400f40118022) (w 0x1ff4222857f06fe 0x186430b86b3007e 0x1c1c02f88e111a6 0x1e43ef87430346)))) (q (q (q (w 0x42401080cd16be 0x5c009800f000e 0x250400a879f0fae 0x3cc07c4007800e) (w 0x19c4a180930576 0x7ec0438914801f 0x19c19e800a8027 0x4e07d80128017)) (q (w 0x21dc06e84bf00d9 0x79415f82bb007a 0x19c07e80910026 0x13dc27687e10016) (w 0x1f42005c0070682 0x1c00587e10002 0x63b2801d0eca 0x1c3948033016d))) (q (q (w 0x444a380b28017 0x4e000806700ba 0x34c07d80bb02c5 0x194036807105ae) (w 0x400380b70e52 0x3ec19a8092802b 0x1e4c036805100e6 0x1c0198067002a)) (q (w 0x1d3c0378742802b 0x1fd452e87d1091a 0x364080847d0602 0x20c3de87c710ee) (w 0x2b7c11680b305ae 0xd0406280b701c2 0x13c385401780ce 0x11f455280130706))))) (q (q (q (q (w 0x2ac38f859912ae 0x5c38d87251286 0x3fa00bc341002a 0x149c104885104c2) (w 0x17a433386af0376 0x187430f86210812 0x145c35d858111ba 0x1f5c3e3879f0fbe)) (q (w 0x76000800300ca 0xc0b188a71379 0x1f4069800100ca 0x250c009800f0642) (w 0x19c0908341003a 0xe00080030882 0x1e9a00ec0ab0081 0x250c3dc89570eba))) (q (q (w 0x7403280030f7a 0xe00a80170002 0x1455283370fe9 0x3b407a86830b32) (w 0x1600a80670006 0x12404780fb0f89 0x5e212803900ea 0x7400b89570f21)) (q (w 0x124046811e802f 0x5c3c8846f00ea 0x4e01c8012803f 0xe0c03e8019104d) (w 0x194033878d001e 0x42007c0011286 0x1d4024894701f6 0x19c0848121001e)))) (q (q (q (w 0x1b6400f80130002 0x14090801d002e 0xe00380150006 0x35c4dd84d90035) (w 0x30c235807b001a 0x25043928067018a 0x20e2002c0030016 0x1574416400784be)) (q (w 0x1b340d2885b050e 0x2b449a845d02ca 0x15a005c0011282 0x1c5a007c0011282) (w 0x75c0f481f9000e 0x242c385890ca2 0x15440338a97166e 0x1c1a003c001077a))) (q (q (w 0x12c54a805513fe 0x1f1c28b805d0946 0x3ec02a40138002 0x241188235071e) (w 0xd1412f88390ae6 0x161c009874305da 0x147c4a08067131a 0x342a884c90142)) (q (w 0xb340364009877a 0x245b8883910d6 0x1c190833b10ee 0x187c3fe85e90cce) (w 0x42435d86170c3a 0x2c3d8800f0aa2 0x4844a087c70a2e 0x541a0800500ca)))))) (q (w 0x42003c0010006 0x23c07d84bb128e 0x25043c880750092 0x5400080670242) (w 0x18005000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h36 h44 h47 h58 h59 h64 h81 h91 h92 h106 h114 h120 h122 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1028,(R u101 Z1999 101),Z3341⟩,⟨Z262,(R u120 Z1221 120),Z2329,Z3670⟩,⟨Z512,Z1533,Z2627,Z3905⟩,⟨Z723,(R u36 Z1771 36),(R u57 Z2927 57),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1078 21),(R u57 Z2076 57),Z3439⟩,⟨(R Z323 u5 5),Z1288,(R u106 Z2367 106),Z3756⟩,⟨Z565,Z1553,(R (R Z2697 u100 100) u114 114),Z3934⟩,⟨Z822,(R (R u36 Z1842 36) u44 44),(R u57 Z3106 57),(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1132 21),Z2170,Z3519⟩,⟨Z405,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2425,Z3789⟩,⟨(R Z614 u92 92),Z1606,(R u120 Z2795 120),Z3956⟩,⟨Z899,Z1905,Z3204,Z4140⟩⟩,⟨⟨(R u36 Z159 36),Z1187,(R u106 Z2253 106),Z3614⟩,⟨Z476,Z1510,Z2483,Z3873⟩,⟨Z671,(R (R Z1657 u92 92) u128 128),Z2858,Z4019⟩,⟨(R u91 Z967 91),Z1958,(R (R Z3260 u123 123) u128 128),(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1040 u92 92),(R u36 Z2022 36),Z3390⟩,⟨Z286,Z1225,Z2343,Z3718⟩,⟨(R u15 Z519 15),Z1539,(R Z2644 u123 123),Z3917⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1782,(R u121 Z2940 121),Z4070⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1104 85),(R u121 (R u106 Z2100 106) 121),Z3467⟩,⟨(R Z349 u69 69),(R Z1313 u58 58),Z2371,Z3761⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1562,(R u37 (R u21 Z2720 21) 37),Z3939⟩,⟨(R Z826 u79 79),(R u37 Z1879 37),(R u57 Z3118 57),(R Z4125 u114 114)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1143 21),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3525⟩,⟨(R u65 Z434 65),(R u21 Z1461 21),Z2435,Z3817⟩,⟨Z618,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2824,Z3983⟩,⟨Z920,(R u37 Z1911 37),(R Z3209 u122 122),(R Z4146 u114 114)⟩⟩,⟨⟨Z173,Z1194,(R u106 Z2261 106),Z3619⟩,⟨(R u106 Z489 106),Z1514,(R Z2487 u128 128),Z3878⟩,⟨Z688,(R u37 (R u1 Z1677 1) 37),(R u120 Z2892 120),Z4025⟩,⟨(R u91 Z980 91),(R u37 Z1970 37),Z3318,(R u91 Z980 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1060 85),Z2046,Z3417⟩,⟨Z290,Z1235,(R Z2354 u42 42),Z3724⟩,⟨(R u91 Z541 91),Z1543,(R u36 Z2650 36),Z3923⟩,⟨Z814,Z1811,(R u121 Z2944 121),(R Z4076 u60 60)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1109 85),(R u106 Z2147 106),Z3505⟩,⟨(R Z375 u16 16),(R (R Z1337 u92 92) u122 122),Z2375,Z3775⟩,⟨Z592,(R u91 Z1580 91),(R u101 (R u85 Z2746 85) 101),Z3946⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),(R u121 Z3143 121),(R Z4130 u60 60)⟩⟩,⟨⟨Z141,(R u85 Z1166 85),Z2214,Z3564⟩,⟨Z455,(R u85 Z1481 85),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3824⟩,⟨Z650,Z1634,(R u120 Z2837 120),Z3999⟩,⟨(R (R Z932 u81 81) u114 114),(R u101 Z1933 101),(R (R (R Z3234 u47 47) u59 59) u64 64),(R Z4151 u60 60)⟩⟩,⟨⟨Z181,(R Z1206 u56 56),Z2276,Z3654⟩,⟨(R u106 Z498 106),Z1518,(R Z2563 u58 58),Z3882⟩,⟨Z701,(R u101 (R u65 Z1704 65) 101),(R u120 Z2908 120),Z4029⟩,⟨Z1001,(R u101 Z1985 101),Z3323,Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1068 85),(R u120 Z2053 120),Z3433⟩,⟨(R Z298 u69 69),(R u121 Z1268 121),(R u106 Z2361 106),Z3742⟩,⟨(R u91 Z548 91),Z1547,(R u120 Z2678 120),Z3930⟩,⟨Z818,(R u36 Z1822 36),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z4087 u114 114)⟩⟩,⟨⟨(R u1 Z104 1),Z1128,(R (R u106 Z2166 106) u122 122),Z3512⟩,⟨Z401,(R u91 Z1384 91),Z2413,Z3783⟩,⟨Z604,Z1588,(R Z2776 u56 56),Z3952⟩,⟨Z895,(R u101 Z1896 101),(R (R Z3179 u58 58) u64 64),Z4134⟩⟩,⟨⟨Z155,(R u85 Z1170 85),(R Z2221 u123 123),Z3589⟩,⟨Z465,Z1501,Z2465,Z3854⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1653 u92 92),(R u120 Z2841 120),(R Z4011 u60 60)⟩,⟨Z943,(R u101 Z1937 101),Z3253,(R Z4157 u60 60)⟩⟩,⟨⟨(R Z191 u100 100),(R u120 Z1217 120),(R u101 Z2311 101),Z3663⟩,⟨(R u106 Z503 106),Z1527,(R Z2615 u59 59),Z3886⟩,⟨Z719,(R u106 Z1756 106),(R u57 Z2923 57),Z4040⟩,⟨(R Z1014 u28 28),(R u101 Z1995 101),Z3331,(R Z1014 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1036 u92 92),(R u101 Z2000 101),Z3375⟩,⟨(R Z272 u5 5),Z1222,Z2332,Z3672⟩,⟨(R u15 Z513 15),Z1536,Z2630,Z3908⟩,⟨(R u15 Z735 15),(R u36 Z1773 36),(R u57 Z2928 57),Z4049⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1080 21),(R u57 Z2080 57),Z3456⟩,⟨Z332,(R (R Z1310 u28 28) u58 58),(R u106 Z2368 106),Z3758⟩,⟨Z567,(R u15 Z1556 15),(R u37 (R u21 Z2710 21) 37),Z3935⟩,⟨Z823,(R (R u36 Z1843 36) u44 44),(R u57 Z3111 57),Z4101⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1133 21),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3521⟩,⟨Z406,(R (R u91 Z1393 91) u123 123),(R Z2430 u79 79),Z3792⟩,⟨(R Z615 u92 92),Z1608,(R Z2804 u114 114),(R Z3958 u60 60)⟩,⟨Z901,(R u37 Z1907 37),(R (R Z3205 u122 122) u128 128),(R Z4141 u114 114)⟩⟩,⟨⟨(R u36 Z160 36),Z1188,Z2255,Z3615⟩,⟨(R Z481 u42 42),Z1511,(R Z2484 u128 128),Z3874⟩,⟨Z677,(R (R Z1658 u92 92) u128 128),(R u120 Z2886 120),Z4020⟩,⟨Z968,(R u37 Z1959 37),(R (R Z3262 u123 123) u128 128),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1041 u92 92),(R u36 Z2024 36),Z3395⟩,⟨Z287,(R u120 Z1226 120),Z2344,Z3719⟩,⟨Z521,Z1540,(R Z2645 u123 123),Z3918⟩,⟨(R (R (R u15 Z747 15) u16 16) u47 47),Z1785,(R u121 Z2941 121),(R Z4071 u114 114)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1106 85),(R u121 Z2102 121),Z3496⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1314 u28 28) u58 58),(R u106 Z2372 106),Z3762⟩,⟨(R (R Z589 u28 28) u44 44),(R u15 Z1563 15),(R u101 (R u85 Z2736 85) 101),Z3941⟩,⟨(R Z827 u79 79),(R u37 (R Z1888 u5 5) 37),(R u121 Z3132 121),Z4126⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1144 21),Z2197,Z3545⟩,⟨(R u65 Z437 65),Z1470,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3820⟩,⟨(R u15 Z619 15),(R (R Z1630 u16 16) u64 64),Z2826,Z3987⟩,⟨Z921,(R u37 Z1915 37),(R (R Z3210 u122 122) u128 128),(R Z4147 u114 114)⟩⟩,⟨⟨Z175,Z1196,(R u106 Z2262 106),Z3620⟩,⟨(R u106 Z492 106),Z1515,(R u57 Z2490 57),Z3879⟩,⟨(R Z694 u16 16),(R u101 (R u65 Z1692 65) 101),(R u120 Z2897 120),(R Z4026 u114 114)⟩,⟨(R u91 Z982 91),(R u37 Z1971 37),Z3319,(R u91 Z982 91)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1062 85),(R u120 Z2047 120),Z3418⟩,⟨Z293,(R u57 Z1242 57),(R u106 Z2356 106),Z3733⟩,⟨Z542,Z1544,Z2651,Z3925⟩,⟨Z815,(R Z1813 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4078⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1110 85),(R u106 Z2156 106),Z3508⟩,⟨(R Z378 u16 16),(R (R Z1338 u92 92) u122 122),Z2379,Z3776⟩,⟨Z595,Z1583,Z2753,Z3947⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1892 101),(R u121 Z3144 121),Z4131⟩⟩,⟨⟨Z149,(R u85 Z1167 85),(R Z2217 u123 123),Z3568⟩,⟨Z459,(R u85 Z1493 85),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3825⟩,⟨Z651,Z1635,(R u120 Z2838 120),(R Z4001 u114 114)⟩,⟨(R (R Z933 u81 81) u114 114),(R u101 Z1934 101),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4152⟩⟩,⟨⟨Z184,Z1213,(R u37 Z2285 37),Z3656⟩,⟨Z499,Z1519,(R Z2565 u58 58),Z3883⟩,⟨Z709,Z1712,(R (R u120 Z2909 120) u128 128),(R Z4031 u60 60)⟩,⟨(R Z1011 u28 28),(R u101 Z1986 101),Z3325,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨Z61,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 Z2057 120),Z3434⟩,⟨(R u15 Z305 15),(R u121 Z1271 121),(R u106 Z2362 106),Z3746⟩,⟨(R u91 Z554 91),Z1548,(R u120 Z2680 120),Z3931⟩,⟨Z819,(R u36 Z1824 36),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4089⟩⟩,⟨⟨(R u65 Z115 65),Z1129,(R (R u106 Z2167 106) u122 122),Z3514⟩,⟨Z402,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2414,Z3784⟩,⟨Z606,(R u91 Z1592 91),(R Z2777 u56 56),(R Z3953 u114 114)⟩,⟨Z896,(R u101 Z1898 101),(R (R Z3180 u58 58) u64 64),Z4136⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1171 85),(R Z2222 u123 123),Z3591⟩,⟨Z470,Z1503,Z2468,Z3861⟩,⟨(R (R Z666 u69 69) u79 79),(R (R Z1654 u92 92) u128 128),(R u120 Z2842 120),Z4013⟩,⟨Z946,(R u101 Z1938 101),Z3257,Z4159⟩⟩,⟨⟨Z247,(R u120 Z1218 120),(R u101 Z2317 101),Z3665⟩,⟨(R u106 Z504 106),Z1529,(R Z2616 u59 59),Z3895⟩,⟨Z720,(R (R Z1761 u100 100) u114 114),(R u57 Z2924 57),Z4041⟩,⟨(R Z1015 u28 28),(R u101 Z1996 101),Z3334,(R Z1015 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1037 u92 92),Z2011,Z3384⟩,⟨Z284,(R u120 Z1223 120),Z2333,Z3684⟩,⟨Z516,Z1537,(R Z2641 u123 123),Z3913⟩,⟨(R u15 Z736 15),(R u36 Z1774 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4065⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1085 21),(R u121 (R u106 Z2093 106) 121),Z3458⟩,⟨Z336,(R (R Z1311 u28 28) u58 58),Z2369,Z3759⟩,⟨(R (R Z586 u16 16) u28 28),Z1557,(R u37 (R u21 Z2716 21) 37),(R Z3937 u60 60)⟩,⟨(R Z824 u79 79),(R (R u36 Z1844 36) u44 44),(R u57 Z3112 57),Z4102⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1140 21),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3522⟩,⟨(R u1 Z408 1),(R u21 Z1449 21),(R Z2432 u79 79),Z3810⟩,⟨(R Z616 u92 92),(R (R Z1627 u16 16) u28 28),Z2806,Z3960⟩,⟨Z903,(R u37 Z1908 37),(R (R Z3206 u122 122) u128 128),(R Z4143 u114 114)⟩⟩,⟨⟨(R u36 Z161 36),Z1190,Z2256,Z3616⟩,⟨(R Z484 u42 42),Z1512,(R Z2485 u128 128),Z3875⟩,⟨Z678,(R u37 (R u1 Z1666 1) 37),(R u120 Z2889 120),Z4021⟩,⟨(R u91 Z970 91),(R u37 Z1961 37),(R Z3263 u123 123),(R u91 Z970 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1046 21),(R u36 Z2029 36),Z3399⟩,⟨Z288,(R u120 Z1227 120),Z2345,Z3721⟩,⟨(R u15 Z525 15),Z1541,(R Z2646 u123 123),Z3920⟩,⟨(R (R (R u15 Z748 15) u16 16) u47 47),Z1808,(R u121 Z2942 121),Z4072⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1107 85),(R u121 Z2106 121),Z3500⟩,⟨Z353,Z1331,(R u106 Z2373 106),Z3763⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u15 Z1569 15),(R u101 (R u85 Z2742 85) 101),Z3943⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),(R u121 Z3137 121),Z4127⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1156 85),Z2201,Z3546⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),(R (R (R Z2457 u16 16) u44 44) u47 47),Z3821⟩,⟨(R u15 Z621 15),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2829 u56 56),Z3990⟩,⟨Z923,Z1931,Z3211,Z4148⟩⟩,⟨⟨Z178,Z1199,(R u106 Z2265 106),Z3652⟩,⟨(R u106 Z495 106),Z1516,(R (R Z2537 u81 81) u114 114),Z3880⟩,⟨(R Z697 u16 16),(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2906 120) u128 128),Z4027⟩,⟨(R Z985 u81 81),(R u37 Z1974 37),Z3321,(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1064 85),(R u120 Z2051 120),Z3420⟩,⟨(R Z295 u69 69),(R u57 Z1245 57),Z2358,Z3735⟩,⟨(R u91 Z546 91),Z1545,(R u36 Z2657 36),Z3926⟩,⟨Z816,(R Z1814 u100 100),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4083⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1111 85),(R u106 Z2158 106),Z3509⟩,⟨Z397,(R Z1339 u122 122),Z2409,Z3778⟩,⟨Z596,(R u91 Z1584 91),Z2770,Z3948⟩,⟨Z883,(R u101 Z1894 101),Z3158,Z4132⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1168 85),(R Z2219 u123 123),Z3569⟩,⟨Z460,Z1496,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3830⟩,⟨Z654,Z1640,(R u120 Z2839 120),Z4003⟩,⟨(R (R Z934 u81 81) u114 114),(R u101 Z1935 101),(R (R Z3237 u47 47) u59 59),Z4153⟩⟩,⟨⟨(R Z189 u100 100),(R u120 Z1215 120),(R Z2299 u47 47),Z3660⟩,⟨(R u106 Z500 106),Z1520,(R Z2567 u58 58),Z3884⟩,⟨Z710,(R u36 Z1724 36),(R (R u120 Z2910 120) u128 128),Z4032⟩,⟨Z1012,(R u101 Z1987 101),Z3327,Z1012⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1076,(R Z2059 u100 100),Z3436⟩,⟨(R u15 Z308 15),(R u121 (R u91 Z1274 91) 121),Z2365,Z3747⟩,⟨(R u91 Z558 91),Z1550,Z2682,(R Z3932 u114 114)⟩,⟨Z820,(R u36 Z1837 36),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4090⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1130 21),(R (R u106 Z2168 106) u122 122),Z3515⟩,⟨Z403,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2416,Z3786⟩,⟨(R Z612 u92 92),(R u91 Z1597 91),(R u120 Z2793 120),Z3954⟩,⟨Z897,(R u101 Z1901 101),(R (R Z3181 u58 58) u64 64),(R Z4138 u60 60)⟩⟩,⟨⟨(R u36 Z157 36),Z1180,(R u106 Z2250 106),Z3602⟩,⟨Z471,Z1504,Z2470,Z3866⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1655 u92 92) u128 128),Z2849,Z4015⟩,⟨(R Z957 u27 27),(R u101 Z1939 101),(R (R Z3258 u123 123) u128 128),Z4161⟩⟩,⟨⟨Z258,Z1219,(R u101 Z2322 101),Z3666⟩,⟨(R u106 Z505 106),Z1530,(R Z2618 u59 59),Z3898⟩,⟨Z721,Z1765,(R u57 Z2925 57),Z4043⟩,⟨Z1019,(R u101 Z1997 101),Z3337,Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1039 u92 92),(R u36 Z2016 36),Z3388⟩,⟨Z285,(R u120 Z1224 120),Z2339,Z3716⟩,⟨(R u15 Z517 15),Z1538,(R Z2642 u123 123),(R Z3915 u60 60)⟩,⟨(R u15 Z741 15),(R u36 Z1775 36),(R u121 Z2939 121),Z4069⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1103 85),(R u121 (R u106 Z2096 106) 121),Z3460⟩,⟨(R (R Z348 u69 69) u79 79),(R (R Z1312 u28 28) u58 58),Z2370,Z3760⟩,⟨(R (R Z587 u16 16) u44 44),(R u15 Z1561 15),(R u37 (R u21 Z2719 21) 37),Z3938⟩,⟨(R Z825 u79 79),(R u37 Z1873 37),(R u57 Z3117 57),Z4124⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3524⟩,⟨(R u1 Z411 1),(R u21 Z1455 21),(R Z2434 u79 79),Z3816⟩,⟨(R Z617 u92 92),(R (R Z1628 u28 28) u64 64),Z2823,Z3981⟩,⟨Z906,(R u37 Z1910 37),(R (R Z3207 u122 122) u128 128),(R (R Z4145 u60 60) u114 114)⟩⟩,⟨⟨Z172,Z1193,Z2259,Z3618⟩,⟨Z486,Z1513,(R Z2486 u128 128),Z3876⟩,⟨Z681,(R u37 (R u1 Z1672 1) 37),(R u120 Z2891 120),Z4024⟩,⟨(R u91 Z971 91),(R u37 Z1962 37),Z3317,(R u91 Z971 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 (R Z1059 u5 5) 21),(R u120 Z2045 120),Z3412⟩,⟨Z289,(R u120 Z1228 120),Z2349,Z3722⟩,⟨(R u15 Z530 15),Z1542,Z2647,Z3922⟩,⟨(R (R (R u15 Z749 15) u16 16) u47 47),Z1810,(R u121 Z2943 121),Z4074⟩⟩,⟨⟨Z88,(R u85 Z1108 85),(R u121 Z2109 121),Z3501⟩,⟨Z369,(R (R Z1336 u92 92) u122 122),(R u106 Z2374 106),Z3764⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u15 Z1573 15),(R u101 (R u85 Z2745 85) 101),Z3944⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),(R u121 Z3138 121),Z4128⟩⟩,⟨⟨Z139,(R u85 Z1157 85),Z2203,Z3563⟩,⟨(R u65 Z449 65),(R u85 Z1478 85),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3823⟩,⟨(R u15 Z622 15),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2830 u56 56),Z3997⟩,⟨(R (R Z931 u81 81) u114 114),(R u101 Z1932 101),(R (R (R Z3232 u47 47) u59 59) u64 64),Z4149⟩⟩,⟨⟨Z179,(R Z1205 u56 56),(R Z2274 u100 100),Z3653⟩,⟨Z496,Z1517,(R Z2562 u58 58),Z3881⟩,⟨Z698,(R u101 (R u65 Z1703 65) 101),(R (R u120 Z2907 120) u128 128),Z4028⟩,⟨Z989,(R Z1983 u47 47),Z3322,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1066 85),Z2052,Z3432⟩,⟨(R Z296 u69 69),(R u121 (R u91 Z1265 91) 121),Z2359,Z3739⟩,⟨Z547,Z1546,(R u36 Z2663 36),Z3927⟩,⟨Z817,(R u36 Z1819 36),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4084⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1112 85),(R (R u106 Z2164 106) u122 122),Z3510⟩,⟨Z400,(R (R Z1340 u92 92) u122 122),Z2411,Z3780⟩,⟨Z598,(R u91 Z1586 91),Z2771,Z3951⟩,⟨Z894,(R u101 Z1895 101),Z3178,(R Z4133 u114 114)⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1169 85),(R Z2220 u123 123),Z3570⟩,⟨Z462,Z1500,Z2463,Z3835⟩,⟨Z663,Z1646,(R u120 Z2840 120),Z4006⟩,⟨Z936,(R u101 Z1936 101),Z3251,(R Z4156 u60 60)⟩⟩,⟨⟨(R Z190 u100 100),Z1216,(R u101 Z2304 101),Z3661⟩,⟨(R u106 Z501 106),Z1525,Z2594,Z3885⟩,⟨Z712,(R u36 Z1728 36),(R (R u120 Z2911 120) u128 128),Z4033⟩,⟨(R Z1013 u28 28),(R u101 Z1988 101),Z3328,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1077 21),Z2064,Z3437⟩,⟨(R u15 Z309 15),(R u121 (R u91 Z1277 91) 121),(R u106 Z2366 106),Z3749⟩,⟨(R Z560 u79 79),Z1551,(R u120 Z2691 120),Z3933⟩,⟨Z821,(R (R u36 Z1840 36) u44 44),Z3105,(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1131 21),(R (R u106 Z2169 106) u122 122),Z3517⟩,⟨Z404,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2420,Z3787⟩,⟨Z613,(R Z1603 u79 79),(R u120 Z2794 120),Z3955⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),(R (R Z3184 u58 58) u64 64),Z4139⟩⟩,⟨⟨Z158,Z1182,(R u106 Z2252 106),Z3613⟩,⟨Z473,Z1507,(R Z2482 u128 128),Z3868⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1656 u128 128),Z2850,Z4017⟩,⟨(R Z962 u27 27),Z1957,(R (R Z3259 u123 123) u128 128),(R Z4165 u60 60)⟩⟩,⟨⟨Z259,Z1220,Z2325,Z3668⟩,⟨Z506,Z1532,Z2624,Z3900⟩,⟨Z722,(R u36 Z1770 36),(R u57 Z2926 57),Z4045⟩,⟨Z1022,(R u101 Z1998 101),Z3339,Z1022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
