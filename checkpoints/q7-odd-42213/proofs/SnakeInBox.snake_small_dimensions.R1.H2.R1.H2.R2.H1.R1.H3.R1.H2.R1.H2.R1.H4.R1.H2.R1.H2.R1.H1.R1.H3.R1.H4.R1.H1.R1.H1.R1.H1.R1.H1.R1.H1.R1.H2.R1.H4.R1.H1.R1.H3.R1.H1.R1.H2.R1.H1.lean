import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2751668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1277987) (lf 57349) (lf 57349)) (lf 88859811084653856798556166) (lf 117111747289221) (lf 8121032745)) (node (node (lf 95118293049477) (lf 136351656640566) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 7449862223) (lf 129757943038128)) (node (lf 1237015) (lf 32988906012692) (lf 8191327264458147414166) (lf 1148553160883421374)) (node (lf 999887088542466190) (lf 12684992669) (lf 53332555735073) (lf 3162431))) (node (node (node (lf 4630585349) (lf 12080021539) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 127008023109831) (lf 1007723)) (node (node (lf 2951695242168969052168) (lf 14362894422) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 16040452239) (lf 5436448785) (lf 1859763)) (node (lf 14429642899) (lf 34088551858198) (lf 1794139) (lf 3326221)) (node (lf 1843361) (lf 12953575607) (lf 1053968771944571074) (lf 3178845))) (node (node (node (lf 1543577607) (lf 11274838056) (lf 1543577607) (lf 1543577607)) (lf 1044931881915941000) (lf 647245) (lf 15906676909)) (node (node (lf 5570224147) (lf 125358553464916) (lf 5570224147) (lf 5570224147)) (lf 12953460911) (lf 6107619411) (lf 16712122584)) (node (lf 118757994446984) (lf 4501284810151336230938) (lf 1826911) (lf 3178785)) (node (lf 55528357437477) (lf 35738356162593) (lf 1044961022799544484) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 123157382692916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234853) (lf 6241787981) (lf 140203773452463)) (node (node (lf 12147925139) (lf 15772418144) (lf 12147925139) (lf 12147925139)) (lf 3959873587) (lf 50583239688212) (lf 2048188)) (node (lf 103914386186381) (lf 1423172670715232300) (lf 15101321431) (lf 3162411)) (node (lf 125906229436549) (lf 680003) (lf 9076870068535266394310) (lf 9663963152)))) (node (node (node (node (lf 548871) (lf 12886179904) (lf 548871) (lf 548871)) (lf 127005338443943) (lf 1026932878448541828) (lf 128108608659625)) (node (node (lf 1216014783430647814) (lf 116561118134336) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4228243471) (lf 14027448463) (lf 811091)) (node (lf 1252047976952643590) (lf 103915996881045) (lf 9076798001593970114710) (lf 3195139)) (node (lf 999903581216882830) (lf 69823350956091) (lf 53332488618016) (lf 3211591))) (node (node (node (lf 4630814725) (lf 1597475) (lf 4630814725) (lf 4630814725)) (lf 468396903785332744) (lf 963883583311200390) (lf 2056427)) (node (node (lf 114910844559501) (lf 15302418532) (lf 114910844559501) (lf 114910844559501)) (lf 26941189333009) (lf 15101206735) (lf 16712130791)) (node (lf 14429905047) (lf 1107989974220161190) (lf 6241869851) (lf 3227925)) (node (lf 10805813393) (lf 17114341567) (lf 57731139018789) (lf 3293533))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 876603) (lf 745539) (lf 69826438291503)) (node (node (lf 14161191059) (lf 136353669906516) (lf 14161191059) (lf 14161191059)) (lf 11879686313) (lf 14295916691) (lf 8523833435)) (node (lf 155037179789339) (lf 16845873339) (lf 69825498701911) (lf 3326241)) (node (lf 55528894341157) (lf 292768064666468384) (lf 57731273252903) (lf 3244399))) (node (node (node (lf 2751602697) (lf 15772057652) (lf 2751602697) (lf 2751602697)) (lf 12685025453) (lf 6241755149) (lf 16040960233)) (node (node (lf 117110136283283) (lf 15301697636) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 972894631594852500) (lf 69827243663455)) (node (lf 846764701413228692) (lf 103916399665309) (lf 140202699612375) (lf 3309867)) (node (lf 1026919682631049348) (lf 1728707) (lf 9076870068535266164902) (lf 105562780467216)))) (node (node (node (node (lf 1597573) (lf 14362574934) (lf 1597573) (lf 1597573)) (lf 100617059360903) (lf 6912860231) (lf 16712016101)) (node (node (lf 13892722831) (lf 126456722931776) (lf 13892722831) (lf 13892722831)) (lf 12819243183) (lf 16040845519) (lf 2056439)) (node (lf 14429642899) (lf 846776247694688404) (lf 136904298930391) (lf 3260675)) (node (lf 158336117121040) (lf 69823216705591) (lf 123709958062240) (lf 3162443))) (node (node (node (lf 13221568645) (lf 15301640227) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 4765294601) (lf 1639370194860736556)) (node (node (lf 7674638256168252850312) (lf 1925187) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605713) (lf 123709085556881) (lf 17114783959)) (node (lf 14563860629) (lf 9076653868811560468630) (lf 14967070875) (lf 3227927)) (node (lf 15100813457) (lf 12819292335) (lf 486444291670442020) (lf 3318163))) (node (node (node (lf 10134560903) (lf 136350717116456) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 1679555) (lf 13503584176538449985582)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 12953460905) (lf 8043744303020015894674) (lf 2089211)) (node (lf 120407060603027) (lf 16845856923) (lf 12913153249393756520526) (lf 3309861)) (node (lf 88255274414894044026257412) (lf 106115624304816) (lf 495453140528414790) (lf 3342703))) (node (node (node (lf 9731907717) (lf 12214362166) (lf 9731907717) (lf 9731907717)) (lf 15906218149) (lf 13758931085) (lf 15906709713)) (node (node (lf 12147925125) (lf 15435915366) (lf 12147925125) (lf 12147925125)) (lf 12550824083) (lf 52232641470487) (lf 69827176546366)) (node (lf 14966595739) (lf 106115557138589) (lf 14967038159) (lf 3309873)) (node (lf 56628003282983) (lf 6778626117) (lf 7047274597) (lf 117657408552976)))) (node (node (node (node (lf 106662426886276) (lf 1278059) (lf 106662426886276) (lf 106662426886276)) (lf 819750800968704134) (lf 6912794631) (lf 1117020816129425576)) (node (node (lf 927837190414786694) (lf 139650862661696) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 6510223439) (lf 2056419)) (node (lf 12282159239) (lf 34638307680279) (lf 15101272277) (lf 3350935)) (node (lf 12953329821) (lf 106115691405495) (lf 1859683) (lf 3293515))) (node (node (node (lf 13221666949) (lf 17046683683) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957412) (lf 43985163288584) (lf 1941709)) (node (node (lf 3422724115) (lf 17046683715) (lf 3422724115) (lf 3422724115)) (lf 106114751783081) (lf 1728595) (lf 16577650871)) (node (lf 87970997764232) (lf 8254890043) (lf 53332555817045) (lf 3162395)) (node (lf 417827) (lf 9371810785588751548590) (lf 128108474179749) (lf 3309923))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (lf 3288703013) (lf 1794243) (lf 17114718415)) (node (node (lf 46732801122309) (lf 139652339056726) (lf 46732801122309) (lf 46732801122309)) (lf 1466419) (lf 51132995510293) (lf 17114816699)) (node (lf 14698373275) (lf 35738221977645) (lf 140202833862875) (lf 3227943)) (node (lf 125906229469349) (lf 106115489988768) (lf 495452590436827174) (lf 3277179))) (node (node (node (lf 1207006484530044932) (lf 123157516910646) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 8707709976289488437388) (lf 6376005711) (lf 130857723297968)) (node (node (lf 117108525670533) (lf 16644923512) (lf 117108525670533) (lf 117108525670533)) (lf 33538661834773) (lf 47834259308566) (lf 1148555360443678942)) (node (lf 12819062927) (lf 12953559197) (lf 1843297) (lf 3244349)) (node (lf 30239724199943) (lf 55531042086981) (lf 7047274537) (lf 9664552976))))) (node (node (node (node (node (lf 155653) (lf 11275567144) (lf 155653) (lf 155653)) (lf 88859811120685952352403462) (lf 125907840311429) (lf 13282196222757368004648)) (node (node (lf 112710479093893) (lf 139650191573046) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 14027448519) (lf 1007715)) (node (lf 47832446984211) (lf 29140413874196) (lf 9076798002144061571222) (lf 9408965512754617893054)) (node (lf 999903581619568790) (lf 7084401006900703232156) (lf 53332622934096) (lf 3326271))) (node (node (node (lf 4630618117) (lf 12214255651) (lf 4630618117) (lf 4630618117)) (lf 22542605918217) (lf 118211393151111) (lf 1941739)) (node (node (lf 114910844559503) (lf 15033172035) (lf 114910844559503) (lf 114910844559503)) (lf 8781505959783715618958) (lf 53331750395921) (lf 1728691)) (node (lf 118209782145171) (lf 30239925518358) (lf 6376104027) (lf 3211535)) (node (lf 12953329809) (lf 140200686117047) (lf 1876069) (lf 3195229))) (node (node (node (lf 2617319431) (lf 13087604776) (lf 2617319431) (lf 2617319431)) (lf 385069) (lf 745549) (lf 15906480301)) (node (node (lf 3025491222364862709779) (lf 126458065109076) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702673) (lf 5839151123) (lf 136905708339416)) (node (lf 118757994430600) (lf 12819341499) (lf 53332690034775) (lf 3211553)) (node (lf 29139809902597) (lf 35738221944865) (lf 1062975421309026468) (lf 3309933))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 7315529805) (lf 131407143362735)) (node (node (lf 14295408787) (lf 136354475212896) (lf 14295408787) (lf 14295408787)) (lf 3691405331) (lf 117112149942421) (lf 16779149500)) (node (lf 103914386137229) (lf 106115557187765) (lf 140202833862863) (lf 3195179)) (node (lf 810742502202318980) (lf 811075) (lf 9076870068535266394278) (lf 92368640737296)))) (node (node (node (node (lf 548883) (lf 1278019) (lf 548883) (lf 548883)) (lf 100616656707719) (lf 1026937276495052932) (lf 16712016103)) (node (node (lf 9731956871) (lf 117660629778496) (lf 9731956871) (lf 9731956871)) (lf 7449600047) (lf 14966972615) (lf 811059)) (node (lf 1252047979033059334) (lf 103366241173668) (lf 123709622509781) (lf 3219847)) (node (lf 1318945) (lf 35738356211759) (lf 123710025113761) (lf 3227975))) (node (node (node (lf 9463472261) (lf 14227767331) (lf 9463472261) (lf 9463472261)) (lf 468400752277372936) (lf 1035941177349128326) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 15435874371) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 123709085573265) (lf 16712130775)) (node (lf 118209782145159) (lf 1107989974220161174) (lf 6376087635) (lf 3326229)) (node (lf 12953329821) (lf 12819325111) (lf 486445941139456068) (lf 3342685))) (node (node (node (lf 4764917767) (lf 125355600674856) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 876635) (lf 69826438094895)) (node (node (lf 10403111059) (lf 139652204838996) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 14698602707) (lf 8523833403)) (node (lf 10537361555) (lf 12819325083) (lf 69825498701903) (lf 3178789)) (node (lf 55528894275589) (lf 35738289045536) (lf 61029808365607) (lf 3260783))) (node (node (node (lf 9740061023700435124228) (lf 136351522422836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906250925) (lf 14027432133) (lf 16040960209)) (node (node (lf 10537312389) (lf 15772450916) (lf 10537312389) (lf 10537312389)) (lf 12148170899) (lf 117112082825364) (lf 69827243532351)) (node (lf 846764701413228684) (lf 12685107381) (lf 14967070935) (lf 3326251)) (node (lf 1368103) (lf 1859779) (lf 9076870067985174806694) (lf 9664225296)))) (node (node (node (node (lf 1204359) (lf 15033663584) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 5302181895) (lf 15638241449)) (node (node (lf 11745222791) (lf 12885778496) (lf 11745222791) (lf 11745222791)) (lf 11879702671) (lf 16040714383) (lf 2023651)) (node (lf 1237127) (lf 103366241058964) (lf 15101272279) (lf 3293443)) (node (lf 158336117375009) (lf 69823216672815) (lf 123709957996704) (lf 3195211))) (node (node (node (lf 11074117765) (lf 15435874339) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 7047094343) (lf 1941733)) (node (node (lf 7674638256168252833928) (lf 1597547) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 14027432081) (lf 17114783927)) (node (lf 10805747849) (lf 4228358203) (lf 14698569883) (lf 3277079)) (node (lf 15101075617) (lf 140200551833775) (lf 486445941139210276) (lf 3342687))) (node (node (node (lf 11208302727) (lf 139649252048936) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 1794253) (lf 17114718439)) (node (node (lf 7748434236364146507923) (lf 14362173526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879653521) (lf 1744981) (lf 2056411)) (node (lf 120409073885339) (lf 9224227824150620029082) (lf 12913288357932669026382) (lf 3326245)) (node (lf 99517413531813) (lf 106115624304800) (lf 495453140528414758) (lf 3252619))) (node (node (node (lf 11342520453) (lf 13087719478) (lf 11342520453) (lf 11342520453)) (lf 12684992653) (lf 15906480269) (lf 15906709681)) (node (node (lf 14295408773) (lf 136354877866086) (lf 14295408773) (lf 14295408773)) (lf 837769598330101906) (lf 52232641372183) (lf 69827176415294)) (node (lf 14966841505) (lf 12953559221) (lf 17114587351) (lf 3326257)) (node (lf 30239321546759) (lf 6778691653) (lf 57731273498665) (lf 123154966773776)))) (node (node (node (node (lf 1089541) (lf 16644276344) (lf 1089541) (lf 1089541)) (lf 1035923583082487942) (lf 56630687948871) (lf 893035)) (node (node (lf 44533509398537) (lf 14227767363) (lf 44533509398537) (lf 44533509398537)) (lf 16040452263) (lf 5436465169) (lf 2056403)) (node (lf 14429642887) (lf 30239992635415) (lf 16711885013) (lf 3178761)) (node (lf 15100813469) (lf 12953575611) (lf 6913040483) (lf 3342667))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 57179302821896) (lf 1941677)) (node (node (lf 5570207763) (lf 17047249022) (lf 5570207763) (lf 5570207763)) (lf 97318524493969) (lf 5839167571) (lf 2039929)) (node (lf 972865490509791368) (lf 4228341811) (lf 53332555767885) (lf 3244315)) (node (lf 811043) (lf 1581121) (lf 130307497435301) (lf 3342691))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 1053962173398220994) (lf 17114718383)) (node (node (lf 1243022085866012676) (lf 125359358771296) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 3691421747) (lf 50583239802948) (lf 16846119099)) (node (lf 981886983818403986) (lf 1423172670715281460) (lf 15101321435) (lf 3260711)) (node (lf 125905424130181) (lf 1597507) (lf 131407277777063) (lf 3309947))) (node (node (node (lf 86321394720901) (lf 125356540198966) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 7449747535) (lf 1071986469257216176)) (node (node (lf 117110136348821) (lf 17046683755) (lf 117110136348821) (lf 117110136348821)) (lf 29140480991253) (lf 51682885550102) (lf 1148555360443678910)) (node (lf 14966841499) (lf 103915996946589) (lf 53332690051153) (lf 3277117)) (node (lf 56628540203047) (lf 55531042021381) (lf 8121032805) (lf 15771762704))))) (node (node (node (node (node (lf 548869) (lf 12080873524) (lf 548869) (lf 548869)) (lf 100617059377319) (lf 125908377182341) (lf 15638257893)) (node (node (lf 112711552966797) (lf 12885450816) (lf 112711552966797) (lf 112711552966797)) (lf 3154436111) (lf 14966989007) (lf 1007699)) (node (lf 47832446984199) (lf 32988905898004) (lf 9076770979996205891734) (lf 3162371)) (node (lf 999903581619568782) (lf 1564735) (lf 53332622934048) (lf 3350935))) (node (node (node (lf 2483200005) (lf 12885426211) (lf 2483200005) (lf 2483200005)) (lf 26940786663433) (lf 127007486173319) (lf 1958123)) (node (node (lf 97316510998665) (lf 15033983072) (lf 97316510998665) (lf 97316510998665)) (lf 1450033) (lf 6510223377) (lf 1126035161941164210)) (node (lf 12282159239) (lf 34088551759894) (lf 6241869907) (lf 3244303)) (node (lf 15100813457) (lf 12953575599) (lf 59930162520101) (lf 3244381))) (node (node (node (lf 4764803079) (lf 116559507521576) (lf 4764803079) (lf 4764803079)) (lf 483373) (lf 647235) (lf 1957999)) (node (node (lf 10134659219) (lf 14227955796) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 14430150867) (lf 16712007896)) (node (lf 155035032051730) (lf 12685107379) (lf 69825498701915) (lf 3244321)) (node (lf 55528894308389) (lf 35738289143856) (lf 1062977070777794724) (lf 3342701))) (node (node (node (lf 2751537159) (lf 126455917625396) (lf 2751537159) (lf 2751537159)) (lf 3984766962290204639244) (lf 6241755205) (lf 140203773255855)) (node (node (lf 99516339626131) (lf 139653010145376) (lf 99516339626131) (lf 99516339626131)) (lf 92484965266054652776169490) (lf 118761551708356) (lf 1933500)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 15101321423) (lf 3244331)) (node (lf 1026915284316102788) (lf 1614019) (lf 8781695141208057757862) (lf 98965710602256)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 1630279) (lf 15638257833)) (node (node (lf 96216999387271) (lf 123158187999296) (lf 96216999387271) (lf 96216999387271)) (lf 4058562945784431820814) (lf 16040714439) (lf 679987)) (node (lf 1237139) (lf 103366241173652) (lf 136903762043093) (lf 3227907)) (node (lf 53330676293649) (lf 69823350956087) (lf 123709958062288) (lf 3260743))) (node (node (node (lf 10000343173) (lf 14362001443) (lf 10000343173) (lf 10000343173)) (lf 468400752277356552) (lf 5436399685) (lf 1639370194860933196)) (node (node (lf 7674566190327676371080) (lf 15436636262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605737) (lf 14027448465) (lf 16712130743)) (node (lf 10805764245) (lf 1107986125593821334) (lf 8255168603) (lf 3162391)) (node (lf 15100813469) (lf 140200551866551) (lf 486445941139456036) (lf 3211615))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 12175328519692063703106) (lf 13503584176538450182222)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (lf 12953460909) (lf 14430134419) (lf 8255135803)) (node (lf 12550643867) (lf 16845889723) (lf 69825364451415) (lf 3195173)) (node (lf 88253503491431971867082756) (lf 35738154827808) (lf 56631493189671) (lf 3285391))) (node (node (node (lf 9731907719) (lf 139650057355316) (lf 9731907719) (lf 9731907719)) (lf 12684992677) (lf 15906513101) (lf 16040960177)) (node (node (lf 12147990677) (lf 136354743648356) (lf 12147990677) (lf 12147990677)) (lf 12550856883) (lf 118761551593620) (lf 69826438225983)) (node (lf 846764701413179532) (lf 12685107357) (lf 17114587355) (lf 3178801)) (node (lf 30239724216359) (lf 1613893) (lf 1908841) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 15302099044) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 6912925767) (lf 136904835899561)) (node (node (lf 13892706439) (lf 15772155968) (lf 13892706439) (lf 13892706439)) (lf 16040468655) (lf 8781650092566125265038) (lf 2023635)) (node (lf 1499287) (lf 1499191) (lf 16711885015) (lf 3318163)) (node (lf 1319069) (lf 11732417495893935570990) (lf 1013431976446263456) (lf 3244363))) (node (node (node (lf 13221601413) (lf 1925155) (lf 13221601413) (lf 13221601413)) (lf 128104447385737) (lf 5436383241) (lf 15906676941)) (node (node (lf 1204243) (lf 16643981379) (lf 1204243) (lf 1204243)) (lf 11215841098488869093392) (lf 15101206673) (lf 16577781975)) (node (lf 14563942549) (lf 4094124083) (lf 16846119067) (lf 3293463)) (node (lf 303139) (lf 17114325175) (lf 130307766132933) (lf 3162467))) (node (node (node (lf 13355786375) (lf 100067638165556) (lf 13355786375) (lf 13355786375)) (lf 128655344124076) (lf 1695939) (lf 16040911055)) (node (node (lf 1220629) (lf 15772336214) (lf 1220629) (lf 1220629)) (lf 12953460881) (lf 51132995625029) (lf 2056379)) (node (lf 12550627475) (lf 1548349) (lf 12913288357382577635406) (lf 3162407)) (node (lf 125905692598437) (lf 869299194305052832) (lf 468430992672604198) (lf 3187075))) (node (node (node (lf 11342585993) (lf 116560447045686) (lf 11342585993) (lf 11342585993)) (lf 15906349229) (lf 1695823) (lf 15906513073)) (node (node (lf 14295670933) (lf 139653412798566) (lf 14295670933) (lf 14295670933)) (lf 1482805) (lf 51682885648454) (lf 69826371108926)) (node (lf 10403111055) (lf 106115557073053) (lf 17114587343) (lf 3309875)) (node (lf 56628540153895) (lf 5704818693) (lf 8121032807) (lf 125353990062096)))) (node (node (node (node (lf 1409359877) (lf 17046929534) (lf 1409359877) (lf 1409359877)) (lf 1035927981531652230) (lf 56630687883271) (lf 909419)) (node (node (lf 2951623176328392572936) (lf 14228676692) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12819226767) (lf 53331750412305) (lf 2056371)) (node (lf 14429905047) (lf 34638307581975) (lf 16711950553) (lf 3211529)) (node (lf 1319057) (lf 140200686117051) (lf 106993846205060452603936802) (lf 3211601))) (node (node (node (lf 7231862348606289805445) (lf 100066832859176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044928033423917192) (lf 57179973926920) (lf 15906480301)) (node (node (lf 1812127763) (lf 117661971955796) (lf 1812127763) (lf 1812127763)) (lf 11879702697) (lf 6107603027) (lf 136905708339416)) (node (lf 118757994446996) (lf 4228341787) (lf 1567305453124927564) (lf 3293467)) (node (lf 1351717) (lf 35738356260913) (lf 1062977070778040516) (lf 3342697))) (node (node (node (lf 13355901063) (lf 116560312827956) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 1679437) (lf 16040714415)) (node (node (lf 1243039678052057092) (lf 126458870415456) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 3959857203) (lf 50583239802900) (lf 2048236)) (node (lf 103914654638235) (lf 1423172670715281452) (lf 123710025162959) (lf 3309863)) (node (lf 99517413499013) (lf 565315) (lf 128108608413863) (lf 3342715))) (node (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 6375989319) (lf 130857723101360)) (node (node (lf 117110136283269) (lf 17047576702) (lf 117110136283269) (lf 117110136283269)) (lf 33538661720085) (lf 119311441748119) (lf 1148555360443547838)) (node (lf 14966841487) (lf 12685058221) (lf 53332690051105) (lf 3309885)) (node (lf 56628540137479) (lf 97926681115943859833552900) (lf 66527500738601) (lf 136349106503696))))) (node (node (node (node (node (lf 155655) (lf 12215091254) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 954875284410613892) (lf 136904835916005)) (node (node (lf 918828892453707908) (lf 13087801408) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468967) (lf 16040730831) (lf 1007667)) (node (lf 1252030384766599174) (lf 103915996995749) (lf 9076798002144061472918) (lf 3187075)) (node (lf 999903581619536014) (lf 35738356244535) (lf 53332622835744) (lf 3227973))) (node (node (node (lf 4630683653) (lf 548899) (lf 4630683653) (lf 4630683653)) (lf 468400752277372964) (lf 127008023044231) (lf 1925347)) (node (node (lf 114908697043081) (lf 15301640259) (lf 114908697043081) (lf 114908697043081)) (lf 35737416622121) (lf 12396644407632502292496) (lf 17114800375)) (node (lf 14429642887) (lf 855784546461073558) (lf 8255152219) (lf 3178773)) (node (lf 15101075617) (lf 140200686117039) (lf 55531981545509) (lf 3277149))) (node (node (node (lf 4764852231) (lf 117659019165736) (lf 4764852231) (lf 4764852231)) (lf 483375) (lf 745551) (lf 69826438291535)) (node (node (lf 10403094675) (lf 15772319828) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 14698586323) (lf 2056315)) (node (lf 155037179535378) (lf 12685107355) (lf 53332690001999) (lf 3277089)) (node (lf 55528088969221) (lf 35738289143840) (lf 1892455) (lf 3211631))) (node (node (node (lf 2751537157) (lf 12080472116) (lf 2751537157) (lf 2751537157)) (lf 11879686309) (lf 7315628109) (lf 9372022478413690945710)) (node (node (lf 117108525670547) (lf 126459138850916) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 118761551708308) (lf 2089087)) (node (lf 720662262378037388) (lf 12953559227) (lf 17114603743) (lf 3260715)) (node (lf 1026919682362613892) (lf 1630403) (lf 9076843046387410583718) (lf 100065222246416)))) (node (node (node (node (lf 1106053) (lf 14228357204) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 5839118407) (lf 136904835915945)) (node (node (lf 11745239183) (lf 125357211287616) (lf 11745239183) (lf 11745239183)) (lf 11879702695) (lf 13893165199) (lf 67076786634802)) (node (lf 12282159251) (lf 99517749035156) (lf 14564384981) (lf 3252619)) (node (lf 158333969637392) (lf 69823350956079) (lf 1013431976446263456) (lf 3342663))) (node (node (node (lf 11074084997) (lf 15033172003) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 7047012421) (lf 1639370194860933164)) (node (node (lf 7674638256168252850316) (lf 876611) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941055115281) (lf 15101206733) (lf 17114783975)) (node (lf 10134659209) (lf 1107989974220062870) (lf 4501428942933745877018) (lf 3211543)) (node (lf 12953329809) (lf 17114325179) (lf 468429893160960036) (lf 3277151))) (node (node (node (lf 9597689991) (lf 11275165736) (lf 9597689991) (lf 9597689991)) (lf 1532077) (lf 1695949) (lf 13503516619794991923246)) (node (node (lf 12013756563) (lf 125358687682646) (lf 12013756563) (lf 12013756563)) (lf 11879686289) (lf 14698569875) (lf 13946306040904549089338)) (node (lf 14698127515) (lf 12550824091) (lf 69825364418639) (lf 3227941)) (node (lf 88255274378863047984037892) (lf 869299194305052832) (lf 61029808136231) (lf 3309935))) (node (node (node (lf 11342520455) (lf 105565330604086) (lf 11342520455) (lf 11342520455)) (lf 11611185293) (lf 15906480325) (lf 16040927409)) (node (node (lf 14295474325) (lf 139653278580836) (lf 14295474325) (lf 14295474325)) (lf 12282388627) (lf 1761367) (lf 69827176546398)) (node (lf 12819112091) (lf 106115557138605) (lf 140202699579599) (lf 3260721)) (node (lf 25841275035655) (lf 5704884293) (lf 66527500755045) (lf 116557896908816)))) (node (node (node (node (lf 1597587) (lf 15436316774) (lf 1597587) (lf 1597587)) (lf 127005875298439) (lf 5839052807) (lf 16712016041)) (node (node (lf 13892968591) (lf 136352327729216) (lf 13892968591) (lf 13892968591)) (lf 12819226791) (lf 1712209) (lf 2023603)) (node (lf 1761431) (lf 34638307680295) (lf 136904298930389) (lf 3326211)) (node (lf 10805813393) (lf 11732696719620923932718) (lf 123709555343520) (lf 3260747))) (node (node (node (lf 11074183301) (lf 16643981347) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 57179973926980) (lf 15906676909)) (node (node (lf 1543675923) (lf 16644595832) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681342992) (lf 1008921229322190992) (lf 16577781943)) (node (lf 14563844233) (lf 4094124059) (lf 1126021967331868826) (lf 3326231)) (node (lf 319523) (lf 17114325167) (lf 130307766132901) (lf 3228003))) (node (node (node (lf 11208351879) (lf 105565196386356) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 1794255) (lf 16040911023)) (node (node (lf 46732801122323) (lf 136353804124246) (lf 46732801122323) (lf 46732801122323)) (lf 7084346957107568115856) (lf 46734814781461) (lf 17114816731)) (node (lf 14698111123) (lf 35738222026805) (lf 123710025195735) (lf 3211559)) (node (lf 99517145063557) (lf 106115624206496) (lf 495453140528185382) (lf 3219847))) (node (node (node (lf 756683911430455428) (lf 117659958689846) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218125) (lf 5436465223) (lf 130857723298000)) (node (node (lf 99516339626117) (lf 16643981419) (lf 99516339626117) (lf 99516339626117)) (lf 33538661834789) (lf 51682885648406) (lf 572024230268092478)) (node (lf 14966546583) (lf 12953559213) (lf 9371954918371161194702) (lf 3178813)) (node (lf 56627600613383) (lf 6778560517) (lf 66527500754985) (lf 126453501706256)))) (node (node (node (node (lf 2483101701) (lf 11274616867) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 98531217821735768159698950) (lf 876643)) (node (node (lf 2951695242168969052172) (lf 14362001475) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 16040583343) (lf 6510223437) (lf 1859795)) (node (lf 12282159251) (lf 34088551858214) (lf 1117015867454570708) (lf 3293449)) (node (lf 1581217) (lf 106115691372719) (lf 15504023779) (lf 3293521))) (node (node (node (lf 1105927) (lf 105564391079976) (lf 1105927) (lf 1105927)) (lf 1044931881915957384) (lf 57179973910536) (lf 15906676941)) (node (node (lf 3422740499) (lf 123159530176596) (lf 3422740499) (lf 3422740499)) (lf 106114751783057) (lf 5704933395) (lf 16712122600)) (node (lf 118757323341960) (lf 8254906427) (lf 1567303803656110156) (lf 3326235)) (node (lf 29140078370853) (lf 35738356260897) (lf 1062977070778040484) (lf 3178861))) (node (node (node (lf 13356032135) (lf 117659824472116) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 5436448837) (lf 140203773452495)) (node (node (lf 10537312403) (lf 15033262176) (lf 10537312403) (lf 10537312403)) (lf 3557187603) (lf 46734747664404) (lf 16779149500)) (node (lf 86322065875085) (lf 1423171021246464044) (lf 140202833862871) (lf 3326247)) (node (lf 125906229502117) (lf 581699) (lf 131407143297191) (lf 10470162448))) (node (node (node (lf 112710479126669) (lf 12214689846) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 7449731143) (lf 130857454665904)) (node (node (lf 7822230220957683957892) (lf 139654620758136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 32988906012708) (lf 9076798002144061571270) (lf 1148555359906676926)) (node (lf 855771900466610318) (lf 12685058205) (lf 53332689952801) (lf 3326269)) (node (lf 88858040197222780681601030) (lf 125908377247941) (lf 7047258153) (lf 139647641436176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13d2367c6210d9d 0x151c27a4901882a 0x1a5c19749038836 0xdec1894327864e) (w 0xcaa0eec0f703ba 0x75c189432f85ce 0x12ec27b490581ee 0xe741d38254920f)) (q (w 0xe9e34286f2873b 0x15940c3805d0929 0x13ea484c291052a 0x7b418f490b882a) (w 0x1d940e7824b0726 0x1c34383870f0e96 0xf3a486c00d0e0a 0xa8404c42318462))) (q (q (w 0x1a5c35085e2921f 0x1a5434d86f89223 0x18cc01c84089227 0x1b4c36e84e509ce) (w 0x1a1c1904915898e 0x15942ad845a922f 0x246e34d84e69233 0xb6c190491d8dba)) (q (w 0x248636886dc923f 0x248e17882ef0771 0x140a492c4bb09b9 0x62493c1170d62) (w 0x141a494c10d0226 0x1d6a280c5010d2a 0x248443645078f9a 0x24ae31988628eb7)))) (q (q (q (w 0x1b72496c6331181 0x6840a0492f8d22 0xe6c1d282549263 0x24d62cd85d09267) (w 0x139a49bc6d10dc1 0x12ec27a493981ea 0x24f631989209277 0x212a49fc899111e)) (q (w 0x1e4a4a0c853127a 0x113439189438fae 0x1c8e00280010112 0x251642285191091) (w 0x4ea4a3c373126d 0xedc12a49498342 0x25361da83269297 0xcaa4a7c6890b5d))) (q (q (w 0x16f24a8c6b3076a 0x1ae419549538c66 0x255e2b0850292ab 0x1b7a4acc6850ddd) (w 0xe34379495b8da2 0x257e2f788da92bb 0x5fa4b0c72f020d 0x3d44074963832a)) (q (w 0x1cbc0844965900a 0x25a6162825492cf 0xa161448285063d 0x6024b5c2d107b1) (w 0xb6c181496d832a 0x25c631586e292df 0x25ce35386ab11b1 0x25d642a80f510e9))))) (q (q (q (q (w 0x23224bbc6ad0d85 0x1b924bcc86b01ea 0x1c5439a497b8c66 0x1cd634e86de8e2b) (w 0x25f643680f51195 0x11343b487b10f31 0x196c12a497f8496 0x26061b383770c4a)) (q (w 0xc324c1c6ad0d81 0x3a6074898585d6 0xf5a4c3c3730dc1 0x1daa4c4c19f0752) (w 0x139a3b5c24b0e32 0x1acc195498b898a 0x263e1d384f4931b 0xe844c8c20b064d))) (q (q (w 0x265634585ae9327 0x249a4cbc37f0dc1 0x65409d49278ae6 0x1cc63e987309333) (w 0x259407680ef10b9 0x266e173830c92cb 0x41c39bc7190e6d 0x267e1338254933b)) (q (w 0x1b9245bc8b70031 0xdfc18649a18c72 0x9524d2c0fb1347 0x6cc42b49a7875a) (w 0x6ac44649a990c2 0x18ac37249ab835a 0x26be25d84de935b 0xe941cd826b04a9)))) (q (q (q (w 0x26c62b085008737 0x19da4d9c6c90de5 0x1a8c19649b58c66 0x1acc19649b78d2a) (w 0x26ee16c832c9373 0x92a4dec68d09bd 0x1a9c36047698ed2 0x27062468666937f)) (q (w 0x270e26781510a6d 0x24a24e2c2d107ad 0xcb2494c1171142 0xb9c4d149c78d72) (w 0x6ac1bc83d89347 0x272e16d83009393 0xf2a4e6c18b0799 0xe3418f49cf871a))) (q (q (w 0x274e06a813e93a3 0x15da4eac0eb0285 0x5fc24585778a62 0x1b6c35249d7830e) (w 0x276e346830093b3 0x13d24eec385063d 0x250c3e349df8a92 0x278e32789e1889a)) (q (w 0x27444f2c68712b9 0x6342c349e78a92 0x27ae36886f893d3 0x1d944f6c7d30e19) (w 0xdf412a49ef801a 0x27b43ca49f186d6 0x25824f6c44d001a 0x1c2e00687090e16)))))) (q (q (q (q (q (w 0xbfa4f9c69d0e05 0xb9c18749f585b6 0x27e61f984da93ef 0x14da4fdc4bb13bd) (w 0x18fc2df49fd829e 0x280616d831e93ff 0x280e1b6838104a9 0x7142d74a0582da)) (q (w 0x6041a583b8940f 0x1c6438b4a09830e 0x1c6617580d28e2f 0x16aa505c0630871) (w 0x952506c4db0d12 0xc3c18683ab04da 0x2612507c2e7065e 0x714113498581ca))) (q (q (w 0x284e17682549423 0xf5250ac38d1401 0x18ac33b4a178332 0x286e343831e9433) (w 0xf3250ec1bd0605 0x17fc2d74a1f854a 0xe641e94a21838a 0x28962b986f89447)) (q (w 0x16f2513c3f3111d 0x18f422d4a298c6a 0xf9c33f86790906 0x19fc13586769457) (w 0x28be36c8254945b 0x24ca518c56b0a05 0x6641ec83d706ea 0x1c3c386800c9467)))) (q (q (q (w 0x1c3e34684dc8e1b 0xc0a51ac3f309c1 0x5340c1470f8e1e 0x28e61f9843a946f) (w 0x276251dc1010649 0xfcc43149d98996 0x28fe3b587d0947b 0xcaa520c3f310f5)) (q (w 0x102a521c2131426 0xb9c1854a458076 0x29261048254948f 0x92a525c3850de1) (w 0x12942c449ef93de 0x293e3438300949b 0xc7a3b2c7650495 0x1a0c2d54a518d16))) (q (q (w 0x1e563ca844c94a7 0x9521b1c36304a9 0x27f21b4c37b06d2 0x16fa1bdc6d70ada) (w 0x26f41814a558c66 0x2966136830c94af 0x5b2067c0cf05e5 0x19042df42f380f6)) (q (w 0x297634386f294b7 0x3252fc53b09b5 0x13ea382c7070e0a 0xed438147078202) (w 0x28be3148a2e94c3 0x13e2531c6d10df5 0xe2451f4a658976 0x1bbc379828b0c9e))))) (q (q (q (q (w 0x299e16d8322947f 0x5a2534c4050b81 0xb641804a6b8296 0x1ce63ea873894db) (w 0x27a2537c2cf015d 0x101427649e9894a 0x211c2a4885294e3 0x29d60a580d294e7)) (q (w 0x13241778a7781ce 0x29ee1d7870294f3 0x29f6437820d107d 0x1b0a53fc51b0d85) (w 0x45409c4a818a2a 0x2a1635486be9507 0x1d405845dd8bba 0x2a260a78168950f))) (q (q (w 0x140a545c14b02fd 0xacc1e64a8d898a 0x11344a187ac951f 0x1b6453d45558aaa) (w 0x29ee14c80989287 0x2542548c10109f1 0x4541da89f393e6 0x2a560ce80b09527)) (q (w 0x2a1a1b1c36f06c5 0x14743624a8785a6 0x2a660de8304952f 0x13a254dc4830b1d) (w 0x4541954a9d898a 0x2a8634585ac953f 0x11b433c4aa38606 0x1a242e84aa58cfe)))) (q (q (q (w 0x184435f4aa789f2 0xf4c320839c9553 0x2aae36883730dbe 0x1b7c34e82670615) (w 0xb041eb426b84d6 0x2abe04780b0955b 0x952558c5170d81 0x253c26f4ab38cc2)) (q (w 0x99c1894ab587e6 0xdd412a4ab787b2 0x159c37e436586ca 0x2aee16682549573) (w 0x137a55ec2cd07b1 0x7941854abf944e 0xcb2560c24f05d2 0x5b2561c05d00be))) (q (q (w 0x19244bf4ac584de 0x1a242ea4ac78c8e 0x2b2e30586c49593 0x86a566c59f0bc5) (w 0x1a8c4db832b052e 0x50c017830e959f 0xe7c1b24ad181e2 0x288a569c3d707b2)) (q (w 0xb34160825506ca 0xdbc55e4a2395a6 0x2b4e308887a957b 0x21a642d88691231) (w 0xf4c1ec82cd1265 0x2b5651e84de9233 0x15742ca4ad78976 0x46410d4ad98952))))))) (q (q (q (q (q (q (w 0x2b6e194832b051e 0x2b76322840d0bd5 0xe8c37d85db0651 0x504016813c8bb7) (w 0x2b8607984e695bf 0x2b8e35486070d85 0xf5a572c0ed0625 0x23c1514ae7851e)) (q (w 0x2bae34e830c95d3 0x2bb626f80d50dc2 0x1a74577c9710b65 0x2bc6189830d037a) (w 0xf641cc839f1575 0x2b2427c4abb87a6 0xd4e0a6835295e7 0x2bd635983a30651))) (q (q (w 0x5a257bc3ed0b5d 0x18cc36f4af9829a 0x2bf620a84f895f7 0xba44cfc291133d) (w 0x2bfe1ec830d0626 0x2ab2580c0f509d1 0x1a841854aad873a 0x2c1632986f89607)) (q (w 0x2c02583c6a1061d 0x11b42cb4b09898a 0x1c5e38b800c9617 0x179a586c5570a01) (w 0x2c3e2cf86050d6a 0xcb2588c069087d 0x23c0c34b13842e 0x269e1d989a6962b)))) (q (q (q (w 0xca258bc1e1061d 0x1b441d986fb0536 0xa5c1964b198d66 0x95458dc2e7065e) (w 0x174a58ec6910daa 0x1adc1974b1f8b36 0x296652c830e9643 0xc9a591c6330b85)) (q (w 0x10544484b25870a 0xc9c14c8186964f 0xa3c1934b298762 0x2cb64d3832e9657) (w 0x1752597c03302d9 0x2cce20a8b318b36 0x283a59ac6c70dc5 0x1acc5964a0f9636))) (q (q (w 0xb9c58c89f0965b 0x2ce651786fa966f 0x2cee02980570155 0x2cf60d3893307ad) (w 0x95259fc41514c9 0x1bea5a0c37706ce 0x167c2f04b438d3a 0xe7c59583d6968b)) (q (w 0x2d1e32285ea9657 0x28ba5a4c3a1064d 0x2d2e38086fd0cb6 0x2d36173811512a1) (w 0x194c4a1894b1695 0x1a642e1494b8d5e 0x1bf25a8c6dd169f 0x28bc5a9c255075e))))) (q (q (q (q (w 0x1a7431186de96ab 0xf4c1868aff16af 0x1a443804aff86e6 0x9bc0f246ff8dfe) (w 0x124c48747018066 0x29ee02b8a7a921f 0x10aa333c6250ccd 0xfac2d0442b87ce)) (q (w 0x10a61f384288b43 0x101a268c3e909a1 0xf94204440787ca 0x102e1f2840a8813) (w 0xcba4e0c6251381 0xf945224b598d5a 0x33e1a780ce948b 0x2c225adc6ad0d7d))) (q (q (w 0x186c3164b098a1e 0x18c630d86308c5b 0xc32317c61b0c5d 0x6dc0ff4b5d8d2e) (w 0x80e0db820283ff 0xb92100c1b70401 0xf741fe42e58372 0x107e1ef841e87fb)) (q (w 0x19420e6c1b50399 0x187432646518c3a 0x193e30e864e8c9b 0x73a2cec61f0b39) (w 0x6d40e841cf836a 0x496092899283a3 0x2cca4c9c6ad153d 0xdf41354a9f8be2)))) (q (q (q (w 0x290e35b8a4284d7 0x2b3a128c2511455 0x116448a4a2b8d2a 0x176e35985da922b) (w 0x2422563c61d158d 0x6d448642938526 0x1c4e389800c9213 0x32384c7090019)) (q (w 0x1d84125400d8e22 0x1d863b1824a8e23 0xb92125c7670495 0x1e4422642e58eea) (w 0x1d9e3c9844c8ec7 0x11323bac7970899 0x1e6c22647918f32 0x1e4e3db859c889b))) (q (q (w 0x16723cbc7bb0b39 0x1ed42ce47998f72 0x1e6e3ec86ce8b3b 0x1b3a3dac7dd0d9d) (w 0x1f543c046cf8fb6 0x1cb63ea872c8f03 0x1c423aac7d50ea9 0x1f543b147118faa)) (q (w 0x16763ea859c8ec7 0x1e8a3a6c7d70e99 0x1f5c38447a38fae 0x1d863eb87608e13) (w 0x1ca23b3c7d70ecd 0x1f4c3a747298fa6 0x1d663e987588e9f 0x1e2a3c3c7d30f0d)))))) (q (q (q (q (q (w 0x1f4c3c9478b8fa6 0x1ede3e687ca8f27 0x1e323b7c7cd0edd 0x1f34006478d8f9a) (w 0x92e3e6824a801b 0x1c7a3bac7cd0ee9 0x1ec439e471f8f62 0x1e7e3d8879e8e7b)) (q (w 0x1c4a3d4c7b10f51 0x1ec43c847138f62 0x1e0e3c287828f23 0x1cfa3a9c7850ea5) (w 0x1e143af473f8f0a 0x1cae3c2872a8ebf 0x1c823bfc7850efd 0x1e143a447218f0a))) (q (q (w 0x1dce3c287728e93 0x6222ac4550031 0xf9400c43e987d2 0x1e16414801887cb) (w 0x623d8c8b30031 0xf9c00c43db87b6 0xfae1f5801887cf 0x62228c4510031)) (q (w 0x210c00c445988b2 0x1eee45480188f73 0x623e5c89d0031 0x22ec00c47cd910e) (w 0x1f5645080188fa7 0x623ebc8730031 0x229400c47d9915a 0x1f7642d80188fb7)))) (q (q (q (w 0x623f6c7ed0031 0x5c22d4019901a 0x46008845a802f 0x1e5a00ac01508b5) (w 0x6ec3cc445b8376 0x16760dd859c8f2f 0xc9a3c9c1bb0f25 0x114c48a47999486)) (q (w 0x20a60e28aa2901b 0xbfa421c1c50b65 0x21ce0e2885b932a 0x221e16f82dd13dd) (w 0x227618283010386 0xc3c52c802f03c9 0x5400b88b69143 0xf92452c8f90022))) (q (q (w 0x179a454c119021e 0x22ce10688ad8d6e 0x1a0436a82c90705 0x184c31986e50dba) (w 0x18d425786769177 0x24364d3898c91f3 0x19e248ac41510c9 0x1c32521c60d0ca6)) (q (w 0x13dc27d84c3082e 0x2b3e1f988ee9547 0x23ba599c1d7061d 0x17ec43d4b5f8bf6) (w 0x2d8e2fd88c096c3 0x2d964db820b07d1 0xf925b3c4a90b19 0x2da627689390992))))) (q (q (q (q (w 0x16aa5b5c5fb10c5 0xe7c1eb4b6d87da 0x2dc61f684ea96df 0x1ae40958b3b0659) (w 0x2dce01b830a9677 0x954560cac105d2 0xf641e9826b0522 0x1c040b64b7595fe)) (q (w 0x12f44f647018626 0x26f418049ed897e 0x2de636886fc96ef 0x7925bac37316e9) (w 0xc2c186803704e2 0x2dee37286e10d3a 0x2b061748ac10619 0xafe16582bf04a9))) (q (q (w 0x51a165c5451365 0x1a6c28240bd817a 0x2df60fa8b1e9367 0x1be25bfc2e906a5) (w 0x89a5c0c6450a82 0x27f25c1c1b7036a 0x2e16369856b0996 0x2e1e266812101a5)) (q (w 0x2e26072814b05d6 0xc825c5c5390899 0x35426f4b8d85c6 0x2e4629c84da971f) (w 0x2e4e29c85450b09 0x2e56358857316f1 0x220a5cbc6b116f1 0x22925ccc3a10752)))) (q (q (q (w 0x1a341904b9b8ad2 0x2e7e36a86e0973b 0x2e861af824b0ef5 0x2e8e2b983a9172d) (w 0x22925d2c1f50ba9 0x1f325d3c5710ad6 0x2ea60088015002e 0x1f4a5d5c1f30645)) (q (w 0x2eb647e8011002a 0x139a5d7c3a907a9 0xd42044bb181aa 0x5b427584711767) (w 0xb843474bb581f6 0x2ee62b88500976f 0x4860908127116d 0x2eee13f82810de1))) (q (q (w 0x2ef61f083dd09b5 0x2efe13f82810de9 0x18743784bc1856e 0x4a42824bc38c42) (w 0x1efc3184bc58d72 0x9742318bc78ec6 0x186c5e34bc98c36 0x2eea5e5c25d178f)) (q (w 0x286e13f827d1436 0x2f3615b87110ed9 0x18c25e7c0270b65 0xec45744bd184ba) (w 0x2f4e32989ea95d3 0x16b25eac3b516f1 0x1a2c2ea4bd78c3e 0x2f6e13f831e97b3)))))))) (q (q (q (q (q (q (q (w 0x2c7a5eec04b0ba9 0x16b258fc28104fa 0xfe44f64bdf8b36 0x2f865de84dd09c2) (w 0x2f8e23e84810ba1 0x1bf25eec04917b9 0xed43588be58ae6 0x2fa64378be78da2)) (q (w 0x2f425f5c0270b5d 0x194c33f4bed88c6 0x2fc62cd85aa97df 0x16ca5e7c1c7179d) (w 0xcc25f9c46508ce 0x2fde35c8bf58252 0x2fe6188869d0dc1 0x186c5e8876b0f89))) (q (q (w 0x188430e86ee97f7 0xe2436586f297fb 0x224c4a388fa97ff 0x300e23385aa9803) (w 0x2f72602c6530dfd 0x18ac36e4c078b36 0x161c23d86ee9813 0x186c5eb4c0b8a96)) (q (w 0x303601d83e497af 0x8a2607c4a5087d 0x543dd4c11804a 0x1c0a609c011002e) (w 0xe143794c158ca6 0x225644a8ba8982f 0x117e22f84631419 0x2212231c7c90c9d)))) (q (q (q (w 0x187c2d54ba98796 0x1b2c3784c198c36 0x307632c89ea9837 0x307e1be863b12b5) (w 0x308604884ad015d 0x12b432a84210929 0xcc2611c5710122 0x309e0808c2583d6)) (q (w 0x6645a582cd07a9 0x1f443274c298752 0x2db65b684ea9857 0x30b615382ad0ed1) (w 0x178a617c38f0795 0x24da618c6570426 0x543ea4c3386fe 0x235646a80170022))) (q (q (w 0x136a61ac49f0b11 0x2ffc4bf4c378972 0x30ee36a86e29873 0x2d2a4f2c9e50641) (w 0xe7459c4c3d873a 0x16ba59cc2cd0582 0x7d41144c3f8b36 0x310e36988a49883)) (q (w 0x68e16a81a307a9 0x17cc5be847f0ba9 0xe9a622c1f50b36 0xa7c5aa4c47870a) (w 0x312660f8b9713d6 0x27c4625c63b0dbd 0x546064c4d84aa 0x31460088408989f))))) (q (q (q (q (w 0x314e37c86990bc1 0x31562a585450f21 0x315e2a585450f29 0x161a62cc68713a1) (w 0x191437a4c5b8932 0x2e4625e8b9098bb 0x2fe261ac53b1869 0x5c5d64bf986fe)) (q (w 0x15cc46548fd91fa 0x131428684e6975b 0x317e2b988b88a1b 0x128e29d84a30b11) (w 0x318616682c104a9 0xf42631c69d061d 0x1a7c2f34c6598c2 0xb0c0574c678a12))) (q (q (w 0x27961c689e498d3 0x31ae0db81b913a1 0xc32313c6270b41 0x7d41134b7396e6) (w 0x28ee51d850098db 0xfa24b8c35512e1 0x1fc0b64c6f899a 0x31ce31c892098e3)) (q (w 0x31d6161808f015d 0x31de32d83b70df5 0x319263cc6a70d79 0x11f42c34c659582) (w 0x226a63dc499086e 0x11bc2044bbd977a 0x31fe208843698fb 0xc7a640cbe30b0d)))) (q (q (q (w 0xc8a641c38b03f6 0x11dc2e84c8583fa 0x32066408c8788f6 0x2cc045807b0f99) (w 0x1f1c3284c898162 0xf7c1ee84369917 0x2c401580ae991b 0x32462b484fe991f)) (q (w 0x17762f085dd0bc5 0x324e35585150d81 0x80264ac6111095 0xac0434c97820a) (w 0xc32043c0af0162 0xa7404c4c9981da 0x156c64dc1830302 0xdbc55b4c9d88ae))) (q (q (w 0x1acc531436f873a 0x327e2a086f2956f 0x260a650c54109e9 0x18cc36e4ca38a3a) (w 0x2cac5a083d2994b 0x2132653c1150742 0x1adc5894ca9882a 0x32ae28e86c09627)) (q (w 0x10a2656c0ed1005 0x194c59c4caf8906 0x1542154b398d5e 0x140c282855d1963) (w 0x144c08b89569967 0x32d631a85c492af 0x19ce1ec86730dbd 0x32de1968053027d)))))) (q (q (q (q (q (w 0x140a65cc62b0b55 0x19b44ad4cbb823a 0x298c32d8b4107a2 0x32fe31d86e4997b) (w 0x1b0a660c0710285 0x26dc2824cc38c22 0xe6c36f4cc5823a 0xe6e519837907a6)) (q (w 0x28ce281848b0855 0x1b40ce81130281 0x332630886c4998f 0x332e55e839d07a5) (w 0x792666c5f51099 0x50a2dcc03b0b72 0x4f2667c13d00a2 0x2c1c2e04cd1822e))) (q (q (w 0x3356487870299a7 0x335e1878a5903c9 0x1b8a66cc07d0165 0x2640c34cdb8c82) (w 0x335634e8cd48133 0x7ac66ecac91201 0x242c1c28101064e 0x18dc0ef85be99bf)) (q (w 0x338e30586be99c3 0x3ac3dc4ce58d52 0xedc37e4ce781be 0x33ae2cf85be99d3) (w 0x2402676c41513f5 0x1c409c4cef8976 0x1412679c0eb19e3 0x7ac54f4cf5898a)))) (q (q (q (w 0x18ac24b867c99ef 0x19845a18af499f3 0x7ac1934af58426 0x33ee3538aa89687) (w 0x2aa267ec261178d 0x2de267fc633125e 0x29642dc4d018d4e 0x34161f985ae9a07)) (q (w 0x6240c3819902b5 0x3426147821a9a0f 0x1612685c12b19e9 0x14ac26e4d0d8a86) (w 0x6e418f452b8a46 0x7d41914d0f836e 0x145408b85029a23 0x344e35585310a66))) (q (q (w 0xf6a21cc4970871 0x2e944204d15818e 0x17b430586171156 0x22e268bc3e307be) (w 0xd1c12a89df19d2 0xf7c36e86e104ea 0x14c429a83e11162 0x346668b86be99d3)) (q (w 0x33a66898ce9113d 0x346e2738ae11a29 0x1642299c5330a36 0x33a44518d1d8342) (w 0x277c45c4d1f8a62 0x147467488a29a43 0x147468e4ce99a3e 0xf7c4fd88a31a3f))))) (q (q (q (q (w 0x14cc44d4d238a62 0x33a435388b91a46 0x1bfa299cd13113e 0xa840c34ce98cb6) (w 0x3cc68a4d138dfe 0x24e628c89389a2b 0x229c691c5fb0b55 0xf8c1ee862b0c66)) (q (w 0x14d629a86dd1a4b 0x22d2693c4b50b25 0x3052299c5330a6a 0x19442ec88ab0d5e) (w 0x22e41f1844507be 0x1ec0478a048a6b 0x281648785d99162 0x1bfc5028a91030d))) (q (q (w 0xf7c0ca814b07b6 0x22e468a838507c2 0xf7c5484a05871a 0x28144054c1587c2) (w 0xbcc1ed4a059136 0x202c3f5814b06fe 0x32845024d29831a 0x14d2502c3e107be)) (q (w 0xc74347879b0f6e 0x24ec27c85410632 0xe1c45c8a050da2 0xf7c1c2838b071a) (w 0xc6622483e307c2 0xedc224c097030d 0x20404182550022 0x52c1aa83db02da)))) (q (q (q (w 0x202c1e3814d032a 0x15f445c85410202 0x2ef44ef893b09f2 0xf7c44d89af01aa) (w 0xc641ee83e11162 0x14d62fe85ae8107 0xf1c502c355126d 0x32860ec8312977b)) (q (w 0x277a582c6af1609 0x22e2695c3e107be 0xc646958bbd977a 0xf6c0808cf09a5b) (w 0x1fac42c814b123e 0x62c0c68d291016 0x20c68a83191a5a 0x20e4388533110a))) (q (q (w 0xd5c08487310ec9 0x244578827123e 0x209c5d043198016 0x96c50d8319115e) (w 0x2eda18cc3c70796 0xf8c1f08bb78672 0xc661e3831919e3 0x249e262850f124d)) (q (w 0x2aa18cc3191779 0x5b42ec8a030586 0xf6c075807b00e2 0x63440587eb0296) (w 0x2e5a2ecc8b10316 0xe141c688b918be 0x221445185d90632 0xb6c3474319913e))))))) (q (q (q (q (q (q (w 0x228c04183188bb3 0x131468d408390e2 0x125c2c743198a26 0x157454d4bbd991a) (w 0x163c03184389537 0x68408b85610276 0x2e3c28983dd07be 0xc6444d83dd07c2)) (q (w 0xf841ef84f88633 0x354505813a8873 0x282e1ee83df135e 0x345427680310275) (w 0x163c24b8a0b1136 0x10ec30088409417 0xf741ef806300e6 0x226c4d780d50272))) (q (q (w 0x13d42a08a0b0a32 0x4041ee83e107be 0xc6444f81a10872 0x52c40540838106) (w 0xf6a041c08307b6 0x12a418cc0170022 0x165424481869417 0xf7c300843a98bf)) (q (w 0x1ad42824d1587ba 0xf740e285349a37 0xde4372453587c6 0x34b64058d251a53) (w 0x2722697c4970b25 0xb444c44d3185a2 0x34d60d5880a9a67 0x45c69bc4f9113d)))) (q (q (q (w 0x34e61f083df0202 0x2e961f183df1749 0x20a69dc3790dc1 0x12bc50540839a5a) (w 0x78417583da9417 0x22aa696c313061a 0x159c37f4d3d9662 0x19642ba86fe9a7f)) (q (w 0x350e1bb86de9a83 0x1a3a6a2c6410da2 0x351e1f183e10d8e 0x286c678825b1741) (w 0x4ea678c3cb078e 0x6541f083df1522 0x1434276889f0062 0xf6c405851b01e6))) (q (q (w 0x35261bf8b728a1b 0x3ac0b6802b0275 0xb6c6a386e09a97 0x18c21d4d4d90e2) (w 0x1af409d85ed1a9f 0xf7c3558515022e 0x31da6a8c0eb07ba 0x18fc0084d538da2)) (q (w 0x298c33086650b42 0x1b441db86dd0d4a 0x13444fd88b90d4e 0x22c41ef8d51113e) (w 0xe341e244d19136 0x280c0ae84d08b43 0x202c6a488591a9a 0x22d428683db1162))))) (q (q (q (q (w 0x42268c5330106 0x347c2cb856508da 0x12bc008450d8a3a 0x147468f85970aca) (w 0x22c41a3815b0336 0x1b940cd850c9a3f 0x1b82286cd1f1162 0x347c286815b06a2)) (q (w 0x22d429984d11146 0x1c021a8c3db0106 0x3dc0ca8d2d120a 0x33c1a7815b06fe) (w 0x33e1ed853306a2 0x14121a7c19f07a5 0x4f21a8c5030916 0x4e2245c51d0366))) (q (q (w 0x3462268c19d00ea 0x228c69588b90d4e 0x34ac45c450d8a3a 0x5c40b788a31a02) (w 0x31c286813d0342 0x1aa435e416f8196 0x31c0b8813c8a1b 0x34435585150a06)) (q (w 0x31e0b7889f0196 0x33a068c38d078d 0x20c45a8871018e 0x31e32b867a8107) (w 0xf2a067c5f91749 0x22c4505416f8566 0x14ce27a889e82e3 0xf841ef85410ac2)))) (q (q (q (w 0x13fc02e85029417 0x345e68b8870974b 0x347e09384230a01 0x1af2540c6ab1501) (w 0x345c5404d2d8d56 0x35264d084069a2f 0x35364ff84070b81 0x165a6a8c05b0a09)) (q (w 0x14744514d55895e 0x121425780149aaf 0x6842c885970a62 0x20c6ab88a31162) (w 0x35660fa89e69aaf 0x1fac169808b1529 0x2a560378497094a 0x10dc6adc5ed0d7d))) (q (q (w 0x277c45c86a7152a 0x21041ee83e107be 0x345c44f8083019e 0x355c67288ab10e2) (w 0x2a5607784e68107 0x345e262850f1016 0x355e262850f1529 0x1b726aec933079d)) (q (w 0x357e16d8d479a8e 0x1b941bf8d6190b2 0x20c45a880b1a4a 0x19b41ea408390e2) (w 0x160a692c6ff12b6 0x209c6784d63892e 0x2e92413c38d115e 0x1b92457c6910d36)))))) (q (q (q (q (q (w 0x34544204b0b9616 0x34560d0813899e3 0x164a6b2c1130271 0xb443404d678ace) (w 0x35ae1b9896a9ad3 0x35408080631a29 0xf7c26f84390876 0x144c44f83dd07c2)) (q (w 0xc3a68ac5191136 0x76452a4d6d83b2 0xb6c3198d469adf 0x21c468a85fb114e) (w 0x351c6b788589a8f 0x167c30088410bda 0x17ec45385f51156 0x540b84d159a2a))) (q (q (w 0x165c36984af0952 0x68445886330dba 0x125c64641719a2a 0x21026a3c1a10b2e) (w 0x133406940cf819e 0x35be08880e105d6 0x351a6b8c4c909cd 0x34540b888a70bf6)) (q (w 0x345636a8c6082e3 0x30ea18cc0150631 0x22c418c4d478c66 0x35ce2cf85c08633) (w 0x35d61ee83df0875 0x35de24284870dfd 0x11b4272869b0db9 0x185c3624d7988d6)))) (q (q (q (w 0x35f61c683209af7 0x22ac3628617019d 0x22d4067c8711596 0x132c5d24d7f82e2) (w 0x22d428e8d7e974b 0x3464438417182e2 0x34643538d209a33 0xf7c0678515113e)) (q (w 0x33e0b888a307c2 0x5c6259807f0165 0x2bea68cc37f12f5 0x19e2690c6d106fe) (w 0x87c30c4d7f8cba 0x1bc03983da9b03 0x361621584fe9b07 0x361e0d580ed02d1))) (q (q (w 0x22d41f183dd1a45 0x21c2067c62b019e 0x22e2067c0cf1abe 0x5a40c58937104e) (w 0x2164041837f01da 0x262a413c871019e 0x348e07a898b8a1e 0xdfc4138d871109)) (q (w 0x202c06788590106 0x34644054083914e 0x18cc4388d610106 0x132c51840838106) (w 0x209e1c28330819f 0x1faa438c4cb0a05 0x357e4058a318352 0xf741ef8437094a))))) (q (q (q (q (w 0xc9c176899e9ac3 0x83411e823f065a 0x17d430088ab1082 0x13926c3c0831162) (w 0x274c26f4d89898a 0x226c1ee83e113a7 0x362e041811d1b12 0x14c2e0802f07b5)) (q (w 0xcac19386a105de 0xbbc1964d8d8106 0x22ac420820d1b06 0x363e04185f50c02) (w 0x1334196820d1965 0x47435c8d8305de 0x363c6ba4d918106 0x22d46c58063023a))) (q (q (w 0x362e04186b90d86 0x17046c9c0d51439 0x363416c86a1027e 0x22e435983b512a2) (w 0xf7c27c89df0202 0x362c44f808307c2 0x15245a688b89b1b 0x363442c84f50106)) (q (w 0x362c44f83e107be 0x360c6784d8d9146 0x227c60a893099e3 0x202a6c5cd8d1b16) (w 0x35426f889b01de 0x36341ee81a1027a 0x1adc4554d8d87c2 0x36340878cf09b2b)))) (q (q (q (w 0x33c60418d8b00c6 0x22d26c5c20d0479 0x25de0418cf112ee 0x274a65bc119196d) (w 0xf741f08d7500c6 0x25dc2f68d891136 0x5024e9c083023a 0x35d403180691abe)) (q (w 0x25dc2f686131082 0xf7c4e9889f1522 0x47469b497787c2 0xf841ef89d38202) (w 0x34de30288aa99e3 0x227a6afc18d0799 0x18dc2e24c15982a 0x18142cf89529b1b))) (q (q (w 0x366606a81389b2f 0x36626c3cd8f1b0d 0x363e3f584df0362 0x62c69a83851751) (w 0x2ea60418139064e 0x1d726ccc6b90661 0x26c0ff806b0e3e 0xc540048005044a)) (q (w 0x7ac1438ba90106 0x17542e88c8d01aa 0xf7c6ba806309be 0x17d41f183dd07c2) (w 0x26e1438650800b 0x1ccc3db85d50ba2 0x11141ef84f9020e 0xf8c005800907c2))))))))) (q (q (q (q (q (q (q (q (w 0x277c2fa8083062a 0x146428788a3113e 0xf841ef80051136 0x263598a60800b) (w 0xed44a8869d0df9 0x13d445c85410d66 0x20c1f083df13be 0x34e400289768017)) (q (w 0x227a222cd971156 0x147428a88a30016 0x25dc69c8445116a 0x11161068d3c8017) (w 0x194c549471f83d6 0x1adc2a085491172 0xf7c45584f50106 0x7ac4a6497787c2))) (q (q (w 0x2cc4530c8b90202 0xf841ef89df09f2 0x25de4bb85ef0106 0x16aa549c51b0d81) (w 0x29842ea4c099812 0xf841ef89df09f2 0x29862f8808307c6 0x1ab45308ce31155)) (q (w 0x229c0418977116a 0x143c6c449778016 0xc9a69ec977113e 0x268c4054d898746) (w 0x137c29a80d510b2 0x226c04183dd07c2 0x366c22288409b37 0x7ac2fd808307be)))) (q (q (q (w 0x8dc1528ba8888b 0x137c2d780d5037a 0x210419682ef1b06 0xf741f08d9b088a) (w 0x17ec44d808307c6 0x20c08e86b91a7a 0x2c4538977113e 0x20c35c86c0888b)) (q (w 0x227c22288b50a2a 0x328c451444592ee 0x229a4bbc083088a 0x25dc45a800b0bf6) (w 0x34f669c81409753 0x111445181ad1015 0x35d40318d3c9b37 0x4e25d4cba91b36))) (q (q (w 0x366c69c8063171e 0x146444d85fb1aea 0x111445183dd07c2 0x2c4538977116a) (w 0x6b42c9400b9752 0x25de106832c888b 0x4f25c7c0f5061d 0xe409f4ba98342)) (q (w 0x364403b4d3d8062 0x34f409f813d0362 0x3646041800b023a 0x1ae402980551989) (w 0x366e3568a7e998b 0x1c7e04183df0e3d 0xcaa546c6b91519 0x36546c34a6d94da))))) (q (q (q (q (w 0x361e04185ed0bea 0x22e45eac6b317a9 0xf7c27a89df0a82 0x228c44f808307c2) (w 0x2ef26cac5190a1e 0x282e5058d950342 0x11bc18c85690a65 0x1bec36e85410922)) (q (w 0x2c1f083df16f2 0xed436880830d66 0x345c44f43198106 0xf7c18c88b913be) (w 0xc6650588a307c2 0x22d2299c6ad1525 0x17b453f8a0b9b0e 0x1ab45054bbd8632))) (q (q (w 0x33c418c8083177a 0x330c20543198106 0xc640058a0b9a7a 0x22aa5dec0830d5a) (w 0x1afc453860b14c2 0x2ef428e88a31552 0x20c35684390202 0x47428a8a0a94c3)) (q (w 0xc640058a61113e 0x952505c0830d5a 0xcb419382ed053e 0x20c458820d03aa) (w 0x3546b081389163 0xf846ba806309be 0x361c18c889b07ba 0x22a4530ca0b116a)))) (q (q (q (w 0x363a5dec00b0106 0x361c6ba806300d2 0x282c45a83dd07c2 0x22a468bc3191136) (w 0x2ef4451800b0106 0xbbc6c1823c977b 0x8342f1832d1162 0x2c4548bbd1082)) (q (w 0x22a62cf80830d6e 0xec6c58d171081 0x20c00588a90062 0x22a453088a29153) (w 0x4f2454c08319e2 0x1650588b5000a 0xf2c40582b31461 0x62c69a8385110a))) (q (q (w 0x3540f58005064e 0x17dc69c84df0baa 0xf8c1ee83e107be 0x22d418c889b0106) (w 0x65400248b19416 0x202c26f80d513a6 0x20c1ee83e107be 0x1645583191136)) (q (w 0x22ae0ec80e1061d 0x184c002c8a90009 0x21044588d369153 0x3052002c0051152) (w 0xe40078d3d1b22 0x2c18c80050816 0x22c60d681389153 0x227c21c81011016)))))) (q (q (q (q (q (w 0xe401888a90a26 0x2c18c80050816 0x129416987ea9017 0x17ec38f8c8d046e) (w 0x1acc3228a628e3f 0x14d438f88408fd7 0x229c50588b5148a 0xc64002840b0062)) (q (w 0x1c7e40588a30016 0xe438f89f710b1 0x20c002840b148a 0x3072002c3190016) (w 0x1d64101400b8ac6 0x102e13781e28633 0x1c7e253879f0eb9 0x1f2a405c1d913ed))) (q (q (w 0x231c00a8011002e 0x22a61d78b7e9147 0xb0c12a8a2f06d2 0x3c43e548c7859e) (w 0x109c63749d381c2 0x282e35a85010a06 0x28c606f80eb0f95 0x27ba522c07f02cd)) (q (w 0x320c1918387016e 0xba41854a61863e 0xae44b44b7f83b2 0x195c15e867892d3) (w 0x8fa5dec6e51406 0xca260ac209057a 0x1abc2f04c1d8d6e 0x119c291844c98df)))) (q (q (q (w 0xe441c9897e991b 0x345e01d81e299e3 0x8f269ac37f1011 0x7fa69bc241051e) (w 0x34e62e885d5050e 0x30ea6b0c59f1165 0x1c5a6bac2551406 0x9526c1c0d701b2)) (q (w 0xec41d589f119b6 0x361e1a5815a99b7 0x362e34d86951571 0x95255bc9a7156d) (w 0x1b7413a8d8f8686 0x4541934d918dc2 0xdc01682369b2b 0x221e44383009b3b))) (q (q (w 0x324635884cb1921 0x6024ccc1131331 0x147c09e4d9f9b0e 0x368e21685829b43) (w 0xa43854da589ea 0xc0418282db05be 0x144c280470b89b2 0x18246b04da7823a)) (q (w 0x4145d581ce9ac3 0x1da43b287130e9e 0x36ae29687b49b53 0x414191804d09f1) (w 0x1a9c4e888389b5b 0x1a9c4f388389b5f 0x67409c49e7836e 0x184468288309b63))))) (q (q (q (q (w 0x1afc0dd81b50bda 0x20bc416882b13ce 0x20be28e85150a36 0x279e0dc81b71b5d) (w 0x241a6d7c7910d9d 0x202c4184db38a92 0x36d62fb85ef103e 0x1e1458bc0f1162d)) (q (w 0x36de1738119021e 0x20026dcc3a11049 0x27c41868dbb81da 0x36f617388350762) (w 0x2d666de811516b1 0x6ec0db84150ba9 0x36fe28d8b009b7b 0x37060dd81b51a09))) (q (q (w 0x283a6e1c1290659 0x36f441686b91b76 0x20d46db86051066 0x37044184db78bda) (w 0x20026dbc5ed1b6e 0xb9c6db882b134a 0x4640878784934b 0x8f41d5899e9b6f)) (q (w 0x82c0378327047e 0x20d407080f10f0a 0x36f441649a5934a 0x1adc4198db50d72) (w 0x26965ac8837134a 0x26946db80f11665 0x20d450749a585ce 0x1e12599c9a5022a)))) (q (q (q (w 0x82c59980e101e2 0xb9c4d28115065a 0x8141d883268f0b 0x1e14300881e934b) (w 0x2c2599cb59106e 0xc325acc4b50362 0x6bc41283c706aa 0xacc6dc4db58316)) (q (w 0x36ec09c8db50fc2 0x2e0c173832f070a 0x6d40db822900c6 0x1e163c2881f1666) (w 0x20b43f0cdbd1065 0x2ccc3c286b90d6e 0x256427b4785822a 0x7643198cea92b3))) (q (q (w 0x17ec2fa88311066 0x1a8c1874b338bda 0x36d63578ab89707 0x36f24f3c9e70d7d) (w 0x20bc3604db78bf2 0x6dc4e888390d4e 0xdcc1a7482f8372 0x343c1c2882f104a)) (q (w 0x2e52417c7851046 0x1abc5314db9870a 0x17dc6de4dbb8ca6 0x207c5998dbc9b8b) (w 0x20e45ca882d1b8a 0x20be4178837070a 0xf4457d82d118c9 0x343a599c83506e6))))))) (q (q (q (q (q (q (w 0x20be3c28823105e 0x36ec632c3851a1d 0x208c41c882f1066 0x34541e8482f8f0a) (w 0x31941b988351666 0x1e144118c6b104a 0x150437f43d1905e 0x185c35f47858c8a)) (q (w 0x2cce2378406905f 0x1afa632c69b0a11 0x182c3f04c6b8d4e 0x1a5c5c74d158bda) (w 0x18c1144dbd94fe 0x45c56f8a0a9b8b 0x4042844dc78342 0x35760cf8d5c9b93))) (q (q (w 0x332c55e8aad06c5 0x2ab64f0865086c7 0x332e08c806f0271 0x29fa6e5c40d1521) (w 0x37026e6c6a90c16 0x32944188dc18bf6 0x37461aa89ac9b9f 0x6e434786c71b9d)) (q (w 0x373e41b84bb0376 0x20840da81b90605 0x34546e74dd387a2 0x20040cf839a9bab) (w 0x20d46ea86bf0d22 0x36ec41c439b9b9e 0x6dc6878a15070a 0x36dc41983d11042)))) (q (q (q (w 0x1f82419c39b104a 0x207c4f385ed0c1e 0xe6c4128dcf1066 0xe6c5ad88228737) (w 0xe6e6e78d151b9e 0x1b823f0c51b0d89 0x1a6c275481f86aa 0x20ce32d8b40904b)) (q (w 0x1d441ac2bb155d 0x18ac2d888309073 0x13ac372897b07da 0x6ec0da881f0d36) (w 0x3541cd882b06aa 0x6d40dc82ff0606 0x165a0ddc3d11042 0x1b24347439b890a))) (q (q (w 0x279e230853e8b63 0x302c23b868513bd 0x345617683529a1f 0x20b26dbc4970b0d) (w 0x50a6e7c1bb1926 0xc8c4114dd580e6 0x6e40db8101023a 0x4f20dbc1bb105a)) (q (w 0x20040ca8dd301aa 0x208e13482d69003 0x101a0dbc1b71001 0xd5437248018076) (w 0x20c431982ff1ba7 0x6dc287882b1b82 0x6ec41681b50372 0xf444108dcf106e))))) (q (q (q (q (w 0x18ec3298ab6836b 0x18e42578680836f 0x6ee15289c88373 0xf460d884b50b29) (w 0x2862410c3791341 0x18c21f482b8c8a 0x1e5e1f18796905b 0x116a3c9c3e30f25)) (q (w 0xf8c2ce445b87c6 0x167607a89d287c7 0x2cc2418c6af19c5 0x17bc60348378bde) (w 0x177635485dc93a7 0x305250cc6b91a15 0x186c6464b318c1a 0x32362f78bde982b))) (q (q (w 0x2bd25b4c0f516d1 0x17cc5be4af58d6e 0x338e2f98c3e96fb 0x2ef2644c1971911) (w 0x1a4c2f44bbd8c1a 0xbac45545e58bca 0x117e230845e8bd3 0x31221d9c3b315e9)) (q (w 0x7144b748ab8d62 0x360c5c584da95eb 0x127c24c806513da 0x6d406c84370876) (w 0x14e429d844c9717 0x281e2cd8a069893 0x265a627c017189d 0x3ee07d837f15d6)))) (q (q (q (w 0x21ba575c6011999 0x17bc5034ccd8252 0x21cc6e888429a17 0x27ba6e7c5fb1b83) (w 0x9fc19980b717ba 0xc8c113830305fe 0x6d40fa82db1402 0x89c12d82fe93df)) (q (w 0x27be0fa82db13de 0xb6c4f7801d0605 0x27be11483150106 0x1a3a6ebc7c90ca1) (w 0x72c1814dd988b6 0x377625d89f89bb7 0x22846efc1a10285 0x19542ee4de18d2e))) (q (q (w 0x265a6f2c8951bc7 0x20bc5bd4de78da6 0xdfc4cb897b0d22 0x37ae0768b5c9bd3) (w 0x1b926f4cde91011 0x7d454f4ded88de 0x2c046818b8e9bdf 0x3d436086950d2e)) (q (w 0x360c6244b018a36 0x340e0da89f909be 0xc7a6f8c61716b5 0x174a6f9c333066a) (w 0xa0413f8a5194a2 0x37de20a85d09beb 0x12e45b84df98b36 0x304a6fdc4f5086e)))))) (q (q (q (q (q (w 0x1acc3524c1391d6 0xdf43724dfd8da2 0x9d45a94dff8c76 0x304c2ac89eb0cb6) (w 0x2c49b86dd0c72 0x8f2475c6d111d6 0x214a5a9c06f0416 0x3c07f4e018bfa)) (q (w 0x1eb42a94e038026 0x22e447d8e058ece 0x1ac426585089c0f 0x6240ca815a9c13) (w 0xb8c1914e0b830e 0x1c9c06d4e0d8206 0x10f2707c1b50e0a 0x3846207893b08f2))) (q (q (w 0x742709c25903a1 0x3c46604e158e96 0x385e33087029983 0xdcc07a8b570619) (w 0xc4c0e982d11aba 0x8da5abc0f506e6 0x18945594e19840e 0x18c2312c6af0bd6)) (q (w 0x1a242d785ab04c2 0x4400b87ec9567 0x16423fdc7fb002a 0x414707439b8736) (w 0x12bc2c94e1b8206 0x387e28584e49c3b 0x363a55cc3a91571 0x59c0b4829d04e6)))) (q (q (q (w 0x422139c18312da 0x363e190831f0092 0x388602880550a01 0x388e364854d0ddd) (w 0x10da48bc9170de1 0x12ac0084e258bf6 0x11842c24e278962 0x6d451f4e298b0e)) (q (w 0x2b1e0da8ac6947f 0x1c1244ec1b51139 0x6d40064705836a 0x1c260da8708801b) (w 0x1c5a4f6c1b513d9 0x6d43864717836a 0x1c4e0da87128e1b 0x1daa3b4c1b50ed1))) (q (q (w 0x6d43b2476b836a 0x1c460da87108ecb 0x92a3b0c1b50ec1 0x6d4551424b836a) (w 0x2f860da8be09547 0x25fa61cc1b51871 0x6d4616497f836a 0x2f360da8bcc985b)) (q (w 0x2fea5d0c1b51741 0x6d45304bfb836a 0x33c60da8cf094c3 0x221a385c1b50e15) (w 0x6d46c14887836a 0x6d60da8da89b07 0x36a628d850f11ad 0x38ae037820b047d))))) (q (q (q (q (w 0x802716c5151179 0x21f2717c7130eba 0x1e9a718c87b0bde 0x38d64f38e338eea) (w 0x1f2271bc7130ed1 0x11fc20b864f0e1a 0x38b271cc90113be 0xcb2716c6bb1b52)) (q (w 0x18242f14e3b9222 0x211a71ec59f041a 0x8da71fc8cf038a 0x199c33d4e4183d6) (w 0xcb410282549c87 0x3916348869d0daa 0x391e13882670cf5 0x39260e787130ea1))) (q (q (w 0x392e3b2875903fd 0x36ba726c6a713d5 0x36be3478be10a4e 0x502727c5490de9) (w 0x166c6824e5180de 0x1a9c35488f49ca7 0x4400a87da9cab 0x1132470c8e1002e)) (q (w 0xe1c6164e578e2e 0x10da72cc3c7079a 0x174a72dc499081e 0x140a72ec3230d16) (w 0x397e26686b90246 0x298a730c1c50605 0xbc11c48339066 0x1a7436e4e63847e)))) (q (q (q (w 0x6cc28985969ccb 0x9dc13a816c9ccf 0x39a652485e484ef 0x388608d8e210275) (w 0x1a8c34a811d0655 0x2a3608e8a8c9cd7 0x282e505842b0a01 0xbfc18080251c91)) (q (w 0x137c17e85b29cdb 0x13d2737c3f30bf6 0x39ce2a78e71881e 0x105420b8d8308b5) (w 0x258638489609ceb 0x39de12682530705 0x179a73cc1c905fd 0x39ee35a820f084e))) (q (q (w 0x1e5273ec0b71c1d 0x193a73fc5470a86 0x8145094e818502 0x395a509c327121a) (w 0x1adc4bb4e8387de 0x3f607e84ea92ef 0x2886181868b1441 0x10a271ec6b71c79)) (q (w 0x3544b74e8580aa 0x3a2630285e29d0f 0x3a2e2f1805f0bc1 0x17aa746c3f309bd) (w 0x7d418f4e8f8852 0x3a4e0fa822a9d23 0x395a748c2db1d21 0x105421b4e95820a)))))))) (q (q (q (q (q (q (q (w 0x3a6635786fa9d2f 0x1c1a74dc76b1855 0x101a383c331081a 0x18a436e4e9d8072) (w 0x345c2de46238c46 0x1e4c34746298b7e 0x3a8607581389d3f 0x502751c10309ed)) (q (w 0xe146dd4ea5823a 0x3aa652e831e9d4f 0x1b8a755c6af13d5 0x131470f4ead86aa) (w 0x3abe2628ae09c3f 0x3ac63ab825f0ec1 0xbfa57bcaf709d5 0x3646ed4eb39d5a))) (q (q (w 0x3ade27983249d6b 0x40457e4eb9906e 0x3af601281cc9d77 0x16b275fc4c109e9) (w 0x4e2760c25f04c6 0xd643b54ec3822e 0xe9c4804ec586ae 0x7d45ec89d09d8f)) (q (w 0x131435c89569d93 0x3b361f98a069d97 0x33724b3c70912cd 0x4145794cdd882a) (w 0x7d466e4af3883a 0x3b463a787649d9f 0x2f660fa8bd9063d 0x2c960808b25074d)))) (q (q (q (w 0xf2a769c3a713bd 0x1a5c1854ed58316 0x3b662a08ea89daf 0x32c62828cb10275) (w 0x3aa276dc0d712c1 0x7d41c68ec91d6e 0x354602f8d509d6f 0x10aa76ec76b0fa1)) (q (w 0x6f417f4edf80be 0x3b8e0e282fe9dc3 0x3b9648086891bed 0x16ba773c4bb09b5) (w 0xf12774c1c707ee 0xfb42764eeb86aa 0x3bbe02c842a9ddb 0x1bba01bc03703c5))) (q (q (w 0x13d2778c54b0c8e 0x3bce20a84c10a9a 0x8b277ac7110f7d 0x29da77bc1c1055a) (w 0x29de26482ef023e 0x3be60e383fb0b5d 0x3bee0fb841d106d 0x127c21f84650b11)) (q (w 0xfc460185889dfb 0xe2460d4eff893e 0x1d940f9870c9e03 0x3c16365897e9e07) (w 0x10da783c05d0851 0xcf40a44f0987e2 0x8043b087569e17 0xe3c1c487689e1b))))) (q (q (q (q (w 0x27864f08e809e1f 0x1c5a788c9d314c9 0x6fc7874f1387ea 0xacc03483c5045a) (w 0x3c5e01884ec9e2b 0x266278cc47f0899 0x96417f4f1b80da 0x3c7e45081389e3b)) (q (w 0x3682790c3851d8d 0xfcc4394f2381da 0x3c9e34185d29e4b 0x3a82794c0690879) (w 0x4143864ea180e6 0x3cb61c387649e57 0x2bca797c51f0281 0xa2c2e94f3183fa))) (q (q (w 0xb646124f338506 0xbfa612c2ff044e 0xb6c1e28a010442 0x363c00687328443) (w 0x7141f98a209e6b 0x287616c8a1c9443 0x7a279bc2ef14e9 0x166c4f74f398c26)) (q (w 0xfcc4a749ef838a 0x3ac179494f93f2 0x5be0c6816e85e7 0x28d434482fd0b5d) (w 0x3643864f3b93f2 0x3cfe0de896e9e7b 0x241c27a804b1cf9 0x8b27a0c0050976)))) (q (q (q (w 0x2f527a1c01d038e 0xa41164f458ace 0x40c08287169e8f 0x3d2e20e84f89e93) (w 0x300e1fc8c0309b5 0x1a3a7a6c6510ba5 0x10747884f4f8a4e 0x1dd43d3853c883b)) (q (w 0x3c46223853c8f4f 0x36ea7a8c5671a4d 0x3a0460d4f53876a 0x3d5e787854f1eab) (w 0x3d563e48f550ec9 0x136a7acc45f0b11 0x31242268f5b87f2 0x383430e8e569ebb))) (q (q (w 0x34d27afc1f516fa 0x24dc44c4d3586e6 0xcee19d82e49ec3 0x8a4116827d0405) (w 0x3d9602682289ec7 0x30127b3c37316f5 0x9141724c058752 0x1b1c3774f6983a2)) (q (w 0x34644774f6b8dc6 0x8ac12182029edb 0x7467b18e1303a2 0x1bc2121c5cb0d1d) (w 0x1bc27b7c6cb0b9e 0x1b4440e4f71871a 0x3dce4bd8ca506fe 0x7427bac6cf0d1d)))))) (q (q (q (q (q (w 0x1c2438987570ea2 0x3de61f7844c9eef 0x15341c689170c3a 0x12ec27c847d0872) (w 0x3dee7b6881c8873 0x8aa7bec9471105 0x3492709c2291c26 0x205447781990752)) (q (w 0xa2c1cb419986e6 0x1adc35988f4872f 0x18cc5a84d25865a 0x3e061c286f69eff) (w 0x21544308f4510d9 0xd74125877a9f07 0x18c27c2c25b0ef7 0x3e261828f8784c6))) (q (q (w 0x2d2a7c5c71305c9 0x1f921bacc2906ea 0x7241824c299a4e 0x149c78c4f8d86b2) (w 0x1c4c78786f30dea 0x19841db8a629e33 0x188c5964f8f8d5e 0x1c027c8c807165b)) (q (w 0x3a321b8c0ed06e2 0x1d640e84f938976 0x3e563b187950e96 0x384a7cbc0ed1345) (w 0x7427ccc68f0636 0xf8c22d874b0ebe 0x317662e85e487c7 0xf8c34785271f29)))) (q (q (q (w 0x3e621f1cf77017e 0x113422d87510a4e 0xf8c08187170e26 0x12ec2078431082a) (w 0xf8e0258465000a 0x3e56436893d10c5 0x1d747ccc715020d 0x241c1fa83e29f37)) (q (w 0x395a1f1c4bb09ea 0x137a7cec3f5081e 0x3e4c25d84dd07c6 0xcb4348898687c7) (w 0x21527becf7d05ce 0x36267be886d1b12 0x6cc7bec37307b1 0x3e7c4a388e49f3f))) (q (q (w 0x2ff449e88fa9f43 0xf4c36a899e9f47 0x3e8c4744fa58616 0x3c621f1cf9307c6) (w 0x3e5c4374f198e2e 0xc643b24fa39012 0x20747cb88828633 0x307c4cb8f909f4f)) (q (w 0x34d47b04f919f4e 0x3ea619c868e9ec3 0x215a7a3c0211e8d 0x6ac1b84fab9f46) (w 0x3eb61d1832a86e3 0xdc61b889471039 0x3e8a7d7c6d11a75 0x188c58e4fb186e2))))) (q (q (q (q (w 0x3ece10b85e6963b 0x1a443638c170655 0xe641cf82549f6b 0x2bc27dbc6230656) (w 0x34d41f184d901aa 0x223c68c88089f73 0x746084fb99f72 0x74012822c9823)) (q (w 0xab476e8e809f77 0x11fc1438f411f76 0x3adc1c686f51d52 0x2ffc5fe84bb09ea) (w 0x3e667cc8c2c9d03 0x258402580b71f76 0x2ff45ff8e811f7b 0xf8c05b80051f72))) (q (q (w 0x241c25d84f50096 0x22c03680609f73 0x26e617389b89f7f 0x3db47e0c37f15e1) (w 0x6847a84f6d903a 0x3db461988130fbe 0x188430f868e9ea3 0x3eec1598f509f87)) (q (w 0x136406a8f411ea3 0x3ee61f18fb91ec2 0x223c0a6859f0c49 0x6545e7816904ee) (w 0x7d437188910c56 0x3e8c40486d11a6a 0x13d420680d51132 0x3e42312c1eb0976)))) (q (q (q (w 0x3e467d386d10202 0x12ec7d1c37315d9 0xbd47dc83e309b2 0x3f1e02589609f8b) (w 0x193c37b4fc989ea 0x39f27e5c4470d92 0x147e284db004e 0x241c25d84f50096)) (q (w 0x3f227e2c2f507c6 0x3f2600289070976 0x3f367cf819f1b41 0x3f3e0df83590609) (w 0xc1411683bd14b9 0x3f4601080290606 0x1476dc0d91db5 0x11947e88f189fa7))) (q (q (w 0x168278cc4df1f9e 0x1c4c3b28c2d06b2 0x147de4fd18e1a 0x3a045ff80b70096) (w 0x3f141f1886710ae 0x3a0648384bb09ea 0x3ef60df825b0609 0x1bcc23f86c90899)) (q (w 0x144b04fd58dea 0x223a7ecc04b1faf 0x1dac7ea4fdb92f6 0x1e9a7eec2a7077a) (w 0x1bcc37a86c908fe 0x1054101822a9fbf 0xe3c3b287590862 0x3f6c5ff8fdd1fbe))))))) (q (q (q (q (q (q (w 0xc040e281bf06aa 0x147e482df0606 0x2ff448384f50096 0x12ec26e84df08ca) (w 0x91c1c88fca9fb7 0x1f4420a89091f3a 0x25bc38b81c5037e 0x13d402582db0206)) (q (w 0x137426f8465120e 0x147ed8fcb8976 0xd544bd4fdb97fa 0x3c64182888f1fbb) (w 0x3f6c00181c307f6 0x12c00284dd09be 0x2ff448384bb09ea 0x3e7473a85b09fb7))) (q (q (w 0x35c25d83f307de 0x16cc5f6822c9fc3 0x149c3478e75038a 0x136c21f84610a7a) (w 0x26ac09c80631fc2 0x1eac06a84bb1012 0x3f425f6cd830f8a 0x2fb45ff8a1503da)) (q (w 0x12c080800505b6 0x2ff448384bb09ea 0x3f4c74080d701b2 0x13d40258e811fb6) (w 0x3dda5f6c9070976 0x3eea740c02707e6 0x6ee7a088050376 0x7d47bbc47f0c9d)))) (q (q (q (w 0xb84365831f0dee 0xf8a37bc2470722 0x6ee7e28bed0376 0x20a27e2c0051cf9) (w 0x3f2a7c4c1c51f12 0x3f464b78fcb8386 0x25ec3118abb10f5 0x3f6e1aa8abb8366)) (q (w 0xb7c1818301038a 0x3f6c1824fe39f92 0x137c7f181c307f6 0x3f0c7e54fdb8976) (w 0x12ec7ed82db12de 0x6cc09c4fcb800a 0x8b45e88c8c9fb7 0xfe47ed80631ec6))) (q (q (w 0x3f6e0e28dc10f8a 0x3f8e3118ca710f5 0x329473286911f6d 0xde41bb88070c66) (w 0x2aee0d98fe31576 0x36438487571fb6 0x12c06a8d8301ae 0x241c08084bb09ea)) (q (w 0x10c420a8f629fb7 0x3f2a7f2c7090eae 0x373a7edc0051fb6 0x6fc4844dcf87e6) (w 0x1b1c370490985b6 0x7d422d8fe78d1e 0xd541ae825b044e 0x373c37b890905fe))))) (q (q (q (q (w 0x1de47ed82db1f86 0x35c6c1870d0fa2 0x12c0028fcb01b2 0xeec48384bb09ea) (w 0x170a7e5c1bb17da 0x67c6534fdb8c82 0x3f447f4c62310f2 0x24227f5c8df000a)) (q (w 0x147c09d4909838a 0x8b47f7c0631fdb 0x242417f835d04b6 0x1de47f482db0dee) (w 0x204c38687d11356 0x35406c80d71b06 0x6ec7e588df1fd6 0x134c35d8bed0776))) (q (q (w 0x12c080800509de 0x6ee48384bb09ea 0x2fb613e8fbd0ef5 0xc14114822d05ba) (w 0x137c0e180210606 0x22c0304fbd8976 0x141c4818f629f97 0x41c39787330ece)) (q (w 0x9426d8b910a76 0x147a0801d004e 0x12ec27a804b17fa 0x27827f5c907016e) (w 0x7d429d86f508fe 0x8a426d8b91063a 0x7401380251f76 0x141f18feb1e82)))) (q (q (q (w 0x2ff425d84f5120e 0xccc37949e18376 0xa1c37a4feb8d96 0x2efc1ae822b1e1e) (w 0x1e444bf877f0862 0x14ec29c8bfd1892 0xb7c180840f1fd6 0x140e181bf1f92)) (q (w 0x12ec26e84df09ea 0x3c647de8fc89fe3 0x13747f8830305be 0x13d40258bfd000a) (w 0x1476d89070976 0x241c25d84f50096 0xd7412d82269db7 0x3dda78cc38d063a))) (q (q (w 0x3a4450086f503da 0x1bdc48482ff1e32 0x360c38687d10ef2 0xb6c0818fd101b2) (w 0x2ff400289e11db6 0x241c25d84f50096 0x24f452041bb8376 0x6dc49046f79106)) (q (w 0x3dfc31188ef11ce 0x31ba0dbc3ed0dee 0x278630286530b3e 0x21ec46d8f4511dd) (w 0x140e189609db7 0x3e641164f198096 0xc0c16e8fd90042 0x6da78cc04b1e32)))))) (q (q (q (q (q (w 0x6de0de81c5082a 0x13d40258fe509bd 0x8b27bbc9070976 0x3ddc010822917da) (w 0x6dc181830505ba 0x13d426f80051e32 0x3b6a0dbc9070976 0x1a3c2cc83ed1646)) (q (w 0x7140de84bb0a4e 0x1e8420787629647 0x2c8c5f6c4650a7a 0x1e443cb4b23800a) (w 0x3dde20784151e33 0x103c7bb87911ee9 0xb7c59183029eff 0x13d426e84df036e))) (q (q (w 0x24f447441b78976 0x186c47d88291647 0x6de0dd83e3036e 0x21ba7cccf8710e5) (w 0x2ada7dec80706f2 0x3ee47ca4ab78c46 0x10c47404fb98376 0x36247d54e81882a)) (q (w 0x3f267b088569b13 0xada788c4411e21 0x3f4c0db4fd1813a 0x241c25d84f50096) (w 0xacc230871e9fcb 0x947dd843f1ec6 0x3a0426d8f41003a 0x1425d840f082a)))) (q (q (q (w 0x3fc605b8fd68e3f 0x12ec7f9c4f50096 0x2dc38f4ff5920e 0x12ec27a804b036e) (w 0x80a38fcfe5120e 0x103c20a844d0ebe 0x8a40f58d889fef 0x6ec7fa801d004a)) (q (w 0x3f944838101036e 0x1e5c7a741b78e3e 0x137c0e284651f3a 0xb6c7e1896f09ba) (w 0x10fa38fc4150976 0x3f965008d898446 0x1ed429e838708c2 0x71473a868f0a4e))) (q (q (w 0x13643d582db0976 0x89c0f687649feb 0x7b4142828c9ff3 0x1b340da8c2d0716) (w 0x136c34783ef1f3a 0x193438f8ff51cea 0x12ec7e1840f082a 0xb6c38b87d10e26)) (q (w 0x1ed2326c1bf038a 0x3fee2938ff58672 0x25ba7fec37907a9 0x1c7a7ffc0d90386) (w 0x193238fcfff0e26 0x193608181051ffe 0xd641ab8c2d1ff1 0x3f0c32682db05fe))))) (q (q (q (q (w 0x1c4c38684bb05b6 0x193608181051ffe 0x1ed4230833f1fc9 0x1eac26c85270a7a) (w 0x280413f822a9fcb 0x113436681b503da 0x3f9426d843107de 0x103c16d84bb037e)) (q (w 0x96c218822c8d9b 0xce47fd835d09b6 0xb6c25d86cd05fe 0x3f967bc84da8d9b) (w 0x3f0c73a86cd0d1d 0x1b363bc84bb05b6 0x3c944218bf31f0d 0x1b340e283f313f2))) (q (q (w 0x1c5c3e284bb0c9a 0x41438f8fff0e1a 0xa24044464d8206 0x1936002864c8113) (w 0x23bc47385671295 0xeec7dc46cd8c46 0x23944a388608e3f 0x3e1e19f868e8ef3)) (q (w 0x3f344304fb9863e 0x30044334fcd911a 0x19347a083e29803 0x6dc48384bb09ea) (w 0x1c7c26d4ff98376 0x19341f18ff9004e 0x6dc0dd890709ea 0x359c436471f8976)))) (q (q (q (w 0x3f247e6819f1f42 0x13bc26986bb0e3e 0x3eec15280d50202 0x13d432683e31ff2) (w 0x12ec0db81bb120e 0x74013843f092e 0x13d432683e31ff2 0x12ec0db89070376)) (q (w 0x129c15983608e3f 0x14a43bf879f0682 0x2fec5e487c50f86 0x103c21f825d0c62) (w 0x2fcc34184bb09b6 0xc6c38f8ef9179e 0x8a426d81ed063a 0x7401380251f76))) (q (q (w 0x13d432683e31ff2 0x1425d81b7120e 0x3f0c7bf41b78376 0x14e438582f706ae) (w 0x10b41f7822d0b06 0x13d402580050862 0x2c8c47d42f78976 0x14a626f8d831892)) (q (w 0x12c00282f709b6 0x12ec27a840f120e 0xb7c1238f7e85ef 0xfbc25d8f9d1fee) (w 0xb643578fac8c9b 0x3f0c44988f110fe 0x1425d864d11f6 0x40c7e18f9c8c9b)))))))))) (q (q (q (q (q (q (w 0x1425d864d05b6 0x19361f7804b0202 0x8ac32685390b05 0x241c27a8431085a) (w 0x193617b84bb1202 0x1c7e40c8faf1125 0x137c6c18c4911f6 0x1417b864d09b6)) (q (w 0x13d420789070096 0xf0c38542f78976 0x12c002842d0b0e 0x12c00284bb0a52) (w 0x368c26d4529881e 0x14a625d85290c9b 0xb7c7bf8fa90601 0x1e7e25d8f771f3a))) (q (q (w 0xb6c3578fad10fd 0x3f0c44988f105b2 0x1e7c26f4bc991f6 0x14e429d8c491b06) (w 0x19346b3c40f0976 0x1417b85291792 0x241c27a804b0202 0x223a17bc4bb1202)) (q (w 0x6ec17b45299fc6 0xce472c42f7836e 0x3ddc3c885810d1e 0x3f0c207843f1efe) (w 0x13d47ca8f910636 0x3d0400e80250452 0x6ec00284bb120e 0x13640db853b0a72)))) (q (q (q (w 0x189219cc2f707c6 0x8a425d8f951f46 0x13647a0801d004a 0x6ec19c82f707c6) (w 0x3e544c3893e8377 0x12ec6d284da85ef 0x6ee0dd81b70673 0xb7c38b87c51f11)) (q (w 0x137c181853b07f6 0x18960e2800509ba 0x14ec26c8f991085 0x18940028d830f8a) (w 0x12ec27a89070096 0x220c0d58a228c4b 0x36ea326c623103a 0x18944fc4a238752))) (q (q (w 0x18960dd84bb036e 0xd041b083c30b0d 0x1dfc101831d017a 0x1efc3e287390eaa) (w 0x2f2c5e88bfb08ee 0x166c12e827d0096 0x2f3c114868b0d06 0x740128f431df2)) (q (w 0x1429c853b1e82 0x18941f181bb036e 0x2f625d84f5120e 0x27e20dbca2310c9) (w 0x2f625d81bb017a 0x21ea0ddc4170f3d 0xd8649e820397aa 0x2a645a843e38a82))))) (q (q (q (q (w 0x11de319897b06aa 0x23ba312c0410879 0x137c1f683e308ee 0x105c7ce47558976) (w 0x124c381479f87de 0x105c5c54493830e 0x2a6626d8c491b06 0x23f25c5c3e30179)) (q (w 0x1b742548bc98da6 0x2f2e0d68e1d0b26 0x17142eb860511e9 0x8a415381bd0ca2) (w 0x1f3c02480410456 0x39fc3c884f90e1a 0x23ec25d83ef0f3e 0x141f685430a8e))) (q (q (w 0x23942a38a9911de 0x23bc40e86331796 0x36406b8b8b11f6 0x150400284bb0eaa) (w 0x1ea47884755817a 0x18c45e387c30a8e 0x20a42958fcf17e6 0x2a660e284bb09ba)) (q (w 0x3d925c5cbd510f1 0xfcc6e04da3808a 0x12402082289b4b 0x1d526d1cda309f2) (w 0x11dc47447559b4a 0x137c1f684650f4e 0x3c542534dc189ba 0x1946d1843d05fa)))) (q (q (q (w 0x1d9c6c1879d0f3e 0x35c25d844d0f22 0x1a441598c24894f 0x349c65283850ff2) (w 0xbec17c81150342 0x3f0c474887f0de2 0xbe6310861d11be 0x129e00283ef094d)) (q (w 0x12a465286d30ff5 0x68469385930fea 0x15043fccb110f3b 0x3fbc21f4c25817a) (w 0x21e44098115032a 0x13bc26986bb184a 0x136c3d3845d08c2 0x3542a082f9094e))) (q (q (w 0x15242a6854f1b82 0x12ec0028755017a 0x11345f98f5a85f3 0x368c06c80d70e2e) (w 0xbe40e28a9917ae 0x12ec3aa854d0a9e 0x226217cc0bd000a 0xf8e1f184a78c9a)) (q (w 0x3ef444a81151575 0x25ec25784a90da6 0x6842948593194a 0x1d563198d288c9b) (w 0x193446d888d1026 0x36942a083e30a92 0x239217cc0bd05f2 0xcc20543e39716)))))) (q (q (q (w 0x1acc1d18b788817 0x2a6643d888f0c9b 0x10f255dc0630455 0x40c3824b8b80ca) (w 0x14f45f687a109f2 0x40c06147a188ca 0x369608184f8984b 0x152473f870d0376)) (q (w 0x137c29584650f42 0x36b47e18fff09ba 0x19420ddc4bb05b6 0x7d474885d70516) (w 0x14b43478e750f2e 0x1f4425d82db088e 0x1a3c19f87b4888f 0xb6c50085d708b6))) (q (w 0xbfc7fa868e8f43 0x1e840fa822308b6 0x11f423c8481087a 0x1e863d982db0aa6) (w 0x35c3898d83088e 0x4478976 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1148555359906676919),(5,140204243165391),(6,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,85771705958532),(27,810742502202318997),(65,1491011),(67,515044718053547161499015979150),(68,1216014784571498502),(76,549707644132965457773498335366),(77,1648386740299874343),(94,4464580491881843695657),(99,8707908164912011411631),(103,1108005919353659542),(104,571992890830938144),(116,117110606307475),(125,14295670941),(126,959382182505652357),(144,1117010915222388856),(146,106115154387079),(183,436884902143926289),(184,7563957791726800871560),(204,8412715202843851604068),(209,106115624304785),(218,1182075622925584638699248678375628351238979588),(219,1148524019931988020),(220,127558449995952),(221,2028476195269904085025486669160468),(230,10773132750418941878276),(231,10773348923201055662084),(232,400220582430492951235215441899464352120836),(238,99517413433477),(255,10846928735012546469894),(256,10847144907794660253702),(257,1148543264204030006),(272,2398355985748178935849),(280,58337681405923517195878537),(289,4501505510174120886311),(293,1806001728584532012),(296,8781695134059420057773),(309,12148154541),(313,70730351522486796139282580),(315,1067448230181314708),(322,30239925592079),(329,68009752131199995640807559),(351,1053948428160475281),(357,69825498669118),(370,14905230450026009223186),(377,846764701413154949),(379,1125969182786584628),(380,36573843357969764571324457),(396,262474118076966323544475885574),(403,104465886920854),(407,1107989974220185750),(412,436900847076171861),(413,14905252968024146075666),(423,12953567420),(424,9076770979996205965462),(425,9224227824150620029085),(432,140202631528502),(433,1148546560793419936),(434,1053948428361777309),(436,1053946228801650845),(439,77077654945958849548648596),(440,1026926830060634238),(442,9408947485158948716701),(445,140202431103133),(459,11732696745459514335290),(461,123709555335328),(462,1148546560793501868),(467,69825297276990),(473,1148544911525994671),(488,123709958062225),(493,80273342496835),(497,1008928370778177590),(498,108311694327940),(499,109411205955716),(500,116008275722372),(501,124804368744580),(510,11953940565911115702276),(515,116561924366468),(516,125358017388676),(517,98967322140813),(526,4464575992130507022343),(527,12027736550504854511622),(532,117661570228358),(533,126457663250566),(540,8275537583775058351720477103677462),(546,123709957996701),(547,94293894503301804069900467377511025463784953689980932),(548,8191286718315256610966),(550,15053020595190753755202),(552,112709740839044),(554,113809252466820),(556,120406322233476),(557,224307217989731),(559,468429892288651341),(561,1783486482179801134),(571,125907235151892),(581,1121520015226618004),(585,631424986976067851716553605270),(593,436895898266763281),(595,139646432968758),(616,92918800089233),(640,999917878962077846),(643,3285287),(646,136904768807128),(660,1026908682682105910),(661,52232909922324),(665,16711852215),(666,544991084745760809),(682,311992929939422362203222278210),(699,9371954918370892693659),(718,99515802632276),(720,571992890830938160),(728,572011034853392434),(732,1049447026616762533),(748,549493036112338997),(749,77078245421935184387170482),(750,1121527164670107874),(754,1071984270166769830),(756,125906229469331),(785,235),(786,468418346409451527),(787,15436906723),(788,71335183677961894102401192),(790,200118431940684),(791,200118431940652),(792,200118431744044),(806,140202632290487),(807,1648378493358686254),(808,1648386740299874350),(819,1144045712428351662),(825,1126028012900810912),(870,8412728702094170439780),(871,1819523526945357882),(891,819724407118798902),(895,140203706269886),(896,68915708509049480019157140),(898,1751936540138848260),(899,609126650398519927660924878935),(900,1769950938648330244),(901,230282539526695494737429979142),(902,1787965337157812228),(903,414377898519330836),(904,1751958533056086060),(905,1823994134176776196),(906,3318039),(907,1842008532686258180),(908,7748447747163028619411),(911,17113636928),(912,3350797),(913,32039854985043496312889349),(916,3252501),(917,3350805),(918,3186967),(920,3252503),(922,15839232179),(923,3350807),(924,3186971),(926,3318043),(927,3350811),(932,3350817),(934,3219749),(935,3252517),(937,3350821),(938,15369511069),(940,3252519),(941,129754452705332),(943,3350823),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(951,3285297),(953,3350833),(954,14794766178158820032578),(956,1008912427859574836),(957,3910998007541573992492),(959,3350845),(960,3187007),(961,3350847),(962,140200484135007),(963,3252549),(965,3252551),(966,3285319),(968,14942340130748496445506),(969,218259904036963),(970,14610298737421724516418),(971,222108194734179),(972,8634116662475879710870),(973,1801509128435875898),(974,1013431975640072208),(975,262470492369558261266127536146),(976,555361760265523400602581351929494234374185),(977,3219805),(979,32040076413534073967444034),(980,3318109),(984,80273342496875),(987,3285359),(988,756685010740740136),(989,1026900988382969956),(997,954843394345042004),(998,864771401797632064),(1001,1143994578694602878),(1002,963850593599782998),(1003,819735405523927094),(1004,1035908187637710950),(1005,1008886589873487968),(1006,810728206269186100),(1008,16712007893),(1013,140200484724847),(1014,657604719426961424),(1020,557140120588149747039496339497),(1021,981897982155816976),(1024,116561924366501),(1029,1031424932129874068),(1030,14698610901),(1039,2048061),(1040,13758898333),(1041,7084401001952498221200),(1042,138003005079700),(1043,9076622340864584368191),(1044,3984965149811403989012),(1045,127557308375149),(1046,75323526479940),(1047,16712122537),(1048,17114800359),(1049,9408947491756018483389),(1050,7674633757517434462344),(1051,544992186539229222),(1052,936844941103202449),(1057,3984965149812410720297),(1069,3837377668281373466660),(1076,1013432525396541492),(1080,9076798003793396162710),(1081,3837377668281373466665),(1091,2150098844208105591415719610859524),(1098,981897982156210240),(1102,2150098844208105591415721020260358),(1104,8412530547011919970441),(1105,981901280825409620),(1106,1117012568181407864),(1108,9408965480865357799581),(1109,1148546562739855541),(1110,8560329705973257527462),(1111,1130525566757953671),(1112,1013396237888684168),(1113,8560329705973257527465),(1115,1116972980930379896),(1117,8449545640046664949916),(1123,9408893419422357889169),(1130,981902380337037398),(1136,1008926177124515936),(1141,1148553160212357220),(1148,1071984270032773325),(1150,1144034165945630846),(1152,56631157776466),(1153,463924093772251215),(1154,846776247090651269),(1155,51682885672982),(1156,172881056005563541084963187352185109266436),(1157,56631157776406),(1158,9408893420521936748694),(1159,131401304367238),(1160,1071984270166614182),(1161,140203706269907),(1162,1035926876180766772),(1163,572017629976780822),(1164,128655814000800),(1165,138003206545556),(1166,129756869337236),(1167,34088551882774),(1168,2089196),(1169,9371810785588281720979),(1170,50583374045204),(1171,17114521813),(1172,10134519894),(1173,130304208306228),(1174,130306355789908),(1175,2023660),(1176,123709554868360),(1177,128655814025388),(1178,495453140528439366),(1179,2089148),(1180,123709354033333),(1181,51682885673030),(1182,2089189),(1183,105561572802624),(1184,92367433269288),(1185,1148553160883421371),(1186,977373484559269928),(1187,17114341557),(1188,1013428673481703560),(1189,1148546563343892652),(1190,140200014823574),(1191,468429892758446116),(1192,140200014921878),(1193,127558718603460),(1194,968378385771675798),(1195,135255031472338),(1196,572017632124526614),(1197,17114693820),(1198,572024229194113079),(1199,8412724170455587283040),(1200,2435213424755130548228),(1201,855770251199168654),(1202,9999908916),(1203,3173137230899041058820),(1204,1053948428160475305),(1205,106115489931424),(1206,999885439275024526),(1207,30240126828564),(1208,16778108989),(1209,136905774579798),(1210,819737051435286580),(1211,1040432131183288470),(1212,1116974629257904180),(1213,1876156),(1214,1143996227424780340),(1215,262470492037476332793191841836),(1216,140203773141181),(1217,16711876791),(1218,103366241001619),(1219,16778797237),(1220,17114341552),(1221,14430150804),(1222,1148522370866495638),(1223,572008835561603134),(1224,855784545856962695),(1225,136901949841586),(1226,468429891147554852),(1227,16778698909),(1228,972863841108033671),(1229,103366375415956),(1230,1842001935952134150),(1231,1053947328648847525),(1232,1679548),(1233,100617461932180),(1234,100617059377302),(1235,1148546560659218604),(1236,810736450055700532),(1237,88521222914112),(1238,1540205),(1239,47834460618772),(1240,1013428677844189334),(1241,9261373529272213880982),(1242,130857454837968),(1243,116010759012502),(1244,1148518522441482390),(1245,1107986124788383795),(1246,46733808001044),(1247,17114800344),(1248,1144045712428294318),(1249,1126021967331434643),(1250,106115624149152),(1251,968374537145335958),(1252,12953452701),(1253,32989040254996),(1254,88515048603696),(1255,571992890495336480),(1256,571992890495352870),(1257,544992186538844167),(1258,972865490979455109),(1259,628941247698974383220416757902),(1260,9076816018191838306482),(1261,45633759518740),(1262,105007051849766),(1263,572010484829143110),(1264,140203236565190),(1265,274854729019115366590001463342),(1266,572008834085085206),(1267,1567303803656110161),(1268,53332622712849),(1269,140204243271902),(1270,262468981064678267941168398340),(1271,262474724200294771623815618598),(1272,128655545508014),(1273,77078097870495644843958422),(1274,32989040255012),(1275,100617461989524),(1276,55531511914578),(1277,572010484829167686),(1278,1126021967331868829),(1279,1044961022799618212),(1280,34088551882790),(1281,128655545450653),(1282,2089021),(1283,3837386693623106936873),(1284,628940642424331266672850813070),(1285,67103352950438941372235908),(1286,3984965149814021595204),(1287,9076852027195365965972),(1288,3837377660034230853670),(1289,77077654932443652016119958),(1290,571992890495377446),(1291,869299194305052829),(1292,7969961830873688367239),(1293,69822679752751),(1294,98417364082708),(1295,97311141625888),(1296,454910295165706260),(1297,17114652865),(1298,1148555360443678935),(1299,1026926273861558336),(1300,1044961022799618244),(1301,8486452634044358377606),(1302,130857454665901),(1303,140204578291884),(1304,954849442665644116),(1305,609136020532996765652402487430),(1306,55531511914516),(1307,8191210155471317213334),(1308,468429892288561160),(1309,67103352950434537419497510),(1310,1026919676791791668),(1311,314473646127153998484904353836),(1312,1026920776303419446),(1313,1148547662855143593),(1314,7563885732483294199953),(1315,103366375415972),(1316,8634116660276118233255),(1317,105011884277870),(1318,53332488224785),(1319,67623992074260),(1320,4058752127206357917734),(1321,554002134774620228),(1322,127558718603428),(1323,382843355278901268),(1324,99517749108884),(1325,1044961022799356068),(1326,69825297104947),(1327,436895898602676292),(1328,144296838723723621971026709771024144056324),(1329,140204243271870),(1330,47834460635158),(1331,30240126844950),(1332,8560320698775009263749),(1333,846764701413179539),(1334,74355948493288903081893908),(1335,7674624745369370738828),(1336,1031443076219043973),(1337,9371909852130196578344),(1338,7748434238013413949587),(1339,117110270566547),(1340,959367336481177747),(1341,113260906021007),(1342,8523260544995784310824),(1343,136905708339413),(1344,16712007895),(1345,100616052572296),(1346,16712007911),(1347,936841641964216462),(1348,986391683225854100),(1349,7010483410271739207822),(1350,999917878962200759),(1351,292766963879641105),(1352,83018967040070),(1353,16712122581),(1354,118761551708317),(1355,16712007905),(1356,9408866420359413891126),(1357,8302007728900203405472),(1358,972895731307806868),(1359,56631627538470),(1360,486445941139071012),(1361,14647138180723541983236),(1362,130857454641328),(1363,4058752127208035762198),(1364,16712122597),(1365,9408893445811710894240),(1366,311994441502525245713119985710),(1367,7674638264415596716168),(1368,136905708282069),(1369,13429698115552707969092),(1370,468429892288282644),(1371,140203705950380),(1372,1148555360443572417),(1373,617050326775963686),(1374,106115020202144),(1375,8412580035474758303764),(1376,1026924081684324520),(1377,1107994922022486151),(1378,6936754985170774499476),(1379,314470321470415540720478142508),(1380,468430991665971238),(1381,16711999704),(1382,9076870068535266418854),(1383,1144039658134085701),(1384,972877037261029509),(1385,1121524412534521910),(1386,8412525992279229759508),(1387,8412525993378942713876),(1388,1013428677844263072),(1389,74357424264358147099336872),(1390,9076838540034976899143),(1391,118757994446981),(1392,118761551708293),(1393,136904701681880),(1394,103366241058973),(1395,869299193432563872),(1396,8781474434586324025489),(1397,126455112474729),(1398,846776241452892228),(1399,9224218770766104657956),(1400,6936791004618186072132),(1401,3837386685925653004295),(1402,454893802491289620),(1403,64383048193579887799058468),(1404,846779545021554836),(1405,16779092156),(1406,56630687973398),(1407,106115020095636),(1408,1121524414615560360),(1409,124807187701924),(1410,140204511650014),(1411,124806717800596),(1412,118211795779765),(1413,1013428677173018784),(1414,8302021240249378193558),(1415,1040457422433992870),(1416,468418346275381265),(1417,1040432131183132807),(1418,8191210148874247389329),(1419,125906229543045),(1420,140200014921903),(1421,1107986125795221654),(1422,1130504123932049558),(1423,468430992873758767),(1424,1040435979809628310),(1425,17113636964),(1426,6752255998341136670743),(1427,1035933473250533440),(1428,999899734335553686),(1429,869295345141809302),(1430,1148518522441531542),(1431,6936718953624775065733),(1432,127005338443912),(1433,130306356584580),(1434,15839232123),(1435,1148546560525000885),(1436,1148546563343655089),(1437,532369531816794499237045960839),(1438,1053966020816273580),(1439,56630687997974),(1440,128655814009006),(1441,104465886789671),(1442,9076870068535266418886),(1443,9076838540037124833391),(1444,106115154362518),(1445,1148553159809417388),(1446,17114259637),(1447,1130533264211607716),(1448,129757741613220),(1449,1044935730206638215),(1450,9408947491757964509356),(1451,117110941851817),(1452,1013406682913554568),(1453,16712007863),(1454,135802303979668),(1455,1144039658134380649),(1456,1026920778719633462),(1457,1026937271394050132),(1458,7785350250756039655556),(1459,123709958062287),(1460,972894629648187524),(1461,1026919679208005684),(1462,64383048193582087023665250),(1463,869295345209041056),(1464,117112082432069),(1465,103366241173637),(1466,8634103153326130790560),(1467,382843355748802580),(1468,140204243140798),(1469,125356943515816),(1470,495452590638030889),(1471,1031427681311695017),(1472,1148555360442638431),(1473,116010624778388),(1474,14698602653),(1475,968371786755506323),(1476,118209647976595),(1477,468418346409598983),(1478,34088551628819),(1479,117110136520868),(1480,53332421550148),(1481,572010485097603104),(1482,17114521790),(1483,140202632470718),(1484,106115690905654),(1485,77078171589914098054824056),(1486,45633893752854),(1487,1540283),(1488,3910984495093021786156),(1489,17114521793),(1490,9076798003793396162695),(1491,1117015317564457080),(1492,123709554868372),(1493,247725470047715335),(1494,1004420928631717972),(1495,1148524020469465248),(1496,118761551708181),(1497,125358017388685),(1498,68916630976868551216070813),(1499,441397847553171511),(1500,972895730905170070),(1501,69827176046639),(1502,1062978170423419037),(1503,69825296998447),(1504,91883048187080092137390096),(1505,8523702334),(1506,972895731106496695),(1507,4021795574921199894572),(1508,1144052307887489150),(1509,9372008962666469236862),(1510,32038895664264827462058000),(1511,3984965149810598518789),(1512,200118431744049),(1513,140204243214558),(1514,17114579127),(1515,58830852235300),(1516,3837386676580274069545),(1517,247725470584791078),(1518,468430992672219143),(1519,486445941273698340),(1520,262473817100029646078455365636),(1521,468430992672809039),(1522,1148555360443490494),(1523,17114521783),(1524,1148536115364888630),(1525,3837377684772437008389),(1526,262472305979671138888768331842),(1527,1148545463832150192),(1528,486445941273698372),(1529,468429892825489444),(1530,9076766462650871070886),(1531,968378385771675814),(1532,99516809453716),(1533,4021732513529488326700),(1534,8523702366),(1535,69825297129531),(1536,69276413722676),(1537,3837377684775725842509),(1538,140203236507841),(1539,468430992873545735),(1540,1125957088226066500),(1541,572024229395554336),(1542,108312969494662),(1543,468427692124020744),(1544,468396903785209861),(1545,1026940575633997924),(1546,15053034108739421585474),(1547,105011884277854),(1548,58830852235332),(1549,69826370846779),(1550,1040435979809603750),(1551,17114243245),(1552,932341890627543180),(1553,127008023109777),(1554,26297162090371741957390355),(1555,9076653868811559428119),(1556,8302034731253358821392),(1557,1837529677708247086),(1558,14905446628855839596585),(1559,571992890025566240),(1560,9076843046387410460847),(1561,17114243229),(1562,53332018831392),(1563,116004651442244),(1564,21103644601263457654040081686669410348),(1565,15839232187),(1566,9408947491757964665004),(1567,468430992873914404),(1568,3837386668332527419400),(1569,1130539859737935992),(1570,463926292258414633),(1571,105011884048467),(1572,123314344747336099095494722),(1573,16778756269),(1574,1126028562186805422),(1575,8634058124478226407589),(1576,8634103167071704154309),(1577,77078097870501145153880262),(1578,122408425186410819356295234),(1579,119688342092277903713206338),(1580,572024777003687974),(1581,53332622827552),(1582,70126220825214540153864254),(1583,68010268680582949835636886),(1584,128655813984433),(1585,138000857333908),(1586,9261373532570748764310),(1587,609136625549340423124380074134),(1588,7674633752568625479820),(1589,17114800360),(1590,3837386668332997222436),(1591,9408911461862038323398),(1592,7564011834922329342097),(1593,2089165),(1594,936844940499099788),(1595,140204511772847),(1596,140204444549336),(1597,468427692862636064),(1598,130307430326404),(1599,468430991464718404),(1600,3837386691975785865248),(1601,463906499438460975),(1602,463901001544548359),(1603,468430992672694351),(1604,515041091276020755919761637440),(1605,1765480330611507246),(1606,544994935452770340),(1607,7674638256168252850309),(1608,1148538315999994054),(1609,2040023),(1610,1121524411594997800),(1611,727939573918184966781059522583),(1612,103366241173661),(1613,67102983767830900373586054),(1614,68010157747887788702957702),(1615,122604070322238),(1616,1031427680908943508),(1617,16711950519),(1618,2048229),(1619,128655813959840),(1620,1035920279111000104),(1621,16712122593),(1622,99517077823528),(1623,117661771554950),(1624,4990042280206309504228330138943636),(1625,609136020865042665328319053961),(1626,1044961021390258340),(1627,9076770962401871954055),(1628,1067410293070250052),(1629,9076798002144061571255),(1630,1148553160614748350),(1631,1540269),(1632,972877036052947077),(1633,136905708314840),(1634,972895729294057607),(1635,14496702599),(1636,16711983320),(1637,824251651279978631),(1638,968379483134885942),(1639,118757994430599),(1640,118761685516436),(1641,8560320682280187363476),(1642,631423777164660390964994629766),(1643,8412530547011919970436),(1644,62870636653085369849487496),(1645,9224426005074481176757),(1646,468430992404308006),(1647,55312193634059060834254911),(1648,1044961022799421613),(1649,463926291520102436),(1650,2040039),(1651,756691059061342248),(1652,140202632265903),(1653,1062977070912282788),(1654,572013784035156053),(1655,56631157776469),(1656,2576128490155799620174094440783916),(1657,720662262109577349),(1658,9076770979996407218326),(1659,91816133959767),(1660,130853695758417),(1661,17114800357),(1662,4021795574921199894565),(1663,2040037),(1664,140204444467390),(1665,17614319707706164455336192668613386246),(1666,468429893161099300),(1667,549711271021176837990968869006),(1668,1035925232349929606),(1669,4464575992129231691817),(1670,436899747497435168),(1671,4685909891720273322016),(1672,463901001544704022),(1673,9408839381174497575062),(1674,9224227824150620070045),(1675,887308094182588581),(1676,15369412765),(1677,8523368657784919343254),(1678,15101313240),(1679,999917878962151559),(1680,140203101954205),(1681,14430150837),(1682,6752310062980900307046),(1683,123709957603473),(1684,15839273117),(1685,69825498636355),(1686,136904768684247),(1687,123709957603409),(1688,12953395357),(1689,17114341545),(1690,12685058112),(1691,1044931332160127112),(1692,727940178971584252433408524294),(1693,16778797213),(1694,118760477474949),(1695,140203706294462),(1696,17114456254),(1697,137454792745133),(1698,140203102052525),(1699,15369470139),(1700,116561454530692),(1701,7969840204543939494021),(1702,8560320698774942154884),(1703,75323526398020),(1704,9076770979996205637767),(1705,17114775727),(1706,123709555318944),(1707,14430150813),(1708,38387195238940657437827113),(1709,16712122473),(1710,1053948428294684844),(1711,436884902009765905),(1712,1040457421293019305),(1713,114905475432540),(1714,87970863448199),(1715,171519927227578284564380606111174644637702),(1716,1062977069368484009),(1717,106115020169376),(1718,1031423832416919700),(1719,118209647952019),(1720,118761551200403),(1721,1044962122512498852),(1722,1062978166598238365),(1723,140201759989950),(1724,118761551700173),(1725,16711876777),(1726,571992890495352854),(1727,1062977069301235887),(1728,1117020816129425449),(1729,15089819494550180372486),(1730,609136020754362200886062203014),(1731,981889732597473426),(1732,3837283092687923503141),(1733,140202833764542),(1734,1044961020786090148),(1735,10256777048639016419346),(1736,137454658511022),(1737,90719708946482),(1738,12752183462),(1739,15504023748),(1740,7932955736241568268438),(1741,136904768659639),(1742,792726454291046533),(1743,549711270947254737214635131022),(1744,74961665921338909939384468),(1745,3837314625581896466439),(1746,391858252256043027),(1747,1013431976379072695),(1748,119311306784854),(1749,1837537925454880826),(1750,391858251249369095),(1751,94294077202159563629329497809289752055072775804600324),(1752,82473305383048),(1753,572010484829167638),(1754,1148555359436939454),(1755,114905475432480),(1756,17114521663),(1757,17114652862),(1758,1121523864859746468),(1759,1121513419298078901),(1761,1108003718115508390),(1762,617050326306177060),(1763,1040455223880646871),(1764,9076798001593970114583),(1765,109411541114962),(1766,16711999701),(1767,544991085953720361),(1768,892989),(1769,1933373),(1770,972870438983204997),(1771,1783494729120989230),(1772,15053092659383337893938),(1773,454892702778163205),(1774,55531511930965),(1775,123709554851976),(1776,74659582089929638655885460),(1777,1121523866068074703),(1778,616564265785070720821954609216),(1779,14698324125),(1780,136902084042816),(1781,135802303979677),(1782,13758931132),(1783,463926292795285545),(1784,16711606441),(1785,33539064520742),(1786,3837386668333064380454),(1787,495453140528414807),(1788,495453140528439383),(1789,64380760599150865712545862),(1790,1148542163887775922),(1791,1482925),(1792,9371702663459204046949),(1793,954862087519248519),(1794,311992929976338370547801489474),(1795,76771438557433324471173196),(1796,9408839397120100843670),(1797,67103426624814250410000526),(1798,47832447107091),(1799,2435204416456364179460),(1800,468422195707240456),(1801,722988418703555085364703068164),(1802,14315123789751604518916),(1803,77078245480481981489201327),(1804,6494042136800291520647),(1805,26296571794562482562048004),(1806,123709957972128),(1807,123709488275652),(1808,8191327264454791561351),(1809,69826371084375),(1810,544991085618315332),(1811,8634089656273022886021),(1812,53332622811168),(1813,1044935730676441223),(1814,136903760986196),(1815,252559716987521837668862312452),(1816,8486529194685113376822),(1817,12876304794493026664514),(1818,262471399174598938578800705602),(1819,262463237744553761983627837444),(1820,21103746020740325405992512624756146180),(1821,74357719601440899416244374),(1822,1071983720276615337),(1823,8412679160296561352741),(1824,792726454156722215),(1825,628944875140655635248625090734),(1826,9261319467931857658006),(1827,1071984268623061157),(1828,247607956756593339174915981316),(1829,262460819745340580137078677510),(1830,140204444598494),(1831,572017632325853246),(1832,972870438983221383),(1833,468430992874053668),(1834,136905774579814),(1835,262470492037476332790507159556),(1836,122105418783588137889505312),(1837,468427693399597124),(1838,4058752127205888016406),(1839,999917878961954963),(1840,454892702778335252),(1841,1044931881915957381),(1842,1933491),(1843,123709488234689),(1844,589330189420618157237992784041),(1845,118211661512887),(1846,2028404386586195586886435954900998),(1847,36573990994972750910038069),(1848,51682885648463),(1849,69824827506767),(1851,864795044384989340),(1852,454896551270432813),(1853,8560329705974398263431),(1854,2435204417556077133828),(1855,119687567288493311217205314),(1856,1159757182711768567097407712632840324082974726),(1857,2150158272886700103058918511525892),(1858,117661570228361),(1859,81917307691044),(1860,9076870067985376362662),(1861,9076870068535266394247),(1862,55531042127892),(1863,609138438938087858917432672390),(1864,463904850171043881),(1865,3837386668332997222408),(1866,17614096576439607659654618920056406020),(1867,468430991934488644),(1868,1148555359906750654),(1869,33551602663459632861003820),(1870,116561924366485),(1871,14647264289761727758386),(1872,761196308493156485),(1873,423386199232012307),(1874,972895729294246024),(1875,17114652735),(1876,572008833883758630),(1877,140203706343646),(1878,16779149373),(1879,118761685950597),(1880,10884056418588134064165),(1881,1126029652771880996),(1882,454910295165779973),(1883,38387232159450402621153321),(1884,299612623073587295913683378214),(1885,83020040822866),(1886,10773132750418941878293),(1887,51683154124870),(1888,468429893160902701),(1889,118208238616712),(1890,15089914069593136472110),(1891,572013783833829438),(1892,38387232159441056772317225),(1893,123709488275639),(1894,3837386693624247787561),(1895,3837386689776091324457),(1896,1319612968828518444),(1897,4685909895568966598718),(1898,88515048620080),(1899,135802303979684),(1900,1004372540053184550),(1901,1026889990984695862),(1902,1652879341253935148),(1903,126457663250599),(1904,90713736257586),(1905,454896551270432809),(1906,495453140528382039),(1907,50583374045252),(1908,468429893160738821),(1909,103908211408944),(1910,118761551200325),(1911,126457663250575),(1912,572024229798355023),(1913,69825901322327),(1914,1643872141999194156),(1915,3837377666631099293704),(1916,3837377684775725506565),(1917,4464575992130506661895),(1918,468427692728123400),(1919,3837377684776531107872),(1920,69826370871355),(1921,17613609726801645310645872814238875652),(1922,2576170584953281332432423753203756),(1923,117661570228375),(1924,468429891953074246),(1925,155037179830299),(1926,262474118076930293647676858374),(1927,14905541226988472623148),(1928,191321466445903),(1929,15089819496200320204806),(1931,972894627433619589),(1932,262474119626695511910847709250),(1933,972863841108107399),(1934,270245118056210477),(1935,68915450241121649203265684),(1936,860257354729111639),(1937,614085967227608361768980816022),(1938,3837377677627222302761),(1939,554003234286264358),(1940,468418346409598993),(1941,119989097627488584571437060),(1942,119687567144360528807575596),(1943,74961665921338909939384456),(1944,468430991934283783),(1945,468430992672546863),(1946,212945636320753039272520499204),(1947,7748456756011550802067),(1948,8596993480850920480900),(1949,31435797966661147397955637),(1950,119989023840511190087385094),(1951,90713400713236),(1953,3837377657284981858309),(1954,17114603703),(1955,468412297619251205),(1956,15089828501749569347588),(1957,463918595878076423),(1958,906210193757602914019672703014),(1959,441403896880578610),(1960,30076785513247387584978331228929433605),(1961,17114652855),(1962,8032148671856337681366504849129516),(1963,549957119701172210641203032638279221911596),(1964,31435797989182994966487072),(1965,454914145604223053),(1966,8275485592107166052579144664465474),(1967,140213118500505720982149428001397092171780),(1968,105565264003136),(1969,727940178934492589958258294790),(1971,125357279060136),(1972,8194816467083355486296141260275716),(1973,1062952874676174942),(1974,9371761222349323305028),(1975,4685936904520669290535),(1976,572024230267854903),(1977,15369412734),(1978,122106156801986368461291570),(1979,262473515126851682402793218114),(1980,123314344715806503187554370),(1981,139650124464228),(1982,106115020226720),(1983,171519927227560951590257373392248553029682),(1984,860257356004311134),(1985,810717208602132532),(1986,3910998007541574017070),(1987,441397847687389234),(1989,163425616602537183589726994436),(1990,454899300049461268),(1991,17114652847),(1993,55531176370196),(1994,98964503035956),(1995,12282405021),(1997,1328591578431897606),(1999,123708011618480),(2002,621516629002998342505662390432),(2003,139650124464182),(2005,105557411676212),(2008,8412530541511542571062),(2009,74357498236005667501957255),(2010,9261089781600605954142),(2011,9076667379610442629270),(2012,3615931166055800913958),(2013,468400752277233669),(2014,103916063162422),(2015,891803995751981191),(2016,6678428501195195457604),(2017,7181320242),(2018,234199826416320516),(2019,2619734925730520383492),(2021,7305658333200229924999),(2023,292763115857453076),(2024,50512286591066231371096169223242743816),(2025,3136189716049103593478),(2026,1010197459362776192571587182654),(2027,243207025469734916),(2028,319785261900906500),(2029,1031448572636536996),(2030,1876029),(2031,2576128491969778721973088668893246),(2032,172881056431560996360063363657586268348422),(2034,1010191111985696372254583668802),(2035,103360670351410),(2036,123158255108150),(2037,69825297096763),(2038,614085967227608350223437561992),(2040,243207025671061508),(2041,28412966863737468869582852),(2045,1837537925454864445),(2046,869299193499615389),(2047,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751668,get4 s2751668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d474886ed0bad 0x15342a78f788f6b 0x12ec16d8fc3088e 0x1e82223c0051b06) (w 0x37623d0cd830976 0xc8c19081f50dd6 0x370427984369b83 0x148c29e84610f42)) (q (w 0x360c3d5844709b6 0x36b47ff80bd0376 0x1417c84bb05b6 0x31241f784da888f) (w 0x1c3422385471cfe 0x140dd80d71b06 0x36b47e18fff017a 0x6ee17c84bb05b6))) (q (q (w 0x27e45f985230a79 0x360c3d581c50976 0x31247ad4447800a 0x1c3422385471cfe) (w 0x7144b780d71b06 0x3ffc7e18dad0376 0x1425d82f905b6 0x189427c41bb817a)) (q (w 0x3a2217cc47d08f2 0x111e357859f0ca6 0x1ccc23e810709f1 0x12ec6c1800d089a) (w 0x14f606b80d9000a 0x189620b80650875 0x10da3d0c1f50bad 0x39d623e8dd988f2)))) (q (q (q (w 0x13e457e843103a1 0x3a2638b80bf03a3 0x41c2a98f6f09f1 0x3d8c3b387ad0e5e) (w 0x8a400287910eba 0x1c8c1e38fd09e2b 0xcd478a857b0afa 0xcec1168245048e)) (q (w 0xa4010802305ca 0x1d743b88e890006 0x143c8844d0ea2 0x137426f84650a56) (w 0x141c7b140238976 0x258439980290042 0x13e42e880bf020e 0x14011847d0902))) (q (q (w 0x8e25d84df0d16 0x2e2a172c7511ed1 0xb943c8847d08f2 0x8c00380011b46) (w 0x137426f852b08ca 0x1f6a011c0050976 0x8c05e42e58232 0x45458e40238376)) (q (w 0x25ec319837d0dba 0x219c474887f066b 0x3812011c0230376 0x2c74441433b88ca) (w 0x3b6c49e8dff194a 0x11f427c8f830202 0x1e9a19dc0050676 0x1c8e002850788ca))))) (q (q (q (q (w 0x6ec19d80bd0a9e 0x2f429580231f86 0x8e25d84dd09be 0x194709804909f1) (w 0xbe43c88751082e 0x1a4419542f98002 0x2c761b08fa68677 0x2e2e2a485411f2a)) (q (w 0x8e0dd80bd0046 0x2dc3a8875d03a1 0x258474084f883a3 0x3a0601380050976) (w 0x2c762a08b1d1f05 0x21b442a864d10ad 0x1e440e88e808c9b 0x12ec01383ef05f2))) (q (q (w 0x2c443f241d1800a 0x164c69384971d03 0x684433854103a2 0x2c742a7854d10c2) (w 0x27dc0de8da29d13 0x9247e180b91f16 0x16f2124c0d5000a 0x9240e84edb8d32)) (q (w 0x9c2a7854d0976 0x92443f81d08493 0x1fe20e8c54f0a9a 0x143d3845d08c2) (w 0x236a124c4bb09b6 0xcd447447f9866a 0x9262a087f90492 0x92443d8d19100d)))) (q (q (q (w 0x2c742a7854d03a2 0x8c0dd80bd1d12 0x21b45ea88548047 0x2f45c5802283a3) (w 0x153c3d340238376 0x119429588671f2a 0x92625d84dd09be 0x245419ac6450f41)) (q (w 0xea435786ff10ca 0x1a3a3fcc6d11572 0x141244ab98dd6 0x1abc33089ea8493) (w 0x1b325c5c9f1163b 0x1b8436e8275194a 0x329446d4e898da2 0x16f2744c6d11d12))) (q (q (w 0x365c47a4f158c0a 0x1e847448d9791de 0x38127a0c47d0902 0x2c8e7a08e071646) (w 0x1e760d08e1d0f39 0x30b25c6c1031719 0x8411682ad1eae 0x11343e787170052)) (q (w 0x3d5e2a782f90f22 0xe3475b8b8d1786 0x2242591c3ed1646 0x188c4a389371716) (w 0x30047a08e04928f 0x2ae45c64b8b800a 0x1e5c7898ab985c6 0x841144bc38976)))))) (q (q (q (q (q (w 0x3c4e70687170052 0x113478981f51785 0x1425d82f90f22 0x3e947cf4bc38a9e) (w 0xb640d08373130e 0x2f0c7e188df1126 0x14ac1248b231716 0x137426f846507da)) (q (w 0x92631180050976 0x218c436844710c9 0x2e2e00e843e9647 0x22645e1c1b315fd) (w 0xdbc1e94f4191ca 0x2de21b7c6230366 0xdcc1ce830d0d2e 0x188c46d888d1a8a))) (q (q (w 0xdbe1b9836e9a8b 0x7cc27c80451c25 0x3d6e3a68709020a 0x2e3475b83ef1ead) (w 0x12ec7ca854d071a 0x2f40118867000a 0x18142f24f578376 0xc9448b81eb0c8a)) (q (w 0x3d8e1c6840d09e6 0x13e40808d4f0271 0x3e5475b88651ec6 0x218443181a11eae) (w 0x8c12480d50976 0x3a227abc0bd0376 0x2bf46cb84bb15fa 0x365e1f684bb09e6)))) (q (q (q (w 0x191434589dd0dfd 0x27760fa87a10baa 0x12ec6cb8e1b09f1 0x9c0dd80bd000a) (w 0x1fcc0ce813a9b2f 0x365c1244f638a3e 0x365e05e81bb0046 0xc94345838b1e99)) (q (w 0x3dea7a6c1f50646 0x1ebc3db8f4d1d12 0x148c23e84f30aa6 0x1eb47a88f5a9d13) (w 0x2dc29180d50aa6 0x1426d8e8909f2 0x3a246ec82490976 0x8c25d8d9709b6))) (q (q (w 0x365e7ab80bd0376 0x10e419281f30e2d 0x1d8221cc38d171a 0x383c3e38fbb055a) (w 0x7cc0f6861d0c9e 0xc84192891705c2 0xf1a6ecc38d000a 0x92c5d087470322)) (q (w 0x3d543c9868f0d96 0xab4159831b1f86 0x947dd8229054e 0x3adc6ec8e1b003a) (w 0x12ec2a7838d171a 0x17023c9c249000a 0x1e4c6cb4e898c0a 0x1e4e05e81bb0046))))) (q (q (q (q (w 0x111c1b7c36f1121 0x2c8c7a08d450d9a 0x7ac0f6876504ae 0x1d2c3478e1305c2) (w 0x1c5c386870508b6 0x112c29684170862 0x12ec7ad87ad0aa6 0x2192225c541000a)) (q (w 0x2de449b86af1a6a 0x2c8e7a0886c8d9b 0x112c5c683850d99 0x35459180270a82) (w 0x112e25d84f315fa 0x2f4a0dbc1b710ad 0x6dc1b786cd8d5e 0x384c03180691ec6))) (q (q (w 0x154c296868f0636 0x1c143d6845b0e96 0x2dc0828f5b0e2e 0x112c27c89dd0202) (w 0x1425d84ef09a6 0x35459180270a82 0x251c3fc8856836f 0x384403180691ec6)) (q (w 0x11f427c89dd0202 0x13bc2698b23036e 0x6de06a85410976 0x24ac1b7c59f1e29) (w 0xe72225c86310ca 0x188c12a439d8c46 0x14b6311893284ab 0x283a3ccc6230f31)))) (q (q (q (w 0x188c50147ad8c46 0xda631183688ff3 0x2aaa1b2c62306c9 0x188c48c49338c46) (w 0x252e311894a9233 0x269a4cfc623133d 0x188c59e49a78c46 0x283e3118b409407)) (q (w 0x2d524f8c62313e1 0x188c59b4aab8c46 0x2436311890c966f 0x2dd2008c6230021) (w 0x188c15f4b3d8c46 0x563118014857f 0x22aa00bc623002d 0x188c62648ab8c46))) (q (q (w 0x2d563118c3c9683 0x32f25bac62318a1 0x188c6304c3d8c46 0xd8e3118362989b) (w 0x329a59cc6231671 0x188c66d4c518c46 0x329e3118d9098c3 0x2ef24b4c62312d1)) (q (w 0x188c4634bbd8c46 0x32f63118d74918f 0x9ca66dc6231c4d 0x188c6ae42738c46) (w 0x313e3118c4e9a8b 0x29226aec6231cd1 0x188c4194a498c46 0x284e3118a129067))))))) (q (q (q (q (q (q (w 0x224a311c6231c89 0x1e425e1c8df1786 0x1e7c55c879707de 0x1425d844b1786) (w 0x153c2a683ed01aa 0x6de35d8249036e 0x1e4c59186d105ed 0x6ec011824901aa)) (q (w 0x11845c542f7817a 0x219c3d38e1b1573 0x118421b4b23800a 0x2c8c5e187a71717) (w 0x3543c9800509f2 0x153c2a681bb0492 0x8c26d80bd05ee 0x2ae47074b238976))) (q (q (w 0x189600286250f4e 0x136c17b854f0a9a 0x3543c98bc30976 0x2f40dd80230492) (w 0x89411182649573 0x1dfc3b5835b087e 0xe44234846708c2 0x2e343d38dc103da)) (q (w 0x2f0c55c80b91c1a 0x92406a8793000a 0xbdc2a7854d0376 0x13cc25d802309b6) (w 0x1e72132c0bd1646 0x26a42c984971622 0x6ec2a0826510c2 0x3de2132c0bd0f26)))) (q (q (q (w 0x2dc38b80d51786 0x4142258005004e 0x9941f681b709f2 0x6ec01182490976) (w 0xbdc2a7854d0f26 0x304470741b7817a 0x7d47068af304cb 0x6ec05e8249036e)) (q (w 0x3ee20dbc023000a 0x151c741424985c2 0x9c05e81b70a86 0x1e7c27c42f7800a) (w 0x1425d82f7020a 0x2f40db85430046 0x224c0cf893285ef 0x152417b88e911f6))) (q (q (w 0x21921adc0bd036e 0x1e4e42b886d180a 0xfbc7bb8f871efd 0x2e45c684f91f86) (w 0x12ec3c9835b0206 0x8c2a080050376 0x2f40db85430a92 0x150c2a38f7886b7)) (q (w 0x2bcc78980bd036e 0x1e7601181f5000a 0x1874499c4150f41 0x8c1ad879d1573) (w 0x3d847b9819886b7 0x383460880da8333 0x7d40cc87928f3b 0x1d8c393879d0333))))) (q (q (q (q (w 0xd6c26d853b1802 0x150400281bb0976 0x150c2a485470046 0x3c4a1adc0bd036e) (w 0x300417c8c490332 0xd6c26e84df0a76 0x150400281bb0976 0x150c2a485470046)) (q (w 0x3dfa0ccc0bd036e 0x2e3427c838707de 0x12ec17b81030172 0x150c2a48023000a) (w 0xbde0cc80bd036e 0xd6e47d86cd11e1 0x1b3c1e583170d1d 0x1e7418bcbb7185a))) (q (q (w 0x1e4439587971cb2 0x136c2be853b1892 0x140dd84bb05ee 0x6641ad85430a8e) (w 0x150401181b70a92 0xc5c78942f7817a 0x1e4417c87971cb2 0x137c2be853b1892)) (q (w 0x12ec1ad82f709ba 0x8c2a080050376 0x2f42a185490a8e 0x9920ccc1b70332) (w 0x2ae42264265800a 0x137426f853b1e26 0x7d47068af304ca 0x6dc2a385430332)))) (q (q (q (w 0x6ec05e84bb0046 0x2a0c4414023800a 0x6de08782e48333 0x996082841709f1) (w 0x1f72172cb430451 0x2d3440e42f78022 0x3a7c3b242f9900e 0xd6e1c58768862f)) (q (w 0x1b3e25d89f90045 0x8a3cbc9a91851 0xfcc60c4ab987e6 0x9241cb8eb895e7) (w 0xe5e2cd8b7d03ea 0x15042a48fb10c99 0x1de63bc888c8c9b 0x168c5138f671479))) (q (q (w 0x3d9c62888549647 0x35478f4b43833e 0xb9c08a81a109be 0x2d0c42b886f111a) (w 0x6ec25d864d1646 0x8c2d1821f017a 0x1e4c1b88f608c9b 0x15246248783072e)) (q (w 0x140dd84bb0a8e 0x2f436785a30a82 0xdc6011864d043e 0x87c01185a31ecd) (w 0x28f45888796872f 0x6cc1cb8593092e 0x8c2d180bd0a82 0x1de60dd83710ef2)))))) (q (q (q (q (q (w 0x3bec6018ef91ebd 0x1425d859b188a 0x251c44c47838046 0x15040dd877910ae) (w 0x1b3c291864d0f06 0x88c5f94779817a 0x2b5c3128e0d0f4e 0x164c24b8a3d087e)) (q (w 0x6ec0cf839710c2 0x148c2d18541000a 0xdc4011864d0d9e 0xe5e05e87790a9e) (w 0x1b3c29180050f4d 0x2f43bc854f06e2 0x20240de8bf886e3 0x137c06a837117e6))) (q (q (w 0x1b3c1cb88571572 0xdc601181bb0976 0xbe67d38c3305f1 0x15242a081bb03a2) (w 0x2f445e741d1817a 0x98c1af43979e86 0x2e3411183870b66 0x1e741cb80db087e)) (q (w 0x1f0c72c8ab909be 0x31243c8872b0efe 0x1b3c2bd857d0a76 0x12ec2a3854303a2) (w 0x8c00281bb017a 0x5c3eb41d186e2 0x195c574435f8022 0x3e0a1cbc2130586)))) (q (q (q (w 0xbe60e881bb05f2 0x3544fb8bf9100d 0x2fcc1fc81bd09be 0x228454146258f4e) (w 0x12ec312464d85ce 0x148c0e88023000a 0xbe405e854f0d9e 0x117c6938e808c4b)) (q (w 0x68443087a707f2 0xbe42a7862510c2 0x140dd86cf0a46 0x74401180bd0a82) (w 0x189660f894a85f3 0x4400b80150fb1 0x23942a086248e57 0x27c2312c86111ba))) (q (q (w 0x164c33586ff076e 0x1b4436e89370342 0x3b45678f6c8ef3 0x7443128779103a) (w 0x1b3c29187830376 0x150401185a305f2 0x1b344324625817a 0x148c3c1862510da)) (q (w 0x2f42a081bb0d9e 0x3a5421c462585f2 0x8c00283fb07f2 0x2e3405e854f0a9a) (w 0xbe41b88625071a 0x386c0128bf28873 0x136c26f8dd90f4e 0xe3475b8b8d0872))))) (q (q (q (q (w 0xbe4312854d0a9e 0x2f425d837103a2 0x2bcc01180050376 0xb6c6d640238046) (w 0x280a0ddcd83017b 0x24920e8c2d1157a 0x184c66942f981aa 0x5417b437183b2)) (q (w 0xb141ce42f7802e 0x296a162c3d307b2 0x1896309843983aa 0x2ebc336866f0b79) (w 0x1bfc349865b06ca 0xfb42a083a906ea 0x36321bac8030356 0x284a336c61303aa))) (q (q (w 0x3de2337c115076a 0x902366c0bd1b06 0x61a367c40700e6 0xed44a884d119aa) (w 0x1de63598ccb022a 0x2624162836712d1 0x4400b87b8858b 0x1e4e4b483d68f07)) (q (w 0x12ec425837509b5 0xdd66ee8d330046 0xbac08981d70fa5 0x1e5e1868da10626) (w 0x13bc269837305f2 0x15e401188530d76 0x8c46ca42f9833e 0x67c4418b990332)))) (q (q (q (w 0x20741bc84db0d9a 0x214c00284bb01aa 0x21b42a185470046 0x66625d84dd05f2) (w 0xf4c0b4834b12d1 0x35440e83791392 0x25a2118c8e50366 0xbe61ec83d30732)) (q (w 0xd9c507896916dd 0x8c426e46cd85f2 0x12ec1ba88530332 0x31dc55541998046) (w 0x1e761db8ce886eb 0x1a5c186894793e2 0xdd63688c1f06ea 0x360c7f24a139132))) (q (q (w 0x6543bc886f017a 0x35450988571012 0x8c41f88850976 0x9523bcc9251132) (w 0x150c3bc4a13876e 0x1de60cc85410a8e 0x1b72555cd531555 0x35dc1bd889508da)) (q (w 0x1fe436883b71b16 0x20244d58593126e 0x61a4d5c88d0a82 0x25608980951b3e) (w 0x6643bc89ab1131 0x6ee25d81ba8333 0xf23bccbdd1a71 0x18246b9403d80f6)))))))) (q (q (q (q (q (q (q (w 0x39b412c83c49357 0x17341004ab985fe 0xc84191838b0b9b 0xd643b44abd89e6) (w 0x26c41b4b2386ae 0x18cc2e2409b926a 0xe1c7ba4b438c26 0x2e45c684f9157a)) (q (w 0x1406d8e1b000e 0x1a5c1db8b78957b 0x344a5a6c30f13e2 0x2bf44734b6f876e) (w 0x1abc1db8e16975f 0x95404087d6976f 0x5b40b4814d0296 0x1e7c5484bc38ff2))) (q (q (w 0x1d640dd8abc9523 0x39fc3c8844d0e52 0x1ca62a185470976 0x9c041802307de) (w 0x4045d74abd89b6 0x24dc3fc8b6f176e 0x12ec2a081951bba 0x27e440a4baf8da2)) (q (w 0x16f25d7c4bb175e 0x168c7ca4bb78c26 0x6540d08812979f 0x2ebe49e8bae97a3) (w 0x66426e8abd1105 0x2f2a0cccbaf0976 0x23944fc88ef0c66 0x12ec5d7881d0332)))) (q (q (q (w 0x6743ef41998a82 0x134c6d04abd832a 0x2f540cc4baf89de 0x6546d04bcb8a82) (w 0x1f4a5fcc579022a 0x4e413980730296 0x23940d68ccb022a 0x137406a881d17f2)) (q (w 0x134c0cc8bcb10a6 0x8c35d84bb09de 0x65440141998a82 0x30061c38dae9797) (w 0x15044a3c947126d 0x5400887b8980b 0x26ae0ec89aa9853 0x2aa669c3ed144e))) (q (q (w 0x5b40ba87f90576 0x2e320bac07b02ce 0x1c342cd82e31802 0x3e5458283fb10ca) (w 0x12ec26f86d110b2 0x3ac3ee803f1803 0x1e542a080d501be 0x21642a385230a76)) (q (w 0x20ec6998857100a 0x33560cc8c050046 0x3004582841d10c9 0x1f7400d87291f2a) (w 0x1b442a0810d0226 0x151c291853b0f2a 0x20ec699885710b2 0x301443081990046))))) (q (q (q (q (w 0x344e04780aa99d3 0x13bc26980731fd9 0x20ec40281950d76 0x30144308cd50046) (w 0x30fc4324d3999d2 0x2c1426c8729004a 0x1e543688f951802 0x148c29d88590a8e)) (q (w 0x8c41d8d3310ae 0x52c69c87dd007e 0x6542a08ce904e6 0x21840cc880519aa) (w 0x4045b74729980a 0x12ec58e886515fa 0x33563fc89369803 0x300466a8c051009))) (q (q (w 0x30142a087290342 0x21542a08bd48e53 0x2452394cc050e52 0x2642600c40d1ac2) (w 0x3ac3ed49918232 0xb2412a4c0581be 0x3c2c6124ce9857a 0x137c014870d171a)) (q (w 0x2f416d81bb0606 0xf8a612c73f0976 0x2c1443e43e38a82 0x10763688361083a) (w 0x30942a08d8317aa 0x151c624853b0f2a 0x6642918729000a 0x166c1ab8dae9a73)))) (q (q (q (w 0x2c1416f887d0602 0x141b083fb0e1a 0x9521b0c6d109be 0x5a403e8d73829a) (w 0xd826bac7f902da 0x21bc69c85410976 0x3094011883d1a66 0x151c624853b0f2a)) (q (w 0x1ca40cc8523000a 0x1e546128541083a 0x142a38c490a76 0x2f540cc85230e52) (w 0xf8e1f183618a82 0x11943d98d8309bd 0x10762918e050aa6 0x3c443d58c250f49))) (q (q (w 0x12ec05e8523083a 0xd841f180050aa7 0x73a1b0c7290332 0x358444843e38e96) (w 0x10dc022841c8f4b 0x21f23d9ce75087e 0x10dc20a8cd5163a 0x15042c984970dee)) (q (w 0xd847a283610342 0x2c7658288168def 0x150437b8bd5100d 0x17362e6868e8def) (w 0xd842bc85530331 0x1ca437b83150106 0xec41d5825486c3 0x1ca66b088f48def)))))) (q (q (q (q (q (w 0x3cba366c1b30d99 0x37c3e98d3980de 0x20745fc819501d6 0x13bc2698579022a) (w 0x8c42988830d76 0xd847d34bf986c2 0x118423287b29aef 0x12ec45c85231c0e)) (q (w 0xd846bb886d17f2 0x136423b4d8b8332 0x22e43d98acf07da 0x21b46c5847917f2) (w 0x12ec0cc83611aee 0xdfc076879688f3 0x39fc0ca8c2510da 0x151c29d8c49103a))) (q (q (w 0x1aec27784d30af2 0x8c42981990a46 0x1e5e23c83611172 0xdfc64c869d132d) (w 0xd845fcc81d0f67 0x35de0ec8b429933 0x1e5c64c855310d9 0x6641b088b908f2)) (q (w 0xd8608089068333 0x368223cc3f31acd 0x18ec49045538316 0x169c7fd868e8f2f) (w 0x11e468145a78e2e 0x3c8a23ccd67081e 0x362e4048c99832a 0x36362b685751129)))) (q (q (q (w 0x169a23cc4bb08f1 0x137c18183011bb6 0x200c7cb883a8b4f 0x82c4a64d91907a) (w 0x368407580df0fba 0x134c6198855032a 0x4042bc86bb09de 0xdf40e98a46929b)) (q (w 0x25344038805165a 0x20ea4a6c1011b22 0x2192596c8031866 0x16cc2cd862b177a) (w 0x136470780250b5e 0x3e5449e8ad5000a 0x40c25d84f50096 0x8c4a68b2d1866))) (q (q (w 0x25360cc89070672 0x6256ac2770dc5 0x2cb60088017002a 0x31cc4a3856d0aea) (w 0x3f4a4a6c94d100a 0x12ec6c8c4f50096 0xce423c894c9b2f 0x1448384f50096)) (q (w 0x236a23cc1990976 0x241a4a6c8611016 0x334c5934daf8332 0x52c1394b2789ea) (w 0xf2658f83c899a7 0x1cc037814b0fb9 0x290258fc13904e6 0x30126ecc3ed06e2))))) (q (q (q (q (w 0x13bc2698da11a72 0xd6473c4d398d76 0x204c5e88d389bbb 0x8c42489070202) (w 0x335269cc4790332 0xbbc4bb4b6f96de 0x38162b38b6e99ab 0x183432982c90cf1)) (q (w 0x1da41c38a009c0f 0x4047024e118402 0x6644838d3917a2 0x105458e447988f2) (w 0x13d423c86d10ace 0x11e669c81990976 0xd7a3c1c0150f05 0xe6412a435f802a))) (q (q (w 0x8cc11785c08733 0x67c791881c8467 0x13bc2698daf0202 0x11e443688990d76) (w 0x2c740d981d0963b 0x2264011885310da 0x6ac40e41d188f2 0x22646288b1d9132)) (q (w 0x169c6b34d3988f2 0x2f408184dd09ea 0x35469c888305b6 0x241c0808b1d1b42) (w 0x12ec27784d311ca 0x11e445c81990d76 0x183445945a783a2 0x283a58ec9770d42)))) (q (q (q (w 0x392217cc2f91656 0x137c014825f07e6 0x2f4081896f0602 0x8c417c888305b6) (w 0x15e40d989070202 0x12ec44c81d10b4e 0x22e401188530332 0x1ca456741d188f2)) (q (w 0x2fe2118c40d082a 0x2be412a45a788f2 0x9ec595c7f915f3 0x18cc4778ddd1c22) (w 0xb6c4298bbd0c76 0x8c0ca841511ea 0x1d5c389881d01aa 0x13d402580d90e12))) (q (q (w 0x6640e889070976 0x169c43680d71172 0x21b44838d9708f2 0x7460cc84790b4e) (w 0x167c4b781bd0b81 0x2b3c47a88830c12 0x137c1f684150462 0x169c43684f503a2)) (q (w 0x12ec0cc847910a6 0x6ac40141998046 0x147c4838101027a 0x13bc26985790a92) (w 0x8020e8c0230d76 0x32b40e842318506 0x3b457f41d18046 0x74442481b31006))))))) (q (q (q (q (q (q (w 0x664011883f1076 0x11e61068c1c83a3 0x17322d3c6571ab9 0xc8419186eb0726) (w 0xdcc0cf89188b9b 0x34e60378d6497f3 0x1f32669c10d19a5 0xc4c18681d705d6)) (q (w 0x68469c8d351acb 0x359e0cc8549111a 0x2fe46b380ed1011 0x25a45014d6783a2) (w 0x25a64b5837706ce 0x359c43089a910ae 0x280e0e881990a92 0x8da1ccc39f0731))) (q (q (w 0x35aa1cfc20700de 0x362a6b3c1d1033e 0x13bc26989070202 0x359c50181a10d76) (w 0x1bc1b081389b17 0x359c6c58d351aca 0x137a1b0c1d11406 0xd8406a84bb164e)) (q (w 0xd8650181d11ace 0x280e42b81ab1009 0x2c9e11b8f39047d 0x218c49586130cf1) (w 0x20141bc896a9acb 0xd840e88a0310ae 0xd86143820083a3 0x20f46d681030e19)))) (q (q (q (w 0x359e18687ad05b2 0xb641738d7d1079 0xc341bf88029b17 0x362e01181991b16) (w 0x4044208b5d1acd 0x2ca47a4883c9acf 0x11343ca8d6713e2 0x18c21d83ef07ea)) (q (w 0x362c08084f30272 0x15342a088410976 0x152442481a10a9e 0x8c65680230332) (w 0x8043af8c2a995b 0x173c143804d1857 0x12ec27c8917064a 0x8c0cc838d0a9e))) (q (q (w 0x137c00e843a9acf 0xfd47414d8b87ea 0x32b665681d09b2f 0x20f43d686b71951) (w 0x173c1438c2a9953 0xe3437a8ea908fe 0x12ec27a804b0046 0x2c826d6c199120e)) (q (w 0xfcc426884b18c2 0x3547da84df082a 0x36b441e8ca905ce 0x32b448384f50202) (w 0x6640e880230976 0x32a61bf8aec98c3 0xf324d1c9a31029 0x32a44034cad84b2))))) (q (q (q (q (w 0x10fc0318139022a 0x2f443d384610976 0x10421d4ca9800a 0x32a220bc41709f2) (w 0x153c2a6854909b2 0xdc44d14daf8332 0xfb463083f31bb2 0x268e25d8daf09b6)) (q (w 0x68459489f11335 0x36be1f98115129a 0x182409c8ebb10f9 0x2c1c3eb85c100e6) (w 0x68469c81d90bd2 0x12ec6d788791482 0x1bdc6ca4daf87da 0x137a708c2051bb3))) (q (q (w 0x150425d89a31b5e 0x268e63081990a92 0x264452381d30ded 0x3c407087bb13e2) (w 0x36be08a89a51aee 0xfcc6d78d771481 0x12ec06a84df07da 0x268e63089a31aef)) (q (w 0x365c6c58e1b09bd 0x6641c68b8d0976 0x359c279810503a2 0x153c00289a31acf) (w 0x268e0cc81d10a9a 0x3f546d7c28b0c9d 0x32a43db84431c46 0xfd4399873709b6)))) (q (q (q (w 0x12c1ef8961020e 0x241c05b84f5082a 0x268c0cc84bb1ce6 0xce44ce8c488887) (w 0x12c1ef80b70886 0x39cc4d1890709ea 0x1eea19cc1990976 0x34e403987d71016)) (q (w 0x253443c44438272 0x2d40d084428f6f 0xf7c3db810112c2 0x154c2c344438096) (w 0xfcc21684430af2 0x134c19c84df07ea 0x12ec27a86bb09de 0x31844d189070202))) (q (q (w 0x16c219ccc611aee 0x166c601444388b6 0x268c6d683388aa7 0x45458f433983a2) (w 0x20140cd88551076 0x152443085410046 0x66426f80d50672 0x16645db45b18976)) (q (w 0x13e44328bdd1256 0xbbc6cb879f12ee 0x332c03987dd016a 0x216425d80d50272) (w 0x28f41f6854f0a9a 0x152443081a107e6 0x20ec0cc8855022a 0x1ede2d883390046)))))) (q (q (q (q (q (w 0x202e0208d2f0879 0xfbc3db87a71249 0x15242a7854d10b2 0x16c62d883390332) (w 0x16bc1c286830de5 0x8344318025064e 0x216448a8c011cfa 0x40419c88551076)) (q (w 0x12ec26f84f50096 0x8c0cc85b1120e 0x13d46008a3c8f6f 0x8c41d88550976) (w 0x16c619c85b10f6e 0x36b42a6854f1acd 0x74419c88590b62 0x18c54141d18332))) (q (q (w 0x14f45e88461087e 0x12ec20b84df01aa 0x6642a6854903a2 0x16c60cf8c508673) (w 0x2f0a366c6cd1121 0x1792107c209041e 0x18345de87b78cd6 0x21ba4a6c8790b26)) (q (w 0x83c4a6499d92d2 0x13e457e840d10fa 0x137c06a8fd3100e 0x15040e884bb082e) (w 0xce42a488790342 0x6844b443398332 0x12ec19c84da929b 0x3545e881388673)))) (q (q (q (w 0x268e254859292d3 0x105c29e845d1852 0x200c6698273029e 0x4540d084df01aa) (w 0x12ec19c883d1092 0x15242a081d10046 0x95219cc1990a9a 0x1b3220bc6f7146e)) (q (w 0x14f620684151ac2 0x153423285490f4d 0x1b361ee81990a9e 0x6842c94a378672) (w 0x1e7c031843d092e 0x74449280d712d2 0x15242a0811507ba 0x6642a68339146e))) (q (q (w 0x3545e88da09507 0x2a0c08a86cd124a 0x152435d84ef09a6 0x1f5a541c3390332) (w 0x34e409c8cd300e6 0x26760d0899c963f 0xf7425d8a91163d 0x35c40388790342)) (q (w 0x2a0c51b892501aa 0x15342a4854103a2 0x2b52492c3390332 0xcc41d886f70ff2) (w 0x13e251bc6990d42 0x35c6cb879f1016 0x21240d086cd09ba 0x153c19c83dd124a))))) (q (q (q (q (w 0x12ec2a085490a9a 0xce60e881990046 0x3f1a17cc1b305f1 0x137c27a80d701b2) (w 0x74425d8005120e 0xb7c18b46cd8672 0x1b24385896106b2 0x12ec7ef8bed071e)) (q (w 0x2ffc025846507ba 0xc5e20a83f307ea 0x202e25d84f50af2 0xbe425d853d157d) (w 0x13d4405810109b2 0x7440cc84bb120e 0x3b6a17cc6cd0672 0x14f665286130c66))) (q (q (w 0x12ec27a83170331 0xc5e0e88339120e 0xc0a3d2c7a5157d 0x1d4c1ac82df039e) (w 0xc5c624870b12c2 0x13641ee81d10046 0xfcc1fa89070096 0x12ec27a81991ce6)) (q (w 0x35843ec43178672 0x2b7c0a0806f0f76 0x4044b0819f016a 0x105428f83170f4a) (w 0x13bc26983f507e6 0x1b3426c83dd0d76 0x13d4025840d05f2 0xbe619c89070976)))) (q (q (q (w 0x205c385c1ab18a1 0x38ac1d5899e8f4b 0x952405c99116a6 0xc5c4ce492584e2) (w 0x1f5a4b0c2f90d9a 0x2d40d58d4b1ca2 0x13d43cf88071f7a 0x21bc43c851f0a72)) (q (w 0x241c18b89610202 0x1aec25d84ef09a6 0xbe436683dd0672 0xce46c8890685f3) (w 0x74417c84bb09ba 0xc5c7e984de85f3 0x12ec27a804b03a2 0x314218bc339120e))) (q (q (w 0xc5c41f89618366 0xc5e01182f9107a 0xc5c4c8cfd309b9 0x12ec27a804b03a2) (w 0x73a18bc339120e 0x1d4c181830104be 0xfcc3cf8c4905be 0x14e425d8e7307ea)) (q (w 0x21040cc86cd09b2 0xc5c424833909ea 0x8c17c81d10976 0x13d402581d11322) (w 0xbe619c89070976 0x1a3c22d8e6f1cf1 0x1bac1c88761182a 0xc843ab875f0506))))))))) (q (q (q (q (q (q (q (q (w 0x13cc20a85cd0646 0xc5404182db0976 0x2e2c22643178a9e 0x362c08187171b2e) (w 0x2f4011831709f2 0xbe418a80830976 0x6642a7854d03a2 0x388c1c9864e862f)) (q (w 0xc5404187a71faa 0xd8437a43398fa2 0x96c78e43619402 0xe440448765013e) (w 0x10fc03583610726 0x64c19c846108d2 0x1c943a2871b0eae 0x6ec38687050e12))) (q (q (w 0xb6c01184df01b2 0x66420a8e731b5a 0x40c25d80bd1276 0xc5404181d1120e) (w 0x1c5c221408985f2 0x27e1fa83f31b2e 0x66473984150112 0x20c25d80bd05b6)) (q (w 0x241c081893b062a 0x1e52044c2f903a2 0x312429d8539184a 0x20c25d8e730112) (w 0xbe40e88199062a 0x153c6cb4089862e 0x2f426d81990a9a 0x137406b83150106)))) (q (q (q (w 0x74417c84bb0112 0x64c7f0893a8327 0xb6c04484db09ba 0xc5404184bb017a) (w 0x22617c81d10332 0x11e20c9cc4d07a9 0x37dc37888f1070a 0x66630f861d0c42)) (q (w 0x7ac10685d311e1 0x16aa0e8c61f0c3a 0x23c46b088e907e6 0x187c30e861b1bee) (w 0xbe60118089109e 0x23c41f989ab11d1 0x213c30f861d1bee 0xc5e1f680230112))) (q (q (w 0x137c47480d51ad9 0x1a3c16c83171832 0x8c427861f0c42 0xc5e04488670976) (w 0x37dc17c8dcb1a49 0x74416c861d0332 0x188434782db10fe 0x213c18b861f0976)) (q (w 0x2ea2011c0890046 0x4543d64089822a 0x6b428e813c8333 0xbe648a84f483a3) (w 0x21ac18bc51d1af5 0x110e4f8830c8673 0x2182230ce85047d 0x183c542446993f6))))) (q (q (q (q (w 0x43408988b688f3 0x1b3632b85e28b9b 0x1c6e12a8a2f1151 0x165a392c18d1499) (w 0x27c44d047d1896a 0x15942ad808f114a 0x22a669384b5150e 0x24ee5988b3f11e5)) (q (w 0x195c6ae8caf0cfd 0xc3c11a8b3f11e6 0x1bc45b82eb01c2 0xdac15e893b00e6) (w 0x268a49dc4ef13e2 0x18e445289918aca 0x24ec37086e50da6 0x8c47181a11bfe))) (q (q (w 0x22a60d088a89277 0x3c41848e19116d 0x32724cec13901c2 0x8d40dc415782ae) (w 0x3840ab830f114a 0x1cc03788b705d6 0x6844f882bd133a 0x1b4c31c88a482af)) (q (w 0x26440ab86e10dca 0x24ec08088a90342 0x19f20abc02311c6 0x24142e642358cba) (w 0x15e440d837f1932 0x173601184d309de 0x55a32ec56d1149 0x1cc45b41578b9a)))) (q (q (q (w 0x9022e6cd390272 0x184c2df48a98c26 0xdfc57249058c66 0x267632082549277) (w 0x2dfc5818a5b04a9 0x8f4120828f13e2 0x296e5a68312949b 0x34da541c10d0fad)) (q (w 0x1a9c4174a918c2e 0x2b960128e1a95ab 0x16fa58fc10d0f75 0xda41894b4d9666) (w 0x1a5c4174b7f81da 0x2a444f84ba9861e 0x3b5c30b86c5026e 0x55a548cba9105e))) (q (q (w 0x19142f14ba9905e 0x394c40b4bb78de2 0xdfc0ab86a9037a 0x55c5488ba916ba) (w 0x2a4406a8f929523 0x2d764ef88da9523 0x23bc5d4c4bb062e 0x1aa447384150d4e)) (q (w 0x2a460ab8a91105e 0x3532526c1d91499 0x2934039806f07d6 0x2f0e30a81d90bd2) (w 0x55e0ab84d31522 0x17042df80391665 0x1a4c34b830f1523 0x2fb613d82549667)))))) (q (q (q (q (q (w 0xc4c17481d304a9 0x30561b48c01861a 0x7a2612c3fb09bd 0x55c19c4c29801e) (w 0x11e443243398046 0x8c435854919de 0xce60ab833910c2 0x21ac19c8ad510d9)) (q (w 0x215a0abc1570046 0x229219cc80506f2 0x1a4c4824c6186f6 0x32a60ed8406993b) (w 0x13d2657cd530ff1 0x21e220dc41b0a9e 0x349e6f88d25862e 0x2414039806f07d5))) (q (q (w 0x7642f48613149a 0x34be58288f2949b 0x241269bc65f1d55 0x3b47e04d4b8b3e) (w 0x19762ba865c9a9b 0x359e12a8a490d99 0x35926b6c6990daa 0xdb43fc8ce90cb6)) (q (w 0x137c17d85ae86db 0x398c45b4d778d1e 0x25dc16482ef1c56 0x362e10681151bb2) (w 0x11826c8c2db1af9 0xbb4488848d19d2 0x2c761068977163a 0x17326d6c6450bc9)))) (q (q (q (w 0xa45bb45cd99a6 0x2a0e0898a829b97 0x385e089810d0fa5 0x175270ccac307cd) (w 0x3a822eac43b0086 0xa3c10e4e1b832a 0x389e0f58322843b 0x2292715c5491201)) (q (w 0x9cc2c9814f0952 0x2292722c1ad1c3a 0xe6c2ad8e49895e 0xcc2728c5970b22) (w 0x12a47424e598762 0x39b66cb84de9cd3 0x502737c6150d7d 0xfcc28e81b31a9e))) (q (q (w 0x2cfe59f8101082a 0x36b271bc1fd1c6d 0x362c4794dad881a 0x75416382369b17) (w 0x22da73ac0751bb2 0x368475080df1016 0x10e2405c115032a 0x360c1804e798d32)) (q (w 0x1dd43cd83571e96 0x12ec2a9868f089a 0x154e2cd815705b6 0x1d43cdc9e90ff9) (w 0xc0c1ac81ce9cfb 0x309438b4e818602 0xaec12a4c259b06 0x106c1b04e83858e))))) (q (q (q (q (w 0x12ec7738c4906c3 0x1d5c6c1838d043e 0x3646d981050e12 0x113220dc15701ae) (w 0x55c10f84bb06c2 0xd8620d83f90596 0x1c721fcced1039d 0x141c26e441b8e9a)) (q (w 0xaac1e5450789be 0x150408a85cc8e9b 0x3c4420e45cd835a 0x22d40ab84bb13f2) (w 0x360c3d58d7d0046 0x173444082db04ca 0x55c25d80d51036 0x3e4c01188e3116a))) (q (q (w 0x10764a6889684cb 0x8c06a8e451035 0x10da2e6c1010a82 0x17347464e95892e) (w 0x12ec471841d04ca 0x52406142658046 0x22d42a98d2e883b 0x220436885430a8e)) (q (w 0x15042a488ff17aa 0x34cc44b45538046 0x309445a8f5c8b9b 0x17342a981050206) (w 0x150c47f8bd51102 0x150413285490a8e 0x8c45a81570976 0x23ca2a9c90704cb)))) (q (q (q (w 0x229431c8bbd19de 0x9944c88e450ab6 0x40440d81ad01aa 0x3e4c01188e30aa6) (w 0x173631d825484cb 0x1d746c1838d06c1 0x55c06b80d90e26 0xd6e1c3835a86c3)) (q (w 0x3540808579175d 0x3e4c011881b032a 0xd9c2968792975f 0x1e4e0cf896b06ee) (w 0x2ebc2a94c25912e 0x12bc621426584ca 0x24122a9c991194a 0x188a5d7cca50d32))) (q (q (w 0x18cc36e8baf03aa 0x1a0436a8ce89887 0x184c3198553194a 0x34be1aa816c8aa7) (w 0x99447681a10aa5 0x318274fc02311c6 0x1bf437f86950cca 0x1b8431f87f9076e)) (q (w 0x206c630c6d10dba 0x23b42a0854911fe 0x3aae74f802304ca 0x220427786131015) (w 0x99447684d31036 0x202e0118e9f0af2 0x25440ea86a11209 0x257274fc1150cde))))))) (q (q (q (q (q (q (w 0x9944768ca50d8e 0x202e40580231d56 0x318436e863f0cb9 0x202c47f8c618da2) (w 0x8c13288ed1036 0xcc2132c023184a 0x56412a480b94f6 0x3096366825482b3)) (q (w 0x1bdc19886a105da 0x12bc6274eab8d6e 0x22ec29e86d30952 0x23fa254cca5175e) (w 0x313e2a0854917aa 0x5d275cc25f0ef5 0x5d603a8a8301d6 0x11e4362851d11b9))) (q (q (w 0x37c46c88d249d77 0x1f6c66988129a4b 0x4f4039806f0a3a 0x40406a8bd112d2) (w 0x55c2a485411a4a 0x328c46e4d2584ca 0x1a5c0694ed190fa 0x204c0a5882f0d2a)) (q (w 0x1cc037851d0fb6 0x3545e88969027a 0x349413289070202 0x185c5ad887c9daf) (w 0x239a76dc47919de 0xd846768ee799fe 0x11e476d8db3020a 0x3b5c692800504ca)))) (q (q (q (w 0x40c0028e6c86c3 0x153c2a68d91020a 0x153e1b081570976 0x153c67786171d75) (w 0x3b6a2a7c2651a4e 0x34962a782650a92 0x11e44738c9d1cdd 0x3e4c676896f037a)) (q (w 0x9941b081571a4a 0x1b1c60443618a9e 0x153e1f9859b1aee 0x15d41af4c9d8976) (w 0x1fe43704d258ada 0x35de72a882e9a4f 0x23ba72ac26506c2 0x20bc3488c9d194a))) (q (q (w 0x55c13283611caa 0x20521b0c26515aa 0x226256ac88f1a62 0x39bc3538d318f26) (w 0x395464e8ad49cab 0x224272ac15719da 0x11e472a8e6d8f26 0x1e4c18b888c9cab)) (q (w 0x3ac41004e559caa 0x24260e189089d63 0x3aee09c82a51575 0x212454b8b3f1929) (w 0x1ed63da84f4967f 0x12ec20a8ced167e 0x34ec40b4b3f9caa 0x325665586910d52))))) (q (q (q (q (w 0x325476bcce511b9 0x14e43cf84f4992b 0x152408184dd09be 0x1e7e2a489070976) (w 0x39c4624809f09b5 0x35c2a482db0976 0x241c00281051b06 0x1464a85490f3e)) (q (w 0x18ac421479f967e 0x1ed264ac6e5167f 0x182c6f24e71882a 0x1b8434c86d31342) (w 0x3b6e1aa88729bcb 0x395441f83f31bca 0x1642144de59122 0x181c6f2888e9e17))) (q (q (w 0x20fc7388891150a 0x1e7e72a84bb0f3e 0x1afc54286ad10f9 0x2a14305887c950b) (w 0x379430587a49bcb 0x2c423d2c79f150a 0x18444734a85894a 0x33b43d24de58c16)) (q (w 0x3b345698a969ce3 0x236a54bc83d10f2 0x212435f8ecd0c22 0x39c454b8ca30d5a) (w 0x1e963cf8e550f4a 0x1afc676860b1121 0x21bc65186ad111a 0x16b23cfc79f0f4a)))) (q (q (q (w 0x23ba3d2c59b038a 0x182c47a8c9d1552 0x2cfc4ad4a978d7e 0x198437d4b3f87e6) (w 0xde440b8a0f073a 0x2132676c6d106ee 0x2cfc6f248319062 0x20c635f8ced1062)) (q (w 0x24dc1bc8aa91029 0x395454b8831193a 0x1a9c69d881c9063 0x30f2418c8310d22) (w 0x2a5e49b8377073a 0x27aa418c79f1061 0x2cfe35386590aea 0x1a9c4048caf126d))) (q (q (w 0x1e7e3cf88311132 0x2194418c3f315e1 0x11a261ec60b1bca 0x30f47b38469882a) (w 0x1cd2676ccab0d7e 0x16de189830d0b6e 0x23ba676caa919d9 0x33b443688310b6e)) (q (w 0x182c43245b78d7e 0xdcc676c86d08d2 0x16de35f8cab0b6e 0x1b82245c1010915) (w 0x3c4e2db8e718d22 0x12ec234848b15f9 0x168c49586288917 0x122c4324f158c22)))))) (q (q (q (q (q (w 0x1aa4789837310da 0x9ac296448b8b6e 0x33b2135cf7d07a6 0x4d435f8aa9167a) (w 0x39c42dbc6c11956 0xdcc78a8ad699db 0x16dc3498ced06ee 0x1e7c72a848b01aa)) (q (w 0x122c3538a968917 0x1b4419a86fa8917 0x37a442b45b7882a 0x122e3cf848b152f) (w 0x20a23cfc3dd1b2d 0xf4a414c3051ba2 0x20641bc81ab1f02 0x224c2a4861d0c42))) (q (q (w 0x1c7c2454ced8916 0x1c7e2458ced11f6 0x122c38f8cab11bd 0x17644c388668e3f) (w 0x188430f86ad10fe 0x224c38f86910976 0x18ec1ce448b8916 0x1c7e6ad848a873b)) (q (w 0x1aa42ff87931099 0x365e1bb81e899db 0x1c7c24585f119d9 0x37a63548ee699db) (w 0x2b5272accff1095 0x37a42fc8e5519fe 0x2b56676871f0916 0x223a676c26d03c5)))) (q (q (q (w 0x224424585f119fe 0x122e38f8ad50d52 0x345c20383771bd9 0x18142de85bf0076) (w 0x13da38fc59f0c66 0x6ac48c4ad5820a 0x206c789c3791bd3 0x8c78ec48b1e2b)) (q (w 0x36ec1ce86789e3f 0x23b21cecb390ca6 0x1e4c42885ff0e3e 0x3c7c24584d305ea) (w 0x21aa791c48b11e6 0x3c8e2458f2317f2 0x236a6a4c1e11a91 0x7a2797c8490bfa))) (q (q (w 0x38044774f398c66 0x3d0633085e29c03 0x35226a5c1d91a95 0x1c7c2df85bd06e6) (w 0x2bac425859f0c66 0x18042fd87930bda 0x120c2304d4989a6 0x283c32b867f1aba)) (q (w 0xd9c1bb8a4905a2 0x3c8c6a48f1e88c3 0x3c7e2fc8ecc9a93 0x352478e85f50045) (w 0x25bc2d489ae9a93 0x317e2b28c5e8b53 0x3c7633c8657141d 0x2252791cd471899))))) (q (q (q (q (w 0x2bec33c86d30caa 0x16f413682671bda 0x18cc2cf85bf0c52 0x17f42fb888f1122) (w 0x22ea133c5ed043e 0x76c203846b177a 0x18cc2cf89050b7a 0x17ec2fa888f1122)) (q (w 0x8c133883f0bda 0x3524269848b112e 0x381e31d8e069177 0x1abc12a8a491e81) (w 0x3d0e6c68b049e83 0x225c7a4c5fb0045 0x22427a5c48b1a92 0x16fc2cf8f4d8bea))) (q (q (w 0x18cc300883f03b2 0x8c2f68f4b111e 0x22ec2458d49112e 0x292433185e28917) (w 0x1b4c36a889504aa 0x180401148bb8d22 0x1a6421c86229a93 0x177432b82548c47)) (q (w 0x3d2e31d86990daa 0x3d46329865511f9 0x18ec7aac3af04a9 0x3d5e4ad8dbb1f1e) (w 0x1b947a5cf4b0dc1 0x18ec13486789eb7 0x2abe1618aae9ebb 0x19e271dc6b71c75)))) (q (q (q (w 0x345412a4f5f851e 0x1e962f987a49a2b 0x3a425efc5f317bd 0x196c55b4f61871a) (w 0x3d7a7b1c7f90702 0x19a455b429b8536 0x18a413685be9ebf 0x18cc348869315f6)) (q (w 0x1fe27b2caa90c22 0x18cc368895b18ee 0x3da608a83309ecf 0x36b27b6c6d30dc5) (w 0x18ec7af4f6f83d6 0x23bc76688f49ebf 0x3dd67af895a9d9b 0x3b343688f5f0db9))) (q (q (w 0x3dde5ad860b0bda 0x1b8434e86f71325 0x16ca4c9c6e50c76 0x239a7bcc1c507e6) (w 0x264c48083551e4a 0x17b425d8f770a92 0x1d6a4c9cb5b0c16 0x2194234886d1ebe)) (q (w 0x15e45ad860b1326 0x26847a885dc9327 0x3d2c36f86990da6 0x17fc49b8ecc9ebf) (w 0x284e1d78a129eef 0x239c35385f90b6e 0x18ec7bb88ef10f6 0x23bc2ff8ecc8b6f)))))))) (q (q (q (q (q (q (w 0x3d7e7af85b712b6 0x20527bbc5ff1ef1 0x3c92657c8ef195e 0x1a9c6574f258bfe) (w 0x32be1aa8f2511de 0x182c76685b712b5 0x16de6578f5f0bda 0x304a657c9ad1eed)) (q (w 0x1b7c7b686991bc6 0x26846ac88e71e96 0x122c2db8caf10f6 0x2b4c6ac8de49bc7) (w 0x16dc2458de3195e 0xb0c6b1867e995f 0x15242c2818d0fea 0x103c4ef4d638ff2))) (q (q (w 0x2b541808d831892 0x2b5625d854905b6 0x195c56a8de51ac5 0x20546ac87f911ce) (w 0xd5479288e910f6 0x20c24585b7195e 0x2b560f585e48b6f 0x11a4432860b1eb5)) (q (w 0x11a62bc893710da 0x2bf2657ccb90cf1 0x21947298ad715ca 0x17fc42a80830976) (w 0x16646044ad790c6 0x1fe432b85dd0d32 0x11a456b860b100a 0x16dc4318a3d0bfe)))) (q (q (q (w 0x153c76844699326 0x12ec2ff8b5b0c16 0x30c412a45b7862a 0x16dc65188da8bbb) (w 0x264e1aa8f248b6f 0x2f2256bc27b0ff1 0x6b437089a10736 0x2b96472881d0a3a)) (q (w 0x2f261c68e911dad 0x122c49b8ae510f2 0x147473886bc95cb 0x2f442cb4c0995ca) (w 0x302428e86e50ce2 0xfcc76d85b715ca 0x23aa338c4690bfe 0x3a446f248eb8d4e))) (q (q (w 0x236c47588ef071a 0x3a444734ae58916 0xe3428e8ae50a1a 0x21ec46d88eb11de) (w 0x11a424585b70ce2 0x19c64d685aa8b6f 0x1432475cca310c1 0x2192286c60b0a3a)) (q (w 0x23ac42a850d1bde 0x11a42db886310c2 0x220c7b3880688d3 0x23ae37b81868b6f) (w 0x2132234cf6508d1 0x2d6c2f6860b0a9e 0x17c464e460b8976 0x1b843698782935b))))) (q (q (q (q (w 0x36cc0828d0308ea 0x213c4d08f5710a6 0x20f425d83f31082 0x38bc4e84ae58c16) (w 0x35c4298db3020a 0x137c13d8d5301b2 0x171c3548ae50ff2 0x200c16d83f31082)) (q (w 0x182c41e848b0976 0x153e2f8854e8c17 0x182e4d6860b1099 0x2124286854f1099) (w 0x153e41d84bb0c16 0x11a42a78f651095 0x17fc4c98c9488d3 0x9b44bd454f87e6))) (q (q (w 0x167c31485bf0c17 0x24024c9c6330c0a 0x23cc47184bb189e 0x21442a788ed1326) (w 0x206a572c46910d6 0x3564604c8ff18c2 0x264c4798ae51102 0x21442a788ed0916)) (q (w 0x2b9623488e310d6 0x313e2a7897b11d9 0x12ec26f83ed08ed 0x4042a08e44992b) (w 0x35420a8afd09ea 0x18a430288f3192a 0x12ec1c08ca50d32 0x313c2a788ed0c66)))) (q (q (q (w 0x11a4435885115ca 0x2b963028cea8a9f 0x11a6234854f1035 0x165a2a7c661156d) (w 0x1bdc3cc4c4f8336 0x127624e858699d7 0x2c8a681c1150281 0x1b544ce4d638e26)) (q (w 0x190437b8d14933b 0x242417f4d158dc6 0x39162b6872a9bc7 0x1b92729c2dd12fd) (w 0x26763fc86e1133a 0x1fe412a86430dc9 0x39661098e588c87 0x4e2738c26d0b85))) (q (q (w 0x1adc72c4ecd8352 0x8aa768c69d1cb3 0x1b445b4ed780ca 0x24c1508e8e9db7) (w 0x3bc5184093812e 0x38262b48e089463 0x2c5a546c50f1519 0x142c7574b1785ce)) (q (w 0x2a0e08a8a829d1f 0x30c2503c5f3140d 0xf844f64c318d6e 0x22ae2b988aa93db) (w 0x383a5fdc25d17f5 0x17dc7494e0f800a 0x319e35a8c669d27 0x371a38dc3690e35)))))) (q (q (q (q (q (w 0x4c04a4dc78ac2 0x2560cd8e048027 0x9ca049c2990125 0x7ec6fa4273832a) (w 0x381634e8fb49beb 0x2c72757c3911835 0x1a6445d4b1d8c1a 0x3c961ef8fd49177)) (q (w 0x5d2107c20d041d 0x2ff451f4175832e 0x28de3498a36947f 0x261204fc3dd013d) (w 0x2b8420443dd86fe 0x139423786c50b6a 0x1a4436e85170d2a 0x17c46fc45b59562))) (q (q (w 0x2ac62898dc6930b 0x334a009c4570025 0xdfc1b64cd381be 0x371e5fe8f2486db) (w 0x34520bac11502e9 0x2b3c26f4d158ff2 0xdfc6f54df98976 0x37e667f8df89bd7)) (q (w 0x2d02792c3af1681 0x1b4463b89f11582 0x3c925a0c6a719f6 0x37e27a5c6d1076e) (w 0x8aa6fcc4691682 0x7ac66e4f578566 0x3d7e25d8b5c9eb7 0x3e5c40b84151d1a)))) (q (q (q (w 0x3dde6728cff0976 0x3ddc43c8e2b10f9 0x328c715c4bb19ca 0x1b147c98ad29eef) (w 0x38ae7158f770a3a 0x30f44188d5911b5 0x3b46f586bf0bda 0x33fc17a848b06fe)) (q (w 0x10547c98f5e9063 0x33fc6728831102e 0x3d5c3fa4c3d9c56 0x18c07087bb198e) (w 0x684498813d15a2 0x7d420a84f90202 0x1b142f68f931bca 0x12ec655851d0d2e))) (q (q (w 0x33fc7158c3d0916 0x33fc7c9884a89f3 0x13e62348df909f2 0x1b8437286d50b99) (w 0x952498c7f90b9b 0x345434c86d50872 0x32ae4748360987b 0x3e4c6358cff11dd)) (q (w 0x17b430a8caa9bcb 0x13e42458f931bca 0x32ae67288648c2b 0x2ea26f2cce51dcd) (w 0x3e4c6f2841519fe 0x35da27cc4f90c2a 0x122c47d83610be2 0x1a74198461591de))))) (q (q (q (q (w 0x17c46c54ba98d22 0x188c6524d778bda 0x17b408a8d7711da 0x13e447b846904ca) (w 0x22042d4886a8c47 0x23dc23482650c46 0x1e7449845a989f2 0x362e34c86e29aef)) (q (w 0xd540de8633120a 0x23b416d83010606 0x11a443585a909f2 0x16a627c86231102) (w 0x358458e848d1e0d 0x3e5c40d46239c7a 0x1bdc58a84169ac3 0x19dc32b89f0962b))) (q (q (w 0x78420384af1bda 0x18142cf8ae50b7a 0x346440d4de58c66 0x16a47c988ed1bf3) (w 0xcdc0a444f989f2 0x3e3c7928dba8b53 0x2b044924e2b8da2 0x2c6459b830b12b6)) (q (w 0x24961298cbc8617 0x11a2185c2e70615 0x1ab427c80d50332 0x17e46a6881c9583) (w 0x33fc47a8acf11de 0x201a58cc85319ca 0x21ec52085f91a9a 0x356440b4d4d90fa)))) (q (q (q (w 0x33942458d4d1062 0x33bc4264d4d99fe 0x2c6467285491a9a 0x21e441888129633) (w 0x2b0458c884911ca 0x654380483188d2 0x13e406a881b06fe 0x2c664188ac188d2)) (q (w 0x16f4203847102d9 0x356447986050b3e 0xdfc06a84d30c66 0x3f1400d881b032a) (w 0x241c27c810505ea 0x122c6b085491102 0x238c47f84691632 0x11a2418c83110a2))) (q (q (w 0x11a2483c8311682 0x241c40d88311866 0x241e038813a9063 0x35428e8de10d81) (w 0x33fc234883109f2 0x3942560cac11063 0x6cc59e4b198342 0x2b046fc8468967b)) (q (w 0x33fc30a44699062 0x23c464e88e88c2b 0x31ac73785ed06c2 0x122c23c86150d4e) (w 0x61588d2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,1148555359906676919),(5,140204243165391),(6,1805979735667294212),(8,119860593524869),(9,999912927468421255),(10,119860593524871),(11,119860593524883),(12,85771705958532),(17,66527433515093),(27,810742502202318997),(30,59243416400319521383055493),(65,1491011),(67,515044718053547161499015979150),(68,123709555138708),(73,9076838540038198648975),(74,140202833322134),(76,549707644132965457773498335366),(77,906210194384796718875747663942),(79,21103644621068987272914609235778748422),(94,391858251249393671),(99,8707908164912011411631),(103,1108005919353659542),(104,571992890830938144),(116,117110606307475),(125,14295670941),(126,959382182505652357),(144,1117010915222388856),(146,106115154387079),(171,761165517469425716),(172,120408201592987),(183,436884902143926289),(184,7563957791726800871560),(186,761194658823020598),(201,869299194305134752),(204,135252212621460),(209,106115624304785),(218,1182075622925584638699248678375628351238979588),(219,1008906931979452512),(220,127558449995952),(221,123615875171906914477318165),(230,10773132750418941878276),(231,10773348923201055662084),(232,1121520012810698900),(238,99517413433477),(255,10846928735012546469894),(256,10847144907794660253702),(257,1148543264204030006),(263,69821701834430857906126902),(270,1035927981732978822),(272,2398355985748178935849),(280,10847144917140509089798),(281,8449626707038779547815),(282,1062963875161702575),(289,4501505510174120886311),(292,441397847418920998),(293,1806001728584532012),(296,8781695134059420057773),(298,12483674284),(306,9150346227178059522133),(307,7084360438764894945321),(309,106115490029728),(313,999885439275024532),(315,1067448230181314708),(322,30239925592079),(329,68009752131199995640807559),(333,129757942767783),(351,106115355779217),(354,140200685936800),(357,69825498669118),(370,57430728615622984956411912),(377,846764701413154949),(379,981897982156111924),(380,8486312973522206081076),(389,1148543261587447976),(395,16711950505),(396,262474118076966323544475885574),(403,104465886920854),(407,1107989974220185750),(410,8818012098223959105577),(412,103915928944692),(413,1130507972357013654),(423,12953567420),(424,9076770979996205965462),(425,9224227824150620029085),(429,14905446628856175190060),(431,981897982156128310),(432,6235476935654773530689),(433,140200686035104),(434,106115557081245),(436,103915996954781),(438,9408690750840713805876),(439,129757876101316),(440,1031432078955454612),(442,140202632192148),(445,140202431103133),(459,127005875363985),(460,106115691372716),(461,123709555335328),(462,140203303690433),(463,792729753027379335),(467,69825297276990),(473,1148544911525994671),(484,257522661737749244834262409248),(488,123709958062225),(493,80273342496835),(494,12147990675),(497,14315123785353289572356),(498,108311694327940),(499,109411205955716),(500,116008275722372),(501,124804368744580),(508,262473513614020486333089488900),(510,11953940565911115702276),(515,116561924366468),(516,125358017388676),(517,98967322140813),(523,67102135280663800793243798),(525,2400521),(526,698225386013423068555558158355),(527,12027736550504854511622),(532,117661570228358),(533,126457663250566),(540,1044961022799356073),(545,99517749117076),(546,123709957996701),(547,140203236565158),(548,8191286718315256610966),(549,882804489857040436),(550,15053020595190753755202),(552,112709740839044),(554,113809252466820),(556,120406322233476),(557,224307217989731),(559,468429892288651341),(560,8560329699375852265641),(561,1783486482179801134),(564,92367030509653),(571,125907235151892),(572,16711999657),(581,5839167552),(585,631424986976067851716553605270),(590,436900846203306001),(593,436895898266763281),(595,139646432968758),(596,8449622201240330248348),(616,92918800089233),(636,65976536834068),(640,999917878962077846),(643,262472305868968153700064837652),(646,16711999713),(660,1026908682682105910),(661,52232909922324),(662,12953575596),(665,16711852215),(666,544991084745760809),(670,15369535657),(679,1148544910854840492),(681,9150616508581006278776),(682,311992929939422362203222278210),(699,9371954918370892693659),(718,99515802632276),(720,571992890830938160),(723,70126220825225538492006569),(724,155037179813915),(728,1581239),(730,16711950549),(731,1108011414629367862),(732,1049447026616762533),(742,1540270),(746,3837386691973973835783),(748,549493036112338997),(749,77078245421935184387170482),(750,74357498236005666696650924),(754,1071984270166769830),(756,125906229469331),(773,15369347237),(778,9187046068236942221365),(785,1040457422366761129),(786,125909249401001),(787,15436906723),(788,71335183677961894102401192),(790,200118431940684),(791,200118431940652),(792,200118431744044),(801,112712425521309),(806,8412539555860442251412),(807,1648378493358686254),(808,1648386740299874350),(814,1148554259388268664),(819,1144045712428351662),(822,125907236135081),(823,140200014872745),(824,846733911329095748),(825,1126028012900810912),(870,9076843046387410395302),(871,70125519875978382674305188),(891,12819292332),(895,140203706269886),(896,68915708509049480019157140),(898,1751936540138848260),(899,609126650398519927660924878935),(900,1769950938648330244),(901,12953510045),(902,1787965337157812228),(903,414377898519330836),(904,1751958533056086060),(905,1823994134176776196),(906,3318039),(907,1842008532686258180),(908,7748447747163028619411),(909,1148517422460141725),(911,8523427202929666719912),(912,3350797),(913,3911142140323983638597),(914,53332488495121),(916,76775239046128054444212326),(917,1035947774888738918),(918,3186967),(920,3252503),(922,15839232179),(923,3350807),(924,3186971),(926,3318043),(927,3350811),(932,3350817),(934,292768063793922065),(935,3252517),(937,3350821),(938,15369511069),(940,3252519),(941,129754452705332),(943,3350823),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(951,3285297),(953,3350833),(954,14794766178158820032578),(956,727940178971584252433408524311),(957,3910998007541573992492),(959,3350845),(960,3187007),(961,981897982156013608),(962,140200484135007),(963,3252549),(965,3252551),(966,3285319),(968,14942340130748496445506),(969,1581225),(970,14610298737421724516418),(971,2089133),(972,1040435979809554582),(973,9150233644883486949441),(974,17114579119),(975,32039855016569794759639046),(976,4058752127206894788649),(977,3219805),(978,486445391383273513),(979,32040076413534073967444034),(980,3318109),(982,1107986125795016852),(984,80273342496875),(985,1482909),(986,2576123542324983460817662684602409),(987,8744801653059497803942),(988,756685010740740136),(989,1026900988382969956),(997,954843394345042004),(998,864771401797632064),(1000,123709554950289),(1001,1143994578694602878),(1002,963850593599782998),(1003,819735405523927094),(1004,1035908187637710950),(1005,1008886589873487968),(1006,810728206269186100),(1008,16712007893),(1013,140200484724847),(1014,657604719426961424),(1020,12685000861),(1021,981897982155816976),(1024,116561924366501),(1029,609128766018704253260907282575),(1030,14698610901),(1039,2048061),(1040,13758898333),(1041,7084401001952498221200),(1042,138003005079700),(1043,9076622340864584368191),(1044,3837377660033761050644),(1045,127557308375149),(1046,75323526479940),(1047,16712122537),(1049,1148553157863260349),(1050,7674633757517434462344),(1051,544992186539229222),(1052,936844941103202449),(1057,3984965149812410720297),(1069,3837377668281373466660),(1076,1013432525396541492),(1080,9076798003793396162710),(1081,3837377668281373466665),(1091,2150098844208105591415719610859524),(1098,981897982156210240),(1102,2150098844208105591415721020260358),(1104,8412530547011919970441),(1105,981901280825409620),(1106,1117012568181407864),(1108,1031421083033829512),(1109,17114521781),(1110,8560329705973257527462),(1111,1130525566757953671),(1112,1013396237888684168),(1113,8560329705973257527465),(1115,1116972980930379896),(1117,621516025942113148433950122048),(1123,1148517422661345425),(1130,981902380337037398),(1136,1008926177124515936),(1141,8191178622027588354190),(1148,1071984270032773325),(1150,1144034165945630846),(1152,56631157776466),(1153,463924093772251215),(1154,125909249368228),(1155,7969714098256210960517),(1156,21103644531929143198848045331077283846),(1157,56631157776406),(1158,1148518522240204950),(1159,131401304367238),(1160,1071984270166614182),(1161,140203706269907),(1162,1035926876180766772),(1163,572017629976780822),(1164,12953551008),(1165,138003206545556),(1166,129756869337236),(1167,34088551882774),(1168,2089196),(1169,9371810785588281720979),(1170,129754922844317),(1171,17114521813),(1172,10134519894),(1173,130304208306228),(1174,130306355789908),(1175,2023660),(1176,1425565),(1177,4058752127208035639337),(1178,495453140528439366),(1179,2089148),(1180,123709354033333),(1181,12148048029),(1182,2089189),(1183,105561572802624),(1184,92367433269288),(1185,1148553160883421371),(1186,977373484559269928),(1187,17114579125),(1188,1013428673481703560),(1189,140203236507820),(1190,15101075625),(1191,468429892758446116),(1192,140200014921878),(1193,127558718603460),(1194,968378385771675798),(1195,135255031472338),(1196,572017632124526614),(1197,17114693820),(1198,572024229194113079),(1199,8412724170455587283040),(1200,15101075639),(1201,855770251199168654),(1202,9999908916),(1203,3173137230899041058820),(1204,82472499675157),(1205,106115489931424),(1206,999885439275024526),(1207,30240126828564),(1208,16778108989),(1209,136905774579798),(1210,819737051435286580),(1211,1040432131183288470),(1212,1116974629257904180),(1213,1876156),(1214,1143996227424780340),(1215,262470492037476332793191841836),(1216,140203773141181),(1217,16711876791),(1218,60480052568151),(1219,16778797237),(1220,17114341552),(1221,14430150804),(1222,1148522370866495638),(1223,572008835561603134),(1224,15101190304),(1225,127008962412712),(1226,468429891147554852),(1227,16778698909),(1228,972863841108033671),(1229,103366375415956),(1230,15369355421),(1231,105015844151461),(1232,1679548),(1233,123709957988512),(1234,100617059377302),(1235,140200551833772),(1236,810736450055700532),(1237,1040457421158785193),(1238,463926292795531317),(1239,47834460618772),(1240,1013428677844189334),(1241,9261373529272213880982),(1242,130857454837968),(1243,116010759012502),(1244,1148518522441482390),(1245,1107986124788383795),(1246,46733808001044),(1247,17114800344),(1248,1144045712428294318),(1249,1126021967331434643),(1250,106115624149152),(1251,968374537145335958),(1252,12953452701),(1253,32989040254996),(1254,88515048603696),(1255,571992890495336480),(1256,571992890495352870),(1257,544992186538844167),(1258,972865490979455109),(1259,628941247698974383220416757902),(1260,9076816018191838306482),(1261,45633759518740),(1262,77077211823232327721869353),(1263,572010484829143110),(1264,140203236565190),(1265,274854729019115366590001463342),(1266,572008834085085206),(1267,1567303803656110161),(1268,53332622712849),(1269,140204243271902),(1270,32039670540121858879045636),(1271,262474724200294771623815618598),(1272,12685058222),(1273,77078097870495644843958422),(1274,32989040255012),(1275,100617461989524),(1276,55531511914578),(1277,572010484829167686),(1278,1126021967331868829),(1279,1044961022799618212),(1280,34088551882790),(1281,98966851551284),(1282,2089021),(1283,463926291520200745),(1284,628940642424331266672850813070),(1285,67103352950438941372235908),(1286,3984965149814021595204),(1287,12953559214),(1288,3837377660034230853670),(1289,17114325164),(1290,571992890495377446),(1291,869299194305052829),(1292,7969961830873688367239),(1293,69822679752751),(1294,98417364082708),(1295,97311141625888),(1296,454910295165706260),(1297,17114652865),(1298,1148555360443678935),(1299,1026926273861558336),(1300,1044961022799618244),(1301,8486452634044358377606),(1302,130857454665901),(1303,140204578291884),(1304,86321663098964),(1305,609136020532996765652402487430),(1306,55531511914516),(1307,68613292519146692971511956),(1308,468429892288561160),(1309,67103352950434537419497510),(1310,1026919676791791668),(1311,38387896237737305700835372),(1312,1026920776303419446),(1313,1148547662855143593),(1314,7563885732483294199953),(1315,103366375415972),(1316,1040433780048076967),(1317,105011884277870),(1318,15369412777),(1319,67623992074260),(1320,4058752127206357917734),(1321,554002134774620228),(1322,127558718603428),(1323,382843355278901268),(1324,99517749108884),(1325,1148539962918207636),(1326,69825297104947),(1327,436895898602676292),(1328,144296838723723621971026709771024144056324),(1329,140204243271870),(1330,47834460635158),(1331,30240126844950),(1332,8560320698775009263749),(1333,846764701413179539),(1334,74355948493288903081893908),(1335,7674624745369370738828),(1336,1031443076219043973),(1337,9371909852130196578344),(1338,7748434238013413949587),(1339,117110270566547),(1340,959367336481177747),(1341,113260906021007),(1342,8523260544995784310824),(1343,136905708339413),(1344,16712007895),(1345,10134519862),(1346,468427692124217361),(1347,936841641964216462),(1348,986391683225854100),(1349,7010483410271739207822),(1350,122060220833975),(1351,292766963879641105),(1352,8560320698774942154901),(1353,16712122581),(1354,118761551708317),(1355,136902083084340),(1356,9408866420359413891126),(1357,8302007728900203405472),(1358,972895731307806868),(1359,56631627538470),(1360,486445941139071012),(1361,14647138180723541983236),(1362,130857454641328),(1363,4058752127208035762198),(1364,16712122597),(1365,140204243140780),(1366,311994441502525245713119985710),(1367,936844940499099784),(1368,15503990999),(1369,13429698115552707969092),(1370,468429892288282644),(1371,140203705950380),(1372,16616688747296235092697038377055305734),(1373,617050326775963686),(1374,1318928),(1375,8412580035474758303764),(1377,1107994922022486151),(1378,6936754985170774499476),(1379,314470321470415540720478142508),(1380,468430991665971238),(1381,16711999704),(1382,9076870068535266418854),(1383,1144039658134085701),(1384,972877037261029509),(1385,1121524412534521910),(1386,1071984270166769703),(1387,12684861487),(1388,1013428677844263072),(1389,74357424264358147099336872),(1390,9076838540034976899143),(1391,118757994446981),(1392,118761551708293),(1393,136904701681880),(1394,129757876101284),(1395,869299193432563872),(1396,8781474434586324025489),(1397,126455112474729),(1398,846776241452892228),(1399,9224218770766104657956),(1400,6936791004618186072132),(1401,58830852235349),(1402,454893802491289620),(1403,64383048193579887799058468),(1404,6936759492618692567188),(1405,16779092156),(1406,56630687973398),(1407,106115020095636),(1408,1121524414615560360),(1409,124807187701924),(1410,140204511650014),(1411,124806717800596),(1412,118211795779765),(1413,1013428677173018784),(1414,8302021240249378193558),(1415,1040457422433992870),(1416,468418346275381265),(1417,1040432131183132807),(1418,67102135271650004267352209),(1419,125906363785349),(1420,136354543108216),(1421,1107986125795221654),(1422,1040449173949063318),(1423,1026903737162039396),(1424,1040435979809628310),(1425,14905446628856040955950),(1426,6752255998341136670743),(1427,54408155911284314405404804),(1428,999899734335553686),(1429,783720903901159572),(1430,119860593524892),(1431,6936718953624775065733),(1432,127005338443912),(1433,9113736533434378395812),(1434,15839232123),(1435,140200417616053),(1436,140203236270257),(1437,532369531816794499237045960839),(1438,1026944423052091560),(1439,17114800335),(1441,125907236102308),(1442,9076870068535266418886),(1443,9076838540037124833391),(1444,106115154362518),(1445,1148553159809417388),(1446,70126147164364328347664516),(1447,1130533264211607716),(1448,129757741613220),(1449,1044935730206638215),(1450,1148553159809441964),(1451,117110941851817),(1452,1013406682913554568),(1453,16712007863),(1454,68917036431391018933960774),(1455,1144039658134380649),(1456,1026920778719633462),(1457,1026937271394050132),(1458,7785350250756039655556),(1459,123709958062287),(1460,972894629648187524),(1461,1026919679208005684),(1462,64383048193582087023665250),(1463,1148539961508864150),(1464,117112082432069),(1465,103366241173637),(1466,1026940575633998021),(1467,382843355748802580),(1468,140204243140798),(1469,125356943515816),(1470,495452590638030889),(1471,99517480599709),(1472,1148555360442638431),(1473,116010624778388),(1474,14698602653),(1475,968371786755506323),(1476,118209647976595),(1477,468425493705179204),(1478,47832917008403),(1479,117110136520868),(1480,53332421550148),(1481,572010485097603104),(1482,17114521790),(1483,140202632470718),(1484,106115690905654),(1485,77078171589914098054824056),(1486,45633893752854),(1487,1540283),(1488,3910984495093021786156),(1489,17114521793),(1490,9076798003793396162695),(1491,1117015317564457080),(1492,1130507972356915350),(1493,247725470047715335),(1494,1004420928631717972),(1495,15369314468),(1496,118761551708181),(1497,125358017388685),(1498,68916630976868551216070813),(1499,609136625549358410580089585726),(1500,972895730905170070),(1501,69827176046639),(1502,129757875609757),(1503,69825296998447),(1504,91883048187080092137390096),(1505,1121522215525195945),(1506,972895731106496695),(1507,4021795574921199894572),(1508,616561844095923172157820411945),(1509,11275608104),(1510,32038895664264827462058000),(1511,125906162008116),(1512,1319008),(1513,140204243214558),(1514,17114579127),(1515,58830852235300),(1516,3837386676580274069545),(1517,247725470584791078),(1518,468430992672219143),(1519,486445391383175204),(1520,262473817100029646078455365636),(1521,468430992672809039),(1522,1148555360443490494),(1523,17114521783),(1524,1148536115364888630),(1525,3837377684772437008389),(1526,12483657775),(1527,1148545463832150192),(1528,486445941273698372),(1529,468429892825489444),(1530,9076766462650871070886),(1531,968378385771675814),(1532,1581237),(1533,490934144717955118),(1534,8523702366),(1535,69825297129531),(1536,846776247426293908),(1537,3837377684775725842509),(1538,1008892638194090080),(1539,468430992873545735),(1540,136354810806392),(1541,572024229395554336),(1542,108312969494662),(1543,468427692124020744),(1544,468396903785209861),(1545,1026940575633997924),(1546,815247201408360596),(1547,105011884277854),(1548,58830852235332),(1549,69826370846779),(1550,1040435979809603750),(1551,17114243245),(1552,932341890627543180),(1553,127008023109777),(1554,74357498236005666696560806),(1555,9076653868811559428119),(1556,1026919682631049351),(1557,33551454981403058733637638),(1558,14905446628855839596585),(1559,571992890025566240),(1560,1044962122311065775),(1562,53332018831392),(1563,116004651442244),(1564,21103644601263457654040081686669410348),(1565,15839232187),(1566,8560320675132892061853),(1567,468430992873914404),(1568,3837386668332527419400),(1569,125906363687062),(1570,463926292258414633),(1571,105011884048467),(1572,123314344747336099095494722),(1573,16778756269),(1574,12953534641),(1575,123709555343517),(1576,12953510048),(1577,77078097870501145153880262),(1578,122408425186410819356295234),(1579,119688342092277903713206338),(1580,572024777003687974),(1581,53332622827552),(1582,70126220825214540153864254),(1583,8302007724501015724182),(1584,1148554259790536824),(1585,138000857333908),(1586,9261373532570748764310),(1587,70126220933327874010955926),(1588,7674633752568625479820),(1589,17114800360),(1590,3837386668332997222436),(1591,9408911461862038323398),(1592,7564011834922329342097),(1593,2089165),(1594,936844940499099788),(1595,140204511772847),(1596,140204444549336),(1597,468427692862636064),(1598,130307430326404),(1599,468430991464718404),(1600,3837386691975785865248),(1601,463906499438460975),(1602,463901001544548359),(1603,468430992672694351),(1604,515041091276020755919761637440),(1605,1765480330611507246),(1606,544994935452770340),(1607,7674638256168252850309),(1608,1148538315999994054),(1609,2040023),(1610,1031372149128339476),(1611,727939573918184966781059522583),(1612,74961665921338911348727958),(1613,67102983767830900373586054),(1615,122604070322238),(1616,1031427680908943508),(1617,16711950519),(1618,2048229),(1619,16778780846),(1620,8449563661043385049253),(1621,136901278089268),(1622,292766964148117536),(1623,71939646349011352927617092),(1624,4990042280206309504228330138943636),(1625,609136020865042665328319053961),(1626,1044961021390258340),(1627,9076770962401871954055),(1628,1067410293070250052),(1629,9076798002144061571255),(1630,129754050429085),(1631,1540269),(1632,972877036052947077),(1633,136905708314840),(1634,972895729294057607),(1635,14496702599),(1636,16711983320),(1637,824251651279978631),(1638,968379483134885942),(1639,118757994430599),(1640,118761685516436),(1641,122056529387667),(1642,1040432130579153043),(1643,8412530547011919970436),(1644,62870636653085369849487496),(1645,1013429776952729733),(1646,468430992404308006),(1647,55312193634059060834254911),(1648,1044961022799421613),(1649,463926291520102436),(1650,2040039),(1651,756691059061342248),(1652,12483698857),(1653,127005875339414),(1654,851279296895164548),(1655,56631157776469),(1656,2576128490155799620174094440783916),(1657,720662262109577349),(1658,9076770979996407218326),(1659,91816133959767),(1660,130853695758417),(1661,17114800357),(1662,4021795574921199894565),(1663,2040037),(1664,140204444467390),(1665,118759538032776),(1666,468429893161099300),(1667,549711271021176837990968869006),(1668,1035925232349929606),(1669,4464575992129231691817),(1670,436899747497435168),(1671,4685909891720273322016),(1672,463901001544704022),(1673,6494042131851214160008),(1674,1126025813206352029),(1675,887308094182588581),(1676,15369412765),(1677,8523368657784919343254),(1678,15101313240),(1679,999917878962151559),(1680,140203101954205),(1681,14430150837),(1682,1148540514217672758),(1683,16778641565),(1684,15839273117),(1685,69825498636355),(1686,136904768684247),(1687,720662261975318589),(1688,139649319157824),(1689,17114341545),(1690,12685058112),(1691,140203236507855),(1692,92919471177863),(1693,16778797213),(1694,118760477474949),(1695,140203706294462),(1696,17114456254),(1697,137454792745133),(1698,106115489988780),(1699,15369470139),(1700,66526292647977),(1701,127008962420905),(1703,75323526398020),(1704,9076770979996205637767),(1705,17114775727),(1706,123709555318944),(1707,14430150813),(1708,38387195238940657437827113),(1709,16712122473),(1710,71939646596761015184359593),(1711,436884902009765905),(1713,2150098845719558045365482201071620),(1714,8781460923787038720052),(1715,74357498236005666696560809),(1716,1062977069368484009),(1717,106115020169376),(1718,9261373538069380432041),(1719,118209647952019),(1720,118761551200403),(1721,95669055627419),(1722,783714306629992593),(1723,17114579101),(1724,118761551700173),(1725,16711876777),(1726,571992890495352854),(1727,1062977069301235887),(1728,1117020816129425449),(1729,15089819494550180372486),(1730,609136020754362200886062203014),(1731,981889732597473426),(1732,3837283092687923503141),(1733,15839551676),(1734,1148540514217754688),(1735,10256777048639016419346),(1736,571992890495377430),(1737,90719708946482),(1738,12752183462),(1739,8412584596255567814788),(1740,7932955736241568268438),(1741,136904768659639),(1742,792726454291046533),(1743,549711270947254737214635131022),(1744,74961665921338909939384468),(1745,3837314625581896466439),(1746,391858252256043027),(1747,1013431976379072695),(1748,119311306784854),(1749,1837537925454880826),(1750,1044962118283944007),(1751,1648378493358686271),(1752,82473305383048),(1753,572010484829167638),(1754,1148555359436939454),(1755,114905475432480),(1756,17114521663),(1757,17114652862),(1758,1121523864859746468),(1759,1121513419298078901),(1760,8275537585286510760625446454632470),(1761,1108003718115508390),(1762,617050326306177060),(1763,15053115172981817532478),(1764,9076798001593970114583),(1765,3136216737647807332357),(1766,16711999701),(1767,544991085953720361),(1768,892989),(1769,1933373),(1770,972870438983204997),(1771,1783494729120989230),(1772,12282331302),(1773,454892702778163205),(1774,454899300049502253),(1775,123709554851976),(1777,172881056005568493751888534610895322628102),(1778,1040457423105196213),(1779,14698324125),(1780,12953551005),(1781,16577372317),(1782,13758931132),(1783,463926292795285545),(1784,16711606441),(1785,33539064520742),(1786,468430989786751023),(1787,495453140528414807),(1789,64380760599150865712545862),(1790,1148542163887775922),(1791,1482925),(1792,9371972902526926135401),(1793,954862087519248519),(1794,1130504121851306078),(1795,140203236106409),(1796,1148538315932745878),(1797,67103426624814250410000526),(1798,47832447107091),(1799,234198726703366148),(1800,100617059401897),(1801,722988418703555085364703068164),(1802,14315123789751604518916),(1803,139648111247486),(1804,9076694401208206639236),(1805,92919269867653),(1806,123709957972128),(1807,123709488275652),(1808,8191327264454791561351),(1809,69826371084375),(1810,544991085618315332),(1811,91812912316438),(1812,53332622811168),(1813,17114652853),(1814,136903760986196),(1815,252559716987521837668862312452),(1816,8486529194685113376822),(1817,12876304794493026664514),(1818,262471399174598938578800705602),(1819,17614360195764928077432756408097587204),(1820,21103746020740325405992512624756146180),(1821,8781695141205171814550),(1823,8412679160296561352741),(1824,792726454156722215),(1825,628944875140655635248625090734),(1826,9408875428115539132518),(1827,1071984268623061157),(1828,9150598490336890830968),(1829,262460819745340580137078677510),(1830,140204444598494),(1831,572017632325853246),(1833,2150158270771006118239079124811820),(1834,136900472766504),(1835,262470492037476332790507159556),(1836,1040432131183337622),(1837,468427693399597124),(1838,4058752127205888016406),(1839,999917878961954963),(1840,454892702778335252),(1841,1044931881915957381),(1842,1933491),(1843,123709488234689),(1844,1013427577929916553),(1845,118211661512887),(1846,126455179427904),(1848,8707894651363545030829),(1849,69824827506767),(1850,1031424931324543121),(1851,864795044384989340),(1852,1130531065188163753),(1853,8560329705974398263431),(1854,74959636432663048817983553),(1855,119687567288493311217205314),(1856,722987208486467894123423760388),(1857,102266461036689),(1858,117661570228361),(1859,81917307691044),(1860,1040457423172173988),(1861,9076870068535266394247),(1862,55531042127892),(1863,123709488275589),(1864,463904850171043881),(1865,4464575966839121977352),(1866,114905944997956),(1867,468430991934488644),(1868,1148555359906750654),(1869,33551602663459632861003820),(1870,116561924366485),(1871,140203101970601),(1872,761196308493156485),(1873,423386199232012307),(1874,972895729294246024),(1875,17114652735),(1876,572008833883758630),(1877,8560329682332012560534),(1878,16779149373),(1879,69826370822199),(1880,2150187976193350061137708989063174),(1881,1126029652771880996),(1882,454910295165779973),(1883,38387232159450402621153321),(1884,3910998007541573992485),(1885,53500871151672242982952998),(1886,10773132750418941878293),(1887,51683154124870),(1888,468429893160902701),(1889,118208238616712),(1890,15089914069593136472110),(1891,572013783833829438),(1892,38387232159441056772317225),(1893,123709488275639),(1894,707147614802550920),(1895,3837386689776091324457),(1896,1130530512345358486),(1897,4685909895568966598718),(1898,88515048620080),(1899,468400752277372935),(1900,1004372540053184550),(1901,9150242665829321703544),(1902,1652879341253935148),(1903,126457663250599),(1904,90713736257586),(1905,454896551270432809),(1906,495453140528382039),(1908,468429893160738821),(1909,103908211408944),(1910,118761551200325),(1911,126457663250575),(1912,572024229798355023),(1913,69825901322327),(1914,1643872141999194156),(1915,3837377666631099293704),(1916,3837377684775725506565),(1917,4464575992130506661895),(1918,468427692728123400),(1919,3837377684776531107872),(1920,69826370871355),(1921,17613609726801645310645872814238875652),(1922,2576170584953281332432423753203756),(1924,468429891953074246),(1925,117661570228367),(1926,262474118076930293647676858374),(1927,14905541226988472623148),(1928,191321466445903),(1929,1581213),(1930,16644579448),(1931,972894627433619589),(1932,262474119626695511910847709250),(1933,972863841108107399),(1934,8707908164911004885168),(1935,463926292661051433),(1936,860257354729111639),(1937,125907034931377),(1938,1148555356752224430),(1939,554003234286264358),(1940,468418346409598993),(1941,119989097627488584571437060),(1942,119687567144360528807575596),(1943,8412724196295184293984),(1944,468430991934283783),(1945,468430992672546863),(1946,212945636320753039272520499204),(1947,7748456756011550802067),(1948,1067452079277383812),(1949,31435797966661147397955637),(1950,119989023840511190087385094),(1951,90713400713236),(1952,77077581330138582339649705),(1953,9408965504505998737472),(1954,17114603703),(1955,468412297619251205),(1956,66527232188501),(1957,17114325173),(1958,1035933475532513344),(1959,441403896880578610),(1960,1076487319165960318),(1961,17114652855),(1962,140200551760044),(1964,31435797989182994966487072),(1965,752158319288500311),(1966,130857454510253),(1968,4685936901221664596009),(1969,140200417616029),(1970,136904567062696),(1971,140204243198109),(1972,1107989974220161190),(1973,1062952874676174942),(1974,15839486140),(1975,1044962114592628775),(1976,572024230267854903),(1977,15369412734),(1978,140203370447031),(1986,3910998007541574017070),(1990,454899300049461268),(1991,17114652847),(1994,98964503035956),(1995,12282405021),(1997,1328591578431897606),(1999,123708011618480),(2005,105557411676212),(2009,74357498236005667501957255),(2011,9076667379610442629270),(2013,468400752277233669),(2015,891803995751981191),(2017,7181320242),(2018,234199826416320516),(2021,7305658333200229924999),(2023,292763115857453076),(2025,3136189716049103593478),(2027,243207025469734916),(2028,319785261900906500),(2029,1031448572636536996),(2030,1876029),(2035,103360670351410),(2036,123158255108150),(2037,69825297096763),(2040,243207025671061508),(2041,28412966863737468869582852),(2045,1837537925454864445),(2046,869299193499615389),(2047,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a8469c8a750fb1 0x205c6d981950202 0x1a5c34a80d511ba 0x26b467f8b5c9063) (w 0xd824d6c4bb082a 0x26b447888311ab6 0x122c23484f908f2 0x17c443143618c2a)) (q (w 0xd840ab8cff1956 0xd86234831708d2 0x205c40a85f102ad 0xbd467286bf1bd6) (w 0x11a41b084d31786 0x30020abc4690c2e 0x39f409d436193e2 0x11e62a48db30202))) (q (q (w 0x3e3c32e87f91341 0x23b42f888f3160a 0x11e447f86d118c2 0x99424580d5032a) (w 0x147c47188f708d2 0x13e440d84d309de 0x38bc50a447982ae 0x2cac12985a68c2b)) (q (w 0x17c44798bbd0c76 0x264469c88ed0852 0x13bc0d685ed0aa6 0x11e440d88f704ca) (w 0x55c27c80d508d2 0x21242fb88dc82af 0x307c4d38dba84cb 0x18042fd884a88d3)))) (q (q (q (w 0x214c2fb88f488f3 0x154e1df8a4e89f3 0x277c7548f6f0de9 0x11ac20345a78a92) (w 0x20c61c685a68d7f 0x26b60ab84790045 0xa6c65286910d99 0x18cc2cf897b13e2)) (q (w 0x1a4c350832a8537 0x2b941368628949f 0x17b45758ac18b3e 0xa6c5754b418c66) (w 0x17b44d6897b1682 0x269a14dc1570046 0x8a4d6cdbb1c0e 0x9447a04b4196be))) (q (q (w 0xebc637856d19d2 0x1b446dd8653160a 0x8c2f68b4116bb 0x290a5e1c29b02ae) (w 0xebc67482550c76 0x55c5a08dbb1aa6 0x2d065e186930536 0x22cc080840d14c9)) (q (w 0x8c2f6820d1d56 0x2f0e7a4815694cb 0x2f0c600c5f511cd 0x55c0118b411867) (w 0x257e4af88dc9683 0x191419883850de9 0x4042f385e50d42 0x1adc4ef84f7081a))))) (q (q (q (q (w 0x3d2446d8c618a92 0x8c2f684bb041a 0x21544188860993b 0x236c418887a9957) (w 0x8c2f684bb1e92 0x122c5a0829b193a 0x45458e4c9d82ae 0x9ca69cc29b09de)) (q (w 0x156c0a784df01aa 0x26446098e73013e 0xd5440a81a11342 0x2f45c68ab90202) (w 0x21ec1c68d9105b6 0x229c47488631a72 0xa6c10f84bb1786 0x32742e3848b1682))) (q (q (w 0x27e0ab80231866 0xbfc22d8ffb0bb1 0x220c16d81bb09b6 0x12ec45c89af14ca) (w 0x3f6427b42738b8e 0x17662a4883113be 0x32f405e827b0c29 0x3642ec881310f2)) (q (w 0x26bc0028a6501ae 0x87c24584bb04e6 0x6f421c85c70b46 0x18cc2de83ed15ca) (w 0x17b414d859f16ba 0x32aa139c1570046 0x2d74139886d14ca 0x167c21c848b0976)))) (q (q (q (w 0x8c2f6809f0536 0x8bc521427382ae 0x8be3198ae5088e 0x9cc25486331779) (w 0x27c14d848b0776 0x20747088c3c84e7 0x8c2f68439127a 0x293a254c1570536)) (q (w 0x1fe457d45d9822a 0x17644a883b1103a 0x12a434c86a1022a 0x6ec62444a9813e) (w 0x23ec47a88831206 0x12ec4d784db127a 0x6ee0418273013e 0xbfc06b80d91ac5))) (q (q (w 0xb6c4b780bd1906 0x12ec47d88f51106 0x27d42db46158106 0x1a4c30a895b06aa) (w 0xfb45a185bd037a 0xa6c01185ed0376 0x122c139809f0c66 0x3b8448241bb82ae)) (q (w 0x1a4c7b388128b6f 0x256c16d83550b6e 0x12a40dd88e510f2 0x6ee14d809f0c66) (w 0x21b44ad836d1009 0x27c31985a30376 0x10bc26f41bb8536 0x277c27b804b1fa6)))))) (q (q (q (q (q (w 0x55c01184bb0a92 0xdb42fa88dc86db 0x10be0ab8023062a 0x1bd42e482871c5d) (w 0x2794025838d142a 0x12ec2a489df06da 0x1414d821f0046 0x2ae21b6c1570916)) (q (w 0xb6c05e81fb1ac6 0x237c43c838d142a 0x364217836d11ba 0x12ec0028c9501ae) (w 0x27c2d1829b043e 0x6ee24581bb04e6 0x9cc1b6c5f510c9 0x6ee0dd81570046))) (q (q (w 0x10be47a8f63102d 0x8c2fa893d11e9 0x12a60ab8273013e 0x14f4665810f1819) (w 0x205c0d68baf1886 0x2ae22dbc5f501aa 0x2f61c682db017a 0x2f430ac5f510f9)) (q (w 0x35c4bd83550b6e 0x12ec2548005192a 0x87c0ab80230916 0x9cc04f85a30536) (w 0x8c139836d0376 0x3b460a409f82ae 0x6ee2fd88da817b 0x3e5c40b85ef1029)))) (q (q (q (w 0x327404f81570046 0x172464c881684e7 0x36cc754810113be 0x15241398e31071a) (w 0x13bc5a08c9d12be 0x8c35d84bb09a6 0x293404f81570916 0x952139c09f0536)) (q (w 0x3002245c9f1173e 0x39a433f44a98bf6 0xaf432b8b311aba 0x13bc6ff848b04a6) (w 0xa6c04f82730bda 0x8c25481570046 0x441f5415782ae 0x55a139c015002e))) (q (q (w 0x27e14d809f149a 0x2ba20abc6990dc1 0xe5c498429b8586 0x16de0e288288977) (w 0x221a2e4c4c914e9 0x20a67c683050396 0xde449882c107a9 0x33ac3fc8c4a9063)) (q (w 0x22e61538c2e914f 0x2c2481c091030d 0x24160488187090a 0x7a24a8c27b1a29) (w 0x7a611c8e6304e2 0x2fb2138c29104a9 0x5b4591814d0102 0x6c07c871302d2))))) (q (q (q (q (w 0x179448887068103 0xe9c37783850c8a 0x1adc2a48c610d0a 0x257e34c8ca68e0f) (w 0x22ce1f583e71165 0x20a24d7cb231051 0x30a414c38f077e 0x18343834a4385be)) (q (w 0xb741804a4f841a 0x17ac3508c1c94cb 0xe9c2068645070a 0x1adc27b84fb12b2) (w 0x29ae0738a6a9663 0x2d061ac8cad0609 0x12141518d730309 0xd9c6264487890e))) (q (q (w 0x15241d385a69687 0xc8c02684fa8b4f 0x325c50a4b5d820a 0x1b1c5db4b9f9b22) (w 0x17925d7c6910d32 0x19d4335823b1d0a 0x19ae30685931346 0x268c3358c290851)) (q (w 0x19ae30685930f6e 0x178c24680150851 0x13ac52483ff0bce 0x1a4434d86d50da6) (w 0x8b233ac6090b3e 0x5c1f247b78566 0x2ede20283ff002a 0x2dd400b83e909d5)))) (q (q (q (w 0x24c25bac0150022 0x8343834bc38426 0xf7c1f084f48e0f 0x2a8c23f846287bf) (w 0x1f2a1f0c4fb12b2 0x5a40b6807b0296 0x13dc14583a688c7 0x27f21f0c3e112b2)) (q (w 0x6d24acc6d3098e 0x204a0dac1c5037e 0x2b2a551c8070e0e 0xe246164acb8a2e) (w 0x2eda5f6c3cd078e 0xb6c0da4c01898e 0x349a0dac3150106 0x349a60ac6d11f1e))) (q (q (w 0x153e36887970a9e 0xa8a614cf631341 0x82415d808f076e 0x19860cb8d750cc2) (w 0x1b446dd8c77194d 0xd1c1c14c2f8d5e 0xd401880ac868f 0x6fc3b24c338812)) (q (w 0x1d645cf4c3d85fe 0x3fcc1f04b9f8eca 0x1536002854d0982 0x14382872701b9) (w 0x310c01282fe9887 0x31862618ea29897 0xbfa63bc1971ae9 0x130c27b4c958d1a))))))) (q (q (q (q (q (q (w 0x277a64bcc431fe2 0xe9c37a81eb1b5a 0x32661c6854913a2 0x280264ec0650451) (w 0x13d2655c39303da 0x43c66a4add95ba 0xe9c56e86f4995b 0x38c07987da95bb)) (q (w 0x2b604580ac99ab 0x1daa675c0ef1025 0x2e346308dc10506 0x242426181031c1a) (w 0x272c12f82db15ea 0x4145d54d3992de 0x34e616d8d391757 0x13926a6c4af06bd))) (q (q (w 0x4400b83e907ca 0xe6c40684af002a 0x6846adc5190b2e 0x1b8476889309abb) (w 0x9526b0c3551026 0x1a7436a863b1cb2 0x3b8a6b9c6e10dca 0x236c31581c51542)) (q (w 0x2dc2550cca50dba 0x36b62db887301aa 0x335418082171375 0x395a4ddc6b701aa) (w 0xfc42a68e731b46 0xc1434682df004e 0x140e28ee310e6 0x5b4409454d8c02)))) (q (q (q (w 0x1814314826f1582 0x236c2cf863315ca 0x171c6b089bb0a9a 0x2c74424831511be) (w 0x26ee5e884ef022a 0x8ec371826f1e71 0x1834674806f175e 0x18041598fba8477)) (q (w 0x4e4621806d0fe6 0x1f6c11d88491a72 0x29ac0b68081029a 0xd541ab881302d2) (w 0x33ac46f8005013e 0x414080838d171a 0x21e450a81eb1b22 0x272a11dc8e31376))) (q (q (w 0x335616d8c4b9896 0x41466a8bd10475 0x27c1c68d91171a 0x8ee47189bb10f2) (w 0x2b9248cc3551231 0x6f446d8d398c66 0x212448c82ff1dc6 0x8ec446819f0f26)) (q (w 0x238c4dd887905b6 0x218211dcd5d11ca 0x139211dc23b1aba 0x373411d49bb8812) (w 0x35860a788a28477 0x16dc06a81691322 0x25ec4d088c116c6 0x370604f8355101e))))) (q (q (q (q (w 0x37042a689931181 0xc5408a8b1d108a 0x22fc46285c709de 0x8ec46588c910ba) (w 0x156c3354de1813e 0x268442288a30c76 0x37044bd89910dca 0x4140f58cd506aa)) (q (w 0xe346c88a15171a 0x21742778de110ea 0x8ec46488cb117e 0x35840b4466b813e) (w 0x35440789911042 0x2b944604d6186aa 0x2bd46e0c1bd125a 0x370417f4de192de))) (q (q (w 0xb6c6f08d611dc6 0x25344228c5110ea 0x217445f866b1112 0x22fc0d0809f0476) (w 0x228a335c09f0476 0x35861aa8b0b0736 0x8ec45f850d0cd5 0xb6c771423b813e)) (q (w 0x19ae10d83268a1b 0x1392580cb010d89 0x19745824dc1898e 0x34426f0cc730da2) (w 0x260437f4df985b6 0x31cc3c1856d126e 0x3a5a4c0c3a91a82 0x1acc6924e07892e)))) (q (q (q (w 0xea450788330f3a 0x18cc3028ac09067 0x19e431981e89583 0x1fda524c60d1492) (w 0x3b3c3954e11894a 0x20cc3ce85410ada 0x24dc1d48d41141e 0x20ce4c08c7315d6)) (q (w 0x17e476749818f26 0x12e43448af69c63 0x5fc2bb818695ef 0x8b22bbc08f120a) (w 0x3ca2482c1c50bfe 0x25ec4774e3d894a 0x67c07a8afe9ca3 0x395e1a286a495ff))) (q (q (w 0x39a631d82690cf9 0xfa472b4e6f890a 0x5c008801504aa 0x36ec6a0856d0c4e) (w 0x1a9c6a986d11a02 0x24f43cb86e1194e 0x1a9c6a98c730da2 0x1b441db8ca69a03)) (q (w 0x313429683d6876f 0x67c339837706ce 0x146c54986c50d22 0x354e67b83288ce7) (w 0xb6c3d289711dc5 0x398c6cb86de92e3 0x35ea0f4c1e90472 0x1b4c5db4d7b8a36)))))) (q (q (q (q (q (w 0x2bf229ecca50a7a 0x365e0fa83230d1a 0x356a580c51b1601 0x1a6c5504e578366) (w 0xfb44214aa19b5a 0x1b9434d862b09d6 0x2a846d6c3550dc2 0x11da550c5b701aa)) (q (w 0x13aa23bc4eb01aa 0x8d201bc5c3006e 0x8d61b38a0f189a 0x1acc55b8e6f13d5) (w 0x156458243678cb2 0x39be0d68d5a9cc7 0x1e720d8c1b11ab5 0x2dc45784e7d8aea))) (q (q (w 0x2bc64c3869b06e6 0x173258cc5191631 0x131c5b645cd941e 0x350446e88e10b36) (w 0x31cc67583b71b76 0x236c0dd89210c56 0x35fc12a4b6d91ca 0x1a6436a843919d2)) (q (w 0x22425b8c6130c66 0x1d643e44ceb930a 0x26ee57089ba8f93 0x2ece2758bb302cd) (w 0x56a5b8cb710a79 0x32e0c381850196 0x198c10a84250bd5 0x109634a84ea842b)))) (q (q (q (w 0x1b8431c869b1375 0xb6477146638dca 0xfc47608bc69377 0x7145038ee3191a) (w 0x34da6bfc59b0bf6 0xedc37f4d378ac6 0x12bc4514e858ace 0x122e6ff848a9d2f)) (q (w 0xb44417869103d1 0x2b243da41e98c2e 0x1ed60fa84150c02 0x27ba38fcde50e3d) (w 0x18e445149ef83ea 0x288c4194ac98dca 0xa1c5f18dd69067 0x1c344c28a9f1202))) (q (q (w 0xc1434680b9004e 0x18ac4ad83551dc6 0x71477d8a070b5a 0x2e637385350b36) (w 0x19144ad8f5d156d 0x261430c886f0c56 0x1aec2e389ef191a 0x71417a82671126)) (q (w 0x2242133c83f111e 0x31cc36882671e86 0x109453142679066 0x18ac2d583b707da) (w 0xd544e580d51242 0x350473e8f54884b 0x191421286e09067 0x2bac368859b130a))))) (q (q (q (q (w 0xe143c244258b8e 0x7d474887a119ba 0x2bac212884b082a 0x1fac4c244258b8e) (w 0x2e441e8785876a 0x304a05cc5c715d6 0x2f543f5c5750ada 0x31cc21280b910f6)) (q (w 0x213440f8ee28173 0x24863688c2f084b 0x248447387eb1609 0x1fae63986d105b6) (w 0x18ac395836712b5 0x1a2c6fe85ad098e 0x109443e81c505b2 0x1b443138aeb109a))) (q (q (w 0x368c389436798e6 0xb7416f8027185a 0x3b8c43983050d1a 0x189e2fe81c517ae) (w 0xf143138f531079 0x15041c283df140a 0x1b441b38b051b76 0x99e13380b90fd6)) (q (w 0x239c43d854f1029 0x2e605c87eb04ce 0x99e41d80fb1005 0xd9e37f879d1e49) (w 0x39121efcdef04cd 0x21944a3854f8aea 0x1fae617862798e6 0x15b44a343df87be)))) (q (q (q (w 0x218c7a58d411826 0xf7e63983df1243 0xd9a3c2c78510a9 0x307c3688ab71a4a) (w 0x256e322898486cf 0xf7c639878506ce 0xd9e05c87eb0172 0xd9c43d830b10c5)) (q (w 0xe9a05cc0b907be 0x33744858901063a 0x13bc4298a730617 0x7145eb89ee86cf) (w 0xf7c1b3884887bf 0x3c4c40143678bde 0x37a440e43df907e 0x3eea3c2c3551132))) (q (q (w 0x31844f7cc431f0a 0x2eac2a48cab1fd6 0x3b8c5eb878505b6 0xf7c2fe81c515ea) (w 0x23721efc2db013e 0xbd41b383df0476 0x1e160d78c5087bf 0x1a3426086471afd)) (q (w 0x20fa55bc901130a 0x2ada6bfc83d0b62 0x35fc29a84a70a92 0x67c48c854c8a6b) (w 0x35fc2fe81c517ae 0xd546b94919894e 0x224443781150a9a 0x17f40e28bd71232)))))))) (q (q (q (q (q (q (q (w 0x14d629a84a71afe 0x24664248f2f1541 0xf7e05c83df0a6a 0xf7c4478f131029) (w 0x3b8c06a8dac87bf 0xb6c4298e0115ea 0x11fc1438e9a8a6b 0x2ffc1d386f513be)) (q (w 0x15245fe838d142a 0xb6c1b38ddd0a6a 0x5fc298818686cf 0x28c25988fd0dee) (w 0x4540ce84ad059e 0xa9411680690ffe 0x191431586790cee 0x220c0e28985191a))) (q (q (w 0x392a051c5ef10a6 0x1924603868d1bba 0x2a7c4c2890b1202 0x2adc5ff8bfd0bde) (w 0x186405185491a56 0x26ea051c6bb0b8e 0x4546b98e5906aa 0x23d4441881d1262)) (q (w 0x17aa298c0a310a6 0x24c32b83b113ae 0x2f0c0778a371262 0x4544018bcb0127) (w 0x13bc426883d0d6e 0x41c38a8b228a6b 0x368c27b80b70a9a 0x24c406a827b15ee)))) (q (q (q (w 0x15245fe88170b6e 0x35ca2f5c5fd038a 0x19de1aa8807022a 0x2bdc3638e73147d) (w 0xd6433b80ef0dc2 0x2ff42f5854d06aa 0x14d42fe81c50a92 0x2e41b380a30a62)) (q (w 0xbfa051c91907be 0x3f5c38a81c31646 0x7dc34684c3020e 0x3374485890103e2) (w 0x152423c88e90f6a 0xd6476e43679096 0x1bd466a8e730c9e 0xe346308bab074e))) (q (q (w 0x14c65ff82db1956 0x45440a81950125 0x239c298887b0d6e 0x212c477854906ce) (w 0xf7c05188db11d2 0x24e05c809f09de 0x28e41d8aff107d 0xf5a1b3c0f515e1)) (q (w 0xe962e682c1074a 0x14c642b83df833e 0x21a29ac0fb1011 0x14d2043c24d0586) (w 0x28c2fe853106ce 0x3ba471c40a38126 0x1bd47548683050e 0xe344ae8c61074e))))) (q (q (q (q (w 0x20ec43683678a92 0x200c1b3881c8a63 0x142fd853101f6 0x1b244808a3e86cf) (w 0x18c77b8c390982 0x9ec161808f0162 0x1f9440281971262 0x38a424b8499094a)) (q (w 0x152443385fb0b0e 0x1b43ee453190b2 0xec4161857700e2 0x1f9408a893114f2) (w 0x14c40c5818d100a 0x13bc42a883b10da 0x3d40ce864c8a63 0x17ae07d881c8a9b))) (q (q (w 0x1294403854d0fbd 0x15362a480fb0b0e 0x62c40380f50c99 0x14c407d85eb0a9a) (w 0x2e404980a306ce 0x2e603487b68147 0x21841b3c0fb1025 0x28e04980a30a63)) (q (w 0x28c43180fb1029 0x260444840938126 0x2092051c6d1160a 0x15362db86dd01aa) (w 0x1f1c5be8c450ca1 0x193670382348b6f 0x193e41f8d291005 0x1ed604986778c66)))) (q (q (q (w 0x13e41f6864d176d 0xdcc560803711ea 0x1a6434d86d306ee 0x24fc49e8ca512f6) (w 0x378a27cc6330b46 0xb6c5d58c610722 0x161c0c580ca8c9b 0x8d424b8489090a)) (q (w 0x309c48540cb9a52 0x32c437889119ba 0x11dc5608bb70c9a 0x39945fe8d2b05ea) (w 0x1b5434d86910c66 0xe144bd83550da6 0x152465286c70de6 0x245474a40cb89f2))) (q (q (w 0xdc62683ed0cfa 0x18cc1b983771582 0x1b5434d869912f6 0x34d442b4235994a) (w 0x1bbc32280cb046a 0x1524652897b0d8e 0xdcc31440cb89f2 0x32944bd869906ee)) (q (w 0x180406542358c66 0x2ea2065c0930f6a 0xe1441e810103d6 0x1bcc4ae890b19ba) (w 0x13bc4a08a73109a 0x325227ccaeb0d8e 0x193666e89010446 0x67404882a50161)))))) (q (q (q (q (q (w 0x18c326857f079a 0x10dc21d87ff092e 0x193647a8415150a 0xf3424b82a50cf9) (w 0x2a0c0c347b58b0e 0xcc23dbc489090a 0xa3c16187e71506 0x39a433e8383133a)) (q (w 0x1ed40c5818d0f6e 0x1bbc4ae83850c8a 0x13e432685490de6 0xfb42028bb715d6) (w 0x168c17a8ac108ee 0x18cc732893d0776 0x1b54363869b0d22 0x25ec1aa8ca50da6))) (q (q (w 0x2d4418484ea8707 0x24f47b9886c8613 0x99e1c1826689f3 0x26741618f5b15d1) (w 0x1ed40c688050fca 0x3adc42a86ef0c8a 0x18cc56088650bee 0x25ec1aa8ca50d8e)) (q (w 0x99c1c184f90a92 0x2a0c58d848a84cf 0x10142a4895d100e 0x13e413380fb0612) (w 0x1a4434d86c70706 0x32c3198ca512f6 0xb0c12a40cb8126 0x674058826904cf)))) (q (q (q (w 0x18c03487f30122 0x105421b843b092e 0x99423b83ed176e 0x212417a8ac111ba) (w 0x1b4c36a869b0196 0x32c2988093194a 0x21e40db83308197 0x25ea0dbc385071a)) (q (w 0xce2049c0930196 0x318462140cb9a6a 0x66607a819884cb 0x28fc0e489951bb9) (w 0x38cc29f4309885a 0xe0e03681388673 0x1f4a23bcd0f0b0d 0x30cc03684eb0992))) (q (q (w 0x23c03f807b0162 0x3bc6ba82c318ea 0x2dd227cc81d0ffe 0x1ffc27c84b3095a) (w 0x161c0c5818d0a63 0x23ea29fc81d01de 0x53c5d9464d97fa 0x14fc0c58453098e)) (q (w 0x114e40e80ef0b0e 0x14c640e80ef0a61 0x31a043c08f010d 0x152423b40c78586) (w 0x1ed66d786ee8a7f 0x1f3c3dbc685074e 0x1de427d49158f22 0x1de648084150d12))))) (q (q (q (q (w 0x3bc63b8605018d 0x18cc40e87ff11ea 0x2c403687d2818f 0x31dc161808f191e) (w 0x65424b84a50ffe 0x250616185769233 0x1ffc25984ad11f9 0x10cc75f40c7818e)) (q (w 0x16142c38e291c6a 0x15e404948fd8a7e 0x37dc30e8aac932b 0x24040fd86890982) (w 0x1e4c4ca499d99ba 0x21ec52788e69377 0xf5c14e8a0e946f 0x205a53cc0b107b2))) (q (q (w 0x312a550c81d185e 0x1b4455bc6e106aa 0xb6c5ae8abd09f2 0x129424b8c61013e) (w 0x67441a4ae98b0e 0x21b43ff848b00ea 0x12944ce8ae90fd6 0x38a400289950932)) (q (w 0x2ada574c587092e 0x2ade36882db013e 0x28e6398d8d0145 0xb6c5ae8c61156d) (w 0x114c24b84f8956f 0x114e0c58899031a 0x2ade57489bb156e 0x37ec24f84991339)))) (q (q (q (w 0x114c4b287eb082a 0x2ba44dd8005013e 0x20e46ba47eb956e 0x257440487e901de) (w 0x27c55e83390d92 0x26542528839800a 0x23c04b84b6956f 0x195c31c82a30cfe)) (q (w 0x24c45de82bd0412 0x18342d383851012 0xc2c4ca85791122 0x1bd41438b9e812f) (w 0x335450a838d06b2 0x245225bcbfd17fe 0x12dc04b49158982 0x27c16d830b16ba))) (q (q (w 0x31844dd8995043e 0x14d442b40978fd6 0x24047398c2a8a6b 0x1bd41d38105050e) (w 0x14d41c689e51d52 0x26ec4ca821f012e 0x130c7cd40978fd6 0x24043bc890b0092)) (q (w 0x26b4448853599ba 0x265410f889910de 0x279a3f5c0971376 0x1de426087570f46) (w 0x10bc43e47a39202 0xd541e383851b76 0x1e8c27c86d10dc2 0x265410f809f157a))))))) (q (q (q (q (q (q (w 0x129424b87eb012e 0x2dba217c5850b0e 0x1f9c692880702ea 0x114c63987970cde) (w 0x2654217818b031a 0x10be3f580971376 0x240448581eb1649 0x21bc527889119ba)) (q (w 0x28dc18484f488a7 0x38d43d184c10d92 0x11dc2c385851c52 0x1e52184cbfd043e) (w 0x1a1426087591de2 0x13e65fe89010ef2 0x7243458beb1fe1 0x28fc0258ddd1f1a))) (q (q (w 0x130436484f709ea 0x1bcc5e38a528cdf 0x41c05b88291f1a 0x13dc27a804b085a) (w 0x1ccc2c187c70f6e 0x19bc3ba83390ece 0x3f5a083cbfd000a 0x10f41fb84c30082)) (q (w 0x103c72d8e7309f6 0x13e451b81070932 0x41e0028309043e 0x16ac0e48683147d) (w 0x10dc20a8a3717e6 0x127c2c1846708ca 0x41e22981070882 0xc263f3897509a1)))) (q (q (q (w 0x13441848a4f1c21 0x38d426084f70202 0x38a425284f912ca 0x1423b85870b0a) (w 0x1fda337c21f17fa 0xc262688309149e 0x404541801b07c1 0x259429a80050612)) (q (w 0x41c229866f031a 0x265410f809f085e 0x134204bc0971376 0x41e40387df022a) (w 0x199a184c17509a1 0x1d454388350122 0x31a1f0c67b033a 0x38d441c8521133a))) (q (q (w 0x27c4dd893d0c9a 0x25c7148005132a 0x161c2528499092e 0x2ef4448442f8b0a) (w 0x18cc404893f0616 0x25c2d189bb132a 0x318418584b68a6b 0x14f2337c2db16ba)) (q (w 0x1d463b8835095a 0x24f440e87ff01de 0x169c1d382f88fd7 0x6343f5838d0cde) (w 0x27c3098a4d0a6a 0x62c04b8995043e 0x188c43242f9885e 0x114c49f442f90aa))))) (q (q (q (q (w 0x220c58e88f488a7 0xd6450f867a8a6b 0x14d47118a3f0c8a 0x149c27b810108a6) (w 0x24f432683390982 0x12643d18d69085e 0x161c2c28e29092e 0x1410f809f09de)) (q (w 0x293431986130b46 0x168c3c98452885f 0x114e4ca809705f2 0x2a8c73a8f5b102d) (w 0x13de2bc88070fbe 0x105427c849f1bf5 0x19be5de887c89f3 0x188c3d1c3090fed))) (q (q (w 0x13dc07784f90cde 0x184c002821f09de 0x114c0c687eb0c66 0x25c4ca842f0316) (w 0x1ca4441409785f2 0xc26077830885f3 0x179415d829f0aed 0x198403a8c7702ea)) (q (w 0x21f43f38609041e 0x2d5c447420f81de 0xf8616983e0885f 0x2ab2229c1031e55) (w 0x26142cd81fb1dfe 0x151c00280a3153e 0x152444c88930a86 0x28e4dd888f012e)))) (q (q (q (w 0x13de5ab8d3310d9 0x1a544ac83470a6d 0x3546a08b7916ea 0xd541e389cb070a) (w 0x1b4463989370f2e 0xc8a1a3c2f50776 0x13cc3068f5115aa 0x166c21b88f5081a)) (q (w 0xce422e8eff07e2 0x23ec2a185470b12 0x334c4ac89190a92 0x23bc40e80ef032a) (w 0x15044ca809f068e 0x25c05182db0a92 0x26144784347800a 0x261449044f98c3a))) (q (q (w 0xe1437f86450c4e 0x2c1449b8355078e 0x322a337cc730da2 0x261454f8767050e) (w 0x17ac43644f989f2 0x15242a0866f0bd7 0x28e1a380a3012e 0xd1e2d18549127d)) (q (w 0x23d40f58f510bc9 0x103427984150646 0xce422e8465086e 0x23ec2a185470b12) (w 0x334c48c44f38a92 0x3bc0ca895909e6 0x27c309893d103a 0x15242a08005132a)))))) (q (q (q (q (q (w 0x13ce16d80a3012e 0x10f421b802107f9 0x19be1c3876087fb 0x296a394ca4d179d) (w 0x215c44c81d901ea 0x28c27987288fd7 0x28e04b8549132a 0x36543228a7d19d5)) (q (w 0x1e4c43783b50012 0x2610f86d11532 0x7ac1068a9f11e9 0x220c4778b991b2a) (w 0x15044ca80091132 0x201a004c0970a92 0x1b445ea879d1a4e 0x201c0778d7489e7))) (q (q (w 0x13ca394c7e7033a 0x28c279c0970a82 0x13e42cd8efe9053 0x142778b1d0a6a) (w 0x220c47781151106 0x151c2a489951052 0x20d605180970a86 0x11941fe87871cfd)) (q (w 0x1ffa1fec589086e 0xff424b84a507c2 0x18cc3118535082a 0x168c002809f0c26) (w 0x1524441811511f6 0x105417c43e189de 0x20a41f042f9881a 0x25c4ca80a3106a)))) (q (q (q (w 0x105478484f88147 0xff6693881687c3 0xff41f08d271029 0x15040028b050f3a) (w 0x15fc2a185470a92 0xf8636880970146 0x36922a1cd331121 0x3cc462187878986)) (q (w 0x26041a34829882a 0x1c743c38708868f 0x171c1a3471d80d6 0x150a1a3c3e1012e) (w 0xf844ca8347045e 0x1ac20d8e80868f 0x10dc21e80211052 0x1ae16d84151e62))) (q (q (w 0x1b44582879d07f9 0xd1c0c6806b07fb 0x15044ca821f013e 0x168c04b80a30afe) (w 0x8438e434787c2 0x10547988437087a 0x6341fe8021800a 0xf841a384f70fd6)) (q (w 0x15242a08995043e 0xd1e04b80a30afe 0x15241a38d311329 0x256429843e1812e) (w 0x15041f0818d103a 0x15241a380a30316 0x256406343fd812e 0xf840c6881d00d6))))) (q (q (q (q (w 0x87c04f83fd0b46 0x28c2bf8541132a 0x17ac04b8549068e 0x1ae04b8549068e) (w 0xfb411940c789e6 0x283c21b85d9079e 0x226417c8b991692 0x454594857f0012)) (q (w 0x152406388830a82 0x62c4ca806b012e 0xc243ff40098146 0x31c004818d103a) (w 0x28c04b8549132a 0x2f5443f400980d6 0x25e20685d680d7 0x22051cdc10029))) (q (q (w 0x17ec44740c78bea 0x244ca822f0467 0x11dc4498ab685f3 0x161c24b8e290b0a) (w 0x21bc17c88990a92 0xbe606389bb1122 0x24184c93d0951 0xa946db867e868f)) (q (w 0x2c141c285410796 0x17b41a386531b76 0xd1e36882f90012 0xf3e236846b0b79) (w 0x17b416d8c9916bd 0x242548b610012 0x263a1f0c2f9068e 0x15241c685870866)))) (q (q (q (w 0x1b8a1fec87d11ea 0xbfc06a83550cea 0x10e427782db12de 0x265400485ed0b3e) (w 0x10cc48a84f48837 0x152429f85871c52 0x6f420d887f1106 0xf8431983fd15ca)) (q (w 0xd1c17c80830012 0xe342d343e1818e 0x215443688650867 0xbe400485ed07c2) (w 0x10ba1a3c0c7068e 0x189a1f0c5fb149a 0x2d7a217c2f51c56 0x352c00485ed0866))) (q (q (w 0x244ca842f07fa 0xbe617c80c7068e 0x265417c8a4d16c1 0x2217cc3470012) (w 0x39b44ca43478952 0x26ec11940c7818e 0x11841ec43fd8012 0xb6c759442f85a2)) (q (w 0x10bc42b88bb08c3 0x10e42de81bd07fe 0xff4319859f15ca 0xf840c585ed09de) (w 0x31c4ca800905f2 0xf843c9886e87c3 0x318425b43e1932a 0x24f447a854916ba))))))))) (q (q (q (q (q (q (q (q (w 0x87c04f886505b6 0x2425485f5132a 0x12a430a8a4d07c2 0x2a821ffc009132a) (w 0xb6c64c8b5f182a 0x171c00485ed16d6 0x106c219886c885f 0x8bc3198ae5037a)) (q (w 0x242f68995085e 0xe142068ed2845f 0x14d42bb820f0a92 0xb4c330872916c2) (w 0x1f9c077817500ea 0x15e4277822f100e 0x6340c58009132a 0xffc2e382f907c2))) (q (q (w 0x8be2fd8814841f 0xffc1078d4b01f6 0xff2107c009132a 0x265427780c70c46) (w 0x17d447a40c7841e 0xf862a488fc85f3 0x3bc1f0818d0f45 0x27c2fa88f1102e)) (q (w 0x265406383150012 0x3a7c17c8005041e 0x244ca820f068e 0x17b43838b5e818f) (w 0x83c06389ad0012 0x13bc0638623132a 0x24a004c20f132a 0x39c401b40939aba)))) (q (q (q (w 0x31e263837a806f 0x24c00487931119 0x13c4347420f9aba 0x166c4c28ec70dd2) (w 0xe346c882db068f 0x3994348832c86f7 0x37641d8863b194e 0x45454f81eb1b2a)) (q (w 0xdee004837b10f2 0xd1a1f0cb9d15f9 0xc6e54f83e10636 0x7ac6ec8879071a) (w 0x3d41b0824d153e 0x2db4004837b10c2 0x32121a3c00911b6 0xd6c3b2871308a6))) (q (q (w 0xd1c0494361870e 0x3292107cd5d041e 0x24e049834796e2 0xc742eb420f841e) (w 0x357446e437b954e 0x1caa107c20f0012 0x17c21443e18ab6 0x8ea1fec5e10bc6)) (q (w 0x245b643ff8dce 0xd9c004820f07fe 0xf12004cd5d0012 0x1b446da420f871e) (w 0xffe05b8c4286cf 0x2220dc5bb0621 0x19cc41f40098126 0x23ca049c00910a2))))) (q (q (q (q (w 0x2447688511bde 0x22446f7888e885f 0x10be3f0842e8867 0x218441d8d5910d9) (w 0x3564477445390ca 0x153223bcdef11b6 0x2f7c1f6862b0be6 0x17cc0e2859b0b5e)) (q (w 0x2442888f3096f 0x13c600488ed10d6 0x215441e84b710f5 0x10bc2788d9b10fa) (w 0x24c3398432885f 0x21ba049c42f0c32 0x24c28d89830ce6 0x1862049c42f0c32))) (q (q (w 0x3b1a219c42f1a02 0x29cc42984f1871a 0x13ce2778849109a 0x1094730869b1761) (w 0x13cc23b88e705b6 0x10bc30c851b08a6 0x20f2049c4330126 0x2b4c43e8855096e)) (q (w 0x186428d89830126 0x1c443b64093885e 0x357404942b5856a 0x1096004881a8127) (w 0x2c04049842f81f6 0x2478a40938126 0x114e0048de08867 0x2045ba8215116d)))) (q (q (q (w 0x65449889a114d6 0x1a64369881b01de 0x22d41aa881f0d22 0x41408182ff11ee) (w 0x20600482db1b22 0x161c252829b0ff9 0x206c5e189310cae 0x71404088810a92)) (q (w 0x85600488ed10d6 0xa6e40d84bb0ff9 0x2044408215031a 0x10cc44b845311fe) (w 0x23b443581c50126 0x238c217800910a2 0xe5c63b40818012 0x24c6e68080842b))) (q (q (w 0xe5e0c687de8103 0x10be429838d1079 0x24e0408acb0125 0x24c04080091631) (w 0x1b2c1c886f28103 0x1d841ab82fe8867 0x80471787570396 0x2e3419081051bba)) (q (w 0x13c2229c2db1402 0x94412a44778a92 0x1b5c36c8c310bc2 0x194c59c8e990d32) (w 0x3b7c19344b78746 0x13ce27e89b68977 0x13de5ad8b371ee9 0x1aa27ec5f70ba1)))))) (q (q (q (q (q (w 0x26fa035c8fb0ae6 0x1ac46945318a2a 0x84c453881880d7 0x1ae419583270d3a) (w 0x123c7054535823a 0x142429a8edf08ae 0xbbc35183270a82 0x47435c832b05da)) (q (w 0x188452586e70c9a 0x202c0c345358c3a 0xf440d086a318be 0x47435c851312ae) (w 0x14fe0c68a8e87a3 0x174a29ac53510fd 0x150e30f861d0bee 0x2d122a6c4cd1965))) (q (q (w 0x276c26e45bb8caa 0x234c29a806a8ba3 0x176600f822680d7 0x8622f5c1ed1e05) (w 0x187e2f185e100be 0x2fc2311c29715cd 0x222a313c3f30be2 0x24b2330c8890012)) (q (w 0xd543c989451dc6 0x21d416d86e10dba 0x22244c3885d12c2 0x347428c86d30af2) (w 0x23044ad88c28ce7 0x22f46528b051d0a 0x1b4c68e85190a26 0x8ec4cb880e8ceb)))) (q (q (q (w 0x3294460831b1186 0x15e433a88cb071a 0x146428988bd0ce6 0x60a18dc6d31a3a) (w 0x1b74653827502b2 0x1b4c37081150da6 0x21d40d081151652 0x56668e85190636)) (q (w 0xcc218dc29f0771 0xddc65f467380be 0x217404f885e86ef 0x2404f87ca8ceb) (w 0x5662ad81588db3 0x1bc2383c3f317e1 0x123433e471d9e4e 0x1c7e38f8aea8e53))) (q (q (w 0x211c46b85fd119d 0x235404f88a28edb 0x1e7635889ea8f0f 0x1e8e24180150855) (w 0x155c1cd8e971ccd 0x1fae0d985130b22 0x11b42358b511029 0x6f44018b2d1dc6)) (q (w 0xd541bc82db05fe 0x2c441f98c1288db 0x2c2c3c187fb0c66 0x125c1cd846d0dca) (w 0x11b438f847888db 0xe6c7338c931c92 0x6cc28985910aae 0xe6c4b08d4d0fd6))))) (q (q (q (q (w 0x144c2c885571cce 0x12bc17b446d8366 0x16441cd855708da 0x12c428981b31cce) (w 0x155c1cd8e6705ee 0x12c60d985130b22 0x6cc25887d108d9 0x1faa236c4d30a26)) (q (w 0x11b60d9846d1ab6 0x3e7c59e83731e45 0x2c3400b446d88da 0x380c07f812f0856) (w 0x144c72b8b271492 0x188c129824d1ad6 0xae41eb829f1392 0x399a097c1b308da))) (q (q (w 0x1f72097c12f095e 0x40408887d7123e 0x2584097813d199e 0xf5c1c28d6b0a26) (w 0x4460d9846d0572 0x188c0888d9d1ba9 0x11b428981b30572 0x4be2ab8d1c8223)) (q (w 0x6cc0888a0f12d5 0x144c0d98ad908da 0xae634889b28223 0x1084637446d8dba) (w 0x157c5bc44b18cbe 0xe844aa46238d62 0x278402f84468cbf 0x1b1c64f85028e3f)))) (q (q (q (w 0x35b23e8c6910d36 0x1a8c27347dd8c1a 0x9961328c968fd7 0x1fee1f383e909fd) (w 0x202e43b809f10e9 0x198440fc0231115 0x20d667b83269053 0x20d241cc115070a)) (q (w 0x15247634835822a 0x20e441a83b51196 0xd142ed48359182 0xf4c1348255145e) (w 0xece1d183b307ae 0x84c3cc829f1c75 0xbb462645db849a 0x230c55488348f33))) (q (q (w 0x260c3568e2d19ca 0x13ea41acca3117e 0x390a27dcaa71702 0x22ca235c44f08d6) (w 0x83411e8b5300e6 0x2445f4839995a 0x15a417b487f813e 0x2433a48a78ade)) (q (w 0x9243b048bb90be 0x2f7c12e82268493 0x144c2ca41c18382 0x23c65db84088b2b) (w 0x1306260852309e9 0x245a47ec4651715 0x321c63f4901871a 0x24563688afa9217))))))) (q (q (q (q (q (q (w 0xb6c06b80d91e69 0x248625f8d8e9233 0x175a49fc0d71e79 0x13724a2c1fd0832) (w 0x256606b8955897e 0x140464d848f0301 0x56e0ad818092b7 0x19c22cac55f0b29)) (q (w 0x4a458a46718d12 0x144c08b89b092eb 0x261e2b985089303 0xfa41f389290a11) (w 0x9b4562498f89de 0x29fa13bc2770b86 0x13b2307c6a90c1e 0x68400949958a32))) (q (q (w 0x3640e740138aca 0xd5c16e82ff0602 0x38407887d4932f 0x43c08c87d4933b) (w 0x26c607a830c935b 0x22f2458c0ed1161 0x1b43ea49b387e6 0x1cc3ea49b780e2)) (q (w 0x3ccc1e449bb80de 0x1fac4d843c98b36 0x2bf447a49db8a36 0x40425c88d91b9a) (w 0xec09f84e91612 0xc1c28d8cd71142 0x1a54661430793b6 0x371409f49e78a36)))) (q (q (q (w 0x17e444181f51c2e 0x279c6df85b91b36 0xc1c57181e111ea 0x9b4429851b037a) (w 0x1a54273426d93b6 0x9b430b851b0d86 0x9b643688cb12fa 0x23fa183c4210b75)) (q (w 0x1a54549426d84da 0x3cc01d85b989d2 0x32dc51545bb8a36 0x220c35684e70d46) (w 0x385c09f80631882 0x79c57188f5037a 0x146c17a88530b76 0x25f6077881c8d87))) (q (q (w 0x23d44be85f90d85 0x214c2dd81e715c6 0x79e47f851b05ea 0x9b40f38d7b11fd) (w 0x2a5440e41e79196 0x16ee4be88ca84db 0x16ee2dd898b1195 0x22b2361c385123d)) (q (w 0x654669497d8b3e 0x276e00488d89317 0x79e46581e70b76 0x16ee69c8ca906dd) (w 0x2eda438c55710e1 0x3bc4ca49e78ad6 0x15dc1478fca932b 0x282a50fc08b13ae))))) (q (q (q (q (w 0x12bc4344a0b8ac2 0x14740d085910b2e 0x28ae3228d3e90d3 0x1d6a51bca850fc9) (w 0x31e453186e70cd2 0xede1db851b0d4e 0x19d2334c86910c1 0x19d21dbc3b70a62)) (q (w 0x29fa3adc4ef1af6 0x356443286a90c0e 0x21b43ad883b0102 0xede2778675076e) (w 0x1ab45548df10125 0x7a2049c4ef0cea 0x219467f886319ee 0x215c27786750c1e))) (q (q (w 0x24e0498855076e 0x19d40498f650101 0x12cc63a409389de 0x217a1dbc07f03d3) (w 0x2742303c0930a2a 0x181c360460f85c6 0x24e049885f0d56 0x4bc56c8d5505ed)) (q (w 0x24e04986688c0f 0x1c1a334c0691d25 0x191433c86758c56 0x1d6e16a89888d53) (w 0x28da434c4271431 0x103451d475b8eb6 0x2866049886a9313 0x286251bc4b305ed)))) (q (q (q (w 0x26a42ca4a3b9a92 0x1f922cac3bb10c2 0x2ce416a88650cd2 0x165216aca19054a) (w 0x3e522cac861095e 0x12cc3f28a8507e6 0x14aa334ca190c02 0x312419e852f016e)) (q (w 0x96438887630e0a 0x8a43a587531bea 0xfd42188e131d26 0x7d4300886710b2) (w 0x2dc386433d8822 0x2e4426f87951822 0x1a24208831f067a 0x175c4a2868b0d06))) (q (q (w 0x21940fa85d31cba 0x18d433e86450ca6 0x1804433885910c6 0xfcc3ad433d88ba) (w 0x217c2ca8669067a 0x286430082d51476 0x2df219ec86d10aa 0x87c43286190d52)) (q (w 0x180435d8bd30b46 0x194c30286788b2b 0x1e8c6e483248ba7 0x244c33e83850dae) (w 0x186635886ff0df2 0xbdc080840d1c11 0x191432c8e5d0bae 0x174c43281f50c32)))))) (q (q (q (q (q (w 0x174e45386010c6e 0x2d542e9859510c5 0x215416a833d114e 0x217c43686b11432) (w 0x1a745f242d59476 0xb541d1811d0656 0x28ec42f886d0d62 0xb045078f2285ab)) (q (w 0xc1e35a8306867b 0x10aa1d1c63506dd 0x20122cacc91174a 0x1ae428445d39aae) (w 0x8c42e46198252 0x18d6289851910be 0x20ea334c6b91975 0x2dac30086330b76))) (q (q (w 0x1c7c21445bb86da 0x7d475446a993c2 0x18c43258ef48eb7 0x16ac2d78261178e) (w 0x18d40d08606914f 0x18d6049886b1176 0xbda489cbdd1909 0xf2a17bc56b0ae2)) (q (w 0xbb45fa49a9831a 0xb0c16782550756 0x2acc26f42c38d72 0x19642b7879c93c3) (w 0x28ee1f78a5e8cb3 0x1daa183c605060d 0x34a43658857071e 0x11fc40286f50dde)))) (q (q (q (w 0x152c24c87c5086e 0x219c42c8bc70c62 0x42468847c58c56 0x1cbc42a841f039a) (w 0x1c2430c878f0ea2 0x11420687170e26 0x10fc21b80250a82 0x12e425f84e10b06)) (q (w 0x300c29d845f0d1a 0x16ac13087c50882 0x22ec27788591a0a 0x24c43585fb1722) (w 0x1ed63da86f28883 0x1c20f84370af6 0x1c9c3c587c701b6 0x1f163b187950ece))) (q (q (w 0x1264377847f086d 0x107c21d4a498a96 0x1f143c58001003a 0x27e47468a490f2a) (w 0x1a0c344859b1476 0x216451e8b910882 0x17ec45d84ef10ce 0x1106049886b10c6)) (q (w 0x139a3e2c06d0159 0x2174262850f12ca 0x24c43588bb0882 0x292c31a88609497) (w 0x24c43588630bf6 0x21b42b988ba8c6b 0x2012525c09310d6 0x292c3ce865b1262))))) (q (q (q (q (w 0x22ec31a893190da 0x107a31ac09310d6 0x292e21b843f008a 0x160a4bac19712e9) (w 0x2862527c54b0932 0x109c68d4a199176 0xbbc091832c94a7 0x3cc78b4a5b8d72)) (q (w 0x29ce35a850294bf 0x2e1a529c12714a5 0x97c2d9415582aa 0x3c3c5df83ca94fb) (w 0x115c2478d0694ff 0x83417682ef0856 0x2d241d081250cbe 0x197e12d83ca824b))) (q (q (w 0x27aa056c4b30159 0x1b4437e8ca7053e 0x2a1e1c6816e9507 0x10e2547cda909cd) (w 0x101a21cc59f0c12 0x1f2a01ac03508e2 0x9c2238c119021e 0x8dc134c34304d2)) (q (w 0x13e62e384f884e3 0x2a4e17383430619 0x32454980cd1641 0x266c0628b208193) (w 0x3243528349069a 0x326173859f0d6e 0x167c1098ce104a9 0x31419640cd8192)))) (q (q (q (w 0x31635b80cd05ce 0x77c2df82750621 0x3340628c2504eb 0xb9c2cf86b70192) (w 0x77c5488274818b 0x22b2064c2e70b3e 0x167c35b82171586 0x352445b40cd85ce)) (q (w 0x1f2c3ea87b916b6 0x2c5c06280cd1166 0x2edc5148014819b 0xcc41a686a5098e) (w 0xb9c2ef842900ba 0x167c6188ce104aa 0x9d632a86b7019a 0xcc62e08a6907c9))) (q (q (w 0x85c1988c0d12a5 0x3142cf82750bce 0xcc213ac6b7019a 0x178410b83e703c2) (w 0x334062859f0bc6 0x2c22066c2750d6e 0x3340628331181a 0x109c7d942758b3e)) (q (w 0x195400843318d6e 0x263a1a4c3e50806 0x1b1c37785df8a82 0x11441f486a51ea2) (w 0x27641a485c103c2 0x84c32280c904aa 0xb9c35b85e70bc2 0x3341988275018a)))))))) (q (q (q (q (q (q (w 0x27642ee42138b3e 0x7842e084030022 0xb9c35b80c907ce 0x167c1988275018a) (w 0x181406682130842 0x32608c8b12818b 0x2114066c09f108d 0x9d60ef8fda8427)) (q (w 0x2174435802310bd 0x232404f88d68693 0x17861f98a0c8bbb 0x9aa2f3c2ed133d) (w 0x44c1c1426b86e6 0xc8411883228707 0x19564388cda8463 0x26b242fc14d0309))) (q (q (w 0xbc40aa48ad823a 0xbce0d482f282ab 0x12da459c5fb1471 0x1a443ee44b78d66) (w 0x263e30e8e9a8fbb 0xf424cdc1971629 0x11bc23543d18ac2 0x7062f981c088d7)) (q (w 0x32c2231c19708c5 0x1224243499f86a2 0x12260028918890f 0x236443b85a11115) (w 0x754367866c9233 0x178c147861e8d9f 0x1b5c73149ad8cf6 0x11162ad844493b3)))) (q (q (q (w 0x28a635989a71695 0x1a64517828f0bc5 0x17d440b4a2f8d5e 0x3f0c78c868e9473) (w 0x26ac0ec8b4c94d3 0x2f143eb49ab8b3e 0x2302549c3e707d2 0x2a864678a99813e)) (q (w 0x2a8e444809f1115 0xc4a553cbdb044d 0x39c6b84aad81e2 0x76435f89ac81cf) (w 0x2b942cf86b503c2 0x164255bc60506de 0x1545054ac38ac2 0x144c0d08adf0282))) (q (q (w 0x31a2505c1171302 0x244614ac5896a 0xf842c84acb813e 0x2b2c47985170736) (w 0xf86468809f1186 0x35e41f0858b1a39 0x230c56588f30a2e 0x145c62788d1013e)) (q (w 0x27c4618acb11e6 0x15745b343e191a2 0x113c4578d848a2f 0x1caa227c69b0d22) (w 0xf845c284af1346 0xf840cd85610b26 0xbb4312825487c3 0x24422458b8d42))))) (q (q (q (q (w 0xa0c14585d68c4b 0x268e19f8daa915f 0x1bf21b0cc8306c1 0x3b1a36bc6d70ada) (w 0x2b4e20a854919be 0xb9c07880e11c31 0x22a615288a895ab 0xe0a56fc3551399)) (q (w 0x12fc3cf4ae3833a 0x2b9e27084dd097a 0x271a574c47f0879 0x17bc5f849c785ce) (w 0x3a3423389ec95e3 0x16aa57bc3f309c2 0x1cdc6c74aff978e 0x12f425f844d19e2))) (q (q (w 0x17fc21f4b018d1a 0x2c2e25283f300d2 0x20dc4314b0d919e 0x100620084ec906f) (w 0x592133c2cf04cd 0x184463c416586aa 0x25d429f87e49623 0x151e2a38c5a9627)) (q (w 0x2c563c887cf0f69 0x25fa537c07d14dd 0x15746d34b199e02 0x264c31a4b218842) (w 0x2b043714b25843e 0x95c4f18b189583 0x34e41f68d1718f6 0x22e461a8b930896)))) (q (q (q (w 0x87c2e3885910ce 0x22ea58cc5a310ba 0x176c2c54b278ba6 0x2174436860d0882) (w 0x22ec08e89770ba6 0x2c9441d809310d6 0x176c55888608bb7 0x2c9458e883a8bb7)) (q (w 0x27ca2edc1150bb6 0x4a42ed86b70ca6 0x1b9c16a49779432 0x176c2b9897685ab) (w 0x176e2ed83b51432 0x15cc4bbc5131a39 0x1c1c67c843693e7 0x1b3a51ec863147a))) (q (q (w 0x28f4309866d08d6 0x21941d586f719d2 0x1b9c4e0840d09a6 0x11ae2ed8115134a) (w 0x36540f5858b106d 0x21ac206846b0656 0xd2435c85db10ca 0x4544d2809309a6)) (q (w 0x2d9470d880488d7 0x4542358619099a 0x11ae04984d30692 0x1b8c12683551625) (w 0x11042d1892b1a2a 0x2aa2c5c9310d36 0x3084215806d00b2 0x4544cd807d059e)))))) (q (q (q (q (q (w 0x38f43f24059832a 0x162c284840d00b2 0x2184235883b100a 0x24c435c81150bb6) (w 0x25dc04984d30692 0x16604984d30692 0xb0a215c0eb120d 0xb0e2ed82d31a12)) (q (w 0x2cc0be80750cd5 0x31d43e282c3015e 0x27a43f284b300fe 0xbdc4308805032a) (w 0xd2402c85410ac2 0x45404984d30bb6 0x176c049886b06da 0x21ac593885c80b3))) (q (q (w 0x286202cc0590126 0xa042eb40af8ba6 0x5f645783cb04fa 0x86a161c0591405) (w 0x2ca42848057024a 0x61c35c8e6b064e 0x215a092c1290742 0x166161805918a2)) (q (w 0xeec22080cb12f5 0x20ec42e82d510da 0x18041a442c390c2 0xb56049883b10d6) (w 0x2b3217bc38b0e21 0x191443286b50c0a 0x27447b881eb03ea 0x16442a868d0d0a)))) (q (q (q (w 0x36c0fa860e8693 0xfb41fa87270896 0x28ec26e84db0ec6 0x217422085a30692) (w 0xe34165886710b2 0x36e02c8855149e 0x21945d081f51be5 0xf2c1e38b19055a)) (q (w 0x2154300838d1172 0x219c049886b00b2 0x1b1c56088648693 0xd242be895d0eb6) (w 0xe3422080db0c66 0xb5402c885510ba 0x215c16a89311076 0x248206dc8610586))) (q (q (w 0x2bc06d42c38d1a 0x1efc39682c2815f 0xb446b240db8c5e 0x97413185a110ae) (w 0x1a14378864501b6 0x11042d184ef015e 0x174c42e805910aa 0x1efc31640db90c2)) (q (w 0x168c06d8a3b0ec6 0x217442c88670882 0x21842e982cb149e 0x2dc5ee879e81b7) (w 0x7f4171879e84bb 0x166412e83250642 0x184c22585bd0bea 0x136c431892b07da))))) (q (q (q (q (w 0x215443389f909ba 0x21ac42e80af00b2 0x744f6425d8126 0xb5621b843b093e) (w 0x10342e78b0f10c9 0x11744f1434983d6 0x216443385bb0bea 0x218a1b6c09310d6)) (q (w 0xdb42f082d50692 0xa1c024879f15ce 0x12fc18f83210de2 0x219c12e868d0d0a) (w 0x174c1658a4f10ba 0x36c02c885510c2 0x215c3c980ae81b7 0x36c02c8855071a))) (q (q (w 0x10e44928d6681b7 0x61a12ec6b50b3e 0x4040c486e302ba 0x1bc448b85410d8e) (w 0x191418d82a10dea 0x215442b838d0dce 0x28da0aec25300b2 0x2c041214189895a)) (q (w 0x1b2c75782e11be6 0xf1c2a58c550ed2 0x6344f489a90562 0x19ec5c281890fca) (w 0x219c13d82bd02ba 0xe3429d84ef10b2 0x16442a8d2910ae 0x2184402825d10ca)))) (q (w 0x2bc06d85d310ba 0x32f473c86e280b3 0x201405780590ff2 0x174c430885d0882) (w 0xb3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(4,14295179351),(5,140204243165391),(6,1805979735667294212),(8,119860593524869),(9,123708950937735),(10,119860593524871),(11,119860593524883),(12,85771705958532),(16,31435871731116694447652880),(17,66527433515093),(26,14228693133),(27,4787215711311954991283090314657960),(30,59243416400319521383055493),(44,71335183655437848651227188),(53,7181353014),(64,125358621130839),(65,1491011),(67,7674764365205163180177),(68,123709555138708),(73,16711581748),(74,140202833322134),(75,896276805966422054),(76,549707644132965457773498335366),(77,906210194384796718875747663942),(79,712789),(81,7969952819826545688711),(86,7563885725885284810887),(87,123157383282740),(92,468410098126192657),(94,99517480640669),(98,127008962437301),(99,140202431127709),(100,127005875388551),(101,12684099636),(102,117659019157544),(103,1108005919353659542),(104,571992890830938144),(115,118761551274131),(116,117110606307475),(125,14295670941),(126,959382182505652357),(131,761194108865134608),(136,15101255873),(144,1117010915222388856),(146,8486502191234123489440),(151,123709756735703),(170,118210050556051),(171,1859772),(172,15101288532),(173,549711270762787296477539614862),(178,5903665253400882282557),(183,436884902143926289),(184,7563957791726800871560),(186,761194658823020598),(190,3837386676580475330592),(201,869299194305134752),(204,135254225903797),(209,106115624304785),(216,15101239441),(218,17614035657403322253988199937570127876),(219,4990027413439234661082624713826367),(220,127558449995952),(221,1026943868463816800),(224,463926289976598566),(230,10773132750418941878276),(231,10773348923201055662084),(232,1121520012810698900),(238,99517413433477),(243,139649050722388),(244,923334141616988300),(255,10846928735012546469894),(256,10847144907794660253702),(257,1148543264204030006),(263,571992890830880815),(265,117661972627496),(266,1040432129773830289),(270,1035927981732978822),(272,2398355985748178935849),(279,125354795540585),(280,88859811125191751070040070),(281,1026926276277772352),(282,127558718333096),(285,1144041311025496151),(289,4501505510174120886311),(292,973052911028459847600014983206),(293,1806001728584532012),(296,8781695134059420057773),(298,12483674284),(306,3468379745205874638852),(307,12483698833),(308,12819341489),(309,12953493664),(310,1144033066903814270),(312,7047507509406495703176),(313,124809201172684),(314,1031448572636602541),(315,69219341984059482428383380),(322,30239925592079),(329,68009752131199995640807559),(333,1117019713462796304),(346,32038674262801896899411984),(348,1130522268155822230),(351,106115355779217),(353,10256777061285279285303),(354,140200685936800),(357,69825498669118),(370,57430728615622984956411912),(377,103364630290565),(379,117571946960034927953240108),(380,1144040757646008425),(387,127008962699471),(388,140203168571497),(389,4685941425714630418487),(395,16711950505),(396,262474118076966323544475885574),(397,9372022455321329352886),(403,104465886920854),(407,1107989974220185750),(408,8560329705974398378119),(410,8818012098223959105577),(412,32039965719555534293139522),(413,1130507972357013654),(414,15369511089),(419,15369674921),(423,12953567420),(424,9076770979996205965462),(425,9224227824150620029085),(429,14905446628856175190060),(431,981897982156128310),(432,144296839149656702550584573363150118862852),(433,140200686035104),(434,106115557081245),(435,140203236532414),(436,103915996954781),(439,129757876101316),(440,1031432078955454612),(442,140202632192148),(443,1581229),(445,33249297426088228964261943),(449,87970863521927),(459,702640713217089569),(460,106115691372716),(461,123709555335328),(462,140203303690433),(463,792729753027379335),(465,127008962617540),(466,1581216),(467,69825297276990),(473,9408888943311595167904),(475,923334141617086609),(484,31435871794158843229233184),(487,1044961022799651021),(488,123709488087223),(493,80273342496835),(494,12147990675),(495,193),(496,126458937974886),(497,14315123785353289572356),(498,108311694327940),(499,109411205955716),(500,116008275722372),(501,124804368744580),(508,262473513614020486333089488900),(510,74357719601440902302318798),(511,378315014492176388),(512,972894631258914949),(515,116561924366468),(516,125358017388676),(517,98967322140813),(523,67102135280663800793243798),(525,71637304308265030409142420),(526,698225386013423068555558158355),(527,12027736550504854511622),(530,136353737310295),(532,117661570228358),(533,7969714102104635875461),(535,9371765736939972976680),(537,69825297080375),(540,127008962355369),(544,8412526015369980846132),(545,99517749117076),(546,123709756670109),(547,140203236565158),(548,8191286718315256610966),(550,15053020595190753755202),(551,9261301474976778084557),(552,112709740839044),(553,144296673280162957671179105701973771796520),(554,113809252466820),(556,120406322233476),(557,224307217989731),(559,468429892288651341),(560,1126029652906123300),(561,64080005122493576140341332),(564,140203236188341),(566,1062968273745264790),(568,954863736451006548),(571,4685936918815998222391),(572,125355600846953),(579,517521505343009488080813162653),(580,25995041347460474903633926),(581,1482926),(585,631424986976067851716553605270),(590,436900846203306001),(593,436895898266763281),(595,139646432968758),(596,126459139006569),(600,9408884439714182652111),(603,1148545463832027319),(605,8486430124843791212694),(608,51133398310982),(616,92918800089233),(632,4685936917166730780727),(633,977399330800853158),(635,140204444147893),(636,311992023466418580665611681858),(637,631424986975536369779006291990),(638,4464607518428148318249),(640,999917878962077846),(643,262472305868968153700064837652),(646,454896551404675113),(651,123709555400911),(660,1026908682682105910),(661,52232909922324),(662,12953575596),(664,17114800343),(665,16711852215),(666,118206023688246),(670,125908377256105),(671,436884902009708561),(673,544994385696464934),(675,53332153065504),(678,609136020865042665324292497545),(679,1148544363783618662),(681,4538191810746502094868),(682,311992929939422362203222278210),(699,42207532655818064223487422742362464392),(714,631423777459952433327488295118),(718,99515802632276),(720,571992890830938160),(723,70126220505421030774784055),(724,155037179813915),(728,1581239),(730,16711950549),(731,118479379365666524575940649),(732,1121515068766847124),(740,7859114702455671259283),(742,1581230),(744,414377898989232148),(745,118211795648564),(746,3837386691973973835783),(748,3837138962656239099909),(750,136353804877944),(751,9076766438458326548575),(752,486445941139406933),(754,1071984270166769830),(755,860288146155643045),(756,125906229469331),(757,2150098843603716459575852614696964),(771,8302007728898391146548),(773,15369347237),(778,1035927977974374454),(780,999917328870719671),(783,609138438975003871658447847592),(785,140202833797310),(786,756671263690883112),(787,59380540940373),(788,71335183677961894102401192),(792,200118431744044),(794,15302295604),(801,112712425521309),(806,17046528094),(807,129753646891048),(808,1648386740299874350),(810,609134509375722246812889915525),(812,17114521807),(814,1148554259388268664),(815,292768064733552672),(816,963875881494413376),(817,125358822826172),(819,1144045712428351662),(820,999917878962176183),(823,118780872779649556926545964),(824,846733911328972868),(825,74356280566225577106915463),(826,1067410293204492373),(827,125905356193832),(852,1148544913942167758),(863,116562259910788),(865,105007051874326),(870,9076843046387410395302),(875,140204243116222),(876,657599221734514775),(891,12819292332),(895,140203706269886),(896,68915708509049480019157140),(898,1751936540138848260),(899,486445941273698389),(900,1769950938648330244),(901,12953510045),(902,1787965337157812228),(903,414377898519330836),(904,1751958533056086060),(905,1823994134176776196),(906,3318039),(907,1842008532686258180),(908,7748447747163028619411),(909,1148517422460141725),(910,4685968447862754230310),(911,140203236565127),(912,3350797),(913,3911142140323983638597),(914,53332488495121),(916,1062963875161890992),(917,1035947774888738918),(918,3186967),(920,3252503),(922,15839232179),(923,3350807),(924,3186971),(926,3318043),(927,3350811),(932,3350817),(934,292768063793922065),(935,3252517),(937,3350821),(938,15369511069),(940,3252519),(943,3350823),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(950,9150611998933997396054),(951,3285297),(953,3350833),(954,14794766178158820032578),(956,88859885128365020432220200),(957,3910998007541573992492),(959,3350845),(960,3187007),(961,981897982156013608),(962,12953510033),(963,981902380739707084),(965,3252551),(966,3285319),(968,14942340130748496445506),(969,1581225),(970,14610298737421724516418),(971,2089133),(972,106115154469041),(973,9150233644883486949441),(974,140203706269911),(975,32039855016569794759639046),(976,4058752127206894788649),(977,1035947775090065607),(978,486445391383273513),(979,32040076413534073967444034),(980,3318109),(982,1107986125795016852),(984,80273342496875),(985,1482909),(986,13503588686185123004494),(987,13503588675189469765710),(988,756685010740740136),(989,1026900988382969956),(994,936836693155217543),(996,3006759),(997,954843394345042004),(998,864771401797632064),(1000,9261238420729274294334),(1001,1143994578694602878),(1002,963850593599782998),(1003,819735405523927094),(1004,1035908187637710950),(1005,1008886589873487968),(1006,138004212842665),(1008,16712007893),(1013,118761551454356),(1014,657604719426961424),(1020,12685000861),(1021,74357129233564148096352388),(1024,116561924366501),(1029,117661972742198),(1030,14698610901),(1039,7896071221203576725568),(1040,13758898333),(1041,7084401001952498221200),(1042,138003005079700),(1043,9076622340864584368191),(1044,963875881494577216),(1045,127557308375149),(1046,75323526479940),(1047,16712122537),(1048,106115624075421),(1049,17114456236),(1050,136903426236500),(1052,1044962119425269924),(1057,3984965149812410720297),(1069,3837377668281373466660),(1071,8191210155471317213326),(1076,8523368657785120546951),(1080,9076811514592278274198),(1081,3837377668281373466665),(1087,123153423269975),(1091,2150098844208105591415719610859524),(1098,981897982156210240),(1102,2150098844208105591415721020260358),(1104,8412530547011919970441),(1105,981901280825409620),(1106,1117012568181407864),(1107,172881887584471195191372177407473497948218),(1108,1031417234407358513),(1109,17114521781),(1110,100615448461398),(1111,468430990793498671),(1112,1013409432497995912),(1113,544991085953859592),(1115,1116972980930379896),(1116,571992889958408224),(1117,117659824758836),(1123,1148517422661345425),(1130,981902380337037398),(1136,1008926177124515936),(1141,8191178622027588354190),(1144,8043739796121383903364),(1148,1071984270032773325),(1150,57180846399558),(1152,572017630178107414),(1153,8191286718314249896081),(1154,454892702644117512),(1156,21103644531929143198848045331077283846),(1157,468430992672677956),(1158,1148518522240204950),(1159,131401304367238),(1160,1071984270166614182),(1161,3837386691972967055367),(1162,17114636476),(1164,76774685616783690067050544),(1165,138003206545556),(1166,129756869337236),(1167,34088551882774),(1169,9371810785588281720979),(1171,17114521813),(1172,10134519894),(1174,130306355789908),(1175,2023660),(1177,4058752127208035639337),(1178,495453140528439366),(1179,2089148),(1180,123709354033333),(1181,12148048029),(1182,2089189),(1183,14647097636781151133702),(1184,5152286701149666038394332898271368),(1185,1148553160883421371),(1186,495453140528062471),(1187,17114579125),(1188,1013428673481703560),(1189,140203236507820),(1190,15101075625),(1191,468429892758446116),(1192,1126025813206212655),(1193,127558718603460),(1194,50583239294995),(1195,135255031472338),(1196,50583239565331),(1197,549710667369788644338594611334),(1198,572024229194113079),(1199,15235276974),(1200,15101075639),(1201,855770251199168654),(1202,9999908916),(1203,3173137230899041058820),(1204,82472499675157),(1205,106115489931424),(1206,999885439275024526),(1207,30240126828564),(1208,9223835963145423593513),(1209,136905774579798),(1210,8191322743263783526545),(1212,1116974629257904180),(1213,1876156),(1214,8560329707622524969126),(1215,262470492037476332793191841836),(1216,15101255878),(1217,16711876791),(1218,60480052568151),(1219,9408947481311798935702),(1220,67103352950364718431133734),(1221,14899454099),(1222,1148522370866495638),(1223,4095636594410358423596),(1224,15101190304),(1225,127008962412712),(1226,123709353918621),(1227,722987209224391705216009207848),(1228,972863841108033671),(1229,8191178622027387027601),(1230,963869836059918422),(1231,609136020532996765649785241748),(1232,1679548),(1233,1837537925454880831),(1235,140200551833772),(1237,70126220964851420994281604),(1238,4990062093292194452270971035762856),(1239,8194355953691415560143200380420102),(1240,117110606307506),(1241,963886875268530245),(1242,130857454837968),(1243,963850594338021462),(1244,1148518522441482390),(1245,963863238788849750),(1246,46733808001044),(1247,17114800344),(1249,1126021967331434643),(1250,106115624149152),(1251,968374537346662550),(1252,12953452701),(1253,32989040254996),(1254,88515048603696),(1255,571992890495336480),(1256,571992890495352870),(1257,544992186538844167),(1258,972865490979455109),(1259,628941247698974383220416757902),(1260,140203236532443),(1261,1144031967391498361),(1262,77077211823232327721869353),(1263,572010484829143110),(1264,110016086962608883194429460),(1265,274854729019115366590001463342),(1266,572008834085085206),(1267,8449613206687674122437),(1268,53332622712849),(1269,140204243271902),(1270,32039670540121858879045636),(1271,144297005242303993884846205953379041165318),(1272,12685058222),(1273,17114603735),(1274,32989040255012),(1275,100617461989524),(1276,55531511914578),(1277,572010484829167686),(1278,1126021967331868829),(1279,1044961022799618212),(1280,34088551882790),(1282,2089021),(1283,463926291520200745),(1284,628940642424331266672850813070),(1285,15101255886),(1286,3984965149814021595204),(1287,12953559214),(1288,3837377660034230853670),(1289,17114325164),(1290,571992890495377446),(1291,869299194305052829),(1293,69822679752751),(1294,98417364082708),(1295,42207532655818064186526375102639046791),(1296,454910295165706260),(1297,17114652865),(1298,1148555360443678935),(1299,1026926273861558336),(1300,140202632208556),(1301,140202833592431),(1302,130857454665901),(1303,77078282337941882249027756),(1304,86321663098964),(1305,609136020532996765652402487430),(1306,55531511914516),(1308,126454307168361),(1309,53332018872397),(1311,38387896237737305700835372),(1312,1026920776303419446),(1313,3025504733163744821267),(1314,7563885732483294199953),(1315,103366375415972),(1316,4686022491057880162372),(1317,98531291680774055686422596),(1318,15369412777),(1319,69825498677327),(1320,4058752127206357917734),(1321,1040450275608510599),(1322,127558718603428),(1323,382843355278901268),(1324,99517749108884),(1325,118209782268051),(1326,69825297104947),(1327,118761551110277),(1328,144296838723723621971026709771024144056324),(1329,140204243271870),(1330,32989308690452),(1331,30240126844950),(1332,2474706541639984282934696663859250),(1333,959370085461631123),(1334,74355948493288903081893908),(1335,7674624745370176069774),(1336,1031443076219043973),(1337,8523395679932775022742),(1338,7748434238013413949587),(1339,117110270566547),(1340,7674714826159017828488),(1341,113260906021007),(1342,3984965149812410785837),(1343,1000293939048493144323469443104),(1344,16712007895),(1345,17114775774),(1346,468427692124217361),(1347,4685909879623900274705),(1348,986391683225854100),(1349,7010483410271739207822),(1350,122060220833975),(1351,959382179283927126),(1352,8560320698774942154901),(1353,7969961794035753451574),(1354,118761551708317),(1355,136902083084340),(1356,125358553464919),(1357,8302007728900203405472),(1358,972895731307806868),(1359,56631627538470),(1360,125358688600164),(1361,117661972824128),(1362,130857454641328),(1363,31434100677034289236590628),(1364,16712122597),(1365,140204243140780),(1366,103366241058949),(1367,936844940499099784),(1368,15503990999),(1369,13429698115552707969092),(1370,468429892288282644),(1371,589330793846625478553500041397),(1372,16616688747296235092697038377055305734),(1373,617050326775963686),(1374,1318928),(1375,8412580035474758303764),(1377,123709555400864),(1378,8301823051074750234764),(1379,314470321470415540720478142508),(1380,981901280825278548),(1381,126451958202455),(1383,1144039658134085701),(1384,972877037261029509),(1385,6752080345311889596503),(1386,1107994922022510741),(1387,12684861487),(1388,1013428677844263072),(1389,74357424264358147099336872),(1390,609136323133165828765366542398),(1391,103914653884464),(1392,118761551708293),(1393,9933299847),(1394,129757876101284),(1395,3911124121526621863942),(1396,499956738612125704),(1397,126455112474729),(1398,846776241452892228),(1399,9224218770766104657956),(1400,544994935452770372),(1401,58830852235349),(1402,454893802491289620),(1403,269902968825057839341090422788),(1404,6936759492618692567188),(1405,16779092156),(1406,56630687973398),(1407,2109620692289712716720283197128748),(1409,124807187701924),(1410,140204511650014),(1411,124806717800596),(1412,118211795779765),(1413,454916894382956561),(1414,68916667361393859205865489),(1416,140204444524760),(1418,2576168109073645555594934409068610),(1419,125906363785349),(1421,1107986125795221654),(1423,1026903737162039396),(1424,1040455223410811063),(1425,14905446628856040955950),(1428,999899734335553686),(1429,783720903901159572),(1431,6936718953624775065733),(1432,69822218338743175975985174),(1433,9113736533434378395812),(1434,15839232123),(1435,140200417616053),(1436,140203236270257),(1437,532369531816794499237045960839),(1439,17114800335),(1440,292763115857379348),(1441,12953559217),(1443,9076838540037124833391),(1447,1130533264211607716),(1452,1013406682913554568),(1455,1144039658134380649),(1456,1026920778719633462),(1457,1026937271394050132),(1460,972894629648187524),(1465,103366241173637),(1467,382843355748802580),(1468,140204243140798),(1469,125356943515816),(1470,495452590638030889),(1471,99517480599709),(1473,116010624778388),(1474,14698602653),(1476,118209647976595),(1478,47832917008403),(1479,117110136520868),(1480,53332421550148),(1481,572010485097603104),(1482,17114521790),(1483,140202632470718),(1484,106115690905654),(1485,77078171589914098054824056),(1488,3910984495093021786156),(1489,17114521793),(1491,1117015317564457080),(1492,1130507972356915350),(1493,391843407506776071),(1494,1004420928631717972),(1495,9261310487120478986302),(1498,68916630976868551216070813),(1499,1031444175731146949),(1500,972895730905170070),(1501,69827176046639),(1503,69825296998447),(1504,91883048187080092137390096),(1507,4021795574921199894572),(1508,616561844095923172157820411945),(1509,11275608104),(1510,32038895664264827462058000),(1512,1319008),(1513,140204243214558),(1514,17114579127),(1516,3837386676580274069545),(1519,486445391383175204),(1520,262473817100029646078455365636),(1521,468430992672809039),(1523,17114521783),(1524,1148536115364888630),(1526,122106193731489567527477280),(1527,1148545463832150192),(1528,486445941273698372),(1529,468429892825489444),(1531,968378385771675814),(1532,1581237),(1533,490934144717955118),(1535,69825297129531),(1536,1031441426817859781),(1538,1008892638194090080),(1540,136354810806392),(1541,572024229395554336),(1542,108312969494662),(1543,468427692124020744),(1545,1026940575633997924),(1547,105011884277854),(1548,58830852235332),(1549,69826370846779),(1550,1040435979809603750),(1551,17114243245),(1553,127008023109777),(1556,140201491357853),(1558,14905446628855839596585),(1560,1044962122311065775),(1562,53332018831392),(1563,116004651442244),(1564,21103644601263457654040081686669410348),(1565,15839232187),(1566,980480549862111492157183737897),(1567,468430992873914404),(1569,378313914779222020),(1570,463926292258414633),(1571,105011884048467),(1572,123314344747336099095494722),(1575,123709555343517),(1576,12953510048),(1577,77078097870501145153880262),(1578,122408425186410819356295234),(1579,119688342092277903713206338),(1580,572024777003687974),(1582,70126220825214540153864254),(1584,51682885427219),(1585,138000857333908),(1586,9261373532570748764310),(1587,70126220933327874010955926),(1589,17114800360),(1590,3837386668332997222436),(1592,7564011834922329342097),(1593,2089165),(1594,936844940499099788),(1595,95668048920721),(1597,468427692862636064),(1598,130307430326404),(1600,3837386691975785865248),(1601,463906499438460975),(1604,515041091276020755919761637440),(1609,2040023),(1614,468396903785332743),(1616,1031427680908943508),(1617,16711950519),(1618,2048229),(1621,571987392802971689),(1623,71939646349011352927617092),(1626,1044961021390258340),(1628,1067410293070250052),(1630,129754050429085),(1631,1540269),(1632,972877036052947077),(1634,972895729294057607),(1635,14496702599),(1636,16711983320),(1637,824251651279978631),(1638,968379483134885942),(1640,118761685516436),(1642,3099323250600973582342),(1643,8412530547011919970436),(1644,62870636653085369849487496),(1648,1044961022799421613),(1649,463926291520102436),(1650,2040039),(1651,756691059061342248),(1654,851279296895164548),(1655,56631157776469),(1656,2576128490155799620174094440783916),(1657,720662262109577349),(1658,9076770979996407218326),(1661,17114800357),(1662,4021795574921199894565),(1663,2040037),(1665,118759538032776),(1666,468429893161099300),(1669,4464575992129231691817),(1670,436899747497435168),(1672,463901001544704022),(1673,6494042131851214160008),(1674,1126025813206352029),(1676,15369412765),(1679,999917878962151559),(1680,140203101954205),(1681,14430150837),(1683,16778641565),(1684,15839273117),(1686,136904768684247),(1687,720662261975318589),(1689,17114341545),(1691,140203236532431),(1692,15504023716),(1693,16778797213),(1694,118760477474949),(1695,140203706294462),(1697,137454792745133),(1698,106115489988780),(1699,15369470139),(1700,66526292647977),(1703,75323526398020),(1704,9076770979996205637767),(1705,74355948493304299130757207),(1706,123709555318944),(1707,14430150813),(1708,38387195238940657437827113),(1709,15101239456),(1710,1843413),(1711,436884902009765905),(1712,68010121106633106924404797),(1713,2150098845719558045365482201071620),(1719,118209647952019),(1723,17114579101),(1725,16711852201),(1726,571992890495352854),(1728,1117020816129425449),(1729,15089819494550180372486),(1731,981889732597473426),(1732,3837283092687923503141),(1733,15839551676),(1735,10256777048639016419346),(1736,571992890495377430),(1737,90719708946482),(1739,463918594066292758),(1740,7932955736241568268438),(1743,549711270947254737214635131022),(1744,74961665921338909939384468),(1745,3837314625581896466439),(1747,1013431976379072695),(1748,119311306784854),(1752,82473305383048),(1753,572010484829167638),(1756,17114521663),(1757,17114652862),(1758,1121523864859746468),(1759,1121513419298078901),(1761,1108003718115508390),(1763,15053115172981817532478),(1765,3136216737647807332357),(1767,544991085953720361),(1768,892989),(1769,1933373),(1773,454892702778163205),(1774,454899300049502253),(1775,123709554851976),(1779,14698324125),(1781,16577372317),(1782,13758931132),(1783,463926292795285545),(1784,16711606441),(1785,33539064520742),(1786,468430989786751023),(1788,463901001746030614),(1793,954862087519248519),(1794,1130504121851306078),(1796,1148538315932745878),(1798,47832447107091),(1799,234198726703366148),(1802,14315123789751604518916),(1806,123709957972128),(1807,123709488275652),(1808,8191327264454791561351),(1810,544991085618315332),(1811,91812912316438),(1812,53332622811168),(1813,17114652853),(1814,136903760986196),(1815,252559716987521837668862312452),(1816,463922444504588329),(1819,17614360195764928077432756408097587204),(1821,8781695141205171814550),(1823,8412679160296561352741),(1824,792726454156722215),(1827,1071984268623061157),(1830,140204444598494),(1831,572017632325853246),(1832,139650594226276),(1833,2150158270771006118239079124811820),(1834,136900472766504),(1835,15101239489),(1836,1040432131183337622),(1839,999917878961954963),(1840,454892702778335252),(1842,1933491),(1844,130855843897517),(1847,15101239453),(1849,69824827506767),(1851,864795044384989340),(1853,8560329705974398263431),(1854,17114456239),(1856,722987208486467894123423760388),(1857,102266461036689),(1859,81917307691044),(1860,1040457423172173988),(1861,9076870068535266394247),(1862,55531042127892),(1863,123709488275589),(1864,463904850171043881),(1865,4464575966839121977352),(1870,116561924366485),(1872,761196308493156485),(1874,972895729294246024),(1875,17114652735),(1876,572008833883758630),(1878,16779149373),(1879,69826370822199),(1880,2150187976193350061137708989063174),(1882,454910295165779973),(1883,38387232159450402621153321),(1884,3910998007541573992485),(1885,53500871151672242982952998),(1886,10773132750418941878293),(1889,118208238616712),(1890,15089914069593136472110),(1891,572013783833829438),(1892,38387232159441056772317225),(1893,123709488275639),(1894,707147614802550920),(1898,88515048620080),(1899,468400752277372935),(1900,1004372540053184550),(1901,9150242665829321703544),(1903,126457663250599),(1905,454896551270432809),(1906,495453140528382039),(1909,103908211408944),(1910,118761551200325),(1911,126457663250575),(1912,572024229798355023),(1913,69825901322327),(1915,3837377666631099293704),(1916,3837377684775725506565),(1918,468427692728123400),(1919,3837377684776531107872),(1920,69826370871355),(1922,2576170584953281332432423753203756),(1925,117661570228367),(1926,262474118076930293647676858374),(1927,14905541226988472623148),(1928,191321466445903),(1929,1581213),(1930,16644579448),(1933,972863841108107399),(1934,8707908164911004885168),(1935,463926292661051433),(1936,860257354729111639),(1939,554003234286264358),(1942,119687567144360528807575596),(1944,468430991934283783),(1947,7748456756011550802067),(1949,31435797966661147397955637),(1951,90713400713236),(1954,17114603703),(1955,468412297619251205),(1958,1035933475532513344),(1959,441403896880578610),(1964,31435797989182994966487072),(1968,4685936901221664596009),(1969,140200417616029),(1972,1107989974220161190),(1973,1062952874676174942),(1974,15839486140),(1976,572024230267854903),(1991,17114652847),(1995,12282405021),(2005,105557411676212),(2011,9076667379610442629270),(2015,891803995751981191),(2018,234199826416320516),(2021,7305658333200229924999),(2023,292763115857453076),(2030,1876029),(2035,103360670351410),(2036,123158255108150),(2037,69825297096763),(2046,869299193499615389),(2047,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110206dc6330881 0x217406d80590c26 0x22ec2e98861015e 0x18d202cc09310d6) (w 0x16602c886d127a 0x144c30340af8342 0x164049886b1176 0x26247644059815e)) (q (w 0x24e1c681f50bee 0x9aa057c48f1ddd 0x7b455340db8366 0x6261b1805882bb) (w 0x194c2cf86050c3d 0x1e6456d425d8d5e 0xde4408426b87ae 0x34ea16ac97b0543))) (q (q (w 0x210c1f689b3104a 0x3544088d290c56 0xb54467876d1cc2 0x21dc16d86bb108e) (w 0xa844b542d592c2 0x36ec46842d585aa 0xd8e1b980588693 0xdb62ac856311a9)) (q (w 0xe340fa8c590de1 0x167c3028ce086e7 0xb841c883408883 0x1dac4d143418d96) (w 0x1eb219fc33f0dd6 0x2454c444b8d2a 0x1566287813c88d7 0x34a2b1c113163d)))) (q (q (q (w 0x9543dd84c7068a 0x244047808b1826 0x1024275434582fe 0x31c2ba8c128b17) (w 0x58c2b183448b77 0x5840cb807d00f6 0x1594609434580fe 0x15ac60945658ab6)) (q (w 0x1b405845d38ae2 0x13241f48c13090a 0x1216047858b098e 0x12140c0c5630301) (w 0x9a41a183b9011e 0xd1429686f71426 0x1f40cb816302c2 0x12520b1c07b00fe))) (q (q (w 0xa7c03080a7814e 0x540c38423052e 0x5a43dd814f024e 0x58c03d819714d6) (w 0xd0e03f85d3011e 0xa4e25582930161 0x199415180a90929 0x1ec2b140a991de)) (q (w 0x29e02a80a6868b 0x29c03084830161 0x61c14b829f0522 0x1eec0a78015068a) (w 0x1fc0cb8a6b02d2 0xa7e047816300f6 0x287c05280530545 0x5a4047817b02ee))))) (q (q (q (q (w 0x12442b285bb0686 0x65c0b18a891826 0x1eea052c29f00fe 0x1ec0cb80a514d6) (w 0x58c03e8af902c6 0x121c05840a5832e 0x58e3dd805100b6 0x2a64052c0ef0149)) (q (w 0x5de03f85d3119e 0x52c15f81631825 0x61442f8187029e 0x5dc03d807f032e) (w 0xd4a0b1c07d0a5a 0xd943dd86db05e2 0x23c0458c1304aa 0x1f429681630122))) (q (q (w 0x270a0b1c07b00fe 0x304c12a87bb0db6 0x1f4048808f0116 0xa7e0bb807b00fe) (w 0xa4c46d8db30151 0x14402e805b119e 0x40460987bb024e 0x61c0a7814b04aa)) (q (w 0x65c14f818510be 0x230403d807f00fa 0x18202dc177014a 0x29c05884830ac6) (w 0x95418d82970522 0x2822030ca130dee 0x1bdc03082530ac6 0x53c0c040619426)))) (q (q (q (w 0x1fc0cb80611826 0x16c0b1817700f6 0x52c0c0406180fa 0x1ec0cb80610f76) (w 0xd3429b406182ee 0x304c12a87bb099e 0x244047808b02f2 0x1ec0bb805b00c2)) (q (w 0x2e6a02dc07d00fe 0xb9c5c740618ade 0x29e2ad89fc814b 0x19240fd8df50519) (w 0xa32054c393050a 0xa1432481fb1436 0xa0c71b41278726 0x53e16d891f0646))) (q (q (w 0x58e46c809f1195 0x5de408809f101d 0x5e60298051064d 0x606468809f1185) (w 0x1620c2c60d1071 0xecc25b41998332 0xa0e1bc81a283f7 0x2332142cacb11a1)) (q (w 0x11ac467428d90fe 0x10e43ee8ca48527 0x22e45918bec853f 0xafe288812e8547) (w 0x2332178c4030021 0x19542c74343813e 0xa8a1a2c5610252 0x1b41f442a38f22)))))) (q (q (q (q (q (w 0x421a6c13b0856 0x9438943538802 0xc046ee835b020a 0x28041918e0d05fe) (w 0xece16d83150106 0xc0c200c0490911 0xb6c1c68d91142a 0xc84200831e8807)) (q (w 0x7ac633440185b6 0x10e66c88a150202 0x2ee21a1c343117d 0x7144a74485822e) (w 0x1f12248c5ff090f 0x9f41e24495833a 0x27c04088c08957 0x1fba267c8cf096f))) (q (q (w 0xfcc4224537950e 0x161c29183388ab7 0x139c3518cd68ac7 0x1a8c271841a8acb) (w 0x138e32b848a8837 0x23822b7c64b0de9 0xe1c17b458b8ad6 0x65c08a8cf285ef)) (q (w 0x174e7148ac68b77 0x211a2ebc8ab00b1 0x176e2d180811926 0x39542ed8c930425) (w 0x156607785588bb7 0x124a303cb7300b1 0x15d448144938aea 0x187e5c287828c1f)))) (q (q (q (w 0x18b61eb8b4307a5 0x2c52317c12f0f05 0x2ca31ac4990af6 0x8c31246558966) (w 0x2b646aa87828ccb 0x19b6257858c8cd7 0x16234ac5731555 0x15a42ca40ed81da)) (q (w 0x15c43c1445788ae 0xbae17580588b2b 0x9fc5a08e530601 0x1b5a13fc3c7079a) (w 0x2446246cf876a 0xa3406d823a8daf 0x67c31646db89de 0x7b4739898e8eb7))) (q (q (w 0x393c2198ea9074e 0x95c1c285c70a92 0x288c465875b0a5a 0x288c36d80230012) (w 0x1b6c3c986648db7 0xb442968ffc8db7 0x1b6c4618def0cca 0x5dc6948377125a)) (q (w 0x277a296c09f09de 0x173e72783a70b9e 0x268403f8c750ff1 0x12d44c884451146) (w 0x74c02c41a5834a 0xc3e187805883a7 0x1620eec1dd00b1 0xc3402c432f865e))))) (q (q (q (q (w 0x3d607a8058861b 0x162188c31100b1 0x3dc02c43138626 0x3fe17a80fe81ef) (w 0x162072c0e500b1 0x3c402c40e181c2 0x75e0eb805881e3 0x162173c2e700b1)) (q (w 0xdac02c42e985d2 0x7660ec805886d7 0x1620efc1df00b1 0xbd40f141e183c2) (w 0xdfe1bf805883c7 0x1621bec37d00b1 0x1eb402c4445948e 0xda61b480588ccb))) (q (q (w 0x1623c1cb0900b1 0x296402c479995da 0x1f164f880588f5b 0x1623eecb3700b1) (w 0x2b4402c47e59636 0x20965818058900b 0x16241bcb0700b1 0x2da402c48399712)) (q (w 0x215645080589077 0x16242bcc1f00b1 0x1c0402c4859976a 0x21765bd80588e03) (w 0x16242fcca100b1 0x35bc02c48619272 0x16762ce805890c7 0x162432cd2100b1)))) (q (q (q (w 0x27dc02c47198e32 0x21ae691805890cf 0x1622f4c5e900b1 0x346402c486d918e) (w 0x22ae6f380589143 0x16245dcdbd00b1 0xbd470148c79982 0x3f607e80589207)) (q (w 0x39da483cb1700b1 0x3e5c02c491785ea 0x24964dc80589243 0x162495c94700b1) (w 0xdc402c437586ea 0x1c6e38d805886e3 0x162221c44300b1 0x2dfc02c47b38f66))) (q (q (w 0x24e659980589263 0x16249dc93b00b1 0x3ec02c4947949a 0x18a617a862881f7) (w 0x1624b5cdeb00b1 0x38ac02c43dd87ba 0x26264d8805892ef 0x8ea234c46900b1)) (q (w 0xbd401b423b85ea 0x122e2458058806f 0x16227bc4f700b1 0x36fc02c48b19162) (w 0x269617a8cec9347 0x102a074c0e900b1 0x31402c440b85ea 0x26a64d58058818b))))))) (q (q (q (q (q (q (w 0x264a13ac27500b1 0x2adc02c42f585ea 0x26ae4e380589327 0x1624d8cc6300b1) (w 0x2ab402c49b39706 0x270656a80589373 0x162052c0a500b1 0x2fe402c40db81b6)) (q (w 0x26764ce80589387 0x16205ec0bd00b1 0x110402c444b8896 0x15962b280588883) (w 0x16220dc41b00b1 0x26f46ed405989c6 0x22b409c43fb87f6 0x232467288c289c7))) (q (q (w 0x115e2898456937b 0x270a12ec25d11a1 0xf5a16ac1a705aa 0x1ccc08449c79d76) (w 0x3646e5830493e3 0xf6075803c93ef 0x1b7a484c3911211 0x2a9413946df8cea)) (q (w 0xd6c25542738bc6 0x3b5c38944ab8766 0x3cc53849fd8bd6 0x282615989ce9407) (w 0x12da50cc19b1c39 0x324c45e8cc91bde 0x232418b88450a3a 0xe341b388ca896f)))) (q (q (q (w 0x1b6c4444367870a 0xa7c422436786ce 0x230c4de8b630c02 0x26f446188bd0db6) (w 0x202c4b086608db7 0x287e277887f0012 0x25844448ecb0cc1 0xe6c6f688f09447)) (q (w 0x3a3c0d38a0f025e 0x21dc437850b1c3e 0x22321cdca2310ea 0xe6e50f839b0b9a) (w 0x27c7f4811105a9 0xf44551450b8736 0x142c269888d10de 0x9ec1c783930736))) (q (q (w 0x1a5c187439b870a 0xc8c489896687a3 0x26da285c68d097e 0x23c609e814101be) (w 0x1142507c5ff129d 0x351250fc0eb01be 0xba412a888b0582 0x3d4189830d03be)) (q (w 0x1b021b1c88b06c6 0x40404a4a2387a2 0x332251bc8d9012b 0x291e4668a3d8a3a) (w 0x1432526c51d1bbd 0x1e963d2862b1ba6 0xb6c19181011291 0x293407588109293))))) (q (q (q (q (w 0x38fc1f98ce2949b 0x23442dc8a23117a 0xbc016851d19ca 0x233c03988470062) (w 0xb62bc8a4d148e 0x211c3d28ca310ed 0xc5c4678ce511a2 0x3d42b245b991ae)) (q (w 0x17cc33a45658a3a 0x233c42386910dba 0xc5c2b288bd0d82 0xb428e8ce511a2) (w 0x235c51e88d70b72 0xf8e17b83e2805b 0xb6c180838d0801 0x15941aa86de8acb))) (q (q (w 0x17c441789730d22 0x33fc4678ce511a2 0x25ac408456591ae 0x222c46b882f0aca) (w 0x15946bd88bc8acb 0x37c446b456591ae 0x15963c9856510ee 0x33944688e911385)) (q (w 0x16e646b8565108e 0x27322f9c9071159 0x19d60ce87f10566 0x1b7e46b8b0d1c59) (w 0x1b044e786ad10ed 0x233436f89bf11b2 0x222c159818b005a 0x6743f888d7033e)))) (q (q (q (w 0x235c67f8565108e 0x233c78f8e2c8dbf 0x15944238aa90d82 0x235c67288d10d5a) (w 0x298c13486788d83 0x196c3fc881084d3 0x2bec308863304d2 0x25c446742698da2)) (q (w 0x23644b986d104d2 0x211c46b8ce511a2 0x285436088770aca 0x2344360887703ea) (w 0x159442388d719ca 0xdfc076870084d3 0x20442b282690dbe 0x21da134c8d719fe))) (q (q (w 0x211c16c82e71a22 0x19e60de830e8acb 0x1b061bf80ed0619 0x18b443b83850b71) (w 0x9a444586df18a2 0x17dc12e876c84d3 0x280212ec8470d76 0x2362145c2870516)) (q (w 0x4044e342c5858a 0x272c0fa80d514ce 0x2ce41aa825d11a2 0xc541eb83d30582) (w 0x236413488470752 0x62646c8189058a 0x1f5449482eb0b91 0x180405c425d81ea)))))) (q (q (q (q (q (w 0x7843ea8ae30fe2 0x3d418980e9037a 0x4f2160c26906c6 0xd541b180f50cea) (w 0x97440842c58582 0x14fc3f8819d0706 0x24a41628519119a 0xd541b180f503c2)) (q (w 0x357c466425d8582 0xacc27382c58a32 0xe0e3ea8ae30fe2 0xbac1c1840501f9) (w 0xd5412e89b3061e 0x3f61b180f50582 0x1f1212ec40506e1 0x1fc416282a5073e))) (q (q (w 0x24a43ea84d1027e 0x17a41aa89bb04ba 0x3f442381d910be 0x24a207ec36301ea) (w 0x2e43f8425d83c2 0x78417587d515c6 0xd54189830d037a 0x2042160c2690c02)) (q (w 0xb0616082c581da 0x2a421b1cb590a3d 0x76442f88250c26 0x3f41aa82c1108e) (w 0x17a44dd88a88583 0x389c11b437183b2 0xa5438143839d06 0x233411b80bd0ace)))) (q (q (q (w 0x6341c281eb1022 0xf341e289190646 0xe0c3f888770776 0x17a44dd82c10202) (w 0x219c43b83d11362 0xb1418782e905b2 0x4e205ec37103b2 0xb141b880bd139a)) (q (w 0x2f62f489bb0582 0x23621b8c00f1251 0x23441c681eb088e 0x4042b283210646) (w 0xdc44ce830f05b2 0x17cc12e80bd10ee 0x8a4175867884bb 0xc8e09c8063136e))) (q (q (w 0x22c663806d06c5 0x23440fa8323133a 0x67430786a90c02 0xe141c687f111b2) (w 0xf341e382a50566 0xb0413480fd0d76 0xd8e12e80bd108e 0x3292162c2c515c5)) (q (w 0x181422388d9175e 0x7d411688d10782 0xc3c19181bd03d6 0x18c4db82eb0c02) (w 0x62c05e88470272 0x26721b8c26904ba 0xb161b18371058a 0x61c027890f0dfd))))) (q (q (q (q (w 0x20441c285671162 0x14fc1e28919119a 0x62c16287f10566 0x211c16083bb06c6) (w 0x13e18a825d017a 0x20440f58abb1161 0xf144668385064e 0x2b12162c2b30a7e)) (q (w 0x5840f58327053a 0xc8c4db871906d2 0x4e46d0844b061a 0x1fc417380ed0352) (w 0x31446885f7058a 0x211c12e804f10ee 0x1aec07e82c1017a 0x222a027c81104d2))) (q (q (w 0x422027c04f1386 0x2744192804b05c6 0x1cc40fa85f717b2 0x12e1c68765131e) (w 0x2f60cf86e70311 0x21dc35981fb04d5 0x67c1d489c5017a 0x17433940bd9116)) (q (w 0x3f64d386fa80bb 0x1c5a0c4c09f0c49 0xa2c37841fb808a 0x9ae2b5859484bb) (w 0x200c0c48d57108d 0x6242ed88508313 0xa7630880808313 0x1a9c54142c18d7a)))) (q (q (q (w 0xc8e1ab8a64858b 0xefc7b58b930ba5 0x2aba1b1c35506b2 0x32f43f184191a9e) (w 0xac42f684d9127e 0x19ec13f879504ae 0x213c322847b158e 0x125c0c488451082)) (q (w 0x9641fc4369854a 0xda4377868705fe 0x16142c38e29079a 0x200c5ff884f1726) (w 0x9aa1b4c189108a 0xe043fc899b076e 0x624422809f108e 0xdc670286e284d7))) (q (q (w 0xda40c687e304d6 0x10bc490836313ee 0x2ffc08b86e7071e 0x27c4238bcb1006) (w 0xd8e4208189108a 0x10043f1826b1079 0xdfc1e38301031a 0x297436386e306aa)) (q (w 0x200c5e583630de6 0x211404f8847022e 0x1a6c4ab43638312 0xd8c42486dd125e) (w 0x211404f88470c66 0xd8e33b85a30312 0xd8c1b4c93d10a5 0x6244f9821286c7)))))))) (q (q (q (q (q (q (q (w 0xbd414a848a8707 0x18141e781b9136a 0xc1c289862f0b3e 0x624422809f108e) (w 0x31da14ac363109a 0xf3c24a8c7519ce 0x200c01a803b080e 0x27a41b787e3157a)) (q (w 0x212433b86331a72 0x18140c4859f052a 0x27d214ac363109a 0x194c429436384b2) (w 0xea64c58802873f 0x150401f83b7981a 0x2dc08443cf852a 0x20f425c890109be))) (q (q (w 0x1ee421383310a12 0x1ad427783cf0752 0x1cbc1f68235107e 0x45c203845d0ece) (w 0x18cc2de8d390076 0x211442788410a8a 0x15042a5859f0312 0xe7e1cf8645052a)) (q (w 0x16fa1d4c0c51325 0x3a2c2a085bd076e 0x1ad41cf82950b3e 0x391c314439f8c66) (w 0xec35f89ad018a 0x62431985bd0b7e 0x19a21dbc6b50b3e 0x1b1c65243cf8a26)))) (q (q (q (w 0x20f41c188531ee2 0xe0c088883e8707 0xedc322839f1092 0x4e217ac2f5018a) (w 0x292a1c1c06d0236 0x181417a439f8f12 0x20f45e5812485eb 0x4967808eaf107e)) (q (w 0x3baa1dbc27b0b99 0x3c9c31986e304fa 0x20fc1c786f10d8e 0xbd44268649076e) (w 0x200c17f837e876f 0xd544bf83c504b2 0x1b1c34286e31476 0x210442786f10d0e))) (q (q (w 0x200a1e9c189108a 0x95c15887e312ea 0x213c1e08c3512fe 0xf5e0c488451082) (w 0x6343f1826b1005 0xd541eb83cd0316 0x7ac04b43d78252 0x1b8c34d8ba90c32)) (q (w 0xe14217812907ae 0x17d4373812507a6 0xcea04bc84d10a2 0x127c21b41258d3a) (w 0x95c563833b87de 0x186420681250dee 0x49634d85f50252 0xac60c682b10795))))) (q (q (q (q (w 0x2aba1e9c65f078d 0xee414881710f46 0x10f44018063030e 0xac43f183d30afe) (w 0x2bc19d897f1796 0x213c08b8509081a 0x17d437385411082 0x15140c48845109a)) (q (w 0x49437683bb0a96 0x15140c488451082 0x2134428869b0d22 0x90c4e841258a82) (w 0x1992121c2e10586 0x265c121883d1382 0x1d443988125048a 0x103419d8c5518ae))) (q (q (w 0x1b4c36a81170a12 0x210442786910d36 0x21442fa84ef0a82 0x1ba40c48845109a) (w 0x100441e41258dda 0x1f8c1bf826b0ba2 0x15f40c68803022e 0x1b8c1aa83c70316)) (q (w 0x150404b86ed024a 0x15140c4884509de 0xa542d1864f0a96 0x33fc42885f5076e) (w 0x25e31982f5109a 0x13fc2c6844f0f45 0x24bc36985130d36 0x18cc04b8849194a)))) (q (q (q (w 0x25e17a82950a82 0x4965dd827d1e4d 0x2114066809706d1 0x48c28440978312) (w 0x2802066c6b9099a 0x247a091c39303f2 0x2b9a0fcca010092 0x1d9c1cf4243927e)) (q (w 0xa4606c83fa84d7 0xa5635883810d29 0x196414a89a10c3d 0x10fc02287048563) (w 0x73422f833b0e96 0x73601284bf178e 0x293c4a789f904c6 0x16ca161cb91141a))) (q (q (w 0x31245e387531d7a 0x32e437142f58a76 0x29f21b4c6c70d06 0x1efc4f0426384c6) (w 0xda4524876305ea 0x98c1aa8b910a76 0xbd416184e085eb 0xbd63418a488587)) (q (w 0xe7e2d985af178e 0x1a143448a4915fd 0x14ec1cf82fd09be 0x2e4413182c31e76) (w 0x1a0c31a8a4a8587 0x1d9c38385ab0f12 0x1f021cfc53b178e 0x16ac2098631127e)))))) (q (q (q (q (q (w 0x292424c8683086e 0x53a1dbc53b073e 0x292c084883d0682 0x1e3c3978619028e) (w 0x24fc6c187090e76 0x160c20680450a82 0x12e422f833b087e 0x283452789f9178e)) (q (w 0x35c42d81c9076e 0x2104427829116ee 0x25c4258b9109de 0x27e20a3c189108a) (w 0x283452784e1039a 0xda4524414f9722 0x53e5c8814f073e 0x726524863504d5))) (q (q (w 0x16ac2f086830a76 0x53a0e6cb910e0e 0x1a0c0e4414f84c2 0x16bc61f894f17e6) (w 0x51c1bf81cd029e 0x213c23c8b910586 0x212c2ad84ef1082 0x214c0c48845012e)) (q (w 0x324c42840978562 0x4bc3354097812e 0x21720a3c1ad0a26 0x12f45e3414f86fe) (w 0x2f1a135c4df0393 0x72426d868f0a4e 0x726130826b05f6 0x84c04b81471091)))) (q (q (q (w 0x3b5a04bc8030312 0x27c16a41478c02 0x69e0d389908313 0x17d408881890db5) (w 0x4441a382928313 0x18042fd80970312 0x2294672872a8313 0x177429e82348427)) (q (w 0x133a11ac5ed19fe 0x8d44a680970bfe 0x6260d381890222 0x8d604f84b71379) (w 0x1a6c3698bb7006d 0x18cc4bd8ca50d32 0x69c01682350102 0xc5c6ad85dc806f))) (q (q (w 0x229201bc0370366 0x44401b41a78aae 0x9ae0ac88a2806f 0xb52158caf311d1) (w 0x62408881b30a5a 0xde06d8e57006e 0x1da206dc49b13d9 0x62618a808313fa)) (q (w 0xc4c17581d70db1 0x6ce04f859d061a 0x6cc0ac80131591 0x1e620d9c7b3013e) (w 0x22f216ac3f30ce2 0x17742fd82d50366 0x21820d9c3171542 0x6ce0d986e10d36))))) (q (q (q (q (w 0xb5640d85b502ed 0xd060d9837f1021 0xd040bb800905a9 0x17720d9c1b306fe) (w 0x204216acd5d062e 0xfb41f988bd132a 0x1b8c28c891a8683 0x20441aa88bd01de)) (q (w 0x18ac469830115ee 0xe7e28c891c868f 0x24fc3b283870801 0xd1c06a839f117a) (w 0x30fc485862b0396 0x320c489834115e2 0x377418a80830b36 0x17ec41481b305b6))) (q (q (w 0xb544698293006e 0x10c02688b2868f 0x285451b8a668087 0x38bc1c58400873f) (w 0x35c408839f0086 0x20a418a80830522 0x2bba1cfc0370bf6 0x38ba1dcc35505fa)) (q (w 0x24641c6827d03f2 0x11bc46a8d3711b2 0x20a418a80830dba 0x19ba1ebc285006e) (w 0x8c448f87570716 0x1e16d8007016e 0x27d400381cb07ad 0x131c4dd89490772)))) (q (q (q (w 0x13b4273869b0992 0x3541cf88bd0a32 0xd044698ddd043e 0xb6c01b85fb1052) (w 0x1a246e885aa8463 0x204473788bd1d1a 0xb6c1a082310602 0xb5414985fb0366)) (q (w 0x130c57e4231868e 0xc540418361063a 0xc745c68c42863b 0x1c4c255431d9e62) (w 0x1c1b381f908a6 0xecc0e5831d050a 0xc5404189cb13ea 0x17ec41482db1bba))) (q (q (w 0x27c36b8009006e 0x26444d0826a8397 0x72c1aa81770336 0xa4c118809f0012) (w 0x66e10f81b305aa 0x66c01680810469 0x19f42398086805b 0xacc3f784b518ea)) (q (w 0xf1c1e2818b054a 0x2174245835506fe 0x27c01b8829012e 0x37bc142836700b2) (w 0x66c04b86010526 0x5da02cc09f005a 0x16448f823b012a 0x27c6f7828506ce))))))) (q (q (q (q (q (q (w 0xa4c04b86010af2 0x62202cc02d0336 0x35c1ab8bf317f6 0x3cec148884302ba) (w 0x38fc5108ddd0a1a 0xfcc469809705b6 0x21c0a78810810f 0x20a41498059117a)) (q (w 0xb40cd80970c02 0x6c43f84059806e 0x2b7c33140878566 0x2404385191ab6) (w 0x25c300882900b2 0xb601b802d0336 0x247c68883670509 0x27c300800905b6))) (q (q (w 0x21e450817680b3 0x166004802d00b2 0x2404f81a502ed 0x70c1ab85ea812b) (w 0x8b41158cd5037e 0x2543f782b3010e 0x20c02c8103020a 0x1b5c004802d062a)) (q (w 0xdc04f86610c02 0x1814499828480b3 0x12d433e86810c8a 0xa94159892d0fde) (w 0x1804004802d0b46 0x21e01b809f0cc2 0xa142b3841513b9 0x241c6836702c6)))) (q (q (q (w 0xdc04f86610c02 0x1c343a28190812b 0x164034806700ca 0x21c04a8b8d0796) (w 0x19842bc83150106 0x26a202cc037013e 0x24dc11d81d91372 0x18241b383c506aa)) (q (w 0x27c33080090af2 0x3f741e24067806e 0xdc04f8661005a 0xdec5158162810f) (w 0x21c04ac385071a 0xb40338285082a 0xdc04f86610012 0xa12033c059012e))) (q (q (w 0x2ae2043c5f5053e 0x251c18a808305b6 0x168c14f82851e62 0x19c1e08b8d0786) (w 0xb402c8097010e 0x19e01b809f0cc2 0x27c33080090129 0x3f741e34095806e)) (q (w 0xa7c1428415012a 0x16404b808700ce 0x27c01680370cc2 0x19e03a808080b3) (w 0x17b42ff8e7b012d 0x2561c9825c810f 0x3662081c2710651 0x53e09582110762))))) (q (q (q (q (w 0x10fc21b801d03f5 0x740228e0e82bb 0x206a00ec43f086e 0xbc465a419b99ca) (w 0x27c3f841b18022 0x1aec13441b38fde 0xdc4b088768397 0x8c61f981cc83f7)) (q (w 0x3da211ac07509c5 0x184c1338823051e 0x235425788f90cfa 0x1bbc1c286451322) (w 0x1b1c36986d50de6 0x18cc652892f1cca 0x9760fd893d11b2 0x150412e895d10ed))) (q (q (w 0x264446a84af0b26 0x222c65286c70da6 0x68449e88d903f6 0x2484408425d92f6) (w 0x9ae12e802d10ee 0x40c19680731159 0x1fe40de8e3f040a 0x1b944978e6510b6)) (q (w 0x612081c8cf1ba6 0x16cc1428097037a 0x40c31586271086 0x21dc2fd826b1022) (w 0x357445e83f3005a 0x40e134825d119e 0x25a0c2c0bd11b1 0x1a8418642418482)))) (q (q (q (w 0x9c6168809684d7 0xc3a0ecc1d9012d 0x3b0a147c0e105d6 0x4743f2429f833e) (w 0x30d42aa858485ab 0x21b466c871a85d7 0x1a7418642f1955e 0x23fc17c8022861b)) (q (w 0x1be0378096863b 0x25a064c2e70191 0x185c04b43299a66 0xc5e18b80968683) (w 0x1aec04f8c9304d1 0x9a46bd829c868f 0xa763f086bb1926 0x23043c98def012d))) (q (q (w 0x26f441a887519fe 0x1aec6498269053a 0x8f404b4361868e 0xcce1998c1a847b) (w 0x162a1b3cdcf012d 0x1ac4512437b8ae2 0xab43b5439f8da2 0x3b141e383cd0712)) (q (w 0xb3413c43b39172 0xee631d8d42859b 0x7e41ebc02507fd 0x16ec11a43f9923e) (w 0x231c3ea42358352 0xffe07a817687f7 0xb9c0bc83b10886 0x4e2217c0131416)))))) (q (q (q (q (q (w 0x4c505842f07fe 0x26721ffc1150316 0x1674289842f813e 0x110e08a81390282) (w 0x4dc2ce8a93085d 0x10be18a80f101c2 0x1eb40de86f705c9 0x1804172c2e710ce)) (q (w 0x14642898176889f 0xffc221842f0112 0xb9c42a43ff8316 0x2bac172442f81da) (w 0x3b404b842f018a 0x31608a88b100c6 0x3a8404f8ccb0f95 0x22c40c580c51376))) (q (q (w 0x3cdc04485130a32 0xffc08a80ed0896 0x5e43d686f68113 0xf4419740c585ce) (w 0x22dc0ee802f0dee 0x112c79b8089018a 0x3b408a81d11162 0xe5c409408987fe)) (q (w 0xbc1e887e51262 0x62c078813900e2 0x1f6a0bcc1150112 0x4e422580c51e6e) (w 0x1ab433240c581da 0x7761378b3a83a3 0x1bdc3e28445059e 0x9be35c814f065e)))) (q (q (q (w 0x2240c580c51025 0x5da044c179022a 0xe5c00c82e704de 0x62c07680f501c2) (w 0x206a062c179022a 0xc540838097089e 0x62c09c8063031a 0x45404480c503a2)) (q (w 0x240bb40899242 0x3940b440c59022 0x7ac6cc40e58296 0x21dc004880a820f) (w 0x53413380aa82f3 0x22c1c1896d02be 0x6a467987d700da 0x1b8a0a6c1171316))) (q (q (w 0x6a4056415f969e 0xd7c0e8c06d00fe 0x33ca137cb850ae2 0xb9608b82cf8352) (w 0x59c172814b0fad 0x1fc0d4826f143e 0x5345c2857106be 0x59e077880b029b)) (q (w 0x202c0bc851b1101 0x1b40b38999029a 0x10140ba808082cf 0x39c276834d0fae) (w 0x3bc440851b152a 0x6a443b880b02f2 0x1eea040c14d02ce 0x2b9a073ca2112f6))))) (q (q (q (q (w 0x28c20a6c40103f2 0x18ec7b641678116 0x99c055808d04aa 0x2b400a408d82a6) (w 0x2360b5806d011a 0x25c07680d501cd 0x23406f82f31462 0x184c4a9408d82da)) (q (w 0x2b61b387ba8157 0x143c5498e8709d1 0x1f540e280ad0f96 0x1eec1f283e90db2) (w 0xf9c4c040ad812e 0x258401b87d681cf 0x5ae35c882682a7 0x28020bacaf70c4d))) (q (q (w 0xf641c281331c82 0x6f41808355069e 0x22dc05682d112de 0x3544e182db06c2) (w 0x18cc79f85c28267 0x2a4c54e80d50266 0x22dc00487d50a1e 0xf941f589c306c2)) (q (w 0x9be6ab80188267 0x1a9c0fa8a150fa5 0x14cc04b82c10fae 0x22941098d7b0a36) (w 0x115413787d50012 0x4cc3e6845108b2 0x1f5400488b68267 0xf9409987831346)))) (q (q (q (w 0x2ac3dd413387d2 0xfac30085fb012e 0x177c60b421387ca 0x67c34886c70326) (w 0x116409987870772 0x64e127845508a2 0x6455e808d0fd9 0x1f4c0c987cd0172)) (q (w 0x269420581e3122a 0x18cc2e18097037a 0x84c1f283eb0156 0x2ae056808d88aa) (w 0x1143eb838d0911 0x117c19d8235087e 0x293c39281c90fda 0x169413080d5076e))) (q (q (w 0x73442d8b770032 0x1ec41618b91013e 0x87c04687bb07e6 0x4cc3e583db0156) (w 0x1e4c3e6408d8426 0x137a046c0ab011a 0x16cc55983c705fa 0x1e445e387c306b6)) (q (w 0xfcc5c88c3518f6 0x261a055c2db1bba 0x2343e986b1022e 0x4cc3c383e907ce) (w 0x23622a845108b2 0x1ac42af85130ff5 0x115422884590f0e 0x2b604687db0266))))))))) (q (q (q (q (q (q (q (q (w 0x1eec31586270fb1 0xae4652846d0d6a 0x2a4c6c881010a0a 0x1f3405687d30a26) (w 0xf9c04687db02a6 0x4cc3c387cb07d2 0x23622a845108b2 0x1e1c0468c931149)) (q (w 0x115422884590266 0x11646498786811b 0x2b6099845508a2 0xdb20a9c09f0dad) (w 0x15c468f41938abe 0x8d635986ce839b 0x10aa130c56106f5 0x47c79b426f8352))) (q (q (w 0xae6310833e823f 0xf207cc0f906a5 0x1ac422b403d80e2 0x3f635980fc8583) (w 0x492161c61d13c5 0x6a447841258502 0x26e2f7809a8503 0xd32168c6b90689)) (q (w 0x248c53a42e58352 0x6d60e181b4867f 0x259a1a2c61b15ed 0xb1c04b434d800a) (w 0xb261648096858f 0x25a0e9c1d3012d 0x182404b434f8c26 0xd6e306809686a7)))) (q (q (q (w 0x25a169c2d3012d 0xaec04b42bd857a 0x1d603a80968577 0x25a039c073012d) (w 0x81404b41d783ae 0x81e1038096840b 0x25a104c209012d 0x75404b420d841a)) (q (w 0x76e0ed809683ab 0x25a105c20b012d 0x8dc04b42398472 0x25e11f8096846f) (w 0x86a10cc21f0431 0x87c0f2421b843e 0x78e10f81e283cb 0x1da11fc21f05ad))) (q (q (w 0x30644534077843e 0x11640738786843f 0x39e099845108aa 0xb5e04689210031) (w 0x1bd43418a3b043d 0xfcc4ae83a717fe 0xdfc00c421f871a 0x87c2ef86910dc6)) (q (w 0xb5c3eb82310c56 0x23842eb87d31722 0x1f341f9821301ce 0x2341ed87b11386) (w 0x115422c8787013e 0x4cc3e587bb08a2 0x270a00cc0ad116e 0xb8402540ad811a))))) (q (q (q (q (w 0xe344e88ea908fa 0x175c3e98ec906e6 0x7d411382ad1bea 0x11643c3809f0f62) (w 0x170c0de845108aa 0x1f641a780ad0f9a 0x22dc09987cb06de 0x18cc2de85ed0c22)) (q (w 0x6404683eb07ca 0x1ae445687e4815b 0xb9c35286d504aa 0x9d405687d70d72) (w 0x2341f283eb0032 0x1e1c3e5809f07d2 0x1144099845508b2 0x8424b82f08033))) (q (q (w 0x862046cabd00ea 0xb9c4c440ad852e 0x4ce5dd82b481cf 0x84e27780590519) (w 0x8660398a5b0031 0x62118c6b91b85 0xb4c32a42758416 0x161c2a58c48856b)) (q (w 0xd8444842d78b12 0xaf412a42f199ca 0x34bc439435f8592 0x1fc1b3c5ff07e6) (w 0x5a423a8151002e 0x14ec1aa8359178e 0x283c4398b911086 0x14038806d0032)))) (q (q (q (w 0xfcc134851311c6 0x6a406a85ff038a 0x36a44648a211036 0xbcc090813882a3) (w 0xd5454287fd0352 0x17fc1f988e310e6 0x486510881b01aa 0x5a603282870631)) (q (w 0x4840a88a850ff9 0x36a446483f30bfe 0x486134851311c6 0x4243a58003039d) (w 0xd5c1ac87150e22 0x7f418083031646 0xb6c18f84010642 0x69e2ae81a682a3))) (q (q (w 0x5c00a80110031 0x5628885168023 0x2b7200bc03303c5 0xc9c19683850d42) (w 0x1adc1068b310202 0x7f603780188067 0x37c00c43199a06 0x82c095832686db)) (q (w 0x33d41a884ba86f7 0xdb21dcc6b9098a 0x4740a0813d198a 0x27fc0ea8cbc87a3) (w 0x43400c43d98c7e 0x133408f41138226 0xee608e83b887b7 0x33d21f2c1d70149)))))) (q (q (q (q (q (w 0xbb41af43e79466 0x7621f5c231012e 0x24a1ffc1bd0806 0xd0436240939db2) (w 0x3c40eb8312880b 0xf9e26283e68817 0x146028805519e9 0xd0a10cc20d0431)) (q (w 0x27c45f442b8a66 0x90410e823c885f 0xcb42f38096843b 0x81412a4443864e) (w 0x24344d382ed064e 0x101428d842e8897 0x14cc78f88be880b 0x23742028def10f2))) (q (q (w 0x21e2217c4f719ca 0x339446e842f1bde 0x33ec46d442f880a 0x43c00c442f885e) (w 0x1ab40cc444f8232 0x1fca0ccc4ef0686 0x4f40c5819d1412 0xd0c0808d968687)) (q (w 0x27c45f851b01ea 0xd84446819910f2 0x239467288dd080a 0x10ac43c4199885e) (w 0x10bc47281991792 0x13bc1b0888d080a 0xd0e0ec88668333 0x6660cc887f11c5)))) (q (q (q (w 0x25e106835b012d 0x9e014802712dd 0xa6106835312f9 0x31aa202c4430479) (w 0x120c394442b8682 0x110e13889c8885f 0x204c5c28c7311c1 0x2e5a228c28d0cb2)) (q (w 0x114e2b981010d86 0x189c61f890b19f9 0x194c1cf44558b36 0x9540e9824088af) (w 0x38c2103c20700a6 0x90620a89dd0a82 0x11663198f1d12f5 0x25ec236c3791039))) (q (q (w 0xcf4302845888e7 0xd6c10486cc88b3 0x11e60fa8a508413 0x82415e8599195d) (w 0x260223dc35b0cae 0x8fc33e44218842 0x21d211fc6671cd2 0xde444803712c2)) (q (w 0x78a241ccbf1451 0x18cc1d4448b8076 0xd3c0ec85c48753 0x2fbc5168a2e8957) (w 0x81c11c44b78ca6 0x12bc31e867c840f 0x19040ea85be8473 0x1bc03980188977))))) (q (q (q (q (w 0x1112264c2ef0987 0x38433244cf83a6 0x201418c44d1821e 0x3c413a431985ce) (w 0x1acc2688665124a 0x82c09589aa84eb 0xdf61be84ce8257 0x2332267c81f1111)) (q (w 0x8c43b44e38332 0x242c0ba44e990ea 0x5442cd83f30522 0x5d620082db1906) (w 0x572231ca3108c5 0x100227bc0d709b2 0x2e4422a44ff870a 0x24f443d8a410a4f))) (q (q (w 0x39944c6452d90fa 0xe1475683c68a7b 0x474225863b0a7a 0x30d4296444b8da2) (w 0x722296c0050896 0x189c1f98d051902 0x3d8c48a88cf0b36 0x5e44688177186a)) (q (w 0x72601180050a5a 0x175c0bc87dd126d 0x2043f341c98392 0x2f9c296c8070103) (w 0x1d4681453d831a 0x14f428f81790fe2 0x7240c6818b0d76 0x3d8c51c41c98046)))) (q (q (q (w 0x155e30a84a9122a 0x1344098812d0631 0x4b6359834304ea 0x239a098c5570391) (w 0xf2c055827d02a2 0x24f41c282b11402 0x144f4854116f2 0x5c400841c98046)) (q (w 0xb4c03a81a904eb 0x2ac40a87f5170a 0x72432c80050562 0x26820e4c6b1127a) (w 0x2ac4674295852a 0xac401180050392 0xfcc29340ab927a 0x175c46888cf186a))) (q (q (w 0x8c002893d0156 0xb4c03a82748157 0x7f60fe81388393 0x542055c0ab0261) (w 0xb6c4738c831b72 0xd0e6dc84008633 0x149e48a83551396 0x18c5c282d304e9)) (q (w 0x115421f88170fee 0x19640c5853b0b02 0xd0c51a427587e6 0xc641f98b9104ea) (w 0x8c293818d000a 0x9d601185270562 0x3cb218cc93d119d 0x242c1a28175127e))))))) (q (q (q (q (q (q (w 0x37742cd86271226 0x320c18c83f30522 0x1413a88d111a6 0x4c416d80ab0046) (w 0x7265c281c88263 0x1fc466383dd07f5 0x4c42eb851f02ee 0x6340c580230d76)) (q (w 0x21d2055c3090156 0x3d3a098c53d0896 0xb6c19c82758a4a 0xd5c5fd8bf08613) (w 0x24d41e383cb085a 0x1e745bc8645070a 0xc242c485850a82 0x23042cd8c811dfe))) (q (q (w 0x1ac444d88c5127a 0xc662fa82db1906 0x6343f781c9101d 0x196409883190316) (w 0x4c605588c30bae 0x26c4e987c903fd 0x151c0be846b153e 0x17d420a86e7127a)) (q (w 0x50403a87ee8137 0x40404d818b031a 0x10540bc86b309f6 0x26e2fa86d1117a) (w 0x3bfc27c83091a19 0x24f42a3846b0b36 0x118a0bec5f50dce 0x2abc05887f90116)))) (q (q (q (w 0x203c1698075092e 0x62c0c687ef0042 0x226c462809b02fa 0x11aa010c8bd0bea) (w 0x4b417389a71aa6 0x3432045c8570d66 0x166c77f84f90982 0x1b9c49e854708d6)) (q (w 0x203a04dc5f5082a 0x26c0c687ef011a 0x226c010808b10ea 0x4c428f88bd0bea) (w 0x8605588c30d76 0x4742eb845310dd 0xcec44a840d1c12 0x223c5c8845508ba))) (q (q (w 0x221432c893d144e 0x222444885f5099e 0x4dc1ed40218042 0x84228408b8986) (w 0xb0433680108043 0x1ac42af800b0a26 0x27c081800b8042 0x244008408d8042)) (q (w 0x2ae12e802c8137 0x22f402c8f4510e9 0xca4010808d0016 0x442b484828017) (w 0x8632c8c291ec6 0x83408e82190809 0x2361a9859f0662 0xff2096c4570015))))) (q (q (q (q (w 0xb4c33f84ad12be 0x17ec23d89e90fe2 0x24f42a088cf07e6 0x27c4668dbb13d6) (w 0x2c1ad86530d5e 0x130c1af80968263 0x38ec60e810f075a 0x194c1ad820d1222)) (q (w 0x2a8c0968130826f 0x12bc008412d825a 0x1a6425b84b10263 0x5f64ec855f160a) (w 0x3f40c982c90471 0x8342f186990df2 0x3f61ad86530d5e 0x21dc0be809f0155))) (q (q (w 0x4b40be809f01fa 0x130a07ec00b06b6 0xe72086c143021a 0x3f607e800b06b6) (w 0x2a4412a82e9061d 0x167c22081d90412 0xb1c059412d86b6 0x314a03ec19700fa)) (q (w 0xbdc39340b38d5e 0x37601280dd07f2 0x9ca0a1c1370015 0x15b450082c903d6) (w 0x27ac1c28a130aea 0xd6c32986af1b76 0x3f40a188750016 0x2cc1af825081fb)))) (q (q (q (w 0x1abc2b389431296 0x2ce4ec835b0ca6 0x3f600580fd12ed 0x1bf20a1c1f7028d) (w 0xe14080840d18ca 0x1ac47488df913ba 0x64e14c821a82fb 0x221a0e4c1a918e1)) (q (w 0x13646c441ff927e 0x354510425185fe 0x2cbc188427386ce 0x12fc34740f781ee) (w 0x15c0c9429985c6 0xb062ec822a8327 0x70c06c8f4714ad 0xba630080fc858f))) (q (q (w 0x65424982350021 0x1acc3688c29022a 0x8d65ca88771022 0x2f2184c09f070a) (w 0x13a218cc09f17d2 0x47419743298c02 0x161c24087a0865f 0x137c62484350862)) (q (w 0x7fc25f8959077e 0x1d943b58a61069a 0x1042a18227037e 0x20c7498df903ea) (w 0x3ffc1c58387062a 0x35c2f5404185b6 0x20c57a8a111bba 0xd0e16d8fff062a)))))) (q (q (q (q (q (w 0x10217bc2f71c29 0x16dc17b40418bee 0xbde1c583870ec2 0x70446788651021) (w 0x89c00f804105ee 0x234c2fb8e9303ea 0xe14373809f0692 0x7e6dc830901fa)) (q (w 0x10604f8db90179 0x2e54466401f803e 0x7e1c2801f013e 0x70600f83850c45) (w 0x27c0e08f4510ed 0x97446741c1803e 0x1914329818116fa 0x3f41c286231a7e))) (q (q (w 0x7e00f809f0382 0xd5448a8dcf0405 0x215c00f80fd078a 0x7065ca85731426) (w 0x7043738b990631 0x1943cf41c1972a 0x239c6e785d68407 0x1e74582864508f2)) (q (w 0x24542b986d101fa 0x111c38f80ac85ef 0xf141aa82f6815b 0x224217bc1c1003e) (w 0x2f4c07e8e911746 0x191423c43098d62 0x3f44e188910f3a 0xc262b9830908ae)))) (q (q (q (w 0x70617b81c1003e 0xbde43b83b50469 0x4218cc3570685 0xc6442b88ab1066) (w 0x234c48a89a1119e 0x7c07e83c506aa 0x204417b8023017a 0x2f200fc0230382)) (q (w 0x7a05ec0230612 0x21da00fc0fd0c02 0x8d20e0c09f08d2 0x21ea11ac3b50046) (w 0x3f411a887d1e3e 0x24da11ac93d0bae 0x8c184c8111ec6 0x3f4300823509d2))) (q (q (w 0xe7c32d87c4846b 0x15cc0be4319922a 0x2e5427f8af482fb 0x3f4011817d11ce) (w 0x9220bec93d0bae 0x194477c87c70a16 0x233c6228b7d0b36 0x234446981f5127a)) (q (w 0x1b9c15382ad02fa 0x8d418a8083003e 0x2f20bec02301fa 0xba40be82350082) (w 0x233a0bec4570083 0x24f40be81c11b9e 0x706011804101fa 0x143457a83bd0801))))) (q (q (q (q (w 0xd240568aa112ee 0x1042e3801f02fa 0x3f40e083150046 0x7c75380bc803f) (w 0x3f430081c10082 0x7c5ea8874803f 0x7c3738bad0083 0x19141c28478815b)) (q (w 0x2eb407e879d172e 0x230c056801f0dce 0x191477240ad803e 0xed42a086b314c6) (w 0x21d4020801f1186 0x106056801f117a 0x3f402082411185 0x10600f80ad117a))) (q (q (w 0x15d40088643101d 0x27ac7c783af0ada 0x7c32986af1b76 0x7e07e86010082) (w 0x3542378ead1395 0xee2020c4e709ca 0x249c00f40ad8a1e 0x3f62b18588817b)) (q (w 0x620bec07f0569 0x6a40b841c181e6 0x9066ab8812846b 0x108c10584f30a11) (w 0x3ac3e942498d72 0x103406642b581be 0xba603184c3087a 0xf1c1e581251d89)))) (q (q (q (w 0xa621a1cb411e1e 0x110c44c43458b96 0xfac52d84c28693 0x2f8a1a6c35b041a) (w 0xe8c2de88f50b32 0xfb45678639069e 0x2e1423a8c7b0022 0x13bc2c485230aaa)) (q (w 0xd9e61a80bd11f6 0xbac04885210021 0x6a416982350162 0x12642bd87ff00ea) (w 0x13bc1b38497094a 0x42175c0bd11f6 0x8d40588091170a 0x1ffc03a81a905a6))) (q (q (w 0xbac2c38497094a 0xbae00280bd1196 0xaac74086870265 0x2c8c1fa83f30796) (w 0x9fc5258f0f06ae 0x113427b83431682 0x4ce2c48c351726 0x92413fc0eb0031)) (q (w 0xd1410042ab8272 0x37cc7578d8f03f2 0xd7467882470d96 0xb6c4b789cb04be) (w 0xaac7524343800a 0x262c008834310de 0x15042778117170a 0x315c3ac87310a96)))))))) (q (q (q (q (q (q (w 0x6540028c550efa 0x75455a85288557 0xb240428279037a 0x18e459487f9082e) (w 0x1504155886f199a 0x31543be8343032a 0x1462b87310eb2 0x21bc17484ef0a96)) (q (w 0x13dc09983430886 0x1d3c3ac878b0efa 0x315c62a844d0e62 0x30d45c9800509de) (w 0x9e62c4854b0a82 0x3dc4155c4431125 0xd16310861d0a6a 0x73c387427984f2))) (q (q (w 0x4e20e7ca351682 0xe340a64367823a 0x2af41b3852c873b 0x130c1ed87e6873f) (w 0x3541ce839f00ea 0x1d3c25284ef039e 0x30d462b82430002 0x1413c857b0a96)) (q (w 0x95406f8154873f 0xb4c03e8c89155e 0x110c55e87e900ea 0x129424b839f00fb) (w 0x556175834504f2 0x9e63c88a7f1871 0x1a2c3da84190ba9 0x136412c82ff0d0e)))) (q (q (q (w 0xd645a083cd1b06 0x1f3c226858504f2 0x2e4c2c384990f22 0x3ae44e54279986a) (w 0x125c03e434592de 0x161c25282790b0e 0x1405e81550c9a 0x924518415585d6)) (q (w 0x2dc740424986ce 0xc08440b78e1a 0x1d2c3998af1016e 0x1c4412587651e1a) (w 0xf4c1e38a1b06ae 0x35f450a838d0796 0x1214124887505b6 0x119c008840d008a))) (q (q (w 0x117423288fd1dfa 0x13bc4c584c30672 0x152c2a088c5000a 0x2e1408b81950a8a) (w 0x8d404d80b0808b 0x1fbc03a82d30137 0x1142c48725092e 0x2222022c195170a)) (q (w 0x11602282358886 0x2c40b38aaf18ed 0x1fbc16980750352 0x1142c38497094a) (w 0x26a022c2eb02aa 0x1d4169809b832e 0x55605e881c8163 0x20241a185b1100d))))) (q (q (q (q (w 0x11342c484f70266 0x1e443be875d0ea2 0x15142a587750e66 0x30d40028c570f16) (w 0x35403a83668267 0x73c40387df157a 0x1e443a884ef073a 0x315c12180010a8a)) (q (w 0x6002854b186a 0x455e83a51011 0x13bc09984a50af6 0x1d6a000c04502aa) (w 0x3dc43788893070a 0x4310861d00d6 0x6022815509de 0x1d416981af14f1))) (q (q (w 0x125c25287df1012 0x4326858704f2 0x11405e800502aa 0x42000c045101e) (w 0xb4c0b8809b095a 0x26e03a8b85008b 0x2f40c5818d0ffe 0xd9a099c0bd0692)) (q (w 0x59e03a82cf06da 0x5d41458eb11395 0xe3402486f50802 0xb6c6be8403142a) (w 0x3ac1b3417197fe 0xcac17784c30032 0x1fda0bac6b906f6 0x59e106820b02ce)))) (q (q (q (w 0x130c1b38d93046d 0x95c563816714b6 0x1bdc52e86f506be 0x2040ba83850756) (w 0x19345ff8171022e 0x13bc2be85390a76 0x634002818b017a 0x2b9c01f801882cf)) (q (w 0x6be06a80df01d6 0x14b41b3808b0279 0x13bc1ce8117035e 0x1aa0e7c18d0316) (w 0x926310861d1ee2 0x9240b38a4f039d 0x59e000813309de 0xd720e7c0df04fd))) (q (q (w 0x13dc4e5896f04be 0xa2c37a424b8efe 0xe9c55f427f8726 0x38141c283b11a2a) (w 0xa2e08b886f02ea 0x13641c28dc7086d 0x21bc145817509ee 0x140c581171e26)) (q (w 0x15f42c081670266 0x299a145c53b0002 0x104c717800d13e2 0x36426c84370822) (w 0x312413f834501ae 0x193414584330496 0x2f427785810afa 0x59c0008133000a)))))) (q (q (q (q (q (w 0x3661748366801b 0x103406986970a11 0x130c21e84cd0296 0x21bc14f811700c6) (w 0x62c2a0857f01b2 0x125c252807c81a7 0x6bc069807d8b06 0x4cc52784ef00d6)) (q (w 0xfcc26b8a6881a7 0x360c0ae894507de 0x130c09c40d985b6 0x45c0c1814b0497) (w 0x13bc2a0814d070a 0x1f452781af0316 0x3415580d30266 0x5d2006c1670002))) (q (q (w 0x9c384407d8742 0x363c200872f09c2 0x256416d800503f2 0x10cc13f8344804f) (w 0x26c3f740d38afa 0x411a818b031a 0x2b1c40b400d801a 0x1a141f7808d0de2)) (q (w 0x20541df825f06ae 0x174426e84e10e1e 0x142be8545146a 0x1d41b380d50d72) (w 0x1bd2099c18b072e 0x29b20b3c6ef0aa6 0x60e12b83590dee 0x2b1c40b82d3012d)))) (q (q (q (w 0x1d400285390a76 0x25e0b38bff072e 0x174426e83bf074d 0x3540998183012e) (w 0x45c03a86b906ce 0x5540c58397100e 0x4ce1ef886e812f 0x4cc0c58c511011)) (q (w 0x25e000800d012e 0xe340b8857d004d 0x2f4277881d1032 0x604b800d0002) (w 0x3400083df1011 0x232000c00d101e 0xf64008400d8d6a 0xc1c2cf8b850412))) (q (q (w 0x2d8430a80978d6a 0x82c0e741338bda 0x5c635c840506ce 0x130c0e784cd067d) (w 0x5d40b883b100de 0x2f40ca81170266 0x1be1dd80010bda 0x1ae4119808d1e99)) (q (w 0xb3401a85c48267 0xd946a2863703aa 0x9c435a859f0412 0x17b45b0861510de) (w 0x4cc0d5807c82e3 0x1bc0008171023a 0x1f625d8cbc80df 0x8bc51c800d100d))))) (q (q (q (q (w 0x4ce22c886e801b 0x36000806f0019 0x2f417c809716bd 0x2952037c0010bda) (w 0x17b425486331b16 0xf2c2be816682e3 0x171c7868a1b050e 0x97c1aa835702e2)) (q (w 0x100420189cb037a 0xe3450a81f9004e 0x4277806f0492 0x25c7a6406f801a) (w 0x403785ed0466 0x25e0aa806f8886 0x8bc51c83ff1a71 0x8242e6880882ab))) (q (q (w 0xf7c11941718b3e 0x25c0aa8a3902e2 0x1bc51c86b509de 0x1f2006c001001a) (w 0x167c104859f125a 0x17ec40788c30d6a 0x17b40068b630bea 0x290468540018002)) (q (w 0x2972006c87d10f6 0x3f3a037c2d902d6 0xa244bf409789ee 0xd6421e852b08fa) (w 0x30d405082fd06ae 0x2e403484a513d2 0x634159853f02de 0x5840f480108143)))) (q (q (q (w 0x23c4ba817f0ae2 0x4a43fc83810762 0x23aa0aacb85032e 0x12b40488a6f0ae2) (w 0xad2048c1970252 0x1fc25981c9092a 0x2445c281550022 0x13bc03580a10ffe)) (q (w 0x1425380bd1106 0x2020b0c0bd0002 0x206277806b0142 0x204006875510dd) (w 0x373c294400d800a 0x21bc0d5800d0266 0x3600080050102 0xec410d805f0c31))) (q (q (w 0x3814195832d0a82 0x17e35c869b0d3a 0x152c2be83b31891 0x2b1c04b8c488103) (w 0x25e29d85390c8e 0xefc34382511e4d 0x25c37a86ef02ce 0x20413c8bff0b02)) (w 0x2b9c1e18142812f 0x1338ba2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7933054781343073214504),(2,67),(3,2150187977402165231815292388286483),(4,14295179351),(5,1148544363044741160),(6,35727302708213217341298479351671996469),(8,14631420108),(9,123708950937735),(10,136904298913999),(11,774709855079800873),(12,9798992004),(14,3837283092688661553170),(15,17114497145),(16,140202162446493),(17,66527433515093),(19,3394588265863916740661),(20,1040457421293019176),(22,125359426814007),(25,8523219990610918957096),(26,14228693133),(27,123709285892160),(30,882795697455374469),(32,75565833678736349054033973),(33,544991085953605639),(34,8043501078399138463784),(37,1416262035217472893586792406134290453312667689),(39,125908443381812),(40,9076770979996406718599),(44,1013427572023418935),(45,1026907036435193956),(46,9076694405056833142919),(47,75868581651466422372524073),(48,9408956492909435781240),(51,1026937822760738903),(53,7181353014),(55,64986515060297305875529779),(57,9195003944),(58,9731907624),(59,648593671881523241),(62,71335183677961893699625000),(64,21103644608692609600469736230465478697),(65,1491011),(67,8523413693776159121509),(68,100609676443681),(69,8006855302525681213480),(70,9076838541687533264936),(72,968387731620339857),(73,35893516918730857462395918892006711334),(74,572024226576769071),(75,172881056776406533322459391340754355265577),(76,549707644132965457773498335366),(77,968361891352158248),(79,712789),(80,2150192938834835793456188856016913),(81,7969952819826545688711),(82,117110270623796),(83,1126023616599310493),(84,4685941425712012869679),(85,123709420126263),(86,1035946126090944695),(87,15436669071),(88,981899078513336360),(89,140203236532264),(91,540416917520700817506552726961870411448324),(92,468410098126192657),(94,17114521721),(98,14362574969),(99,140202431127709),(100,127005875036212),(101,12684099636),(102,999917328065290387),(103,1108005919353659542),(104,571992890830938144),(105,2576128492271973152772663269400596),(108,37360996099469839449378793362080427439651482148882),(109,262468981064691778736762175492),(110,2150143411560750958125395818487826),(112,10000425012),(114,846764701413171252),(115,117110606323764),(116,117110606028852),(118,10537312308),(120,10000310324),(122,14295408692),(123,6936777500419930759220),(124,8043753310768690602117),(125,14295474228),(126,262472607879039608275549569056),(127,7822122130718134927413),(129,15101247574),(131,7932955736241568137255),(134,972865490576900136),(136,15101255873),(137,1237124),(143,945856537599049875),(144,614083848138936198518712737833),(145,571987392802971655),(146,572014334193311791),(147,572013781216280623),(149,968374534258720808),(150,9076838541687330865192),(151,123709756735703),(152,123709689569486),(153,164714279949994362287491500727157091737620),(155,140203236188200),(161,544992182982221831),(163,544961945942671367),(166,262471096795574584281116631093),(167,968374537145409671),(168,144296839413377551044330620662847837159464),(169,8121049175),(170,968377836015689873),(171,1859772),(172,15101288532),(173,549711270762787296477539614862),(174,123616502338688522714783762),(175,1062975419295695012),(176,35727302646306846201927452230611812405),(177,139652339761278),(178,5903665253400882282557),(179,38387453479834795056046100),(180,2251609940123412383380589655678985),(183,436884902143926289),(186,64986773391281031046414376),(187,14363033756),(188,117659958976566),(190,7563885732482690121768),(192,126458200227942),(194,117656200593472),(196,17614380458366584147917967953282351108),(201,126455045546025),(204,15033172055),(205,15503425656),(209,106115624304785),(210,1013426474928185428),(211,9150598493086072537208),(216,8560320694376492990597),(217,117661972430864),(218,2150150837085366486082543937691666),(219,4990027413439234661082624713826367),(220,127558449995952),(221,1026943868463816800),(224,117107988775046),(228,923341288241266833),(229,16711860310),(230,118761685901447),(232,112710479126663),(233,95118829191208),(235,90718635196456),(236,125905154768936),(237,125905155432488),(238,4361171204643180596307672125546631),(239,125905692565556),(240,125905155432500),(241,774709854475821097),(242,1026915284114505769),(243,139649050722388),(252,34088551882759),(253,123709421002838),(254,5903633724904821522472),(255,65965089436714193438302656806399295492),(256,10847144907794660253702),(257,262470492295739758672506667017),(258,100617059360808),(259,70124560519167615516966952),(260,1108012517094187048),(261,100616522227752),(262,127005875298344),(263,571992890830880815),(265,66526896644151),(266,1040432129773830289),(268,8523364136588206456872),(270,70126183859667699789512744),(271,21103604053777527111237754440726880311),(272,2398355985748178935849),(279,125354795540585),(280,118209782366374),(281,1026926276277772352),(283,792724804889280552),(284,1071980420131061933),(285,1144041305388277813),(286,1044926384022028328),(287,42207776084352830573734166298203652137),(288,123159732461664),(289,982956431121395484359301439494),(292,69826169716801),(293,720658413684670504),(298,12483674284),(302,125909182627926),(304,122609976574048),(305,468429891147636781),(306,3468379745205874638852),(307,12483698833),(308,14362280022),(309,124807187431476),(310,1144033066903814270),(311,972863841242325125),(313,48362825692783790661214249),(314,53882311630898),(315,69219341984059482428383380),(316,21103644626024374650268355541059674144),(320,7969957296484513882198),(321,106115624050833),(322,126458199482470),(326,123159664599136),(327,11007057972),(328,55531041890309),(329,125358687854692),(330,140202162626717),(332,549493036313665555),(333,1117019713462796304),(334,2040021),(336,117660697731158),(337,21103644591356310488466182758279225376),(344,125351507066965),(346,1144000627015204990),(348,553994985197125676),(349,97318524297256),(350,11879702568),(351,136904298946775),(352,468400752277372933),(353,33551455035463848864268334),(354,17114800350),(355,3837305602440192925701),(356,11879686184),(357,69825498669118),(359,86321730297989),(360,68010047315137269540724869),(361,11879456808),(362,1108003718115483700),(363,1010197459362789708318875598880),(370,65289779492336695667474577),(371,12282388532),(376,16710942784),(377,103364630290565),(378,4685941423515808424004),(379,140202094542902),(387,127008962699471),(388,140202095337558),(389,4685941425714630418487),(390,138001326964788),(391,97867541938228),(392,846774597487591476),(393,103365100077108),(395,16711950376),(396,140203102232628),(397,9372022455321329352886),(398,9372063008604333727829),(401,35738087759892),(403,104465886920854),(404,7896161326732369379369),(407,1108003718585311284),(408,8560329705974398378119),(409,69826370838587),(410,8818012098223959105577),(413,468427693265363014),(414,15369511089),(416,16712015912),(418,32038895664268126466719764),(419,2039893),(422,127008022913064),(423,15638241320),(424,9076770979996205965462),(425,128108608659496),(429,15638257704),(432,2040001),(433,270246217769164845),(435,968374535937228936),(436,846744356890910788),(437,12685107252),(439,129757876101316),(440,8707709980136235327582),(441,4685968447310448222249),(442,140202631921716),(443,1581229),(446,100616924201000),(447,12684861492),(449,968361890748178567),(459,702640713217089569),(460,106115691372716),(461,572023679572500527),(462,2576128490760557718425582231281717),(467,69825297276990),(468,8781690636508180676660),(475,95042366073928189103713900314103563015255112989114389),(484,31435871794158843229233184),(487,1013431976379170999),(488,7969961814378463600772),(489,35738289020960),(491,378322711207911430),(494,10537295924),(495,193),(496,126458937974886),(497,2150183025642303247206571399487492),(498,959367334869762088),(499,74357424381469331945603206),(500,116008275722372),(508,3099332257800228478997),(512,3173222820734921252885),(513,38386567995586860485615652),(514,74357498019799896817729576),(515,116561924366468),(516,125358017388676),(517,103363018915880),(525,71637304380335269904613428),(526,698225386013423068555558158355),(527,12027736550504854511622),(528,127008694264015),(530,136353737310295),(532,117661570228358),(533,17114800168),(535,129756265242800),(537,69825297080375),(540,4706091023448653364388929567383605),(544,127008962355252),(546,103366375276596),(548,8191286718315256610966),(550,15053020595190753755202),(551,12282159236),(554,257522661737861847470404304962),(556,15504023745),(557,224307217989731),(559,468429892288651341),(560,1126029652906123300),(566,139650930286718),(568,954863736451006548),(569,139653346238590),(571,4685936918815998222391),(579,3837377681477190721577),(580,25995041347460474903633926),(581,887303695665373225),(584,454914145603985449),(586,114358941220999),(590,436900846203306001),(593,436895898266763281),(596,126459139006569),(597,1062975419294580776),(605,1044961022799355944),(609,9799016488),(612,100617327550504),(615,7896161332229927927872),(616,135252212342836),(625,15034138720),(628,7896161326732369788982),(632,4685936917166730780727),(635,1012666387638228292889223798805),(638,4464607518428148318249),(640,999917878962077846),(643,262472305868968153700064837652),(651,123709555400911),(660,1026908682682105910),(662,12214255632),(664,17114800343),(665,16711852215),(667,524930102672417253277450035241),(671,436884902009708561),(678,609136020865042665324292497545),(679,1148544363783618662),(684,968391028611719318),(695,572008835024666671),(699,42207532655818064223487422742362464392),(718,81922609545268),(720,571992890830938160),(723,70126220505421030774784055),(724,155037179813915),(728,1581239),(730,16711950549),(743,38387195238944507204976679),(747,17114521652),(750,136353804877944),(754,1071984270166769830),(771,103366039478324),(773,15369347237),(780,999917328870719671),(812,17114521807),(814,1148554259388268664),(816,963875881494413376),(818,1107986123714625588),(819,1144045712428351662),(820,999917878962176183),(822,123709958062285),(864,11946663988),(870,9076843046387410395302),(876,657599221734514775),(891,12819292332),(898,1751936540138848260),(900,1769950938648330244),(901,12953510045),(902,1787965337157812228),(905,1823994134176776196),(906,3318039),(907,1842008532686258180),(910,4685968447862754230310),(912,3350797),(913,3911142140323983638597),(914,53332488495121),(918,3186967),(922,15839232179),(923,3350807),(924,3186971),(926,3318043),(927,3350811),(932,3350817),(934,292768063793922065),(935,3252517),(938,15369511069),(943,3350823),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(951,3285297),(953,3350833),(956,88859885128365020432220200),(957,3910998007541573992492),(959,3350845),(960,3187007),(962,12953510033),(963,981902380739707084),(966,3285319),(968,14942340130748496445506),(970,14610298737421724516418),(971,2089133),(973,9150233644883486949441),(975,32039855016569794759639046),(978,463926290647785513),(979,32040076413534073967444034),(980,3318109),(982,97868145918004),(986,13503588686185123004494),(987,13503588675189469765710),(994,12685000756),(1000,9261238420729274294334),(1001,1143994578694602878),(1008,16712007893),(1013,118761551454356),(1020,12685000861),(1024,116561924366501),(1029,117661972742198),(1030,14698610901),(1040,13758898333),(1042,124807187562548),(1045,127557308375149),(1046,75323526479940),(1048,106115624075421),(1049,17114456236),(1050,136903426236500),(1051,124805576818740),(1052,118208037281844),(1053,972894626494054452),(1068,68916630976868549806759988),(1073,118207835955252),(1076,8523368657785120546951),(1077,14430150708),(1080,9076811514592278274198),(1081,3837377668281373466665),(1102,2150098844208105591415721020260358),(1104,15369216052),(1105,981901280825409620),(1106,1117012568181407864),(1110,100615448461398),(1111,468430990793498671),(1113,544991085953859592),(1116,571992889958408224),(1117,1121523864859607092),(1153,954848892909838389),(1154,454892702644117512),(1155,125906363392052),(1156,21103644531930654356122563617545666566),(1163,864795044049289269),(1165,138003206545556),(1166,129756869337236),(1167,34088551882774),(1168,12282208308),(1172,10134519894),(1173,17114578996),(1174,130306355789908),(1179,2089148),(1180,9113736533434378256436),(1181,11007139892),(1182,2089189),(1183,14647097636781151133702),(1184,5152286701149666038394332898271368),(1192,1126025813206212655),(1194,50583239294995),(1196,50583239565331),(1197,549710667369788644338594611334),(1198,572024229194113079),(1201,855770251199168654),(1202,9999908916),(1204,82472499675157),(1207,30240126828564),(1212,1116974629257904180),(1213,1876156),(1215,262470492037476332793191841836),(1216,15101255878),(1217,16711876791),(1218,60480052568151),(1221,14899454099),(1223,4095636594410358423596),(1224,15101190304),(1231,609136020532996765649785241748),(1232,1679548),(1237,968374536339898420),(1239,8194355953691415560143200380420102),(1243,963850594338021462),(1246,116556286443604),(1247,17114800344),(1248,1107994922022248500),(1249,1581108),(1253,32989040254996),(1256,571992890495352870),(1258,972865490979455109),(1259,628941247698974383220416757902),(1261,1144031967391498361),(1263,572010484829143110),(1266,572008834085085206),(1267,8449613206687674122437),(1268,53332622712849),(1270,32039670540121858879045636),(1271,144297005242303993884846205953379041165318),(1274,32989040255012),(1275,46733271146501),(1276,55531511914578),(1277,572010484829167686),(1281,125908578640005),(1282,2089021),(1283,463926291520200745),(1285,15101255886),(1287,454914145603887140),(1288,3837377660034230853670),(1290,571992890495377446),(1291,869299194305052829),(1292,123709957972125),(1293,69822679752751),(1294,98417364082708),(1295,112710479159430),(1296,454910295165706260),(1299,1026926273861558336),(1304,86321663098964),(1306,55531511914516),(1309,53332018872397),(1310,16711983329),(1311,38387896237737305700835372),(1312,1026920776303419446),(1313,3025504733163744821267),(1314,7563885732483294199953),(1316,4686022491057880162372),(1317,98531291680774055686422596),(1319,69825498677327),(1321,1040450275608510599),(1322,127558718603428),(1323,382843355278901268),(1327,118761551110277),(1332,2474706541639984282934696663859250),(1333,959370085461631123),(1337,8523395679932775022742),(1339,117110270566547),(1341,113260906021007),(1344,16712007895),(1345,17114775774),(1346,468427692124217361),(1347,4685909879623900274705),(1349,7010483410271739207822),(1350,122060220833975),(1351,959382179283927126),(1353,7969961794035753451574),(1355,136902083084340),(1357,8302007728900203405472),(1360,125358688600164),(1361,117661972824128),(1367,936844940499099784),(1368,15503990999),(1374,1318928),(1377,123709555400864),(1379,314470321470415540720478142508),(1381,126451958202455),(1383,1144039658134085701),(1385,6752080345311889596503),(1387,12684861487),(1392,118761551708293),(1393,9933299847),(1394,129757876101284),(1395,3911124121526621863942),(1396,499956738612125704),(1399,9224218770766104657956),(1402,454893802491289620),(1405,16779092156),(1413,454916894382956561),(1416,140204444524760),(1424,1040455223410811063),(1425,14905446628856040955950),(1429,783720903901159572),(1434,15839232123),(1439,17114800335),(1443,9076838540037124833391),(1447,1130533264211607716),(1455,1144039658134380649),(1456,1026920778719633462),(1467,382843355748802580),(1474,14698602653),(1480,53332421550148),(1481,572010485097603104),(1488,3910984495093021786156),(1491,1117015317564457080),(1493,391843407506776071),(1503,69825296998447),(1504,91883048187080092137390096),(1510,32038895664264827462058000),(1512,1319008),(1519,486445391383175204),(1520,262473817100029646078455365636),(1529,468429892825489444),(1531,968378385771675814),(1533,490934144717955118),(1535,69825297129531),(1536,1031441426817859781),(1538,1008892638194090080),(1540,136354810806392),(1541,572024229395554336),(1542,108312969494662),(1543,468427692124020744),(1553,127008023109777),(1558,14905446628855839596585),(1560,1044962122311065775),(1562,53332018831392),(1563,116004651442244),(1564,21103644601263457654040081686669410348),(1565,15839232187),(1566,980480549862111492157183737897),(1567,468430992873914404),(1569,378313914779222020),(1571,105011884048467),(1572,123314344747336099095494722),(1575,123709555343517),(1576,12953510048),(1578,122408425186410819356295234),(1579,119688342092277903713206338),(1582,70126220825214540153864254),(1584,51682885427219),(1590,3837386668332997222436),(1592,7564011834922329342097),(1593,2089165),(1595,95668048920721),(1597,468427692862636064),(1598,130307430326404),(1601,463906499438460975),(1609,2040023),(1614,468396903785332743),(1617,16711950519),(1618,2048229),(1621,571987392802971689),(1630,129754050429085),(1635,14496702599),(1640,118761685516436),(1650,2040039),(1655,56631157776469),(1656,2576128490155799620174094440783916),(1658,9076770979996407218326),(1663,2040037),(1666,468429893161099300),(1673,6494042131851214160008),(1674,1126025813206352029),(1679,999917878962151559),(1683,16778641565),(1684,15839273117),(1686,136904768684247),(1692,15504023716),(1694,118760477474949),(1699,15369470139),(1700,66526292647977),(1704,9076770979996205637767),(1707,14430150813),(1708,38387195238940657437827113),(1710,1843413),(1712,68010121106633106924404797),(1713,2150098845719558045365482201071620),(1723,17114579101),(1726,571992890495352854),(1728,1117020816129425449),(1729,15089819494550180372486),(1731,981889732597473426),(1735,10256777048639016419346),(1736,571992890495377430),(1740,7932955736241568268438),(1743,549711270947254737214635131022),(1745,3837314625581896466439),(1747,1013431976379072695),(1748,119311306784854),(1752,82473305383048),(1763,15053115172981817532478),(1767,544991085953720361),(1774,454899300049502253),(1783,463926292795285545),(1785,33539064520742),(1799,234198726703366148),(1808,8191327264454791561351),(1810,544991085618315332),(1814,136903760986196),(1816,463922444504588329),(1830,140204444598494),(1831,572017632325853246),(1832,139650594226276),(1835,15101239489),(1836,1040432131183337622),(1839,999917878961954963),(1840,454892702778335252),(1842,1933491),(1854,17114456239),(1860,1040457423172173988),(1861,9076870068535266394247),(1862,55531042127892),(1864,463904850171043881),(1870,116561924366485),(1874,972895729294246024),(1876,572008833883758630),(1878,16779149373),(1879,69826370822199),(1882,454910295165779973),(1883,38387232159450402621153321),(1890,15089914069593136472110),(1891,572013783833829438),(1892,38387232159441056772317225),(1893,123709488275639),(1894,707147614802550920),(1898,88515048620080),(1901,9150242665829321703544),(1903,126457663250599),(1905,454896551270432809),(1910,118761551200325),(1912,572024229798355023),(1913,69825901322327),(1915,3837377666631099293704),(1916,3837377684775725506565),(1918,468427692728123400),(1922,2576170584953281332432423753203756),(1925,117661570228367),(1926,262474118076930293647676858374),(1928,191321466445903),(1929,1581213),(1930,16644579448),(1933,972863841108107399),(1935,463926292661051433),(1936,860257354729111639),(1964,31435797989182994966487072),(1968,4685936901221664596009),(1976,572024230267854903),(2005,105557411676212),(2011,9076667379610442629270),(2015,891803995751981191),(2018,234199826416320516),(2021,7305658333200229924999),(2023,292763115857453076),(2035,103360670351410),(2037,69825297096763),(2047,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751668 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc21e84190f3d 0x4cc06a813900c6 0xa8a099c9590b12 0x5ae2a2849f0afe) (w 0xd413b801702bd 0x5e371816d0d32 0x5c621b82030879 0x4ca0bfc79f186d)) (q (w 0x4ce527854502d6 0x1e5461681430485 0x90c39d41838f22 0x14bc1e081450286) (w 0x60c25e86c90596 0x9e45ff8583093e 0x25c4ac8a4f0266 0x287a099c0a1157a))) (q (q (w 0x12cc0e48145892a 0x5545c2801100fe 0x6be3fb81838122 0x1fd44bf86c712a1) (w 0x1f3c5108fcf0f6a 0x14e4624879109ee 0x287c0b641cf8a76 0x30c419880350ff2)) (q (w 0x18e42cf860506de 0xfcc17a8d0483ab 0x440ea87f5038a 0x2ffc2c081cf08ea) (w 0x6bc55e808104f2 0x2e14006811d0266 0x14277806b0142 0x420e7c1610002)))) (q (q (q (w 0x1fd20f4c30703aa 0x2e140e781e9090e 0x47409981af157a 0x1ac00281610142) (w 0x73e006800109de 0x18cc0ea880106dd 0x12cc24a41d59a72 0x440e88a1e83d3)) (q (w 0x7460488b85042a 0x1e7c101c10b0185 0x25fc1438687028e 0x59c3da87b71496) (w 0x30b43c481491f9e 0x1cfc39b84f70f9e 0x14e462487910ece 0x9e42c08bff0a76))) (q (q (w 0x290a10dc06b0102 0x1cf4386810b0292 0xfd426a80650e2a 0x10dc21e87690eca) (w 0x3f3c0b3847f0c96 0x24fc61e414980d6 0x104c343838f077e 0x13dc21b8a491b8e)) (q (w 0x160410d814909b2 0x14ec040827917fe 0xf20a4c06b0a72 0x1341f48229037a) (w 0xfb43cf8431007e 0x142406684b909b6 0x15140b58171081a 0xf608e86b90a82))))) (q (q (q (q (w 0x7bc11681bf1871 0x30b4121814700ca 0x3365ff87910f2a 0xf0421a81bf0459) (w 0x1b241658b91147e 0x9e42c1849f019a 0x5244ac8a4f007a 0x40028133039e)) (q (w 0x4740b084ef00d6 0x31443f4403d801a 0x57c56b897e819b 0x78a0b3c1bd037e) (w 0xd74179815f04ae 0x59e0b3830506aa 0x2ddc0e7c1bf06b9 0x13dc0b383ed14ae))) (q (q (w 0x14ec29c8c490efe 0x104434184fc82cf 0x59a0f7cef10c8e 0x6ac06641678c66) (w 0x7dc11441ab8fd2 0x16a418041f780ca 0x1c5c08582df0186 0x10f41fa84d50832)) (q (w 0x1cfc29c8069150a 0x80a061c4f70e6e 0x50c19b871713da 0xb7415b8301058e) (w 0x1cdc0358245048e 0x30c0d581670ee6 0x312429d857b09ee 0x65429484ef00d6)))) (q (q (q (w 0x129406141679e3e 0x27dc0a181fe8187 0x9141238feb056e 0x5c03f814483ff) (w 0x2440aa8b850022 0x161c24b81950c66 0x59c06181ab031e 0x31243a481950a52)) (q (w 0x34277806b000a 0x5840f78f1f007a 0x5fc284407f8002 0xada061c40d0832) (w 0x50c0fb8259024a 0x315c25287710486 0x30c19d817118aa 0x25640f785410a8a))) (q (q (w 0x106445783948187 0x1dbc12182cb03fe 0x1d1c3a287670f02 0x127c0c787430e82) (w 0x30c2c18585094a 0x400281ef00fe 0x1ae40b084ef00d6 0x1fe01e800d023a)) (q (w 0x8a404e81bf00f1 0x10f420f804d008e 0x7440d7404780d2 0x292c1fa80470356) (w 0x3124390857b0afa 0x14e429d87670f12 0xc0a023c4ef00d6 0x2f0203cc301039e)))))) (q (q (q (q (q (w 0x2a14114822b037e 0x360c032843b009a 0x1a1c365807909b2 0x1dcc3e780470f6a) (w 0x1ac62487910efe 0x11e29d853909de 0x2760ea87851121 0x28841db826310e5)) (q (w 0x1072061c53907e6 0x1cb439c87050216 0x1a1c36580790eee 0x135423f84130dde) (w 0x2a1421e83f509b2 0x14a404e80cd00d2 0x12642c3818b0186 0x1429c80470a96))) (q (q (w 0x584277806b0002 0x11e03f803d001a 0xbec1548f0514d1 0x63c114822b037e) (w 0x1e7c2188741009a 0x28ec26d84dd0ec6 0x5c420685090972 0x15042438a4f0b12)) (q (w 0x2740d5404d8a8a 0x13425280798a52 0x13bc0358005032a 0x3408e86b902c2) (w 0x121c4ac807f007a 0x1e2026c001008e 0x160c2c284a50316 0x1fc0238487009a)))) (q (q (q (w 0x360068001007a 0xf603580970291 0x399435c811d1f6d 0x18cc01e880906ee) (w 0x207440380c3102a 0x1ac0008005017a 0x57201ec00d09de 0x117451f844d02d6)) (q (w 0x78c203868504ae 0xec5c884e109b6 0x205c1b78d3907da 0x205431981290266) (w 0x13bc0358005100e 0x2074527848712b2 0x401e80bd001a 0x201c2d88808807b))) (q (q (w 0x7a2006c00d007a 0x2d3c15a8e9d006a 0xd540de80170dc6 0xf631989cb12de) (w 0xe140478a8b0fa5 0x3542008c770706 0x11e08b82cf09de 0x11c510803d11dd)) (q (w 0x23ec0508abd0ffe 0x40068005017a 0xb0c2c08ae8807b 0x25c37a822304f2) (w 0xe3450a80810806 0x13bc01e8cab0492 0x14e40068001000a 0x27b4534403d8a76))))) (q (q (q (q (w 0xe446058e9103f2 0xb6c1a280d30d96 0x32ac29d85391ffe 0x373c2368e50809b) (w 0x2a2c00c40799132 0x45c63b82cf011e 0x20c40ca87e90706 0x7cc64e407f832a)) (q (w 0x33c462481bf0e2e 0x1d1204bc53b0a72 0x10fc0c78065127e 0x2a1404b849918f6) (w 0x13406b840109b2 0x224a026cfff0186 0x1e402682b10eaa 0x1405e84ef007a))) (q (q (w 0x62201ec00d0002 0xe2c4e58fcf077a 0x2af40138047070e 0x2f427788fb0ffe) (w 0x11e39289591ffe 0x11c1248a4f0739 0x11cc44c404789de 0x1e624380bd11de)) (q (w 0xd1457381f31be5 0x36422640979396 0x160c2a286ed0dd6 0x2a1425283ef149e) (w 0x10041c2807f013b 0x2564277809701aa 0x1fe03c8cab149e 0xcf41bc8385142d)))) (q (q (q (w 0x187415888930de2 0x11c03c807f0c42 0x340008005007a 0x8840fc8d62807b) (w 0xd12023ccab071a 0x3ffc4ac80471956 0x205c69c881480f3 0x100c748821f037a)) (q (w 0x14277838d0102 0x206402688190a72 0x1405e84ef103a 0x13601e8001001a) (w 0x51a023c249008d 0x7d40df8909179a 0x11641aa881713ea 0xe144048cab0346))) (q (q (w 0x1e404e87df0722 0x11c24388150722 0x293c0a68fff12b2 0x13bc026881d1032) (w 0x40068005017a 0x60c3f7400d807a 0x24b40af83ed150a 0x39841aa81bd1182)) (q (w 0x3400083010606 0x302c77e80fc807b 0x1fbc0c68069094a 0x231405e88cb0306) (w 0x3401e8687009b 0x1fba01ec001000a 0x1340c186eb13d2 0x400280bd1196))))))) (q (q (q (q (q (q (w 0x31c4008404d801a 0x1fbc0cb809102aa 0x45c2804d02de 0xf601e80d5001a) (w 0x10343bd8b470665 0xbfc0f582a9055e 0x1a2c114822d087a 0x16b403484a51186)) (q (w 0xa0c0e287ef17be 0xe64315892d02ae 0x23141bb8d2906f2 0x232c000803d1112) (w 0x3443a86b9017a 0x1360cb8044807b 0x15ba034c3411501 0xb5a03cc38d0a96))) (q (q (w 0xc8c762897f0932 0x1ff203fc9cb06b2 0x130c02280918e9a 0x1160ca8109016a) (w 0xd6c319859f00f9 0x48c5c2804480fb 0xb6c190838d09de 0x1e46248737071a)) (q (w 0x1a445a88f700fe 0x100a022c5390a76 0x13bc02280d105fa 0x63404d87fc808b) (w 0x1a402280798316 0x2e1414a88a4808b 0x220402288ff0cb2 0x6540ba404580d2)))) (q (q (q (w 0x24203fc11d070a 0xf1a048c07f0306 0x1bd204bc8f71d8a 0x25a04dc54b0c8e) (w 0x23cc04d8c490122 0x8447f807f069a 0x1a445a88f7008a 0x1ff2010c06900f2)) (q (w 0x11624b84a50162 0x1ac45418c7300c1 0x846ab88c880c3 0xd0471686bc80ff) (w 0x1fc355802109de 0x38c52980188043 0x8440d407f898a 0xd04696402180d2))) (q (q (w 0x954176832a8123 0x3bc40b40978dee 0x27607788148137 0x2202050c57113cd) (w 0x28433480b19ec2 0x23b4262806111fe 0x1fc47983ed140e 0x36a45478ae109ca)) (q (w 0x8427788c9098a 0x2b8c167801880ff 0x13bc090813c8187 0x33608b819501aa) (w 0x5c01d838103c5 0x23b469c863306de 0x3542698195019a 0xee03f881b0042))))) (q (q (q (q (w 0xdbc0de83ed14ad 0x28844768d390c66 0x23cc01d807f0042 0x52c5228ba68077) (w 0x2b8c16780191316 0x2a143fe81a9022e 0xec40d80210bf2 0x33603f84d901aa)) (q (w 0x60c3fe808113d1 0x23fc40d88b511ee 0x1fc51088ed127a 0xec0588021019a) (w 0x2884476893d11fe 0x8601080cd00fe 0x1a6452a848b0b79 0x8201dc633194a))) (q (q (w 0x184401d40219926 0x1fe1f088dc8077 0x20600884af189d 0x260c0488f6110f1) (w 0x339403f88e50a2a 0xafc04040918a62 0x840488511002a 0x199c13382388103)) (q (w 0x245c11f86d504aa 0x18e425789a10dba 0x14c467280150022 0xc5c40983bb057e) (w 0x5601080811026 0x132c4388691014d 0x164425781a68103 0x1d40be40918b2e)))) (q (q (q (w 0x4bc28b8010814f 0x2c628985610cda 0x56010801511c6 0x1422010c2bb1a25) (w 0x3c5444b40cd885e 0x1a4069c01501a3 0x21bc3d2888e80d3 0x1a469689830c22)) (q (w 0x34c17883610a2a 0x64c6cc4015802a 0x61c05786190d46 0x34e07184c280d3) (w 0x21c40d08d9f00d1 0x144c72f86b9023a 0x1702034cda7015e 0x6434f8d3d03b6))) (q (q (w 0x157468f83511cbe 0x2be289811d0d72 0x50409e80df0985 0x1a4434d80cc81af) (w 0x18cc57d8ba7114a 0xde44108b85067a 0x267c26682e4819b 0x2e14022858881b3)) (q (w 0x206c068801500f2 0x1e67b088fe808b 0x206c03c81831101 0x11400a87250ffa) (w 0x238c03088f301a2 0x144c0d6809080c3 0x238a030c81b00c2 0x2c2c3fe4045808a)))))) (q (q (q (q (q (w 0x33445288ed1846 0x18440d8821170a 0x206c6ab88c9022e 0x23fa03cc04511c6) (w 0x24f444081bd0806 0x13bc47681d51a72 0x1e444b819500c2 0x18640d8d571192)) (q (w 0x18402280150921 0x2c440d8d571192 0x11641a8874802b 0x178a00acc930029) (w 0x1862cf820d06a6 0x1e6639865d1aed 0x2464eb848f1e15 0xfa2066c57718ed))) (q (q (w 0x10da07ec06d00e2 0x8043af87bd0c06 0x23cc2f2840d142a 0x10242d1834f09e2) (w 0x125c26384eb07da 0x13418d829700f6 0x94c13d8021155e 0x31dc0538075019a)) (q (w 0x15244f487fd05a6 0x36440828101062a 0x206c0ca85dd01de 0xeec00a88d70af2) (w 0x34e2010c8ff01a2 0xb3c033824d03c6 0x654077813918ee 0x846ac88f30f36)))) (q (q (q (w 0x15246c881011036 0x177447f80d111ae 0x13242024021802a 0x1adc1ad820d065a) (w 0x1ee07181c080cf 0x4540ca8a770495 0x85c7e540a781de 0x24462384f4819b)) (q (w 0x1c476d4091881a 0x8414d888080e3 0x23fc068854913d2 0x2322071c01511ae) (w 0xec44a04105813e 0x29dc0388c770217 0x10544fd88c901de 0x2af408a80e311e6))) (q (q (w 0x23fc2a489e90ffa 0x5446b80211102 0x8640d80d10af2 0x82038c0750099) (w 0x238a010c81b00f2 0x235c08280211aba 0x14cc41a4021802a 0x3461b0889880f3)) (q (w 0x35a071c3611111 0x146c086c195021a 0xb12090cce50136 0xea091cc730a9e) (w 0x18cc01086e50702 0x230c09088168077 0x38a090c02119ca 0x49601083410fc2))))) (q (q (q (q (w 0x84099c3410fc1 0x232c23b8044828b 0x9a40908125028a 0xbc2090c021002a) (w 0x9a42a480211c62 0x14cc4374125802a 0x3440108361024a 0x48401080e30042)) (q (w 0x13b452f8c7c81a3 0xec0ca813b123a 0x364408088170136 0x344090807910fa) (w 0xee0108ce50a36 0x15244f48d590a59 0x84299801504d2 0xee06881210076))) (q (q (w 0x33944618d590089 0x484010803b0137 0xee00a826901a2 0x18cc2df86930d79) (w 0x220c6f788ef0c22 0x23d400a826900f2 0x232c28d81e719ca 0xee090803b0042)) (q (w 0x48a03cc0210856 0x346010803b19ca 0x31cc4068b3f0021 0x48601d80210a36) (w 0x150401083351c99 0x1e420a85f90076 0x84090804501a2 0x114718801504d2)))) (q (q (q (w 0x8403c80d10242 0x8201dc01504d2 0x5401d84e30b6a 0x230458888ca80f3) (w 0x1140718def1ec2 0x541348ce51186 0x1e401083170a3a 0x27c00a803b09c6)) (q (w 0x3c3200ac01504d2 0x1adc030402183f2 0x54006880e8077 0x5400688ca80c3) (w 0x346004881080f3 0x38e40781a50fdd 0x58a090c1fb1115 0x3a32091c4ef0012))) (q (q (w 0x445e41258d0a 0x23420a2c015117e 0x23620a4c8f5017a 0x7c46588e5001a) (w 0x34461414d802a 0x2f44724155802a 0x2f447d4157919a 0x24071415d91a6)) (q (w 0xd641b185a081c7 0x1fe03f881682bf 0x2852090c1211199 0x233a010c38d0042) (w 0x12720b0c8ef017a 0x59e591897f18aa 0x10e40f5854118b9 0x2fda0b5c38d142a)))))))) (q (q (q (q (q (q (q (w 0x6f469c41718dee 0x5fe1aa873482fb 0x58a0a9c15311a5 0x2401b4189803e) (w 0xde1468121013e 0x19240f8839b0e39 0x2f440841218bee 0x7c465418f903a)) (q (w 0x65e2fd88ce8327 0x542548015069a 0x19c08c84288347 0xec014808d091a) (w 0x2bc50540298d6e 0x68c01488dd11a2 0x40c27140298bda 0x165c1528ed48077))) (q (q (w 0x108400884af0372 0x444119812f071a 0xa45b085ed0a26 0x540cb80bd16be) (w 0x5425480150376 0x6f436a8460815f 0x18cc25d8d3904aa 0x1ad455888790412)) (q (w 0xa42f6859f0076 0x2c44684029815e 0x19a014c02911ba 0x2ac401d40af822a) (w 0x36c3f9407f80fe 0x10045c2804d09be 0x18c22f81f911be 0xfcc21d8e250522)))) (q (q (q (w 0x204c2068d57028a 0x55c1ad838d02d6 0x23741a688790052 0xf7c4464029802a) (w 0xec03f88db0052 0x22b403989d48053 0x1b3403e404d81ae 0xd4c50a881303d6)) (q (w 0x23443c81570b3e 0xa427188dd0d6a 0x237203ec01500fe 0x1f4446802908b2) (w 0x1b9c11d802980fe 0x43c261823c80fb 0x83409b806703ce 0x2cc091406786b6))) (q (q (w 0x54014819900fa 0x1fe277817880fb 0x502046c0090029 0xa12059c13d01a6) (w 0xa4277801500fa 0x34e057887680fb 0x36e08e8219027d 0x27a43f3819d0279)) (q (w 0x36c08b85030a82 0x143c2628a5300f6 0x171c03e80d30d6a 0x19c00a807f01a7) (w 0xcc0bc406789a6 0x1f427780670a92 0xce00a80d30b8e 0x19e16d817d05fd))))) (q (q (q (q (w 0x63c6ab893711b1 0xcc033807f86aa 0x372033c015011a 0x377417f8301000e) (w 0x134c019815d05b6 0x58403f80150b8e 0x1e00a808d00ce 0x19e17f83d70601)) (q (w 0x3443f880ef18ed 0x1314539407f802a 0x6342a0807f0a1e 0x9f414383cb0dea) (w 0x19c1ab802104f6 0x57c4e881f90492 0x171c03e891f0202 0xcc1c682db09a6))) (q (q (w 0xd6c2d340d3800e 0x1c1c680d301b7 0x1e01985c700fa 0x139a019c0c700e1) (w 0x1314529807180f6 0x234003888b0a1e 0x494467400787be 0x6f40108d39012a)) (q (w 0x51424484030646 0xe340af85a703f2 0xd6c0a98aa302c6 0x171c03e8579003e) (w 0x1c0008015000e 0x8600a85c700fa 0x35c08680eb1251 0x861ef8020812b)))) (q (q (q (w 0x5401080af02f1 0x171c03e80070002 0xcc3f84007802a 0xce50288d88043) (w 0x1a3c15c89e90041 0x3741f180bb0b36 0x236426980d107f2 0x27d40128c8311a6)) (q (w 0x52401982db0602 0x960468015000e 0xf340c6802101a1 0x941ac89f504b2) (w 0xec00a808d11b2 0x612010c08d1116 0xbdc04680210776 0xc2a010c08d11b2))) (q (q (w 0x166c7f340258a92 0x42400180c1016e 0xb6c00388d1000a 0x841c681f91b22) (w 0x1d9438a874f011a 0x19c1aa83571646 0xe340af8d9103f2 0x49c46984d31116)) (q (w 0x234468802105b6 0x2042010c3df000e 0x2340108179014e 0xc744654021802a) (w 0x84c2fa80248067 0xcc00a828502f2 0x1c010800b0d76 0x173c7544025802a)))))) (q (q (q (q (q (w 0x2c35d803280fb 0x2e00a80070042 0x94019c5f515a5 0x5400382850016) (w 0x1de42a08592811b 0x128424d87910eba 0x1d421e81b3092e 0x54c18a800500c6)) (q (w 0x23414681a11de6 0x1c14284150bea 0x8400a800b004a 0x28644c88786814f) (w 0x15047908326815f 0x5dc51880af0416 0x6840ac80a70272 0xa140058025022a))) (q (q (w 0x234146809f000e 0x252005c0150042 0x15e40bb81950a3e 0x54010800b0d76) (w 0x63a005c00b0076 0x5400584ef1aae 0x2c6ab88088043 0x10240e680a2804b)) (q (w 0x143c27380f300f6 0xc05b85a3098a 0x1d9438a874f1b1e 0x10440b81271646) (w 0x19c3e883571aae 0x57c6c881f90202 0x143c26982db071a 0x941248005098a)))) (q (q (q (w 0x2c2778021000e 0xc6ab88068007 0x400540038016 0x3582010c003002a) (w 0x144c0d68067025e 0x9616d880f117e 0x1b240138f110a0d 0x1c4c3d484bf0532)) (q (w 0x5442cd8eb5135e 0x2a40fc80250802 0x1416d838d1b22 0x92401080290006) (w 0x21e2001c00b09de 0x8400180258162 0x2c444640038016 0x2c0108003004f))) (q (q (w 0x63c0d68ac28007 0x5400181570a26 0xe00584ef0042 0x5401085f50051) (w 0xf7c001800b09de 0x2b40b98a8c8007 0x1c000850f0166 0x2c001811d002a)) (q (w 0x1c2a684c28003 0x2c001811d0d72 0x8c450e8236800f 0xd9c4b48c050416) (w 0x6540268513023a 0x8600584ef0006 0xa6001808b0015 0x1bdc01482c90041))))) (q (q (q (q (w 0x4740ca8175009a 0x2c27780010006 0x8400088128043 0x1c5e88ea48053) (w 0x400580030052 0xc28988128007 0x600580010042 0x201c4048f61102d)) (q (w 0x14dc44440038002 0x3d84444400790ea 0x40aa800d10ea 0x6542ac400b802a) (w 0x8600581170006 0x10340318eed0875 0x1ec35a8cf5027e 0x8408b84c514a6))) (q (q (w 0x4f46638a308043 0x1c40781170352 0x540008021001a 0x534262826c8043) (w 0x5405e84ef0042 0x3c4413a87228043 0x12fc4aa845b09be 0x3ffc49f804715ea)) (q (w 0x3b143b288bf0f56 0x7cc11083570482 0x28546558f61071a 0x223446f82db02be) (w 0x13bc002887902ae 0x3efa014c0150002 0x363c05a8019084e 0x7ac1108b230e2a)))) (q (q (q (w 0x32ac1c68117059e 0x1c40782db142a 0x2c43a8889118a 0x84287800d00f2) (w 0x2f427780010052 0x5cc02e400b802a 0x33d4546899f0fd6 0x1ae408e84c507ce)) (q (w 0x27405084e4801b 0x1bc00680d51cc2 0xd4467a80011dbe 0x150435c811d098a) (w 0x3e4549400d951a 0x1c2010c31514ee 0x2c262800d10d2 0xa61ac8166801b))) (q (q (w 0x3401ec03d00c1 0x3600a800b062a 0x48444e86331d59 0xfc51088db0fa2) (w 0x5400080051f9e 0x1441a88020807f 0x8635c80cf098a 0x2140bd81650789)) (q (w 0x1a8c0b88d99036e 0x443f985050566 0x3c6c710805500a6 0x33c000800f039a) (w 0x4740ca813b0d72 0x7ac31b8170801f 0xc4017822b0b86 0x1fcc03b88db0566))))))) (q (q (q (q (q (q (w 0x36478f86a30d3e 0x435c88dd133e 0x4740ca813b00c6 0x236c30281b08083) (w 0x103454988b3005e 0x541a88505023e 0x18c35c80cf062a 0x11e08e81950276)) (q (w 0xbc1398e8911b5 0x133454980310056 0x3c02080470d3e 0x65409d8021117e) (w 0x4005811d062a 0x83a007c00d111a 0x204a015c001054e 0x6da007c00d001e))) (q (q (w 0x1bc01f830102fe 0x294c6a8854111ba 0x288446d863f0cd2 0x4277831500d6) (w 0x47406781cd0022 0x53c68a40318d72 0x236c018869b0d46 0x3ac60288bf1442)) (q (w 0x204c00080d501de 0x2c006888d001e 0x4ec010814c801b 0x34277811d032a) (w 0x54277818f0016 0x3ac1e8400f801a 0x34007818f032a 0x36005801509de)))) (q (q (q (w 0x143c00583150079 0x2caa007c015001a 0x98400886f70892 0x400b863f0c82) (w 0x236c1aa8b85023a 0x5e00088bf1442 0xacc010c1830fe5 0x5c01ec3cd0063)) (q (w 0x75446e403f8002 0x51c1c281068083 0x1d0c0c882b3078a 0xc0444e876105b2) (w 0x3f3c01f80170056 0x1ac08e80050646 0x4277814d062a 0x8200bc195002a))) (q (q (w 0x400582fd0172 0x2010c00f111a 0x10446d403d807a 0x64415989050286) (w 0x1d8449f874300ca 0x5400080050eca 0x22fc277831500d6 0xc41e2403f832a)) (q (w 0x4015803f0712 0xae277814d007a 0x89c16c81eb02e1 0x95c0df82ad05fe) (w 0x2c00b80210056 0x3c44680010a1e 0x84468a4017801a 0x8619583270d3a))))) (q (q (q (q (w 0xec468a81d500bd 0x301451088db0042 0x204c00b80d5026a 0x143c0a6800f117e) (w 0x2c35c811d001a 0x3342005c4ef0002 0x3600581ad0a26 0x144c54d81310b1d)) (q (w 0x46c04085611302 0x3406f80eb0032 0x360058513035a 0x2c0068ab10005) (w 0x2c8472c80988007 0x3f44ad80691b0e 0x684000813b1c42 0x45c35c88711cbe))) (q (q (w 0x15841e786a30a26 0x2fdc2478a7a801f 0x397c4ad8d87030e 0x3c48180ff05a2) (w 0x397c1e788710d46 0x144c00186b91d96 0x68408b8981001a 0x340c7800b0ac2)) (q (w 0x54300801509de 0x52001c3df0002 0x26da005c0030cc2 0x5400487f114d6) (w 0xd5409c800d8006 0x4040338abd01de 0x364454380d103e6 0xb6c2698001142a)))) (q (q (q (w 0x42007c003002a 0x1b440638d271cfa 0x5e46c881118e6 0x134c005800f0012) (w 0x3e00a800302f2 0xc0078d5d09c5 0x27d44f7896e801f 0x15242198c61036a)) (q (w 0x5400181531756 0x860008cab05b6 0xeec0108f131021 0x612015c00309a6) (w 0xc0bc802b0012 0xae00783bb002a 0x3c0158e5709c5 0x368c621400f8006))) (q (q (w 0xc1434682df07ee 0x40e28ee310e6 0x100c0be81808057 0x7c0b180011ec2) (w 0xc600188bd002a 0x3a441c282a107a9 0x67c19e8459050a 0x5400080311546)) (q (w 0x373c14940318006 0x13a400088bd0062 0xc60078003002a 0xe9c4c7847f13bd) (w 0x3d841c684330dea 0x8c010854902be 0x40b18cab0062 0x3c27184e9003e)))))) (q (q (q (q (q (w 0xea010c0150006 0x60411d80318006 0x13a400080371ec2 0x7c01081630af2) (w 0x3e0018015001e 0x14fc3f889b70215 0x138c00083550ff2 0x860ca81150006)) (q (w 0x34a40058a7712f6 0x22f431986e7001e 0x2e00188110006 0x1fc403f800d0215) (w 0x29dc0ca80210172 0x4373800f022a 0x3600a800301a2 0x344006870b1115))) (q (q (w 0x714001800f002a 0x54000800b0526 0x2362005c003117a 0xc007800b0612) (w 0x13b460084e68017 0x862bc8030801b 0x128c014400b8016 0x14fc5c988b906ae)) (q (w 0x138c0008005031a 0x147c14040298006 0x1aec08a80290366 0xc269818911a6) (w 0x3c38584cf002a 0x2c2698177002a 0x24005c0210006 0xdc44654021802a)))) (q (q (q (w 0x2c0118021003e 0x18cc0078115002a 0x1b40a586d88053 0x1bdc047810b12c6) (w 0x2c00183810ff2 0x45400a8021003e 0x9bc0148195001e 0x1aec28f89e90366)) (q (w 0x5dc00781150a92 0xc00f88cb09c6 0x5400580230042 0x26147798ac68053) (w 0x28c403680cc8063 0x2fcc0188181042a 0x7c4658003000a 0x5400580230042))) (q (q (w 0x40e2800f022a 0x393c76381688063 0xf0c1df89051422 0x6cc1ac80310b0a) (w 0x23044f4802b0122 0x4540bb81950052 0xc271854917fe 0x232c000800f062a)) (q (w 0x8c01088c5003e 0x2272014c0150016 0x6fc0e1835504ca 0x2e44bd85410286) (w 0x31407180af0566 0x5640d088c5000a 0x7c2bc823b0302 0x8c00180210002))))) (q (q (q (q (w 0x60409080150016 0x232c00080030476 0x2c0118021003e 0xae0148579002a) (w 0x26145ef84b51055 0x2e40c08d810366 0xac46081c50476 0xc35d80290af2)) (q (w 0x8c010801f0002 0x133a005c0150016 0x2c001800f0b62 0x5430080150042) (w 0x20dc52a40018002 0xe00081d9069e 0x2e1c681f50125 0x1992007c00110d5))) (q (q (w 0xb043844015823a 0x424025872f055a 0xc9420c82e1017e 0x7d4764864913a2) (w 0x180400283730c8e 0x240274005871a 0x1b8a010c001001e 0x106a014c00106fe)) (q (w 0xae000802906fe 0xe00080f50005 0x1a4432b8e8b1819 0xdfc65e819501ca) (w 0xdbc40d80010052 0x18142cf84411a72 0xc6ac863311e6 0x248440d40038002)))) (q (q (q (w 0x414e80031102 0xc14e8c088007 0xac009400384d2 0x139c48d8a031076) (w 0x138c28c800d09da 0xe00080f50006 0x840018a97112d 0xe00089c3001e)) (q (w 0x36000836b1a8d 0x52009c001009d 0x5600086b901ea 0x62010c2bd040d) (w 0xe415e820701c2 0x209441b87c506d6 0x7643198a550956 0x872015c001069e))) (q (q (w 0x31b2018c01900e6 0x92400240378bee 0xdfc39a83108073 0x2074000863301da) (w 0xfe61d8254807b 0xc00f80390079 0x18cc572893b102e 0x3b343ff403d8002)) (q (w 0xb6400c89d10236 0x407686c107ba 0x10401c881c8083 0xdc11482b300c6) (w 0xde300801f03ea 0x205c41c80ed0185 0x52454389290fee 0xfa01bc001006e))))))))) (q (q (q (q (q (q (q (w 0xdc1d486570f8a 0xf40de81df03c2 0xde00080030c66 0xf6000893b100d) (w 0x407683dd0185 0x6f405c87e7100e 0xdc3008117007a 0x206c00088a0806f)) (q (w 0x5b201bc02b006e 0x18cc1bf836f006a 0x14468881101da 0x236454387f1033a) (w 0x235c43b88d3003e 0x40158003006e 0xdac01080308057 0x2954412828f0f8a))) (q (q (w 0x7640018939025a 0x1b82010c001069e 0x32c40480ed061a 0xae01580011386) (w 0xe3475b85a71595 0x35643008acb0c0a 0xc627780030652 0x840188d491195)) (q (w 0xc60158003003e 0xc401580030209 0x270c04f88888063 0xc401580010006) (w 0x27c0e5402b99fe 0x2ac289800a8063 0x22fc0c980210426 0xc4e188890056)))) (q (q (q (w 0x164081400b8002 0x3412a86570752 0x230c00084410006 0x22fc51e88c90016) (w 0xc3a005c02b0006 0x4189400d8002 0xde00080e0806b 0xb9a01ec00101e1)) (q (w 0x41bf403f8002 0x11e00089648083 0x1112025c00112f1 0x4332404d8002) (w 0x14600087ac809f 0x20e2029c0010f89 0x42eb40558002 0x176000885880b3))) (q (q (w 0x181a02fc0011741 0x443140618002 0x19e0008e0e80cb 0x241a034c0011175) (w 0x47e2406d8002 0x1c6000892080df 0x24aa039c0011f55 0x41ba40778002)) (q (w 0x1ee000893a80f3 0x3a203fc00107b9 0x44d540818002 0x22e00089c0810b) (w 0x3ea046c0010149 0x42ce408f8002 0x24e00080ec8123 0x7204ac00101e9))))) (q (q (q (q (w 0x4135401d8002 0x276000830c8133 0x75a050c0010191 0x404440a38002) (w 0x29600081d28113 0xea2053c00105a9 0x407340a98002 0x2b6000840a8157)) (q (w 0xdf2057c00109a1 0x418840b38002 0x2de000812a816b 0xc6205cc00107c9) (w 0x407b40bb8002 0x6000832e817b 0x2c446f800511c5 0x2c04f803b1926))) (q (q (w 0xec01380210056 0x2c04f802b07be 0x2ec05888e48043 0x2c015809f0076) (w 0x14c59a40218042 0x2a432286570de2 0x55c1c680030c66 0x33941ef88e3111a)) (q (w 0xac46e84e30332 0x2c412e40218042 0x2e0058021013e 0x8636485230de5) (w 0x202c005802b0049 0x1772005c00b0006 0x64c46440258062 0x1343058096804f)))) (q (q (q (w 0x1b445680a700a6 0xae00586b909de 0x4a012c1890049 0x1c440740138056) (w 0x4c04f800b0006 0x2e140e488a28007 0x308c40780470082 0x21d401c88c3000e)) (q (w 0x65405181fc800f 0x45c03d80550126 0x3c003880f0017 0x1c00788c8800f) (w 0x22f40478810800f 0x3c4454007800e 0x172003c0071112 0x2332009c0030082))) (q (q (w 0x1e00388bf001e 0xae04080610031 0x13c02681dd0121 0x1fbc0ce86b9007e) (w 0xd541e5816f054a 0xe1437b80b3078e 0x4a435c80890002 0x2fea02ec007002a)) (q (w 0xe2461f85ad07e2 0x166c1e383c9079a 0x13c35b88d10bde 0x233c04480b9115a) (w 0xd5404681bd012a 0x1fc2030c0030156 0xbc15981151b62 0xd5403081e5079a)))))) (q (q (q (q (q (w 0x25404680ab00a2 0xbe0018089007e 0x81410580530055 0xfc05986f7064e) (w 0x22f401788d68057 0x2332017c00700ba 0x1c01788bf002a 0x222400a888a805f)) (q (w 0x3aba003c007005e 0xbe02f80158586 0x1462be83690de5 0x12fc1d3857f0039) (w 0x205200ec9f9146a 0x1154017405d8006 0xf4c61a8c7b1436 0xe3416583cb078e))) (q (q (w 0x15f41d3402f87e6 0x4e406a8a351d1a 0xbc0c5839700ea 0x45c1c6800b00ba) (w 0x17600380830492 0x17602e800b100d 0x24c020805b02d9 0xc55e88150fea)) (q (w 0xd5411285a080b7 0x16040288ea9087e 0xbc00e838d0afa 0x2a1c1c6805b07e6) (w 0x17400382490106 0x2a1406187e6803b 0x201c02a80931482 0x17400e8003022e)))) (q (q (q (w 0x2c117401d800e 0x74300801d0006 0x2740de8aee803b 0xbe049804100f6) (w 0x292a028c00b1025 0x1e9c3d7845f0f1a 0x25747b884810aa2 0xfcc1c6802106d2)) (q (w 0xc7c021806e8043 0x283c34681c71afa 0x10401084db09c2 0xe341f985fd1026) (w 0x1400188db11be 0x7443c88df00a2 0x3d62002c0070106 0x96c02f401d8a76))) (q (q (w 0x1ff40318c0e8043 0x24c0ca80c30272 0x45c47683f300aa 0x62021c81b0006) (w 0x1fc0568099010e 0x23cc04985ff0082 0x66c00188ed0be2 0x23b402185f111e6)) (q (w 0x1447180070006 0x8cc513802e800b 0x1c44b8003111e 0x160028809000a) (w 0xf1c5ff8bbf0041 0x4a419583850796 0x8604486b9007e 0xd41a580a504a9))))) (q (q (q (q (w 0x2b400c803700ca 0x2dc00080a700a6 0x132c0ad40018d72 0x142402b824f026a) (w 0x13400c81e50a02 0x13c029803d0116 0x1ae40538085015e 0x1c401085410006)) (q (w 0xc5403580010252 0xc540394001800a 0x7f2000c0050002 0x10403f80ad1252) (w 0x1640881950126 0x12477c806f1d19 0xe9c4f28ea90d06 0x233c2fe838d0de6))) (q (q (w 0x235c003888b000a 0x5200cc0030002 0xf4c00e805f0072 0x234c44f83c71172) (w 0x233c2fe838d0596 0x19c5f040158006 0xc9400d82e303e6 0xe3408081131afa)) (q (w 0x4ec1f9882c8037 0x15f42bf801b0a3e 0x17f400c854b002a 0x2a1c3f8819d119e) (w 0x233444584d3000a 0x24c46988d7000e 0x440880030002 0x21dc0388810800b)))) (q (q (q (w 0x61ef8001000a 0x600081cb1926 0x152400484f1112d 0xe3403e40058002) (w 0x42a484ef1546 0x1092002c005000f 0x36a00ac001011e 0x13bc55188c3071a)) (q (w 0x27c00280150002 0xcc0bc40058002 0x28c238401589de 0x1adc048832d001a) (w 0x5414280a1041a 0x13bc0bc8009007e 0x113c015400d813e 0x3446488810172))) (q (q (w 0x160028001013e 0x13c4444400d8266 0x1aec2a4800d137a 0x427780050062) (w 0x340998044801b 0x400284ef0062 0x2f431d81e4800b 0x1a6c3518029016a)) (q (w 0x65400180410026 0x2404f804b1036 0x3bda006c0050002 0x103c09d898f00c6) (w 0x7b408084f50a3e 0x3aa44f28e4f074e 0x6540bc8007071a 0x2a845ff85fd00e2))))))) (q (q (q (q (w 0x2224464800509de 0x42a4809f001a 0x27c0bb80470006 0x1e00084ef001a) (w 0xc404d400d853a 0x14003800d09de 0x33bc44840058002 0x339400680051112)) (q (w 0xf7c0008549000e 0x140cc8000800b 0x15e401d80b10003 0x13bc01640058002) (w 0x5da003c0030002 0x24003817900e2 0x2003c00509de 0x35742ee400d9aba))) (q (q (w 0x1c00284ef0002 0xc016880a800f 0x142778001001a 0x600080071946) (w 0x16000800f002d 0x23fc03c8c730cb9 0x14004804b0002 0x2c0c7400589a6)) (q (w 0x14013809f004a 0x16447f40078002 0x140138025000e 0x15b403b40058002) (w 0x31cc3cb88330022 0x134c0f38068800f 0x2a040b140098002 0x400283410012)))) (q (q (q (w 0x276a002c0050856 0x23fa004c001001e 0x1c0008009053a 0x26fc6f78e2c800f) (w 0x26f446088cb004e 0xc00080050326 0x40038027008a 0x17f4567802e8013)) (q (w 0x14004800111de 0x17f4011818f0006 0x14004800111de 0x600088ff0006) (w 0x400f88d700b2 0xd1c004809f000e 0x12 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h28 h36 h44 h58 h59 h62 h64 h76 h79 h81 h92 h100 h110 h120 h122 h126 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3941 u14 14),(R u1 Z3 1),(R u1 Z3 1)⟩,Z959,Z1756,(R u36 Z2667 36)⟩,⟨⟨Z290,Z4062,Z290,Z290⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R (R u120 Z2911 120) u128 128)⟩,⟨Z512,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2218,(R Z3262 u128 128)⟩,⟨(R u79 Z772 79),(R u126 Z1546 126),Z2450,Z3606⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,Z1808,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z378 u136 136),Z4084,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u85 Z1171 85),(R u36 Z2024 36),(R u121 Z2943 121)⟩,⟨(R u79 Z551 79),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2276,Z3380⟩,⟨(R u79 (R u76 Z810 76) 79),(R u79 Z1585 79),(R Z2537 u81 81),Z3742⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4020,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1041 u92 92),(R u37 Z1873 37),(R u126 Z2797 126)⟩,⟨⟨(R u1 Z421 1),Z4116,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1217 120),(R u57 Z2076 57),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨(R (R u76 Z616 76) u92 92),(R Z1470 u157 157),Z2382,Z3469⟩,⟨Z896,Z1614,(R Z2591 u122 122),Z3813⟩⟩,⟨⟨⟨Z139,Z4041,Z139,Z139⟩,(R u21 Z1083 21),(R u37 Z1907 37),Z2850⟩,⟨⟨(R u76 Z488 76),Z4136,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u57 Z1248 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R u126 (R (R Z3207 u110 110) u122 122) 126) u128 128)⟩,⟨Z705,(R (R Z1526 u14 14) u62 62),(R u79 Z2415 79),Z3517⟩,⟨Z929,(R u37 (R u1 Z1677 1) 37),Z2641,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3946 u14 14),(R u1 Z11 1),(R u1 Z11 1)⟩,Z969,(R Z1761 u100 100),Z2677⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4068,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1143 21),(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨(R (R Z534 u12 12) u15 15),Z1331,Z2222,Z3319⟩,⟨(R u79 Z776 79),Z1557,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1013 u28 28) u148 148),(R Z1813 u100 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z395,Z4088,Z395,Z395⟩,Z1188,(R u120 Z2045 120),(R u121 Z3027 121)⟩,⟨(R u79 Z557 79),(R Z1389 u92 92),(R u37 Z2285 37),Z3415⟩,⟨(R u76 Z814 76),(R u79 Z1589 79),Z2557,Z3747⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1057 21),(R u37 Z1882 37),Z2824⟩,⟨⟨(R u65 Z441 65),Z4121,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1221 120),(R u121 Z2100 121),(R u57 Z3117 57)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1482 85),Z2388,Z3475⟩,⟨Z901,(R (R Z1630 u64 64) u160 160),Z2604,Z3821⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4045,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1104 85),(R u37 Z1914 37),(R u120 Z2886 120)⟩,⟨⟨Z495,Z4142,Z495,Z495⟩,(R u121 Z1268 121),(R Z2167 u122 122),Z3225⟩,⟨(R Z720 u110 110),Z1532,Z2420,Z3524⟩,⟨(R Z934 u81 81),(R u101 (R u65 Z1703 65) 101),Z2645,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3951 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,Z979,(R u36 Z1771 36),(R u120 Z2684 120)⟩,⟨⟨(R u79 Z335 79),Z4072,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨(R u76 Z542 76),(R Z1339 u122 122),Z2255,Z3323⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1566,(R (R Z2484 u110 110) u128 128),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4001,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1021,(R u36 Z1822 36),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z404,Z4092,Z404,Z404⟩,Z1196,Z2052,(R u121 Z3037 121)⟩,⟨(R u76 Z595 76),Z1393,(R u101 Z2317 101),Z3425⟩,⟨(R u76 Z821 76),(R u79 Z1596 79),(R (R Z2566 u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),(R u101 Z1890 101),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1226 120),Z2112,(R u126 (R u121 Z3132 121) 126)⟩,⟨Z651,(R u85 Z1493 85),(R Z2404 u15 15),Z3495⟩,⟨Z908,(R (R Z1654 u92 92) u128 128),(R (R Z2615 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4051,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u120 Z2897 120)⟩,⟨⟨(R u76 Z499 76),Z4148,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u121 Z1280 121),Z2183,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z754 79),Z1538,(R u79 Z2426 79),Z3550⟩,⟨Z943,(R u36 Z1724 36),(R u36 Z2650 36),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3955 u14 14),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z983 u81 81),(R u36 Z1775 36),(R Z2697 u100 100)⟩,⟨⟨(R Z349 u69 69),Z4078,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),(R u36 Z2016 36),(R u121 Z2939 121)⟩,⟨(R u76 Z546 76),Z1353,(R u76 Z2262 76),Z3328⟩,⟨(R u79 Z806 79),Z1580,Z2488,Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4015,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1037 u92 92),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨(R u1 Z414 1),Z4101,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1213,Z2064,(R u121 Z3041 121)⟩,⟨(R (R u76 Z612 76) u92 92),(R u21 Z1456 21),Z2330,Z3441⟩,⟨(R u21 (R u1 Z847 1) 21),Z1601,Z2583,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1077 21),(R u101 Z1898 101),(R u120 Z2840 120)⟩,⟨⟨Z479,Z4132,Z479,Z479⟩,Z1235,Z2135,(R u121 Z3144 121)⟩,⟨(R u79 Z660 79),Z1511,Z2411,Z3501⟩,⟨Z924,(R (R Z1658 u92 92) u128 128),(R (R Z2620 u59 59) u179 179),Z3870⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4056,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1128,(R u37 Z1960 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z503,Z4157,Z503,Z503⟩,Z1294,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3258 u128 128)⟩,⟨(R u79 Z764 79),(R u126 Z1542 126),Z2435,Z3601⟩,⟨Z953,Z1729,(R u36 Z2657 36),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3943 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,Z962,Z1757,(R Z2669 u56 56)⟩,⟨⟨Z291,Z4064,Z291,Z291⟩,(R u21 Z1140 21),(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨Z528,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2219,Z3263⟩,⟨(R u79 Z773 79),Z1547,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3612⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3985,(R u1 Z42 1),(R u1 Z42 1)⟩,Z992,Z1809,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z389,Z4085,Z389,Z389⟩,Z1180,Z2026,(R u121 Z2944 121)⟩,⟨Z554,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3384⟩,⟨(R u79 Z811 79),Z1586,Z2541,Z3743⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4021,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1044 21),(R u37 Z1875 37),(R u126 Z2799 126)⟩,⟨⟨(R Z429 u137 137),Z4117,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u120 Z1218 120),(R u57 Z2080 57),(R (R Z3102 u92 92) u122 122)⟩,⟨(R (R u76 Z617 76) u92 92),(R u85 Z1475 85),Z2383,Z3470⟩,⟨Z897,Z1620,(R Z2592 u122 122),Z3816⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,(R u21 Z1085 21),(R u37 Z1908 37),Z2851⟩,⟨⟨(R u76 Z489 76),Z4138,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u57 Z1251 57),Z2152,(R u126 (R (R Z3209 u110 110) u122 122) 126)⟩,⟨Z714,Z1527,Z2416,Z3519⟩,⟨(R Z930 u81 81),(R u37 (R u1 Z1678 1) 37),Z2642,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3947 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,Z970,(R Z1762 u100 100),(R u120 Z2678 120)⟩,⟨⟨(R u79 Z331 79),Z4069,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨(R (R Z537 u12 12) u15 15),(R (R Z1336 u92 92) u122 122),Z2250,Z3320⟩,⟨Z777,Z1558,Z2470,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3995,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1014 u28 28) u148 148),(R Z1814 u100 100),Z2753⟩,⟨⟨Z400,Z4089,Z400,Z400⟩,Z1190,Z2046,(R u121 Z3028 121)⟩,⟨Z558,(R Z1390 u92 92),(R u37 Z2287 37),Z3420⟩,⟨(R u76 Z815 76),(R u79 Z1591 79),(R (R Z2562 u58 58) u178 178),Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1885 37),Z2826⟩,⟨⟨(R u65 Z443 65),Z4123,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1222,(R u121 Z2102 121),(R u57 Z3118 57)⟩,⟨(R u79 Z645 79),(R u85 Z1487 85),Z2390,Z3488⟩,⟨Z903,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2607,Z3822⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4047,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1106 85),(R u101 Z1932 101),(R u120 Z2888 120)⟩,⟨⟨(R u76 Z496 76),Z4143,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u121 Z1271 121),(R (R Z2168 u110 110) u122 122),Z3227⟩,⟨(R Z721 u110 110),(R u126 Z1533 126),(R u79 Z2421 79),Z3525⟩,⟨Z936,(R u101 (R u65 Z1704 65) 101),Z2646,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3952 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,Z980,(R u36 Z1772 36),(R u120 Z2686 120)⟩,⟨⟨(R u79 Z343 79),Z4073,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1158 85),(R u101 Z2000 101),(R u121 Z2936 121)⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R Z1340 u92 92) u122 122),(R u76 Z2256 76),Z3325⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),Z1571,(R (R Z2485 u110 110) u128 128),Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4003,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,(R u36 Z1824 36),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨Z405,Z4093,Z405,Z405⟩,Z1199,(R u120 Z2053 120),(R u121 Z3038 121)⟩,⟨(R u76 Z602 76),(R u21 Z1449 21),(R u101 Z2320 101),Z3427⟩,⟨(R u76 Z822 76),Z1597,(R (R Z2567 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4033,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R u101 Z1891 101),(R u120 Z2837 120)⟩,⟨⟨Z455,Z4127,Z455,Z455⟩,(R u120 Z1227 120),Z2117,(R u126 (R u121 Z3137 121) 126)⟩,⟨Z654,Z1496,(R Z2406 u15 15),Z3496⟩,⟨Z920,(R (R Z1655 u92 92) u128 128),(R (R Z2616 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4052,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1110 85),(R u101 Z1941 101),(R u120 Z2898 120)⟩,⟨⟨(R u76 Z500 76),Z4151,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1282 u81 81),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z760 79),(R u126 Z1539 126),(R u79 Z2427 79),Z3551⟩,⟨Z944,(R u36 Z1726 36),Z2651,Z3909⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3958 u14 14),Z35,Z35⟩,(R Z985 u81 81),Z1782,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z372,Z4081,Z372,Z372⟩,(R u85 Z1168 85),(R u36 Z2018 36),(R u121 Z2940 121)⟩,⟨(R u76 Z547 76),Z1355,(R u76 Z2265 76),Z3351⟩,⟨(R u79 Z807 79),(R u79 Z1582 79),(R u57 Z2490 57),Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1038,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨(R u1 Z415 1),Z4102,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1214,(R u57 Z2067 57),Z3052⟩,⟨(R u76 Z613 76),(R u21 Z1458 21),Z2340,Z3445⟩,⟨(R u21 (R u1 Z849 1) 21),Z1606,Z2586,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1078 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2841 120)⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4133,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R u57 Z1239 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R Z669 u69 69),(R (R Z1523 u14 14) u62 62),(R u79 Z2412 79),Z3503⟩,⟨Z925,Z1659,Z2627,Z3871⟩⟩,⟨⟨⟨Z284,Z4057,Z284,Z284⟩,Z1129,(R u37 Z1961 37),(R u120 Z2908 120)⟩,⟨⟨Z504,Z4160,Z504,Z504⟩,Z1296,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3259 u128 128)⟩,⟨(R u79 Z766 79),Z1543,Z2437,Z3602⟩,⟨Z954,Z1732,(R u36 Z2661 36),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3944 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,Z967,Z1758,(R u120 Z2674 120)⟩,⟨⟨Z293,Z4065,Z293,Z293⟩,(R u21 Z1141 21),(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨Z532,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2220,Z3317⟩,⟨(R u79 Z774 79),Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3987,(R u1 Z43 1),(R u1 Z43 1)⟩,Z995,Z1810,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z391,Z4086,Z391,Z391⟩,Z1182,(R u36 Z2029 36),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u79 Z555 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3385⟩,⟨(R u79 Z812 79),(R u79 Z1587 79),Z2548,Z3745⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4023,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1046 21),(R u37 Z1878 37),Z2806⟩,⟨⟨(R u65 Z434 65),Z4118,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1219,(R u121 Z2093 121),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u85 Z1478 85),Z2385,Z3471⟩,⟨Z898,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z3817⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4043,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1102 u150 150),(R u37 Z1910 37),Z2852⟩,⟨⟨Z491,Z4140,Z491,Z491⟩,Z1256,(R (R Z2164 u110 110) u122 122),(R (R u126 (R (R Z3210 u110 110) u122 122) 126) u128 128)⟩,⟨Z718,Z1529,(R u79 Z2417 79),Z3521⟩,⟨(R Z932 u81 81),(R u101 (R u65 Z1692 65) 101),Z2643,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3948 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,Z1765,(R u120 Z2680 120)⟩,⟨⟨Z332,Z4070,Z332,Z332⟩,(R Z1154 u151 151),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R Z1337 u92 92) u122 122),Z2252,Z3321⟩,⟨Z797,Z1560,(R (R Z2482 u110 110) u128 128),Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3997,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1015 u28 28) u148 148),(R u36 Z1819 36),(R (R Z2774 u56 56) u62 62)⟩,⟨⟨Z401,Z4090,Z401,Z401⟩,Z1193,(R u120 Z2047 120),(R u121 Z3029 121)⟩,⟨(R u76 Z592 76),(R Z1391 u92 92),(R u37 Z2290 37),Z3422⟩,⟨(R u76 Z816 76),Z1592,(R (R Z2563 u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),(R Z2827 u56 56)⟩,⟨⟨(R u65 Z447 65),Z4124,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1223 120),(R u121 Z2106 121),(R u57 Z3124 57)⟩,⟨(R u79 Z647 79),(R u85 Z1488 85),Z2394,Z3489⟩,⟨Z904,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2610,Z3823⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4049,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u120 Z2889 120)⟩,⟨⟨(R u76 Z497 76),Z4145,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u121 Z1274 121),(R (R Z2169 u110 110) u122 122),Z3231⟩,⟨(R Z723 u110 110),(R u126 Z1536 126),(R u79 Z2424 79),Z3545⟩,⟨Z941,Z1712,Z2647,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3953 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,(R u36 Z1773 36),Z2688⟩,⟨⟨(R u79 Z344 79),Z4074,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1159 85),Z2009,(R u121 Z2937 121)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1341,(R u76 Z2259 76),Z3326⟩,⟨(R u79 (R u76 Z804 76) 79),(R Z1574 u15 15),(R Z2486 u128 128),Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1031,(R u36 Z1831 36),(R u120 Z2791 120)⟩,⟨⟨Z406,Z4097,Z406,Z406⟩,(R Z1205 u56 56),(R u120 Z2057 120),(R u121 Z3039 121)⟩,⟨(R u76 Z604 76),(R u21 Z1452 21),(R u101 Z2322 101),Z3428⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1598 79),Z2579,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1894 101),(R u120 Z2838 120)⟩,⟨⟨Z459,Z4128,Z459,Z459⟩,(R u120 Z1228 120),Z2122,(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u79 Z656 79),Z1500,(R Z2408 u15 15),Z3498⟩,⟨Z922,(R Z1656 u128 128),(R (R Z2618 u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4054,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1111 85),Z1958,(R u120 Z2901 120)⟩,⟨⟨(R u76 Z501 76),Z4153,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z761 79),Z1540,(R u79 Z2428 79),Z3560⟩,⟨Z945,(R u36 Z1727 36),(R u36 Z2655 36),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3960 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z988 u81 81),Z1785,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z375 u136 136),Z4082,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1169 85),Z2020,(R u121 Z2941 121)⟩,⟨(R u76 Z548 76),Z1358,(R u76 Z2268 76),Z3352⟩,⟨(R u79 (R u76 Z808 76) 79),Z1583,Z2511,Z3690⟩⟩,⟨⟨⟨Z87,Z4018,Z87,Z87⟩,(R Z1039 u92 92),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2795 120)⟩,⟨⟨(R u1 Z417 1),Z4114,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1215 120),(R u57 Z2070 57),(R (R Z3099 u122 122) u128 128)⟩,⟨(R (R u76 Z614 76) u92 92),(R u21 Z1461 21),(R (R Z2353 u14 14) u62 62),Z3447⟩,⟨Z883,Z1608,(R Z2588 u122 122),Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),Z1905,(R u120 Z2842 120)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4134,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R u57 Z1242 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R u126 (R (R Z3205 u110 110) u122 122) 126) u128 128)⟩,⟨Z700,(R (R Z1524 u14 14) u62 62),Z2413,Z3505⟩,⟨Z926,(R u37 (R u1 Z1666 1) 37),Z2630,Z3872⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,(R u21 Z1130 21),(R u37 Z1969 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z505,Z4161,Z505,Z505⟩,Z1305,Z2200,(R Z3260 u128 128)⟩,⟨(R u79 Z770 79),(R u126 Z1544 126),Z2439,Z3603⟩,⟨Z956,Z1737,Z2662,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3945 u14 14),(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,(R Z1760 u100 100),Z2675⟩,⟨⟨(R Z298 u69 69),Z4066,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨(R (R Z533 u12 12) u15 15),Z1319,Z2221,Z3318⟩,⟨(R u79 Z775 79),Z1554,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3989,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1011 u28 28) u148 148),Z1811,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z392,Z4087,Z392,Z392⟩,Z1187,(R Z2035 u56 56),(R u121 Z3026 121)⟩,⟨(R u79 Z556 79),(R Z1388 u92 92),(R u37 Z2284 37),Z3412⟩,⟨(R u79 Z813 79),Z1588,Z2551,Z3746⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4024,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1050 21),(R u37 Z1879 37),Z2823⟩,⟨⟨(R u65 Z437 65),Z4119,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1220,(R u121 Z2096 121),Z3105⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1481 85),Z2387,Z3472⟩,⟨Z899,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3820⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4044,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1103 85),(R u37 Z1913 37),Z2858⟩,⟨⟨Z492,Z4141,Z492,Z492⟩,(R u121 Z1265 121),(R (R Z2166 u110 110) u122 122),Z3211⟩,⟨(R Z719 u110 110),(R u126 Z1530 126),(R u79 Z2418 79),Z3522⟩,⟨(R Z933 u81 81),(R u101 (R u65 Z1698 65) 101),Z2644,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3950 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u36 Z1770 36),Z2682⟩,⟨⟨(R u79 Z334 79),Z4071,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z541 76),(R (R Z1338 u92 92) u122 122),(R u76 Z2253 76),Z3322⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z1562,(R Z2483 u110 110),Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3999,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1016,(R u36 Z1821 36),(R (R Z2775 u56 56) u62 62)⟩,⟨⟨Z403,Z4091,Z403,Z403⟩,Z1194,(R u120 Z2051 120),(R u121 Z3036 121)⟩,⟨(R u76 Z593 76),(R Z1392 u92 92),(R Z2299 u173 173),Z3424⟩,⟨(R u76 Z820 76),(R u79 Z1595 79),(R (R Z2565 u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1062 85),(R u101 Z1889 101),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z449 65),Z4125,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1224 120),(R u121 Z2109 121),(R Z3129 u62 62)⟩,⟨(R u79 Z648 79),(R u85 Z1490 85),Z2399,Z3491⟩,⟨Z906,(R Z1653 u92 92),Z2613,Z3824⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4050,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R u120 Z2892 120)⟩,⟨⟨(R u76 Z498 76),Z4147,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u121 Z1277 121),Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z753 79),Z1537,Z2425,Z3548⟩,⟨Z942,(R u36 Z1723 36),Z2649,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3954 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,(R u36 Z1774 36),(R u120 Z2691 120)⟩,⟨⟨(R u79 Z346 79),Z4076,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1166 85),Z2011,(R u121 Z2938 121)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1352,Z2261,Z3327⟩,⟨(R u79 Z805 79),(R Z1577 u15 15),(R (R Z2487 u110 110) u128 128),Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4011,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1036 u92 92),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z408 1),Z4098,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1206 u56 56),(R Z2059 u100 100),(R u121 Z3040 121)⟩,⟨(R u76 Z606 76),(R u21 Z1455 21),(R Z2325 u110 110),Z3430⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1599 79),Z2580,Z3769⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4035,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u101 Z1895 101),(R u120 Z2839 120)⟩,⟨⟨Z469,Z4130,Z469,Z469⟩,Z1229,Z2126,(R u121 Z3143 121)⟩,⟨(R u79 Z657 79),Z1501,Z2409,Z3500⟩,⟨Z923,(R (R Z1657 u92 92) u128 128),(R (R Z2619 u59 59) u179 179),Z3868⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4055,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1112 85),(R u37 Z1959 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z502,Z4156,Z502,Z502⟩,Z1293,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z763 79),(R u126 Z1541 126),Z2429,Z3598⟩,⟨Z946,(R u36 Z1728 36),Z2656,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3981,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,Z1791,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z377 u136 136),Z4083,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1170 85),(R u36 Z2022 36),(R u121 Z2942 121)⟩,⟨(R u79 Z550 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2270 u100 100),Z3357⟩,⟨(R u79 (R u76 Z809 76) 79),Z1584,(R u121 Z2516 121),Z3694⟩⟩,⟨⟨⟨Z88,Z4019,Z88,Z88⟩,(R Z1040 u92 92),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u126 Z2796 126)⟩,⟨⟨(R u1 Z420 1),Z4115,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1216,(R u57 Z2074 57),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨(R (R u76 Z615 76) u92 92),(R u21 Z1462 21),(R (R Z2354 u14 14) u62 62),Z3449⟩,⟨Z894,Z1609,(R Z2589 u122 122),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),(R u37 Z1906 37),Z2849⟩,⟨⟨(R u76 Z486 76),Z4135,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u57 Z1245 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R u126 (R Z3206 u122 122) 126) u128 128)⟩,⟨Z702,(R (R Z1525 u14 14) u62 62),Z2414,Z3506⟩,⟨Z927,(R u37 (R u1 Z1672 1) 37),Z2639,(R Z3896 u14 14)⟩⟩,⟨⟨⟨Z288,Z4059,Z288,Z288⟩,(R u21 Z1131 21),(R u37 Z1970 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z510,Z4166,Z510,Z510⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2217,(R Z3261 u128 128)⟩,⟨(R u79 Z771 79),(R u126 Z1545 126),Z2444,Z3604⟩,⟨Z957,Z1755,(R u36 Z2663 36),Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
