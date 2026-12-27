import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550824091) (lf 53332690001999) (lf 11274616867)) (node (lf 14698111123) (lf 55530505183301) (lf 136904835916005) (lf 116561118134336)) (node (lf 6715398561535624495238) (lf 1053962173398220994) (lf 1728691) (lf 136354877866086)) (node (lf 8781505959783715618958) (lf 6107619411) (lf 3195179) (lf 8781505959783715618958))) (node (node (lf 1368199) (lf 139101174472877) (lf 53332690051105) (lf 1925283)) (node (lf 6510092321) (lf 1026937276964839618) (lf 876643) (lf 15033983072)) (node (lf 483373) (lf 8707854109071898083468) (lf 1007675) (lf 483373)) (node (lf 106114751783057) (lf 52232641372183) (lf 3227973) (lf 106114751783057))) (node (node (lf 11543904397) (lf 12953575599) (lf 106993846205060452603936802) (lf 136350717116456)) (node (lf 55528894308389) (lf 118210990497927) (lf 909415) (lf 126457259802696)) (node (lf 4094042157) (lf 16040714439) (lf 141304224751809) (lf 4094042157)) (node (lf 12550856883) (lf 8255152219) (lf 3277139) (lf 12550856883))) (node (node (lf 369322658980085779) (lf 106115624304816) (lf 1892455) (lf 105565330604086)) (node (lf 30239724216359) (lf 1044949476249747652) (lf 1007715) (lf 14362173526)) (node (lf 4228259887) (lf 5436416017) (lf 3211543) (lf 4228259887)) (node (lf 30239925518358) (lf 6510321749) (lf 3219847) (lf 30239925518358)))) (node (node (node (lf 1204359) (lf 4362575931) (lf 6376054863) (lf 12215148598)) (node (lf 6241624091) (lf 55530236715013) (lf 136904835915945) (lf 126456722931776)) (node (lf 26940786663461) (lf 7315529805) (lf 16712130743) (lf 2064491)) (node (lf 4362477615) (lf 14698586323) (lf 3326251) (lf 4362477615))) (node (node (lf 13356032135) (lf 35738356244535) (lf 53332622934048) (lf 100066832859176)) (node (lf 303139) (lf 43435608825863) (lf 1925347) (lf 15436636262)) (node (lf 1433773) (lf 7449747535) (lf 1153060609606910140) (lf 1433773)) (node (lf 864788446912544936) (lf 51682885550102) (lf 3227975) (lf 864788446912544936))) (node (node (lf 13892722831) (lf 1581121) (lf 59930162274341) (lf 12080144436)) (node (lf 55528357404677) (lf 127008023044231) (lf 909359) (lf 16913072200)) (node (lf 7315234853) (lf 16040714383) (lf 141304157438144) (lf 7315234853)) (node (lf 33538661834789) (lf 4501428942933745877018) (lf 3342687) (lf 33538661834789))) (node (node (lf 14161240211) (lf 140750441906352) (lf 60480052543526) (lf 116560447045686)) (node (lf 56627600613383) (lf 876623) (lf 811059) (lf 125359358771296)) (node (lf 7449468967) (lf 114912858284177) (lf 3211553) (lf 7449468967)) (node (lf 135252682399922) (lf 123709890978005) (lf 100065222246416) (lf 135252682399922)))) (node (node (node (lf 1597587) (lf 4362575917) (lf 123710025162959) (lf 1597603)) (node (lf 50581561622540) (lf 97926681079912863791333380) (lf 128108474212521) (lf 16913006656)) (node (lf 3221561380) (lf 3984911095072614285324) (lf 2039929) (lf 3221561380)) (node (lf 35737416605713) (lf 1744981) (lf 3309875) (lf 35737416605713))) (node (node (lf 1646727) (lf 4362592303) (lf 1153045214564942032) (lf 109962437656616)) (node (lf 1351843) (lf 56630687948871) (lf 7315693613) (lf 16643981379)) (node (lf 1433763) (lf 7449862223) (lf 8255299679) (lf 1433763)) (node (lf 3691421747) (lf 122060220809414) (lf 3195211) (lf 3691421747))) (node (node (lf 927837190414786694) (lf 292768064666468384) (lf 130307497681061) (lf 117659824472116)) (node (lf 88255274414894044026257412) (lf 44535120453701) (lf 131407344681134) (lf 126458065109076)) (node (lf 12685025453) (lf 44535523123217) (lf 3195139) (lf 12685025453)) (node (lf 32988906012708) (lf 14698569883) (lf 3309923) (lf 32988906012708))) (node (node (lf 14228553874) (lf 680003) (lf 131407277777095) (lf 126456051843126)) (node (lf 88859811084653856798556166) (lf 1679555) (lf 2023651) (lf 136354475212896)) (node (lf 11879702695) (lf 123709085556881) (lf 3326245) (lf 11879702695)) (node (lf 1531963) (lf 139103322218709) (lf 116557896908816) (lf 1531963)))) (node (node (node (lf 1105927) (lf 139101174472891) (lf 14967038159) (lf 15033720928)) (node (lf 14899724430) (lf 125908377215173) (lf 1117020815994978472) (lf 14228676692)) (node (lf 15637749927) (lf 14832738501) (lf 16712122600) (lf 15637749927)) (node (lf 3288670225) (lf 6174711876) (lf 3309887) (lf 3288670225))) (node (node (lf 1646761) (lf 106115691405495) (lf 140752589668560) (lf 125355600674856)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 139104127590573) (lf 116561655005256)) (node (lf 1925307) (lf 14966989007) (lf 8188182590) (lf 1925307)) (node (lf 3691405331) (lf 1108007568553951430) (lf 3342667) (lf 3691405331))) (node (node (lf 1204243) (lf 35738154827808) (lf 1062977070778040484) (lf 12080472116)) (node (lf 125906229502117) (lf 5369307204) (lf 7382859856) (lf 16913170516)) (node (lf 12684992653) (lf 44535388905489) (lf 3293443) (lf 12684992653)) (node (lf 30239992635415) (lf 53332555817045) (lf 3342701) (lf 30239992635415))) (node (node (lf 1252047976952643590) (lf 1728707) (lf 8781695141208057757862) (lf 16912924726)) (node (lf 127005875314855) (lf 1794255) (lf 2056403) (lf 136354743648356)) (node (lf 11745419407) (lf 1728595) (lf 3260711) (lf 11745419407)) (node (lf 8254906427) (lf 1135030266232520908) (lf 126453501706256) (lf 8254906427))))) (node (node (node (node (lf 155653) (lf 9224227824150620029082) (lf 6510338135) (lf 11275624488)) (node (lf 14698373275) (lf 42336097181701) (lf 128108608659657) (lf 117660629778496)) (node (lf 8486322024707362447522) (lf 1679437) (lf 1126035161941164210) (lf 16913317990)) (node (lf 1450033) (lf 5839151123) (lf 3244331) (lf 1450033))) (node (node (lf 1630343) (lf 139100905971885) (lf 53332689952801) (lf 16644333688)) (node (lf 53330676293649) (lf 1630279) (lf 1007723) (lf 15301640259)) (node (lf 483375) (lf 1695823) (lf 16980599003) (lf 483375)) (node (lf 106114751766697) (lf 51682885648454) (lf 3293509) (lf 106114751766697))) (node (node (lf 13691617421) (lf 12819325111) (lf 15504023779) (lf 16912810024)) (node (lf 55528088969221) (lf 127007083520135) (lf 7449927759) (lf 13422649416)) (node (lf 3288702989) (lf 13893165199) (lf 141304224555201) (lf 3288702989)) (node (lf 12282388627) (lf 6376087635) (lf 3277149) (lf 12282388627))) (node (node (lf 1269907) (lf 140750441922748) (lf 56631493189671) (lf 12214362166)) (node (lf 56628003282983) (lf 647245) (lf 1007699) (lf 15772336214)) (node (lf 7449485359) (lf 6510223377) (lf 3277079) (lf 7449485359)) (node (lf 34088551759894) (lf 6510321741) (lf 10939924496) (lf 34088551759894)))) (node (node (node (lf 1335431) (lf 4094124085) (lf 12913153249393756520526) (lf 12886237248)) (node (lf 4093911053) (lf 55531042086981) (lf 128108608430249) (lf 12885778496)) (node (lf 26391030841380) (lf 6241755205) (lf 16577781975) (lf 2064619)) (node (lf 35737416605737) (lf 14295916691) (lf 3178801) (lf 35737416605737))) (node (node (lf 1187975) (lf 4362592315) (lf 53332622835744) (lf 105564391079976)) (node (lf 319523) (lf 56630687899719) (lf 2056427) (lf 1925187)) (node (lf 1417379) (lf 6375989319) (lf 1153060609606779068) (lf 1417379)) (node (lf 797232803100295312) (lf 122609976631495) (lf 3293511) (lf 797232803100295312))) (node (node (lf 113811198713999) (lf 35738356260913) (lf 59380406698052) (lf 13087703092)) (node (lf 55528894275589) (lf 7896134315035445444742) (lf 7449927759) (lf 117661971955796)) (node (lf 7315365933) (lf 1712209) (lf 141303889002688) (lf 7315365933)) (node (lf 32988906012708) (lf 14967087323) (lf 3162467) (lf 32988906012708))) (node (node (lf 1482899) (lf 1597507) (lf 56631426072614) (lf 117659958689846)) (node (lf 56628540203047) (lf 876635) (lf 679987) (lf 126458870415456)) (node (lf 4228243471) (lf 123709085573265) (lf 3178789) (lf 4228243471)) (node (lf 135252212596902) (lf 139103322218715) (lf 105562780467216) (lf 135252212596902)))) (node (node (node (lf 106663500726406) (lf 4094074925) (lf 15101321431) (lf 13423108168)) (node (lf 12751945870) (lf 97926681115943859833552900) (lf 136904835670185) (lf 13422362691)) (node (lf 97318121824421) (lf 14027432133) (lf 140754200477928) (lf 97318121824421)) (node (lf 4362477613) (lf 50583239802948) (lf 3277117) (lf 4362477613))) (node (node (lf 1384593) (lf 4228341815) (lf 123709958095056) (lf 116559507521576)) (node (lf 1368227) (lf 56630687883271) (lf 7315497005) (lf 16644595832)) (node (lf 1532079) (lf 7449731087) (lf 8255168575) (lf 1532079)) (node (lf 3959857203) (lf 135254830145746) (lf 3244363) (lf 3959857203))) (node (node (lf 1187857) (lf 35738289143856) (lf 130307766132933) (lf 123157382692916)) (node (lf 99517413531813) (lf 43985364631620) (lf 7449976913) (lf 14227955796)) (node (lf 15906250925) (lf 6510223439) (lf 3227907) (lf 15906250925)) (node (lf 4026966052) (lf 16846119067) (lf 3342691) (lf 4026966052))) (node (node (lf 47832446984211) (lf 811075) (lf 128108608413863) (lf 12214689846)) (node (lf 88859811120685952352403462) (lf 1794253) (lf 2023635) (lf 16913268832)) (node (lf 12819243183) (lf 123709085524113) (lf 3162407) (lf 12819243183)) (node (lf 4228358203) (lf 139103322218701) (lf 117657408552976) (lf 4228358203)))) (node (node (node (lf 2617434119) (lf 139100906021045) (lf 1008928926708973774) (lf 15302156388)) (node (lf 122058542629006) (lf 125908377247941) (lf 1925227) (lf 14362001475)) (node (lf 15637815465) (lf 15906480325) (lf 17181909224) (lf 15637815465)) (node (lf 4362477585) (lf 120960574963908) (lf 3326271) (lf 4362477585))) (node (node (lf 109962438246534) (lf 12953575611) (lf 140752589652176) (lf 126455112319016)) (node (lf 29140078370853) (lf 118211393167559) (lf 1067481769849749676) (lf 117661166649416)) (node (lf 1053944579064430754) (lf 16040730831) (lf 8188051518) (lf 1053944579064430754)) (node (lf 92484965266054652776169490) (lf 1794139) (lf 3178833) (lf 92484965266054652776169490))) (node (node (lf 1812127763) (lf 106115691421873) (lf 1044961022799544484) (lf 15772057652)) (node (lf 810742502202319010) (lf 114912455614661) (lf 7382859824) (lf 123159664394326)) (node (lf 15906349229) (lf 6510223437) (lf 3326211) (lf 15906349229)) (node (lf 34638307581975) (lf 6510321755) (lf 3285391) (lf 34638307581975))) (node (node (lf 1269787) (lf 1859779) (lf 9076843046387410583718) (lf 12885450816)) (node (lf 127005875364007) (lf 1925327) (lf 2056371) (lf 16913301604)) (node (lf 16040452263) (lf 5839167571) (lf 3309863) (lf 16040452263)) (node (lf 8254873627) (lf 1826911) (lf 15771762704) (lf 8254873627))))) (node (node (node (node (lf 155655) (lf 1548349) (lf 6510338127) (lf 12080021539)) (node (lf 119859250946194) (lf 55531042054213) (lf 128108608659625) (lf 123158187999296)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 16712130791) (lf 16643981419)) (node (lf 35737416622121) (lf 102157552558725185994768402) (lf 3260715) (lf 35737416622121))) (node (node (lf 11208351879) (lf 864795044787683500) (lf 53332555735073) (lf 2064547)) (node (lf 1297089473536073744) (lf 47834058006599) (lf 1941739) (lf 15302418532)) (node (lf 876603) (lf 5436465223) (lf 16980598971) (lf 876603)) (node (lf 106114751766673) (lf 51682885648406) (lf 3342661) (lf 106114751766673))) (node (node (lf 9731956871) (lf 12819292335) (lf 1876069) (lf 100067638165556)) (node (lf 29140078338053) (lf 127008023109831) (lf 7449927727) (lf 15772221512)) (node (lf 7315267629) (lf 16040845519) (lf 141303956119745) (lf 7315267629)) (node (lf 6863008549520194945170) (lf 8255168603) (lf 3211615) (lf 6863008549520194945170))) (node (node (lf 1728659) (lf 1153027620231151792) (lf 61029808136231) (lf 13087719478)) (node (lf 30239321546759) (lf 745549) (lf 1007667) (lf 136353804124246)) (node (lf 4228243495) (lf 101553310987325458780586000) (lf 3326231) (lf 4228243495)) (node (lf 104465887019174) (lf 6241820749) (lf 92368640737296) (lf 104465887019174)))) (node (node (node (lf 1597575) (lf 35738221977645) (lf 123710025195735) (lf 1597475)) (node (lf 6241624097) (lf 46734412128261) (lf 136904835899593) (lf 15772155968)) (node (lf 2751774756) (lf 7315497029) (lf 16577781943) (lf 16913465464)) (node (lf 26941055115281) (lf 14698602707) (lf 3211569) (lf 26941055115281))) (node (node (lf 13490069639) (lf 35738356211759) (lf 53332488618016) (lf 11274838056)) (node (lf 417827) (lf 47833655336967) (lf 1941613) (lf 1597547)) (node (lf 1532077) (lf 7449731143) (lf 1139548160517701820) (lf 1532077)) (node (lf 864788446912544912) (lf 135804653068487) (lf 3342663) (lf 864788446912544912))) (node (node (lf 11745222791) (lf 35738356162593) (lf 59380406698020) (lf 109963242962996)) (node (lf 88253503491431971867082756) (lf 8486430125394151096454) (lf 7449927727) (lf 123159530176596)) (node (lf 7315234829) (lf 53331750412361) (lf 3162371) (lf 7315234829)) (node (lf 4026966066) (lf 14832853147) (lf 3195235) (lf 4026966066))) (node (node (lf 1745043) (lf 565315) (lf 60480052314150) (lf 123157516910646)) (node (lf 56628540137479) (lf 12175328519692063703106) (lf 67076786634802) (lf 15033262176)) (node (lf 7449600047) (lf 123709085556937) (lf 3227941) (lf 7449600047)) (node (lf 135252682399910) (lf 139103053766869) (lf 13087408144) (lf 135252682399910)))) (node (node (node (lf 4630618117) (lf 11658630518499585720364) (lf 15101321423) (lf 14228414548)) (node (lf 14899429518) (lf 117111747322053) (lf 1049465172316979368) (lf 13423370312)) (node (lf 11879653543) (lf 14832771277) (lf 140754200477928) (lf 11879653543)) (node (lf 35737416572945) (lf 6174711890) (lf 3211583) (lf 35737416572945))) (node (node (lf 1646737) (lf 4228309039) (lf 140752589668572) (lf 117659019165736)) (node (lf 1466531) (lf 98530627489893313900199942) (lf 13429720636300764741676) (lf 2064451)) (node (lf 1925295) (lf 4058707078566841466894) (lf 7449862207) (lf 1925295)) (node (lf 3557187603) (lf 135254360342726) (lf 3260747) (lf 3557187603))) (node (node (lf 14026940559) (lf 35738289143840) (lf 130307766132901) (lf 125356405981236)) (node (lf 125905692598437) (lf 4899520580) (lf 7449747505) (lf 15772319828)) (node (lf 12684992677) (lf 53331750395977) (lf 3252619) (lf 12684992677)) (node (lf 103366241173668) (lf 9224371956933029675162) (lf 3195245) (lf 103366241173668))) (node (node (lf 47832446984199) (lf 1614019) (lf 9076870068535266394310) (lf 15772074038)) (node (lf 100617059377319) (lf 1925325) (lf 2023603) (lf 126459138850916)) (node (lf 16040468655) (lf 941365585509941392) (lf 3211559) (lf 16040468655)) (node (lf 4094124083) (lf 139103053717709) (lf 123154966773776) (lf 4094124083)))) (node (node (node (lf 4764917767) (lf 106115557138605) (lf 1843297) (lf 15436374118)) (node (lf 4362346513) (lf 954875284611965122) (lf 893035) (lf 14362894422)) (node (lf 1044931881915957412) (lf 15906611405) (lf 2056315) (lf 1044931881915957412)) (node (lf 91880723694654925561987088) (lf 1761367) (lf 3350935) (lf 91880723694654925561987088))) (node (node (lf 9887797121270329483268) (lf 106115691372719) (lf 1859683) (lf 11275165736)) (node (lf 55528357437477) (lf 127007486189767) (lf 1135037413930401964) (lf 123158724870216)) (node (lf 1417261) (lf 14027448463) (lf 7382745150) (lf 1417261)) (node (lf 12282405043) (lf 6376104027) (lf 3211601) (lf 12282405043))) (node (node (lf 3422740499) (lf 141300197744829) (lf 1062975421309026468) (lf 136351522422836)) (node (lf 1026915284316102818) (lf 15638012103) (lf 7382630448) (lf 125358687682646)) (node (lf 1433647) (lf 6510223433) (lf 3350935) (lf 1433647)) (node (lf 34088551858214) (lf 6241869909) (lf 3252619) (lf 34088551858214))) (node (node (lf 1270064576834265106) (lf 1613893) (lf 9076870068535266164902) (lf 13087801408)) (node (lf 127005338427527) (lf 1794243) (lf 1859795) (lf 15435915366)) (node (lf 12819226767) (lf 6107603027) (lf 3326247) (lf 12819226767)) (node (lf 12819325083) (lf 53332690034775) (lf 136349106503696) (lf 12819325083))))) (node (node (node (node (lf 9518817198302440767492) (lf 35738222026805) (lf 6376087639) (lf 12080930868)) (node (lf 4093911067) (lf 46734143692805) (lf 136904835915977) (lf 125357211287616)) (node (lf 1384489) (lf 6241787981) (lf 16712130775) (lf 16644923512)) (node (lf 3288719401) (lf 14430150867) (lf 3309867) (lf 3288719401))) (node (node (lf 13355835527) (lf 1564735) (lf 53332622934096) (lf 98967321215016)) (node (lf 1335331) (lf 56630151028807) (lf 1958123) (lf 15435874371)) (node (lf 10994736881380318609442) (lf 6376005711) (lf 1153060609606910172) (lf 10994736881380318609442)) (node (lf 106114751733905) (lf 47834259308566) (lf 3211591) (lf 106114751733905))) (node (node (lf 11745239183) (lf 864796144299327662) (lf 55531981545509) (lf 105565196386356)) (node (lf 55528894341157) (lf 127007486173319) (lf 909391) (lf 136352864600136)) (node (lf 4094009381) (lf 14966972559) (lf 141304157634752) (lf 4094009381)) (node (lf 1482805) (lf 8255135771) (lf 3318163) (lf 1482805))) (node (node (lf 12013756563) (lf 140750441922736) (lf 60480052543558) (lf 109963377180726)) (node (lf 56628540153895) (lf 745551) (lf 811091) (lf 16913186902)) (node (lf 3154436111) (lf 123709085573321) (lf 3277083) (lf 3154436111)) (node (lf 1107989974220161190) (lf 12839366271999406669900) (lf 98965710602256) (lf 1107989974220161190)))) (node (node (node (lf 1335443) (lf 4362575925) (lf 15101321435) (lf 1335363)) (node (lf 32987496529932) (lf 55531042021381) (lf 136904835899561) (lf 136352327729216)) (node (lf 3221561382) (lf 7315628109) (lf 16577650871) (lf 3221561382)) (node (lf 3288703017) (lf 14430134419) (lf 3277107) (lf 3288703017))) (node (node (lf 1384583) (lf 4362592311) (lf 123710025212113) (lf 13087604776)) (node (lf 811043) (lf 56629748359175) (lf 7315693645) (lf 1925315)) (node (lf 1925293) (lf 5302181903) (lf 1153060608667254972) (lf 1925293)) (node (lf 1466419) (lf 1108007568553951430) (lf 3162443) (lf 1466419))) (node (node (lf 13892706439) (lf 35738221944865) (lf 55531914428452) (lf 116560312827956)) (node (lf 88255274378863047984037892) (lf 1646665) (lf 131407344877774) (lf 125358553464916)) (node (lf 11879686309) (lf 5436465225) (lf 3187075) (lf 11879686309)) (node (lf 3557179428) (lf 14967070875) (lf 3228003) (lf 3557179428))) (node (node (lf 1745077) (lf 581699) (lf 135805726957799) (lf 125356540198966)) (node (lf 88858040197222780681601030) (lf 1695949) (lf 2056439) (lf 15772418144)) (node (lf 4058562945784431820814) (lf 114912724066449) (lf 3309861) (lf 4058562945784431820814)) (node (lf 1107989974220161190) (lf 123709890928845) (lf 109960827043856) (lf 1107989974220161190)))) (node (node (node (lf 4630814725) (lf 106115557187765) (lf 14967070935) (lf 14362632278)) (node (lf 14899724442) (lf 125907840344261) (lf 1117020816129196200) (lf 14227767363)) (node (lf 128104984289447) (lf 15906513101) (lf 17181909238) (lf 128104984289447)) (node (lf 4362477609) (lf 5704925252) (lf 3277119) (lf 4362477609))) (node (node (lf 13490266257) (lf 11732417495893935570990) (lf 1153045214564942032) (lf 123156577386536)) (node (lf 1859747) (lf 98531217785703672605851654) (lf 139104127590605) (lf 2064579)) (node (lf 1532067) (lf 14027448519) (lf 8188182622) (lf 1532067)) (node (lf 3959873587) (lf 135254830145734) (lf 3293515) (lf 3959873587))) (node (node (lf 936845489248256140) (lf 35738289045536) (lf 1062977070778040516) (lf 126455917625396)) (node (lf 125906229469349) (lf 5369307206) (lf 7315529777) (lf 136353669906516)) (node (lf 15906218149) (lf 5436448841) (lf 3260675) (lf 15906218149)) (node (lf 1499191) (lf 1810525) (lf 3309933) (lf 1499191))) (node (node (lf 1252030384766599174) (lf 1630403) (lf 9076870068535266394278) (lf 136351656640566)) (node (lf 100616656707719) (lf 1695939) (lf 2056419) (lf 15772450916)) (node (lf 12819226791) (lf 1008921229322190992) (lf 3227943) (lf 12819226791)) (node (lf 4228341811) (lf 1008927827197329612) (lf 125353990062096) (lf 4228341811)))) (node (node (node (lf 4765048839) (lf 139101174472885) (lf 53332690051153) (lf 1335403)) (node (lf 6509830161) (lf 1026932878649893058) (lf 909419) (lf 15033172035)) (node (lf 385069) (lf 15906480269) (lf 1007707) (lf 385069)) (node (lf 106114751783081) (lf 52232641470487) (lf 3178821) (lf 106114751783081))) (node (node (lf 112711552868493) (lf 12953575607) (lf 6913040483) (lf 15771959336)) (node (lf 29139809902597) (lf 127008023060679) (lf 1957999) (lf 125357748158536)) (node (lf 3288703013) (lf 14966972615) (lf 141304224751841) (lf 3288703013)) (node (lf 12550840499) (lf 6241869907) (lf 3293521) (lf 12550840499))) (node (node (lf 5570224147) (lf 141300197744817) (lf 1062977070777794724) (lf 16912908340)) (node (lf 1368103) (lf 15638077641) (lf 7248412720) (lf 126458199326806)) (node (lf 3288719399) (lf 53331750363153) (lf 3178765) (lf 3288719399)) (node (lf 34088551858198) (lf 53332555767885) (lf 3187075) (lf 34088551858198))) (node (node (lf 12550627475) (lf 46734412161093) (lf 9076870067985174806694) (lf 109964048269376)) (node (lf 127005875298439) (lf 1925339) (lf 1859763) (lf 15772467302)) (node (lf 16040583343) (lf 5704933395) (lf 3162411) (lf 16040583343)) (node (lf 16845889723) (lf 6510338139) (lf 16912613392) (lf 16845889723))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe8a387c2ab0745 0x7b2200c2b10802 0x7a20f2c1e509ea 0xdec1d241ed837a) (w 0x1c4e271853a8e23 0x1c5623584e903c1 0x49c11a80e103b9 0x15542b58583019e)) (q (w 0x1c2a685530a9e 0x13d427f84768e2f 0x1c6e26085388e33 0xc0238ec4e503bd) (w 0xe9238fc415081e 0x6c40ef472189d6 0x1c961bd83948e47 0xec61d884f3076d))) (q (q (w 0x2121dbc4110576 0x15e2393c1c30382 0x14fc34245798bb6 0x151434847298a82) (w 0x149a395c7290de6 0x90409d472d89de 0x10fc233472f8476 0x1cce249851a8e63)) (q (w 0x16c239ac37b0745 0x139c22747378bc2 0x1cee15f847a8e73 0x7ee1e381fb00f9) (w 0xed21e3c50f03d1 0x104c1d9473d857e 0x1d0627185368e7f 0xa541cd47438746)))) (q (q (q (w 0x1d161bd8396852b 0x14ea3a3c2c10761 0x158403b4749845e 0x1d360d1813a8e97) (w 0x7723a7c1b1039d 0x95a0b3c16b02ce 0x139429b416b845e 0x1d4e03786268ea3)) (q (w 0x1bc32647558c66 0x142428c47578d72 0x1b64037865e8eb3 0x1d7626084dc8eb7) (w 0xbb42c385c70b6d 0x141c28b475f824e 0x1d8e28485168ec3 0xcbe19783330e85))) (q (q (w 0x10aa199c4930a31 0x87c29547438806 0x49c2ae85888ecb 0x1d9e38983a28b13) (w 0x8fc3b4c0f703c9 0x1db6274844e8ed7 0x14f23b7c5250275 0x15742b247718982)) (q (w 0x1dce0a7813a8acb 0x1ace31186b30025 0x4a3bac2c10769 0x14041da47778386) (w 0x1dee256852e8ef3 0x14ea3bec4130761 0x14040f5477f8a3e 0x139429d478189e6))))) (q (q (q (q (w 0x1e1629183d48f07 0xe5a3c3c0630125 0x161c093478989d6 0xb0c3bb81ea8b0f) (w 0x7aa161c0f90a1a 0x2d430487778a1e 0x3040e9478b8166 0x1e3e11782548f1b)) (q (w 0x7723c8c1b10399 0x1e560d88793845e 0x116a3cbc0c10395 0x100c1d147998532) (w 0x1e7627581cc8f37 0x1e7e23985050a31 0x1d223d0c27d05a5 0x1e963c987a389ca))) (q (q (w 0x83c12c47a78806 0x160c2ee85528f53 0x55c25e47ab800e 0x4ea25ec45708b6) (w 0x43210dc21b0446 0x6c40e547ad802e 0x1ec62ee85b28f5f 0x115a3d9c3e10859)) (q (w 0x12dc22c47b5896e 0x1ee60d881dc8f6f 0x113a3ddc0a104ad 0x15742ad47bd8182) (w 0xe4c273844a8ab7 0x89c28e853a8abb 0x1f06060810a8f7f 0x140a3e1c1c10275)))) (q (q (q (w 0xf841ca47c58a46 0x144e28285128f8f 0x1f2634382850cfd 0xe4a3e5c3630855) (w 0x154c00347cd850a 0x13ac1ca45538aaa 0xa1416a4555839e 0x193414286548f9f)) (q (w 0x19bc14286668fa3 0x3ec3e181e88fa7 0x6f40ea47c38166 0x1f5e1ae82d68fab) (w 0xb4a3d5c7ab024d 0x160c09347d986ba 0x16ce2d982ec8b07 0x10b23edc2170275))) (q (q (w 0xa1416947dd86ba 0x1f861f083988fbf 0x7123f1c1970f81 0xf84213406780ce) (w 0xd741b185ee838b 0x1f9e25c84588fcb 0x10a23f4c20f0f19 0xf7c1c947eb87c2)) (q (w 0x153c2a680068fdb 0x153e1f087248a9b 0x1ea23f7c4030851 0x18c04247f1832e) (w 0x1fd61fd83b28fe7 0x18d23fbc1af03d1 0x18c04a47f98806 0x1ff61c383b28ff7)))))) (q (q (q (q (q (w 0x171617687370b89 0x96239bc17900a1 0x8743ed47ff832a 0x200626485368fb7) (w 0x10ca401c4130865 0x13a42264805866e 0x119a404c1cf100f 0x1f6a405c3a709ce)) (q (w 0x203613382630342 0x1156294845503a9 0x146c28b84ef09ea 0x13ec0a781d4901f) (w 0x14da408c1530a52 0x110c23d48138982 0xeba40ac5050902 0xed240bc38d081a))) (q (q (w 0x1c2c3ed4819871e 0x9f422e481b843e 0x207e1b085e6903b 0x11b2410c7c9072d) (w 0x3740ea48238982 0x7aa412c12d037e 0xd0426848278052 0x20ae273846a9053)) (q (w 0x1462416c44308ed 0x5dc082482f890e 0x14043c081e91063 0x7a441388309067) (w 0x119a418c3b503d6 0x130426d48358982 0x20e62708466906f 0xfcc41dc36d0875)))) (q (q (q (w 0x20fe2568528907b 0x1c7e325865b0e3d 0x20c2420c4130871 0x11cc0f548318f16) (w 0x37c0f54843876a 0x211e2408518908b 0xd8416c48498a0a 0x21360b882669097)) (q (w 0x213e10e87db0e5e 0x98c13481a50e5d 0x684023818090a3 0x8743ed884f0e5e) (w 0x3ec0f3418190a2 0x213e15583a8843b 0x1b42429c2390275 0xaac1d348558982))) (q (q (w 0x1dce0b9877290af 0x11fa42cc02308f5 0x5d4133485b8a16 0x217e18b843a90bb) (w 0xec22adc55b000d 0x54c22e4861881a 0x8f442681e690c7 0x219607f81ea909b)) (q (w 0x7aa433c0470131 0x21a60de81ed02ee 0x11a2435c3610eb9 0x143410e486d887e) (w 0x21be28681ec843b 0x792438c19704a1 0x21d606f8873844e 0xaac34448778a7a))))) (q (q (q (q (w 0x7940bc809890f3 0x5c40f2487b848a 0xaac21f846a82e3 0x21fe155846c90fb) (w 0x6642ff48818982 0x22160cc85f09107 0x1e2a443c72f04cd 0x86409d488983ae)) (q (w 0x5c4133488b8442 0x8fc0f24171847a 0xbb43d885a0911b 0x13dc22e47b18522) (w 0x1bea448c527111f 0x1cda449c6c9050a 0x2cc0814737804a 0x133e25384ce8207))) (q (q (w 0xb2a166c2770599 0x9d415042cb84ee 0xa7613a829c8543 0x40214fc275053d) (w 0x2cc08241018166 0x134625384d0820b 0x37225dc4a50975 0x2c406d40dd8162)) (q (w 0x225628481ec81b7 0x1462033c20100cd 0x2c43b942018a0e 0x20a625388288ee7) (w 0x3ba25ac49d0969 0x2ac07940ef8156 0x3c605580f081e7 0xe120ddc0ad0375)))) (q (q (q (w 0x9b4149438584e2 0xa4613682908527 0xae215ac26f0569 0x9bc15b42b984de) (w 0x33605480cc856f 0x33a220c4a10881 0x2a406840cf8152 0x225e28481e881a3)) (q (w 0x2042417c505105d 0x14343e148118446 0x209609b88248f87 0xb0a419c4f31065) (w 0x102419742c384ee 0x20c60eb8830865f 0x1a38bc0a90e2d 0x154400345598ab2))) (q (q (w 0x1e2ab80068aa3 0x49a2abc57f024d 0x1614093457f8b02 0x16062c781ba824f) (w 0xbb20ddc5910375 0x16c417645858b5e 0x16462da82ec8b1f 0xbb22d7c5b705d9)) (q (w 0x17041c242ed8b72 0x16c62e78440870b 0x11022dac5d30881 0x174422045b78b9a) (w 0x11062e584408b73 0x155a2b9c5df0ae5 0x177c2c245578bbe 0x11062ef84408b0b))))))) (q (q (q (q (q (q (w 0x15422e0c5e10ba9 0x17842bf45518bc2 0x163e2f0858e8aff 0x15b22dbc5e10b6d) (w 0x17742bb456d8bba 0x16862ee85a08aef 0x16c22d4c5dd0b51 0x176c00345b18bba)) (q (w 0x49e2ed8126800f 0x168a2c8c5db0b21 0x171c2d545a38b8e 0x16fe2e385be8b57) (w 0x16ba2acc5c70ab1 0x16742cd45af8b8e 0x15c62ce85708b37 0x4a2bec59d0af9))) (q (q (w 0xbdc009459d8d5e 0x9e613c801285ef 0x4a13ac2750025 0x1ab400945c78c1a) (w 0x9ae13580128b97 0x4a13bc2770025 0xbc4009427b84f6 0xbf617e801285e3)) (q (w 0x4a2e6c62f0025 0x1a5400945cf8d4a 0x174e34c80128ba3 0x4a2eac67d0025) (w 0x1a7400945db8d6e 0x177e33280128bbb 0x4a2f0c6a90025 0x192c009460d8d42)))) (q (q (q (w 0x4e2f680128c5f 0xc02008c0110601 0x3418045ed8c22 0xc0631085ec801b) (w 0x19a2cec6210b39 0x29c2e34067816a 0x171e30f85ca814f 0x9ea135c60f04d5)) (q (w 0x2bc2da427b816e 0x16e605785b88b6b 0x16da220c0af0881 0x2bc2d845b7815e) (w 0x16c630185cc815f 0x17422e5c61b0b9d 0x18542e945cd8c26 0x174630585d48b9f))) (q (q (w 0x17722e9c6250bb5 0x18242ef45d58c2e 0x177630e85e08bb7 0x18ba2efc6190c19) (w 0x178c00945e18c0e 0x178e3e181e48027 0x20222f6c50f1061 0x1db40e5460d8182)) (q (w 0x6cc3d546118182 0x73405f862f836a 0x44359464b83a6 0x72a332c707001a) (w 0x143423d467d900e 0x21dc436469581f2 0x56c29546998982 0x1b42d8469d8976))))) (q (q (q (q (w 0x193415586568d43 0x1aa626086568d4b 0x149a356c19b04ad 0xd8426f46af8d3a) (w 0x1db607c84768d6f 0x98c0d081a510a5 0x8f413347c384d2 0x1f0c44581a1100f)) (q (w 0x11fc25f85388f87 0x4ea404c4f70a3a 0x98c4088173104a 0xd7416c482584d2) (w 0x1e263c481cc9063 0x14bc29581530edd 0x38c07487aa8edf 0x209610f88248f57))) (q (q (w 0x13ec0ea815701b9 0x152a429c52f0a56 0x68409d48998492 0x39c234489b834a) (w 0x1dfa44ec43f0982 0xd6c176489f87fe 0x13ec29648a186a6 0x229625784d89147)) (q (w 0x21b2453c4f90769 0x65c12c48a981ce 0x127424f84da9157 0x1c1c44d85fc915b) (w 0x175c25a47078c46 0x6e40ef45d78b5e 0x6f411f81e8915f 0x10a2459c50f1163)))) (q (q (q (w 0x22de1ec88b587fe 0x22e622380f30215 0x228445ac3db1169 0x3760a780dc9177) (w 0xecc28e83fb0a75 0x22fe073846a917b 0xfd414a48c1887e 0x106420b86649187)) (q (w 0x20d621f8834918b 0x231e00680110ba1 0x782464c4e503b9 0xf5c1ca48cb81ca) (w 0x233e2908236919b 0x8fc130459b8b36 0xf841ad842c91a3 0x235626084d891a7))) (q (q (w 0xec246bc22704c9 0x58c29c48d98832 0x9b41c948db82c2 0x58c29e48dd84e2) (w 0x127c29c48df82c2 0x232446d48e18946 0x16ea464c16102be 0x128422648e38b0a)) (q (w 0x239e274846a91cb 0x2ae05580a90219 0x21b2474c01d08d5 0x1132475c16302be) (w 0xcc423348ed887e 0x6c47448ef8656 0x23c61a685b291d3 0xb5a479c21f0fa9)))))) (q (q (q (q (q (w 0x76c44f48f58572 0x128c24f853691ef 0x23ee290853a91f3 0xafc23a48fd8456) (w 0x240621f88e891ff 0x14da481c4ad0a4d 0x2416202842b0652 0x172a472c49d11c9)) (q (w 0x7b2483c011001a 0x189440d49098a1e 0x3fc0f7481b843e 0x2436113853a9217) (w 0x231a487c3fb0761 0x14041d948c78d1a 0xc14184855c9223 0x2456151890e9227))) (q (q (w 0x9da48bc5210a71 0x62c2c349198022 0x342ea491b830a 0xeca48ec6e30022) (w 0x143c3ba491f8a1e 0x2486121813a8eeb 0x77a491c8c50761 0x39c08647a38f46)) (q (w 0x249e0a2844c924b 0x16ba494c2a30761 0x16ca495c40507fe 0x231a496c40507fe) (w 0x1f6a497c4170832 0x21440c0880d02fe 0x2d405881d48303 0xaec16089188fb7)))) (q (q (q (w 0x246615f83b0901b 0x9dc05a87c50601 0x8bc3d1493184f6 0x11d40bd81008f47) (w 0xa84170493388f6 0x75c3c588328543 0x20fe102883e926b 0x1134436810909b5)) (q (w 0x24e61c78278926f 0x24da49dc04700ad 0x95a49bc43f0982 0x237434b48eb91d6) (w 0x24fe18d829e927b 0xad2477c8ef0855 0x3ac0ee4941803e 0x7824a2c22d1287))) (q (q (w 0xc94233494781da 0x23be47789498652 0x3ba4a5c2a305a5 0x524066494d855e) (w 0x11c41a082cc819b 0x1c2b1807688e3 0x10e0218056929f 0x10e24a8c0a10fd5)) (q (w 0x255620a895386ce 0x25c04a817d00a1 0x255e29f851682fb 0x256603580310b61) (w 0xea4adc50912ad 0x6aa4aec0710012 0x257e134852f02a6 0xb32432c50d10c9))))) (q (q (q (q (w 0x8442c49618046 0x258e256844a90b3 0x145a4b2c35d0855 0x1e041da49678a82) (w 0x25ae018827892d3 0x10b24b6c48d0a31 0xcfc166496f86c6 0xe3c4b8c3b50766)) (q (w 0x119a4bac50712e7 0xa424bbc4c3054e 0x4122a6c54d0b3e 0x14b24bcc1790a1a) (w 0x54c296497b8972 0x1324290875e92fb 0xe8c29e853b065a 0x6960d2826092ff))) (q (q (w 0x11da4c0c82b0e1d 0x115a4c1c4750f3e 0xed24c2c4810886 0xd7426f4987870e) (w 0x120422189829313 0x120428a498b8a0a 0x131c29b45158a0a 0xa941978334931b)) (q (w 0x15b42d9432f898e 0x263e1c3839a866b 0x9824c8c285089d 0x21404d49939136) (w 0x265614c839a8137 0xe524cbc2850731 0x1ad24ccc3bd0786 0x8bc0ef499b8a86)))) (q (q (q (w 0x9b413782d4933b 0x26861cb8696933f 0x268e1368271072d 0x9bc3ec49a58d2e) (w 0xf8449e49a784da 0x2843c7493d8d2e 0x1e6a4d4c20f0f1f 0x10ca4d5c27104de)) (q (w 0x104440249ad8696 0x26be008826a900b 0x2624d8c3f10d69 0xed219ec439067a) (w 0x55c06d49b38a16 0x1cf6285873c82af 0x9cc138851d09d9 0x26de1b58438936b))) (q (q (w 0xcfe1d9833f0769 0x95a4dcc4870a25 0x89c13349bb832a 0x26fe0d884ec937b) (w 0x1ff24e0c3e10f99 0xd1426849c38a0e 0x271623d847501fa 0x1c924e3c5050a2d)) (q (w 0x39c3d349c987ae 0x272e10781cc8f4f 0x2124e6c3871185 0x23721e9c52507a6) (w 0x9c44df48dd87c2 0x27412b49bf84e6 0x10d24e8c19b139f 0x13e41d949d38a86)))))))) (q (q (q (q (q (q (q (w 0x217c29749d589de 0x2766107879093af 0x1d1a4edc09d04a9 0x344d749dd8826) (w 0x110c22d49af8d56 0x2786206878493bf 0x26823b2c5430ec9 0x2686136827100de)) (q (w 0x7324f1c22f04a5 0x6c435a852b040a 0x272c33d49e58a3a 0x26fe4f289be8cf7) (w 0x6c44df899b0cf5 0x26c433189a10c92 0x13e4293467b934a 0x266e18983170736))) (q (q (w 0x13724d0c1b11339 0x26c60cd89a586c2 0x1f9a4dfc4890a31 0x65c26e47e7829e) (w 0x279e113809693cb 0x11ea4f4c38f0e79 0xafc28389330042 0x8bc3dd49eb890e)) (q (w 0x1b401882f68f77 0x1a7c30789a70d26 0x2843d449ed8cf6 0xfb44f689ae93df) (w 0x26ac34f49af87ea 0x28412a49ed8cf6 0x26be4d786b493e3 0xf5c4d783930d2d)))) (q (q (q (w 0x112a4d7c26d04e2 0x27ce256827304da 0x198c4fac2050f21 0x6c44da89af0a5a) (w 0x198e4f986630d6a 0x237633d88dd0d3d 0x198c324806f1279 0x198e33d869f0d46)) (q (w 0x263a351c8dd0d2d 0x1a4c35188dd8532 0x198c33d869f134e 0x198e4d789ed0d36) (w 0x19ee1c684170765 0x17b2351c22703dd 0x17b60e1838f0e7a 0x7aa49ec38d0765))) (q (q (w 0x267c34949a78386 0x116c0ab8456933f 0xc44cf415789fa 0xe5c34b806d04d6) (w 0x137a4cfc26d04e2 0x10da4d7c52d095a 0x143c0f749b58696 0x27ce48681e493db)) (q (w 0x7aa4fbc3f10735 0x8c4b449f981f2 0x1ff24b4c50f0042 0x14244b649fb8a1e) (w 0x27fe1eb852c93fb 0x78203fc07f0405 0x442e742038e42 0x173a500c6d5001a))))) (q (q (q (q (w 0xb2449c4a0380d6 0x281628583b10766 0x7520bac17509a1 0x1d32503c0d7037e) (w 0x14340f3474d833e 0x28261bd83a683cf 0x11dc23c850b0595 0xc3c1de82ec9417)) (q (w 0x8cc11a875e941b 0x28462218694941f 0x27861f5838d13c1 0x90c10d897b0275) (w 0x7f40424a13848a 0xd9c1b6800c83fb 0x1cde39b81e4942b 0x252317c62f0399))) (q (q (w 0xd1c1dc41fd83fa 0x253a028c051058a 0x74c0d881b5002e 0x1214508494f839a) (w 0xa561f782949423 0x15b403a88cb019d 0x285e2c385830ab2 0x1d40f0801f074d)) (q (w 0x286e19282b69433 0x21b250ec50912cd 0x143c4c34a1f8982 0x27e628689f89443) (w 0x29e035802f014d 0x20b2511c24503c9 0x1d041d2482d81f6 0x29c05586008e83)))) (q (q (q (w 0xfcc25d8528814f 0x180622188fe8157 0x98247fc09f0f95 0x14442a54a258306) (w 0x28a618d829c944f 0x281a515c3fb1025 0xdf42764217842e 0x11dc1a082ca940f)) (q (w 0x28be10781ca945b 0x73a3bdc2050ef5 0x29c30280a9015a 0x2a62018426814f) (w 0x1e6a056c3390875 0x1816482832509c6 0x275a416c50d1059 0x81413449d787e6))) (q (q (w 0x16e613985b89463 0x16d2057c273015d 0x9cc22045b584e6 0x9ce13985b68883) (w 0x260a2dbc06f1405 0xc544cd49838a0a 0x280e24e8a0c9337 0x175a4bac00912e9)) (q (w 0x150c3e145d7893a 0x14628580508f87 0x210a404c4ef1011 0x102419748438a1a) (w 0x11e4278847c865f 0x11f6183891288f3 0xcba489c4030e1d 0x3043a7432f869e)))))) (q (q (q (q (q (w 0xf641ef82ec941b 0x1ef621f87bc9467 0x73a51ac5b509d9 0xdec3e64a378196) (w 0x1536053854c9473 0x14ba51dc0e703c1 0x7d40ee4a3d8636 0xaac23341f583e6)) (q (w 0x1bac4548636947f 0x1bdc4834a418cda 0xe9c00d846c920f 0x156c2dc82ad0982) (w 0x139c19782ed0b5e 0x139c1ca4a43814e 0x291e0048070948b 0x139c14084af0895))) (q (q (w 0x1cc0dc81e09493 0x293609f80d09497 0x17ec00680110025 0x2b60568434949f) (w 0x29460af816909b9 0x175a529c4e31319 0x295626c84dd028a 0x145a1c2c3c30709)) (q (w 0x6c03c4a578a92 0xec203cc1df03ba 0x10441d94a598046 0xc34258875e94b7) (w 0x2976053844f089a 0x297e28582bf102d 0x298628f84070a6d 0xada531c71d0a71)))) (q (q (q (w 0x23342194a658b5a 0x101c204875e919b 0xc1c2144a67814e 0x29c3254a698856) (w 0x1eae05387aa8c97 0x1542003c0a7000d 0x29c2ad4551814e 0x154e05385528ab7)) (q (w 0x161a2acc0a70ab1 0x29c2c44587814e 0x160e05385828b13 0x15fa2abc0a70aad) (w 0x29c093457f814e 0x1d7e053875e824f 0x25fa48dc0a71235 0x29c507497f814e))) (q (q (w 0x253e053894e941f 0x285a317c0a70c5d 0x141433840a7814e 0x1d7c140844a942f) (w 0x15642bd80f094d7 0x1806241860094db 0x110c07c848508ed 0x1b74060863494df)) (q (w 0x1b241af85fe94e3 0x160c2bb80ee94e7 0x29de204853c94eb 0x177a53cc35d09b9) (w 0x29ee3778011001a 0x247a53ec55b05d9 0xc6451e4a7f871e 0x2a0606081ce947b))))) (q (q (q (q (w 0x11da541c4fb0a4d 0x2a1627f84f50916 0x1a603483d10109 0xf4628084f303d1) (w 0x2814543c2cd0761 0x56c0a982649513 0x14dc19384d882a7 0xa141cb4a8b898e)) (q (w 0x102415283a2951b 0x1d2e2a8874a951f 0x2a4609481330449 0xc74549c3170865) (w 0x2a5613f8a7c863b 0x14a254bc0f908fd 0x1c2c54cc4a50956 0x29ba12dc25b04be))) (q (q (w 0x9f44a5425f8a1a 0x1db6286876c9537 0x11fa54ec0c10221 0x12a425380ff104e) (w 0x140c032859c953f 0xada550c4a90956 0x21f2551c5b30b52 0x39c0ee4aa581ce)) (q (w 0x130453c4aa78362 0x1ece04f87b29553 0x39c555c1e50ce9 0x43c31f4aad81be) (w 0xc244718364955f 0x137453084030812 0x126c26088370e82 0x150438548e38d56)))) (q (q (q (w 0x60c5568aae9563 0x25b2556c63f04b6 0x24a42364aaf8a0e 0x117414c84969253) (w 0x2ace25484a508b2 0x1b5255ac48d0a35 0x167255bc3f10e4a 0x39c0874ab980da)) (q (w 0x73255ec1831577 0xd8c26e4abf8ea2 0xd8401c86c49583 0x69c527818309ba) (w 0x130417a82ff05f6 0x156c5324aad955a 0x2b0e4ab870a94cb 0x1c2c09a881b1531))) (q (q (w 0x30422c86f6958b 0x12a425281110172 0x2b2606d8458958f 0x282a089c11308b1) (w 0x129c08a84790046 0x2ab437f84a905f6 0x2b1c31f41158072 0x13b208ac183022a)) (q (w 0x1ec04b4ac78a66 0xe0c1d2806107f6 0x9fc16a4acb80e6 0xf0c1c282b90b66) (w 0x14ec26384ed073e 0x8cc48b852103be 0x1c38b85b90b5a 0xe162a985590ab6))))))) (q (q (q (q (q (q (w 0x1641e1c02b0b39 0x1bdc24186c5070a 0x44406080bb017e 0x126c0c1810f01ca) (w 0x6c455686ff0d56 0x4bc08a863f0356 0x96e12d8aab026a 0x96c1c2c0df021d)) (q (w 0xe9212dc1830c7e 0x46c12d4aad80e6 0x1ac2ce4115822a 0x24012809a84b7) (w 0x2b3e0358084959b 0x2b4608a806f0cb5 0x150c569c3f70a59 0xbd4255870b158a))) (q (q (w 0x2b4456ac4a505fe 0x4d440d81150cb6 0x6a208ac1150cb6 0x45409a812f0916) (w 0x2b5e031827695a3 0x6a256cc74b074d 0x2b6e08a8135025e 0x1db256ec2a30fbd)) (q (w 0x7723b6c4a9094e 0x1fcc04b4adf8f06 0xbfc09c8135048e 0x94a3f9c11503ae) (w 0x83c32d4ae1841e 0x2b961c389f695c7 0x3e4573c7810765 0x2b6c3f986750a1a)))) (q (q (q (w 0x89c570865a95d3 0x2a7c570c1e5037a 0x11fc5688ae90596 0x19d428680f90eda) (w 0x12a417d84a70fe6 0x2b6c08a868d0306 0x1fcc1fd89f28fe7 0x27cc3a4867493e7)) (q (w 0x45434683a309c6 0xa43f982a307f6 0x1d9a4f9c2c90dc6 0x15fa3b3c675045e) (w 0x3c452e8575028e 0x131c26484e10a3e 0x23f429e87490036 0x8bc56f87a313c6))) (q (q (w 0x11840c186ab0936 0x1bdc3f983fb020e 0x2b6c08a868d090a 0x4543d2868c95d3) (w 0x11dc06f87f307f6 0x2ba428584a70952 0x1db4570884295d7 0xeac575867501f2)) (q (w 0x60c17d89f30596 0x1fcc56d81150d1a 0x129c2868a968757 0x2ba423c48438952) (w 0x2b6c4218675094e 0x27cc06f87a493e7 0x45434688430cea 0x1e963f983fb15b6))))) (q (q (q (q (w 0xafc3b687670dc5 0x1e9415183ab15a2 0x1a3456d87f307f6 0x25143af43ab822a) (w 0x147c184814b1292 0x137448b84e509c2 0x126c260871b106e 0xeac37f81830d56)) (q (w 0x278c08a868d045e 0x1d9e08a868d0306 0x28fc23383a111c5 0x130438d853d09c2) (w 0x1db61d586ff0306 0x11323d2c3a103c5 0x1d7a3f9c1470296 0x1c4c38748e382da))) (q (q (w 0x27ce07387c0928b 0x239e07388e70f25 0x45434681bd15c5 0x260254bc25303d6) (w 0x15b42c149818556 0x89c1178aaa95a3 0x2b8615188e69557 0x2b8e05c81af03a9)) (q (w 0x2b9a574c91515bd 0x2aac54b4aeb8a1e 0x143c08a868d0306 0x1b8a3b3c7670cea) (w 0x6b402987670eda 0x14e08a812f026a 0x8bc47387a515bd 0x2aac029476781ce)))) (q (q (q (w 0x2882029c1150d1a 0x40e08281030052 0x12a425281170225 0x287c37b411380a6) (w 0x14c06f8adb0226 0xb32029c3ab0dfe 0x13143af41138052 0x45e296870a822b)) (q (w 0x14f21d5cab10a35 0x14642848675045e 0x1bfc26083ab0d1a 0x100c25484a71306) (w 0x14fc37782010dc6 0x100c4b243ab8a36 0xeae1d5870a8edb 0x1b143d2c2ab1069))) (q (q (w 0x1e5c31f47338e66 0x271c37f81b10e66 0x19d428386e3040a 0x87c32d89670a12) (w 0x2202399c5411532 0x123431f86c501ce 0x1bda440c3ab091e 0x19d437188810e66)) (q (w 0x1bfc4b385090a0e 0xf0a399c541138e 0x1ccc38543c380d6 0xec401488328e67) (w 0x2a2419cae70766 0x1d8437140a986ba 0x1bdc24486ff0f4a 0xeac24986c5091e)))))) (q (q (q (q (q (w 0x14f406f8aaa9103 0xa8c41a498390da 0x10ac1fd83b1143f 0x1b8c1ae848f0dee) (w 0x1ccc34680a10eda 0x1b14440853f0dde 0x18fc24486ff0926 0x19d2440c70b0756)) (q (w 0x130428b85091152 0x1bdc24386ff1102 0x28ba54bc3ab091a 0x2b340824a998182) (w 0x89c117867503ca 0xf5c296820510e2 0x152420d80a10fde 0x4d425586e3152e))) (q (q (w 0x129417f82fb0272 0x1a3420e8881020e 0x1fbe1d584870e66 0x1bfc26089830ded) (w 0x1a341d5848d090e 0x24e41d948718e66 0x141c43883fb0e8e 0x196a310c6210fde)) (q (w 0x79444a80df0fc6 0x1a34113822f0cea 0x1bdc12b88810e66 0x1ccc3468881032e) (w 0x65c55486fe8fdf 0x1b14399868d1102 0x12043f746218c42 0x1d7a310c3ab0c42)))) (q (q (q (w 0x18823f7c4b1095e 0x1886399868d0142 0x1bba399c35709bd 0x19d2310c6211586) (w 0x141428486ff113a 0x21c631086f71102 0x1b8c43fc0e710fd 0x188428485070cea)) (q (w 0x123437f86c50982 0x22041d588710902 0x188601382cc8757 0x33622780cd0895) (w 0x21c620284cb0a6d 0xaac1c084070745 0x22563d5846a9103 0x24e605e818b0221))) (q (q (w 0x260e061828f089d 0xd5416c830b0859 0x2aae1158916952f 0xc961928a530745) (w 0x2ac619384c709b9 0x154a561c3730865 0x94a566c58301ca 0xa8c4214adb832e)) (q (w 0x13242c148438dfe 0xf5c102852e95cf 0x2bbe07c81e495db 0x1362578c19304a5) (w 0x2bd626e8af3828a 0x2b5257bc54b0a51 0x15fc2ba4af99036 0xc9c19582d295f7))))) (q (q (q (q (w 0x2bee57d80f095fb 0x2bfe118822b0b0d 0x96a580c23f04cd 0x96e15586c50062) (w 0x1bfc37188239046 0x794286850f01be 0x2a82581c22703da 0x1bfa54fc1bd153e)) (q (w 0x7ac06f8a9f1046 0x20e438d4823837a 0x1bfc12d8a9f8982 0x96e58188230a1a) (w 0x7ac1c780210b39 0x96c371850f0a06 0x208e0de84a90956 0x2a8638585431589))) (q (q (w 0x8140468ab70a59 0x1294255825704a6 0x18fc01985fa956f 0x1c2c55b81970336) (w 0x19d41178aa10d1a 0x2ade550868d1046 0x104c562cacf012d 0x4d409c824705fe)) (q (w 0x208c55b86e31542 0x2ade04280949543 0x2b12480c9011411 0x4d409c824705fe) (w 0x1c9411289fe9413 0x129409c84ab025e 0x2a842ce806d0daa 0x1bfc286847e844b)))) (q (q (q (w 0x17ec31f819510d6 0x1b14011802b005e 0x129c11280310042 0x1bbc385868d0952) (w 0x2a844ec865a844b 0x89433a86ef0953 0x19439f42258d1a 0x19628789690b3a)) (q (w 0x16760cb820f13c5 0x19433a84a90d19 0x19637782250dc6 0x8960e980bb0c95) (w 0x2c02254c32d05d9 0x196a4ffc54300a6 0x2a865508ac58f22 0x19d455082050a51))) (q (q (w 0x1294255854313fe 0x19637780650e16 0x794377c0df08d9 0x92412d8a0893ff) (w 0xbfc17d841d0836 0x2be212dc065073a 0x4d412d868d00de 0x10a4576825884b7)) (q (w 0x1940508065094a 0x10740cb854b0e16 0x19420183ab0492 0x284032454b8c7e) (w 0x2a8627084689413 0x2bb62608acf9026 0x79457780df0dfe 0x1e6a57cc0650806))))))))) (q (q (q (q (q (q (q (q (w 0x89c38987711086 0x210e032840315f2 0x154410680c50395 0x119407885750afe) (w 0x1c4c29e879b02d2 0x1e54117807300ea 0x1aac24d81b10f46 0x2be6032840311fa)) (q (w 0x41c57c88430ce9 0x152e12d865b0a96 0x414286872703d1 0x26404b81e5004a) (w 0x2be617f8135047e 0x283456580bf014d 0x6c4355849b0e9e 0x29e11a8233044e))) (q (q (w 0x29a45dc8bb0855 0x1e4412d865b0426 0x2972053c25b0cb6 0x126c24186f70182) (w 0x27d4296449b8d56 0x129425580a907ae 0x126c36286ab80ca 0x1bfc151832d08f2)) (q (w 0x3843cd84e10a42 0x14ec553870b01be 0x1ee4389853d113e 0x129c57c8675014e) (w 0xbfc17d841d0836 0x196c0328403073a 0x18fc2a5868d04b6 0x1b14355870a814f)))) (q (q (q (w 0x29c42186750072 0x154a053c25b0cb6 0x5b4234425b80ea 0x282412a449b82ca) (w 0x143c0f68227094f 0x7322a5c0a70dc6 0x143c0f486ab835e 0x152c32d80a70dc6)) (q (w 0x1a34253868d044e 0x19d411784a68a97 0x196a253c68d0a96 0x143c48481e90d56) (w 0x1922a5c0a70dc6 0x1aae03287cb013e 0x14c09a881b04c1 0x89c2a58675158a))) (q (q (w 0xf0c2fd4053894e 0x1e0c0e643c38d56 0x14e1e1865b00a6 0x1bc36a8a090fd5) (w 0x2a9a253c65b00ca 0x83c029454b845e 0xe62253c68d094e 0xfdc08b45fb850e)) (q (w 0x129417f82f50956 0x1aae1028065083a 0x71237fc0530722 0x2acc37b484386ba) (w 0xeac0978a0d01b6 0x223433a863f0cb6 0x129c09a873d0206 0x1b8c37f86d5070e))))) (q (q (q (q (w 0x109a081c3c3014e 0x14b41eb812f86ba 0x1c2c03284a50956 0x81408183ab8d8a) (w 0xe41d5410380a6 0x14e0818053040a 0x2b4a081c2850e71 0x129417f82f50956)) (q (w 0x1c2c0328391083a 0x19410289f08757 0x208c33a83ab045e 0x26ea1d5c68d0cb6) (w 0x13ac3e343c38146 0x1a341d584a79396 0xe4456a43ab80ca 0x4d61d581351036))) (q (q (w 0x73231fc3fb15f1 0x18fc33a81b10d56 0xe441d581350cb6 0x9c04a463f80a6) (w 0xec40368ab9010a 0xbfc09c863f0daa 0x14c1fd80a70dc6 0x3e401c82cc8273)) (q (w 0xde411f81e50772 0x1b8c17d850f0f8e 0x19402983fb014e 0x45a029c1390756) (w 0x12ac0d881cd040a 0xe4417a83f7094a 0x196c032841d05fe 0x1dac0294065826a)))) (q (q (q (w 0x4e41d580650cea 0x1b540178ab880a7 0x1372029c13900a6 0x2341294065865a) (w 0x7c08740a784ae 0x84457f4117856e 0x12c4533413584b2 0x14d426e84db08fa)) (q (w 0x4e6456822b0462 0x298427684c91171 0x163c2be805d0a3e 0x45c2d385ad0aa2) (w 0x19217ac01d04da 0xe8c45682f5064a 0x45c50d806485f7 0xe8c00e855b0b5a))) (q (q (w 0x1c44039837b0e22 0x1d42ad4065933e 0x4942c084ec822f 0xacc48041258946) (w 0x4d609a825685ff 0x14e21d5ca1b0745 0x11f421644a589c2 0x292c24f8a7c8957)) (q (w 0x6ea2c0c0e71152 0x1434458463f83ee 0x4440af80f28cb7 0x7c0864675821a) (w 0x87c2a188528d1b 0x34409081ba8d57 0x14b428e85368d8b 0x43c08f80f28dab)))))) (q (q (q (q (q (w 0x34633a8a4d01a2 0x992079c21f11a1 0x119429c46e38306 0x14e237bc10d0a42) (w 0x15bc06846ff845e 0x1c2e2a885590aea 0x39c55d8a4d0219 0x434526810e8e73)) (q (w 0x4d648d81349047 0x119433a485391fa 0x9bc1768a550afa 0x31c0e948b1821a) (w 0xf0425448b9841a 0x156457f853b0a7a 0x94c49c8afe8953 0x16bc48d8853011a))) (q (q (w 0x1742429c8fd133e 0x240602c88d18062 0x14340f6822714ed 0xac4344832d0cc2) (w 0x42a49cc37b0746 0x8d42c380bd124e 0x29dc270852103b6 0xbb419689390a6e)) (q (w 0x19fc48085590ab6 0xdec1d1801d133e 0xbea480c285051e 0xac453b822f032e) (w 0x240417dc853065a 0x1c441bd83a30616 0x191a429c285051e 0xc2c1ee885305f6)))) (q (q (q (w 0xa3c38883a3072a 0xbee1bd8397050a 0x214e07f806b0bbd 0x224c03580310ba5) (w 0x130452049018d56 0x7aa34cc4610d32 0x214e0de850d10a6 0x161c173823312fd)) (q (w 0x156453288df031e 0x214c336807300ca 0x267c48086990dd6 0x1c441bd83a3003a) (w 0x1a66142828f088a 0xcb4260806505e9 0xdec1d1871109ba 0x179c0cc8285051e))) (q (q (w 0x150c21d834b06e6 0x1a6432987d10cbe 0xc2c1eb82fb088a 0x1961bd8397072a) (w 0x1c092858114c9 0xbac25084ed00ba 0xa1403284a305d2 0xe5c185899f051e)) (q (w 0xdec1d1801d072a 0x15dc06840078e22 0x1962c285b30ad6 0x49627681d91045) (w 0x16d42b5857d01a1 0xf0403242e98882 0x1c2c02e82e909da 0x15bc1e0812480cb))))) (q (q (q (q (w 0x16ac2dc41258b6a 0xb9c1e082b709da 0x39c3d6854c85d3 0xa9453e42eb8556) (w 0x118c41142f5850e 0xf042d284ed0ae2 0x15343d8829100ba 0xd9217dc01d0616)) (q (w 0xf0608888b10332 0x119453085850b76 0xc2c17d8017021a 0xac41558711003a) (w 0x34217dc37b0746 0x167c2d285730ae2 0x12d426c44418522 0xadc50d832d031e))) (q (q (w 0x15d42bd85c10b56 0x110400b81110cea 0xa1c15280648883 0x74185837b0882) (w 0x1c441bd83a305f6 0x2a8c1968a7680cb 0x4340ed81d905d2 0x1cc175854d002e)) (q (w 0x492174c30b003a 0xa1c17a855b0ab2 0x7403982eb06f6 0x63c4bf41258616) (w 0x19409282e885d7 0x196388837b0746 0x49610f854304d1 0xe541cb899f00c9)))) (q (q (q (w 0x22b2003c00706f6 0x14943b94065832e 0x1a174c1d504c6 0x156c254400791f2) (w 0xac4071875e85f7 0xe541f080068883 0x21d43b8400786f6 0x3fc23d44a995da)) (q (w 0x14ac3df82628ad7 0x147448681e88ae7 0x2cc09d45a589de 0x7a40f58239047a) (w 0x128427645bb80a6 0x743a545c18946 0x267c388837b0746 0x2ec10681d28d33))) (q (q (w 0x44412587828e17 0xbec00b81cf03a6 0x92e1cb870b0616 0xbee05d814103a5) (w 0x14ec196851f05d9 0x267c3a547738a7a 0x130453087b08f7f 0x2482429c2ab0562)) (q (w 0x117425c85e3048a 0x1a1c42986890886 0x14c13e860b0cc2 0x73c05c80c11396) (w 0xe8c4cf8699036a 0xe541cb830b11f2 0x8cc3bf48b186f6 0x2ec2a6871705ea))))))) (q (q (q (q (q (q (w 0x6c4039874f0182 0xc2c38883a3003a 0x1dfe1bd8395072e 0x22c647c899f1162) (w 0x160c2bb88130ce9 0x13940d9814102be 0x73c0e98111021a 0x22c405f874f11bf)) (q (w 0x1c441bd83a3003a 0x1dfa458c00711f2 0x24863a7877f817e 0x160a493c23f04c5) (w 0x200429d80af03e6 0x214c295851d09da 0x73406080bb040a 0x267c34c81b5039e))) (q (q (w 0xc2c1eb85430746 0x23e41bd8395072e 0x24e405f88de9273 0x1c441d1801d11f2) (w 0x17043bf48df86f6 0xdec46f81b10e9e 0x132429e477f933e 0x24e611988fa91bf)) (q (w 0x26ee0d880bb0e2d 0x1dfe003877f1161 0xa3c0e781b50d31 0x28261bd83970182) (w 0x110c2f184b908b9 0x2fc11f88530dd6 0x9f41d1899f0172 0xdec1ca83970616)))) (q (q (q (w 0x1bb450486e90cda 0x21d43c1485380a6 0x19b442981cf021a 0x214e376899f1242) (w 0x214a43ac0c11375 0x1dfe45880070efe 0x1a640da89cb0d21 0x92c3484853817e)) (q (w 0x23e442981cf036a 0x1c441d1801d133e 0xe12125c37b072a 0x8fc13081e50306) (w 0x6d40e682050cf2 0xf74220424b8496 0xbec2c185770cea 0x43408881b302be))) (q (q (w 0xe8c00e80bf039e 0xe541cb830b0e22 0x92c34c42fb86f6 0x2484384899f05f6) (w 0x267c3bf80070e12 0x14840f9853a800f 0x1e2a780068497 0x13b217dc5af0b71)) (q (w 0x61c2c145778b72 0xc3c25a4699831e 0x1dfe05f874e861f 0xbd2429c1b31235) (w 0x43217ac27f055a 0x1a3634683a70036 0x83c4e5885304a5 0x1c2c18585af15fe))))) (q (q (q (q (w 0x1941ca83971332 0x137a429c1971562 0x22c645082ed061a 0x1c4cf837b10a5) (w 0xfec21a868490a7 0x2cc445491b8806 0x8fc131817103ca 0x26d426c492180a6)) (q (w 0x26d624e849f0dda 0x246c49089d30cd9 0x233248dc40307f6 0xfec4cf8a550696) (w 0xe5c1858409080e 0x100c342837b072a 0x2ec10981d29377 0x2bc0d984ec9413))) (q (q (w 0x132429884c114ce 0x282434585b31376 0xdec1ca83970616 0x2be4cf84070812) (w 0x178c0f484b91145 0x5e4082888b0a1a 0x8fc0f28099004a 0x150c33686e90c32)) (q (w 0xe541eb891b015e 0x100c42983fb06f6 0x43a057c053000e 0x70c2e948a39106) (w 0x5e4082850d03d2 0x8fc0f28099004a 0x214c05786910cf2 0x156a057c00707f6)))) (q (q (q (w 0x73c1478a03036a 0x3041ca83970c1a 0x6d41958ad890a7 0xe5c0e78853051e) (w 0x1a34060899f06f6 0x1c1bd80af0182 0x21d40398060815f 0x17043bf820b0112)) (q (w 0xe540d881cd1432 0x11b2030c74f06f6 0x2260738aa70a6a 0x77c07385331469) (w 0x184057477f83c2 0x1dc1d34061933e 0x214e073846c815f 0x156c02e885701a1))) (q (q (w 0x1bdc33a491b8522 0x2bc4cf85af0af6 0x18fc4cf858f0ac2 0x246c00180170376) (w 0xbb42b7857b0b3e 0x26644cf85af0b0a 0xdec1ca83970616 0x5c2bc8674815f)) (q (w 0x17403b874b0ac6 0xcac19883a708ce 0xe5c274899f015e 0x15bc36240af86f6) (w 0xcac19382d68377 0x6ec2d185af0522 0x2bc00280010d1a 0xe541cb89990616)))))) (q (q (q (q (q (w 0x194a057c99f06f6 0x1bcc336868511e6 0x15e620180068377 0x2be03080af000d) (w 0x19434585431369 0xe541eb83e10dda 0x1c38483fb06f6 0x27412c40af815e)) (q (w 0x2541e98a128c7f 0xf4e02980450132 0x15de29884c10aed 0x1b162eb81490221) (w 0x16bc0cb857709b6 0x2bc4cf84090b82 0xe5c18580071332 0x15ba37bc37b072a))) (q (q (w 0xb5c41182910b46 0xcac19383a70036 0x6c1d3474b8002 0x1ec42b782ad1046) (w 0x1d2e000874b0b5e 0x4840f9803d011d 0x16c2708539046e 0xe9c23380a501c6)) (q (w 0xb441b080d11046 0x156c3d8857714aa 0x16bc2cc857b0ade 0x163c2c2855f0ad2) (w 0x1704185874b05da 0xe5c4cc8395133e 0xf041d3403d86f6 0xc00b828700ee)))) (q (q (q (w 0x163c2de8561007a 0x267c2e0830b0e96 0xdec1cb8999072a 0x3460128978807b) (w 0x18405786f70079 0x100c0038409000e 0x13dc22b403d800e 0x278c0468256815f)) (q (w 0xe54117819705a3 0x274c32343c186f6 0xf5c1fd86530782 0x22ba1e0c37b072a) (w 0x65c088455f80e6 0x1d2c176855b002e 0x157c470856f8812 0x2b1c2af4599845e))) (q (q (w 0x7641d345bd8372 0x5c143810d056e 0x16e42de84ed0ab6 0x156a0ecc40906f6) (w 0x44237bca4b0f5a 0x156c5338017031e 0x16e40ec85bd0a42 0x169c37b80e101ce)) (q (w 0x1d2c2d7858f05da 0x1eb6204899f06f6 0x87c3b282e90249 0x1bb434581af0a86) (w 0xf042cc87ad0b82 0xe5c18583d71332 0x14c4cf837b072a 0x634052808e85d3))))) (q (q (q (q (w 0x5c00a81110282 0x7ec2b7855b14ce 0x16e40ec85bd0a42 0x159c37b80e101ce) (w 0x164417685690b4e 0x1d2c20485af0b1e 0x266418582e90e12 0x267c1bd8395072e)) (q (w 0x23e25c80da802b 0x4ea00ac0150079 0x14c397403d80a6 0x4ee02985e2814b) (w 0x21420c6c0530979 0x14c44341d980a6 0xba6029888a83f7 0x209210dc0530435))) (q (q (w 0x14c3b743c180a6 0x15a6029889a897b 0x42006c0530019 0x14c0c0401180a6) (w 0x15be029880c8303 0x1f0a2ccc0531325 0x14c50945bd80a6 0x1cbe029874c8bc7)) (q (w 0x15e2029c0531429 0xadc1d34579820e 0x7a406880988e97 0x3460de823f03ca) (w 0x18400384030029 0x65c26f4015820e 0x1d9611685868e9b 0x1403985810e95)))) (q (q (q (w 0xf063ed83c0800b 0x24043794581843e 0x6ec06e80f28e97 0x3763a586ab0cda) (w 0x3ce32989d30cbd 0x1ac2e840dd81ba 0x37432387c90062 0x150c49040dd888a)) (q (w 0x100c06e83968377 0x1c1fd806106f6 0x1c941eb8015020e 0x1bcc480839681bb) (w 0x1c941eb844506f6 0x1aae0838579002a 0x1a3650c8ae30d19 0xa3c14280050aa5))) (q (q (w 0x16cc2d4868d072e 0xef44cf837b07ca 0x102400a80dd0e4a 0x1aac10f8107000e) (w 0xf5c1fd806101e6 0x41c00385790e4a 0x664072810e80c3 0xdcc00285eb0ab6)) (q (w 0x16cc17688cd0b52 0xa3c142828b0f92 0x11141fd899f06f6 0x5406e8725077a) (w 0x1a1408380070812 0xdec1cb857900c2 0x18600885da800b 0x1c0cb8139014d)))))))) (q (q (q (q (q (q (q (w 0x1c940838015133e 0x442e94005800a 0xdb41b38053002b 0x4400685dc80a7) (w 0x274c032868a81bb 0x100c376839507ae 0x1c1fd80050e12 0x2862002c37b020e)) (q (w 0x342f040078362 0x442d840f38022 0x85c29280aa8273 0x67c408872f097a) (w 0x1cba055c21f024a 0x67e13482630472 0x864174872f100d 0x7f404c419f833e))) (q (q (w 0x12144ef404f809e 0x560068014851f 0x161a2bcc46301e1 0xe9a346c207041a) (w 0xa3a355c075055a 0x9f43e4828f81ae 0x1dbe40f82d88e97 0x1a961518a110d49)) (q (w 0x13b23d6c0390cfd 0x35c3ea45798af2 0x914121803c8f87 0x201e122821a8487) (w 0xe5a406c74b10f1 0xbd61ee837b05ea 0x207e3758a110dd1 0x20964498a110e05)))) (q (q (q (w 0x1b2209cc00d0271 0x3403048518072 0x2096412867880c3 0x27e211cc2390079) (w 0x13fc34a4879837a 0x1ea234ac48b13f2 0x256431348878336 0x594078488b800a)) (q (w 0x1cc42b8a4b0abe 0x15ec31486ab0ab6 0x101c2d782ed01a2 0x18ea068c62d07f6) (w 0xbd232dc2ab0cb6 0xe8c32d862900e6 0xc2c14380d10e22 0x18c45478397072a))) (q (q (w 0x18b431586271116 0x79a068c00506f6 0x150c055465b81f2 0x222e07a8a228157) (w 0x174444dc063012d 0x1f5406982430ed2 0x8d42bc48af8c16 0x15e60ef81e10a66)) (q (w 0x177a0cfc543033d 0x1ac20188e1805e 0x240601785d291e7 0x23ce479806b0156) (w 0x23cc098881b0fb5 0x201c3b4481b81a2 0x1ac2e8860b115e 0x1a240398856900f))))) (q (q (q (q (w 0xe5c143874b0ab6 0xdec39283e505da 0x19841678409080e 0x174400c87ad100e) (w 0x34440d869100d6 0x2923a5c3fb133e 0x201e13182690346 0x88410c872f03f5)) (q (w 0x206e2a18807900e 0x181c32986470cbe 0x1d2e06884030e96 0x238211cc23d0471) (w 0x1f6c055423d8a9e 0x8f611e8901115f 0x1ac11e821f1201 0xb3c406423d81a2))) (q (q (w 0xdec3d683970746 0x8f63a580d1047a 0x206c11e854f0ca5 0x8f430386470cbe) (w 0x5a407840d181a2 0x364121886e847b 0xa1442b86390c76 0x180c1bd80310c62)) (q (w 0x78c232823c8e97 0x1f5211ec22f14c6 0x18a443d874b0436 0x180c1bd83a7047a) (w 0x26c211ec01907f6 0x18e41e985e50aee 0xc402e8631050a 0xfec301862900ee)))) (q (q (q (w 0xc4318405d8032 0x174039855b050e 0x190c2bd8561047a 0x642d7858f05da) (w 0xe5c2d883d707ca 0x18b41bd806b0e4a 0x1760028409080e 0xa3415b82f50725)) (q (w 0x15ec2c785510b56 0x5a400f80f10aea 0xe9c53181e308ca 0xa1c1cb423d86f6) (w 0xf4e1438a9485eb 0x174068474b872e 0x1544146839680bb 0x5a407885750b1e))) (q (q (w 0x2b7c28f832d08ca 0x8bc3a480730a7a 0xdec1d1801d000a 0x178c437428d8e22) (w 0xaac142863b0c72 0x190c30180310c62 0x1c941cb85b107ae 0x18a40de806b0b4a)) (q (w 0x18b402e83a3051a 0x176068800506f6 0x102420380050479 0x8f6117855f133e) (w 0x1f0a232c4c90a71 0x1bd430e87030436 0x1f5406982428bc7 0x172c406c21b0ed2)))))) (q (q (q (q (q (w 0x1c6a42bc06b0c36 0x89c470ca3f09c2 0x86c05981e50982 0x21e42f188570f86) (w 0x178e445806b1202 0xa142f1802f0bb5 0x178e1bd839700d6 0x17323e1c00b1019)) (q (w 0x9143e1480d8072 0x916428880d0ed2 0x9143e1c0390ccd 0x91602e806b0bc6) (w 0x8bc2af837b0e95 0x20322f1c07501a2 0x8f42f1806b005e 0x101c204899f048a))) (q (q (w 0x91202ec05d01a2 0x1741d1826f051a 0x29ba02ec0d106f6 0x9162868a111052) (w 0xf4c52188e90cae 0x17400286270c92 0xe9c142827f050e 0x1642f0485786f6)) (q (w 0x1f4452386a510ae 0xe4443d80390c9a 0xfec32280050c4e 0x1d1402e8409080e) (w 0xe435287d090af 0x189c322837b0746 0x215c3a2805d000a 0xdcc4e885e68d4b)))) (q (q (q (w 0x194c2f1864d119a 0x100c2038409047a 0x1a94117828d07f6 0xdec068805d0c92) (w 0x1c0c30e819e80bb 0x206c33040d18d12 0xa36059888c847b 0x72a2f1c7ad033e)) (q (w 0x14d426d46a58292 0x33c0a4813f04a6 0x174002820f03a6 0x101c18582ed0ae2) (w 0xa14143826d0812 0xaac50880d090af 0x59429c48798546 0x11b4270801b01de))) (q (q (w 0x91406884c1147e 0x67a068c879074e 0x3443e488930c36 0x141bd828510ae) (w 0x101c185858f0aea 0xe43a2826d0812 0x1b02068c3fb10f6 0x27e43d8855305fe)) (q (w 0x74c0d781b5002e 0x16cc02e820f1396 0x21442f1826d0616 0x1d14204803901a2) (w 0x89c4ff40d1880e 0x299c46d82529117 0x1c92466c8b915fe 0x226c03840d181a2))))) (q (q (q (q (w 0xe4442b8685047e 0x100c1fd805d038e 0x1ec417f86ea9137 0x6d400b89f90ab6) (w 0x83c4e581d3035e 0x177a17fc26d05da 0x1a1411f809700c6 0x71c1c88a4705fe)) (q (w 0xfec185889b00ba 0x1c942018409080e 0x221a068c74501a2 0x2b0c2f482ff813a) (w 0xfec02e88570cce 0x1d141eb80d10cda 0x182411e47b18806 0x8f43d88724847b))) (q (q (w 0x100c068866d0cf2 0x1ec626484da81a3 0x6cc00b88cd0521 0x83c4e581d309ca) (w 0x167c2d7805d10ae 0x101c204830b0b0a 0xba4131485784da 0x18ac43d823f0a86)) (q (w 0xe52443c6290c06 0x18dc321888710ae 0xfec201874501a2 0x1872068c00506f6) (w 0x19b242bc0b513f2 0x83c4a7488787c2 0xdec1d1801d04da 0xdec43c88209137)))) (q (q (q (w 0x209442b819f059e 0x67e15182cf0556 0x226c0cf85e310a1 0x1741bd87110746) (w 0x1c420cfc74501a2 0x178e02e80d11136 0x1a522cdc1650b35 0xf8440f42c38586)) (q (w 0x67c3a282850556 0x3441bd83a30546 0x208601785cc903f 0x1f1c35e86950dd5) (w 0xe8c151881f0952 0x3460cf80d106f6 0x19e43a285e30479 0x1c94068888701a2))) (q (q (w 0xdec2f1839681a3 0x5c4174895e833f 0x18ac32185bd0a86 0x3443148603033e) (w 0xdec1ca83d7000a 0x8f63e38636833f 0x14068837b033e 0x13b454685b481a3)) (q (w 0x15e40ef857d0a66 0x6c41bd83a10556 0xbb418382d2833f 0xbd4039855b07a6) (w 0x1c002819f074e 0x3440eb866306f6 0x67e204840700ba 0x16ac2768463056d))))))) (q (q (q (q (q (q (w 0x7840ef857b0a66 0xade20483a10af2 0x73c185801714f9 0xadc1d38073072e) (w 0x142038409033e 0x198c1bd80070362 0x67e068805d03ae 0x154c2c182350ee5)) (q (w 0x92c00b81470ab6 0xe5c185894f039e 0x67c39a871100e6 0x198c1bd80070362) (w 0xe54068805d03ae 0x89c32d400786f6 0x128c51f85390dfa 0x6f402ec4a1093e))) (q (q (w 0x34600280070c7a 0x1bb434580ab0e11 0x14dc29c8403045e 0x18f424f84a30c3e) (w 0x18f20cfc005000e 0xade36180050072 0x19640cf867301a2 0x6bc02e40d1800e)) (q (w 0x128c27681b10ce6 0x18f406884a106f6 0x1c15b8007000a 0x1224516847a800b) (w 0x1764148476800f 0x2a140f2817f1051 0x34607c869513f2 0x20e20cfc4890a25)))) (q (q (q (w 0x28a422c42b78982 0xc1e050876c85eb 0x149a1d3c22f0ee1 0x1f7222cc6af10be) (w 0x10b2231c3e10142 0x12fc23b45138142 0x14144df45338a72 0x178e17a845a8af3)) (q (w 0x3ac234469589e2 0xdec38740eb898a 0x1c460b48538898b 0x136a39aca5114d9) (w 0x95a3a2c4df0652 0x10241d1476d8312 0xd2c4a547738562 0xfac1f980f2903f))) (q (q (w 0x98c25c80a4904b 0x6243d848518a52 0x217e25f847890af 0x9da43cc0170f11) (w 0xeac2134827904e 0x1e28280068757 0x217a443c48f0a35 0x21cc38d485f8546)) (q (w 0x28fc23684e101be 0x226e28f881290e7 0x28c35648cd880e 0x23ce023803c8d5b) (w 0x1bc248dcad1019d 0x248634785430806 0x252e1f583f30cc9 0x1d92426c84d05d1))))) (q (q (q (q (w 0xd6c4bf47658452 0xa5c0578526929f 0x28c3e540af896e 0x257e414898a92b3) (w 0x1d2a435c19b10d5 0x2e422d474b933e 0x21d605f887492f3 0xe8a492c0c11249)) (q (w 0x5cc25e40898112 0x264e282895692ff 0xb624dac63b0c6e 0x30422649bb86be) (w 0x204405249bf887e 0x11524e8c12504c6 0x204401e8525037e 0xfac09c44558fb6))) (q (q (w 0xf4e13683d293bf 0x87c09281a108a9 0x74c3bd860c88ab 0x2ac40783c08ef7) (w 0x36a055c21f0a82 0x8e409d415582aa 0x9a43f382388783 0x2174416480f84c6)) (q (w 0x203c11082e90472 0x23c22d480f8886 0x39c576408f88ae 0x217602e847a905b) (w 0x2846008800d0b99 0xcf2509c15d0449 0xfcc463433d882a 0xa5c3da4a1587d6)))) (q (q (q (w 0x217e06f885e8f6b 0x194a4efc83d13bd 0x90c09d4a198f4e 0x149c27b8ac89447) (w 0x28b6118864a9453 0x175a51ac8750395 0xc5c3574a418612 0x29044f24a438a4e)) (q (w 0x298e29a8252949b 0x4520c4c1890d19 0x6bc4e541158986 0x29be283895694cb) (w 0x1532300c50b0c01 0x104c502454d84da 0x29f61378aa294ef 0x1fba027c009009d))) (q (q (w 0x127c08a47ef893a 0x169627d85a4822b 0xc92220c26f0881 0x9b44584325864e) (w 0x23964728a5c9163 0xc6c28d84530d39 0xfc429384f30736 0x1a7629f851709de)) (q (w 0x13a457c21f115d 0x150c22a404f85f2 0x22b645688b088ab 0x1792458c53f1371) (w 0xfac22c49b9806a 0x52c26d4a5d8a46 0xb6c189829c950b 0xfac207843485b7)))))) (q (q (q (q (q (w 0x13c427f81e8951f 0x7bc113853c89e3 0x11ec23c84ff097e 0x100c286879b0546) (w 0x9160bf824488f3 0x161a3bdc0c10ef5 0x18ba54acaff11be 0x32e45c81d30196)) (q (w 0x16bc50d83bf0745 0x134c3a843bf8b56 0x18be29185268b57 0x110c2418299011d) (w 0xfb41fa81388ea3 0x9940d084bc9173 0x81450982e8897b 0x2d405981ea9427))) (q (q (w 0x2a8e302842a9437 0x109c1d583811141 0x2ace0d781ee8757 0xe04389832d11c5) (w 0x29a41d283a90e82 0x2aca471c40311fa 0xba40e6823901f6 0x2ace28682050442)) (q (w 0x2ae625684d30da9 0x2bfc12a818904ad 0x2b1611384648313 0x288a563c23108c9) (w 0x262564c50d1436 0x2b4620a8acb8092 0x2b4e1f583f31401 0x2b5622184830f31)))) (q (q (q (w 0x2b6625b829b08b9 0x19cc30486631425 0x98c4bf82689427 0xfb41fa866492ff) (w 0x67e2a0819e8ccb 0x7ba571c19315fd 0x14dc11384bf0e32 0x100c23c84e30e26)) (q (w 0xc3453344798a1a 0x1e0c232844f089a 0x72627284e90392 0x722122c24504bd) (w 0x7260e981cf0366 0x161a12fc93f0a59 0x96238cc2090422 0xc42571c25515c6))) (q (q (w 0xa06257828106ae 0x101c1c0851f0791 0x82c10985868623 0x97e102825e8793) (w 0x624571811f0d19 0x81412789ae8313 0x1a360d981cc849f 0x205242fc85f0e81)) (q (w 0x4fc12c405d80ba 0xea24d7c20d03a6 0x78603a81e1003e 0x13bc27b851d0a65) (w 0x243427d81e68a67 0xd5c26e490d8a3a 0x19f6060867c95f3 0xc04006801104e9))))) (q (q (q (q (w 0x3e423c4b018536 0x9bc13883a29607 0x243607d890c84df 0x2b8c10882091529) (w 0xfb41fa80f2952b 0x2c1e1c083a4960b 0x12cc5734b09880e 0x1a641ab84df09ba)) (q (w 0x122c58146998b66 0x2ab61c18aac95cf 0x29a421588b511e1 0x8d407087b891e3) (w 0x27be0cb89ee9607 0x94a585c3e30ebd 0x27e2516c70b145a 0x16c2586c1cd035e))) (q (q (w 0x2c3e03685e50056 0x2c3c0cb8a6313c9 0xfc41fd84330696 0x15fa531c09d041e) (w 0x3142b0863d1002 0xab43df8077017e 0x75c53187210746 0x6cc27584e503a6)) (q (w 0x1efe10781cd036a 0x65c113890b0b61 0x6bc3df87a904aa 0x83c036850d039a) (w 0x2b1a3dfc20f161a 0x734112890b89ca 0x83c00c8b0d0c6e 0x298e4cf86ed0bbe)))) (q (q (q (w 0x7260d786a30391 0x173406087510b95 0xb42f24ac78b62 0x94c0cb819b0c62) (w 0x2b1c07f81ef044e 0x14340e981cd035e 0x1efc1078b0d041e 0x17923dfc06d14c6)) (q (w 0x732531c1970336 0x6bc27d824504be 0x1e040f581e513ee 0x97e1f8850d01f2) (w 0x5c450d82e90ae5 0x17444e9854307f6 0x12641638b00958f 0xb1e29185331012))) (q (q (w 0x140c2968443127d 0x14340f78227058e 0x114c42c42c781fe 0x13ec27f852d127e) (w 0xb3c1f8850d058e 0x89456281ee858f 0x1a2c31581af09ca 0xb1c1028ab3039a)) (q (w 0x3fc00c800b0a1a 0x114e559897e858f 0x267c3c082c713ed 0x2b1c07f82cf04be) (w 0xb1e28683f100da 0x97a229c54308a5 0x72454040d181a2 0x1d4450486870182)))))))))) (q (q (q (q (w 0x114c345867f0c56 0x3441f8850d133e 0x1434563800b01fe 0x1efc16383f100da) (w 0x72603685de81a3 0x344342888d01fe 0xac3b740d18f7e 0x3fc3c089f704fa)) (q (w 0x193212fc06d0bc2 0x178412f82c78062 0x346068865300da 0x1ea212fc9d90bb5) (w 0x298c4ec85e9013a 0x1b412f802b005e 0xfec2b9445381a2 0x1e442a189d3040a))) (q (q (w 0x2ab2299c5db0ba2 0x21d426e855f0a6a 0x19fc105819906c2 0x1d4634585eb0c56) (w 0x1d443b7c54312fd 0x1d463a78791040a 0x18a43308a130edd 0xac01780310ea2)) (q (w 0x14cc00c800b133e 0x1b422983f101a2 0x179c53189ce88a7 0x1b42f0802b005e) (w 0x1c7a299c645045e 0x150c4e9843b1336 0x114c1f885330c8e 0x2be4507445381a2)))) (q (q (q (w 0x1622299c4070a6a 0x157c556877f02ca 0x21d41c180731496 0x1e440a381b1141a) (w 0xbc31b471f8e9e 0x1e4400c820b0e3e 0x1d46376899f0392 0x1c7c3b7c0751195)) (q (w 0x15642bb471f8362 0x77c2af80e5073e 0x8cc0fa89170496 0x1d3c50680bf0e3e) (w 0xe7c2bb424b8362 0x148448b81df0a76 0x1dbc43a85590466 0x424299439f8362))) (w 0xe7c525855f155a 0x194c3a8866c873f 0x68c0d108a6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712789),(3,616563963369094323334083297414),(6,119860593524871),(8,119860593524883),(9,80274013601808),(10,138553096519884),(30,102266259734690),(33,7674764365755724210318),(39,14899863687),(40,69823399128548118870745222),(41,1135030815786934473),(46,616568497062355384218412236966),(48,981897982156128310),(50,7181180969),(51,100067639189659),(52,14161494171),(60,10256777048639016419346),(63,9224227824150620029075),(68,31133049957879182753439785),(71,76473118411324069168709800),(77,8191336257911895769230),(82,106115691282594),(83,51131653275696),(84,53332488675401),(85,9335174021312259989666),(86,140752589652175),(87,77380587552798586611278025),(101,262473816140708872359621541894),(102,88255311515560969450618884),(103,10773348923201055662084),(104,76473708716134479229091927),(109,98967590600869),(110,1035947774888738918),(117,56631425949743),(119,10846928735012546469894),(120,10847144907794660253702),(121,981897982156111924),(128,819750800968704134),(129,454910297179234340),(130,1035923583082487942),(137,1035941177416278183),(138,33551491928950896100589612),(139,123615875086332472095555588),(146,1139534413736353968),(147,1806001728584532012),(151,53332622934089),(154,14905446628855839531040),(156,981897982156013608),(157,127006345191596),(169,1153051809688305837),(170,103915929796773),(171,8560320690527531335848),(179,30239925592079),(181,35737819283488),(184,140750441865391),(186,16040706225),(190,999912377309855878),(192,1153027619626958993),(196,1819512527936462880),(198,9298203974172413624516),(207,1139547610426122409),(210,869299194305028241),(221,139103321989303),(226,53332622876752),(228,123159597596768),(236,1153027620096721041),(240,423386197420032007),(242,12752183462),(243,1040435979809603750),(246,135252682399925),(250,33539064520742),(253,1153027619291496610),(254,999918976862666894),(256,16712007895),(257,423386197419933718),(267,1031430430090764457),(269,1139514621721690274),(270,1040435979809603759),(274,32038969460250520578236422),(284,869299743725289634),(286,1008898681212649512),(289,105015642783906),(290,1040457420823257257),(293,32039744250527612794216489),(295,76473782453498052925169697),(301,119989097627488584571437060),(303,819735405523378229),(309,9798991939),(311,6308945987),(313,216060880781411),(314,108312768168070),(315,109412279795846),(316,116009349562502),(317,15234908294),(320,454914145067278348),(326,12953510051),(327,1040457421158785193),(328,11953940561512800755716),(329,11953940565911115702276),(330,1013427028241260745),(334,116561924391109),(335,125358017413317),(336,70126110207823587592184006),(346,12027664488512367419398),(347,8255234118),(348,12027736550504854511622),(353,1040442027123482786),(355,98965106786356),(357,963883583378350214),(358,1035941177416278150),(360,418870503634559024),(365,116562259927237),(372,1139516821281816738),(373,17614177713508382806548700204819161129),(374,15053020595190753755202),(376,112710814679174),(378,70126147164364328549261476),(379,113810326306950),(381,262474119626695511910847709250),(382,120407396073606),(383,4362510353),(384,119860593524899),(387,53332153016385),(391,1639370194458222636),(392,50583642497050),(398,130307229204685),(402,5839134799),(407,5839118409),(409,136905708085417),(410,10810269458237556883522),(414,140752589545662),(415,135254360342735),(450,11207573545),(463,1182075622925828064756018407485030130214281220),(467,56631157596215),(469,555394991005987794769058999900454391398406),(472,14899929286),(475,123709488226505),(479,4516045199375589387113056489969447148821430278),(480,1040437629076996258),(481,436884902143926289),(483,118210252169394),(484,1819512527668027438),(488,14161526967),(489,262470492295739760873408970758),(512,463924093772251215),(544,17614360255194815450199064448174727207),(554,76473155304811666630680721),(556,9445872513899271299292),(561,53332018798657),(562,8187789359),(568,1076488417469587590),(572,8560329682331609342039),(574,55531042119757),(589,56631426015279),(594,7382786110),(595,53332018733109),(596,12281765982),(597,3726679202636424126496),(602,1639370194458083372),(605,130307430383788),(606,633901772789642017670159417489),(610,463922444504834121),(615,16040902862),(616,16040706222),(632,15235268791),(649,53332488618049),(650,140754200355045),(677,463906499438485545),(678,30225949719762040749342724),(679,6510272597),(680,1769950938648330244),(681,1787965337157812228),(682,50583239565348),(683,1751958533056086060),(684,1823994134176776196),(685,1842008532686258180),(686,486444291267928132),(687,47832917008403),(690,3350807),(692,869296994543485073),(693,74357498236005667501957255),(694,3252517),(695,8043748802220925706402),(696,3350821),(697,9445872497404247769182),(700,16711999657),(702,3350823),(703,1769972931565568044),(704,9445872501802294223016),(705,1783483730447679532),(706,14352044320389790793794),(707,1819512527466643500),(708,1842030525603495980),(711,14499618272979467206722),(712,14794766178158820032578),(716,7121298999747663904913),(717,15089990630237180182567),(718,35737819324457),(720,3252549),(721,3318085),(722,16845824094),(724,3252551),(725,59929692610611),(727,14942340130748496445506),(728,92368775725096),(729,14610298737421724516418),(730,224307217989731),(731,12147802196),(732,222108194734179),(733,1107991623487602860),(734,9335065917328345809041),(735,3318097),(736,7181320242),(738,12950091770787864870978),(739,9798991979),(741,125354124558436),(742,109960961769544),(743,116558031536212),(744,105562915258432),(745,16912629894),(746,117657543163990),(747,32946918338680239438708780),(749,100065357119542),(750,126453636186214),(751,123155101302880),(752,98965845491764),(753,8560320698774942449828),(758,968384433085546643),(765,50583239729157),(768,1071983720276877513),(770,436896998047211552),(774,59380406329385),(776,454900949786730537),(784,1035941177416278159),(791,1153060608667255003),(799,35738154827793),(805,262463237818372264577114382342),(813,1040435979809603753),(817,1491011),(818,9335169515514951745656),(826,10847144912192773849094),(829,16510574807),(830,486444289120182313),(838,4027015221),(842,9113736533434378551460),(844,980480550969006219568494362665),(846,139104932864213),(848,117109263745064),(849,1107986125593821247),(850,490925348289396781),(852,126455917699124),(853,391858252457369607),(854,53330676531217),(855,9445872513899271258316),(857,136349240836216),(859,59378527240209),(866,269901155030468521481902358569),(874,9335115471767988977758),(881,1153027620231151665),(887,91816603738182),(891,1012661248817965633038679588870),(895,67077591801911),(899,9150454357554480742416),(901,35737685041193),(903,463922444504809545),(904,67074370428967),(905,6308913214),(906,463909248217432086),(907,144296340263207871467024375518977994047492),(908,1819512527936528430),(909,8188125246),(910,67624126308374),(912,51682885394454),(913,34088551882774),(914,6174728277),(915,119859049816219),(916,1157564209166024768),(917,141303955062848),(918,1153060609405583580),(919,869296994543542434),(920,60480052568134),(921,59378795880496),(922,252563948965760251819355848708),(923,927845989125062799),(924,88255385311537316717993988),(925,74357498236005668642955430),(926,127008023134409),(927,135255031472338),(928,60479448473622),(929,53332153073696),(930,7248404528),(931,122060220735623),(932,67076518060087),(933,262470492295757778020965957638),(934,59378997141545),(935,3691421732),(937,117109263073320),(938,92364614303784),(939,109956800512052),(940,16712007863),(941,16912121908),(942,6912868400),(943,262470492037476332793191841836),(944,17181909207),(945,17181909175),(946,14905446628856175190060),(947,463918594737496105),(948,104465886945415),(949,106115154387079),(950,35738289037344),(951,391843407506776071),(952,6912983102),(953,56630687973455),(954,968389382095954055),(955,118209782366374),(956,135254360244403),(957,9445872497398072647721),(958,15101255878),(960,14161469606),(961,6308741171),(962,9335052421375286984858),(963,12751888526),(964,46733808074805),(965,14429741110),(966,55529364168745),(967,53330676514871),(968,4026982453),(969,35737819299878),(970,35737819324454),(971,454896551270432809),(972,8560320698775009566884),(973,53332153090118),(974,5570527285),(975,136904701436071),(976,108307264643142),(977,51681409032214),(978,56631627538505),(979,3800466176181140906025),(980,35737685065760),(981,2150190453584585897409895756611588),(982,105564458254400),(983,32989040255012),(984,7248150575),(985,53332018855953),(986,9335097462319832735945),(987,9335097462319832735908),(988,34088551882790),(989,53330676473904),(990,463926291520200745),(991,5132021622404074676456354543575093),(992,454892702644117542),(993,100066900115510),(994,9335160511064878760114),(995,6510256210),(996,8412616123095850721344),(997,53332622442513),(998,454914145604223049),(999,55531042054214),(1000,8412616116498780954676),(1001,8412616117598292582454),(1002,103366375415972),(1003,6510157894),(1004,53331213467716),(1005,12617949347),(1006,53332488560672),(1007,454910296977907782),(1008,6510256196),(1009,454899300049428518),(1010,109960827248721),(1011,9335097462319832506541),(1012,55529699713065),(1013,53332622876704),(1014,436895898602676292),(1015,32946955232168386186657838),(1016,35737685008416),(1017,55531914371117),(1018,135254360342623),(1019,135252682399795),(1020,963862685744357416),(1021,14899372174),(1022,135254830145749),(1023,292766963879641105),(1024,8188051503),(1025,123709823836368),(1026,1013430876867518663),(1027,1153060605781156002),(1028,1130530513351917630),(1029,495452589698629654),(1030,92918531539016),(1031,633901773232535033665841193122),(1032,1153060604975915181),(1033,8188125278),(1034,1121523316177813670),(1035,1108009218089869510),(1036,135254360244371),(1037,1139534413736255650),(1038,1062975421308764229),(1039,114912320364612),(1040,109962505371720),(1041,10773348927599169290244),(1042,9335065932723052249140),(1043,9076694401208206770322),(1044,16040648878),(1045,56630419439654),(1046,56631157514281),(1047,16711999689),(1048,6510157892),(1049,74357424408490927696707746),(1050,6913040454),(1051,7248601136),(1052,67627347927110),(1053,1153045214430601417),(1054,1153060607928934601),(1055,1153060609605869629),(1056,140752589611216),(1057,53332622876745),(1058,135252212596775),(1059,136905708331237),(1060,16711999717),(1061,4899504145),(1062,633901773748872708952964874402),(1063,463922444504735766),(1064,77380587633863378091868322),(1065,495452588557656105),(1066,126458065182804),(1067,7248289839),(1068,1108013067185963143),(1069,8781690634858913120422),(1070,9076843046387410387110),(1071,70126220356796744439488534),(1072,123709756727494),(1073,8449626707038779580580),(1074,127005875388551),(1075,122058542801041),(1076,135252212621487),(1077,56629748310033),(1078,60480052568102),(1079,127006345191605),(1080,67077122302031),(1081,6752003783567394545734),(1082,2150098843603716500108249126813702),(1083,100612696686631),(1084,382838957232398341),(1085,14899667119),(1086,463926292795432998),(1087,4058747614811375722537),(1088,56630956449865),(1089,138548129177641),(1090,954842291477291049),(1091,140754200338601),(1092,14429905059),(1093,824219211861114943),(1094,12953510054),(1095,1130533264211607716),(1096,77380587570812985120686244),(1097,1135032463845400645),(1098,17614360274996717775038350706438455300),(1099,136901949841586),(1100,141303889002561),(1101,6912983131),(1102,56631627276329),(1103,6510305342),(1104,15053020599039849799746),(1105,138548129112102),(1106,60479918178381),(1107,138005219827910),(1108,495452590638030889),(1109,35738154770464),(1110,15052980062794107363376),(1111,1139534413736353961),(1112,1139547610426384585),(1113,118210453495989),(1114,6510305312),(1115,53332421550112),(1116,9335047913926496157736),(1117,15053020599040118112288),(1118,1130538760830337086),(1119,463924642386993193),(1120,463926291654434857),(1121,1139527817807634633),(1122,1117015317564457080),(1123,981897982156210240),(1124,3691388975),(1126,6912958551),(1127,11732683208822041788462),(1128,110513804689472),(1129,53332018831392),(1130,7248601168),(1131,1153027620096835647),(1132,14430101702),(1133,8187682863),(1134,1031445275377049801),(1135,6308741167),(1136,495452589698654270),(1137,262472607989657015174050349078),(1138,250093509938992624270833991716),(1139,463909248888660009),(1140,56631425687559),(1141,3800484178484821090336),(1142,59380540940324),(1143,463924644199129120),(1144,119687567288492760521785376),(1145,837764099563724943),(1146,98531217821736868141146118),(1147,436899195325308951),(1148,876638),(1149,6308741179),(1150,6308765755),(1151,6510329873),(1152,16912818322),(1153,1153060609606778989),(1154,67076719501344),(1155,1026940575633997924),(1156,118210252169397),(1157,4362493999),(1158,1130530512345358430),(1159,14430027871),(1160,135254830145715),(1161,463924093772251209),(1162,14429184071),(1163,7382483003),(1164,127008492937417),(1165,262473513614020486333089488900),(1166,981902380337037398),(1167,122060220809399),(1168,77682819079699906169593920),(1169,1117010918779699320),(1170,463926290647785513),(1171,140750441906359),(1172,999917322159054886),(1173,14942340134597927993410),(1174,14610298741271156064322),(1175,1004420928095387712),(1176,626472016564869083437993181318),(1177,609136625549358428175966994566),(1178,8486470663837037428870),(1179,59380540940329),(1180,6308716599),(1181,936845491261546636),(1182,135254830178519),(1184,12027664488512367419431),(1185,463904850171019311),(1186,463922444504735806),(1187,463901001544548359),(1188,56631426162767),(1189,9335169517714511872120),(1190,727939875633203098366972854311),(1191,17614238570641620954702195799112532012),(1192,53332622876737),(1193,1153045214564835529),(1194,140752589545673),(1195,139104933036257),(1196,53332622712849),(1197,139104932864183),(1198,954873084246294672),(1199,1121523316177821870),(1200,126457663258823),(1201,130298906689604),(1202,53332622778400),(1203,139104933036225),(1204,14429905031),(1205,116011966939282),(1206,136905708314825),(1207,53332488224785),(1208,9076834030390989095046),(1209,9076834030390317572230),(1210,1121522765482492051),(1211,56631426146377),(1212,1044961022799544357),(1213,9335178527112722612397),(1214,9335178522162772713645),(1215,9445872497404247769250),(1216,463922444504735782),(1217,454917444138770437),(1218,1121526065091354820),(1219,135254360367302),(1220,59380138057776),(1221,136905171460325),(1222,8188051535),(1223,120960709206212),(1224,454917444139032612),(1225,139104932913377),(1226,1031445275242807497),(1227,55531511914569),(1228,6376087637),(1229,1153060607123661005),(1230,35737819299862),(1231,67),(1232,35737819324438),(1233,696387),(1234,60478038867985),(1235,135252212498579),(1236,53330676473909),(1237,6510272579),(1238,123709958094929),(1239,35737685041184),(1240,60478039007249),(1241,127008023134406),(1242,9335173989970070994984),(1243,1153045214564835473),(1244,110512193208336),(1245,53331213451281),(1246,140750441807935),(1247,486445391383273513),(1248,454916894383292489),(1249,136904097587413),(1250,74357498236005669179801735),(1251,17181909223),(1252,14831771733),(1253,4362510386),(1254,1139528917520589001),(1255,35738289045521),(1256,77380587521253595862704290),(1257,1139534415682830529),(1258,16846143703),(1259,1153060607928934588),(1260,4362526773),(1261,35738289143825),(1262,123709488177287),(1263,633901772974235567993786794024),(1264,1139534415481462938),(1265,35738154885168),(1266,60478508769321),(1267,14899429439),(1268,127008023060627),(1269,75264155684704446714396840),(1270,968378385771675814),(1271,53330676457513),(1272,53330676531260),(1273,3800484172986658979881),(1274,12684025909),(1275,1139534415078768836),(1276,127005875388585),(1277,122060220833975),(1278,136904567234743),(1279,855784541897154630),(1280,981901280825409620),(1281,15053034108739421585474),(1282,127008492937378),(1283,549493036716564530),(1284,3557138473),(1285,589329584920792348176835461254),(1286,55529028624425),(1287,262470492037476332793527459884),(1288,981897982156275784),(1290,9335065932723052347456),(1291,1121532109115932726),(1292,554651543062154149557237612585),(1293,16510279843),(1294,139104932602039),(1295,13355507813),(1296,118211795796151),(1297,127005875339426),(1298,106115624304689),(1299,141302278127737),(1300,5192923327529889708908190853595304),(1301,14966276199),(1302,262463238002871234360160624646),(1303,35737685082148),(1304,140750441807933),(1305,123314344747336099095494722),(1306,17613609731754312494234035557071208454),(1307,55528894382085),(1308,454914145738465353),(1309,463901001544704022),(1310,1153060606586691772),(1311,495452590436966473),(1312,32946918338681888840368172),(1313,9445872513899271258321),(1314,6644531285),(1315,14228553863),(1316,55530907869257),(1318,2231334957556714215150181918539817),(1319,981897982155816976),(1320,5369094183),(1321,6308913231),(1322,33249149793584996378312770),(1323,1135044011805638848),(1324,14899929223),(1325,1108009217821393103),(1326,1153060608130425051),(1327,1040455223679312073),(1328,7382720599),(1330,12013019189),(1331,262472003526792244406432153644),(1332,53332622811168),(1333,147019596829555599771721415410340885545004),(1334,252559716987521837668862312452),(1335,139104932864215),(1336,8412679160296561352741),(1337,1135017066924613713),(1338,262460819745340580137078677510),(1339,127008694263970),(1340,60479649685552),(1341,1008926177124515936),(1342,262474119257666047147497807878),(1343,122060220588179),(1344,55528894382121),(1345,1153060608667254963),(1346,60477233561645),(1347,8486502191234996043910),(1348,8191322755910046335110),(1349,8188166223),(1350,55531042127945),(1351,140754468741339),(1352,105565801316527),(1353,1067476821644902605),(1354,1819512529882718240),(1355,53331481927712),(1356,454899300049502249),(1357,109414628065353),(1358,55528894365737),(1359,6912786494),(1360,67627347927078),(1361,436900846740561952),(1362,3800484190580187258921),(1363,463904850171043881),(1364,56631358988336),(1365,7382507579),(1366,51682885427219),(1367,136904567349449),(1368,6375989296),(1370,140754200338633),(1371,999918976527122574),(1372,9335043396576463274065),(1373,56628540211241),(1374,97313691721769),(1375,60479448252469),(1376,60479649480721),(1377,1013431976714641553),(1380,15503646892),(1381,122059683774609),(1382,17613609726801645310645872814238875652),(1383,60480052510758),(1384,123708951216273),(1385,9335065932723455115348),(1386,1040457422299799716),(1387,109412279869574),(1388,9335083949870810767524),(1389,35738289143849),(1390,896271856888840265),(1391,51681207705638),(1392,896272955058085929),(1393,1819512527936520224),(1394,1139534415213011140),(1395,8523301086195570450519),(1396,968312956708642854),(1397,122060220588198),(1398,6912983078),(1399,127006345191593),(1400,35738289143853),(1401,60478508638253),(1402,7382630445),(1403,76473782579684615069892796),(1405,262474118076930293647676858374),(1406,52232104517700),(1407,1819512527936544812),(1408,1031444175731146949),(1409,30240126918697),(1410,9335047913926496256052),(1411,51683154124822),(1412,6107619350),(1413,2150175606465544500002193808932908),(1414,1040432130578415669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba2229c29f13ed 0x122424089b50fd2 0x259c34284610eb2 0x83c34245338a0a) (w 0x19b22bbc50512ce 0x65c2bb853313c6 0x259c34285790c6e 0x34434e86530a0a)) (q (w 0x6bc1c281ee81a3 0x65c1298227039a 0x14341078b0d0c66 0xe1600280d10c9e) (w 0x193c1c289d90cd1 0x249a1c2c00501a2 0x18ca299c2050a86 0x14cc33488070496))) (q (q (w 0x193c30a86d3133e 0x206a299c0050a86 0x20722bbc0050c2a 0x1adc425871f895a) (w 0x110c40784830d72 0x74c05c80c10d9e 0x18542de85f1110a 0x19a22dec6cd0a86)) (q (w 0x18cc29985bd0f22 0x1432786cd0aee 0x1406883850d02 0x14ce0d88796870b) (w 0xe261f683890735 0x26404983cf0109 0xe6c0368275009a 0x24c1a3841a809b)))) (q (q (q (w 0x1a40494085812e 0xd8c2fb404d809a 0x106e2848a16879f 0x6c44df883f0f2d) (w 0x16f627c839a8aef 0x113a3a8c0db08b9 0x21f2061c0c30512 0xfd453d477f908a)) (q (w 0x87c0ea480f87da 0xe6a40ec0b1016a 0xc04006883f84ea 0x297427c806d1336) (w 0x21161f884590876 0x2b243ec02b05f9 0xd9c21848cb87e2 0xfc40568844927f))) (q (q (w 0x266c27c8452936b 0x222229c3f11486 0x22607382ab1056 0x132013c0270131) (w 0xf8c216404d808e 0x6160c282569057 0x181445a85af0269 0x26fe53481358856)) (q (w 0x99a146c28d0c11 0x8c40c24a138482 0x2ab41198a34830b 0x21d250bc1b10ede) (w 0x285c0e5876f11f6 0x1dbe47c81b1155a 0x15e02b81590085 0x17940acc5691275))))) (q (q (q (q (w 0x864174809f11f7 0x179a49dc6030c56 0xba404f815982b2 0x285e32386070432) (w 0x1f2c10c88fb05d1 0x23ee20186030c56 0x1f2c35f80350bed 0x100c102867d12ca)) (q (w 0x8640ac82e8946b 0x28d432386070f96 0xc7c18b84ad11f6 0x566201815b0976) (w 0x1a1c337817105d1 0x81433e876f0c36 0x24ec50b89ab0806 0x12ec18b831f02b2))) (q (q (w 0xb2a0acc4ad02b6 0x126423b847501fa 0xba431d80fd9186 0x180c31581391026) (w 0x134c51a415b873a 0x1a1a165c4030856 0x1dec337861b109a 0xba218fc2050ede)) (q (w 0x3cc30386a901fa 0x12fc0ad831f0c8e 0x148c20189ab0a6e 0x13bc27b84f90a3a) (w 0xe740ac85271506 0x10a07ec06f0a22 0xd2c0acc5690096 0x1f2c215815b8bca)))) (q (q (q (w 0x11d2269c60305de 0x10c19b83690932 0x1794025c5690096 0xba431d84d3013e) (w 0x180c31588130442 0x179a1b4c40305de 0xd8c11082e902b2 0x10ac32386070696)) (q (w 0x14dc25f83690596 0x13dc28e85250806 0x144417786af09de 0x27c02585e68597) (w 0x181c354822105d2 0xda4165831f0c8e 0x100c4d58537097e 0x13ec27b84ef0a22))) (q (q (w 0xbbc35785250a3a 0x56a025c0fd00de 0x1fe42148427013e 0x22e410c822105d2) (w 0xf5c1ce86030c56 0x1e3432340fd87ea 0x19f2165c68702b7 0x241c07987970b56)) (q (w 0x8640ac82e8863f 0x179c30381598442 0xf3a1b4c34b06c6 0xda43c6861b02b2) (w 0x109c1a582cb063e 0x3f403782050806 0x12c1eb83ed07ea 0x12f447f85e48097)))))) (q (q (q (q (q (w 0x147429d82270c06 0x5661ce87f90a56 0x10a404f81d90bc9 0x18ac3fc815907ae) (w 0xe6a0acc39d0c06 0x89c0a984bb147a 0x13e429784030a76 0x54e025852b0a3a)) (q (w 0x14a425d813d129d 0x14ec44f87130a3a 0xb2e20188f91356 0x109c165822704c5) (w 0x54c1eb83f50806 0x1bc32341538096 0xc7e343877b0597 0x19fc1b4c0350bd5))) (q (q (w 0x10a4054809f079f 0x54c18f84bb87ae 0x12e02581590806 0x2b8c26a8a610b5d) (w 0x10ac534860504b2 0x28420188f91356 0x1e6a0a9c04b040a 0x1d7c1df8381003a)) (q (w 0xf409e88e315fe 0x18ec31481e701f6 0x14ec4098749044e 0x215c27d851d0a4a) (w 0xf5c55c86050a56 0x10a42158a6912ca 0x23f431e86030c5a 0x4f61ce87f90142)))) (q (q (q (w 0x29a454a88b50b5d 0x26ac4df813c82b3 0x28420188fd11f2 0x199a025c04b02a6) (w 0x54e2f4813d806a 0x1c84325801d0745 0x282424f816309d6 0x109426c84df039a)) (q (w 0x5440d4431f84de 0x12dc06d889082a3 0x6a60d0804700ae 0x18c41a585e50532) (w 0x100c4b2842b0f96 0x3f4110860305d2 0x284a07ec62b043e 0x3f404f85e50342))) (q (q (w 0x3f6301862b05d2 0x204a0a9c17102a5 0x54a1dfc771119e 0x1f2c4b289ab0ede) (w 0x204a0a9c2050806 0xbb43b88aed0b36 0x2b5445a861d084b 0x54c17480b10c26)) (q (w 0x10ac534860512ca 0x100c4d588f90ede 0x6a42f34153840a 0x10ac3e583d70696) (w 0xba432682990852 0x100c0a9860712ca 0x54e10f822101fa 0x26320d4c0fb03c9))))) (q (q (q (q (w 0x28240e685d709ca 0x100c1f1831f07b6 0x2a409e431f9356 0x5c404f85e9063e) (w 0x1dbc14682e9040a 0x4f610284031356 0x1320b8c51d1205 0x136201842707ae)) (q (w 0x1341ae80350c99 0x27c17485e70482 0x3f4222813d0c0e 0x12c0a9821f0432) (w 0x4f601a867e809b 0x100c4b287cb079d 0x17ac054813c82a7 0x814222809f063e))) (q (q (w 0x12c07e804d02a6 0x1c3a026c04d0596 0x1dba07ec81309c6 0x100c47c89ab0496) (w 0x137c05286e2827b 0xf5c29784ad0972 0x14aa0a9c35d0152 0xd8c4dc42418b7a)) (q (w 0xa6412083d7084e 0x100c30181530c62 0x92e0c188d682a7 0x12b428e84df0a76) (w 0x2a41eb852f0a56 0x17a2146c40306ba 0xf5c2138363006a 0x100c33382990482)))) (q (q (q (w 0x54c09e828d124e 0x90601a85e682a7 0xd8c03784bd8c9a 0x15cc20183d7084e) (w 0x12c2018153051a 0x1f6c3034153809a 0x198409e82ca851b 0x204c01e8689121a)) (q (w 0x14ac25c851d0a4a 0x12ec30584030a5e 0x1340a9862b0806 0xd4318404b8096) (w 0x18ea0a9c965009b 0x49c2cb44bb81fa 0x10ac1a98158824f 0x28420188f91356))) (q (q (w 0x874375404b8096 0x19b453382391026 0x13940d881b30962 0x1e5c33e830d035e) (w 0x1864376869f0c22 0x5c441b421d82ba 0xa643a841719026 0x149c51484f7092e)) (q (w 0x14442308837095a 0x134e0c181fa8473 0x1ba406886eb0472 0xba410f8653043a) (w 0x18dc10282210c32 0x28242eb45738096 0x20dc53084dd0612 0x1bac269859b8982))))))) (q (q (q (q (q (q (w 0x15cc407832301a2 0x87c1748653043a 0x18dc30c869f0442 0x194a10ec2050096) (w 0x18dc374806f0ef6 0x5c4204859a89a7 0x15cc3df86ea8ae7 0x1a7c32989e30cda)) (q (w 0x134c2228637032e 0x12c102821d0d0a 0x54402b457380de 0x1bc04c8a910672) (w 0x17d40248253044e 0x65c1028259013a 0x1baa0a8c6370d0a 0x54440745ab81a2))) (q (q (w 0x12c10e857307ea 0x876037865282a3 0x2392269c04b09a5 0x130421f80e314c2) (w 0x1f043c6820b0b56 0x3040e383230d3e 0x16f60c182688ae7 0x203c10e86850ae6)) (q (w 0x54431b86e909a6 0x92c29c44d38096 0x34437584c10472 0x14bc29584b90a3a) (w 0x34211cc1510096 0x16f42cd424b8096 0x203c191824b0dd6 0x18dc34f81c70472)))) (q (q (q (w 0x87422281510096 0x8e6025868509a6 0x87402586370fd2 0x16aa269c04b0dd2) (w 0x8e40cb84ad106e 0x15ce02581c70c6e 0xc8c125859b0dd5 0x71c2b9852f101e)) (q (w 0x8e40cb81510d3e 0x134c222804b0c6e 0x237a025c04b043a 0x28dc2ac83c9046a) (w 0x6c40f08aad0f22 0x1fe431e86390c5a 0x6a41744151873a 0x1342f241a984ba))) (q (q (w 0x1fda026c36306ba 0x10ac04681cd047e 0x18ec286804d084e 0x544314862b0952) (w 0x143aa839d0ff2 0x9540c9876482a3 0x289c025421d84b2 0x92e1248239883a)) (q (w 0xd6c415415182a2 0x1b401585e089a7 0x16ae03785738bce 0x1e341028ab90c19) (w 0x172a2dec3d70b56 0x16f435f806d0062 0x10a40a8896506c6 0x2340e945bd8856))))) (q (q (q (q (w 0x183426b81108c0b 0x135e0608605084e 0x6a40f481c10b31 0x1914306c50d047e) (w 0x16aa33ec5e70cae 0x5442de84d7013e 0x1666096859889af 0x2bb437a813b0352)) (q (w 0x186c11f81e501be 0x1a7e03786548b57 0x17dc2d5866f027a 0x16f404f84d70d0e) (w 0x100c0a8841d0096 0x9bc556811689af 0x45c39081e0822f 0x45e556826f0ab6))) (q (q (w 0x16ae1ad83e3084d 0xac626182b10e61 0x29a447c88fd0269 0x544201826f0142) (w 0x62c12c413589ae 0x5941df41518422 0x17920c5caed0ee2 0xe743fc87cb02a6)) (q (w 0x165c416818a82a7 0xf6c21583530b22 0x7c411b426f8852 0x200411382610ad2) (w 0x29f21dfc4e30e26 0x130e1d183a5003a 0x4f433381a9077d 0x184c2f7864d0d82)))) (q (q (q (w 0x1bc215836312ca 0x9bc2618379132a 0xf3c47c85910b2e 0xf6c4b2836306a6) (w 0x267c214842b07ae 0x12c09a81530806 0x100c5344153883a 0x1e443a9415382a6)) (q (w 0x6a430686288353 0x54c04f808d0bca 0x3f431d80a90c06 0x1074025862b0ff2) (w 0x1ec04241a9873a 0xeec44f8311044e 0x8fc2cc813a80f7 0x19d40c78a0e810b))) (q (q (w 0x156c41880170222 0xbb407e83830e26 0xbaa137c5af0af6 0x5c37b811103b6) (w 0xe9417681171062 0xc7a175c32f04de 0x181c33e431f811a 0xc1498830877f)) (q (w 0x9bc1d282eb00ee 0x167c2b187d7055a 0x16ac1ed85850b22 0x109c47c899f000a) (w 0x125a001c32f06ba 0x2e422e845f0886 0x137c088827d095a 0x9be167819905b2)))))) (q (q (q (q (q (w 0x6a409a84450005 0x27c4dc40038806 0x12a433341a98c62 0x183433342eb905a) (w 0x184c037864d027a 0xbac360809f0bde 0xd4c03d84c285d7 0x23e420e839d084e)) (q (w 0x12f41e481cc80f7 0x14dc03785af02da 0x138c1c08a530e26 0xf3e2d5899f09d6) (w 0x20b42008a610849 0xc7c03d44018982 0x1bc0ab84830cae 0xa642d58445132a))) (q (q (w 0x55c1eb807a82af 0x16ac17583cf0802 0xc0d4899f11f2 0x27c20e804b026a) (w 0x92c11c840302a6 0xff41ed84288007 0x4d6037865680f7 0x179c51182210109)) (q (w 0x1e420a9c607013e 0xd742138157811a 0x23243d841a992ca 0x3141e485d70473) (w 0x45c51b874f0f22 0x23e445a88bb0b5e 0x3165348aa30362 0x23341d5424b933e)))) (q (q (q (w 0x109c47c85ad1142 0x17dc01b86be85d7 0x55c1758117146e 0x6c40f0899f013e) (w 0x78600181a90496 0x179a125c7cb0ae5 0x92c04f82eb8066 0x786001806f03c2)) (q (w 0x17bc57384a90bf1 0x259401987cb0bd2 0xe8c00e80768497 0x13ac0da87210ac6) (w 0x2341ed81cd0b22 0xcbc0dac99f0b56 0x17e218fc8f90152 0x37c07c8aed0066))) (q (q (w 0xc7c3e1809f111a 0x92e0f080030496 0x54c57389650c99 0x92c32284a9026a) (w 0x54e001806f03c2 0x6c451b81171175 0x267c34586870596 0x7864ec811782a6)) (q (w 0x87438c822d0ed9 0x1bc32c821d8b5e 0x10ac03d899f06a6 0x1ee08b81e114d2) (w 0x198416184a90d11 0x2afa08bc60b0cfe 0x78610787a909aa 0x45c0f080390ead))))) (q (q (q (q (w 0x14215807b12ca 0x17aa03dc1530006 0xc050809f0066 0xbaa03dc07b02a6) (w 0x27c001806f0352 0x127c0da411792ca 0x13ac1d182a514aa 0x2342d5899f039a)) (q (w 0x54e1ae842707b6 0x181c40380fd077d 0x54c165800300de 0x11144b280a1013e) (w 0x193203dc11700f6 0x1ec037899f018a 0x17ba062c0030072 0x27c01c81178066))) (q (q (w 0x31603d8003018a 0x10ac01c8363022d 0x4a08bc00300f6 0x1dac03681538066) (w 0x28404f87c30f5a 0xc03d80c5022e 0x3c00581528007 0x316039825a80f7)) (q (w 0x45e24e849f09b1 0xa0a9c4d30439 0xc4c22b40038806 0x8fc4ff41b5862e) (w 0x194c044866d03c3 0x130434282ab0c6e 0x226403780030d7a 0x144400186eb0096)))) (q (q (q (w 0x9f41bc89f68097 0xd2c1fd82d30e1e 0xaac1f8843b086a 0x2844256862e8113) (w 0x10ec1a5899b09b2 0xfc404484c1015a 0x14840c78126845b 0x204c0b8818b01c6)) (q (w 0x2a3c06e412795da 0xfc4056843b1336 0x19820b8c04b045a 0x1304155885310e6) (w 0x150c31586890cfe 0x18e20b8c04b02e2 0xfec4d6418b906a 0x3f4125c9e5045b))) (q (q (w 0xaac0c583f10982 0x110212dc04b02e2 0x11a453082c39556 0x24dc25884af106a) (w 0x1b0c35f843f0982 0x96e0b8825b0c62 0x20dc26e83090b1d 0x29d407781930aea)) (q (w 0x1c6c1158231045e 0x11b453084e10036 0xcbc2608a3f1016 0xb2e155862d0c7a) (w 0x9f422b84fd13ed 0xbae3a682d3095a 0x1dc1f3805b0121 0x15942e1814b029a)))))))) (q (q (q (q (q (q (q (w 0x3a417685910bae 0x11b453089e50612 0xcbc26088371016 0x1944cf8767032e) (w 0xc00282ab0596 0xc94362405b888a 0x298441b89e50612 0x18c434984c1032e)) (q (w 0x5c412d844500b6 0x1bc3bd865680b7 0x184212dc6f507e2 0x1fa437a42cb841e) (w 0x16c31d8135063f 0x83c51643a382e2 0x1bf40cb82eb055a 0x117a175c6a70d82))) (q (q (w 0x12dc190803f01b6 0x105420780dd1602 0xd2c1b084330bf2 0x144424b865705d6) (w 0x18ec36083a307e2 0x1bc025805b02e2 0x211414c8388807f 0x150c056883d0272)) (q (w 0x242c0e6404b87e2 0x1d5410780cb00b7 0x1431c818b0566 0x12c315863d0c5a) (w 0x12e01f80030c6e 0x12c4ca806d12d5 0xc31b83f10c06 0x1384409404b807e)))) (q (q (q (w 0x1374065c4091292 0x177a06dc4c10b36 0xfc03680030062 0x245c0f9815a82e3) (w 0x21b4530844100de 0x24dc25884af106a 0x150c34586870982 0x12bc161415b936a)) (q (w 0x20d44368a610962 0x65c03284c1106e 0x65c06d40658096 0x267c0ad80650d3e) (w 0x49a032c1710096 0x10c41fd88f9105a 0x12b426084d90696 0xfc44ca84f90a4e))) (q (q (w 0x36c2a188d081b7 0x36e1f889950716 0x12b422e81550a59 0x65c14c81c7106e) (w 0x1bc01885e0824f 0x49c1f889950716 0xfc44ca84fd09f2 0x12c0b8806501b6)) (q (w 0x150c12d404b807e 0xc02586eb0c76 0x1a243f4813480cb 0x12c31d86f500ca) (w 0xe2c30e896a80cb 0x1bac03283f1132a 0xfe001803f0096 0x119a025c81d0c0d))))) (q (q (q (q (w 0x20da032c4e10742 0x76c23640db8326 0x4d626081279016 0x1af415584c103c1) (w 0x1304470415b8006 0x56c336813502e3 0x1a1401c86bd0556 0x206a0adc03f0006)) (q (w 0x4d20c5c67f0c26 0xfc01c818b0556 0x150c044413582b6 0x78626089fe8113) (w 0x62c15580890cc2 0x89c09a803f0072 0x28fc0c5408982b6 0xe4260853909c2))) (q (q (w 0x2260ad8089007e 0x13044d880330be9 0xfc00180390d7a 0x1943b841358112) (w 0x8bc4d084c10e36 0xd2c0c984dc80cb 0xfec00d843314ea 0x130407e880b08da)) (q (w 0xaac118822b0ce6 0x89c08382ab03c2 0x1da4036880c82b7 0x56e113815b0cce) (w 0xfec219834b05ad 0x62e1f882ab128a 0x56c0c5806d1041 0x22401c83f100ca)))) (q (q (q (w 0x20da032c03f026a 0x15d40c9858f0966 0x11b400d80ef14ea 0x2984155832f1016) (w 0x3be118822b0982 0x4d6260822f11c1 0x130451f84a101dd 0x2243ab813502e2)) (q (w 0x267c08380050072 0x20da032c03f00ca 0x2260c9820d0d4a 0xfc036802f0bb9) (w 0xe001838500ca 0xfe115820904a9 0x1b1a001c06f0005 0x248407e40ef8a36))) (q (q (w 0x19fa0adc6c70e02 0x62e201868901fa 0x56e0ad87290a82 0x1c040f0c40301f9) (w 0x56c077851b0de2 0x1fe407e40ef8006 0x56e1ce86370c76 0x39c3d387e30dd1)) (q (w 0x286432b425b863e 0x19320adc15b04b6 0x56c36086310a96 0x13ac0e5415b81de) (w 0x1974060820f1226 0x1b1c37c86410e02 0x199a12dc0030de2 0xace336867103c2)))))) (q (q (q (q (q (w 0x3bc0ad825b0eb2 0x8bc4a240ef892a 0x96e2ab858a82b7 0x10ea161c69d0d1d) (w 0x1be2175c3f108a6 0xc175853f0f4a 0x1a7438042eb81de 0xbae077800305d6)) (q (w 0xc175869d0d8d 0x1d7a077c06f01de 0x1e9438042eb8456 0xe2e04f842a8713) (w 0x6c451743a386be 0x2a4302842a8757 0xefe060840306ba 0x1be403780030cba))) (q (q (w 0x1b1c37880030c82 0x112408843cf8006 0xd740cb88310e9a 0xeae06083aa87cf) (w 0x3bc068c06f01a1 0x102611786288803 0x1932212c3070801 0x1bc212863113de)) (q (w 0xefc34344018802 0x259c323862b0cfe 0x3bc1e7850500de 0x259c34243bf8802) (w 0xf3c2828401077e 0xf3e34e83bf81de 0x3bc1df841d01a1 0x3be201815a81a3)))) (q (q (q (w 0x26420adc35d022d 0xd0c04d43bf8182 0x14043fa440185f2 0x109647c850f03d2) (w 0x128c21282270a71 0x14f2212c673093e 0x794575822707f6 0x109621286e08863)) (q (w 0x11d2220c79d0729 0xafc32b4453890e 0x12860708acc892f 0x12f61da84190599) (w 0x70c0f581190eb1 0x130e284802f0b9e 0x1a0a269c3eb0869 0x140a26ac6810006))) (q (q (w 0x134a26bc0b5016e 0x143284503881a 0x142e745578c9e 0x1430a455b8006) (w 0xeba2b9c6170ac7 0x104449f457b8576 0x162e55085388b0b 0x254a2bdc4110af5)) (q (w 0x222430b45978822 0x166e28783b48b33 0x167e48e80051401 0x4422d5c19909b9) (w 0x2a7436788910172 0x193c18b8313110a 0x2b421d8a010c66 0xc4e2a18435081a))))) (q (q (q (q (w 0x16f62a184130869 0x10bc00683011511 0x10be1f583f306d6 0x25722e1c5431081) (w 0x170c2de8391085e 0x10444db895c885f 0x10bc2a183f115a6 0xc0413a8ae48b7b)) (q (w 0xdc4500800d0022 0xc4c4cd83748b87 0x10d4056840d0b86 0x150c21785bd0876) (w 0x10be20889b68627 0x282c08580e701b9 0x3409c80610202 0x2e4228842f02ea))) (q (q (w 0x6fc22a852903aa 0xfac01e81ab03fe 0x98c4eb897f02e6 0x87c14681831022) (w 0xc4c0e381250b02 0x201a080c5430376 0x42e08085430262 0xba430487910c0d)) (q (w 0x150c0dd89d7040a 0xc044034125915e 0x150c281810b024a 0xcdc1d841018202) (w 0x40420884390217 0x30407941018a86 0x24cc2418581120e 0x2aec08880dd0a16)))) (q (q (q (w 0x4e401a8a4f0332 0x18413d856f0072 0x3400883010376 0x4042cb8503107a) (w 0x13bc45340618a86 0x1014263853c81bb 0x326064844c8203 0x1fa092c23f078d)) (q (w 0x6aa03fc5250432 0x22f2099c12d0266 0xeba0bac4ef09f2 0x19a20d5c27704f2) (w 0x7fe33581bf800a 0x1354189c0050d05 0x9be1b0826e878f 0x10be2c485d90969))) (q (q (w 0x16da226c35b1149 0x14240de81eb0042 0x259c3f4868088a3 0x15e436786330db2) (w 0x114432785091092 0x115641986ca88a3 0x89c0f280df15d9 0x100c22a44b58a7a)) (q (w 0x1b3442a84b507f6 0x142430a86d912b6 0x114626184510da2 0x115600280030d99) (w 0xefc25ac4e71519 0x19440018556877f 0x1a7453785728987 0x149626085dc89f3))))))) (q (q (q (q (q (q (w 0x14a605b80b310b5 0x2c007882f0a49 0x172c45485dc8a4b 0x2224557882f0bb6) (w 0x2c00783330b62 0x6b2292c5250a0e 0x2c4095811d0066 0x1ea08ec1310166)) (q (w 0x118c30c412b8336 0x6b60058a6f0b6e 0x21242d88aa70bb9 0x8bc005800f091e) (w 0x12540958a788ae7 0x3c2e684610982 0x2a642d8412b8016 0x172c095861d0912))) (q (q (w 0x29bc28c86190ae6 0x6b42f081b10a0e 0x1e2c007800b0b9a 0x2cc4af88148257) (w 0x4ac31241ad8262 0x2c00785d10a4a 0x176c2848a1a8257 0x16da292c00b001e)) (q (w 0x4ac30b800b000a 0x186407785cc8ae7 0x185c08e84f90926 0x174429286250256) (w 0x3be007800b0c46 0x3bc08ecaa70b61 0x17842e88525045e 0x188c007800b0ae6)))) (q (q (q (w 0x2c01c800681df 0x2172003c0b70166 0x4c405b80b3090e 0x120402e45738a0a) (w 0x142e78573079e 0x187428280070c4a 0x188c095861701de 0x3c09880b70166)) (q (w 0x4c441440078016 0x1754285847708f6 0x3c05980b70ab6 0xe1c26b405d8016) (w 0x17602e862481df 0x7bc095c22f0bb5 0x2d40078573844e 0x2c0414f45818016))) (q (q (w 0x17602e861c853f 0x185c2dec55b0c49 0x17ae007800b0b87 0x3c2e7817501dd) (w 0x2cc05a85730016 0x15ce005800f0ba2 0xb6c3ef845d0c35 0x1c7c16942db8696)) (q (w 0x16c40cb835d09be 0x2c4005800f090a 0xa143ec4605816e 0x2c00786050b96) (w 0xc7416d84328c0b 0x104c49e830107e6 0x2c431286050c32 0xb14151850b016e))))) (q (q (q (q (w 0x171420542db8722 0x15cc16d85d08b8b 0x17ac30e850b0a52 0x3c00585cd00ba) (w 0x15ce1b8843285b7 0xc042d383030b1d 0x26c00e83490572 0x4c42ed82470e3a)) (q (w 0x3c30f860f026e 0xee41c688890016 0x3bc20286150c0a 0x202429c853d113e) (w 0x1df430c839d0166 0x11c42e6861d08de 0x174416d84bf00ba 0x160204dc00b001e))) (q (q (w 0xfec04d40ef8166 0x174425f80ef0a7a 0xb6c02e861d08de 0x3c2e1800f0016) (w 0xd141d8405d8016 0xafc077c4d10137 0x4c4312855b0baa 0x17430e800b001e)) (q (w 0xb6e15f8528848f 0xd26007800b0b79 0x91c30e82db0bd5 0xd24003405d80ba) (w 0x143c25e89fa848f 0xaec46c4349870e 0x11c620c830088df 0x97e007800b04bd)))) (q (q (q (w 0xec225ec78f0c31 0x176c2e8841315c2 0x12f4007800b00ba 0x3c00585db0ba2) (w 0x2ba4473405d840a 0xa3225ec0e7045e 0x3c00585d500ba 0x95404e807a80bb)) (q (w 0x180c1468205045e 0x2c2ed85d100ba 0x22240038247001e 0x2c00782470baa) (w 0x1761c68300800f 0x174203dc20f0f11 0x91c003859904be 0x11b2003c00f0016))) (q (q (w 0xe52123c0ed055e 0x71c038425f86fe 0xa361c8800f00e3 0xec40be83430129) (w 0xbe41a18ab682fb 0x2c00783ad059a 0x105c2384137826e 0x4dc16e87988603)) (q (w 0x2b6418083b10766 0xe1c05b80b10c4a 0x11c61a180988603 0x1862180c4610601) (w 0x4c1fd84130746 0x25c409b80330762 0x249430180390b9a 0x11841c383010b96)))))) (q (q (q (q (q (w 0xa342e7800b001e 0x4e005800f0baa 0x19623080650c49 0x9a4113811b0239) (w 0x146c0e6820504c6 0x2c0d886250a82 0x189208dc007001e 0x188a08ec61909f2)) (q (w 0x19600980650236 0x19430a80050025 0x186403086248027 0x46e1f7883a80cb) (w 0x1acc2ed88890b85 0x16f435941378a4a 0x3c0098136851b 0x12c31240138016))) (q (q (w 0x1d7a009c0070026 0x924003413795fa 0xb1402e89308603 0x2cc005800f08fe) (w 0x2d44f6405d816e 0x7842ee44f98166 0x2d400781e70a4b 0x13e430b80b30016)) (q (w 0x2c00785db047e 0x158a05ac3010c16 0x4c2ee41e7879e 0x67c0d681e689f3) (w 0x2c007855b0c46 0xb3c009861d0c4a 0x17820cfc3010c16 0x2594213806f02ae)))) (q (q (q (w 0x3c2e780b506ba 0x6b61ae81c50016 0xeba0e2c25b0339 0x4c4285805d1052) (w 0x2dc0588ad907f6 0x100c2ea83870c4a 0x13e4005800f035a 0x245a02ec00b001e)) (q (w 0x13643f780b18466 0x177421f84c101d6 0xffc05a835d0c1e 0x6b402e85cb080a) (w 0x1fba0f3c00b001e 0x14e426c8233046a 0xc0615182d684b7 0x2cc12d84bf08fe))) (q (q (w 0x2d41ae860f016e 0x1742e5840507fe 0x79c28584d70a3a 0x6b420185d5070e) (w 0x1d8202ec00b001e 0xa1416c40b58a82 0xd74005800f0b96 0x13e20f3c05d0c2a)) (q (w 0xffc52a84bf0a52 0xb5c13f82a30656 0x6b41ae860f05b2 0x79c222805d0c2a) (w 0x2c007819f0baa 0x121c282885c80bb 0x2dc05980130c3a 0x250423340b38262))))) (q (q (q (q (w 0x3bc16d40b788d2 0x1754009861d057e 0x17430981310ab6 0x1894005800f0d66) (w 0x17602e86130166 0x2c27c40b3823a 0xc5421a40ef801e 0x4c61f48434823b)) (q (w 0x67e2c485c90815 0x2c00780b30519 0x175402e80648167 0x1c005800f0166) (w 0x1761b98802801f 0xed2032c50f0255 0x2ce007827904ee 0x2cc28587710bb9))) (q (q (w 0x9dc1d840b387f6 0xed2059c0b3001e 0x9e413b80b300ca 0x25dc3af4065801e) (w 0x59427081f9028a 0x2bb426e881309b2 0x173c1ef83d90982 0x9ac2e383d70736)) (q (w 0xd74007827904ea 0x16c2095c35d084e 0x4ac508882d0072 0x176c2ee877d14f6) (w 0x9dc1da850f0a16 0xbc417e82f704f2 0x9dc1d883fb001e 0x139c1c9412b801e)))) (q (q (q (w 0x13420d6c30d016e 0x79e23d847502f6 0x16cc0fcc5a9016d 0x6ae1fd81aa84b7) (w 0x167a059c12b0165 0x9e413a85d313ee 0xbf417882f70166 0x2cc2cf412b801e)) (q (w 0x3c17e82f105ee 0x231c50e85da84d7 0xbc454087e90362 0xa3600782fd05ee) (w 0xa34483848d011d 0x71c13a827b0ba6 0xbf417882f7020e 0x156c2e9408f801e))) (q (q (w 0x2474047828d8d66 0xbf417882f70166 0xbdc17e8a11001e 0x20fa047c00f05e2) (w 0xdda16dc00f04f2 0xfe21b9c2e1006e 0xdcc24986b30ab6 0x2cc48e827704ea)) (q (w 0xbc417b82fd1422 0xb6c04785b1001e 0x23c4fb85d2811f 0x23e007827904ea) (w 0xbf405980051239 0xb6e00782f105ee 0x167a047c08f04d5 0xbdc17e80b300de))))))))) (q (q (q (q (q (q (q (q (w 0x1784135c00f05e2 0x12240f3408f811e 0xbdc13b827b0a0a 0x24740478525001e) (w 0xbf417882f70166 0x53c4314373801e 0xdcc4fb8a7a829f 0xbdc13a82fd0ba6)) (q (w 0x173c007827905e2 0x3442e9437385b6 0x177428281e70902 0xb3c13b827b03c2) (w 0x24741b982db0b9e 0xbdc0958a7b0166 0x23c00782fd05e2 0x4ae2608a3e811f))) (q (q (w 0x11fc23a80f90931 0x2474047828c84f7 0xbf417b82f10166 0x1054027408f801e) (w 0x2ce1428830809f 0x23aa146c06b0ba9 0xa8216dc43f0936 0x1ffa150c487057a)) (q (w 0x40c1c940a38146 0x16ec0e0803c8207 0x26e1a0809a857b 0x24f2178c3050525) (w 0x105c5804341881a 0x50409f81d286e7 0xfe62098a888727 0x17fc205c197139d)))) (q (q (q (w 0xbc01582270c86 0x1074395802103ca 0x1a7403685d30ec6 0x65404e82508913) (w 0x228a128c22f041e 0x145c282870301ce 0x190c2ff82510e56 0x1d6c2e989010056)) (q (w 0x10741c8869d00da 0x12661078ada84a3 0x1a7412884890cf1 0x110c04d81e684a3) (w 0x26e15f85071316 0x79c177833b0541 0xc5407942a188a6 0x3ca19dc3cb0672))) (q (q (w 0x155a1e5c37106d6 0x1cfa229c76104a2 0x14fc22944898a02 0xccc31344538cbe) (w 0x13e605a865e89af 0x226a292c19702d5 0x169c2d4858f125a 0x24f43da856e8a53)) (q (w 0x19541fd848d0762 0x138421e843f1026 0x123632f85070c0e 0x37c151877903dd) (w 0x12342adc46908ce 0x65c12b82270a0e 0x191432b86a90aae 0x12361c8864d0a4a))))) (q (q (q (q (w 0x1cf404d84fd0541 0x141c2468487057e 0x26e32683910aae 0x96e46988ef04b5) (w 0x135a0fcc1f90b05 0x155c283864d0136 0x191a04dc0a10722 0x155c04d82a1816a)) (q (w 0x194a04dc65f0722 0x26e04d848d88a6 0x1ff420b856f0769 0x20b226bc387139a) (w 0x191432885638806 0x189c2a0876309f2 0x195c32f869d0ca6 0x193404d864f105e))) (q (q (w 0x16062018aec89f3 0x100c1d3864510ee 0x193441786570982 0x193c32f869d0ca6) (w 0x13e627c86470136 0x1944283860709ad 0x193c326865f09f2 0x26e32680390136)) (q (w 0x13e62bc81e10cad 0x26c0f088490cad 0x166427c83ce8b33 0xe742ab809b059e) (w 0xfec4e143cf8cbe 0x13e61e786510ee2 0x8bc322876912e1 0x259c32384f9044e)))) (q (q (q (w 0x26c167865f070e 0x11841e786510a0e 0x16661f087dc89f3 0x26c27c85bb8c9e) (w 0x194432f82a10142 0x15e432b42a1879e 0x125428c42a18542 0x178416484171602)) (q (w 0xcfc582839b00da 0xb3c1c389c3076a 0x141c32f82a10136 0x2842dd83cf0ca2) (w 0x26c32f89670c8e 0x26e1e786510a0e 0xa86411856d1259 0x197a04dc09b0919))) (q (q (w 0x19741ce83cf8986 0x18432f445388a6 0x114e229848d8ca2 0x23b227cc58501e5) (w 0x16162588837027e 0x195a2ddc2c91441 0x16f615182bf106a 0x13620dbc1b70941)) (q (w 0x26c32e45c386ba 0x14a629480b68b8f 0x42a2e4c50f0771 0x252085c4c30676) (w 0x10b404f85e700aa 0xf3419d83d70696 0x2094329831501e6 0x24f202ac65f0216)))))) (q (q (q (q (q (w 0x1542e3410b8a0e 0xcee474894680ab 0xf3620b841901e5 0x9742a1837710ce) (w 0x148c296852705d2 0x130c30382f905e6 0x154323809b0cba 0x15bc19c83b084bb)) (q (w 0x1974261860701e6 0x1ecc2f343398136 0xce41b6836f0ca6 0x2374327834b04ba) (w 0x26c32e84c300aa 0x12fc30086a880ab 0x136439e86a884bb 0xe3404d865d0986))) (q (q (w 0xce404d865d0986 0xd2c02a84ad062e 0x140c05784f880ab 0x26c32e84c30a86) (w 0x130c1e683b0815f 0x15bc19cc09b0cba 0x26c32e84c30c0e 0x35401b804086df)) (q (w 0x13dc22f852d02aa 0x12dc3da82970642 0x68402380568083 0x11e323860705d2) (w 0x1e14021808311e5 0x97426d8183079a 0x11c29684ad0972 0x1974261838d0c0e)))) (q (q (q (w 0x1eca021c5230136 0x10c2f3804786c6 0x2bc329804106de 0x197426188dd0c9e) (w 0x10602a86470136 0x10e216809f0481 0x79a02bc04107ae 0x195c28582bf0886)) (q (w 0x130c1ce825d016e 0xbe4167809b0cba 0x19641dd858f0b4e 0xd4c3e384e70c92) (w 0xfb4327805706b6 0x14a432b40578082 0xfdc3da843d0886 0xe7432c86490722))) (q (q (w 0x130c12e841d059e 0xd4c1ad809b0cba 0xa642b782e08107 0x20c02140af939a) (w 0x130c057864f07ae 0x15c04d865d0c0e 0x194a020c04100aa 0x1974261804100c2)) (q (w 0x130a020c6470136 0x191c04d865d00c2 0x39c4878aec8087 0x26c32e84c30c8a) (w 0x130c15d833880ab 0x15e177809b0cba 0x1384113850f0ab5 0x20b4409853d0c8a))))) (q (q (q (q (w 0x20e04d865d0986 0x19742618b0511b9 0x107c1ca40af8136 0x234c12d8a5509ce) (w 0x29541868398816f 0x2dc211842109b2 0x193c04183ff080a 0x19643248057015e)) (q (w 0x189c22282cf073a 0x10424186570922 0x130c12e80430ca6 0x14da020c09b0cba) (w 0x96c2708905016e 0x9742614043916e 0x119a02bc09b0cba 0xde427383af0546))) (q (q (w 0x120c0bd847a8107 0x134428582bf0886 0x256412040b7899e 0x26c32e84c3121e) (w 0x108c40940d58082 0x10c12684dd09c2 0x195c3278a9f08ce 0xa8c15d82bf015e)) (q (w 0x130c1ce86590c92 0x15c0208445059e 0x194c06a809b0cba 0x156c24b83b08087) (w 0x138432284130a1e 0x14f429b8227045e 0x143c48881ee815f 0x89c11780df0c8a)))) (q (q (q (w 0xafc32b8a9f08da 0x2bc1fd83b10546 0x130c02080570086 0x130a020c09b0cba) (w 0x197402086550b7a 0x3fc04740418136 0x19743be84c28087 0x181c4b540578136)) (q (w 0x26c32e84c3071e 0x15401c8626815f 0xed439e850f0cae 0x26c32e80af0986) (w 0x69409d40418082 0x2be13f87ec80ab 0x356202834d084d 0x3ac22680b10ebd))) (q (q (w 0x4ee260843f0b0a 0x269a0aac2c91365 0x10432f417b8a1e 0x69603685e08343) (w 0x12f4120c4530c8d 0x189c51086570c8a 0x694017802302aa 0xb1c0d2424d870e)) (q (w 0x179c48783a2834b 0x1b42f0802b0046 0x6961268653034a 0xf52126c1a10c99) (w 0x1004166425b95ae 0x49407c81c10386 0x976446823f0ed6 0x295214bc92d11e1))))))) (q (q (q (q (q (q (w 0x1aa41ae81010276 0x227c32b86590c92 0xa6611783c28277 0x8bc15dc4c10b15) (w 0x5fe0bf84d0858f 0x2582170c4031545 0xb7619f83b505ba 0x140415186ef03dd)) (q (w 0x1a5a190c3b30762 0x15aa19cc6b50006 0x1f121a6c50d0592 0xd140bf4353871a) (w 0xdbe1fa852c82ff 0x1ac0de8865011d 0xe8e002863486ef 0x1437243af8c66))) (q (q (w 0xa142ae43cd8dae 0x100603682f687ef 0x10f61f483ef0271 0x113610f854313a1) (w 0xfe01f8a970ebd 0x1df2229c4e50f25 0x181c53b445f858a 0x12461f88ad288f7)) (q (w 0x27ea24bc3f1101d 0x105c08544b98826 0x2ae40e80aa8217 0x10ba03fc23b00fd) (w 0xa14081442f893a 0x9ee286827a8207 0x5620a9c0a102a5 0x41c13741598142)))) (q (q (q (w 0x19ac4f1868284df 0x170417d84ec893b 0xa3c06b82f485f7 0x166c2ed428f8886) (w 0x1b3a13bc27704f2 0xbd636e8279800a 0x1cea189c3130d01 0x134628584430906)) (q (w 0x476209811d1081 0xfe63be802307f1 0x13de00280030da1 0x13e632180030c65) (w 0xbc616b82f105a9 0x4c2293c0050db1 0xe9c3814131881e 0x94429343a79092))) (q (q (w 0x94436c455b8dce 0x15ae151877c8abb 0x1c0c43580330bfd 0xccc2bc872b0d92) (w 0x10742ad85070ec2 0x224c1cb43338c86 0xdec1fd82cf074e 0x6540b543a78aba)) (q (w 0x174a0cac09d0666 0x17fc015855b80d6 0x101c3a54195832a 0x13161bd84c50ee6) (w 0xf5c4c28a930319 0x12041cb872504fa 0x1cc26287030886 0x1bec1bd86ab0e12))))) (q (q (q (q (w 0x197c0d883a7133a 0x15741bd8a8d032a 0x210419b8014831b 0x42e3be810b023a) (w 0xfec38789c70e05 0x1b641bd8315086a 0x42c37386c904a2 0x1c0c55d8678823b)) (q (w 0x28e437d85150ec6 0xdac056888307ae 0x94436c811d002a 0x1b9c19980530d92) (w 0x27d432f40538216 0x1a441ba818103b2 0x1b9c31286c9031a 0x14c17982f90216))) (q (q (w 0x14c16f851a80a7 0x14c3b1867880a7 0x1b9c4e486d880a7 0x105400a83ef0216) (w 0x14c21d8439081e 0x8bc24c833280a7 0x42e20e80530e56 0x174a08ec0e7058d)) (q (w 0x7940e181818042 0x142424c822703d2 0x14c395810b0cf2 0x602085c333083a) (w 0x14240de81eb00d6 0x19e20c0c10b0136 0x42c04d8181032a 0x14e029841d0e56)))) (q (q (q (w 0x225a085c0e70e29 0x12843c941818386 0x65601585d2831b 0xb1e0de806b104d) (w 0xb7e1be837f07a5 0xe52179c06b1201 0x35416fc39905be 0x1b2400c8709062b)) (q (w 0x2962199c06f0db2 0x1b9c19986f30826 0xcce03786d9000a 0xcde196888314f1) (w 0xae21bdc1bd0eed 0x16cc2b885a90e72 0xa1414383371466 0xf7c53989bb05ae))) (q (q (w 0x1435a870907b2 0x1bca19bc5ff0d92 0xdec33c83370efa 0xccc0ca80230042) (w 0xbcc32181c70062 0x1437380190012 0xfa004c06f0db2 0x284202818502a2)) (q (w 0x242ad403f92a2 0xbce1f086d88013 0x7e2199c88309b9 0x159403c43379556) (w 0xdf41bf82ed141e 0x69432743a789d6 0x694059864e87a7 0x10432681bb0ca6)))))) (q (q (q (q (q (w 0x197c04d865d0986 0x1041f3864c8167 0x15c32f43d98cbe 0x15c15187ce80af) (w 0x194c32f80410c9a 0xf4c059864707b2 0x197c04d865d0986 0x197c0d284c280af)) (q (w 0xf9e04d865d0167 0xa1412088310ca5 0x90632f80410c9a 0x195a24cc47b0985) (w 0xf643298499113a 0x15c322865f0482 0x130c1e9809b0cba 0x15e32f809b0cba))) (q (q (w 0x1972120c50514ad 0x194c32f809b0932 0xfc05088b487a7 0x196432f80410c9a) (w 0xfe1e9864f0c92 0x7940e180ff0355 0x181c286823f024a 0x68432685571086)) (q (w 0xf4c327803f0c8e 0xfe04d865d0166 0xa8c13d817f0771 0x9141ae86550fbe) (w 0x27e40f2878109fe 0x130c32681a50c9e 0x1974286865f0082 0xfc31380f90136)))) (q (q (q (w 0xfc23d8652807f 0xfe04d865d079e 0x1aa454f82270641 0x195c209877d0546) (w 0x247a0bfc50f007e 0x7bc409850107f6 0x11b423380df09c2 0xfc354850f0cae)) (q (w 0x194c1fd89508357 0x5fe1c8855702fe 0x5fc1c883b10aad 0x2a7c11381aa82ff) (w 0x195c2ab817f0546 0x193a0bfc391007e 0x19740bf80b38166 0xe0c03b417f8136))) (q (q (w 0x260438785650036 0x1de1aa842305da 0x26c32e83e10165 0x1240228a868167) (w 0x179c20186510132 0x10a421683fb06be 0x191c11f803f0166 0x412022c2cf02fe)) (q (w 0x21ec1dc802504ba 0x26428783d103ca 0x5fc323803f047e 0x6ac1fd812e8357) (w 0xe0403b41ab859e 0x109c387884f0196 0x195c0eb86490cb2 0x6ac3288045007e))))) (q (q (q (q (w 0x2cc0d586510806 0xf4448f403f849a 0x194c0dd865e808b 0xfe0bf8647007e) (w 0x1de275837f00f1 0x9fc14380e50541 0x192432c839905be 0x354213803f0c8a)) (q (w 0x193c1ae805707c2 0x15e12686530c4e 0x15a059c0170221 0x2a6c22b405787ce) (w 0x1aa4285844308ea 0x138c05740cb897e 0x32c52a80af8a72 0x6943278649088a))) (q (q (w 0xe9a065c35d113e 0x195425787cd0962 0xfc32286490cb2 0x193406a864f073a) (w 0x2bc09d417f834a 0x5fc06584850d52 0x193c02b803f0c8a 0x68432681a501aa)) (q (w 0xd4a057c4ad0ca6 0x37c07981dd035e 0x11d423b84b7058a 0x142c22184850196) (w 0xfdc25f86a90caa 0x197c057835d09b2 0x193c02b803f0c8a 0x68432681a501aa)))) (q (q (q (w 0x9fc41840578ca6 0x5143f7842f015f 0xffc29a8a7909b2 0x192406a835d084e) (w 0x8d411981a10c9a 0x15c329803f0c8a 0x193c1f081a50c9e 0x197202bc653034a)) (q (w 0x15e02b809b079e 0x15a065c5a10521 0x197432f84c30efa 0x5140e240f38136) (w 0x26b209dc4d909ba 0x104c07982c5104a 0x197c04d865d0986 0x121422b417f80ae))) (q (q (w 0xdd413783170c4e 0x1f44221827d0bce 0x10cc151817f05a6 0x19340d2864f0826) (w 0x130c16288250082 0x197c079809b0cba 0x19c1a941a180ae 0x10cc0d083cb13c2)) (q (w 0x5fc16987d10886 0xb1432788250826 0x130c32681a50a16 0x15c01f865f0082) (w 0x3cc151809b0cba 0x49c24686468083 0x119c27085390dfe 0xa8c02086570d52)))))))) (q (q (q (q (q (q (w 0xfc322805701e6 0x1842388a14807f 0x15e1a186208083 0x14dc1098329141d) (w 0xdf418287910e26 0x109c3e3839909c6 0xac146409b87c2 0x10a404f85f301e7)) (q (w 0x98a093c6db07c2 0x24720bfc21f0a82 0xfa0d0c83d151e 0xfcc48e41a5842e) (w 0x87c01f41ab87d6 0x39c2298538838b 0x65c12b41ef845e 0x9160508524842f))) (q (q (w 0x9361a08a5b0019 0x9e212eca97052d 0x294c50742638006 0x55404742798e26) (w 0xa5e15b881284f7 0x14ca0dbc1b9036d 0xa864f981831462 0x5ba15bc5270dcd)) (q (w 0x8d44a1416f9192 0xca6018808e862f 0xc9c216434380d6 0xe42f6808e86ab) (w 0xd1c049435f8062 0x840f24093812e 0x1b7c00286d0868f 0xe0e004803e8703)))) (q (q (q (w 0x1b7a1e5c56f0771 0x115436d43cf89ee 0xf6628784d687a7 0x8da131c2630db9) (w 0x1bca11bc57f0b2a 0x24ac0c443e780a6 0x19ac53786788313 0x2b741da4453800a)) (q (w 0xde44e0445786ba 0x199c229866d08ae 0x1414002866b105e 0x9da229c8490cde) (w 0x3c1c3815500da 0x115e229866904ef 0x115c33580d10cf1 0x19a441785791092))) (q (q (w 0x14c4ad845388a6 0x87e10f800888af 0x5ea236c82f01a1 0x11c628288190f3e) (w 0x9ec04780ff0f01 0x114213dc45308e2 0x1aec364800501a2 0x6cc103879688e3)) (q (w 0x3443f4868288ef 0x115c13d824108a2 0x90622988490af2 0x1b743b180d10a91) (w 0x115c13d84510482 0x906424857908a6 0x9041df854f0db9 0x15e4229827b08e2))))) (q (q (q (q (w 0x10c0f242419092 0x114c120823f0302 0x11b41d74043905e 0x212402186430c6a) (w 0xfa021c27b0af2 0x114c021818186ee 0x2d416586848087 0x1b6c41786bd050a)) (q (w 0x18dc37486f3000a 0xf9a120c377007e 0x20bc13b86db01a2 0x15e422982410d9a) (w 0x10e02184571092 0xea2120c3fd160d 0xf9a13bc075055a 0x78a13dc50512ce))) (q (q (w 0x75c33181df036e 0x104c0208434836f 0x34434040418efa 0x14540208683000a) (w 0xf9c34287291162 0x15e41138043045e 0x1204068404184f6 0x143668519090e)) (q (w 0x1fbc39942cb8a0a 0x132426387f30ebe 0x14ec29e84e10a3e 0xdde0eb86631272) (w 0x131c3f787f314d5 0x14f4270851f0992 0x28141fd89390a76 0x121c24086bd0dd2)))) (q (q (q (w 0x10c37681d70cc6 0x141416586db0a32 0x18dc342819704a6 0x9ec003857907ce) (w 0x1942cf40418082 0xfcc1f8800d0022 0x9ee015808e80cb 0x106020899307cd)) (q (w 0x263c036815504e9 0x11b434142cb870e 0xb2e2bc80070596 0x18ac1feca0d0085) (w 0x9aa229c6870af2 0xfc1da82c900d6 0x14341850508a6 0xed63e6867e84d7))) (q (q (w 0x9ac1bc84fd13d6 0x10402181d707c2 0x1434185790d0e 0x1a44165868104d7) (w 0x1a0c1c3833e8597 0xfb41fa80d1118e 0x15e4282826b0d02 0x211c34882cb105e)) (q (w 0x1b4047426b8a0a 0x114e1c381550597 0x2437d8a0d007d 0x14144b388490c86) (w 0x9ae13585790086 0x115e00280d10d9d 0x18e2236c2c511b1 0x15e413580430a4a)))))) (q (q (q (q (q (w 0x11c6020826b0142 0x11c214cc2990be1 0xff401f44719092 0x15e432184710012) (w 0x18c414286328013 0x11ee44f875e87fb 0x65c02087bb0085 0x118c319448184d6)) (q (w 0x9ac02085790902 0x65c0b5804288c7 0x9ac05085790c62 0xfa020c4630082) (w 0x114c020416b8756 0x1bc0b586348757 0x9ac020844501a2 0x11c42bc83ab0086))) (q (q (w 0x23a004c82f0012 0x1712020c011001a 0x148c2cf40438a3e 0x6dc27480c282d7) (w 0xfd402040c383be 0x124421d41b787da 0xf54031827484d7 0xdb402043ab8736)) (q (w 0x118e13f8a0e87ab 0x11c635c80050d75 0x31e25880c711d9 0x96e29183ed04b5) (w 0x10f41b5804f0075 0xe6a1b5c4350872 0x10f621e84399602 0x125421e841506d5)))) (q (q (q (w 0x145c09884f30a36 0x151400480050c66 0x151428b436b859e 0xdae1b586350a0e) (w 0x255421a89df0c85 0x10562a2836b0c62 0x105620a8413075d 0x1054098811b0271)) (q (w 0x15141b5863112aa 0x4c6037803e8237 0x1a821b5c0b50c85 0x78431884158062) (w 0x2431d811b0c6e 0x46e1b58635075e 0xeaa1b5c3030271 0x25a431443ab8e8e))) (q (q (w 0xf2c1c785b0887b 0xbbc17c83450c06 0x143c0f38475069a 0x13f439e41e7857e) (w 0x55c21e41e783ce 0x89c25242ef8d42 0x18ec04c84c108ce 0xec428582a300ae)) (q (w 0xfa17cc3fb0766 0x2594213806f05de 0x1054318835d05f2 0x1427c42ef870e) (w 0xec4014893485f3 0x1372014c91f15d6 0x1b4a1a2c4c911b6 0xe121e5c7090006))))) (q (q (q (w 0x18541ce83d3089a 0x11d6002843d8006 0xa0c059818f04f1 0xcb434c85531062) (w 0xe941d482410e82 0x9dc00283390796 0x9062018939155a 0x63c08688f70ebd)) (q (w 0xa0c0598017030e 0x1419c83cb1062 0x2ce19784031272 0x2cc06283db0d31) (w 0xce41e5832f0152 0x9042018939000a 0x55c4b240b388ea 0x10f4201803f0152))) (w 0xbc2db418f800a 0x1405982f9031e 0x167 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139102516093015),(2,712789),(3,1573027),(4,2040039),(6,119860593524871),(7,163),(8,119860593524883),(9,1335399),(10,138553096519884),(19,122059146903687),(20,1035949974515802280),(30,102266259734690),(31,1474612),(32,14631420108),(33,304565289740626086699383488578),(34,122060220645559),(35,6510256145),(37,139101174259764),(38,92365486956584),(39,15101190279),(40,69823399128548118870745222),(41,16913473761),(42,8523265061248117956753),(43,126457260597391),(45,35738154868783),(46,1013430876867469457),(48,139103322169537),(50,9335065932723857768513),(51,100067639189659),(52,14161494171),(56,14228275253),(59,10256777061285279285303),(60,10256777048639016419346),(61,46733808115765),(63,1139516821147631763),(65,9076798001587258450003),(66,8523265060148270612625),(68,463906499304243245),(71,1196166),(73,13893091482),(77,32040113311523071429369909),(81,436884902009708561),(82,106115691282594),(83,51131653275696),(84,53332488675401),(85,1139547610023469237),(86,140752589652175),(87,53332018831433),(88,7382458423),(89,76473081355648603488067639),(90,139104932782273),(91,1076486219453022409),(97,262473816398949775843290062870),(98,14647106643980540108804),(99,56631627259949),(100,486444291670253573),(101,14647165196274395291652),(102,88255311515560969450618884),(103,10773348923201055662084),(104,9335079439123485098071),(106,53332488609865),(109,59380540645421),(110,16846086342),(117,56631425949743),(119,1884323),(120,10847144907794660253702),(121,117659892064342),(126,56631157776457),(128,6510207038),(129,454914145604149284),(130,1035923583082487942),(133,463909248217456662),(137,1035941177416278183),(138,33551491928950896100589612),(139,876624),(141,136902151045160),(142,56629211357225),(146,118210453495986),(147,8265105214854247661653),(149,56631426211913),(151,53332622934089),(152,1744948),(153,102816216842384),(154,463918595274448951),(155,17614197995914661580137761797780652076),(156,981897982156013608),(157,272378848128770762209541554192),(158,436896996302168105),(167,1031448572636569773),(168,35737148137504),(169,32040113293504824629272631),(170,127008023134343),(171,51130982113313),(172,3911146644472561418305),(173,7181443145),(179,30239925592079),(181,9335183022465476051148),(183,4058562949632722518030),(184,56630687899710),(186,16846086206),(189,118209782268051),(190,999917325112180870),(191,1139547607875961013),(192,15503646772),(194,35737282355232),(196,262472608284849956900842151968),(197,8486403099391494381632),(198,17613609744133712887074324208645455876),(202,16912629905),(207,2150173131189928875084352686768172),(208,77380587521265141942919254),(210,1031430430090666036),(212,436900845800841269),(213,9335065932723589333078),(214,54168272163193785303233014398313930824),(218,1044961022799651021),(219,139103053717710),(221,139103321989303),(223,116560447070262),(226,139101174472756),(228,123159597596768),(236,1153027620096721041),(240,56631359103049),(242,12752183462),(243,70126220901794979031351336),(246,135252682399925),(247,495452588222111785),(250,33539064520742),(252,18279035132505850278052481566780014636),(253,1153027619291496610),(254,999918976862666894),(255,117661972742198),(256,16712007895),(257,423386197419933718),(267,35738288988192),(269,1139514621721690274),(270,262470492037476332793661677600),(271,12953559221),(274,32038969460250520578236422),(278,123709822853201),(283,32038895686787773938122796),(284,7248207919),(286,1008898681212649512),(289,105015642783906),(290,53330676473897),(291,495452588758982663),(293,8302025685566835138601),(294,9076811512392852275335),(295,76473782453498052925169697),(296,16711950549),(301,626464763342024317485643481222),(302,14610298741269679587360),(303,6174711827),(305,1139536064412590180),(309,9445872500154033619028),(311,1117018606568546321),(313,216060880781411),(314,108312768168070),(316,262471701406049335886882463788),(317,1196177),(320,454914145067278348),(326,117659891974230),(327,70126220964851422269448361),(328,11953940561512800755716),(329,11953940565911115702276),(330,1013427028241260745),(331,6912983110),(332,64078381538763922316124201),(334,116561924391109),(335,8043739796121383928005),(336,77378373362475009715904553),(344,56631627538511),(345,8486511190186302038070),(346,12027664488512367419398),(347,16913187028),(348,12027736550504854511622),(349,6912720934),(350,9076667379610174193826),(353,9335065928324065722432),(355,1107994922022510754),(357,1745030),(358,1035941177416278150),(360,418870503634559024),(365,463926291318824992),(366,1108013616874578130),(367,3911124121526622298118),(368,53332153065504),(372,1139516821281816738),(373,2150158270771006118245676999884844),(374,15053020595190753755202),(375,968391029148098600),(376,11953940565910914383876),(377,138552692973661),(378,125358688600164),(379,113810326306950),(380,92367097618472),(381,2474706541639984282934696663859250),(382,120407396073606),(383,4362510353),(384,13355319369),(387,53332153016385),(391,1639370194458222636),(392,50583642497050),(393,117661972824128),(394,3911146643373519609862),(395,56628540227631),(398,130307229204685),(399,8486529150700889743401),(400,74357129229046807056466023),(402,5839134799),(404,1646738),(407,5839118409),(409,1134986278317195305),(410,10810269458237556883522),(411,18279035132505850278052481567249776684),(412,66526292639811),(413,463924641380319239),(414,140752589545662),(415,135254360342735),(416,135255031505111),(417,1646773),(418,8187936815),(419,12752183431),(420,8486470664937690030214),(422,8560329705974398378119),(425,9335160511064878801074),(426,436901396831920160),(431,14430052535),(436,110513804017680),(437,981897979739349032),(439,9335178530960543686844),(441,8449613206687674122437),(443,262473817173762570384423968816),(445,118209782390950),(448,126458200227942),(449,2064436),(450,1139537711398125655),(452,9150620954451709190217),(453,53332622835729),(457,3557171245),(463,1182075622925828064756018407485030130214281220),(465,117659019157544),(467,2150148369366570327995353840148524),(469,5071152112789361035928789392629922),(471,117661972627496),(472,14899929286),(474,60453374985369908807352384),(475,123709488226505),(479,454910296507981865),(480,1040437629076996258),(481,436884902143926289),(483,1139528366354800704),(484,1819512527668027438),(485,66527634841684),(486,136353804877944),(487,1139537163924217958),(488,14161526967),(489,1139533865389334624),(490,1013429776953229513),(492,9335020892328396513442),(499,16913473632),(507,486444291267928137),(508,1013428127484412066),(510,7822320299544079278120),(512,117111881220230),(516,819747495520755752),(517,35738288988177),(522,117111478616104),(525,136905774383158),(530,7181353014),(535,4021840609816753848364),(536,118209782268014),(540,8449599697538059485390),(544,50583239622709),(550,1139534413736353954),(552,136903426236500),(553,15503909077),(554,1139533859148005463),(555,9335079431974511476823),(556,9445872513899271299292),(559,127008694264015),(561,17614096571487847391846150227083321388),(562,8187789359),(566,15503909071),(567,14430101705),(568,117661972889672),(571,454899300452180009),(572,8560329682331609342039),(573,2150175601931556113567875984637996),(574,55531042119757),(580,135255031472307),(584,1139534415615606868),(587,1139532216055480416),(589,56631426015279),(590,7896071254737473208368),(592,2150098843603716459575852614696964),(595,53332018733109),(596,12281765982),(597,3726679202636424126496),(602,55531981676617),(604,123709488275639),(605,8486258930326677561384),(606,968330549096013865),(615,16040902862),(616,1040457422434017446),(617,1153060607929073883),(618,9335016377178527531072),(632,15235268791),(636,756671263690883112),(641,1153060607929049303),(649,53332488618049),(660,18279035132505850683916883285152170050),(677,463906499438485545),(678,30225949719762040749342724),(680,1769950938648330244),(681,1787965337157812228),(682,50583239565348),(684,1823994134176776196),(687,47832917008403),(689,463924093772029993),(690,3350807),(692,869296994543485073),(693,15101255751),(694,3252517),(695,8043748802220925706402),(696,3350821),(697,1013431976714674321),(699,633901773896041289189075361833),(701,9076811512392852299977),(702,3350823),(703,1769972931565568044),(704,56631359103014),(705,1783483730447679532),(706,6913040429),(707,1819512527466643500),(708,1842030525603495980),(709,60480052248614),(711,14499618272979467206722),(712,14794766178158820032578),(715,1153045214095073481),(716,53332018798624),(718,35737819324457),(719,981902380739707084),(720,3252549),(721,3318085),(722,16845824094),(724,3252551),(725,60478508572689),(727,14942340130748496445506),(729,14610298737421724516418),(730,224307217989731),(731,12147802196),(732,222108194734179),(733,1040449725718257799),(735,3318097),(737,60480388079689),(738,262472306053458114634320543810),(740,999917328870719671),(742,109960961769544),(745,16912629894),(746,117657543163990),(747,32946918338680239438708780),(751,123155101302880),(753,8560320698774942449828),(765,50583239729157),(768,1071983720276877513),(799,35738154827793),(805,262463237818372264577114382342),(813,1040435979809603753),(817,1491011),(818,9335169515514951745656),(829,16510574807),(838,4027015221),(842,9113736533434378551460),(844,980480550969006219568494362665),(846,139104932864213),(848,117109263745064),(849,1107986125593821247),(854,53330676531217),(857,136349240836216),(859,59378527240209),(874,9335115471767988977758),(895,67077591801911),(899,9150454357554480742416),(901,35737685041193),(903,463922444504809545),(904,67074370428967),(905,6308913214),(907,144296340263207871467024375518977994047492),(908,1819512527936528430),(909,8188125246),(913,34088551882774),(915,119859049816219),(918,1153060609405583580),(919,869296994543542434),(922,252563948965760251819355848708),(923,927845989125062799),(926,127008023134409),(927,135255031472338),(928,60479448473622),(929,53332153073696),(930,7248404528),(932,67076518060087),(935,3691421732),(939,109956800512052),(940,16712007863),(942,6912868400),(943,262470492037476332793191841836),(945,17181909175),(952,6912983102),(954,968389382095954055),(956,135254360244403),(958,15101255878),(959,74355690216328037239808073),(961,6308741171),(962,9335052421375286984858),(963,12751888526),(964,46733808074805),(967,53330676514871),(968,4026982453),(969,35737819299878),(970,35737819324454),(976,108307264643142),(977,51681409032214),(978,56631627538505),(980,35737685065760),(981,2150190453584585897409895756611588),(983,32989040255012),(984,7248150575),(985,53332018855953),(986,9335097462319832735945),(987,9335097462319832735908),(988,34088551882790),(990,463926291520200745),(992,454892702644117542),(995,6510256210),(996,8412616123095850721344),(998,454914145604223049),(999,55531042054214),(1001,8412616117598292582454),(1002,103366375415972),(1003,6510157894),(1006,53332488560672),(1008,6510256196),(1010,109960827248721),(1011,9335097462319832506541),(1012,55529699713065),(1013,53332622876704),(1015,32946955232168386186657838),(1016,35737685008416),(1020,963862685744357416),(1021,14899372174),(1025,123709823836368),(1026,1013430876867518663),(1027,1153060605781156002),(1032,1153060604975915181),(1033,8188125278),(1035,1108009218089869510),(1037,1139534413736255650),(1039,114912320364612),(1046,56631157514281),(1048,6510157892),(1050,6913040454),(1051,7248601136),(1052,67627347927110),(1054,1153060607928934601),(1056,140752589611216),(1057,53332622876745),(1061,4899504145),(1064,77380587633863378091868322),(1065,495452588557656105),(1066,126458065182804),(1068,1108013067185963143),(1070,9076843046387410387110),(1071,70126220356796744439488534),(1072,123709756727494),(1074,127005875388551),(1076,135252212621487),(1078,60480052568102),(1079,127006345191605),(1080,67077122302031),(1082,2150098843603716500108249126813702),(1084,382838957232398341),(1086,120407396073617),(1087,4058747614811375722537),(1088,56630956449865),(1089,138548129177641),(1090,954842291477291049),(1091,140754200338601),(1093,824219211861114943),(1094,12953510054),(1095,1130533264211607716),(1097,1135032463845400645),(1098,17614360274996717775038350706438455300),(1102,56631627276329),(1103,6510305342),(1104,15053020599039849799746),(1109,35738154770464),(1110,15052980062794107363376),(1113,118210453495989),(1114,6510305312),(1115,53332421550112),(1116,9335047913926496157736),(1119,463924642386993193),(1120,463926291654434857),(1121,1139527817807634633),(1122,1117015317564457080),(1124,3691388975),(1125,1153060607929000143),(1126,6912958551),(1129,53332018831392),(1130,7248601168),(1132,14430101702),(1133,8187682863),(1135,6308741167),(1146,98531217821736868141146118),(1148,876638),(1150,6308765755),(1151,6510329873),(1156,118210252169397),(1162,14429184071),(1163,7382483003),(1164,127008492937417),(1165,262473513614020486333089488900),(1166,981902380337037398),(1169,1117010918779699320),(1170,463926290647785513),(1172,999917322159054886),(1173,14942340134597927993410),(1174,14610298741271156064322),(1175,1004420928095387712),(1177,609136625549358428175966994566),(1179,59380540940329),(1180,6308716599),(1184,12027664488512367419431),(1189,9335169517714511872120),(1190,727939875633203098366972854311),(1192,53332622876737),(1194,140752589545673),(1195,139104933036257),(1196,53332622712849),(1197,139104932864183),(1201,130298906689604),(1202,53332622778400),(1203,139104933036225),(1204,14429905031),(1206,136905708314825),(1207,53332488224785),(1209,9076834030390317572230),(1210,1121522765482492051),(1212,1044961022799544357),(1213,9335178527112722612397),(1214,9335178522162772713645),(1217,454917444138770437),(1219,135254360367302),(1220,59380138057776),(1223,120960709206212),(1224,454917444139032612),(1227,55531511914569),(1228,6376087637),(1229,1153060607123661005),(1231,67),(1232,35737819324438),(1233,696387),(1234,60478038867985),(1235,135252212498579),(1236,53330676473909),(1238,123709958094929),(1239,35737685041184),(1244,110512193208336),(1246,140750441807935),(1249,136904097587413),(1250,74357498236005669179801735),(1253,4362510386),(1254,1139528917520589001),(1257,1139534415682830529),(1258,16846143703),(1259,1153060607928934588),(1260,4362526773),(1261,35738289143825),(1262,123709488177287),(1265,35738154885168),(1266,60478508769321),(1267,14899429439),(1268,127008023060627),(1270,968378385771675814),(1271,53330676457513),(1272,53330676531260),(1274,12684025909),(1277,122060220833975),(1278,136904567234743),(1281,15053034108739421585474),(1282,127008492937378),(1283,549493036716564530),(1284,3557138473),(1286,55529028624425),(1294,139104932602039),(1295,13355507813),(1298,106115624304689),(1301,14966276199),(1309,463901001544704022),(1310,1153060606586691772),(1312,32946918338681888840368172),(1314,6644531285),(1315,14228553863),(1316,55530907869257),(1318,2231334957556714215150181918539817),(1320,5369094183),(1322,33249149793584996378312770),(1324,14899929223),(1327,1040455223679312073),(1328,7382720599),(1330,12013019189),(1334,252559716987521837668862312452),(1335,139104932864215),(1336,8412679160296561352741),(1338,262460819745340580137078677510),(1339,127008694263970),(1340,60479649685552),(1341,1008926177124515936),(1343,122060220588179),(1344,55528894382121),(1346,60477233561645),(1349,8188166223),(1350,55531042127945),(1351,140754468741339),(1355,53331481927712),(1358,55528894365737),(1359,6912786494),(1360,67627347927078),(1362,3800484190580187258921),(1363,463904850171043881),(1364,56631358988336),(1365,7382507579),(1366,51682885427219),(1367,136904567349449),(1368,6375989296),(1370,140754200338633),(1373,56628540211241),(1374,97313691721769),(1376,60479649480721),(1377,1013431976714641553),(1380,15503646892),(1381,122059683774609),(1383,60480052510758),(1384,123708951216273),(1389,35738289143849),(1391,51681207705638),(1394,1139534415213011140),(1398,6912983078),(1399,127006345191593),(1400,35738289143853),(1401,60478508638253),(1402,7382630445),(1403,76473782579684615069892796),(1405,262474118076930293647676858374),(1407,1819512527936544812),(1408,1031444175731146949),(1409,30240126918697),(1412,6107619350),(1413,2150175606465544500002193808932908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10020c7c149106d 0x1ea401f4241809e 0xdc42f9809d00de 0x1bc120891c80df) (w 0xfc421986170776 0x1a0c203819707f6 0x101c373406f880e 0xfc44e9806e8483)) (q (w 0xfa037c3fb0482 0x75401f40d381a6 0x7b60f6803e83ab 0xfa035c06b007d) (w 0x35c01f41bd837a 0x36606c803e81af 0xfa111c223007d 0x71c03342418faa))) (q (q (w 0x9de408803e80cf 0xfa10dc21b007d 0x242401f428390d2 0xdc6459803e865b) (w 0x291a1ddc5b7007d 0x2ac01f4401838e 0x71e0e383848157 0xfa1c2c86f007d)) (q (w 0xa3c01f443d889a 0xdee1bd803e851f 0xfa163c2c7007d 0x49c01f43438686) (w 0xa36146803e824f 0xfa079c0f3007d 0x87c01f417f82fe 0x1b5c00486d0807f)))) (q (q (q (w 0x1136018828c843f 0x5ae056816b0a55 0x11d62a189550355 0x150c03b82270679) (w 0x9fc1be82ed0aca 0x1aec34d8399072a 0xf5c0d5832308ea 0x6ec36586e103fe)) (q (w 0x1dc05681a080ef 0x275c0b541a18a86 0x24720b5c543038a 0x150c0568435081e) (w 0x12d4225432380ee 0x1aec3658263050a 0x150c29784ad0342 0x14bc19184b700ee))) (q (q (w 0x5ac4fa80770a86 0x1de0dd81ff00ee 0xcc42e2416b856e 0xc8e43c81d28343) (w 0x21d2198c51104dd 0xfec3b8433d8466 0x6ec373444b886a 0x2b402044758db6)) (q (w 0x2172240c54313ae 0x1b7a243c48b01f2 0xf52245c21f000a 0x1284087436786ce) (w 0x205c12d870287ab 0x103430e8387049a 0x13bc1d5424d94be 0x297c206861d049a))))) (q (q (q (q (w 0x184381424d870e 0x93402043ab8d12 0x9361c38295076e 0x3214ac3870529) (w 0x9d416083b710c2 0xe1c03680130736 0x42006c295049a 0x341f783e9076e)) (q (w 0x104452c82f68023 0xfbc1f4800f0082 0x15ba006c011001a 0xea2008c3eb07e6) (w 0x1362009c20310be 0x152c340424d860a 0x77427488be84eb 0x39c35c82ab052b))) (q (q (w 0x25541b3826a85ef 0x2cc35c826b951e 0x8bc3408543060b 0x1b4418286ca87d3) (w 0x1352182c543043e 0xfbe1ce84551036 0xc0ff81bb09a9 0x174a206c39d08aa)) (q (w 0x19e40f280ff00da 0x19e40f28021020a 0x19e207fc40d0db2 0x1b6437986e70972) (w 0x1a0425c84d488ab 0x28f414f448d8376 0xba42a18503015a 0x1984572800d07e2)))) (q (q (q (w 0x1234334866b0c12 0xe6c18d86d4815b 0xecc24b8a7b07f6 0x143c174833f0cf6) (w 0x1b343368619070e 0x115405686db0d0a 0x1e945778702815b 0x136c26e83090bae)) (q (w 0xce407f832f14c2 0x3fe056840d0cf2 0x136c26e83251481 0x13e41c187c114c2) (w 0xa7e056840d0672 0x143432d84ff090d 0xc242eb886d0e06 0x298426d84dd064a))) (q (q (w 0xce407f86c9053e 0x2b6056840d0cf2 0x143c1e8873f056d 0xe4415b86f30cf2) (w 0xe44030807681ff 0xa7c0878636853f 0x68c130429f800a 0x19b4174850f057a)) (q (w 0x1020d1c6190db6 0xaf62cb883d09a6 0x17a415e89a50ccd 0x104c1748265034e) (w 0x1dc0dd85430c12 0x141c8829f0346 0x7a203bc0ad01fe 0x11207fc03d0382)))))) (q (q (q (q (q (w 0x198418986850826 0x5b4056839100ee 0x8c411a816102ca 0x1de113815d023e) (w 0xa52056c0b70c01 0xc341d340b781ce 0x1b9a08fc3950732 0x14fc373415d8a82)) (q (w 0x68e0cb8aa882c3 0x1b9a0e0c81b0dcd 0xa56335826592b6 0x99414fc9d90cd5) (w 0xbc14642658dca 0xaf444e8634857b 0xa5436e80090dbe 0x1b9a132c6e504ca))) (q (q (w 0xa8431a42958156 0x1b7c30b82950382 0x19ac2a286dd0012 0x1074132868308ea) (w 0x15a40fd41c18dca 0xec0ec807f0442 0x94405584010baa 0x2ad428b84f50dce)) (q (w 0x1b940e086170a8a 0x1fe117858a8077 0x1b7c3b1811d0cd5 0x58434186350012) (w 0x146a01dc6e50076 0x70401d848f02c2 0xe435d403b8dca 0x5860cd8a788157)))) (q (q (q (w 0x5840e0c0330be5 0x1b7c260803b0db6 0x2ac34186e50012 0x58605c89908157) (w 0x185c0558541100d 0x4420ecc6e70dca 0x18d435d89fd14e2 0x1b7c0d186e503b2)) (q (w 0x18d401d86db0012 0x18d40cb86e503b2 0x152c33541a383b2 0x1b9400486df0346) (w 0xbaa0d1c1d90c6a 0x2844f8818502a2 0x68c22686ba83f7 0xec3ee86da84cb))) (q (q (w 0x1b6c05083e104ca 0x4c436542658076 0xf20d1c1a304ca 0x9a413b81730266) (w 0x15040bf81c501e6 0x68c34181d90c2e 0x29e201ec6e70dca 0x1b9c2a082670306)) (q (w 0x4ce00486df0982 0x4cc35d815d1569 0xec36d81a30d06 0x18d401e8a0d0dba) (w 0x2a9a099c6e503b2 0xf4099815d844e 0x2436f81d90c6a 0x2874341403d8dca))))) (q (q (q (q (w 0x19ac37386e50346 0x5b43dc403d807a 0xcc42f9413382d2 0xf422686bb0056) (w 0xaf431a4169851a 0x27c4b7416982d2 0x1b2c02386da82db 0x17cc01e813102d6)) (q (w 0x3ce341804781e6 0x2c2a0b9c2f90c69 0x1b4194417f87b6 0x100c26087408347) (w 0x104c52c86a0838b 0x2a2c3af417382e6 0x99625688d483b3 0x18d40b982ef0c6d))) (q (q (w 0x141c4c3417385f2 0x18ea134c1730c82 0x2c0431c8009106a 0x105c20c88b90736) (w 0x190413482a3070e 0x141c1c383b302e6 0x9a632181730c82 0x14c29f83f10869)) (q (w 0x136213bc1730c82 0x25644dc42959142 0x18c43fc811b0c56 0x1904004863b03c2) (w 0x18dc134863502e6 0x2425d411b84ee 0x46c1fd81730c82 0x9a431a84150c62)))) (q (q (q (w 0x138c030823c8237 0x18d408d86331026 0x29d404481bc82e7 0x1024117801f13da) (w 0x37c0b284e5044e 0x23f4409853d052e 0x226260863d15da 0x52426d41658c6a)) (q (w 0x64e10681930396 0x46c319800502c9 0x7e00f8a7482cb 0x18aa0e5c2070d19) (w 0x14321817302ca 0x18ca0b2c11b0c66 0x237a0b9c11b12a2 0x131c17d42078462))) (q (q (w 0x8c629686d50a3a 0x18da09fc13f0f5d 0x18c41d780611086 0x8f6321811b0c66) (w 0x5ce11e81730c55 0x15d4162836b0b1d 0x37c078834108fe 0x6c28f84bf098e)) (q (w 0x81c3a4853d15be 0x5cc31b84090f46 0x18f40eb823d0c56 0xebc28584430c5a) (w 0x5ce0b2863b0236 0x8c43af820515e1 0x14f43c18713098e 0x11cc0da4231840e))))))) (q (q (q (q (q (q (w 0x89c20981e50866 0xd0422f81390886 0x147c11841b58a16 0x6d43be42318a76) (w 0x23f418184b70462 0x18f422f83410272 0x190c28584450c5a 0x18ec1d781730c52)) (q (w 0x6d6315811b02ca 0x18ac0da89510c6d 0x25ea0dac11b0c66 0x6d41e085a50442) (w 0x180c32181730c52 0x29620b9c1650c76 0xafc0f38933138a 0x110c1d7850b036b))) (q (q (w 0x18ec0b9811b0906 0x180c502416582ca 0x163a0b9c16507f6 0x3c42ba8273140e) (w 0x79e0ee81df0036 0xe62118c0610c6d 0x2bc52a423d84fe 0xd7431d84c10c5a)) (q (w 0xffc202811b0c66 0x18ac2a18436815f 0x5144d684dc84d3 0x280c11e42738982) (w 0x18f41398589085e 0x46c31983fb0c5a 0x1d7c06d826884e7 0x1364321834b06ae)))) (q (q (q (w 0xfec316863d04e6 0x59206dc6370982 0x5142174269845a 0x9a426e827389b2) (w 0x18dc26080db05ca 0x18ec2228165015e 0x9cc55840af82e6 0x111405782e3069e)) (q (w 0x5cc31d84c102ca 0x7dc0e68370815f 0x245c315862903e6 0x18ec2608aab0162) (w 0xd145288aa081b7 0x18ec260835d03ef 0x7de26081f684d3 0x2bc134822d0c6d))) (q (q (w 0x7dc0b2817301b6 0x5cc31d80db015e 0x10242878320815f 0x116022862881b7) (w 0x2a7c2d389411541 0x8b648b857f0a72 0x57e46d815f1541 0x16340ce83630461)) (q (w 0x57c11681f30afe 0x20dc26c8141064e 0x1304321839d0c7a 0x280c0d642318c56) (w 0x15fc2c4842f0b4e 0x1160588044835b 0xd8c134c8030c6d 0x20dc26c819d0696))))) (q (q (q (q (w 0x1142bf81ad0b1a 0x8b411383fb0c5a 0xe7408d86330982 0x8b411380db0c7a) (w 0x13041ce83fb0c7a 0x14e4113804481b7 0x119c26c84e1085e 0x36c171832b064e)) (q (w 0x2ac2022c4c107f6 0x14a206dc32715e6 0x676260841f148a 0x51426e834b04d2) (w 0xe74316863d0966 0x46c31984c101b6 0x18dc1ad819c828b 0x51426c834b1006))) (q (q (w 0xe74316863d01b6 0x36e260811b0c66 0x6741e280770a71 0xc9c41b83090bae) (w 0x36c02281f702be 0xe74316863d0982 0x594222811b0c66 0x11605781730c76)) (q (w 0x19040578aaf0c61 0x46c31983a3008a 0x46c0028632808b 0x140308634815f) (w 0x18d206dc11b0c66 0x46c31980050762 0x2a7c0148408828b 0x51415182c50c76)))) (q (q (q (w 0x4e420880db0c56 0x18d432183f307d6 0x11408d8633000a 0xdf413f833481b7) (w 0x1c8a0a2c017019e 0x51200dc7b90036 0x51c3e3839901aa 0x18b431e85550882)) (q (w 0x18dc02283d7088a 0x46c319863101b6 0x7d407681e6828b 0x854314812303e6) (w 0x18b431e824906e2 0x46c31980050c6a 0x1c6446d825681db 0x3b431580a115fe))) (q (q (w 0x52c4c440ed8c7a 0x51422280ed0282 0x16bc27184eb05be 0xe6413f85910b26) (w 0x35431e87c706fa 0x36c31b804507ae 0x18b4318811b0c66 0x5340a1898881db)) (q (w 0x18c4090807d0122 0x18ac57f89f080fb 0x1f41d3862906e2 0x16442d7856701da) (w 0xe641bf837d04fe 0x18d4316863d0f8e 0xf5c06a8145000a 0x18c406d8637008a)))))) (q (q (q (q (q (w 0x1c6203ec11b0c66 0x18a2048c2571192 0x22d4316863d02a6 0x46c31987eb080a) (w 0xec415f80290142 0x2841d787eb07f6 0xa603e811b0c66 0x13042718a2b0105)) (q (w 0x20e08d86330f8e 0x1f422184830369 0x36c041863a81b7 0x101408f82308107) (w 0xd0c3c8809b0426 0x142c287863b0c52 0xf5c316863d0106 0x46c31982cf008a))) (q (q (w 0x14014807d0c6a 0x4e2014c11b0c66 0x1141f983eb076e 0x2bc31a80290c6e) (w 0x14b2014c64300fa 0x11628e84e112c6 0x33400082b90f9d 0xbb42c785710b4e)) (q (w 0x10b203ec4e706fa 0x18cc1f080a1009a 0xcac19b404d8236 0x161416d88350982) (w 0x18e431e843f0112 0x20e05786350052 0x18ec044c2bf0ef9 0x13431b82cf0106)))) (q (q (q (w 0x172041c0af0c6a 0x2742f2877d0022 0x2bc31a86030106 0x20e321804d0c6e) (w 0xd2c21983d7132d 0x18c41fe841105b2 0x18cc01486390106 0x18d402686370236)) (q (w 0xfac03240cd815e 0x18d42b582d280cb 0xff40268637015e 0xa431c80830c62) (w 0xd2c40140838236 0x190c06680650106 0x2bc31a804d0c6e 0x1843f08636809b))) (q (q (w 0x2bc31a811b0c66 0x20e026862b0c86 0x18ec066c49b08c9 0xdf4545873d0ebe) (w 0x111c22484e306f2 0x15543e3820b0426 0x18dc1f083430882 0x190c057863500c2)) (q (w 0x134315863d0c5a 0x20c1fe86330516 0xa601486390236 0xec1c8800502d5) (w 0x150c135404d800a 0x232a041c061009a 0x10741f740af8a86 0x13430a816b0492))))) (q (q (q (q (w 0x14d438740db80c2 0xbdc42988bf09ce 0xc1415580db0052 0x184026816b0d72) (w 0xa2076c0af0106 0x1e94367888710a6 0x1ae418282ab0982 0x184026803d079a)) (q (w 0x2bc041854301da 0x1d419e874e815f 0xa405b810b00e6 0x1b4c35c80db0556) (w 0x184026816b060a 0x2de04181d70cc6 0x150c29585230901 0x2bc030804d0922))) (q (q (w 0x112c2b489bc81b7 0x3c22c84b706ea 0x259c396843b09de 0x150c030804d0922) (w 0x20c18280b7079a 0x864030804d015e 0x1b443e40b781b6 0x10ec4cd83750082)) (q (w 0x1840268491016e 0x20c2a180af001e 0x134025843c809b 0x75c33183d48097) (w 0xbc00283ba809b 0x1c6c263807c8107 0xf940228a8d0a72 0x1b84142899707ae)))) (q (q (q (w 0xbd411780830d96 0x41c02586630626 0x1a0a022c13103ae 0x70203ec04b045e) (w 0x1a0c03e8255013a 0x20c022804b040a 0x1f61618312808b 0x1be420e81c70711)) (q (w 0x12c02280ab0d3a 0x4d402580aa8107 0x20c1e680090916 0x29b203ec04b00fa) (w 0x276402240838036 0x11603e804b078e 0x34422b889d043d 0xa4167803b000a))) (q (q (w 0xa2416a403b808a 0x30c34c83a1018a 0x75c33182110412 0x2b6c1978377080e) (w 0xf2c02583c7032e 0x98c55283cf07d2 0x1401d80450052 0x29c114804c80fb)) (q (w 0x260c4c880bd032e 0x2a341cc84e706fe 0x1f437086cb050a 0x11401483c704c6) (w 0x171203ec04b0076 0x2ac4046808b0502 0x8bc1bb825700de 0xc3708197093a)))))))) (q (q (q (q (q (q (q (w 0x10740eb866300fa 0x11401483c704c6 0x135201dc04b0076 0x1160258005032e) (w 0x77c10281af03a9 0x2e41e783e904a6 0xc02281111576 0x1be025800509aa)) (q (w 0x1c8c51d83e9079d 0x1bc00280030362 0xb641ab875e80df 0x156400b832f0622) (w 0x23404382110412 0x3840ed82530e32 0x75c3318111021e 0x12c00284d50796))) (q (q (w 0x114037807500e6 0x1411784d480df 0x1bc12b40738096 0x1426a804500e6) (w 0x71c14740458096 0x1be001841d090a 0xa40378171079d 0x8bc167803b008a)) (q (w 0x116025800509aa 0x1be11a87110f71 0x1c02039c3e10cd1 0x17ca03ac6e501fa) (w 0xf203ec5f1000a 0x15a413340878a22 0x12c0dd866a814f 0x2be15a88348157)))) (q (q (q (w 0x177a05bc0610705 0x2f602380b700d6 0x44428080b903a9 0x60c017802902aa) (w 0x452061c03f04c2 0x137425884af07ba 0x1ba41b086b7132e 0x69c0f881a50bea)) (q (w 0x60c55e80290e5e 0x30c375803f04c2 0x2c4cf832d0cda 0x2e36680310d7a) (w 0x6bc0ea80b90219 0xbc01480e703ba 0xac2fa40c3844e 0x36e05c81110332))) (q (q (w 0xb24285877903a9 0x2c06186eb01b6 0x30e01780288017 0x35c014400b8016) (w 0x19b4010837a81af 0x11c09880bd0016 0x2e02380b7007e 0xc5201fc7b30bdd)) (q (w 0xfc08b80b787c2 0x1ac04780190fca 0x1ac13d403f8016 0x2aec47a403f807e) (w 0x9744b285a9080a 0xdc433440bd86ba 0x17c4442809f017a 0x1ae401586d30032))))) (q (q (q (q (w 0xfc014899f0262 0xfc1dd80470016 0xf8435c400b8686 0xbe017808e807f) (w 0x215453c404780d6 0x2e023800a817b 0x1b5a023c3fb084d 0x6ec1c140db88a2)) (q (w 0x19a4025838281c3 0x4c4005800501c2 0x3b6002800a81c3 0x1b341a181e10ead) (w 0x1400580e10262 0x6f443240e18016 0x1d5c059838281fb 0x19a4005821f0686))) (q (q (w 0xeec07086d101fa 0x9ea005c13101da 0xba070c00912ea 0x25d2017c00912ea) (w 0xccc01440ed8012 0xb3c1ae802f01c2 0x2438184c107ce 0x1444002803d016a)) (q (w 0x19e45068028805f 0x2abc1af80390df6 0x1444002803d0d92 0xf405a800b005e) (w 0xb72017c511000a 0xe1c10085070012 0x2d601780b50db2 0x784070c1a30d91)))) (q (q (q (w 0x243818511007a 0x3f605a82b707ce 0x13042b1887f0d79 0x9440148511007a) (w 0xe2c2fc410b816a 0x88410c80a5014e 0x1b04201835d10a2 0x3bc068810b0dd6)) (q (w 0x144405a803d0012 0x15044b384ef04a2 0x3bc40340a581fa 0x29e07e85410012) (w 0x2405380a50565 0x94428880b5007a 0x68c07e85410ec6 0xa42778576814b))) (q (q (w 0x2ad401c89670d9e 0xf400581e10d72 0x144410f8541016a 0x1144334804b0d9a) (w 0xbe01780a501fa 0x29ea052c1a30ccd 0x15ba053c419082e 0xb041c389cd04b6)) (q (w 0x34603b8464816b 0x177a077c309085d 0x27403e40fd8142 0xc41fc802b0262) (w 0x1e0278249000e 0x1c027c06b011d 0x1ac01580fc800f 0x284003809d0bea)))))) (q (q (q (q (q (w 0x3f65378052800f 0x42e335800303fd 0x1a8a088c01b05bd 0x1419c41158a1e) (w 0x46e00283ca822f 0x29a090c3cf0915 0x3c50240a78826 0x4d60b1815e8247)) (q (w 0xa209cc27104f1 0x69c01440d381a6 0x51624780288287 0xa20a5c4930051) (w 0xcc014414d890a 0xde01b80288067 0xa201cc0390051 0x3d401441198232))) (q (q (w 0x3e607c802881eb 0x412014c0f70051 0x41c24a40f7820e 0x41e0d18680820b) (w 0x1161ce804507a5 0x23a0a9c8ad1061 0x1174449415582f6 0x61c3d8415f84fa)) (q (w 0x5961a2875e82c7 0x5c6004802f0d11 0x30c08c89a7011d 0x1fa406585828233) (w 0xd1c04740cb8e16 0x61e061808e82e7 0xf1c348419d80da 0x42e0858678834b)))) (q (q (q (w 0x1ae20d3c3cf0e05 0xa40f241ad8006 0x110c42c808e836b 0x8020e0c50b0906) (w 0x52c28c41d5828a 0xfec06f892883bb 0x79e26084a90862 0xec40f8c0570131)) (q (w 0x1dc448a8a9e83e7 0x8564f481c083eb 0x5143ac42198dd6 0x141c50f89868453) (w 0x55607c81548463 0x7ac0f4817701ed 0x2401885df0386 0x70c3bf41778a12))) (q (q (w 0x1bac28480c30bbe 0x8a611486e90012 0xbc128c9d90d09 0x4c435e82290cda) (w 0x94e00286cc8453 0x52c3ac42298452 0x8a601c822884b7 0x1bac0bb811d0cd9)) (q (w 0x8a401786850012 0x94e098825282ef 0x976004854b0dd5 0x99e260888b153d) (w 0xaac129825d0cda 0x1a1411481770d7a 0x5de004802f0dd6 0x1bc41ce83d30de5))))) (q (q (q (q (w 0x5c3a7417782ee 0x13e061804e802f 0x30e06083e10aa9 0x169c23582e30569) (w 0x154427387ab0a9a 0x2fc3e3839904be 0x1104109820b0aaa 0x12c0dd86668453)) (q (w 0x12c0dd866884a7 0x34c120425d8d02 0x9a60ad86c281a7 0x34a135c02906f5) (w 0x5dc36d40d38446 0x9c600b88308447 0x200a139c19b1581 0xd340aa427786ce))) (q (q (w 0x1cd20aac14d0886 0x75c331827106ba 0x53406b85e284f3 0xd5410e427b8886) (w 0x75c33183e112a2 0xabc3eb421d91a6 0x3de0bc80f68513 0x5e61a782a905ad)) (q (w 0xa3e22184830f69 0x13b214bc74506c9 0x3da0dcc1b906fe 0x2c3304025804a) (w 0x1e44102836e81ef 0xa861fa839b0636 0x2532154c92b12c9 0x15f441a886d0162)))) (q (q (q (w 0xf8c50185d70ebe 0x215409a85c315ea 0x10141f080bd0da2 0x56c1ae8965085a) (w 0xabe07c888c817b 0xbcc3c28081030d 0x259421683fb07ae 0x61a040c38d06ba)) (q (w 0x25941fd83b9071e 0xef405e82c50a16 0x267c1ae8965085a 0x17ba040c0810082) (w 0xfc0b682b38066 0x8fc0da40818102 0xf242248238836b 0x9c414987910e9e))) (q (q (w 0x166434082af00e6 0xffc2d080bd05b2 0x10b40c4892d1256 0x9a44cf835d12ca) (w 0x1f92040c0810606 0x20401f842d0066 0x2f616685c88103 0x128c24f86ff0849)) (q (w 0xe6400b85508313 0x267c00d80790ac2 0xb6203cc25f0362 0x13b40e785b5088e) (w 0x9e4078805f0afa 0x6c429080b10982 0x5344bc405f94a2 0xf2433881d10886))))))) (q (q (q (q (q (q (w 0x24ac52a83450982 0x138c13e827f0fa6 0x1f1c1cc899709d6 0xffc20289a30cce) (w 0xde418085c881e3 0x108c07883fb072a 0xe7421280810842 0xde456580bc83a3)) (q (w 0xabc11f81b50bde 0x74433f809f0f8e 0xfec210842301e2 0x204050839d084a) (w 0x27c15940bd9086 0x20205ec081017a 0x55c05e40f18142 0x84c23141578102))) (q (q (w 0x1e44088839906fa 0x9fc1d341118f8e 0x75c3318110836b 0x4ea088c15b080a) (w 0x14d408886c3013e 0x108c03c82350466 0x20405e80f102ae 0x23e404d40f1873a)) (q (w 0x2f40eb866301e2 0x27c01985f0817b 0x592040c081017a 0x138c1be820b04fe) (w 0x1f1c220839901aa 0x267c1ae83e11412 0x139c0748468817b 0x1b043e382290982)))) (q (q (q (w 0x267c22280bd007e 0x3c6040839d084a 0x1bd205bc289016d 0x30c35f41118186) (w 0x2040788111016e 0x1e0a05bc39d084a 0x9ca078c1af022a 0x4464ac83c30a6a)) (q (w 0x45613084fb12f9 0xe7421280bd0101 0x17bc1028084817b 0x129c0b684410cfe) (w 0x2dc05e803f0cce 0xa9c41c4085801e 0xe6205bc8710996 0x35450487c7036a))) (q (q (w 0x267c1ce83e102b6 0x93205ec081010a 0x101429a892b023e 0x26c1e4839900f2) (w 0xfc5818a090f22 0xe7404280bd0d86 0x1b5a01fc081133e 0x2f61f08085833a)) (q (w 0x83c06d878f00e5 0x3fa06dc19d07c2 0x77207fc00f0486 0x10641b941578a0e) (w 0x36e4f780da82b7 0x113a0b2c8a113c9 0x38c2c4816504da 0x10fc23b80c70f82))))) (q (q (q (q (w 0x3060cb84c10182 0xf9a0b2c22f03e9 0x56c37441af94de 0x9f400486eb0f7a) (w 0x2411886ea836b 0x263c0da81d50dd2 0x6d60d786cd1386 0x7462a581e70cd9)) (q (w 0x1e220eec0090dd6 0x1ba40a586bd050a 0x83c0ee81d50a32 0xf5c0da81af0a0e) (w 0x20141fc41af81b6 0x143c1a0800f04ee 0xec410787910cee 0x6bc37883d70826))) (q (q (w 0xf8434040db81b6 0x52e0a5851a835f 0x19da013c0270b91 0x1bc20dac04b0376) (w 0x5740f840bd817a 0x19dc380815b1246 0x1be414d81a312d2 0x25a433b81b11502)) (q (w 0xe6c0368453011e 0xf841eb86d7070e 0x1c3205ec6f1017a 0x1a3c05e815d80c2) (w 0x8c434040bd81b6 0x754343868507c2 0x36c05e8171005e 0x8040ad810483ab)))) (q (q (q (w 0xb044c789c30012 0x1b40478507130e 0x1a141eb83e10d02 0x75405e802f01b6) (w 0x5ba05ec0bd01fa 0x36e11a816714a2 0x102075c0eb03f1 0x6d438641058cf6)) (q (w 0x140401289ec82cf 0x142012c0570b92 0x102013c099004e 0xba2028c3b70682) (w 0x3c10d416f801e 0x75600782fc836b 0x90a0eec00f14ed 0x3c1e041f9801e))) (q (q (w 0x86e00782c68403 0x42118c00f07b1 0x3c05a4011801e 0x84c105891a801f) (w 0x6c43c881cf00de 0x27c01985fc80df 0x1b1c37880bd0fba 0x19ec0db8438816b)) (q (w 0xe6a11ac387067e 0x23641d881b702b6 0xeb40f8415b870e 0x1c04553822702b6) (w 0x56e36b82350a16 0x56c33b850f0469 0x114c380415b8dae 0xd220dbc6f9113a)))))) (q (q (q (q (q (w 0x6dc33b896908a6 0x1d7a0adc6d702b6 0x10141058213047a 0x1e4421381b787fe) (w 0x1c1405e8b0306ba 0x23120f8c6c70d62 0x984013814f0632 0x3ec110897b00aa)) (q (w 0x13ec11f84f10402 0x9404c4027824a 0x7940138047004b 0x7c433b823f07a2) (w 0x9e363835d017a 0x56c01383bf0df1 0x1a3c05a86c70de2 0x15601c80278e1a))) (q (q (w 0x130401a85ab0bf9 0xd8c01a85fc8133 0x9c02a87010132 0x27a419440558de2) (w 0x9e01380550133 0x9c05080bd0fb9 0xe202ac6c70de2 0x28410780551156)) (q (w 0x1a3a013c6f1004e 0x9c0b2805582ba 0x1d7438040b58e02 0x17f41b080550336) (w 0x77401386c70066 0x77405a415b804e 0x5760138677016b 0x143c1a081fd0049)))) (q (q (q (w 0x104c1d8805714fe 0x960ae802702b6 0x252c2b9863f0bf9 0x1040cb820f0826) (w 0x1c34287834108be 0x1540ad815d004a 0x2d40134025804e 0x104c4a5843280ab)) (q (w 0x1441b683b70e1a 0x9402a86770a1e 0x151c4204025804e 0x38c09a810e804f) (w 0x94076818680a3 0x14e4ab805280ab 0x2a9c113804703e5 0x1982023c68906ba))) (q (q (w 0x1a2402380b583ce 0xd74289802f0012 0x1bac0e88684808f 0x3f4004802f008e) (w 0x11e05e802500aa 0x2f63f2802b0b99 0x2f435e895b0d91 0x3b42a586670eba)) (q (w 0x19fc0cb80090d82 0x9402a8047005e 0x19bc50e8686808f 0xb9c05740558df6) (w 0x227405a40af8182 0x55c0b88aaf0d0e 0x2abc02340b5805e 0x2418f40bd804a))))) (q (q (q (q (w 0x2ba060c157016a 0x38c07485890b5a 0x19bc06384770f82 0xe742128197059e) (w 0x55c060835f0a96 0x14c33640af816a 0x2d4060854b0a0e 0x11c05e80af02ae)) (q (w 0x96023835f004a 0xd7401287430dc9 0x53400940478d8e 0x9437281e10e02) (w 0x29b40648afa8027 0x24e426487ef09ce 0x80c58483a5155a 0xab400986f90e82))) (q (q (w 0x100c38286b1054a 0x1b1c01286e503c2 0x9437284030752 0x4c15786768027) (w 0x9437281e10e02 0x1eba009c68f0d8e 0xab40ef8aad067a 0x9437284030362)) (q (w 0x100c1d486b10e0a 0x4c01286e50d8e 0x98404f87068027 0x1c04100812d0442) (w 0x4c33b823f03c2 0x94386868f0dca 0xf32009c0470d8e 0x4c023c0250346)))) (q (q (q (w 0xc403686b28027 0xcc47f85fc80a7 0x2be01286e50806 0x16cc06280bf03a5) (w 0x1ac419783e307b6 0x9437280130e0a 0x100c09786c7015e 0x4e01286e50d8e)) (q (w 0x143411f811503d1 0x1c04057c2010442 0x1b1c01286e503c2 0x7a43938092816b) (w 0x2d433283ed047e 0x1b940f087010a1a 0x19dc01283cd0d8e 0x11c347870d0026))) (q (q (w 0x100c046842a8027 0x94372801306ba 0x1b9436380a90d8e 0x941e68053004a) (w 0x9437286c7060e 0x59c3474013808e 0x1b94002808480a7 0x59c3784085804a)) (q (w 0x130412540938026 0x1b940e3870100ea 0x9400986f1010a 0x1c3436380930d1e) (w 0x1d41f8870c80eb 0x1436b80130de2 0x5ca009c0250dca 0x1d611f87370f0e))))))))) (q (q (q (q (q (q (q (q (w 0x462009c0470025 0x106c023c7591156 0x240f089a90ce2 0x83c012803d0026) (w 0x4c01780090316 0x11a042c025007a 0x2144ec86670a12 0xbc0c580a1041e)) (q (w 0x4c0048025007a 0x11e012803d02ee 0x5c2042c0250079 0x1dc2049c0131352) (w 0x2d60e2858103b6 0x17a2049c4030126 0x19844f789590066 0x4c2018093005e))) (q (q (w 0xbc3484093810a 0x2f62eb8162805f 0x100c54084e51025 0x75c0b8896d00aa) (w 0x156009825b0a12 0x4c02a87f104b5 0xbc50e836880ab 0x24c02a80a1013e)) (q (w 0x88c04280470026 0x1a7412e402f804a 0x941f38087000a 0x11e0178013083a) (w 0x20da02ac69d08a1 0x65c26088cd149a 0x2434e8120810b 0xec0a2851a8127)))) (q (q (q (w 0x30629f869d03fe 0x24e00980250125 0x24c34e854b03fd 0x107400983e70182) (w 0x24e023802f004a 0xf9c002869d0d71 0xbc0498013083a 0x152049c025007a)) (q (w 0xf420e83e7000a 0xbc0498013004a 0x4c29f814a807b 0x7fc2a581208127) (w 0x2401280930d3a 0x4c017841d07ce 0x4a012c03d008e 0xf9c012802f12b6))) (q (q (w 0x4e0178013083a 0x24aa012ca970551 0x234045812f0502 0x4cc06d402f804a) (w 0xbc1e4403d8362 0x2a12017c1d70cc6 0xbc06740478282 0x15b413881b1039e)) (q (w 0xc3416c402f8b06 0x1bfc025868a8117 0x128c24f84250e12 0x2ae05586828127) (w 0x1dc205ec0bd0ebd 0x3441a783570086 0x74a021c1f700ee 0x1b62060c393031e))))) (q (q (q (q (w 0x7c23440c584ba 0x2ac373401f88ce 0x130402380c08157 0x89427280d08183) (w 0x1b2a063c013039a 0x1b42064c6cd0102 0xfc33440cf807e 0x3a626a869081b7)) (q (w 0x3b63c881470e9d 0x278a07ec0a10049 0x952087c20d027e 0x28410780fd15fe) (w 0x17e430085f6822b 0x137a096c5ef0be6 0x1bea099c42f052e 0x1ee209ac6e90376))) (q (q (w 0x82c0e640838106 0x2ac36d413f8366 0x51e06286cc8283 0x1b820a5c03f0d71) (w 0x94c35e41578236 0x24c376415b8cfe 0x1400180c48127 0xa420aec3d30282)) (q (w 0x8dc2d1822d05c6 0x1dc2c541638b0e 0x1aea03bc4cd01c6 0x38c5674165835a) (w 0x3433440e3899a 0x5ac34141678cd6 0xf5c113807882d7 0x7041c7857a82e3)))) (q (q (q (w 0x214a056c50b015a 0x19820bbc82d122a 0x7a20c5c67900c2 0x63e28782270912) (w 0x17e40c7820f13b5 0x2764338418f8066 0x29940f5418f831e 0xa7c0a0850d01f2)) (q (w 0x63a0d6c6df0282 0x6b20c7c1ad03ba 0x6b40c783ab03ba 0x3e40bd8186831f) (w 0x4e4068813682f7 0x2a342718a4906fa 0x4c4cf80ed027e 0x212c2fa40d1850a))) (q (q (w 0x34435e41378066 0x19b422986cd0072 0x1bb437586e902f6 0x116a09cc1ad031e) (w 0x1d3c05c87b7053a 0x55433684530de6 0x1bac0a680390886 0x4e609c818f0446)) (q (w 0x4e41ce81c7056d 0x4e41ce81a7033a 0x81c041414d8026 0x267c201855f04e2) (w 0x1d7a041c22f029a 0x40402f83df007a 0x20c064807906ba 0x26843c9801b113e)))))) (q (q (q (q (q (w 0x11c40ab822f021e 0x10740d8899f0626 0x4c0ce8461029a 0xe4040401b8072) (w 0x11840a6801b00bf 0xf840db401b833a 0xf44cf809b0f22 0x55c05980c906ba)) (q (w 0x107400d82b708e2 0x4c0ce8461029a 0xcc47f807c8037 0x674230814d0806) (w 0x5b401b807c807b 0x6c230814d07c2 0x17c0ce803d0d96 0x6e0ce8461029a))) (q (q (w 0x4a427f811910b9 0x3e42868ac903d6 0x4c00d80378216 0xf623781048037) (w 0x5340ce805f0035 0x100c254401b88c2 0x4ec04f802480bf 0x960588af50b0e)) (q (w 0xc5c4cf84c106ba 0x26bc08a40838362 0xc4a059c99f0142 0x674009810b13b2) (w 0x51c20180b48193 0x9240d380050216 0x67400d80130192 0x9540c88afe816b)))) (q (q (q (w 0x16bc107809d04b2 0xb5c03e835906a2 0x22040ab899f0066 0x69c00286b90556) (w 0x67400983130036 0x17c0a340338072 0xcc12481a7000a 0x4c00d819d016a)) (q (w 0xcc25386ca8067 0x3040cf405f833a 0x99c254832b1332 0x1b84365899f0086) (w 0x42c00984c11556 0xcc36f805f13b2 0x10e009801b033a 0x674021803908e1))) (q (q (w 0x2c457a802e8087 0x1b84260835d0f22 0x1b7c0d883170282 0xcc02186bb0036) (w 0x101427380ea805f 0x2c404d87c701da 0x1b84365899f0982 0x10c0a0801b0dbe)) (q (w 0xbc167819d0066 0x13741b1807c805f 0x130413081830286 0x223411f80f502de) (w 0xadc18981410dbe 0x10c00d802f0216 0xbe009819d0066 0x1a2c00d80830d11))))) (q (q (q (q (w 0x24bc00783b08067 0xcc33f800f9186 0x1984348802f070e 0x292021c9d90067) (w 0x10c05089af022a 0xe744cf80330312 0x207c4014033805e 0xfc4572827d0efa)) (q (w 0x1a14006867f0d22 0xd2c3d0898e801b 0x199c3be88030546 0x19e433683f102ce) (w 0xe74019800d13b2 0x3a006c391005e 0x129c334400f870e 0x1ba019c00d13b2))) (q (q (w 0x138c1d380170516 0x1f1c07684050732 0xe744cf809b07c2 0x1a04330802f0d16) (w 0x1d7200bc00d0066 0x10cc2f4834b0336 0x1df420980111586 0xbc336839d0272)) (q (w 0x7cc11381f48067 0xcc02fc4130087 0x6c4ec86790cda 0xbc1ce80170272) (w 0x9dc03181d48067 0x27740088ac302fa 0x14b2037c77d0826 0x10cc1a589d504ca)))) (q (q (q (w 0x1e43c883d7040a 0x104c03781f3044e 0x1a0433086850d22 0x4e4006801b0066) (w 0x36017839d002e 0xbc01c819d0101 0x15c3fd8186802f 0x6c379877d0826)) (q (w 0x91c38b4033805e 0x13040688059050e 0x184376808f026e 0x84c0e7803302b6) (w 0x51c20087910416 0x6c4124899f033a 0xe4017839d0272 0x19b2019c00d002e))) (q (q (w 0x92401980170316 0x61a006c02f001a 0x143c00d896912e6 0x3601c802f001a) (w 0x5e33482990d01 0x6e33489a90d01 0x26a410780a30bd1 0x3c348402f801a)) (q (w 0xcec114400f805e 0x1a2c33084eb09ce 0x1f1c1f080c30d12 0x267c0078017094e) (w 0xd4167800d073a 0x3e018808f13d2 0x1bac2688a0d0dd1 0x1a143ca854b01be))))))) (q (q (q (q (q (q (w 0x3e006800f0cda 0x33c01f82750cd1 0x54408a4017801a 0x6244ec86670142) (w 0xbe006839d133e 0x37434882a1125d 0x168c17882a30762 0x8cc05d80bf0b0e)) (q (w 0x39c5538925021a 0x1a2c330867f00a2 0xe441c3802f0d12 0x3c229800d002e) (w 0x5c01f801a802f 0x944336400f801e 0x1dd4165400f801e 0x3c44e54017870e))) (q (q (w 0xe1c19f89870226 0x5c4fd83fb0a1e 0x6e2dd82ca802f 0x41a00bc00f002e) (w 0x8dc23d402f8722 0x24bc1818a09027e 0x267c34480e3016e 0x341ce81d7084a)) (q (w 0x19fc00789fb07f6 0x3c00d8017005e 0x6e4f7800c802f 0x81425b888f15ed) (w 0x110434380b904fa 0x30c34885550732 0x6c340803d07c2 0x34007850f0a22)))) (q (q (q (w 0x1a0200dc0170026 0x6c01f814b0166 0x3c0eb8425002e 0x8c422a4017873a) (w 0x6e0eb839d0722 0x32c14780770dd5 0x1fa437983230dd2 0x1b340e5820f00f6)) (q (w 0xb3c01e83030036 0x3c0eb84250a1e 0x1a14009800d073a 0xf740ec401b802e) (w 0x1ec220830f04fe 0x642ec81c90d9a 0x16c27282250b12 0x1c2c10789cb0fd2))) (q (q (w 0x1a1400d86bd0396 0x1094006899f002e 0x3e1ce800f03ae 0x1c2c4cf805b0c95) (w 0x13a444a4017801a 0x272c33880590002 0x23c00b81cb0e16 0x774011820f13b2)) (q (w 0x3c3be82a3133e 0x5e1ce800d0312 0x6e25c8a7f00e1 0x5e0078413002e) (w 0x23c553806313cd 0x19840ee86890046 0x104c3be800d002e 0x3c209801b001e))))) (q (q (q (q (w 0x13040bb800c801f 0x47c29a8294802f 0x10141ff80790b12 0x26c1f080ed027e) (w 0x6e0068b03133e 0x1bac0d186d10dfa 0x292011c39d002e 0x3340b1402f859e)) (q (w 0xe6427184e70002 0x1f1c11480c1027e 0xe744cf844500e6 0x3c26086730492) (w 0x340178669059e 0x4061866e8003 0x19b4006802f0cd2 0x604c80230ce2))) (q (q (w 0xafc38180170315 0x92400080610efa 0xd403a4001801e 0x6007846f0002) (w 0x4fc084858902a5 0x1ee444f874f01da 0x8e0068b030202 0x89c0f983fb0351)) (q (w 0x1c0c03086eb0046 0x3c00b86c10dfa 0x406d40178002 0x17a401582ca805f) (w 0xbc2608a790332 0x34124818b0cda 0x5c33880010cce 0xae2298017801e)))) (q (q (q (w 0x2bd43f7808b085d 0x10141ff85350b86 0xd7401181a90466 0x34581814b133e) (w 0x4015803f0da6 0xe5c05c815e8063 0xde427e831d0e9e 0x11b4209873f002a)) (q (w 0x142c00086f30cf6 0xc41248147002e 0x1e1200ac00f0056 0xd4c033809702e2) (w 0xce1ce838d082e 0xe5c271837d03b1 0x12dc217845d04fa 0x25201ec99f0606))) (q (q (w 0x1241dc823b00d2 0x29c02082c51596 0x2e42fa8033007a 0x82c3a784430662) (w 0x3443c886e90426 0x24c00a806102b6 0x9241ce81471606 0x4c0068001001e)) (q (w 0xc401580170a16 0x19b4229802e8003 0x5c00782490316 0x70c0b940018002) (w 0x3c00ac23f024a 0x3a400940018002 0x42c1c889d90002 0x32007c0130002)))))) (q (q (q (q (q (w 0xc344184017827a 0x170c57a87ef017a 0x8cc20283ff0a6a 0x1aec1ae80230352) (w 0x267c58180170346 0x4c0008157001a 0x8e00980010216 0x2ec05f832f073d)) (q (w 0x267c506874f01c2 0x9240a0815d02ae 0x8c009800d0002 0x4c000810b001e) (w 0x88c00d81fe801f 0x400786cb0dc2 0x3c0ff8223002e 0x27640b540178002))) (q (q (w 0x400781ff002e 0x16740a3401b8026 0x6c002841d001a 0x400781ff002e) (w 0x8fc0368172801f 0x400689ef0d06 0x1b2c0008223001e 0x6406340178002)) (q (w 0x1b84006899f0596 0x2ac107841d0d96 0x69a00bc001002e 0x117410084ad106e) (w 0x9842788183029e 0x81413e80b9047e 0x98c22083990aaa 0x129c06183e10626)))) (q (q (q (w 0xe44373800f0446 0x4c0068001002e 0x103c181859e8033 0x10741678ac30266) (w 0x2f200dc00100fa 0x11040bc830b07ba 0x6ac00d847100f6 0x89c57f8ad10b7e)) (q (w 0x2b6c02d80c700fa 0xbfc0d987e90e16 0x5ac0cb89cb041e 0x5c1c88019083a) (w 0x4c006899f0dce 0x17fa00bc0010dc2 0x3428880e104de 0x6600980170006))) (q (q (w 0x344418a9d0df5 0xc03681950032 0x10a2001c0170026 0x16c0a882e102fe) (w 0x1b4c4cf820f0142 0x4111840311fa 0x5c0028003001a 0x161c2df801a8033)) (q (w 0x8ac56880650e16 0x1f402d8adb044e 0x40b282ff041e 0x1400186d90da6) (w 0x340cb8013002e 0x64a009c4450032 0x2154095808509d2 0x4c0e3832f0702))))) (q (q (q (q (w 0x34000899f088a 0x5c00280030db2 0x1b3a009c019083a 0xc00680130fd2) (w 0x982009c017000a 0x5bc11f80ff0fce 0x1434241847901f6 0xc4c25481210886)) (q (w 0x3c00981470806 0x5c00280030db2 0xf5c05740198002 0x12a409084710152) (w 0x4c0a384030626 0x1400186d9001e 0x289200dc001002e 0x37c07d87c102de))) (q (q (w 0x100c254812103ca 0x1b3c007800d028e 0x1436c801b0032 0xc0098313002e) (w 0xc4c007823f0002 0x600080030026 0x4c2001c71903f5 0x7dc012400d8002)) (q (w 0x5a2007c35d0982 0x47436040138002 0x66050821c802f 0xe0a00dc001009d) (w 0x61400140238002 0x28407e8a97116a 0xae122801a804b 0x199c53c84c70049)))) (q (q (q (w 0x65c08885e9006a 0x6c331802b0ce6 0x3400581ae804b 0x4079402b8002) (w 0x9ec0078688805f 0x433f800d0d16 0x2c07b86630072 0x13040bb400f8002)) (q (w 0x400582150d12 0x35414482de8063 0x39400e81e28067 0x14d40dc855305ae) (w 0x295449685b90a62 0xe64143827f0b5e 0x35409783ff0066 0xc433f835d0056))) (q (q (w 0x2c340868b001e 0x3407b8663088a 0x3e0008025005e 0x3c00d8245037d) (w 0x2c189401d801a 0x96000800d073a 0x21a007c01d001e 0x4035401d800a)) (q (w 0xbe00081bc8057 0x902018c00101b1 0x40da40338002 0xfe0008282807b) (w 0x602020c0010709 0x41bd40498002 0x146000821a809f 0xd0a02bc001024d)))))))) (q (q (q (q (q (q (w 0x414640598002 0x18600083ba80b7 0x2a031c00101ad 0x4003400b8002) (w 0x19e00080d2800f 0x9ea034c00104d5 0x407b406b8002 0x600081ec80db)) (q (w 0x1a12037c22f05a1 0x1aa038c00b097a 0xef429d406b801a 0x1c410c40758a3e) (w 0x632038c00f0d7a 0x17ec1ca825f09d6 0x2b6c03782110412 0x198c00d819700e2))) (q (q (w 0x8bc376800d0d9a 0x88c007800b0d0a 0x21540f74071801e 0x17409640778da2) (w 0x11bc00884cf0816 0x111411784bd0efa 0xb3c011801b073a 0xa8c429405d80e2)) (q (w 0x1e634484c10efa 0x8c025801b00ba 0x97c026405d80e2 0x844046804d8bf6) (w 0x2b6c12b80930412 0x8bc0cb8077002e 0x6c1ce800f001a 0x8c025805d00f2)))) (q (q (q (w 0x6a00bc01b00e2 0xf9c386405d823a 0x1c40ee801680ef 0x1e60ad86c8802f) (w 0x1ee00680390d71 0x5c03d80050025 0x7600e83cc80f7 0x1f2030c02d00c1)) (q (w 0x31411780610816 0x1ae400b807b00e2 0xb402d4061801a 0x8bc0b5840b00fa) (w 0x1ec35d800d02d6 0x5c0388061000a 0x130403f80c4805b 0x74006821f01ce))) (q (q (w 0xb4006807100f6 0x11415b401d802e 0x4c00e800f001a 0x5c00683cd002e) (w 0x51434a8518805b 0xb3c0068063005a 0x474090401d803a 0x2415b8005018a)) (q (w 0x5c00e802d010e 0x19c2004c00d00e2 0x19b402c806b00be 0x9a00bc00f0012) (w 0xd2c3be88030022 0x2b433884c113ca 0x5c0368249155e 0x4600780090cda))))) (q (q (q (q (w 0x19c200bc4610085 0x4420980170246 0x7fc00780090cda 0x23a004c009001a) (w 0x3fa007c0690056 0xfc01e80330062 0x3ba008c0090a1e 0x2aac26e8837008e)) (q (w 0x1c22288ab030a 0x5e260801b032e 0x4600980110045 0x12400680170da1) (w 0x4600880050012 0xf43484017804a 0xfc07f80310066 0x5c009850f002a))) (q (q (w 0x27c2004c0110012 0x8bc05080fd0122 0x3434040118d72 0x5600686cc8027) (w 0x8bc35680350be1 0x1b4c33486630022 0x460098015001a 0x95c368819702f5)) (q (w 0x411380070576 0x143c01781eb01be 0x46008800d0d02 0x46008800d0d95) (w 0x138c38981a10dfd 0x8bc1f28075151a 0x62009c6bd132e 0x44117889f0312)))) (q (q (q (w 0xd7402c8666802b 0x5403980a1085a 0x4a00ac0110722 0x24374818900b2) (w 0x4433180150cda 0x561ef84aa8027 0xf8401c87c90731 0xda200bc0090d0a)) (q (w 0x761f08429013e 0x246415188c10d11 0x1a1c00e83fb0762 0x11f416c40258012) (w 0x1f3406a8149074e 0x19fc3e483f70206 0x198c1f08017004a 0x1a1434586610d0e))) (q (q (w 0x4e00480110026 0xfec28780510761 0x89c10b800e802f 0x4c003850f0002) (w 0x1c4c00e83b4801f 0x5c00483e10d0e 0x1a142878001044e 0x60098011001e)) (q (w 0x8bc44f86e10031 0x436d80110d06 0x794014805a801f 0x8c03381f90027) (w 0x10144958002802f 0x5c0c2801500ae 0x22dc37086dd0d36 0x19ac00486db000e)))))) (q (q (q (q (w 0x440008683001e 0x98c37d40018016 0x562001c0090df2 0x1b4c34b800705c2) (w 0x100c002800d0d02 0xe74111800b0002 0x8404740018002 0x592007c02b009e)) (q (w 0x461ce804500b2 0x2e1ce800b0349 0x107400ac15d0045 0xec35d4017873a) (w 0x13435f40198012 0x1b0200ec0090d9e 0x93a010c6d1132e 0x11b403284330696))) (q (q (w 0x844104801d0042 0x1bc12b809302ea 0x104c117841d15b6 0x6c08e8197001a) (w 0x8c02c80010032 0x2243e786668033 0x19a415188350ce2 0x19bc335800d0efa)) (q (w 0x6600480010032 0xe5c01984e702c1 0x4a00ec285040a 0x7412a88ab044e) (w 0x16435d800d0d96 0x6400786dd000e 0x2aac00f40138012 0x130421f82db0b0a)))) (q (q (q (w 0x19a408e821e8033 0x4d4025866e803b 0x2420e86fb0d0e 0x2ac44e818a803f) (w 0x4009801f0036 0x1f2415182d4803f 0x314044877d00f2 0x8c0258689001a)) (q (w 0x2ac0048001083a 0x1b400f80010026 0x4055800f0026 0x17400a40098026) (w 0x241ce8001083a 0x2aac3f78936801f 0xb6c00c82b1119a 0xc08d8117000e))) (w 0xe7400784c10a22 0x2400080170012 0x7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224),(1,991335),(2,712789),(3,532513),(4,86),(5,8120885312),(6,213),(8,9334597489634342240311),(13,40),(14,7822239208361366659113),(17,252),(27,1040449169787371560),(32,15503704247),(41,136354542321728),(42,1139547610023387220),(59,16912416864),(133,117659958976566),(163,116554675683392),(211,126458199482470),(846,139104932864213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x107401180050021 0xdc007c0090002 0x241ce8003034e 0x95c11380408023) (w 0xc0d38007032e 0x241ce800f0216 0x2c00440038022 0x1400e40038006)) (q (w 0xc004800d0036 0x14c34e8146800f 0x420e800500ee 0x1e00380030012) (w 0x24002800d0dad 0x15403b400b8006 0x24000841d000a 0x3800b0006))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h44 h52 h56 h58 h59 h62 h63 h64 h75 h76 h79 h80 h92 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R (R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92) u108 108)
  have u68 := (R (R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92) u108 108)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1490 85),Z2387,Z3981⟩,⟨(R u79 Z657 79),Z1724,Z2675,Z4068⟩,⟨Z983,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),Z4151⟩,⟨Z1180,(R u57 Z2076 57),Z3519,Z1180⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1541,Z2439,Z4008⟩,⟨(R u14 Z793 14),(R Z1763 u66 66),(R u37 (R u21 Z2719 21) 37),Z4086⟩,⟨(R u21 Z1046 21),Z1957,(R u63 (R u57 Z3118 57) 63),(R u21 Z1046 21)⟩,⟨Z1216,Z2188,Z3635,Z1216⟩⟩,⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),(R u79 Z1587 79),Z2511,Z4031⟩,⟨Z898,Z1800,(R u63 (R u56 Z2811 56) 63),Z4107⟩,⟨(R u21 Z1078 21),(R u101 Z1996 101),Z3303,(R u21 Z1078 21)⟩,⟨(R u121 Z1274 121),(R u37 Z2284 37),Z3703,(R u121 Z1274 121)⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),(R (R Z1653 u80 80) u92 92),Z2594,Z4050⟩,⟨Z941,(R Z1865 u108 108),(R u57 Z2923 57),Z4127⟩,⟨(R u21 Z1131 21),(R u56 Z2030 56),Z3424,(R u21 Z1131 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u14 Z2342 14),Z3868,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u14 Z1503 14),(R u63 Z2399 63),Z3986⟩,⟨(R u14 Z681 14),Z1728,Z2682,Z4072⟩,⟨Z990,(R u37 Z1908 37),(R u121 Z3029 121),(R Z4158 u62 62)⟩,⟨(R u56 Z1191 56),(R u121 Z2096 121),Z3525,(R u56 Z1191 56)⟩⟩,⟨⟨(R u65 Z130 65),Z1554,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4018⟩,⟨(R u21 (R u1 Z836 1) 21),Z1772,(R u101 (R u85 Z2745 85) 101),Z4090⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),(R Z3206 u122 122),(R u85 Z1060 85)⟩,⟨(R Z1230 u120 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3645,(R Z1230 u120 120)⟩⟩,⟨⟨(R u79 Z335 79),Z1606,Z2560,Z4036⟩,⟨Z902,Z1811,(R u63 (R u56 Z2815 56) 63),(R Z4112 u62 62)⟩,⟨(R u21 Z1083 21),(R u101 Z2000 101),(R (R Z3314 u120 120) u127 127),(R u21 Z1083 21)⟩,⟨Z1293,(R Z2299 u173 173),Z3757,Z1293⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1658 u80 80) u92 92),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4054⟩,⟨Z946,(R u37 Z1880 37),(R u57 Z2927 57),Z4133⟩,⟨(R u21 Z1142 21),Z2044,Z3470,(R u21 Z1142 21)⟩,⟨(R (R Z1390 u75 75) u92 92),Z2356,Z3902,(R (R Z1390 u75 75) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u14 Z1514 14),Z2413,Z3992⟩,⟨(R (R u14 (R Z696 u10 10) 14) u142 142),Z1735,Z2689,(R Z4077 u62 62)⟩,⟨(R (R (R (R Z1015 u4 4) u28 28) u52 52) u148 148),(R Z1931 u166 166),Z3052,(R (R (R (R Z1015 u4 4) u28 28) u52 52) u148 148)⟩,⟨Z1196,Z2117,Z3560,Z1196⟩⟩,⟨⟨(R u76 (R u68 Z176 68) 76),(R u63 Z1562 63),(R Z2482 u108 108),Z4022⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,(R u56 Z2766 56),Z4097⟩,⟨(R u85 Z1065 85),(R u37 Z1972 37),(R u63 Z3225 63),(R u85 Z1065 85)⟩,⟨(R u57 Z1239 57),(R (R Z2218 u75 75) u108 108),Z3663,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1627 u28 28) u160 160),Z2574,Z4040⟩,⟨Z908,Z1819,(R (R Z2856 u120 120) u127 127),Z4117⟩,⟨(R u85 Z1104 85),Z2018,Z3319,(R u85 Z1104 85)⟩,⟨(R (R (R Z1313 u10 10) u58 58) u154 154),(R u101 Z2320 101),Z3773,(R (R (R Z1313 u10 10) u58 58) u154 154)⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u78 78),(R u37 (R u1 Z1677 1) 37),Z2626,Z4058⟩,⟨Z959,(R u101 Z1890 101),(R u121 Z2936 121),Z4138⟩,⟨(R u85 Z1156 85),Z2052,Z3496,(R u85 Z1156 85)⟩,⟨Z1447,Z2367,Z3907,Z1447⟩⟩⟩,⟨⟨⟨Z88,Z1530,(R u79 Z2426 79),Z4000⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1752,(R Z2699 u120 120),Z4082⟩,⟨(R u68 Z1025 68),(R u101 Z1936 101),(R (R (R Z3102 u92 92) u108 108) u122 122),(R u68 Z1025 68)⟩,⟨(R u56 Z1201 56),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3611,(R u56 Z1201 56)⟩⟩,⟨⟨(R u76 (R u68 Z187 68) 76),Z1580,(R (R Z2486 u80 80) u108 108),Z4026⟩,⟨Z883,Z1791,Z2797,Z4103⟩,⟨(R u85 Z1073 85),(R u101 Z1986 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u85 Z1073 85)⟩,⟨(R u57 Z1251 57),(R Z2222 u75 75),Z3670,(R u57 Z1251 57)⟩⟩,⟨⟨Z406,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z4044⟩,⟨Z927,(R (R (R (R Z1844 u4 4) u44 44) u52 52) u164 164),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z4122 u62 62)⟩,⟨(R u85 Z1110 85),Z2024,Z3325,(R u85 Z1110 85)⟩,⟨Z1355,Z2330,Z3817,Z1355⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R u101 (R u65 Z1703 65) 101),Z2643,(R Z4063 u62 62)⟩,⟨Z971,(R u101 Z1895 101),(R u121 Z2940 121),Z4145⟩,⟨(R u85 Z1167 85),Z2064,Z3503,(R u85 Z1167 85)⟩,⟨(R u21 Z1462 21),(R Z2379 u78 78),Z3911,(R u21 Z1462 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1496,(R u63 Z2388 63),Z3982⟩,⟨(R u79 Z660 79),Z1725,Z2676,Z4069⟩,⟨Z984,Z1905,(R (R u121 Z2945 121) u122 122),(R Z4152 u62 62)⟩,⟨Z1182,(R u57 Z2080 57),Z3521,Z1182⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z1544,Z2444,Z4012⟩,⟨Z797,Z1765,(R u37 (R u21 Z2720 21) 37),Z4087⟩,⟨(R u21 Z1050 21),Z1958,(R u121 Z3137 121),(R u21 Z1050 21)⟩,⟨Z1219,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3639,Z1219⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R u79 Z1591 79),(R u121 Z2516 121),(R Z4032 u62 62)⟩,⟨Z899,Z1801,(R u56 Z2812 56),Z4108⟩,⟨(R u21 Z1079 21),(R u101 Z1997 101),Z3306,(R u21 Z1079 21)⟩,⟨(R u121 Z1277 121),(R u37 Z2287 37),Z3746,(R u121 Z1277 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z1655 u80 80) u92 92),Z2610,Z4051⟩,⟨Z943,(R u37 Z1873 37),(R u57 Z2924 57),Z4128⟩,⟨(R u21 Z1133 21),(R u56 Z2031 56),Z3427,(R u21 Z1133 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u14 Z2344 14),Z3899,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u14 Z1506 14),(R Z2404 u15 15),Z3988⟩,⟨(R u14 Z685 14),Z1729,Z2683,Z4073⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1910 37),(R u121 Z3039 121),(R Z4159 u62 62)⟩,⟨Z1193,(R u121 Z2100 121),Z3545,Z1193⟩⟩,⟨⟨(R u76 (R u68 Z172 68) 76),(R u63 Z1557 63),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4019⟩,⟨(R u21 (R u1 Z842 1) 21),Z1773,(R u101 (R u85 Z2746 85) 101),Z4092⟩,⟨(R u85 Z1061 85),(R u37 Z1969 37),(R Z3207 u122 122),(R u85 Z1061 85)⟩,⟨(R Z1231 u120 120),Z2207,Z3649,(R Z1231 u120 120)⟩⟩,⟨⟨Z336,Z1608,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4037⟩,⟨Z903,Z1813,(R u63 Z2823 63),Z4114⟩,⟨(R u21 Z1085 21),Z2011,(R (R Z3315 u120 120) u127 127),(R u21 Z1085 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3765,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z1659,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4055⟩,⟨Z954,(R u37 Z1885 37),(R u57 Z2928 57),Z4134⟩,⟨(R u21 Z1143 21),Z2046,Z3488,(R u21 Z1143 21)⟩,⟨(R (R Z1391 u75 75) u92 92),Z2358,Z3903,(R (R Z1391 u75 75) u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u14 Z1517 14),(R u79 Z2415 79),Z3994⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z1737,Z2693,Z4079⟩,⟨Z1016,(R u101 Z1932 101),(R (R Z3099 u108 108) u122 122),Z1016⟩,⟨(R u56 Z1197 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3602,(R u56 Z1197 56)⟩⟩,⟨⟨(R u76 (R u68 Z184 68) 76),(R u63 Z1566 63),(R (R Z2483 u80 80) u108 108),Z4023⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,(R u56 Z2769 56),Z4098⟩,⟨(R u85 Z1066 85),(R u37 Z1974 37),(R u63 Z3227 63),(R u85 Z1066 85)⟩,⟨(R u57 Z1242 57),(R (R Z2219 u75 75) u108 108),Z3665,(R u57 Z1242 57)⟩⟩,⟨⟨Z353,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2579,Z4041⟩,⟨Z920,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2862 56),Z4118⟩,⟨(R u85 Z1106 85),(R u56 Z2019 56),Z3321,(R u85 Z1106 85)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3774,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z528,(R u37 (R u1 Z1678 1) 37),Z2630,Z4059⟩,⟨Z962,(R u101 Z1891 101),(R u121 Z2937 121),(R Z4139 u62 62)⟩,⟨(R u85 Z1157 85),Z2055,Z3498,(R u85 Z1157 85)⟩,⟨(R u21 Z1449 21),Z2369,Z3908,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1533,(R Z2429 u127 127),Z4002⟩,⟨(R u79 (R Z776 u75 75) 79),Z1755,Z2700,Z4083⟩,⟨(R u68 Z1034 68),(R u101 Z1937 101),(R (R (R Z3104 u92 92) u108 108) u122 122),(R u68 Z1034 68)⟩,⟨(R u56 Z1202 56),(R (R Z2164 u108 108) u122 122),Z3612,(R u56 Z1202 56)⟩⟩,⟨⟨(R u68 (R Z190 u66 66) 68),(R u79 Z1582 79),(R (R Z2487 u80 80) u108 108),Z4027⟩,⟨Z894,Z1796,(R Z2802 u120 120),Z4104⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1256,Z2276,Z3689,Z1256⟩⟩,⟨⟨(R u1 Z417 1),Z1634,(R Z2591 u122 122),Z4045⟩,⟨(R Z930 u66 66),Z1845,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4124⟩,⟨(R u85 Z1111 85),(R u56 Z2025 56),Z3327,(R u85 Z1111 85)⟩,⟨Z1358,(R u14 Z2333 14),Z3823,Z1358⟩⟩,⟨⟨Z618,(R u101 (R u65 Z1704 65) 101),Z2644,Z4065⟩,⟨Z980,(R u101 Z1896 101),(R u121 Z2941 121),(R Z4146 u62 62)⟩,⟨(R u85 Z1168 85),(R u57 Z2067 57),Z3505,(R u85 Z1168 85)⟩,⟨(R u21 Z1467 21),Z2382,Z3913,(R u21 Z1467 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1500,(R u63 Z2390 63),Z3983⟩,⟨(R (R Z669 u69 69) u78 78),Z1726,Z2677,Z4070⟩,⟨Z985,(R u37 Z1906 37),(R u121 Z3027 121),Z4156⟩,⟨Z1187,Z2086,Z3522,Z1187⟩⟩,⟨⟨(R u65 Z126 65),(R Z1547 u78 78),Z2450,(R Z4014 u62 62)⟩,⟨(R (R Z802 u12 12) u15 15),Z1770,(R u101 (R u85 Z2736 85) 101),Z4088⟩,⟨(R u21 Z1057 21),(R u37 Z1959 37),(R u121 Z3138 121),(R u21 Z1057 21)⟩,⟨Z1222,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3641,Z1222⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1596 79),Z2541,Z4034⟩,⟨Z900,Z1808,(R u56 Z2813 56),Z4109⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),Z3309,(R u21 Z1080 21)⟩,⟨Z1282,(R u37 Z2290 37),Z3752,Z1282⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z1656 u80 80),Z2613,Z4052⟩,⟨Z944,(R u37 Z1875 37),(R u57 Z2925 57),Z4130⟩,⟨(R u21 Z1140 21),Z2033,Z3430,(R u21 Z1140 21)⟩,⟨(R (R Z1388 u75 75) u92 92),(R u14 Z2347 14),Z3900,(R (R Z1388 u75 75) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1511,Z2409,Z3990⟩,⟨(R u14 Z687 14),Z1730,Z2687,Z4074⟩,⟨(R (R (R (R Z1013 u4 4) u28 28) u52 52) u148 148),(R u37 Z1911 37),(R u121 Z3040 121),(R Z4165 u62 62)⟩,⟨Z1194,(R u121 Z2102 121),Z3546,Z1194⟩⟩,⟨⟨(R u68 Z174 68),Z1558,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4020⟩,⟨(R u21 (R u1 Z847 1) 21),Z1774,Z2753,Z4093⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),(R Z3209 u122 122),(R u85 Z1062 85)⟩,⟨(R Z1232 u120 120),Z2213,Z3651,(R Z1232 u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z1614,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4038⟩,⟨Z904,Z1814,(R u63 Z2824 63),Z4115⟩,⟨(R u21 Z1086 21),Z2016,Z3317,(R u21 Z1086 21)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3767,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4056⟩,⟨Z956,(R u37 (R Z1888 u5 5) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4135⟩,⟨(R u21 Z1144 21),Z2048,Z3491,(R u21 Z1144 21)⟩,⟨(R (R Z1392 u75 75) u92 92),Z2361,Z3905,(R (R Z1392 u75 75) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1522 u62 62),(R u79 Z2417 79),Z3996⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),Z1749,(R Z2696 u120 120),Z4080⟩,⟨(R u68 Z1021 68),(R u101 Z1933 101),(R (R Z3100 u92 92) u122 122),(R u68 Z1021 68)⟩,⟨Z1199,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3608,Z1199⟩⟩,⟨⟨(R u76 (R u68 Z185 68) 76),(R u63 Z1571 63),(R (R Z2484 u80 80) u108 108),Z4024⟩,⟨(R u85 (R u65 Z873 65) 85),Z1787,(R Z2778 u62 62),(R Z4099 u62 62)⟩,⟨(R u85 Z1068 85),(R Z1983 u167 167),(R u63 Z3231 63),(R u85 Z1068 85)⟩,⟨(R u57 Z1245 57),(R (R Z2220 u75 75) u108 108),Z3666,(R u57 Z1245 57)⟩⟩,⟨⟨(R u68 Z386 68),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2580,Z4042⟩,⟨Z922,(R (R (R (R Z1842 u4 4) u44 44) u52 52) u164 164),(R u56 Z2869 56),Z4119⟩,⟨(R u85 Z1107 85),Z2022,Z3322,(R u85 Z1107 85)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2325,Z3811,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z532,(R u101 (R u65 Z1692 65) 101),Z2641,Z4060⟩,⟨Z967,(R u101 Z1892 101),(R u121 Z2938 121),Z4141⟩,⟨(R u85 Z1159 85),(R Z2060 u120 120),Z3500,(R u85 Z1159 85)⟩,⟨(R u21 Z1452 21),Z2372,Z3909,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1537,Z2435,Z4004⟩,⟨(R u14 Z791 14),(R Z1760 u66 66),(R u37 (R u21 Z2710 21) 37),Z4084⟩,⟨(R Z1037 u92 92),(R u101 Z1939 101),Z3105,(R Z1037 u92 92)⟩,⟨Z1203,Z2170,Z3613,Z1203⟩⟩,⟨⟨(R Z270 u5 5),Z1584,Z2488,Z4028⟩,⟨Z896,Z1797,(R Z2803 u120 120),Z4105⟩,⟨Z1076,(R u101 Z1988 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z1076⟩,⟨(R u121 Z1265 121),(R u37 Z2278 37),Z3690,(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z420 1),Z1636,(R Z2592 u122 122),Z4047⟩,⟨(R Z932 u66 66),(R u68 Z1854 68),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4125⟩,⟨Z1129,(R u56 Z2028 56),Z3328,Z1129⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u14 Z2336 14),Z3854,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z1712,Z2645,Z4066⟩,⟨Z981,(R u101 Z1898 101),(R u121 Z2942 121),Z4148⟩,⟨(R u85 Z1169 85),(R u57 Z2070 57),Z3506,(R u85 Z1169 85)⟩,⟨(R u85 Z1487 85),Z2383,Z3915,(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1501,(R u63 Z2394 63),Z3984⟩,⟨(R u14 Z674 14),Z1727,Z2681,Z4071⟩,⟨Z989,(R u37 Z1907 37),(R u121 Z3028 121),Z4157⟩,⟨(R u56 Z1189 56),(R u121 Z2093 121),Z3524,(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z127 65),Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4017⟩,⟨Z830,Z1771,(R u101 (R u85 Z2742 85) 101),Z4089⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),(R Z3205 u122 122),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1225,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3644,Z1225⟩⟩,⟨⟨(R u79 Z334 79),(R Z1601 u127 127),Z2551,Z4035⟩,⟨Z901,Z1810,(R u63 (R u56 Z2814 56) 63),Z4111⟩,⟨(R u21 Z1081 21),(R u101 Z1999 101),(R (R Z3312 u120 120) u127 127),(R u21 Z1081 21)⟩,⟨Z1288,(R u37 Z2296 37),Z3756,Z1288⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1657 u80 80) u92 92),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4053⟩,⟨Z945,(R u37 Z1879 37),(R u57 Z2926 57),(R Z4131 u62 62)⟩,⟨(R u21 Z1141 21),Z2042,Z3446,(R u21 Z1141 21)⟩,⟨(R Z1389 u92 92),(R Z2350 u62 62),Z3901,(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u14 Z1512 14),(R u79 Z2412 79),Z3991⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),Z1732,Z2688,Z4076⟩,⟨(R (R (R (R Z1014 u4 4) u28 28) u52 52) u148 148),(R u37 Z1913 37),(R u121 Z3041 121),(R (R (R (R Z1014 u4 4) u28 28) u52 52) u148 148)⟩,⟨(R u56 Z1195 56),(R u121 Z2106 121),Z3559,(R u56 Z1195 56)⟩⟩,⟨⟨(R u76 (R u68 Z175 68) 76),(R u63 Z1560 63),Z2463,Z4021⟩,⟨(R u21 (R u1 Z849 1) 21),Z1775,(R u56 Z2765 56),Z4094⟩,⟨(R u85 Z1064 85),(R u37 Z1971 37),(R Z3210 u122 122),(R u85 Z1064 85)⟩,⟨Z1235,(R Z2217 u108 108),Z3661,Z1235⟩⟩,⟨⟨(R u79 Z344 79),Z1620,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4039⟩,⟨Z906,Z1818,(R (R Z2853 u120 120) u127 127),Z4116⟩,⟨(R u85 Z1103 85),(R u56 Z2017 56),Z3318,(R u85 Z1103 85)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3769,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 (R u74 Z501 74) 76),(R u37 (R u1 Z1672 1) 37),Z2625,Z4057⟩,⟨Z957,(R u101 Z1889 101),(R u121 Z2935 121),Z4136⟩,⟨(R Z1154 u151 151),Z2050,Z3495,(R Z1154 u151 151)⟩,⟨(R Z1393 u75 75),Z2366,Z3906,(R Z1393 u75 75)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1527,(R u79 Z2421 79),Z3998⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1750,(R Z2698 u120 120),Z4081⟩,⟨Z1022,(R u101 Z1934 101),(R (R (R Z3101 u92 92) u108 108) u122 122),Z1022⟩,⟨(R u56 Z1200 56),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3610,(R u56 Z1200 56)⟩⟩,⟨⟨(R u68 Z186 68),(R Z1574 u15 15),(R Z2485 u80 80),Z4025⟩,⟨(R u85 (R u65 Z875 65) 85),Z1788,Z2796,(R Z4100 u62 62)⟩,⟨(R u85 Z1069 85),(R u101 Z1985 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u85 Z1069 85)⟩,⟨(R u57 Z1248 57),(R (R Z2221 u75 75) u108 108),Z3668,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z403 u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z4043⟩,⟨Z924,(R (R (R (R Z1843 u4 4) u44 44) u52 52) u164 164),(R u56 Z2875 56),Z4121⟩,⟨(R u85 Z1109 85),(R u56 Z2023 56),Z3323,(R u85 Z1109 85)⟩,⟨Z1341,Z2329,Z3816,Z1341⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u101 (R u65 Z1698 65) 101),Z2642,Z4062⟩,⟨Z970,(R u101 Z1894 101),(R u121 Z2939 121),Z4143⟩,⟨(R u85 Z1166 85),(R Z2061 u120 120),Z3501,(R u85 Z1166 85)⟩,⟨(R u21 Z1458 21),(R Z2377 u78 78),Z3910,(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1539,Z2437,Z4007⟩,⟨(R u14 Z792 14),(R Z1761 u66 66),(R u37 (R u21 Z2716 21) 37),Z4085⟩,⟨(R u21 Z1044 21),(R u101 Z1941 101),(R u63 (R u57 Z3117 57) 63),(R u21 Z1044 21)⟩,⟨Z1213,Z2183,Z3632,Z1213⟩⟩,⟨⟨Z289,(R u79 Z1585 79),(R u57 Z2490 57),Z4029⟩,⟨Z897,Z1799,Z2806,Z4106⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),Z3302,(R u21 Z1077 21)⟩,⟨(R u121 Z1268 121),(R u37 Z2281 37),Z3694,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z421 1),Z1641,(R Z2593 u122 122),(R Z4048 u62 62)⟩,⟨Z936,(R u68 Z1863 68),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4126⟩,⟨(R u21 Z1130 21),Z2029,Z3372,(R u21 Z1130 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2340,Z3866,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z656 79),Z1723,Z2646,Z4067⟩,⟨Z982,(R u101 Z1901 101),(R u121 Z2943 121),Z4149⟩,⟨(R u85 Z1170 85),(R u57 Z2074 57),Z3517,(R u85 Z1170 85)⟩,⟨(R u85 Z1488 85),(R u63 Z2385 63),(R Z3916 u62 62),(R u85 Z1488 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
