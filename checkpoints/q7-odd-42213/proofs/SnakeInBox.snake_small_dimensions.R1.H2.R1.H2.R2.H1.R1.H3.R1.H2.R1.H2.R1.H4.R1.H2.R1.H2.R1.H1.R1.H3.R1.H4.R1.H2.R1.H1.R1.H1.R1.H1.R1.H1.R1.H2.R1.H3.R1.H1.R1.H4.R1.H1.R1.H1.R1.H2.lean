import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2693040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131956831289446) (lf 57349) (lf 57349)) (lf 106114751783057) (lf 120960574963908) (lf 3244331)) (node (lf 113811198713999) (lf 35738222026805) (lf 1153045214430625952) (lf 3391845)) (node (lf 855771900802187406) (lf 1613893) (lf 7584210991) (lf 117658348077086)) (node (lf 828759099802173604) (lf 7315628109) (lf 1007707) (lf 16912908340))) (node (node (lf 4630585349) (lf 434227) (lf 745555) (lf 3391803)) (node (lf 7748434236364146507923) (lf 1564735) (lf 129757741858980) (lf 3441009)) (node (lf 1466531) (lf 56630687883271) (lf 1657386792662171696) (lf 1597475)) (node (lf 1053944579064430754) (lf 16040730831) (lf 1007679) (lf 14362894422))) (node (node (lf 2617319431) (lf 103916265447573) (lf 6241820749) (lf 3342663)) (node (lf 98966046916740) (lf 1581121) (lf 1108012517094375590) (lf 3219847)) (node (lf 125906229502117) (lf 14027382921) (lf 811091) (lf 16107044899)) (node (lf 15906218125) (lf 132506252353743) (lf 3187075) (lf 117661971955796))) (node (node (lf 2751537157) (lf 136901614280873) (lf 794703) (lf 3359063)) (node (lf 102815008776339) (lf 141300197695649) (lf 13429734148749316948012) (lf 116557896908816)) (node (lf 783718705347707014) (lf 1695949) (lf 16712130775) (lf 15771959336)) (node (lf 1450033) (lf 14430150867) (lf 3473689) (lf 16913186902)))) (node (node (node (node (lf 1204357) (lf 16108052592) (lf 1204357) (lf 1204357)) (lf 132503030833321) (lf 120960574849172) (lf 3211569)) (node (lf 10035389090457605734408) (lf 4362575925) (lf 6913040483) (lf 3408231)) (node (lf 123708011454623) (lf 11953940561512599404548) (lf 132507191861423) (lf 10604077086)) (node (lf 828759099802157192) (lf 14832738501) (lf 16980598971) (lf 117660629778496))) (node (node (lf 9463472261) (lf 417811) (lf 16846135515) (lf 3440961)) (node (lf 5704425491) (lf 4362592287) (lf 1892455) (lf 3359091)) (node (lf 55528357437477) (lf 15503843527) (lf 141303419363537) (lf 14228414548)) (node (lf 7315267629) (lf 1712209) (lf 141304224751841) (lf 15302418532))) (node (node (lf 11208302727) (lf 846777897163571348) (lf 123709890928845) (lf 3293515)) (node (lf 118208171532435) (lf 175926223028284) (lf 893035) (lf 3408255)) (node (lf 8412526037914533249156) (lf 13289160840) (lf 2056439) (lf 2064419)) (node (lf 7449485359) (lf 16174948557) (lf 3326211) (lf 14227955796))) (node (node (lf 9731907717) (lf 136352328261800) (lf 745503) (lf 3539287)) (node (lf 119857371898002) (lf 9445602264933595480224) (lf 139104396091597) (lf 126453501706256)) (node (lf 22542605918217) (lf 1695939) (lf 3080313) (lf 105565196386356)) (node (lf 35737416605737) (lf 14430134419) (lf 3293467) (lf 15772418144)))) (node (node (node (node (lf 1335431) (lf 2064619) (lf 1335431) (lf 1335431)) (lf 106114751733905) (lf 135254360342726) (lf 3506485)) (node (lf 7674638256168252850312) (lf 139101174472891) (lf 1876069) (lf 3539303)) (node (lf 123158188531856) (lf 15369674949) (lf 1080995317913600174) (lf 16912728094)) (node (lf 1433773) (lf 15906480269) (lf 141304224653501) (lf 12885778496))) (node (node (lf 10000375941) (lf 1482805) (lf 1126020867820241050) (lf 3547567)) (node (lf 696341) (lf 4228341791) (lf 1612349146651181094) (lf 3375481)) (node (lf 55528894275589) (lf 15503777927) (lf 1153054011731837104) (lf 15033720928)) (node (lf 11879686309) (lf 53331750395921) (lf 141304224555201) (lf 1925187))) (node (node (lf 13355835527) (lf 4228276263) (lf 1008927827197329612) (lf 3244369)) (node (lf 18790645768) (lf 106115691421873) (lf 1941739) (lf 86871082516496)) (node (lf 2751782919) (lf 630851) (lf 2056419) (lf 11274838056)) (node (lf 12819243183) (lf 15101206673) (lf 3482023) (lf 16913170516))) (node (node (lf 1140957189) (lf 4228341811) (lf 647199) (lf 3408225)) (node (lf 1279072875734843412) (lf 565315) (lf 8855504637150434525356) (lf 136349106503696)) (node (lf 1333088032240467976) (lf 1925339) (lf 3080313) (lf 117659824472116)) (node (lf 35737416572945) (lf 51132995510293) (lf 3326245) (lf 126459138850916)))) (node (node (node (lf 873787397950718084) (lf 8855301943827497320616) (lf 135254360244374) (lf 3424567)) (node (lf 10403111059) (lf 139101174472877) (lf 13134568224772871192612) (lf 3342701)) (node (lf 417827) (lf 125908377182341) (lf 62129856946225) (lf 12080930868)) (node (lf 1433763) (lf 647239) (lf 1153060609606910140) (lf 16913006656))) (node (node (lf 13221666949) (lf 1387137825643986964) (lf 6241869909) (lf 3342661)) (node (lf 3556941829) (lf 516127) (lf 127008828350631) (lf 3473785)) (node (lf 125905692598437) (lf 127008023044231) (lf 1153054011597390000) (lf 15436374118)) (node (lf 11611185293) (lf 12396716465226540220432) (lf 141303419248833) (lf 16643981379))) (node (node (lf 1122313) (lf 20804255782) (lf 794715) (lf 3391829)) (node (lf 2293768) (lf 106115557171377) (lf 1941613) (lf 98965710602256)) (node (lf 6912532487) (lf 745551) (lf 1859763) (lf 123156577386536)) (node (lf 16040452263) (lf 5839167571) (lf 3522833) (lf 14362173526))) (node (node (lf 112161729912964) (lf 12550824091) (lf 193520556802128) (lf 3514795)) (node (lf 88521357615255) (lf 1614019) (lf 7584211047) (lf 98966650126366)) (node (lf 101716168335497) (lf 7315529805) (lf 140754200477880) (lf 12080472116)) (node (lf 91880723694654925561987088) (lf 12544200348022960848916) (lf 3457321) (lf 136354743648356))))) (node (node (node (node (node (lf 548869) (lf 136354877866086) (lf 548869) (lf 548869)) (lf 132504104607919) (lf 120960574963860) (lf 3309867)) (node (lf 96217938911367) (lf 4362575931) (lf 140752589553824) (lf 3457381)) (node (lf 855771900802154638) (lf 55531042086981) (lf 110620845065368920025317422) (lf 123155906297886)) (node (lf 792726454291169416) (lf 14027432133) (lf 1007675) (lf 12885450816))) (node (node (lf 2483200005) (lf 3959857203) (lf 1007707) (lf 3350935)) (node (lf 1220629) (lf 4362592315) (lf 125909249589412) (lf 3457393)) (node (lf 1859747) (lf 12027664488512300269574) (lf 13577312605488510795824) (lf 1335363)) (node (lf 3288703013) (lf 16040714439) (lf 909375) (lf 15033172035))) (node (node (lf 4764803079) (lf 101716973625493) (lf 123709890978005) (lf 3162443)) (node (lf 116558232961156) (lf 35738356260913) (lf 1108016365720617126) (lf 3416479)) (node (lf 125906229436549) (lf 13960265924) (lf 811059) (lf 16107462768)) (node (lf 1433647) (lf 123709085573265) (lf 3227907) (lf 123159530176596))) (node (node (lf 2751602697) (lf 136902151184553) (lf 794655) (lf 3408215)) (node (lf 120407194820755) (lf 7121298999747529801888) (lf 13429720636300764741676) (lf 117657408552976)) (node (lf 1035923583015338118) (lf 1679555) (lf 16577781975) (lf 131952670539816)) (node (lf 35737416622121) (lf 14698586323) (lf 3490073) (lf 125359358771296)))) (node (node (node (node (lf 1335429) (lf 16643981419) (lf 1335429) (lf 1335429)) (lf 106114751766673) (lf 1761367) (lf 3375413)) (node (lf 7674566190327676371080) (lf 4362575917) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 123708011454609) (lf 14295867589) (lf 131407143362735) (lf 15771877406)) (node (lf 385069) (lf 15906480325) (lf 16846119099) (lf 123158187999296))) (node (node (lf 10000343173) (lf 12550840499) (lf 14832853147) (lf 3473729)) (node (lf 3556941843) (lf 532543) (lf 56631493189671) (lf 3391859)) (node (lf 55528894308389) (lf 13893165191) (lf 141303419347153) (lf 14362001443)) (node (lf 7315234853) (lf 62128917192783) (lf 141304224751809) (lf 15435874371))) (node (node (lf 13355786375) (lf 828761849185206420) (lf 139103322218709) (lf 3342667)) (node (lf 118208171532423) (lf 1441187619047702576) (lf 909419) (lf 3441023)) (node (lf 1368103) (lf 13960265864) (lf 2023651) (lf 2064547)) (node (lf 7449468967) (lf 14027432081) (lf 3350935) (lf 15772319828))) (node (node (lf 11342520453) (lf 1531963) (lf 712783) (lf 3211615)) (node (lf 119859250946194) (lf 9445602264933327044768) (lf 139104396091565) (lf 9664552976)) (node (lf 26940786663433) (lf 1794255) (lf 3080313) (lf 12080144436)) (node (lf 26941055115281) (lf 14698569875) (lf 3391773) (lf 131956428636256)))) (node (node (node (node (lf 1597575) (lf 136355548954736) (lf 1597575) (lf 1597575)) (lf 132504104607913) (lf 118211594469526) (lf 3522869)) (node (lf 7674638256168252833928) (lf 139100906021045) (lf 1603340847750594628) (lf 3178861)) (node (lf 1335331) (lf 14295801989) (lf 1076488969238724782) (lf 11274616867)) (node (lf 1417379) (lf 8707854109071898083468) (lf 141304224522429) (lf 15772155968))) (node (node (lf 11074117765) (lf 33538661834789) (lf 1810525) (lf 3178821)) (node (lf 3556941829) (lf 516155) (lf 1612345298024710182) (lf 3408249)) (node (lf 88253503491431971867082756) (lf 127008023109831) (lf 1085498367919390896) (lf 15301640227)) (node (lf 11879686285) (lf 62127843418129) (lf 141303956250849) (lf 1597547))) (node (node (lf 11208417415) (lf 170428463464486) (lf 1135030266232520916) (lf 3293521)) (node (lf 18790645768) (lf 106115691389105) (lf 1958123) (lf 9663963152)) (node (lf 6912548903) (lf 745549) (lf 2056403) (lf 13087604776)) (node (lf 16040468655) (lf 16174948497) (lf 3514795) (lf 123159664394326))) (node (node (lf 5167521805) (lf 94905178124558541550665754) (lf 12913153246644708950046) (lf 3440993)) (node (lf 1279072875734843404) (lf 581699) (lf 9298240007368015970476) (lf 16912613392)) (node (lf 1333091880732508168) (lf 1053962173398220994) (lf 141303956299961) (lf 123157382692916)) (node (lf 62126769446953) (lf 1531274456545771588) (lf 3375401) (lf 15301697636)))) (node (node (node (lf 1089541) (lf 8855234388183685070992) (lf 1108003719927611542) (lf 3473719)) (node (lf 14161207443) (lf 139100905971885) (lf 1603340847750348836) (lf 3211631)) (node (lf 811043) (lf 8412670172895966150788) (lf 62129856716849) (lf 12885426211)) (node (lf 1532079) (lf 7449731143) (lf 1153060609606779068) (lf 14227767363))) (node (node (lf 13221798021) (lf 1387141674136010772) (lf 53332555767885) (lf 3211591)) (node (lf 5704687637) (lf 106115691405471) (lf 1108016365720846534) (lf 3506553)) (node (lf 99517145063557) (lf 8486466157489704943750) (lf 1007715) (lf 1925155)) (node (lf 15906218149) (lf 15101206735) (lf 1157563658807279808) (lf 16644595832))) (node (node (lf 1140924423) (lf 170428463464486) (lf 6510272591) (lf 3473749)) (node (lf 18790645768) (lf 106115557171361) (lf 62129722662989) (lf 105562780467216)) (node (lf 127005338443943) (lf 745539) (lf 1728691) (lf 125355600674856)) (node (lf 16040583343) (lf 6107603027) (lf 3375385) (lf 15772336214))) (node (node (lf 87420906365063) (lf 16845856923) (lf 140752589652176) (lf 3539297)) (node (lf 105014031999119) (lf 1630403) (lf 62129856897103) (lf 105563719991326)) (node (lf 97318121808009) (lf 5436448781) (lf 16712122552) (lf 15772057652)) (node (lf 91882494649641645491191824) (lf 1531274456545656852) (lf 3522857) (lf 16913301604))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913317990) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030849681) (lf 117112082825364) (lf 3326251)) (node (lf 113811198828687) (lf 4094124085) (lf 1153045214430625952) (lf 3539301)) (node (lf 106113677910161) (lf 55531042021381) (lf 132507192058063) (lf 125354929586206)) (node (lf 828755251310133384) (lf 14832771277) (lf 8255135803) (lf 13087801408))) (node (node (lf 4630683653) (lf 3557187603) (lf 745499) (lf 3375425)) (node (lf 172051) (lf 4362592315) (lf 1062975421309026468) (lf 3482023)) (node (lf 1351717) (lf 12027736546106338197510) (lf 1657386792661942320) (lf 1597603)) (node (lf 4094042157) (lf 16040714383) (lf 210014909087806) (lf 15033983072))) (node (node (lf 4765048839) (lf 103915996881045) (lf 139103322218715) (lf 3195211)) (node (lf 116560313360530) (lf 1441187619047702576) (lf 9076870067985174806694) (lf 3359103)) (node (lf 6641602578041397330052) (lf 114362498449544) (lf 679987) (lf 16643981347)) (node (lf 3288719399) (lf 132505178595473) (lf 3252619) (lf 125358553464916))) (node (node (lf 9731907719) (lf 105565532881064) (lf 745559) (lf 3473751)) (node (lf 120409073901723) (lf 9445602264933595545776) (lf 139104396091621) (lf 123154966773776)) (node (lf 1384489) (lf 1794253) (lf 2039929) (lf 136350717116456)) (node (lf 62125695688745) (lf 14295916691) (lf 3522841) (lf 126458870415456)))) (node (node (node (node (lf 1597573) (lf 16644923512) (lf 1597573) (lf 1597573)) (lf 132504104607917) (lf 5839151175) (lf 3391797)) (node (lf 7674638247921714299016) (lf 4094074925) (lf 15504023779) (lf 3457383)) (node (lf 105563922088080) (lf 15369609413) (lf 1080995317913796814) (lf 131951999451166)) (node (lf 876603) (lf 13758931085) (lf 141304224768237) (lf 125357211287616))) (node (node (lf 11074084997) (lf 12148170899) (lf 14698569883) (lf 3506497)) (node (lf 172037) (lf 4362592303) (lf 61029808136231) (lf 3539315)) (node (lf 55528088969221) (lf 15503909063) (lf 132507057660081) (lf 14362632278)) (node (lf 7315365933) (lf 62127843434513) (lf 141304224686305) (lf 15436636262))) (node (node (lf 10134610055) (lf 846776247694688404) (lf 139103322218701) (lf 3178833)) (node (lf 86871553228934) (lf 175926223028272) (lf 876643) (lf 3473791)) (node (lf 3154452519) (lf 13960249480) (lf 2023635) (lf 98967321215016)) (node (lf 7449600047) (lf 132506252353741) (lf 3416479) (lf 131955623329876))) (node (node (lf 11342585993) (lf 4228358203) (lf 5839118367) (lf 3318163)) (node (lf 6241296397) (lf 9445602263833815416992) (lf 139104127590605) (lf 15771762704)) (node (lf 26940786647049) (lf 1925327) (lf 3080313) (lf 13087703092)) (node (lf 62125695672361) (lf 1744981) (lf 3522845) (lf 136354475212896)))) (node (node (node (node (lf 1335443) (lf 16913399920) (lf 1335443) (lf 1335443)) (lf 132504104607889) (lf 135254360342678) (lf 3359031)) (node (lf 10134659219) (lf 106115557138605) (lf 1603340847750594596) (lf 3195245)) (node (lf 303139) (lf 15369543813) (lf 1974385) (lf 11275624488)) (node (lf 1532077) (lf 1695823) (lf 139104127525053) (lf 131954281152576))) (node (node (lf 13221601413) (lf 1387141674136125476) (lf 53332555817045) (lf 3195205)) (node (lf 5704425477) (lf 4228243487) (lf 1612349146650951718) (lf 3424633)) (node (lf 88255274378863047984037892) (lf 118211393151111) (lf 9445818464107209818288) (lf 15302156388)) (node (lf 15906250925) (lf 62128917192721) (lf 141303956250817) (lf 16107044931))) (node (node (lf 13355901063) (lf 20804255794) (lf 1135030266232520908) (lf 3342673)) (node (lf 2293780) (lf 141300197744825) (lf 1925347) (lf 10939924496)) (node (lf 56627600613383) (lf 876621) (lf 2056371) (lf 116559507521576)) (node (lf 12819226791) (lf 132506252353681) (lf 3547567) (lf 125358687682646))) (node (node (lf 112711552868493) (lf 12685107355) (lf 1843297) (lf 3473761)) (node (lf 1279072875734794252) (lf 680003) (lf 9298226494919463764140) (lf 10603487262)) (node (lf 1333091880732491784) (lf 1679437) (lf 17181909238) (lf 125356405981236)) (node (lf 62125695639569) (lf 1531274456545771540) (lf 3408169) (lf 15772450916)))) (node (node (node (lf 1409359877) (lf 8855301943827497320592) (lf 1794139) (lf 3506487)) (node (lf 12013756563) (lf 864795044787683500) (lf 130307497435301) (lf 3375473)) (node (lf 1351843) (lf 1630279) (lf 62129722499121) (lf 12886237248)) (node (lf 1925295) (lf 909391) (lf 1139548160517701820) (lf 14228676692))) (node (node (lf 7231862348606289805445) (lf 101716973740197) (lf 6510321749) (lf 3227975)) (node (lf 117110136283283) (lf 106115691307167) (lf 1108016365720846502) (lf 3539321)) (node (lf 125906229469349) (lf 14027382981) (lf 1007699) (lf 1335403)) (node (lf 12684992653) (lf 16174948559) (lf 1157561459784024256) (lf 2064451))) (node (node (lf 2751537159) (lf 106115288703145) (lf 794711) (lf 3490133)) (node (lf 3959676955) (lf 141300197728441) (lf 62129722662957) (lf 9664225296)) (node (lf 127004935774343) (lf 876635) (lf 1126035161941164210) (lf 126455112319016)) (node (lf 16040452239) (lf 5704933395) (lf 3408153) (lf 131955757547606))) (node (node (lf 96217938927759) (lf 9224227824150620029082) (lf 123709823778976) (lf 3342691)) (node (lf 720663361889681550) (lf 1728707) (lf 62129856897071) (lf 10603749406)) (node (lf 101716168319113) (lf 6241755205) (lf 17181909176) (lf 131953475846196)) (node (lf 106114751783081) (lf 121510330785989) (lf 3162411) (lf 15435915366))))) (node (node (node (node (node (lf 1106053) (lf 16107044971) (lf 1106053) (lf 1106053)) (lf 106114751766697) (lf 990909030104334484) (lf 3178801)) (node (lf 927837190414786694) (lf 35738221977645) (lf 1859683) (lf 3359079)) (node (lf 123705863954577) (lf 11953868503918561476612) (lf 132507192058031) (lf 126454441230366)) (node (lf 828759099802173576) (lf 15906513101) (lf 16980599003) (lf 116561118134336))) (node (node (lf 4630814725) (lf 483379) (lf 14832853203) (lf 3408193)) (node (lf 3556941843) (lf 4362592303) (lf 129757741613220) (lf 3539313)) (node (lf 29140078370853) (lf 14430101703) (lf 1657386792527724592) (lf 14227767331)) (node (lf 3288702989) (lf 1071971074416623758) (lf 141304224751857) (lf 15301640259))) (node (node (lf 10134560903) (lf 846777897163571364) (lf 139103053766869) (lf 3244363)) (node (lf 116560313360516) (lf 1441187619047702576) (lf 1925227) (lf 3383707)) (node (lf 8412490009117514285188) (lf 114362498449544) (lf 1666398938913718322) (lf 16644333688)) (node (lf 4228259887) (lf 15101206733) (lf 3293443) (lf 126458065109076))) (node (node (lf 11342520455) (lf 136351858458792) (lf 6107619359) (lf 3490135)) (node (lf 102265185853586) (lf 9445602264933595545760) (lf 132507057823949) (lf 125353990062096)) (node (lf 26940786663461) (lf 1925325) (lf 3080313) (lf 16912810024)) (node (lf 62126769446959) (lf 14698602707) (lf 3244315) (lf 15033262176)))) (node (node (node (node (lf 1204359) (lf 2064491) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 188022327492678) (lf 3473717)) (node (lf 7674638256168252850316) (lf 106115557187765) (lf 8634112179769926238370) (lf 3506535)) (node (lf 123156108132496) (lf 13758931077) (lf 1080995317913796782) (lf 136350046027806)) (node (lf 10994736881380318609442) (lf 15906611405) (lf 141304224653533) (lf 126456722931776))) (node (node (lf 13221568645) (lf 12550824083) (lf 16846119067) (lf 3522881)) (node (lf 434197) (lf 4362592287) (lf 1612349146651181126) (lf 3252619)) (node (lf 55528894341157) (lf 14430036103) (lf 1153054011731837136) (lf 15033172003)) (node (lf 7315234829) (lf 62128917192781) (lf 141304224686273) (lf 876611))) (node (node (lf 11208351879) (lf 846777897163456660) (lf 139103053717709) (lf 3211601)) (node (lf 117657878806662) (lf 175926223011888) (lf 1007723) (lf 3539327)) (node (lf 56628003282983) (lf 647245) (lf 2023603) (lf 105564391079976)) (node (lf 11879702695) (lf 16175079633) (lf 3449251) (lf 136353669906516))) (node (node (lf 756683911430455428) (lf 4094124083) (lf 712735) (lf 3375457)) (node (lf 1279072873453092876) (lf 1597507) (lf 139104127590573) (lf 131951059927056)) (node (lf 1333091880732508196) (lf 1794243) (lf 3080313) (lf 116560312827956)) (node (lf 62126769446957) (lf 51132995625029) (lf 3178789) (lf 16913268832)))) (node (node (node (node (lf 1597587) (lf 16913465464) (lf 1597587) (lf 1597587)) (lf 7084346957107568115856) (lf 1108003719927611542) (lf 3408183)) (node (lf 10403094675) (lf 139101174472885) (lf 1603336999258325028) (lf 3309933)) (node (lf 319523) (lf 125908377247941) (lf 62129856946257) (lf 12080021539)) (node (lf 1925293) (lf 663631) (lf 1153060609606910172) (lf 136352327729216))) (node (node (lf 11074183301) (lf 1387141674136125460) (lf 6510321755) (lf 3227973)) (node (lf 5704687637) (lf 516143) (lf 13208364209366475784230) (lf 3449251)) (node (lf 99517413531813) (lf 127007486173319) (lf 1153054011731607728) (lf 15435874339)) (node (lf 12684992677) (lf 12396644407632502292496) (lf 141303956119745) (lf 16107724912))) (node (node (lf 13356032135) (lf 20804157478) (lf 1135030266232471756) (lf 3375445)) (node (lf 18790645768) (lf 141300197744817) (lf 2056427) (lf 92368640737296)) (node (lf 6912598055) (lf 647235) (lf 1859795) (lf 117659019165736)) (node (lf 11745419407) (lf 1728595) (lf 3383707) (lf 126458199326806))) (node (node (lf 94567664820356) (lf 12819325083) (lf 6510321745) (lf 3490145)) (node (lf 4228112411) (lf 811075) (lf 1957999) (lf 92369580261406)) (node (lf 101716168335525) (lf 5436448837) (lf 140754200477880) (lf 126455917625396)) (node (lf 62126769446929) (lf 1531270608053633044) (lf 3424553) (lf 131956697071716)))) (node (node (node (lf 2483101701) (lf 1466419) (lf 761947) (lf 3522871)) (node (lf 14161240211) (lf 1135012671898730668) (lf 129757741859012) (lf 3408241)) (node (lf 1368227) (lf 56630687948871) (lf 1657386792662171728) (lf 548899)) (node (lf 1532067) (lf 14027448519) (lf 1153060608667254972) (lf 14362001475))) (node (node (lf 1105927) (lf 103916265447589) (lf 6510321741) (lf 3293511)) (node (lf 117110136283269) (lf 105565935583406) (lf 1071983720075411622) (lf 3187075)) (node (lf 125905424130181) (lf 13356277897) (lf 1007667) (lf 1925283)) (node (lf 15906349229) (lf 14027448465) (lf 3162371) (lf 2064579))) (node (node (lf 1140924421) (lf 136902151184565) (lf 6510272543) (lf 3539285)) (node (lf 10404369013426501148690) (lf 141300197695665) (lf 62129722466349) (lf 13087408144)) (node (lf 127005338427527) (lf 12175328519692063703106) (lf 16712130791) (lf 11275165736)) (node (lf 8781505959783715618958) (lf 6107586579) (lf 3424537) (lf 136353804124246))) (node (node (lf 113810124972175) (lf 1548349) (lf 140752589652128) (lf 3375461)) (node (lf 855771900802187414) (lf 1859779) (lf 7584211023) (lf 116558836432926)) (node (lf 6789194545579406164104) (lf 7315497029) (lf 2056315) (lf 136351522422836)) (node (lf 132503030849705) (lf 121510330671253) (lf 3195179) (lf 15772467302))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ca40cc2a90591 0x20762ef881b8d6e 0x1a7c40fc6c30d01 0x208e05b82369043) (w 0x1b1c33048258442 0x209e36386148cc3 0x35412a88298bb6 0x20b605b882b8442)) (q (w 0x20be02e80610009 0x16920eec1dd010d 0x19842ed483189f2 0x20d629f82549067) (w 0x20de2cb85530805 0x1b1241cc22104a9 0x5f4124483b8d8e 0x153420c483d849a))) (q (q (w 0x106619384138826 0x101241fc0b101a1 0x210e05f88418626 0xa24422c0af046d) (w 0x2126130857a908f 0x212e2d585a90f15 0x212c3f785b70f31 0x213e2a48596909b)) (q (w 0xaf615d82bd0341 0x17aa428c489095d 0x1ad42b645eb8d86 0x4243cb45cf8b9e) (w 0x189a429c7ed0e1e 0x98c2be48558d86 0x2166360864490af 0x1aa62eb86a90a8d)))) (q (q (q (w 0x199242dc55f0af5 0x182a42ec68d0d4a 0x1b0c32c485f904e 0x218e272849e90c3) (w 0x19da432c32d0981 0x215430646778cf2 0x21a6196841690cf 0x19742e986110471)) (q (w 0x173433884788ba7 0xc2c200486b8cb2 0x1734359856c90db 0x21c61fb886f8cb2) (w 0x1892439c32f0825 0x173c31448758d8e 0xb3243bc2cd0b9f 0x169436285d70c4a))) (q (q (w 0x21ee413862490f3 0x68243ec54f0491 0xaac166487f840e 0xbb2441c5cf1103) (w 0x185412948858426 0x22261108238910f 0x222e21984d90b39 0x223634386c70d39)) (q (w 0x14fc2d2488f8a4a 0x224e272859e9123 0x192244ac5550b31 0x63c1af86030cda) (w 0x2f41168248912f 0x226e05e80189133 0x166a44ec32f0031 0x172c302489f852e))))) (q (q (q (q (w 0x15842bd4605831e 0x183436186b29143 0x22962a184969147 0x81c453c5890341) (w 0xe0c1a548a983fa 0x6c40d048ab8692 0x22be361860c915b 0x1eee3a387bb0031)) (q (w 0x22c632e86790c21 0x174e11085d307ed 0x22ce34186a50cb5 0x105a45ac49707ee) (w 0x21d436248b7865e 0x22e643382ce90eb 0x1972435c86b07f5 0xbec44e465d8cf2))) (q (q (w 0x47408f8184913b 0x22f626c859e9177 0x1ad631486b70d69 0x14ba343c6c70d0d) (w 0x161c21846c789ca 0x23062a283f6917f 0x11fa301c603031d 0x174435c48c38856)) (q (w 0x174629286a30ad2 0x226a462c87b0591 0x22e411d489b817e 0xb2245cc12b03e6) (w 0x173431388c78556 0x1e2411082370c1a 0x169c3f048c984c6 0x23362d587e09197)))) (q (q (q (w 0x1f7445c88cf8f12 0x22e646487571196 0xdca464c289119d 0x101420483e3071e) (w 0x5dc0dd8145006e 0x1f54188849f0946 0x1dc405788c91172 0x15d42bd87db023e)) (q (w 0xb412648b98abe 0x113c1c2829f069a 0xdcc00c830b0812 0x232e2ad83e307ca) (w 0xdcc11684290ab9 0x100c189830b0032 0x66c44d88cb080a 0x97c13081610322))) (q (q (w 0x15ec3ed811f1172 0x1641a644298abe 0xaac129489b8752 0x232e2eb86151173) (w 0x233e15588c504a5 0x23462fb86b70c51 0x234e44088cb0c49 0x8da46ac3110945)) (q (w 0xabc16648d78a8a 0x1b2c35b861891b3 0x236e35785c28c33 0x13ca46ec0050c02) (w 0x237e24f84a30376 0x13cc0da81bb0311 0x238e14d81a091c3 0x238a472c6b70bed)))))) (q (q (q (q (q (w 0x236c32348e38526 0x8d246dc35f000a 0x1abc32348e78442 0x23ae29d849491d3) (w 0x11e2443c5d7110d 0x13b424f48ed887a 0x23c62a1825291df 0x125a479c22104a5)) (q (w 0x9dc15f48f58256 0x172215fc10301fa 0x8b405045c98b96 0xfcc2a084928b97) (w 0x1a062e686590d02 0x23de1f98301093d 0x1874333c6790ccd 0x23ee04c80ce91f3))) (q (q (w 0x157247ec2ab11e5 0x2ec1fa48ff8b0e 0x49411c4901887a 0x2416095849a9207) (w 0xb22483c27f05d1 0x14ba433c23710ce 0xb32484c537036a 0x242427a490b83e6)) (q (w 0x23e412b490d8a5e 0x24462af8574921f 0x15da2f2c5d50bc9 0x170c00249138abe) (w 0x15141fa49158b8a 0x7540e782e8922f 0x242e155890a9233 0x1c0248dc06301b1)))) (q (q (q (w 0x2c41fd491d88c6 0x17de40d85f6923f 0x187a2fdc5d50bf5 0x2dc444461f8baa) (w 0x17562ea86129037 0x63a309c8dd031d 0x191c1af46018c02 0x222614781a08c8f)) (q (w 0x19d4351c6a50d45 0x93246ec4790a4e 0x16406d49218aaa 0x183436185dc9247) (w 0x196405883f48c1b 0x207c2fa49258d86 0x24a60db8248924f 0x234a495c2b91059))) (q (q (w 0x170c41748d3843e 0x13bc25045c38b8a 0x96441480d88b8b 0x24b643085dc905f) (w 0x16fe2e085bf0009 0x9622e0c43d07f5 0x10f41fa492f8572 0x24ce05880d49263)) (q (w 0xcb449ac45d0fc1 0x17e635285f8926f 0x20cc20749398bc2 0x24ee1ec883381aa) (w 0x352487c90f081d 0x24fe1fa893d925a 0x16ac196845d0f11 0xaac4164941926e))))) (q (q (q (q (w 0x177e35b85de9287 0x251e06a89458c52 0x28c06a4949859a 0x253615482589297) (w 0x19c4166851b08f1 0x169432c85cd0c4e 0xaac45c853f07ea 0x11743ee89410296)) (q (w 0x10f449b85a7065a 0x173636286150162 0x52c2e685451171 0x3522e6c6151282) (w 0x17342eb86c58bb6 0x215432c45cd8162 0x157c2e685748cb3 0x215605889308b9b))) (q (q (w 0x36a49bc5dd01a9 0x47c0b04941815e 0x95a4a7c05702c3 0xcb43e049518442) (w 0x1bfa2e6c5cd08ba 0x16406c495388c6 0xbec194842892ab 0x117419684b900ae)) (q (w 0x157c42444298b9a 0x173618c84a28973 0x95a4abc94501b1 0x1d5a2ebc5d70c2a) (w 0x23ec081461588ba 0x169c29b48fb8202 0x125445983f492b3 0x25761f0841492b7)))) (q (q (q (w 0x257e13d82790ab9 0x19ae1af88590cd5 0x103a42cc1f1059d 0xa5444448f991f2) (w 0x258603186e49113 0x9624b1c6590599 0x259e166896590f6 0x12824b4c82901a9)) (q (w 0x24ea4b5c4a30716 0x251c167496d8162 0x25be1f08404928f 0x8e44b8c5430929) (w 0x14dc1c3853092e7 0x103c2a084ae92eb 0xb9c100888892ef 0x6c4123497985d6))) (q (q (w 0x25ee0da85990aaa 0x13024bec6b70d95 0x10424bfc55f091a 0x11bc429498187ce) (w 0xa5c40888889307 0x18d63608634930b 0x51c12349878c9e 0x14424c4c1950456)) (q (w 0x1adc350498b8746 0x1a86258868b0a42 0x148212dc53f04b5 0x13e425748219042) (w 0x263e27c8520931b 0x12124c8c53b095d 0x124a4c9c44d078e 0x13642cc48b39166))))))) (q (q (q (q (q (q (w 0x25f64be868a932b 0x1a0a346c6a50d19 0x73c17546838d4a 0x1a9614a8889057a) (w 0xb9c176820b0579 0x80403e81de932f 0xa5444486a5057a 0x198435841df932e)) (q (w 0x1a9618e84b2852b 0x1f1a4ccc4e50b31 0x22b24cdc7cd09f2 0x12c26048ad83a2) (w 0x93c11588ac933b 0x40a456c2ed0492 0xa542b340838106 0x267e2ac8246852b))) (q (q (w 0x124d0c3870909 0x122425845c98b92 0x269635885669347 0x92a4d3c3310695) (w 0x7c437749299252 0x18c431749a983e6 0x26ae24484b28c5f 0x26b626c857f0b31)) (q (w 0x51a4d7c07f074d 0x26c612584050622 0x26ce37081f50f99 0x26d63fb81f50dcd) (w 0x26de00780070185 0x100a345c6b70d15 0xa440d046b78896 0x123425d49b98532)))) (q (q (q (w 0x26f60fa87949377 0xc241af88e90c6d 0x26fe2a884a491d3 0x13442cc49c18b2e) (w 0xb9c12488ad0aaa 0x6e40a348ad852e 0xe940ee49c38066 0x270e08e89c283bb)) (q (w 0x1432289c4d30a25 0xbec19d450d89a6 0x143e269850e8677 0xc6a247c2ff091d) (w 0x47c0b1431b85f2 0x1446269851082c7 0x13ca278c4d109e1 0x134427a44f389a2))) (q (q (w 0x51e08e814689eb 0x5220a2c11d0289 0x15842ba4149823a 0x262e269898a938b) (w 0x138a4e3c5b30af9 0x132427044e38992 0xc26178830889c3 0xc92191c2f30645)) (q (w 0x454099432585e6 0xc1e17883068267 0x122a281c4cb0a05 0x45409a448b899a) (w 0x25ee14d897a826b 0x2622470c4d111c1 0x4144cb419f833e 0x77e08281de9313))))) (q (q (q (q (w 0x63a002c5c70009 0x17fc0c745c78bfa 0x9ce3108272831f 0xd7a2fec64306bd) (w 0x19241af45ff8c8a 0xd7e325835e8c43 0x151a245c67d0915 0x1ab42a346438d56)) (q (w 0x9ce36182728a8f 0x178a321c6c30c85 0x18c42f645e38cf2 0x176631885d88bdb) (w 0x17f22e3c6bf0b8d 0x1b0434a45fd8d7e 0x63e360818e8c63 0x18da2ffc6c10bfd))) (q (q (w 0x1abc31e46378d5e 0x17a633685e88c7b 0x194a31fc66d0c7d 0x19b400246458cda) (w 0x18863368620800b 0x622f8c6230be1 0xbf400c436986d2 0xbe617c801885fb)) (q (w 0x62311c7210031 0xbbc00c46498f66 0xbee17d801885df 0x6217fc2ff0031) (w 0xdbc00c436386c6 0x192e3a9801886df 0x62329c7a90031 0x1e1400c466d8f3a)))) (q (q (q (w 0x19f63df80188cf3 0x6234ac7b70031 0x1eb400c46ab8f42 0x1abe3d280188d5b) (w 0x6235fc76d0031 0x5c1b940198dbe 0x1b063928372802f 0xdca006c00d06e5)) (q (w 0x1cfc36040138026 0x123e091848e86e7 0x1922311c1130c45 0x1c8c17746498e7a) (w 0xbfe09182fe85df 0x192a245c11b0915 0x1cd4329464b8e2a 0x19b6394866c8ca7))) (q (q (w 0x19f233cc71d0cf1 0x1d0c34a467d8e96 0x1aae39686aa8d2b 0x1aba356c7390d59) (w 0x1c6435f46af8e62 0x6636a80188d7f 0xb3a360c12b12e5 0x229411a46c38b9e)) (q (w 0xc4c17e46d58256 0x112c201840907ca 0x89411186128dbf 0xf3c188834c8c27) (w 0x22bc40f86d48e43 0x4c00b87ba8dab 0x8d2392c80d001a 0x187c12a475392e2)))))) (q (q (q (q (q (w 0x6fc2cd476d8d9e 0xe2c2a9878589e2 0x112c41b84030812 0x1e8615c88388f3b) (w 0x1e962b488a3046d 0x8b412547a98442 0x1ad416447ad827a 0x1ece15786b58ad6)) (q (w 0x225a3dbc3cf0695 0x125c26481a906fe 0x119c31047bf892a 0x13e43bb446788da) (w 0x7dc43b446d8efa 0x1e163c28596906f 0x101a451c3c108f5 0x87c12a48a58602))) (q (q (w 0x265e01b824692e7 0x6840cfc19f0456 0xbb4173897b03a2 0x18cc18348ad915a) (w 0xf741ed88da9393 0x10f4058886a91b7 0x36c49683fa90d7 0x272e21e80b1125b)) (q (w 0x237626d83af11b9 0x236a4e6c1bb09e1 0xe3c4e649cf80ba 0x153c2cc859b048e) (w 0x230411b49cd8a92 0x229a460c8af10c2 0x229e2cf859b036a 0x15c435e862f1215)))) (q (q (q (w 0x22b614b88ac93a3 0x1b844e9c10512a5 0x51a4eac479076a 0x91c12480370376) (w 0x275e2cf859b0aaa 0xa5c45689d50866 0x1ca40b289d10f0e 0x15c435d86770f96)) (q (w 0x276616085bc93ab 0x9224edc51508ea 0x6820cfc22b033e 0x24a4eec20b0402) (w 0x4944e1817500b2 0xa8417149df82ca 0x18c370825513ba 0x924092821f02ea))) (q (q (w 0x1f2c39480a3049e 0x59414b819f01aa 0xa844b98248833f 0x16924f0c29705c6) (w 0x23ae28d851d11d6 0x278e2a182270f7d 0x11e420f846104a6 0x36c0b6816b11d6)) (q (w 0xb8c15089e10146 0x1f140cf81e103ca 0x187c14b879b0e4e 0x1ac441d86b3103e) (w 0x276c3c386bb0cee 0x1af42f285fb13aa 0x1bfa0cfc7cf0ae2 0x1b8412a81050572))))) (q (q (q (q (w 0x49410f817500c6 0x354051824f0492 0x23ac4e989b291d7 0x1e1c14b861f033e) (w 0x1af42f285fb13b6 0x1f3c4ea85150ae2 0x13e40a984b0833f 0x158c3e388eb8912)) (q (w 0xcb428884c493a7 0x1bfc3e3807d00fe 0x95c15c814b02a6 0x93410f855904aa) (w 0x18124eac9df0122 0xd7c4edc255044e 0x136c2d1850113c3 0x149420f846109ba))) (q (q (w 0x27541d484790a4e 0x1c9c3e2851500b2 0x275605187c90f36 0x3624f2c32d0989) (w 0x17ec2f2861f13aa 0x1a8c35d86770d7a 0x27563e785710d72 0x279e1d583af06bd)) (q (w 0xed404480ed08f1 0x2754044c6e100c6 0x1af42ec85e501aa 0x1f3c2b886bb0cee) (w 0x275626d851e81db 0xd7a4f4c45913cd 0x118422c85a313aa 0x27ae159860513d2)))) (q (q (q (w 0x279c2d285830c09 0x36a4f6c4590a36 0x10fc4f049ef815a 0x27b423c846113c3) (w 0x7940f689eb08b2 0x1c9c3e280ed13e3 0x1af430f87c90f36 0x1aec33b86b11076)) (q (w 0x1f3c2b886b90d46 0x27d60a989a293e7 0x1e1c16f89d313e5 0x15c435886870f8a) (w 0x149a4f9c19f0f9e 0x27ca445c4791116 0x1f0428a847513b2 0x276417085bc93b3))) (q (q (w 0x27660cf851508ea 0x1a1c3e289d301d9 0x3b63e785710d62 0x3942cc838f08a1) (w 0x229c2c4822b04fa 0x1f2c394820113ba 0x27ce48d86e093a7 0x27cc23a89d312a5)) (q (w 0x1af42f280ed05a6 0x3b63e7819f0ae2 0x3544a981050111 0x1af42ec85e501da) (w 0x1f3c2b886bb0cee 0x125424389e48113 0x13dc28c814b02ce 0x147c4d685a481db)))))))) (q (q (q (q (q (q (q (w 0x3b62b180ec8bb3 0x9643e281530f8e 0x254c4f685d892a7 0x1e6c39382e90542) (w 0x207c35e861f0f92 0x1a8c358883b0d66 0x7843e785710d72 0x180a2ecc1ed03ca)) (q (w 0x29400282590562 0x354030805d02d6 0x176408286ff01b2 0x2240f281ed1366) (w 0x187c3e4879b0e4e 0x14542b886bd0bca 0x168c29240898f9e 0x276404482688bb3))) (q (q (w 0x2263e0819f02ca 0x1e1c0cfc1f3059d 0x18bc044827f052e 0x2263e785710d7a) (w 0x254e26484cb0a41 0x26b608b811502dd 0xfa4050c0c90141 0x274e03287ba9367)) (q (w 0x1d1c40689dd0de1 0x27962f280d893b3 0x1acc43088db10a9 0xeac4a985fb135a) (w 0x1ae435185d9075e 0x1af44f2805d00c2 0x27ce05883f690ab 0x21544fbc2f505e2)))) (q (q (q (w 0x1b9a42ac6b310c2 0x15c24fcc705020a 0x179406a485590aa 0x1374353852093f7) (w 0xf6c2d189e70c0a 0x2c44fd865f07ea 0x1d1415982b7087a 0x17624fec7b91016)) (q (w 0x2c44fd49ff8d4e 0x1fe44fe89ff13f7 0x27fe4f289fe93fb 0x273a42ac85513f9) (w 0x2c406d83f500c2 0x215404449cf887a 0x188434b84e290ab 0x280605480d493fb))) (q (q (w 0x280e030805d0b91 0xd7a500ca0101b2 0x279c23c843b08c2 0x1672503ca01140b) (w 0x136421980a31242 0x124c1f983f7024a 0xbc417b87a7092e 0x11644a98a0705ea)) (q (w 0x207c33b86a3135a 0x1ae42f285fb10c2 0x15c435e86b30d76 0x136c27f835e9243) (w 0x1a8c504c5270a4a 0x280450389e70cea 0x4a40a689da8ceb 0x9524edc17502e6))))) (q (q (q (q (w 0x280c4ed4a0b8452 0x28142fc89db9416 0x17842ef88270ce6 0x19ce22c86750bb6) (w 0x1d1440587b90ff2 0x17e435c49219242 0x15c63a289ad0ae2 0x215642a89210111)) (q (w 0x11e429384331179 0x16641c784f09243 0x283e2a28254941b 0x116431485df0ce9) (w 0x166a33ac2ab059a 0x11645024a118b12 0x237621d88dc940b 0x276c22c89e71411))) (q (q (w 0x2942e489e89413 0x284e02e806101aa 0x8b420a80cb05f1 0x6c40a34a158a9e) (w 0xc4c50a824d13be 0x17ec1f08165080a 0xe3403c49df8d7a 0x27942f28a12871b)) (q (w 0x176450ac6bd1427 0x1b9a50bc6b90d46 0x279c4ed873513be 0x1af42fd861f08b2) (w 0x1c1250cc3b50752 0x11644f389db08c6 0x286e35e85fb0c3e 0x179450d894b1431)))) (q (q (q (w 0x1842e44a198d7a 0x6ac0b7817502a2 0xe741af89db13fa 0x149423c8437087e) (w 0x285c5058a190a4e 0x1ae435185fb0c3e 0x285e35e86bb0cee 0x92250aca150add)) (q (w 0x24842aa82e11296 0x1a8c50b8a151116 0x1aec35c85e50cee 0xc1a50ac56f0d7a) (w 0x285e2498495025a 0x285250cc32d0821 0x1ae43518953135a 0x21542b786bd0bf6))) (q (q (w 0x17ec4d68a12942b 0x1a8c35e8a1392a6 0x16f4490856f0d72 0x1aec33b851508ea) (w 0x28542b786b90d46 0x285605280d49243 0xa9c4f285c30c01 0xb3c14582cd0546)) (q (w 0x28542fd89ad0c5e 0x54c25945c38bca 0x104419687aa9437 0x222c292854909f2) (w 0x287e2b18a18943b 0x287428b84af0f56 0x1a8c33b86b10d0e 0xbcc17b83e10d72)))))) (q (q (q (q (q (w 0x207c3d384930d76 0xbc417b856f0d66 0x2f405f82ee943b 0x215450e89209443) (w 0x28763cf8a129243 0xe7420f89db06bd 0x149c29285d90702 0x17664a989ad08f2)) (q (w 0x1aec33b861f143a 0x1ae435186bd0bf6 0x24843ea879f0ade 0x287619583449243) (w 0x181426e85a30a41 0x202c3a282b70566 0x187c2fd89da9447 0x23ac50f8802944b))) (q (q (w 0x1d145128691144f 0x1ee4405845913ce 0x202c22c89e71446 0x289a511c3e10f72) (w 0x28545014a258d0e 0x279c35385e513ca 0x202c3a284591446 0xf8450c49e58f72)) (q (w 0x28664018a038ac6 0x1a72511c52509f2 0x1fe44f28a23144a 0x113c4364a2387c2) (w 0x289e05f8402944b 0x248442a8a230fbd 0x2486052800490ab 0x1c9417d8447144d)))) (q (q (q (w 0x105419783270192 0xf8451287470822 0x13e444788ea9447 0x289e244898c911f) (w 0x10f44e783ab08f1 0x284c2ec48dd91ba 0x19e24e7c5fb0c3e 0x284e0068013002e)) (q (w 0x1e343c18677139d 0x1af435d86b90d46 0x1af431782cf0ade 0x215414b827f0ade) (w 0x1ee44f285d8939f 0x202c3a288dd0f9e 0x1a8c33b87f90f72 0x209c43085df11ca))) (q (q (w 0x189c314862b0c5a 0x1f7c3cb82cf0c4a 0x215413f8297139e 0x21560b389e28bb3) (w 0x273e21e83af08f1 0x190a4f1c05d01b1 0x94c24b85a107de 0x46408a811b0e66)) (q (w 0x207c35e861f022e 0x132c28f43ef8d66 0xfbc50389e58992 0x1a8c35e85e508f2) (w 0x1aec33b84590d72 0x125439943ef8ade 0x362514c1150236 0x1fcc24a8a2b82da))))) (q (q (q (q (w 0x14745148a07099a 0x1af42f2845907de 0x1aec33b86b3103e 0x21844fb83ef8ade) (w 0x2242ec856f0d66 0x7944f589e08113 0x1a8c35e861f03da 0x118423c841f0d72)) (q (w 0x27862b786bb0cee 0x2f405f832f05f1 0x1cd420184110802 0x11e421983e113c2) (w 0x27862b786bb0cee 0xc0406d816d0935 0x1fc420184010146 0x167426c851f09f2))) (q (q (w 0x27ae1f085490ac6 0x27de08b811904ad 0x27ac4fb89e513c1 0x207c30f84790866) (w 0x19dc35c86a30d66 0x15bc35e85e50d76 0x27b4159860493c3 0x28ac3df49e593d2)) (q (w 0x6341ae84cd0fe6 0xeac28e8a2913ca 0x207c0f681e513c2 0x1794358883b0d66) (w 0x125a0c6c56f0d7a 0xbc417b87a71456 0x1794359881f031a 0x100a0c6c56f0d7a)))) (q (q (q (w 0x11e4219835d9296 0x187c4f847bf87c2 0x19dc358883b0d7a 0x15bc35c86a30d76) (w 0x1f543ec879f0e56 0x63604485d9031a 0x7b40f289e50f7d 0x7cc3c8871b0f06)) (q (w 0x2240c682970f12 0x1aec2f2883b0cee 0x7cc2b786bd0d62 0x3b440140898bb2) (w 0x20ec12988eb0b4a 0xacc40f88270d0e 0x17742ed8583044e 0x11645028a070c0a))) (q (q (w 0x202c3a281ed03ca 0x19ea076c7f90f72 0x21ca076c0ed13f6 0x2f43dd818d8196) (w 0xf8420084030626 0x27863ef84790866 0x94c4f4c16b01b1 0x187c2f282270566)) (q (w 0x27944f386cf0c0a 0x1c3a4f2c1ed03ca 0x27944f089eb88c6 0x1ee4405874508b2) (w 0x1c3c4f4892e93c3 0x23ac40185631446 0x19bc30f85e50d0e 0x1fe43ef89e10cf6))))))) (q (q (q (q (q (q (w 0x17643ef80ed0f9e 0xfbc3e840898112 0x2812076c0890f7a 0x1aec33b85e51402) (w 0x1af42fd89ad0f7a 0x15bc35c86a312a6 0x2243e880ed0112 0x26b44a988dc81db)) (q (w 0xcb4428880487df 0x23ac40245d9863a 0x32c45b48dd8ac6 0x12cc0b48494916f) (w 0x201428b80d90912 0x104418e832d0bb2 0x17943fd87bf11ba 0x1a1c359881f0d7a))) (q (q (w 0x15bc35d86770d62 0x1f8404480ed07c2 0x32c3dd40ed8112 0x3b440b45178192) (w 0x7242d240898112 0xbc41f940ed838e 0x246c1dc45d985ea 0xe5c27086970c8a)) (q (w 0x17940d4847906f2 0x15bc35d86770d7a 0x1a5e500835e8c8b 0x19523dfc0a301b5) (w 0x237635e85e51402 0x278a4f0c269049d 0x18c41f49e58bca 0x179446e89e98772)))) (q (q (q (w 0x19dc23c83970d7a 0x28a443085d90d76 0x19143408303103e 0x19162b786b30112) (w 0x23762fe869309c1 0x27b626481a906f2 0xba246ec4c911b9 0x6a446e49f1857a)) (q (w 0x71412d80ec940b 0x171c3034a2d838e 0x17f432641fb83f6 0xacc12945fd8772) (w 0x17fc17b8a168c0f 0x19361dc864f0c6a 0x126c2a1816704a5 0x207c35e861f0926))) (q (q (w 0xacc0fd4a2f8d66 0x126c51781a31463 0x1382519c64d06ee 0x89c3034a358352) (w 0x1a4c24b85c702ce 0x138438f82f105ee 0x1af430f84c911ba 0x18e2303c6b3103e)) (q (w 0xbc401283070b92 0x19342668a168c73 0x193c31a8631146a 0x28c451746358772) (w 0x68c0b380ed1172 0x126c51485430a76 0xd541bb83790926 0x207c35e861f0c6a))))) (q (q (q (q (w 0x15bc358883b0d66 0x1af42f284591236 0x95a1aac3970ade 0x179430f80d902d6) (w 0x191404483548c9b 0x15bc35d867708f2 0x1916266849486ab 0x246c359881f1465)) (q (w 0x11641cb86bd0bca 0x140c2d24a29945a 0x71c0e28258945f 0x261e4c383b8838f) (w 0x268a518c12513c1 0x36a0e4c1c9038a 0x1ae2519c061016a 0x15b424a8a378d06))) (q (q (w 0xc0c46d4a398912 0x28ee2ec83f507f6 0xe761cc839d095d 0x36451ec5e50d79) (w 0xc1a520c56d147f 0x12242494a4386ee 0xd641a983b8948b 0xdf41c0849a86a7)) (q (w 0x191c052891486b3 0x1ed42d78782948f 0xf842014a498f7a 0x12542a1864c9497) (w 0x11845158359140a 0x124a515c5e5083e 0x28aa50bca1707e2 0x1af41aa80891492)))) (q (q (q (w 0x29362b786b3103e 0x1af2527c4eb0579 0x15bc359881f1456 0x9342aa859a9457) (w 0x28aa529c29714a3 0x22f2515c3550112 0x1e0c52ac493052e 0x28ac17882f70f7a)) (q (w 0x207c1aa8433149a 0x28ba1aac56f0d66 0x225c2ff82a50d36 0x125451c853b099a) (w 0x20ec359881f06b2 0x285a1acc56f0d62 0x160c2d285030912 0x225c34d8637054a))) (q (q (w 0x124a281c5ff0c8e 0xbdc1a8835b0c0e 0x7a4515835705e2 0x1acc40f835503c6) (w 0x15ba1aac0890ade 0xcb425d4357947a 0x181e264864486b7 0xd72322c03b05f1)) (q (w 0x13ac0a3435d87c2 0x285e2f2835c8d37 0x10cc515c56f0d7a 0x28bc21e87c4945f) (w 0x8c0b84a2f86aa 0x8a403080048047 0x1fcc301864d01b2 0x17944f187a70e66)))))) (q (q (q (q (q (w 0xa8c14182c8949b 0x18bc0f481e3149a 0x37a526c56f0d7a 0x1944079835301ee) (w 0x9640d381a50bce 0x18c0b581fb122a 0x364113822900c2 0x278c23c81c70c9a)) (q (w 0x187c2f285ed0cee 0x1fcc2b786bd0d76 0x28bc52687a70e66 0x5d2079c3550112) (w 0x95a07bc12d00c2 0x3cc441416b82d2 0xd562f180d4834f 0x3522f3c0bf0cf9))) (q (q (w 0x1936051835786ae 0x1784517c5f902e5 0x295e49c8174949b 0x1d2c4c24a5981b6) (w 0xd743c34a5b852e 0x1ef45248a5486bb 0x191a52ac2f105ee 0x245451587c908c2)) (q (w 0x1acc40f8a5513c6 0x15b435e85e506ba 0x3dc21b843f142a 0x1af42f285fb135a) (w 0x10cc07980890ada 0x28c51841a7834e 0x69a1aec0db02ea 0x47432241a7887a)))) (q (q (q (w 0x17942fd835c886f 0x1af42b7435d82ca 0x284e3c98a128c8b 0x126a515c4590bfd) (w 0xde43404a31824a 0x19441dc468186ee 0xf7402e8063122a 0x1a0405883f501b6)) (q (w 0x28cc2ec8479072e 0x1aec2f288610cee 0x15bc2b886bd0d66 0x69c07985718112) (w 0x290c1bb89868ca3 0x125c17b85c2930f 0x252c4f04a438c0e 0x18c4c38a43024a))) (q (q (w 0x594361827f06ba 0x3dc359881f0bca 0x11e41cb86bd0bf6 0xd762b786bb0cee) (w 0xe5c1dc8a2b0c9d 0x126c2a1816a93c3 0x187c4f083790926 0xe5c0318987103e)) (q (w 0x124a0b5c5fb01ee 0x261c0b584c9099a 0x207c07b839700c6 0x15bc35e85fb0d66) (w 0x193c31884e082d7 0x124c24b83b90252 0x261c0b582f706a2 0x3dc359881f00c6))))) (q (q (q (q (w 0xe5c2b786bd0bf6 0xd462c185a482d7 0x1af42f2816b01b1 0x1aec33b84790ade) (w 0x69c07980890ade 0x10141c4845482d7 0xee634686b8834f 0x19440b544e18ada)) (q (w 0x280432a89e882d7 0x194600b82fa8c63 0x5ac07988830f19 0x27e44f88704930f) (w 0x10ec23c83b108c6 0x1f1422c8a0106be 0x11840d08203142e 0x167c2cd84eb0b12))) (q (q (w 0x1ccc3f987f50e6a 0xa5c3fb85af0f4e 0x27e44ef49e18bca 0x36405180630dce) (w 0x1af42f2873501aa 0x247a4efc7050752 0x1f14500835f06ee 0xe5c22c846313be)) (q (w 0xa5c4f0843308f2 0x1e9c39987f30ff6 0x1acc43086bd0bca 0x277e2b786bb0cee) (w 0x261a4f0c00d0ca5 0x224079816b13be 0xba4527853881e7 0x78c0f4860282d7)))) (q (q (q (w 0x5b428180da930f 0x1af42f28a0506b2 0x1ac441d86b3103e 0x11840f481e30ade) (w 0x1cac21f8881083e 0x1af431787d90f3e 0x22e20b6c7890ade 0x126c24981670a86)) (q (w 0x7c44f6863506ee 0x11e41cb845906ba 0x1e7c04483ed02da 0x1acc40f86bd0c3e) (w 0x1e242b786bb0cee 0x17f20b6c0f30faa 0x11e434081f1072e 0x1f0422c843d0ae2))) (q (q (w 0x1f643cf808902da 0x15bc35d86770d66 0x5b607987d50f12 0x5c00680130d55) (w 0xc452943598fb6 0x20404689c300f2 0x16403186e3077a 0xd640d082031482)) (q (w 0x13a427585890b0e 0x594219859f0b36 0x16bc14b872d0fb6 0x1ac441d8a288063) (w 0x2362b786bd0c3e 0x27b404686810d2d 0xb043ec879f0e56 0xe5c35e85e50d66))))))))) (q (q (q (q (q (q (q (q (w 0x1f84018845908f2 0x15bc35d86770fba 0x142429b408d8faa 0x161c1ac81a106bb) (w 0x166c27484eb0b12 0x16bc39687db0b3e 0xaf428289088a07 0x41424482e90fae)) (q (w 0xec41bb86e30926 0x285448a864706f2 0x140c227844706b2 0x1e7c395872d0fb6) (w 0xa5c359881f0fb2 0xea41cb87dd0b5e 0x1c0435d867708f2 0x17944f185fb01ee))) (q (q (w 0x1b8a1d8c56f0d7a 0x1f741d882151236 0xec62b786bd0bca 0xec43e086810c61) (w 0xe5c22c8463011a 0x19dc3f0803108f2 0x1af435986bb0bca 0x2243ee816d0ade)) (q (w 0x3cc3ea879f0e56 0xb3446881728063 0x2f449489b0811b 0x27aa079c843045a) (w 0xcbc209816d8196 0x1d1c13480f30f76 0xb221d8c3e11086 0x10f43e745038c5e)))) (q (q (q (w 0x177c31482c88ae3 0x225c06c82830c63 0x3be1bd80ee8c6b 0x19ec1bdc5e5107d) (w 0x234618189ca8d2f 0x1672484c94501b5 0x144c349458b12 0x187c1648a0b0506)) (q (w 0x17451d865f0c5e 0x18d24d8c0b100c2 0x7a44d889cb0606 0x1ee4405874503c6) (w 0x1a041af4635887a 0x177c33b8a0108f2 0xb3431386290c5a 0xec43e7843d0c6a))) (q (q (w 0x1d140b2846108b2 0x1e5c15587b91016 0xec601887df0ff2 0x5c231ac5170825) (w 0x12240a98497124e 0x16642c38724924f 0xba415e84eb00ea 0x20343a388170b5e)) (q (w 0x1fc4448105042a 0x414049809100fa 0x18c378821507a6 0x204c406874700b2) (w 0xc9c1de83a693bf 0x6843928509010a 0x13a427585890b0e 0x20343a3859f0b36))))) (q (q (q (q (w 0x9540a68854810b 0x209c2fc825913b6 0x17742ed85e1103e 0x202c3a2835f1402) (w 0x288c3e788d10f72 0x7ac0948a5690ab 0x17f41af88971402 0xacc15b847911a2)) (q (w 0x288c3e7869710aa 0x11843dc880b0e8a 0x16bc042843308b2 0x204c231870f052e) (w 0x9642d189f4810b 0x176c413868703d7 0xba234bc15301b2 0x1a5c4014855820a))) (q (q (w 0x1f7c40b80850ac6 0xf4c082816a810b 0x2120b5c5af042a 0x1fe4231870f13be) (w 0xc61d880890062 0x12244fa839b0965 0x1904191408582a6 0x1a1c50080850966)) (q (w 0x122433d866f0bca 0x1a24259408982a6 0x12242fe83230d02 0xd4e32a83530c82) (w 0x2a42ee88611475 0xd4e1a985c91402 0xe6e06c8829125d 0x22633d89e50111)))) (q (q (q (w 0x1c921d8c32d0695 0x1a9232ac3bd0792 0xdac22a46818d0e 0x1a5e2c485988d13) (w 0x282a1a9c15306a5 0xd7c48a8a011052 0x258c51d46a58c8e 0x17403080b11362)) (q (w 0x234623187109053 0x5c2484c9090599 0x15406649639272 0x256202ac4150822) (w 0x10da4d8c4f703c2 0x187c34849db8026 0x18824f2c25313bf 0x191a4f4c46108b2))) (q (q (w 0x1a924f6c46108b2 0x17ca352c3050606 0x232c2f94887910e 0x4c4f048cb82e2) (w 0x24e406c49e18fea 0x76c444493982e6 0x4144c481df12f2 0x83410181a083bf)) (q (w 0x48408e8246841b 0x25e640f84929113 0x1946193832f0ca1 0x1bfc4f8c3e10821) (w 0x11643838a07065a 0x1a1c2ef867711d6 0xb3431286290c5a 0x27e638681f30556)))))) (q (q (q (q (q (w 0x1bd44fc85a70e21 0x1bec38286fd0e12 0x4c34a49f98ac2 0x952500c809002e) (w 0x28563128a05904e 0x27e250bc0bd05f5 0x210a4fcc03108c6 0xc3c1a64a2387c2)) (q (w 0x278c1a9430f8796 0x11e434883970bca 0x122404481530966 0x1ed418e832d1002) (w 0x10421a9c741100e 0x3244ae4a29864e 0x28ee032834a9457 0x290e455831b0691))) (q (q (w 0x19f2527c5610821 0xf8445b8a231456 0x23fc1b94a558ac2 0x28ac17f82fb0242) (w 0x22dc5278a55144a 0x15841f08a231452 0x12ec0ec816091ff 0x7cc3394a2b8982)) (q (w 0xbbc32486950556 0x19b433c86530c46 0x29562ab84108c47 0xd2a187c069061d) (w 0x19d252bc06507a6 0x19d636e86eb1352 0x105236ec3e9149d 0xfea375c3e90192)))) (q (q (q (w 0xd341808a5d927a 0x19f437983d300d2 0x1f4421e80b10dd6 0x297e0c685610b4e) (w 0x223a36ec6dd0c45 0x1e1c3e687c703e6 0x2954515886b0f8a 0xd2c1a483a90602)) (q (w 0x1b82435c16500d2 0x1b4c37786e70cea 0x21ac36e46758db6 0x1bac31146dd8ac2) (w 0x23ac2e186908c47 0x1e1c3e687c703e6 0x1b9e3e287c90f36 0x1a8c33b85d907dd))) (q (q (w 0x18b443085df11ca 0xb3431386290c56 0xd4e21e835303e6 0x161c0a988d30ab9) (w 0x1fc424781f307ce 0xd4c3fa87f713c2 0xd4e193832d0556 0x22434885e5140d)) (q (w 0x284c3c7841d11d6 0x1c6c3c187910f2a 0xc3c37383530f1a 0xc9c31180090036) (w 0x16ec33a86dd065a 0x27e447f818d14be 0x226018856108ea 0x123a187c32f0821))))) (q (q (q (q (w 0xbc1a1435389aa 0xc6c1a143ef8696 0x19d64ab82cc8c47 0x18c0f886dd8556) (w 0x26f2373c5a70f32 0x18c36e46ef83e2 0x27fc339486b8dde 0x1e443c38795076a)) (q (w 0x18c3c6871b0f06 0x23fc373886b0dde 0x226018808913f2 0x1012339c15312cd) (w 0x265c12446e7817a 0x223e0a9816e90d7 0x259a469c0470689 0x2242ba48ff8552))) (q (q (w 0xbf2044c0310ac2 0x97c2bd495787d2 0x22601885610112 0x1f824cbc68b0c51) (w 0x90420149bd8112 0x15f42a4854d0b36 0x10f43e049e18aea 0x27e62d3843313c2)) (q (w 0xd0c4ffc3ff0499 0x13ac2ca83a3028e 0x153c4f0853912b2 0x169c2ba854d1086) (w 0xc741a54a07877a 0x1a4402c84b314bf 0x281c0f085c3011a 0x1f5c1de848902a6)))) (q (q (q (w 0x111c2af83590556 0x5944f08575089e 0x169c3ea87d90f3e 0x20bc0a886a48b87) (w 0x1cac23088291396 0x11643ea87d90f3e 0x27e42e187c10556 0x2243c48031137a)) (q (w 0x23943518a088b87 0x1894314862b104e 0x1f740f982ab059a 0x1f643cf872b0b86) (w 0x170e04487890faa 0xaac47589970599 0x1a6c12346a583e6 0x15242a7859910d6))) (q (q (w 0x16d43f082970aee 0x170c12f808902ca 0xe84288469b8062 0xa5c4e685789053) (w 0x97c34d87e10b56 0xc601880890b86 0x1e6a34dc07f0e49 0xaa412a49978bb2)) (q (w 0x27860228322937b 0x95a4fcc0590305 0x281e301800502b2 0x114a2ecc86f0bb1) (w 0x1aea229c45706ca 0xc440a344578cee 0x28262da857c90df 0x23c048802900f1))))))) (q (q (q (q (q (q (w 0x298603c80928053 0x1b22531c3bb0905 0x16a42bc4a658c86 0x29a62d6859694cf) (w 0x165a535c44b0811 0xec0a34a6d89ca 0x29c613a80ea94df 0x14e24cec0491339)) (q (w 0x13642494a7389ce 0x15e62d5857894eb 0xc22437c31310dd 0x51a319c5bf0c66) (w 0x101a53bc24b1252 0x10a425e4a7987c6 0x123425044298976 0x29f6246849e94f7))) (q (q (w 0x102253fc3e1082d 0x2f43254a8190de 0x169c2bb4a83817e 0x157c2468428950b) (w 0x13944278a84950f 0x217642e84b29513 0xb8a545c3e10801 0x1002546c10513ba)) (q (w 0x2a041254a8f8622 0x198434389769523 0x2a4e1d4852492ef 0x14e254ac44b0b3d) (w 0x25f42d24a97879e 0x22ce45983f69533 0x106254dc4890929 0x112400983bb11a6)))) (q (q (q (w 0x234e197844307fe 0xfd254ec3cf0905 0x94a210c41f0842 0x103a54fc1170232) (w 0xbd41798295852a 0x2a8e51b85669543 0xbc417a80b710e1 0x221612e8884954b)) (q (w 0x15ac359886113e5 0x1ef24f9c2f105ea 0x209c3584aa78b62 0x954555c56b1553) (w 0x2abe246855c955b 0x952558c221046d 0xd543084ab38556 0x2bc55bc237156b))) (q (q (w 0x2aee11082891573 0x158421680990829 0x24f649e83f6957b 0x2bc55fc2f105ea) (w 0x2b0e2db847e9583 0x2b1620080390805 0x2af41778ac10f36 0xd4a560c42b085a)) (q (w 0xa7a1a9c315065a 0x15d42538591037e 0xcb42478143049a 0x2234293429f8ac2) (w 0x13643da81f30966 0x15d425383a90a56 0x90c0158153069a 0xcb414f87ab091e))))) (q (q (q (q (w 0x1ec4179855d06a6 0x97c3c1856105ee 0x12ca14fc2610ea2 0x95c1a9c61b0d1a) (w 0x1eac17b82f302a6 0x39414f821f065a 0x10bc20a8411019a 0x2af41778561085a)) (q (w 0x2b043b582610ea2 0x2c421e8a5c853f 0x1e8c53387bc911b 0x1e6c14f82f1111a) (w 0x105404c82ef158a 0xa7e216842b0ac2 0x1e6a55ec0af01a9 0x2c42e04ac192da))) (q (q (w 0x100c04b82ee8b83 0x2b1e215842d158a 0x103a564c5c10f35 0x19a2565c2f505e6) (w 0x2b3656589fb93f6 0x1e6a567c5ab113d 0x1e7c5638ad1959a 0x22c411b429f853e)) (q (w 0x1e6c552876a9163 0x2b1e35489a4954b 0x100a569caa10f3d 0x10b44f9879b1442) (w 0xf3c23d4ad58856 0x1af42f28abc95af 0x2b6e3b58ad98ad6 0xa7e14f87b915aa)))) (q (q (q (w 0x21162cd827f1089 0x15ac35988610b81 0x18bc14488c695ab 0x231e31788c695bb) (w 0x124a56fc56b0d7a 0x9fc56f4ae1946e 0x10bc2d6859b15c7 0x2b842b44ae58856)) (q (w 0x2b9e17b82f115c3 0x1e9a574c3290975 0x8b40754aeb892e 0x158c1ad4aed8456) (w 0x2b9e57387a695df 0x2bc600b800d05dd 0x1ef22ecc4330bb1 0x17643cd8af38896))) (q (q (w 0x15b451b84968bb3 0x2bd62b18416946f 0x21a257bc1bb0289 0xbcc50d48698ac6) (w 0x9741274a1b85ee 0x12742034af9827a 0xa7c576824c893b 0xbc451b4aed852e)) (q (w 0x1e9c0928a3785ee 0x2bf6188840495f7 0x2bfe2b1832d1455 0x1a1c50d87ab091a) (w 0x2a842b5879f0d62 0x2bb457d8af90ea2 0x28dc3d34aed852e 0x2bb657687bc946f)))))) (q (q (q (q (q (w 0x28c51088710f35 0x2b6c17882f515da 0x2b6e14a879e90e3 0x1e92311c3ef0c45) (w 0x207c24b47a5815e 0x49409e8a3695db 0x28de124824d04d2 0x1eac27c84e1095d)) (q (w 0x2a843cf84150ac6 0x28da57cc2f705e6 0x1e0c2b282c904fe 0x15ac35e862f0556) (w 0x27404b88710f06 0x15ac56e86bc813b 0x27456ec76b146f 0x2b4a04ec8710f06))) (q (q (w 0xbbc2258ac507c2 0x93409d826895a7 0x27cc3cd4afb8492 0x2743de8ad31603) (w 0x2b561788ad495a7 0x9d456e8a2115f5 0x159414f80eb04f2 0x1e8c56a879b0f06)) (q (w 0x21c404e82ef15a6 0x176c1108a04813b 0x28c51080d50ed6 0xccc2478319080a) (w 0x3ac006895f0822 0x15841f08ac5089e 0xbbc3d8845d0f3e 0x29c42cd448f8556)))) (q (q (q (w 0x112c562855310e3 0x1e8a4afc2ef0b52 0x1672247c95f091e 0xe7c006838509da) (w 0xb224afc34d0692 0x2ec14483f90cb2 0x257a32cc2f105ea 0x11742e18059062a)) (q (w 0x21ac13087511396 0x9ec15586590ed6 0x1ec4075843d04ea 0x1d422e1c78305e2) (w 0x52c0b481e10306 0x16415588fd059a 0x18bc30f85e501b6 0xfdc2e9865f024a))) (q (q (w 0x174e17882f5016e 0x123c3cd85c305dd 0xa7c04e87b90f06 0xbc40588a5c8b87) (w 0x3ac13d859b0866 0x170c3d185a914e2 0x1ee414f848f0f36 0x3aa247c783013a)) (q (w 0x123e14f848f04f2 0x120a2e1c25f10d5 0x139410d83c38786 0x8e43a8812b0f4e) (w 0xb9c17485d504c6 0x11441fc81090cbe 0xbc417a83ed0176 0x8841c784330b56))))) (q (q (q (q (w 0x23f62ea86848cb3 0xbc409584990472 0x1534202449985ee 0xc644af802b0aea) (w 0x12643d3495f8f62 0x136442b875112be 0x88405785ab0b32 0xe3c00686590f36)) (q (w 0x170c2cd85990ed6 0x9e413a827b04ee 0x3ac07481950336 0x1ec4177848f0b56) (w 0x65604e87b9053e 0x1e7c13cc5610829 0xbd4179883284f7 0x9ee3b5827b015e))) (q (q (w 0xa7e04c809f04f1 0x11743d1844b1581 0x11743d1448f85e6 0x123c2cd85a90933) (w 0x1e6a247c29f0f3e 0x25c04f8acd0d6e 0x196620a879e8b87 0x170e04c809f0b86)) (q (w 0x19624afc4630df9 0x27c2e187a308ba 0x97c12445c38132 0x123c2a485c28cb3) (w 0x19a413f88c6891f 0x1e7c17a82f3081e 0xa5c13d429f853e 0x264247829f0f06)))) (q (q (q (w 0x2743dc8195013e 0x6560d38402813b 0x12ba0d3ca150591 0xbcc27c883112fa) (w 0x18bc166427b85ee 0x27604e87bc853f 0x4c06583350825 0x123e007844d01d2)) (q (w 0x170e231818d0df9 0x1e0a463c5a90f46 0x174e4e285ab0ba6 0x25f62b083e1061d) (w 0x231e2b088c70ae9 0x1ef24e5c13d15d5 0x104a463c09d118e 0x32c20d4a0580a6))) (q (q (w 0x15842d9857494e3 0x2b4e2d487bc9583 0x130256ac4e50941 0x14c20b4add940a) (w 0x2b46568879e882f 0x263617b82f31319 0x15342cd82410d6d 0x112c2ba857d0a92)) (q (w 0x8fe11f84a095d7 0x2bee003800f0181 0x1bf2581c54d0ae9 0x15f2582c79f08de) (w 0x187c45c4b0784be 0x12dc29f8b098d22 0xbdc17984f904f6 0x1e6a585c2ab02a6)))))))) (q (q (q (q (q (q (q (w 0x2b2a566cacd15d6 0xaac12a861d0cce 0x1ef4566876b0442 0x231c3cf87a315a6) (w 0x4c2158ac2961b 0x2c3e0848a631326 0x1ef45878b0d0f05 0x1e8c5698b050f62)) (q (w 0x127a582c09d118e 0x11743cf4b0d8622 0x231e58288c7161f 0x272582c5a70f79) (w 0x170e22e879f0b86 0x2ab2588c3e11449 0x20c0d04aad8a7e 0x20e3d88723057a))) (q (q (w 0x10be2c4842f01d5 0xbdc17a8221158d 0x2c4e2a9859a958f 0x157258acaa10061) (w 0xcc41a44b17843e 0x231c55087b89633 0x2c7613a859a9637 0x21c621785b110e1)) (q (w 0x39404182990b35 0x20e2d880cb0212 0x21c40418b1d01cd 0x20e007842f0b62) (w 0x20c215c42b091d 0x13b457340838f62 0x167419a84d90026 0x3ac06582750826)))) (q (q (q (w 0x10ac007842f01d2 0x187c4de43358f62 0x9ec257853f0d22 0x158c3da87ab09f2) (w 0x1bf4154830f15ca 0x10b417b82f301ca 0x9ee0418783066a 0x10b45728af90f69)) (q (w 0x32c0418783066a 0x20e007827b01ce 0x9ee2a48553061d 0x1e8c58d80830f3d) (w 0x27446387b90b86 0x2764d0859e8107 0x14e2041c0830f79 0x12c17e42a98426))) (q (q (w 0x2354016834307ca 0xf3c3908311151e 0x2c455f43358e46 0xcd4217c79b0857) (w 0x123e1888408866b 0x155c4f98a8f0f35 0x138450d4335866a 0x171c13581a08b87)) (q (w 0x14cc2f7820903fe 0x6ac27b81cb0266 0x124c25784b309b2 0x1ac440f8687092e) (w 0x170c3a885670d66 0x2a843cf83b10f56 0x1c7c3d8872305e6 0xbdc17880030f5e))))) (q (q (q (q (w 0x2902001c3cf0462 0x1e9c001813380b2 0x2bc2001c5d9066a 0x139434b426b8026) (w 0x9ae3d8826a866b 0x10c22ecc1c109e5 0xf9457e45ef888a 0x1bf624684a28d2f)) (q (w 0x2b6c1f088d30801 0xbd43d882f31442 0x11242ab88de8e3f 0x1c7c2048afd14d6) (w 0x1ec44f9879b0622 0x289c3d5471f8006 0x1ac434387af9406 0xbcc55085690f3e))) (q (q (w 0xc3da871f0f4e 0x16c444f40039602 0x21c645883f68e3f 0x1ef2458c0031549) (w 0x17542bf8221108a 0x211c3c148458d7a 0x15ac4228ac6908f 0x21145538846908b)) (q (w 0x15ac35e85d50442 0x22c457980030ed6 0x21162a985968007 0x211e1c183870802) (w 0x211c13583e3117d 0x22c64e2879e908f 0x1e0c463c2211565 0x1d4413082630ed6)))) (q (q (q (w 0x1eac27c84b702a6 0x12de17b82f30abe 0x234e00189110f71 0x1eac17b82f3095d) (w 0x2acc3c149a191a6 0x54c12b49f384c6 0x1a4430f89f30ea2 0x1ee42be82211342)) (q (w 0x234c3d584f90006 0x1d4458587829343 0x26843b5826104be 0x1eac00187b90afa) (w 0x2b343de48d391a6 0x1e7a4d0cac10f3e 0x1e6c05b893b1582 0xc3dc82f315e6))) (q (q (w 0x1ed423d89a10ed6 0x234e00187b911a6 0x234a4d0c1bf09e5 0x234e00187b915a6) (w 0x11144f9c3bb04d5 0x211c1f38ad09437 0x27cc1b585870862 0x16a446980831436)) (q (w 0xf1c00187b90f7a 0x12dc2be400391a6 0x19a4332861f0d1a 0x149225bc5751596) (w 0x12dc458484783e6 0x12660018498896f 0x12344bf8a051455 0x1e8c13087510112)))))) (q (q (q (q (q (w 0x1e7c19685610006 0x174c501879a8113 0x15842bd80890ed6 0x2263de84990f3e) (w 0xcb42b08add1455 0x174c4f8879a9163 0x15842bd82610ed6 0x2243d58b0b0ea2)) (q (w 0x1ef425b85ab0f06 0x10c2469c4990f3e 0xc9c1358587088e 0x1e6c58883e111a6) (w 0x15ec130876b0ba6 0x2243d58b0b0ea2 0x12643cf85610106 0x12dc3de85ab0f06))) (q (q (w 0x12de24688b08113 0x2243da8b050ae9 0x12643cf40898ac2 0x97c2bb40898112) (w 0x13dc10985348933 0x170c25784d90ea2 0xbdc17882f30926 0x14e22e1c0890f72)) (q (w 0x1e9c2728335041a 0xea450187ab0b86 0x1ec4391843308f2 0x1acc40f8aa10f3e) (w 0x1aec33b86b10d0e 0x1e8c215879b0ad6 0x170e04487b90006 0x224c2cf8a750f4d)))) (q (q (q (w 0x15ac359881f0b86 0x2243dc82f705e2 0x174e1d085308b87 0x1dac3d5c2210f49) (w 0x29242e1827f052e 0x145404487b90f7a 0x288c3cd45c38f06 0x2844af48d38856)) (q (w 0x288446982ef045a 0xf8400187a30106 0x272a050c42b0f36 0x234e09282f705e2) (w 0x234c3a88afd1629 0xc3d180890f72 0x234e215879b07c2 0x504437832f0691))) (q (q (w 0x10ac3cd8751162a 0xc3d180890f72 0x36c02c89cb0142 0xbc409288d30146) (w 0x207c35e85e505ee 0x9ec218486f8d66 0xef423c826b0866 0x19c455834b0752)) (q (w 0xc3d18083065e 0x284215879b07c2 0xc3a041c6bb0cee 0x1d4458a88d50a96) (w 0x2243dc886f0106 0x1e6c1f080030f46 0x1ee42b580a10856 0xc3d18b0f0112))))) (q (q (q (q (w 0x1dac51b85c28107 0x20e04487b90106 0x10cc06d889b08f1 0xf8420284010146) (w 0x179433b842f0622 0x15ac3cf86bd0d76 0x1ee400187a31542 0x17944a540a18112)) (q (w 0x22432687b884d7 0x2a84525879e8857 0x2b2421580890f72 0x1e8c2b586b310c2) (w 0x2243dc82f10006 0x10cc3d789968007 0x1ac443086870006 0x2a842b5879f0d66))) (q (q (w 0x20c3da80a10f4e 0xe04487b905e6 0xef4041c3110685 0x14242984089864e) (w 0x10ae194834a8143 0x1052217c3111515 0x155c24f45c387ce 0x128c57b849e8f5f)) (q (w 0xd32469c55710df 0x28c481495f879e 0x265e2d688929207 0x10024e5c4e11355) (w 0x38413e49f38896 0x2816034834481c3 0xd0c1f7838b0635 0x288605b80d49437)))) (q (q (q (w 0x4c00680170cd9 0xce44ab4a498f96 0x255e2b18413082a 0x91a53ac1d30a21) (w 0x21fa552c13d0456 0x12c19d487f83fa 0x2a9e1a1834d0746 0x2afe01c83ff0635)) (q (w 0x2b1e1c0841f06bd 0x2b2615982b7112d 0x6dc565c03b0289 0x1544566c4a1093e) (w 0x169c27288930b2e 0x26be1df89ae95a3 0x2b4e22283e7117d 0x4a13bc27701d5))) (q (q (w 0x280256dc3bb078e 0x197a500c809001a 0xac0bf4add8c3e 0x184c11b4ae5806e) (w 0x21b6224886c8c27 0x352573c45d0061 0x7c448446318c62 0x2c41ab490980c6)) (q (w 0x15a41dc84b095e3 0x28f406d43b989f2 0x9fc3d94a3d8ad6 0x2bde13f863095e7) (w 0x22e257cc06301b5 0x46408b8b019556 0x2c2e0f989ac960b 0x2c3e2b68aa904ad))))))) (q (q (q (q (q (q (w 0x166258ac119022e 0x1c6a58dc44d09e2 0x16a42d887451602 0x2c1c580c119022e) (w 0x232a58ecb150e8a 0x1c4c08a8119022e 0x2c7438d857d04c2 0x232e58a87451602)) (q (w 0x158418e896d0e55 0x2bac2ba834b0e4e 0x16403186d307a2 0x15f413087131196) (w 0x1c9e58a87451602 0x232e393845d0e5d 0x1cae46589c50e55 0x1b4a465c1410b89))) (q (q (w 0x26b403181e110aa 0x15bc35e85fb02e2 0x9743898115022e 0xa84155871b052e) (w 0x2a7a369c72b0e8a 0x1d1436988559556 0x118c37a46d38e56 0x1b4e393872f0da6)) (q (w 0x235237ac3e115f9 0x2c1438d47278aae 0xb9415088548e5f 0x1cec0898aa510fe) (w 0xa5c39587450da6 0xb94454859890ab 0x2a7c24a82a109b2 0x1af4359861f103e)))) (q (q (q (w 0x44c42a87330ad6 0x1b4c08d81150e76 0x44e14b872b0e8a 0x26b415081e105c9) (w 0x1af430f85fb153e 0xa5c08987130ad6 0x1cbc39587450da6 0x1d12089c72b0e8a)) (q (w 0x2c2c38946d3962a 0x169c130871b0e82 0x186c3a285f90b56 0x46408b8257162a) (w 0x12341ad47138226 0x1d041dc874486b7 0x46c08b85af0b56 0x1d142d387408773))) (q (q (w 0x1ac4258856f09f2 0x22e430d88270d1a 0x1c6c08d8119022e 0x216c36941178772) (w 0x44c38981170e6e 0xf9407941138e92 0x9741478aa481e7 0x179402c87be822f)) (q (w 0x8e208dc56d0d7a 0x22bc08a828f815e 0x44e08c81130e2e 0x130208ac311080d) (w 0xd3208cc15d0662 0xe1c24f43b9870e 0x1c4e13f88bc8da7 0x7061c881c109e1))))) (q (q (q (q (w 0x44e4fb81130c2d 0x144a38bc5d50d21 0x1c6e29885390742 0xf3627483cd0a71) (w 0x122a04ec44d0139 0xe442ec42f785ee 0x122e1c48abe8723 0x10a213cc3e104f1)) (q (w 0x157c55744298abe 0x1cae2d38a888bb3 0x3ca397c4c9158d 0x16a457540f3802a) (w 0x1cde26489fc8e67 0x2a42344c3610d11 0x24063473b9252 0x152c26140c5818a))) (q (q (w 0x1b437840c7897e 0x19c3dd44bf8eca 0x122447a44c38eca 0x44c05689208e83) (w 0x29442a9849c8e8b 0x276a24ec59b0b3e 0x2a8c3a04749802e 0x88430f82568e83)) (q (w 0x221c0b747bf82a6 0x27d40a981c9039a 0x8842eb85f28393 0x146451a41cd82a6) (w 0x1a1424b849506fe 0x1a4c0e6816f0f7e 0x72424481530b8e 0x27d4265812b0442)))) (q (q (q (w 0xf7c2a341c98226 0xdfc46e41cd8b0a 0x16fc1ed89c887bf 0xf7c2c281cd0a8e) (w 0xdfc28c81a90392 0x1efc3428497092a 0x5bc4fa80850006 0x54c25981710086)) (q (w 0x1aa2042c1130912 0x4c411c41cd85ee 0xf7e089863285ef 0x151e275820f0a71) (w 0x1e2a2c2c38b0b3d 0x1e2439985bf88ba 0x12122e3c5a7138a 0xc04496448587a2))) (q (q (w 0xd2c1a1843300b2 0x11743c583cf08f6 0x2c44fd840f063a 0x171c3c385a707b2) (w 0x171c4e287888b8f 0x23f424b45c78b4e 0xf3c24046338472 0x9b413782528d27)) (q (w 0x9be47884b084a7 0x167a399c1d31051 0x11e214dc4eb0536 0x285a22bc56708ae) (w 0x221e2018855817e 0x4c00680170031 0x72c29248a98dda 0x207c36041cb838a)))))) (q (q (q (q (w 0x15b435e86b30baa 0x6a439b48f1816e 0xb1a47ac51f0a4a 0x23f61558221142a) (w 0x2486023804b0825 0x12541bf84dd112d 0x2602494c113092e 0x2812496c563065a)) (q (w 0x2ab42d249ad8626 0x190632083249393 0x165a111c2231045 0x15d24edc78509de) (w 0x27ee2b089f78b4e 0x172246dc11311b5 0x44c48a45c98226 0x160898004922b))) (q (q (w 0x1812301c1130c05 0x44c30046058226 0x63e089818e8c03 0x261a44bc113112d) (w 0x44c0fd49878226 0x27f60898a4683f7 0x281a31cc1130c71 0x44c5644a058226)) (q (w 0x44e0898612940f 0x184e3e885a70f99 0x1d5a50ac0050c05 0x1b3a50bc7d50256) (w 0x6c429945038a06 0x4c3574a358376 0x291e3f48017001a 0x2a2627483c90a5d)))) (q (q (q (w 0x261a548c5c906bd 0xa8e16482cf0546 0x95c54fc5430961 0x1af4358861f0d0e) (w 0x2abe27285389547 0x11422c2c3890b09 0x2afe2cc859f0b0e 0x3aa563c12b0471)) (q (w 0xba204fc09f085a 0x208a216c1bf036a 0xac1a248238512 0x1282564c3130812) (w 0xf3c2974aeb824a 0x1662580c4d109a6 0x2c32582c4d109ae 0x12ea585c4d509a2))) (w 0x135426984bd00ae 0x191c31e8324961b 0x64b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,1823994134176776196),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(17,10920657160112907026437),(20,62871669684270893737582734),(24,1026920227353051177),(42,1108003719927283858),(65,125908377272518),(66,7261835529744121292993717613133828),(68,1085493418707820751),(70,2398355979150169522184),(78,9445872500153832145056),(79,14161494171),(80,9445818463005751771311),(98,14228553877),(99,130857387475110),(112,75564874335441879278280851),(118,210014908588079),(119,10478165009568131923988),(121,959367887847751827),(123,1333121018260430853),(137,51177427936563469212387987540404125700),(138,1031445275242807444),(139,1031430430090764457),(140,1108012517094137991),(141,10000343161),(153,1122425),(154,10773348923201055662084),(162,810742502202318980),(163,1026915284316102788),(164,1026919682362613892),(176,95668787273862),(177,126455515504774),(181,626470506292979725095851516049),(182,9150553417502010835041),(198,14429708423),(199,1769972931565568044),(202,9298167939327208341652),(207,1441214007528095785),(211,35738289143858),(224,131957302001805),(227,20804149295),(228,108202661339683947062591529),(229,1657386790648406055),(230,124836643967869845626306610),(238,131401304367238),(239,633896029395834130855070261393),(245,13209264929292150972454),(253,277330607695589446404865884176),(262,8892384591956164354210),(273,1387155418501308469),(287,8707894651363075236021),(297,170428396429350),(301,170432557203494),(309,3547285),(311,13209264933140576059430),(313,126035017979635242799349786),(315,119859586490514),(316,136903627808918),(317,16846086279),(327,169328347856932),(330,66526292623430),(333,9445872508950931742893),(335,238048629997616),(337,14906410421716555104297),(340,9445818463005819019433),(350,8633945526239057166495),(351,7084333438611232047246),(375,80273342496835),(379,11363649242107861958661),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(387,1459212463857246212),(388,1459221259950268420),(391,135254360342663),(397,1026937276964839556),(401,1468220762757849094),(402,262474119257666047147430658054),(410,9445872508951535780027),(413,1035945575865442438),(424,210014103388219),(425,1400676115538296870),(426,3514388),(427,991252),(428,981902380337037398),(429,1108016365720871127),(430,9445818447612588982447),(431,15053020595190753755202),(433,923326993851793540),(436,932334193106534532),(439,986377388634980484),(441,119860593524899),(445,29058834440),(454,108313439215748),(456,138554573168781),(461,2550390792),(462,196819494387791),(472,127008023117960),(476,130305886814344),(481,1153045213557817489),(486,9445872508951267483824),(495,30225949706249592599789572),(503,13960265861),(521,14430027926),(523,9076766473646993891463),(524,14430101654),(528,186923084324884),(532,1121527164602957921),(533,127007553347720),(534,9445800424966601416864),(535,125908847091925),(539,108312969494662),(553,138553499295956),(555,66526963794000),(563,14942340129099094704159),(566,1080990366486618164),(578,1153045214430232721),(581,125359158239381),(583,125908847075476),(588,1153058410314866869),(590,633901773121805020831254225044),(603,1121523316177952936),(604,136904701288617),(607,1116968032187777040),(609,9150242661430939549736),(624,2941049),(625,1639370194458083372),(632,1080994217999302828),(633,1135039063399170220),(634,1135037413527748780),(641,210560839303228),(646,131957436235982),(647,131957436235950),(648,131957436039342),(649,131407076245678),(651,9150553421901131186296),(675,9445872508950126370961),(696,1117009263874285661),(700,1139547611432755384),(706,1153060606586691772),(735,123158187925568),(736,186923486978116),(737,135254628819094),(738,1139536614974136484),(739,9335174030108285902912),(740,1842008532686258180),(741,7748447747163028619411),(742,1031448573777313925),(743,2629753),(744,544997684701429808),(745,9445818463005886242992),(746,3547445),(747,27716370470),(748,9224493560170953719986),(751,3449113),(753,3514649),(754,3547417),(755,9298118379386046660742),(756,3318043),(757,3416349),(758,3547421),(759,9335178524913632428186),(760,3350821),(763,2892073),(764,3481897),(765,3547433),(766,277330608654923736974124138512),(767,14499618272979467206722),(768,1783483730447679532),(769,1819512527466643500),(770,1842030525603495980),(771,195720251220004),(774,2531609),(777,1157562007659872340),(778,117659019255848),(780,3137847),(783,3547447),(784,14942340130748496445506),(785,1026937277233332422),(791,3547457),(792,35738289143828),(793,30528992813381748808515604),(794,9150553443342144798840),(795,3252549),(796,3099395315889445421062),(798,3252551),(799,3318087),(800,1837524728295251974),(801,1878068121400131634),(802,3539065),(803,14610298737421724516418),(804,80273342496875),(805,756685010740740136),(806,1220729),(808,70730204196258027511496836),(809,1026900988382969956),(810,1117025213370474616),(812,9187347846801680384148),(814,3514709),(816,3383639),(819,3514711),(821,12950091770787864870978),(822,954843394345042004),(825,463906499908206633),(826,35738289045512),(827,3514721),(828,864771401797632064),(830,138548264091780),(832,1860096054423994406),(833,3481957),(835,3383655),(836,138553499295951),(837,3449191),(838,3481959),(841,1153054010859290784),(842,1080944183911415920),(843,125908376780947),(845,74961444515344891086233720),(848,34156213174254881468710950),(849,3481969),(850,508963389520224297),(852,1860053722890649650),(853,963850593599782998),(854,1035908187637710950),(855,1008886589873487968),(858,66524816064572),(859,1139534415078768788),(863,810728206269186100),(864,107605761626495690282967060),(865,66524816048176),(866,3375124),(867,9445872508952140095696),(873,1031448573509214404),(874,15385039458423552778281),(878,4362469384),(879,9335065928322052685958),(883,959382182505652371),(885,135254359924883),(887,1080969466973855761),(890,125908511531156),(894,127008962543780),(905,1153060607592603709),(907,2941237),(909,9445818463007295275182),(911,9335178524913699397813),(912,1085493419378909320),(914,1117012568181407864),(915,125908377297060),(917,9335174030110769250488),(919,1837528577592639554),(921,131957436063921),(923,32946918338680239438708780),(925,66498779220541854063067284),(928,4464575992129231691817),(930,222655533981702),(932,8634058124478226407589),(937,107605761626495690752827428),(950,25703202866),(962,77380587633869427754893516),(974,77380587588826834210037908),(976,20804182047),(978,66524480446514),(980,66524480446484),(981,8120664117),(982,8449437547607555735699),(983,129757741736132),(985,66524816048159),(987,132506252263560),(989,1116972980930379896),(991,238051180060713),(1036,175926223011871),(1037,169330495365156),(1038,2892057),(1039,3416421),(1040,1607847196761096240),(1041,1387155418836803634),(1042,169330495422517),(1043,3383607),(1044,131957436063918),(1045,4161183764),(1046,5704761397),(1047,4161060872),(1048,1720442135448969278),(1049,47834259308564),(1050,20804755518),(1051,544997681681383441),(1052,20804255797),(1053,3383679),(1054,6936791021115222950025),(1055,18791178248),(1056,117112082432133),(1057,117112082702469),(1058,1153060608667254995),(1059,13577312605486631624745),(1060,136905707921577),(1061,1157564209166024768),(1062,141303955062848),(1063,1153060609405583580),(1064,1612349146651205702),(1065,9150310206077084893214),(1066,7859209291242790887558),(1067,140754200043689),(1068,1441187618913329169),(1069,16711999672),(1070,1544791303614152742),(1071,2548021),(1072,3416405),(1073,1139543212245663940),(1074,1108012517094514854),(1075,2398355985748044693524),(1076,127008023134358),(1077,846777897163571333),(1078,123709354033357),(1079,8449626707038980866180),(1080,25692699239116721896177684),(1081,14429634695),(1082,3137857),(1083,66524816064560),(1084,549499632041312304),(1085,2629943),(1086,1112492474403037332),(1087,8633945523490613698722),(1088,21475369008),(1089,8120705072),(1090,77380144655277889508679840),(1091,66498779337645340180627590),(1092,103366442524835),(1093,7464798320405253933127126395519024),(1094,6510256196),(1095,1333122117772058660),(1096,210014103388211),(1097,9445872508951536042172),(1098,1153060608666992819),(1099,262470492037476332793191841836),(1100,959370087072440467),(1101,13154000905),(1102,968383332164452484),(1103,9445872513898734166197),(1104,16711868600),(1105,1153054010859290831),(1106,990909030103941189),(1107,633901773306272447823716139170),(1108,981897982155816976),(1109,13758939272),(1110,42540427894171886084087061399695802528),(1111,3416373),(1112,1121523315976626344),(1113,32644723813297375276466196),(1114,30528992889958886600376340),(1115,1108003719927292039),(1116,170428664791078),(1117,101166412488840),(1118,1153060607593250925),(1119,1139531666702352538),(1120,15384967400829514850324),(1121,1153045214363123867),(1122,170978420703292),(1123,20804280373),(1124,9482747967847440818229),(1125,1139536614974202029),(1126,1157562007794753622),(1127,35738154844198),(1128,16912728161),(1129,8449559153044570308740),(1130,125909249728676),(1131,1387154318989631508),(1132,175926222913567),(1133,262468981064678267941168398340),(1134,33853944744784538091667500),(1135,76171182126845240645615812),(1136,76171182140342292813521032),(1137,9335106447525834768546),(1138,3449129),(1139,169328817643556),(1140,262473514794756239832709087236),(1141,1612350795918647337),(1142,193520556744784),(1143,1139536614974398660),(1144,4464598510128509394985),(1145,170428463489062),(1146,7464206541841843005539712053641282),(1147,102767402561894836414881874),(1148,170979897262150),(1149,7896062235448490180742),(1150,35738154868784),(1151,35737349439519),(1152,1531277205324841013),(1153,1387199404939059250),(1154,13134568224770857803817),(1155,9445602264932790042685),(1156,292768063391170577),(1157,175929444278313),(1158,633901471333153051283839123660),(1159,391858252256002086),(1160,17181909223),(1161,140754200355000),(1162,1787965337157812228),(1163,1531274456545517588),(1164,9445602263833211363488),(1165,18790817809),(1166,117658348167254),(1167,186923151433796),(1168,14429528199),(1169,18791604244),(1170,229254349103186),(1171,3800484180132679155720),(1172,484580867991042345405566264820243863289892),(1173,5704687647),(1174,15503941847),(1175,20804059167),(1176,1531277205324840980),(1177,2293845),(1178,16913186913),(1179,3407892),(1180,26391030841352),(1181,47834460635156),(1182,46734747664404),(1183,50583239802900),(1184,18790916104),(1185,5704785973),(1186,1139540462862303419),(1187,35738154827796),(1188,35738289045524),(1189,2293909),(1190,170428664692767),(1191,109413085282471),(1192,20804182054),(1193,202317723689008),(1194,2293897),(1195,1040449722295435396),(1196,9335174030111373131952),(1197,267425577478563625112409767956),(1198,135254360367254),(1199,132506252247176),(1200,1008885487810977801),(1201,1265534037829910536),(1202,21542453286),(1203,35738289045542),(1204,2547732),(1205,125909249663140),(1206,5839167558),(1207,118211795779732),(1208,1603340847750209572),(1209,20805214270),(1210,1153054011731583152),(1211,1860047126156468294),(1212,1878060425020194884),(1213,9445872477612233072813),(1214,136903627808903),(1215,1121523316177813670),(1216,135254628819142),(1217,9150310206077085081664),(1218,869298644079460514),(1219,14905446628855839596585),(1220,633896029395852146902847185041),(1221,131957435981998),(1222,196820165517379),(1223,1657386792527913008),(1224,1612356293946564678),(1225,1153060607928934560),(1226,1153060609606516845),(1227,9335137994716412084412),(1228,9445872513900143747260),(1229,1080990368634101844),(1230,1108012517093875847),(1231,1022420481855627428),(1232,1135039063399170237),(1233,1612349146651205670),(1234,3375225),(1235,127007552766087),(1236,1080943079768596521),(1237,1612345298226036774),(1238,959381083127947397),(1239,1071970524056510609),(1240,9335174030109359071281),(1241,7932901679850289528979),(1242,8855464055267173736489),(1243,14228299911),(1244,9335106449725394895010),(1245,1108016365720871110),(1246,170428664791071),(1247,1130533264211607716),(1248,77380587570812985120686244),(1249,125355601207437),(1250,17181909207),(1251,136905372737720),(1252,210014841978942),(1253,544992186539229222),(1254,633901773785977887723682726069),(1255,1585329197751640141),(1256,66528037314601),(1257,9150242665829321703544),(1258,13577312605488041033805),(1259,633901773084911518939671339176),(1260,9150454357554480742416),(1261,77380587633869427217891501),(1262,8633945523490613641361),(1263,2941239),(1264,1468220762757849127),(1265,18790817799),(1266,197366498344998),(1267,123314603042287727034376258),(1268,1824016129711505474),(1269,136350046027873),(1270,1783483733065171010),(1271,18790547461),(1272,135254360367302),(1273,1139534415078768836),(1274,1612349146651205673),(1275,139104933036273),(1276,792726454291169289),(1277,139104932995287),(1278,262470492037476332790708486148),(1279,66801010733996155004666020),(1280,1080983771162443888),(1281,15503909077),(1282,51509735027119074660946957828498800644),(1283,32039854985043497655459884),(1284,136905372475576),(1285,20804255763),(1286,633901773896658352168154661036),(1287,20804427838),(1288,1153060607593251003),(1289,981897982156210240),(1290,262463237744553761983627837444),(1291,8412679160296561352741),(1292,1117010919383040102),(1293,1067478470241157318),(1294,936862535100989575),(1295,15503909074),(1296,18791178293),(1297,118211795656837),(1298,139102516822221),(1299,1612350795918647366),(1300,135254360342735),(1301,9076838540037124849798),(1302,210027525054511),(1303,1914056232663302152),(1304,1603372184301772868),(1305,153937332477957),(1306,1085498366040055973),(1307,8120705077),(1308,544994935452770340),(1309,114362498031751),(1310,8120336392),(1311,3088392),(1312,991240),(1313,1026937276561686660),(1314,1603340847884836932),(1315,1008926177124515936),(1316,981901280825409620),(1317,120960709206164),(1318,1265537886321950728),(1319,136903627784390),(1320,77380587498732848476881044),(1321,77380587498735597255950484),(1322,135255165690054),(1323,132504439890055),(1324,216195324518236168),(1325,106115557138606),(1326,50583239688212),(1327,13959757895),(1328,515044718053547161498277707908),(1329,140752589545632),(1330,1724945734069534770),(1331,1139547611433017528),(1332,9335178533710866424028),(1333,1139534415078654100),(1334,9445872513900143747292),(1335,1026929028479910053),(1336,9076766473646993825927),(1337,9445818459157528420528),(1338,131957436039345),(1339,68915560935102388437680260),(1340,990912328840544404),(1341,129757876101284),(1342,129757876101316),(1343,1108003720128938134),(1344,8117526753722108256404),(1345,7859128219301800099880),(1346,1139547611433148600),(1347,1121527164602982497),(1348,1153060609002946765),(1349,120960709206212),(1350,4746561749540568281227065086435473),(1351,125908847075538),(1352,262470492037476332790507159556),(1353,1657439569421647920),(1354,9445872506202488479932),(1355,1153054011597529264),(1356,197370525368382),(1357,1603340847884836900),(1358,140753663434912),(1359,1612349146650796070),(1360,8120885315),(1361,207265324654630),(1362,8449455565305607004329),(1363,1076486769141743812),(1364,3088695),(1365,2547833),(1366,8255381566),(1367,9445872508951535943856),(1368,169328817643540),(1369,20804280370),(1370,2531348),(1371,32988906012692),(1372,4026966066),(1373,532533),(1374,2293813),(1375,77380587570810235804811452),(1376,136905372737751),(1377,1121520017038909600),(1378,120960574963845),(1379,11363649242107862130708),(1380,990909029970133125),(1381,887308094182588581),(1382,8707894651363075195048),(1383,9335178538107838931125),(1384,76473745654667421699965096),(1385,1139534415481462938),(1386,1139543212245663908),(1387,140753663434972),(1388,991285),(1389,1053966022494265479),(1390,2793783),(1391,8120705084),(1392,544994935318528068),(1393,12684566593),(1394,6789194545579406041221),(1395,125356473065513),(1396,1108016365720846543),(1397,129757741858853),(1398,1878056576527925284),(1399,130857387704535),(1400,991317),(1401,103911969529887),(1402,1040449725517054102),(1403,103908211408916),(1404,153934379515921),(1405,12080816263),(1406,125908377288852),(1407,1040455773166305414),(1408,140753663516897),(1409,17181909203),(1410,140754468823228),(1411,140754200043701),(1412,197366699671590),(1413,15772459221),(1414,135255702691975),(1415,8120582182),(1416,139102651064525),(1417,1153060607593439420),(1419,1126035161941164083),(1420,127006747459719),(1421,5192923331761425220963724221186220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693040,get4 s2693040 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693040 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96258ac15311e5 0xb5c5824b1d82a6 0x2042168c81105a2 0x2bac0b742d7960a) (w 0x2b2a575c4d509a2 0x16d424f84a1160e 0x2c7e26a84d1032e 0x223a590c43d08ad)) (q (w 0x4942b386bd0bf6 0x135426881e10942 0x223e58f880d0ec2 0x7840a98aeb0ec1) (w 0x2042575c7610fea 0x15bc4068b1f8b56 0x2bae57585f90d72 0x11d440884510b2d))) (q (q (w 0x13441b8836709ae 0x2c9605d87a89647 0x204413f82970ef6 0x2c8c3f4810b05ce) (w 0xb5a591c80d0f96 0xb4459182d785b2 0x223c0ce81970436 0x1292591caeb0fea)) (q (w 0x2c9e26a84d10622 0x2ac1d7891513d9 0x5bc11d852502aa 0x1ae42fd85d50d46) (w 0x6c52385690d7a 0x9fc3bd81450896 0x65c58282970b2e 0xdc41b6836709ae)))) (q (q (q (w 0x1d843d884d1098e 0x2c9c40884f9024a 0x20240f0880d1646 0x6e57587f5111e) (w 0x204458282d90af9 0x6e00d8aeb05b3 0x72216bc2df05ad 0x2c5411a82b3035a)) (q (w 0x1a1c41388af0442 0x17d440f84950be6 0x2c120e4c4890256 0x8d60ce881114b6) (w 0x1a1c12c85a31345 0x18c0b985f3104e 0x2c7c11a45f582a6 0x2bae2d18258911f))) (q (q (w 0x187c343815303d5 0x1d842b686bd0d62 0x7ae00d888f101a 0x4ac0a981c902dd) (w 0x7840f5877b111f 0x174200dc7610036 0x7842d88a47076a 0xdc41b682111152)) (q (w 0x84c40484f906ce 0x11448a41eb8036 0x12c425786470ba3 0x1cc0388425075a) (w 0x3c42928543044a 0x1a1c351823701ea 0x1ac435c85d50bda 0x1dec05785690d7a))))) (q (q (q (q (w 0x165c13f8a5b0866 0x131c0ce84d70b32 0x7ac40887b109a2 0xdb410888a903c2) (w 0x204427c836706e2 0x6e00d82131012 0x2034038c5ab0af9 0x6e16b88110036)) (q (w 0xb62039c12b11cd 0x134c21487e90b6e 0x3c600d87ff09aa 0x4242d18a930905) (w 0x11bc2a2870b04aa 0x187c33086a3081e 0x15ac35e86b10d72 0x84404388fa83d7))) (q (q (w 0xb441b6819d02c2 0x13c0298102810f 0x11bc3858109010e 0x7840f5831d018e) (w 0x1ffc26a8aef0fb6 0x202426982d10036 0x21e078880d1602 0x291a078c31d018d)) (q (w 0x1f6c04381eb88ba 0xdb41b884d515de 0x134c00d87ff06ce 0xb460318172810f) (w 0x204216bc5c90c81 0x21c22e87e90b62 0x134c26a8aef0fb6 0x58200dc01b0ffe)))) (q (q (q (w 0x10a45234087961a 0x1284565849e85b3 0xdb626a84d1032e 0x115a1b8c5a10c85) (w 0xfd43e544258866 0x190e0f088828c83 0x236c1f948a98f26 0x1ec4263846108ee)) (q (w 0xe404b82fa91f7 0x2a4e13f86c28073 0x2b2e26884d70b2d 0x103a580c8831019) (w 0x198435e861f141e 0x6c4544a0f8d62 0x2c361f089f29153 0x11743f485a91021))) (q (q (w 0x15f42bd85610fb6 0x2c9e416877a9647 0x7843bd828911f9 0x2c8a47ec01b0f26) (w 0x22a440688fd04c2 0x16cc57387e89153 0x65c10c82650aea 0x23f63b0801b033a)) (q (w 0x15843f4845d0fb5 0x2c8e2be857b0b66 0xf54594c45d0fd1 0x15842b987db0a5e) (w 0x134c59188fd07ab 0x65c10c821709a2 0xf5247ec01b033a 0x295a1eac4d109a6)))))) (q (q (q (q (q (w 0xfa417e8b2b865e 0x16cc3f4845d0fb6 0x8f41ea85750aba 0x12841b68b230076) (w 0x1cfc26b88fd093e 0x86410b84d509a2 0x22a40ce801b032e 0x85c321880c842f)) (q (w 0x1a9a00dc01b0f26 0x153c1234217853e 0xa7e55582588433 0xaac35e861f04b1) (w 0x190e2b783d582a6 0x225a20bc057082d 0x1344250473f89fa 0x21c25e48a989aa))) (q (q (w 0x1a1c47587ff0abe 0x2bc095823b0c16 0x1dec1b687610fea 0x13540ce823504c6) (w 0x134c00d85311012 0x2044582827f09a2 0x11744e287da810f 0x112c49987ca86db)) (q (w 0x18a42ef836d0fd2 0x165c582827f0592 0x1e4c15584d709a2 0x20e2043c811010e) (w 0x7cc4b3436d918a 0x21e043857c918b 0x22843ed48fd963e 0x21c2d48b28963f)))) (q (q (q (w 0xc258fcb1f1647 0x98411e87611152 0xf842ae85a90fd2 0x135426b8b230fb6) (w 0x22a60438b1f0ae6 0x87c15580af10cd 0x1f6c1f0855d0512 0x15cc26a84d71646)) (q (w 0x1dec47e8793163e 0x23122b9c0871152 0x2024130876102a6 0x1fa421487ff0b4e) (w 0x2c7c26a84d30b52 0x23f43c980870556 0x23f43c982ab164e 0x21e40885730f96))) (q (q (w 0x225a2b9c1250475 0x23aa454c4dd09b6 0x278c00248c58d0e 0x203413f87a491fb) (w 0xdc0a247a5810e 0x2c8e13f8236963f 0x2c9e09580b70475 0x26ae0aa83211355)) (q (w 0x2882594c46b06bd 0x1af2596c6bd0bca 0x3521bdc56f06f6 0x107c3d884c713fa) (w 0x29143fa4b2f88c2 0xdf41c087cb1616 0x17c02d8b2f0876 0x1f6c57787ff147e))))) (q (q (q (q (w 0xf4c22b86ed08ba 0x134426985330752 0x1af42f2801b09aa 0x20342b786b3103e) (w 0x2941ab405b810e 0x16b402d87e880bf 0x202429888091022 0x16e00d84d109a6)) (q (w 0x2c02298c2a506a1 0x16c3b081f3010e 0x10cc22586409013 0x1e942a280af0b2e) (w 0x16c411a877b160a 0xd6a11ac4d109ae 0x18c1db46418ac6 0xe5c27f8524947f))) (q (q (w 0x1e4c11a8810948b 0x15bc35988611012 0x8d6043880d0fd2 0x11740188b270ef5) (w 0x15bc35e85d50922 0x2032404c087101a 0x5ba580c0871642 0x6ac47d81750082)) (q (w 0x2c041d7873711d2 0x1164519880908c2 0x17ec2f287b1098e 0x15bc35988610d7a) (w 0x2026043880d00b6 0x11740188b2d0ef5 0x21c406856f0922 0x1cdc1d7888a91f7)))) (q (q (q (w 0x6b447d845908c2 0x1ec426b880904fe 0x1ae435186bb0cee 0x2034408805b0ade) (w 0x9b41114809810e 0x225c01883510ef6 0x131c22c846108ba 0x175424884db0f62)) (q (w 0x15bc358883b0d7a 0x88e043880d00b6 0x9b630081511229 0x88c47a838108ad) (w 0x146428e845908c2 0x1ec440481e503da 0x8d42b786b90d46 0x21c406805b0ec2))) (q (q (w 0x280c3a087fe8447 0x27b43bd8637060e 0x124407b84db0062 0x1af42fd87b1098e) (w 0x21c406805b0ade 0xc1e22e87db0f96 0x19dc23c8433085d 0x21c406856f0d76)) (q (w 0x6b405180f49013 0x11dc39b8afd035e 0xc1c3fa8809075e 0x116435e85ed0f62) (w 0x11743ed83e108c2 0x16c043880d0ade 0x9c43d240f58f96 0x225c52d83510ef6))))))) (q (q (q (q (q (q (w 0x11e421983810b3a 0x7b428c851d0f26 0x118407a81f303ca 0x67426b822308b2) (w 0x20ec3d884d1098e 0x15bc35d86770d62 0x203402d8761046a 0x1dea07ac811010e)) (q (w 0x1fd40d7c03111e2 0x11743ed856306b6 0x1a8c269898f0ffe 0x203402d856f0d72) (w 0x12440d74223810e 0x1ffa0d7c087101a 0x134c28f84f90c82 0x16c2b786b90d46))) (q (q (w 0xd42138c087101a 0x146c44b83078566 0x9c4269c3af06b7 0x11743ed81af0fea) (w 0x7940f6845908c2 0x20ec3d884c70446 0x203402d856f0d62 0x280c3ff41af810e)) (q (w 0x2c5c3d24223931e 0x1ffc2ce877b0ac6 0x9c427c84330062 0x134426b851f08f2) (w 0x1a8c35d867709aa 0x203402d856f0d72 0x7b426987db010e 0x1f6c1f0822303ca)))) (q (q (q (w 0x1f2c22c846108ba 0x131c40880f5035e 0x1a8c358883b0f62 0x1d8411a856f0d72) (w 0x3d6043880d00b6 0x147a0d7c44b1595 0x88e29281e58352 0x8d60438af11019)) (q (w 0x16c413f8adf0f25 0x1f2c22581af0b3a 0x203426884d7046a 0x6be3f48811010e) (w 0x134426b85bd0b31 0x9fc16084750a2a 0x952138c2ab0592 0x11843d884c7140e))) (q (q (w 0x134e22e81ae898f 0x9c6043827100b5 0x1b4421810514c1 0x11e41d483b50dda) (w 0x167423184330e16 0xf84138879314b6 0x135c0cb84d30fb6 0x6c2688367033a)) (q (w 0x19dc35e862f01ea 0x21c406856f0d76 0x204411a87cb00b6 0xa34263401b835e) (w 0x116423c87a9075e 0x1e942ce8433015e 0x19dc00d877b0442 0x15bc35e86bb0c3e))))) (q (q (q (q (w 0x203426884d7035e 0x6e408805b010e 0x16e15682a50c05 0x962043c9911061) (w 0x14ec25840f58296 0x6764e78896832f 0x21da0d7c3a90689 0xc84207423583e6)) (q (w 0x18c0ba42718b92 0x103c022817086cf 0xbc41ef405d80ba 0x131e15585a487bf) (w 0x35c1cc802111d1 0xfdc1be8421081e 0x962268c3d907ea 0x8ea269c9c9095a))) (q (q (w 0xd0a26ac287025e 0x89c30144d7879e 0xa5c2d882ec8a33 0x14760f989528a37) (w 0x167c52884d91461 0x8e00e80228bdb 0x133626784cd0d51 0x2702376c4e5094d)) (q (w 0x1394449827f0ae6 0x16b42d7878a8ae7 0x117e22f87108e17 0x5ca119c2330d51) (w 0xa3411d476180b2 0x16840e6477b824e 0x73612b825502a6 0x1df225ac1530969)))) (q (q (q (w 0x127a3c9c7730b5a 0x168435447a58aa2 0x5123d8c2291416 0x6c0d047cb89de) (w 0xaf600d82bc8343 0x24323edc01b11bd 0x6c4c447e98036 0x1ffe00d89b88feb)) (q (w 0x32404c01b11c5 0x6c456400d8036 0x204600d88a6901b 0x4a445c01b13b9) (w 0x6c00b40138036 0x5ae00d816a802f 0x8320efc01b03bd 0x6c328420d8036))) (q (q (w 0x229e00d8a8c8ca3 0x2b6a43fc01b10fd 0x6c3a448ad8036 0x94612886a88037) (w 0x2032354c00d0d7d 0x5c33e47499112 0xeec456800d101b 0x13dc29b48df878e)) (q (w 0x4c35448e3879e 0x1a8c29046a9802e 0x3400b864a91e3 0x45c2c48b1a91f7) (w 0x7f44bd887f1022 0x221614b851b110a 0x2032486c043081d 0x125a406c00d0026)))))) (q (q (q (q (q (w 0x8240d049538912 0x7bc09a420983fe 0x26261be83f6826b 0x20220d7c059035d) (w 0x2a242cc853903a6 0x23ea274c4e90792 0xc1454848fb8026 0x22162d888849373)) (q (w 0x256e21984d912b5 0x17224eec8891109 0x1692518c0a9016a 0xf042404a518a02) (w 0x16b43cc4a618b5a 0x3b41634a898b72 0x2b2e2808520951b 0x2b6e53684e50f49))) (q (q (w 0x1712580c98b0979 0xf6449e4b058272 0x217642e840e927b 0xaac50585d104b1) (w 0xc142ed8647104e 0x25b449e80d50732 0xc22084390162 0x7fc28485348873)) (q (w 0x24fa2e8c8090b2a 0xf6421c8b0b8162 0x9fc0588630962f 0x1fb44c188849637) (w 0x1bc2593c7970e8e 0x11745934b2d8122 0x2bc458b8b27902e 0x178c33384d0965f)))) (q (q (q (w 0x199e30b861d10c2 0x91a598c5ad14d9 0xaac58d8255043e 0x682599c0b10cce) (w 0x30c2778ae503aa 0xb942aa822d0b32 0x16c443f824f048e 0x2ccc3cb8297022e)) (q (w 0x4f43a3800307da 0x45e57888170ff2 0x45c0eac45d0fd9 0x17140d0411795e2) (w 0x45e59781168b8b 0x2024552899f0b89 0x17160c28189039e 0x1a9a552c2ab0c61))) (q (q (w 0x22ec2e246a78c5e 0x74c06345c5827a 0x2cbe2d3857c95cb 0x1722599c0b11279) (w 0xc841af88270f62 0x24fc20f846b0bb6 0xc141ec80d51276 0x89c5328350966b)) (q (w 0x224412a4a658b06 0x187c59bc83b1123 0x119449486850cfe 0xf641558a6508d6) (w 0xaac57b82189673 0x9644ef89a295ef 0x2bdc0928b3902ae 0x1e6427c84890556))))) (q (q (q (q (w 0x15ec4e380b1102a 0x1fec2be85a90b6e 0x216c2be85a9100a 0x6824efc1170006) (w 0x924127822b026e 0xd5430e8a0a95ef 0x11743f74b398b92 0x20ba59ec9df1677)) (q (w 0x11041928043008a 0xe044594b3f92da 0x2cd45994b418606 0xf6459f84891682) (w 0x119449f87e30556 0x117400183d908d6 0x28c4ad4b358162 0x12242cc8acf024a))) (q (q (w 0x1f942a4821910fa 0x1e2c4898577052e 0x2cd422e87e31096 0x45c1ec89df167a) (w 0x128418689a08aef 0x152c10c84a312b7 0x277e09e857b138e 0x13f627e81570961)) (q (w 0x15dc08b89df1675 0x2b3e2d4857c93bf 0x9fc14b8aa50f15 0x8b43d682470146) (w 0x2b3c22e813d0d5e 0x277c2e2806700d6 0x149a08bc1170aee 0xf4436c81f7042e)))) (q (q (q (w 0x45c3c042178752 0x2bc408b877f159e 0x15de22e87728a4f 0x96208bc1170a4e) (w 0xd5459c80450c3a 0xc141f8835f12da 0x10e43cb43558606 0x98457887f904ba)) (q (w 0xfc61ec8b0b022e 0x2c2a21cc04504b1 0x79c166452787b2 0x18b430288130f5b) (w 0x178c141828b132e 0x18c458d839906be 0x107c4b6844101aa 0x2bc440b87ed0162))) (q (q (w 0xaac1ec8b0b0866 0x9843cb83f108ba 0x2bc408b800304ba 0x107e02c882e87e3) (w 0x119424483551165 0x165c3bb84d908d6 0x2c42ba85490abe 0x1dd400183d90866)) (q (w 0x1dfc3b987810b52 0xf645858af107e2 0x1dfc13187690556 0xd561f8811715e2) (w 0x1df426c821708f5 0x15d42a48b310b2e 0xd543c085a90866 0x1dcc08b82630ed2)))))))) (q (q (q (q (q (q (q (w 0xaac57883f10efe 0x1dfc08b82630ed2 0xb5a08bcaf107e2 0x103c2d28045095a) (w 0x149a10bc6611076 0x174208bc45d022e 0x4f410c43558782 0x149e21e893e87e3)) (q (w 0x1746222844d0d51 0x103c23580430649 0xf642ee866301ae 0x44c1568a8c905f) (w 0x175411d84d50262 0x230431386c90cbe 0x2bc440b411387ee 0x22ce0f38aca855b))) (q (q (w 0xf6441782711651 0xd341cf833a84e3 0x8cc32b49df8692 0x45a119c3f7116a) (w 0x197426848b59286 0x182c30886610bc6 0x35a546c82509a3 0x9c00f88c10bba)) (q (w 0x22bc4114acb9522 0x2ca62a584a29637 0x149259ac1cf02c5 0x213440b4b3983c2) (w 0x11e259ec8b515e2 0x117459e4b3f876a 0x2dc1ec893e967b 0x2d0e30688249683)))) (q (q (q (w 0x2a325a2c8b50f31 0x47c0c04a8d816e 0x2cf42be4b47823a 0x2cf61568b4504c6) (w 0x26e25a2c07f0121 0x1f40d049b98606 0x1e5c2d881d49693 0x2dc58d89369697)) (q (w 0x14fc1198112926f 0x24dc11289b90a86 0x44e08b80b707b2 0x1774331890d01ad) (w 0xa2402d86308467 0x13541fb83030c42 0x44c11988af10c2 0x2d2c05b87b907b2))) (q (q (w 0x2cf4232846b022e 0x1104565411395e2 0x208c585823b044a 0x134405b87b90512) (w 0x2d2c05b87b907b2 0x2cf4232846b022e 0x251a112caf10226 0xa242f8823b026a)) (q (w 0xfdc1fa837d06be 0x411984d110c2 0x11ac2328113044a 0xf643f685ad1026) (w 0x2d2c05b87b902ca 0x117408b8af1167a 0x111422687248003 0x4d60fe88108227))))) (q (q (q (q (w 0x165a112c46f0e1d 0x8ce276830d0f4a 0x281c26ac28d1049 0x17741be8399115e) (w 0x24f449d882d127e 0xeec392841d1442 0x1ee41ec8481078e 0xdf63f68109016e)) (q (w 0x24fa2f8c2a1120d 0xf641be86638866 0x1354301437d816e 0x119c15882b5115e) (w 0x2af4220882d0bba 0x1ee41be870f1682 0x22d43cb81170002 0x2132000c45d15e2))) (q (q (w 0xac622e8001116a 0xad608e8ad50e85 0x9c21bec2bd05cd 0xc1441386610f62) (w 0x119e158857c84e3 0x182c457830304e1 0x2dc1ec882510e2 0x352138c4650442)) (q (w 0x198c2cd827f1686 0x2dc1ec85750a92 0x212158c1170562 0x182c18284d58d0e) (w 0x12240e482390c66 0x2042182c2210256 0xca426041d183a2 0x142c1d282be8f4b)))) (q (q (q (w 0x19fc2fd84d48f63 0x122409584950d0a 0x25ec15e44d58442 0x204228dc51b05ce) (w 0x8041058589141a 0xfda105c2e91116 0x22bc32e882f0606 0x1976095881b0c22)) (q (w 0x199c457812b1035 0x2dc41c867f8c2e 0x2dc1ec865c9023 0x35c0e685da8cbb) (w 0x206c09381690c0a 0x134415982b704ae 0xf6411088110cce 0x16ac2ba41cd816e))) (q (q (w 0x2dc182865c89a3 0x20be22288fa8cbb 0x1972438ca4d01ad 0x73600181cd08ca) (w 0x264c531882f0b35 0x1224138865d84fe 0x9c432e8a8c84e3 0x1d7423786f70212)) (q (w 0x16ac15881cd0eb2 0x1344001855f0a92 0x174456141cd88ba 0x1be408485ab14c6) (w 0x258c06a427188de 0x1c0c0ef86e500c6 0x91c051812508de 0x54c12f82970cb2)))))) (q (q (q (q (q (w 0x16ac39887e50ee6 0x15f412f827083bf 0x157c2a781df0b56 0x77e0e6845d09a2) (w 0x7340ef8b070e99 0x95a0e6c5ab0562 0x1b020efc2210cfe 0xd1a138c23b0e26)) (q (w 0x11744254659877e 0x2dc0ef465d8aea 0x18c3778a2e83bf 0x41c06a86db0bc2) (w 0x284c46185ee8cff 0x1bec33f8a631326 0x1da42e380b108de 0x1174425878b03be))) (q (q (w 0x15342af878f02a6 0x1d3c3c1865d0a92 0x11fa0e6c2b1039a 0xfd438484330212) (w 0x2ec266865708de 0xdf2158c3d90442 0x11bc384437d8212 0x8642cc81bb06fa)) (q (w 0xac43bc825f052e 0x19742a4845d0fce 0x73439e87910b56 0xac628280c6839b) (w 0xdf6024831b068d 0x166417284eb0579 0x17be08486f6899b 0x1da20dbc1b70289)))) (q (q (q (w 0x141429b45c78b8e 0x19761868abe8a6f 0x19fe24f87cb0945 0x1b0618a81430945) (w 0x14e2377c0530981 0x834186801b077a 0x1c4e250849f0b0e 0x1d3645d887f030d)) (q (w 0x266419a85510e25 0x154447b471389ca 0x139444989990866 0x1f2e00087648f07) (w 0x130243fc06314b1 0x8c413348bb9602 0x241e0e688f782ca 0x1bc432f85e515f1))) (q (q (w 0x1c3c42981051202 0x240605b83d908de 0x240417382a11021 0x73448387b91016) (w 0x640580009023 0x2044483c765039a 0x10cc3494811839a 0x149c3f68853127e)) (q (w 0x73405883d908de 0x24360a883248a4f 0xfdc20781730606 0x178443086610bf2) (w 0x11ac23285dd0bb6 0x784378806301ae 0x202c1ec82e90416 0x82e24887470f72))))) (q (q (q (q (w 0x24249bc45d1305 0xf44222844d0d36 0x16403186f1090a 0x103c220890c8d37) (w 0x209c33083f504b2 0x35c2ee85db10c2 0x1c3c23584650d36 0xb4c22e87ed08de)) (q (w 0x149c49b820b0542 0x1ee440583d90162 0x2464572420b839a 0x22c04c89d285a7) (w 0x86c03f81030202 0x1e419483bb05a6 0xba4222844d0e4a 0x161c1dd87248437))) (q (q (w 0x86c44f82330902 0x11743f6846f0e1e 0x232c3a3871302ca 0x89210dc48d0d82) (w 0x24dc10d8225857a 0x1d1c3fc848d1196 0x1dfc401820b039a 0x1d22105c1cd1022)) (q (w 0xb9a10dc1cd126e 0x232c11281cd126e 0x7343a3821b091a 0x20443bf88030416) (w 0x2c9a105c165039a 0x82c3b2825d039a 0x82e0e688110efe 0x86e14b816504cd)))) (q (q (q (w 0x27640318b4301b5 0x1c3c15e821b05d6 0xa6413f890108de 0x1dfc05887470522) (w 0x82e0e6820b052e 0x73410580010ec9 0x40e68b4a8003 0x82e1ec86628003)) (q (w 0x12c20efc15303bd 0x187c34382590b46 0x17d210dc65f0cae 0x1a4c378881303ea) (w 0x86c1fa8433090a 0x1fb40a983d90912 0x22f4350421b88ba 0x150c17481e10416))) (q (q (w 0x199c12c82570542 0x1fe4389881309f2 0x11bc42980b10436 0x1ee4405815308ba) (w 0x202c3e581cd0e8e 0x7340008b4b039a 0x86e1e78aae8417 0x1ee414b81df0efd)) (q (w 0x734000820b1016 0x1f8a000c1cd120e 0xba20efc7eb0e26 0x2bc40004135826a) (w 0x82e21985728003 0xac2106c3350419 0xc3447742258652 0x12061de85368563))))))) (q (q (q (q (q (q (w 0x4293caf10f2d 0x14145744001839a 0x14de284852e839b 0x15242a58acd1331) (w 0x5122fac5a709ca 0x250c0004663800e 0x20ba3a4c77f0d37 0x11743ac47cb9326)) (q (w 0x20be1df808a9023 0x11ea410c8211535 0x177457c48bd8776 0x23c627c88f091df) (w 0x1cda480c2650af9 0xb04480490786f2 0x174423f49018002 0x16a42bb45d194c6))) (q (q (w 0x1e1234dc69b1202 0x17ec3b04901870e 0x240648085968ec3 0xe3239fc4fb0e7d) (w 0x15845334035806a 0xf362d683cc871b 0x2a7215ac1230569 0x16b410d490d8b66)) (q (w 0xbd617a88da8437 0x221216bc2f305ad 0x9744ee488584ba 0x24664448af691b7) (w 0xc92178c2f111d1 0x132445442f385e6 0x1cfe265873e864b 0xd52454c2b314c9)))) (q (q (q (w 0x4ac04243558b5a 0x181e3038928810b 0x2a1246dc29711b5 0x16a448848e98abe) (w 0x139411f89989253 0x209c21c82f2926f 0xe6418185db08ca 0xaac4b68b3301aa)) (q (w 0x1f9c25487e30873 0x24ee000845d1252 0x29ec2c3830d0035 0x139449b81cd14fa) (w 0x12342af85a7150a 0x24f60f989488037 0x24a449d801b0fd6 0x6e000845d0556))) (q (q (w 0x10e63fe84390fe1 0x24ee0a9896904b1 0x10e600082ab0872 0x1f9c0a9866704b1) (w 0x422e82ab0fca 0x24f440049478922 0x152c49b893b0556 0x16a42ba857d0a92)) (q (w 0xc00d8439128e 0x6e34d80010556 0x13a449b831d0c45 0x15d42a4854b12da) (w 0x11743ac89c7079e 0x10e638a83ed0b4e 0x3542ed8827166d 0x1d64494875d09f2))))) (q (q (q (q (w 0x10e43b182ab08ba 0x6e34d801b0002 0xd7221cc9070a49 0x1de408b435d877a) (w 0x13a600d80011286 0x117411887e7022d 0x6c2748261159e 0x1a1c2fc80848037)) (q (w 0x13a600d8748822f 0xb5a34dc05914bd 0x2c5a27fc4ff09f2 0x1d2600d80011016) (w 0x74c43088090f05 0x139406a852f0bba 0xf642d683cf0436 0x11743f684e90e8e))) (q (q (w 0x13a600d87490ff2 0x204c155893d0ec9 0x22d400d800109d2 0x600d80011016) (w 0x6e1e383bb0019 0x13a6207815105ad 0x176a3a4c0e504f9 0x73c0b045d78bae)) (q (w 0x20e7c2250902 0x73c00640018162 0x14240d04783800e 0x21742a1890e916b) (w 0xcc40af897e90bb 0x19d60318674926f 0x20ba49dc3150691 0x65c418482f80fe)))) (q (q (q (w 0x251e2d38910927b 0x258e0f781e70c09 0x11fa4b6c8091231 0x2bc40004983888a) (w 0xf7e1bb83de9373 0x274e4048a110341 0x4c00b800d05fd 0x28362a8859a93bb)) (q (w 0x9c2508c46b05ad 0x9c609588af103e 0x1e12509c5a90ae9 0x161c2cb4a2f8b0e) (w 0x19fc01b8a6a949b 0x19fe246831111aa 0x2966223844f11f5 0x173452fc0370811))) (q (q (w 0x214c23f4a658632 0x299e3cb87ed0b62 0x177433f82710ff1 0x11142268a4894f7) (w 0x2afe24688d4951b 0x74617381d105d9 0xb9e223844f0e49 0x244a176c06d0e99)) (q (w 0x27e2561c2630b56 0x27e616780db03c2 0x180a565c1ef00b5 0xb3a566c2830516) (w 0x283a565c2c91596 0x27242b584f701e2 0x3c641380f51076 0x174207ac3d10699)))))) (q (q (q (q (q (w 0xf9406045d18b62 0xc442258a8f0812 0x2ba6494879695cb 0x231a57bcb0112fd) (w 0x2c0606a85db104e 0xd5c5808ae90b7d 0x244e131891295d3 0xa844298b230269)) (q (w 0x22bc413883908de 0x88406a85dd0bb6 0x112c3a384750582 0x26e42d889130f9e) (w 0xd5c5748ac303aa 0x157c5098576826b 0x4d4561c77f1227 0x2b1c3fc413586ae))) (q (q (w 0x88430b88af0cfe 0x19fe3b289b90f9e 0x99442d8b010f2d 0x35a574c13506ae) (w 0xa444ec806314f6 0xae442981d105d6 0xb0433f88390542 0x112c2d884750eca)) (q (w 0x7543a389b90f9e 0x2ba409a835704ce 0x4d62d5891081af 0xd5c5618ae901ae) (w 0x7460fb86c281af 0xbe2133c12b0ea5 0xc5c1b98013002e 0x10c16b42eb8632)))) (q (q (q (w 0xb5e05780d68087 0xaac2b580f10d61 0x2bc3bf8769062f 0x11ac10b40d781ae) (w 0x283c30f840d04b2 0x19fe00186bd0d62 0x11bc37c81090ba1 0x35e06b82d70aee)) (q (w 0xf941f1837305f5 0xca419883130616 0x15de1a5834d0806 0x13044ce811f05f9) (w 0xbc19f855707ca 0x157c2bb84030812 0xb5c48980d6805f 0x103c22d804281af))) (q (q (w 0x111c22786a88087 0x168c192852085af 0xadc0a688f2867f 0x7cc0fb86d688b7) (w 0x15dc4d487628aef 0x1d4e03d808a8ba3 0xe0e1c183a10025 0x165c3f184d904cd)) (q (w 0x28c452426794da 0x1b5613886d51227 0x139418887af15f9 0x27661f184009353) (w 0x2e40424a7b888e 0x22bc2fc868d158e 0x2c3a561c6170c36 0x28e2574c22102a6))))) (q (q (q (q (w 0x88455c4a398256 0x244e48989049573 0x2c2e109825d05c9 0x91a551caa30ad9) (w 0x1292587c25d026e 0x155458749ff93fe 0x97458584cd057a 0x1572266c2970426)) (q (w 0x484091837307c6 0xbf40608406961f 0xdcc00b800d0026 0x2ae258bc4ed05d6) (w 0x8c5634ab984fe 0x2a6c34285fb0baa 0x54c110812b09aa 0x2af43068ac68047))) (q (q (w 0x266226ac221015e 0x161c175460d8aa2 0xd4a56dca6d15b6 0x151448782570a82) (w 0x28e43f2435390ba 0x1dcc3f687590fc6 0x1b542a9826690bb 0x1acc40f86bd0baa)) (q (w 0x101c180890484cf 0x166c2cf855309b2 0x9c4051826704fe 0x2372133c6b3103e) (w 0x21743a0837f08ca 0x239c14687a30fca 0x4ac2b686bd0baa 0x1dcc3f687590fc6)))) (q (q (q (w 0x1d062a984008dab 0x1fb442ecad90ee5 0x101c0518572920b 0x129458f84068ae7) (w 0x145414b81de921f 0x1b920efc4910e62 0x7840f88535078a 0xa5c45285ec878b)) (q (w 0x1c0a2f6c89f0aa6 0x113c52348a588de 0x2c6e56d8a39888e 0x2c1410480a10341) (w 0x28627285510b12 0x9741f84adb95b6 0x54c1a943f1852e 0x1fdc0578270964f))) (q (q (w 0x2cde4a585ec9667 0x179440f8b330efa 0x1fdc2b686bd0d66 0x2502599c44b0ec6) (w 0x25062b686bd0bca 0x131259ec553151d 0x57e285815f066e 0x227c09e8555048d)) (q (w 0x30219bc29704ba 0xf1c23d4b41812a 0x2b442a8823e9687 0x1394536872b1126) (w 0x1cae58186b6847f 0xbac58b884513e5 0xdcc17e48458896 0xa6e14d89d295a3))))))))) (q (q (q (q (q (q (q (q (w 0x352581c23101ad 0x2b341514b17815a 0x2d2e21f84788547 0x78e15381e30599) (w 0xe5436a42a38546 0x8c413380d71472 0x159c3ac85150aca 0x2d1236ac45d0fc6)) (q (w 0x28e410a83d3020a 0x16403185ed0dca 0x1c0c06a80d90146 0x1d6436a877308de) (w 0x1acc40f86bd0bca 0x11743c587e30ace 0x25d42c38a46842b 0x784283859b0902))) (q (q (w 0x1ad416687e504fe 0x1af431782ab07aa 0x1cc413387730536 0x8543f1856b0eb2) (w 0x784240426788ba 0xaac1ea82cd0fca 0xd5a14dc6bd0c5e 0x12064d583d58e8a)) (q (w 0x1d64133829b1471 0x85622e82150ad6 0x15ca133c311121d 0x154c35e85d50622) (w 0xa214dc56f14da 0x101a0dec08f037a 0x2412122c9c1048a 0x117410a856503be)))) (q (q (q (w 0x81610281a083bf 0xb3a14dc29b0429 0x15bc35e862f078a 0x91417585738a12) (w 0x161c14d87731012 0x8542728a6d0aa6 0x77c3c587590e62 0x2022122c27f08ba)) (q (w 0x91451c885d0ae6 0x1cc410a84e504fe 0x11740ef878b0eb2 0xf141d08538848b) (w 0x139414486c303c2 0x18bc1e288808537 0x15bc0d086bd0a12 0xa6c3b989ff0282))) (q (q (w 0x224c2a885551472 0x1e2c1228999066a 0x1174398875903be 0xa20efc21509ca) (w 0xa443ff888b0102 0x244c13842158532 0x11bc3864245903e 0xa6e21684f084e3)) (q (w 0x166a1e2c0a30229 0x222438c442d8e82 0x17b60a98aa28ae7 0x99a36ac1f30d85) (w 0x13642cb85510aa6 0x27c1e24267931e 0x12c42a18101046e 0x1f408288e702ce))))) (q (q (q (q (w 0x1b942378703057a 0x1f9427c826703ea 0x1a8c343829101ae 0x1ac403987e30d72) (w 0x1dcc2b486bd0baa 0xa6439887ff052e 0x1d640ef87eb04fe 0x5542e4409f88ba)) (q (w 0x1dec0b780ab0172 0xde41af8737024e 0x13e44c784650a4a 0x1a8c35e85d50bf6) (w 0x6f2055c5690d72 0x2043818105077e 0x7840fa86e508de 0xe5406b87e50156))) (q (q (w 0x1cc04f844f1472 0x1dcc2b486bd0baa 0x1f9c3d182970ffe 0x11743f587590e62) (w 0x1d62039c27f03be 0x9fc039878b0daa 0x1ce22e81df0fd6 0x1dca040c32b0691)) (q (w 0x13642a98245166e 0x1cc3ac859f0b36 0x1acc40f86bd0bca 0x27e22e87e30ad2) (w 0x2ae082896101b1 0x9645568545042d 0xa6c1508a0b04aa 0x1e8c23787030156)))) (q (q (q (w 0x187c358878b0eb2 0x2e62b486bd0bca 0x15442a483290989 0x49c0a58aea824f) (w 0x1374503412789ee 0x119429085a509b6 0x1e8c47587e5024e 0x187c3f587590fce)) (q (w 0x1ac441d86870d7a 0x1f8c2b486b90d46 0x1662093c57f072a 0x1d6407b81270172) (w 0x1f8c2b486bd0bf6 0x13dc4d740b9872a 0xa8450789c9063a 0x7840fa82e90dca))) (q (q (w 0x11bc38180ab0172 0x20ec04f844f1472 0x15a435e86b10bca 0x1cc0ef87eb0eb2) (w 0x1f9204fc45d0f16 0x1d6411880d715d2 0x23c435c40b988ba 0x1abc0af856f0fca)) (q (w 0x2f405f89d3148e 0x13bc27685490b0e 0x166c506849d09b2 0x17b2093c7310b3e) (w 0x168c078415589f2 0x1a8c35884d90a42 0x5543f2856f0d72 0xba410086e482bf)))))) (q (q (q (q (q (w 0x5d415e81a100c6 0x16244ff81250282 0x12340af85990aaa 0x1c0c05581550fca) (w 0x17ec2f2873108de 0x1dcc093856f0d7a 0x27fc2cf41278f16 0x9542778141043e)) (q (w 0x123417482a1057a 0x55438187e50156 0x179430f873108de 0x49c0f0856f0d7a) (w 0x1d6404f80b90ee6 0x1e2c03981df0fd6 0x119419f407388ba 0x1fac4e88072813f))) (q (q (w 0x1ce22e875903be 0x27ba05cc3af1695 0xc7c428412780c2 0x1474403415f89f6) (w 0xa2c0f482ce842f 0x9162ab84a483d3 0x2b2c56682a70f59 0x16bc15442678c42)) (q (w 0xa6e5668aca8533 0x1722153c3bf0855 0x2d12053c0b3014e 0x16bc26642a9877e) (w 0x150420684ae867f 0x7c010849a878b 0x47409188d4803f 0x2afc09e80d68857)))) (q (q (q (w 0x1d643df8772893b 0x112c56b44fb8fca 0x117438581df0a3b 0x15562d6851c83bf) (w 0x11742b486bd09f6 0x1f94321875889f7 0x1174039870b08ba 0x9a457189d68b93)) (q (w 0x77c27d82c10896 0x77e2e485ad0aca 0x77c2728b3d14d1 0x3520efc5c90896) (w 0xb3c15289870e8a 0x1af42f2862f0d6a 0x17bc3a742a58ade 0x12d627084b489f7))) (q (q (w 0xe5c39b81ad059d 0x11944c7884706f2 0x1af435c862f0d46 0x172627c81f30ade) (w 0x11fa2f6c7451599 0x16c4225846f09f6 0x17be22e87590e9e 0x16c3278837076d)) (q (w 0x137426d86210bfe 0x11f21dbc5210a4a 0x15dc36ac3d1020e 0x11bc23286f7076e) (w 0x1d443ad815f09f2 0x1d6422587630ebe 0x1a8c358868708ba 0x77c2f7856f0d72))))) (q (q (q (q (w 0x15dc4a5848e8aef 0x112c2b786bd0bca 0x1ac22bbc45d0eb2 0x5d22f7c56f118a) (w 0x17fc0d5864f147e 0x14941bc83970e6e 0x1a8c35e85fb131e 0x15bc27c84650d72)) (q (w 0x11740aa87ea82eb 0x1e52327c57703be 0x23ac2bb47419666 0x1d042b786b10d0e) (w 0x12123d6c1df0c9e 0x5d438289b50212 0x1e9c3f9878d08de 0x15dc22e87410f5a))) (q (q (w 0x5d60ef864f0896 0x16c43ca85ef0f19 0x193c2bb81df02ea 0xd34025834282eb) (w 0x78c2408acc890b 0x85c35e862f054a 0x26ac3da86b90d46 0x15bc35886870fee)) (q (w 0xa960ef857702ea 0x263427c8465076d 0x1ac4343845d02be 0x15bc35c86a3042e) (w 0x5d415281f303be 0x1e9c2e4415f8aee 0x15dc0ba82a502be 0x5d645e8a0082bf)))) (q (q (q (w 0x57c10bc64d091d 0x1e720afc64f0896 0x77c152c5b10c9a 0x77e22e815f0fca) (w 0xede2ad82690e75 0x1ddc4a5844b0d6e 0x17940ef878f118e 0x15942b486bd0c3e)) (q (w 0x85c22e815f0fca 0x11740af87e50896 0x1cc419f88a482bf 0x11740af878b10ba) (w 0x1174385851c83bf 0x168412841df83be 0x103410bc83b1392 0x1a1c27c8a271346))) (q (q (w 0x94624485670d62 0x77c22e87e30fd6 0x1e32152c1df054a 0x77c152879504a2) (w 0x9460f7898e83bf 0x187c15584d3141d 0x15bc358883b0d7a 0xa6a0efc1df054b)) (q (w 0x25da14dc0d50e8a 0x2b6c59844818642 0x16b428a82b50896 0xcde2d8833689a7) (w 0x2c6a28ec727151d 0x1c2c10982990ba6 0xdc214cc78b09ca 0x13e44bb84ab081a))))))) (q (q (q (q (q (q (w 0x1acc41c822104ae 0x15b435886bd0c3e 0xa6622e82990fd6 0xa5c12e899f11a9) (w 0x1e2c14c8773027a 0x147214cc2a508ba 0x5d21b8cae5027e 0x16c408482331306)) (q (w 0x134c225879504e2 0x12ac1e2821684e3 0x95c13884f912ee 0x1a1c35e861f0442) (w 0x9c614c856d0d62 0x1ac450785a312ed 0x4f428e440d8ade 0xcdc1b8451d8ed2))) (q (q (w 0xa6422582710a3a 0x22ca0afc15f03be 0x62e0c581e70872 0x103a0afc2a502bd) (w 0x1adc01f83d71422 0x28c00e80a50dbe 0x179433080d501b2 0x1ce42b386bd0d62)) (q (w 0x57e22e815f0fca 0x13c402e837505e5 0x6ec092846b08ca 0xf5c2ce824d081e) (w 0x193420185530ab6 0x17ec14b87e70952 0x159c35886610d7a 0x57c06b80730b5e)))) (q (q (q (w 0xd9a02ec45d0eb2 0xefc04741df83ea 0xb7c0ef86e500fe 0x93412481251386) (w 0xe94080408f8eb2 0x3ac0a582a1098a 0x8b4115825704aa 0x3ae2a7821f0ab2)) (q (w 0xca4075864d011d 0x17405584471472 0x17942fd846f0e06 0x159c14b86bd0c3e) (w 0x1d642d787eb01ae 0x11743c5815f00e6 0x66c0ad874c80bb 0x364051805912da))) (q (q (w 0x97435e85e501aa 0x1e2c02e80d70ace 0x17622e873102be 0x19fa047c0d702bd) (w 0x282c06a8aad015a 0x1af42f2861f0556 0x1762b4805d0157 0x2b62ab854d0231)) (q (w 0x154c2788585080d 0x294c38f859f0376 0x3ae22585b1052e 0xeda08cc55500b9) (w 0x3ae22586b701d6 0x3aa01ac1b30069 0x46402e85651296 0x23c2b786bd0bca))))) (q (q (q (q (w 0x47c3d28b0e81d7 0x155c056830b0dbe 0x1adc535854d0aa6 0x15bc35e85e51296) (w 0x17602e815f01d6 0x267452383310cb1 0x15341f283e305fa 0x2b44a58114815b)) (q (w 0x17942fd81df0dca 0x1fac2c7856f0d7a 0x47422e80730eb2 0x1394158849d024a) (w 0x50c2468311093e 0x1740af8abf011e 0x22b4198834280e7 0x2a3c53d80bd05fa))) (q (q (w 0x50c039844b1502 0x127c24e84ef011e 0x123455f8311023a 0x1e5a02ec15f00ba) (w 0x13c2039c5a70b5e 0x14144dd408f8b0a 0x3ae46b83f4815b 0x205208cc14d04d9)) (q (w 0x11f20afc7ef0b66 0x121c250426d8886 0x1a340b784b1024a 0x1c843fd42718bf2) (w 0x12ea14cc7ef0fa2 0x39a152c4bd129e 0x166c07c809904ea 0x240436087ba81cf)))) (q (q (q (w 0x240213ac3cf031a 0x11142c383cf151e 0x276c13a829c85e7 0x3942e1854b0b36) (w 0xd9456980e701c6 0xf3c23f81090b0e 0xbca073c44508f6 0xcde3e7827587c6)) (q (w 0xcdc4dc80e70fbd 0x148a073c44508f6 0xaac16683678d4e 0x1b8c3eb84f903ee) (w 0x15d42b087890fba 0x13641d48911079e 0x161c22283718b2e 0x13e41b382ca86eb))) (q (q (w 0x1f1c3e682ab03ee 0x153417987870dc2 0x448883cf0aea 0x165c13f84d906ea) (w 0xea42c380e70b36 0x11fc083810908f6 0x2a4c2cd4001888a 0x1b841e787cd03ee)) (q (w 0x161c4dc805d0f0e 0x7443ee40e7888a 0x4740a1836e83a3 0x104c19e85c31652) (w 0x74437142cb831a 0xf3c48082cb0f12 0x11ec083800101ce 0xa7407c80e304fe)))))) (q (q (q (q (q (w 0x6fc23f810901ca 0x161c222859b0b2e 0x1b8c1e781d081f3 0x9fc07c8ad30f12) (w 0x407385870b36 0x11ec23f81070212 0xb6c2be4001888a 0x39e1e883710b36)) (q (w 0x1dfc3d0885f1049 0x166c13f810d113e 0x161c1e880e70e1e 0x4222847b08fe) (w 0x1e22073caf11372 0x43207cc78700ba 0xf4419b857d05b6 0x7462c384450b36))) (q (q (w 0x43444f87ab0edd 0x9d4000847f03a2 0x9fc23d80e707a2 0x62c384450b36) (w 0x28f2073c7b30e01 0x1d5c37181d180c6 0x484091855c84eb 0xb2e2d88000853b)) (q (w 0xbce3b789b90ee1 0xcde02e89b90cd9 0x5400580110e5a 0x9d60588274867b) (w 0x135a1b8c3ef05f9 0x3450082f90ca2 0x29221bac013002e 0x29521dbc3591372)))) (q (q (q (w 0xa7a203c4a31652 0x236c47d429f8572 0x10e606681550212 0x280224ec5630821) (w 0x33421c8109153a 0x456c86bf0826 0x10e624e86ad0b62 0xda421c8a4f0e49)) (q (w 0x10e62d880010ca2 0x12a645689210695 0x16c400086510872 0x106408480cc8873) (w 0x1316008837314c6 0x194421c84a905f9 0x10e62d88001098a 0x10e4254c44d1685))) (q (q (w 0x5c00684398b62 0x332262c5b10002 0x148e21c851d800e 0x131419383bb0695) (w 0x36c01083fa8abb 0x218433d85e5016a 0xc4425345778ce2 0x56419083528b43)) (q (w 0xd4e08580908643 0x3822e1c55f1375 0x9da070c5890522 0x2aa40e342779186) (w 0x28522e4c8770ad6 0x2c5c06c82270082 0x17942e4825504b2 0x15ac35e861f1416))))) (q (q (q (q (w 0x153c2ad84108b93 0xbec17e84108ba7 0x193e57880f88bdf 0x138e302869909c5) (w 0x1f0a32cc3af13a9 0x246233fc9b900ba 0x1d5a34cc25d130a 0x48c26046a78062)) (q (w 0x1cb42b1832d023e 0x1dc402e82f28dc3 0x11ce33584728e17 0x1292335c2ab1391) (w 0x48c08e830d09da 0x47427284a48e83 0xa5c2b947458246 0x4744b545738e32))) (q (q (w 0x1e9625084f30246 0x1e923d3c5670f75 0x1e96091811d0326 0x194c22c84db13f9) (w 0x10ac06a8b170a3e 0x5641da85e50d46 0x2a8c00c86bd0d72 0x104c06689af0ade)) (q (w 0x280c356850f09f2 0x66428a8395064e 0xcdc355873d0e46 0x143e00880150016) (w 0x9fc52d87a90d7d 0x28c27885bd0b3a 0x161c525842f0f0a 0x2c442878373088e)))) (q (q (q (w 0x11d40cc81930a2a 0x2c3dd83370d56 0x12ba287c011002a 0x1ca22dec4b113c2) (w 0x2c3dd850f15e2 0x143e3a58011002a 0x6145a3806d0439 0x36a10ec71504c2)) (q (w 0x184434185e3003e 0x2cc098823b0c1e 0x28cc4fc87148d07 0xc0446086270bba) (w 0x1cd446a84a30e52 0x48c08f811d0d06 0x62c0ce46838166 0x21841ca86a30ce2))) (q (q (w 0xf9c1fb83730cb6 0x13e414e845907ae 0x158435685750b1a 0xc044dc86ab0dc2) (w 0x235425084a30e52 0x2c00a87350e82 0x1c8c091811d0022 0x62e287874b0e7a)) (q (w 0x1a142ea822105ed 0xbda00fc0b3003e 0x4c4457881f12e2 0x177400f80da8263) (w 0xa1c0c5801f8262 0x5433c86830502 0x4c605980110016 0x1aaa00fc0b3003d)))))))) (q (q (q (q (q (q (w 0x235439489b9138a 0x16ac00f87350317 0x4400580150262 0x143c3a58123023a) (w 0x1840f9808c803f 0x192c33c82ab02a6 0x2284356826104be 0x1ca44dc86ab0dc2)) (q (w 0x44005801511aa 0x143c3a58123023a 0x1c52098c01f0e32 0x1aac01885611092) (w 0x1174008800b002a 0x143c00f87190262 0x8c412f8572803f 0x48c08e84a08263))) (q (q (w 0x1840f986dc833b 0x5428781310cf2 0x4c410e80110016 0x47c08e81930a2a) (w 0x8763a5850f0332 0x2cc1108ab505ed 0x87435f819d0ca6 0x2c00a801f09b2)) (q (w 0x45c307401f8022 0xa3a059c2210c16 0x35c37041178442 0x4ac0598116833b) (w 0x8762d58856822f 0x4400580150315 0x1cd40c5c123023a 0x1ab410e864b022e)))) (q (q (q (w 0x4c42d586bf033a 0x45e008800b002a 0x4c600f850f0e96 0x7dc0c1806d0031) (w 0x44005801503c2 0x7cc38a811f023a 0x245405c89ec8033 0x96406c80411416)) (q (w 0x18b441385df0cee 0x1c8c16686250c52 0x7c15580190e7a 0x2c00a81310cf2) (w 0x16ac0c540198022 0x16dc42b401f8f4a 0x1840e481708083 0x1ab40a9874b022e))) (q (q (w 0x1afc09585b71222 0x1cc4020864b04be 0x54008800b0032 0x45c567874a822f) (w 0x5432980190e62 0x120a08bc0110016 0x7c08b41318212 0x157c57b401f8a2a)) (q (w 0x47c28a88ba822f 0x47e2af81990246 0x1e72091c38508fd 0x145400a800b0182) (w 0x1cc43a585a90316 0x23c21641998032 0x662047c44b152a 0x62c3ce808f0482))))) (q (q (q (q (w 0x16a456781930a2a 0x62e00c87310e96 0x1ca400f89430cf1 0x2c00886bf0316) (w 0x25941624199802a 0x7cc061824d04fe 0x98432582ab02a6 0x1d2c567818b0332)) (q (w 0x7c33c811f0d5a 0x440058121002a 0x7e00c8731023a 0x30c5868311011d) (w 0x48400a8193049a 0x1454571811d0016 0xcdc35580190e62 0x54008801f0f76))) (q (q (w 0x10e438e408f8016 0x1aac00c8731011e 0x2c00f87bb066e 0x932047c011002a) (w 0x1eec08e81210c9a 0x2c00a8011003e 0x23c2d8867915c6 0x7c3dd80190e62)) (q (w 0x1d2c00580150022 0x4760fb82ce811f 0x1d2a08fc2b904a9 0x2c00f87bb066e) (w 0x1d2a090c011002a 0x1aac00c87310872 0x4400a800b0242 0x1afc51b86788033)))) (q (q (q (w 0x2c00f87bb011e 0x6600c8011002a 0x1e9c00fc5610bde 0xb340f785c8811f) (w 0xaac04786bd0c5e 0x7c3dd82ef0c92 0x16f42a083f2803f 0x2bc4336408f86fe)) (q (w 0x2a405a80048243 0xbec17c8348800b 0x1af42f289550032 0x2a62b087bb0ade) (w 0x130425d81d90a21 0x62e31e85bc816b 0x187c44841938c8e 0x666358883b0d7a))) (q (q (w 0xbf417d80a90821 0x8c406040a98032 0x8762af80b4833b 0x7aa140c55f1455) (w 0xbe433e83b713e6 0xdbc054835905fa 0x2a600c836306d2 0x7ae31785e50535)) (q (w 0xd0c143c6d30fb5 0xa760328752851f 0x2b2162c3290c45 0x6ec38d40ad8666) (w 0x5220c8c1910362 0x54c4a841b18622 0x100456281b085ef 0xcde01d8a5e8363)))))) (q (q (q (q (q (w 0x6c4287c31111a5 0x2bf20a4c3370292 0x7cc0b741b18a1e 0x143e1d18412866f) (w 0x10422b9c6ef1455 0x1d222c6c5630666 0xf94373458b8b16 0xfd4180820a8c8f)) (q (w 0xcb426b420b87ee 0x2bf42ab84a289af 0x2f420146498622 0xaac1b6465b87ca) (w 0x1a0e4f486028cf3 0x194632883270019 0xe84029809b06e1 0x25fc05a850f093a))) (q (q (w 0xcb42b08a87091a 0xd841d082c48137 0x22e2162c4bb016a 0xdc627c8153153e) (w 0x152c43683110fb5 0x2a644fa450f8a9a 0x1b4e2b084d08d0b 0x99a36ec63d13d9)) (q (w 0x18bc33b89cf08c2 0x1de43b586910d1e 0x1db42d2468f88b2 0xaac25785430a76) (w 0x169430c88b88dcf 0xaac2a1853b0956 0x273c1ce81928c33 0x62e0c586008327)))) (q (q (q (w 0xb341a8846103de 0x19ec337862f1076 0xaac22c84fd0326 0x180430c86e68c03) (w 0x1dac3bb846d0d1e 0x27ec3be89b90ef2 0x18063c083ed05e6 0xcb404d8a550589)) (q (w 0x27ec2b087190c02 0x26e3c083ed05e6 0x187c0a9825b0d09 0x1da212dc9f50d22) (w 0xbcc2b0809b09a2 0xc9204dc78107da 0x268c1a88521029e 0x11c4343883b0d46))) (q (q (w 0xb34312862b08d2 0x1dca0a7c1f3055e 0xbcc2b0809b1426 0x2b1204dc78107da) (w 0x2b1435f42f385ae 0x22dc51480c905ae 0x18061f0856112ba 0x180430cc4630df1)) (q (w 0x1e042b08a130ee6 0x1e12300c09b0ede 0x15345128a8f15ae 0x16a422585750a92) (w 0x26c3b787810d0b 0x180422e87708137 0x17ba04dc09b0ee6 0x17be4ab80cb0192))))) (q (q (q (q (w 0x9be30f868b04dd 0x2c72300c1070905 0x12ac10b468b8572 0x12ae45e86a8842f) (w 0x13744c781a31535 0xcb451387768347 0x89c08c468f863a 0x278c0a885d68233)) (q (w 0x7d416846e78a8a 0x1bbe2da857485a3 0x9bc365471b8ac2 0x1dfa137c5a50d9e) (w 0x1b742de46cb8136 0x1c8e1e48a728e3b 0x80e10187ff0419 0x29f2056c5630159))) (q (q (w 0xea422b420d89ce 0x2bc43b747358866 0x1d063b9844b0e7b 0x1b2e36587810e6a) (w 0x1f6a39ac56113e1 0x1d2657e83110aae 0x13e4343883b010d 0x26c1ab877e810f)) (q (w 0x1ffc38947538162 0x1e4c00047718b5e 0x220c3bf479d8ee6 0x32435f47a58136) (w 0x80e2d782028d7f 0x1c2c217808905ad 0x1e923d3c09b0efe 0x1c64101876903c2)))) (q (q (q (w 0x1eae29e84c68f4b 0xddc3d6c02505e1 0x13dc3d583f307ea 0x1de41d484770a66) (w 0x1acc43088ed08c2 0x19dc22c86b11076 0x26c3bf856f0d76 0x86c3b984e50922)) (q (w 0x1e9e3d3876f0f4a 0xd7435486cb1499 0x16bc3b887230a72 0x13943d287a70ed2) (w 0x2c843b9435d8e32 0x161c2cb85b10e47 0xea43b4809b0efe 0x11b447a45978d96))) (q (w 0x10ec21a86b90d46 0x19043b984570ace 0x1aa41ca83a10776 0xd743be84910ed6) (w 0x1b2c217876f0752 0x10d604d877f0e16 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,140754468741339),(1,67),(2,1824004582758588422),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1335409),(13,123709689569413),(15,7932757550916841644097),(17,486445391383273513),(20,62871669684270893737582734),(23,9187519001181854236820),(24,1026920227353051177),(26,13221896333),(28,7342691439533838475398),(32,136904298733737),(33,846781818058660489623374995460),(42,1108003719927283858),(45,1819512527936544812),(46,139102516093015),(47,991251),(56,139104932602040),(57,1157564208629350464),(64,113812607926407),(65,125908377272518),(66,886454532439467931273647169540),(67,1860048775423770686),(68,1085493418707820751),(70,2398355979150169522184),(71,487340848232942649150267219665915321368653),(77,16711581748),(78,9445872500153832145056),(79,61146779968481527742545812239069610030),(80,633901773933556344464017268898),(83,1842008535035191302),(84,80273342496881),(85,207266062721089),(86,1085494519158989007),(89,11400551763843016368132),(90,9076879075184429613254),(92,193521630584909),(98,14228553877),(99,130857387475110),(107,139103724535895),(112,76471679389624492671361171),(115,7895918098815038005308),(117,102770058275970783923052564),(118,210014908588079),(119,10478165009568131923988),(120,1860113647817908286),(121,959367887847751827),(122,123708212650120),(123,1333121018260430853),(124,9335016377178527531072),(137,9335169517714511872120),(138,1031445275242807444),(139,75264487748623469882228902),(140,262463237486290336104581316612),(141,10000343161),(142,1441214007528095761),(143,20804157471),(144,954843394345042041),(145,1153045213692403872),(147,18790817797),(152,1153045213625196703),(153,1122425),(154,139104932913345),(162,810742502202318980),(163,1026915284316102788),(164,990909028090839205),(167,279807698139019523464284676127),(170,66528037625897),(175,1157563659410341984),(176,95668787273862),(177,126455515504774),(181,76473450290566916352499857),(182,9150553417502010835041),(186,77380107905922524834791536),(197,59485184138905808780496886024922054700),(198,14429708423),(199,1769972931565568044),(200,1153054011194450085),(201,3992312526887182991684210175118661637898936386),(202,9298167939327208341652),(203,1612356293946564646),(204,25300942910),(206,81923415244853),(207,1441214007528095785),(208,102266259734690),(209,13578406981846893895725),(211,35738289143858),(215,108864805150729),(216,8449568151446926557316),(219,851279296895164548),(222,62871669742819887916654734),(224,131957302001805),(227,20804149295),(228,1337625720956297257),(229,1657386790648406055),(230,1108018014988288207),(231,9445818460256972636294),(232,66523205107729),(234,136354475212887),(238,131401304367238),(239,1333127614860394513),(241,175926222905385),(242,13577312605486631493677),(244,175926222889001),(245,130870389414862115268050950),(253,277330607695589446404865884176),(257,9335137994714264248482),(258,8892168410377017901201),(260,1085469776657326242),(261,56498437436918622877469716436381769748),(262,1085494519158907076),(266,5131964675349653641390788703420561),(267,124826055482728889362997287),(268,1112492474403037348),(269,1139543212245655728),(270,9187559539626686922950),(273,1657386792661942317),(274,132506654990502),(281,1153060608197492941),(282,544997681681383465),(287,77380587629366377950445736),(290,1062975420302393508),(296,13577312604388663500845),(297,170428396429350),(301,495452590638088233),(307,792315781208162599688567537729),(309,3547285),(310,1013430326977495200),(311,549499634591449126),(312,1052320368465034735131619041318),(313,126035017979635242799349786),(314,7895963147458044411989),(315,9445746380669547929746),(316,136903627808918),(317,16846086279),(320,9187519004479382159494),(323,9298240002969432629444),(327,9298240002969432539332),(330,66526292623430),(332,9298244455433312665684),(333,792366254119457978484775043078),(334,7674566198024459092103),(335,8120483871),(337,1819630178432196649),(338,9076870067985174610088),(339,127007485730952),(340,7637744768021773295752),(342,16913465429),(344,139103590695117),(346,139103590178928),(350,869299742987010207),(351,7084333438611232047246),(354,74357793383911948245696710),(357,139103322202305),(360,1333127614860410897),(361,633895122885977396866228543648),(363,9335047913926496256052),(364,616566079173800146065191190732),(371,9335169515514951745656),(373,1031444175731146949),(374,7121280983148990349457),(375,80273342496835),(376,32040223973969267557703684),(377,76472417349469879095304244),(378,32039670540121858879045636),(379,170431214952489),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(386,3800484189479333339156),(387,25636487227),(388,1459221259950268420),(391,135254360342663),(395,127001713893441),(397,1026937276964839556),(400,6912925703),(401,1468220762757849094),(402,279807395833728110513388732462),(410,9445872508951535780027),(411,10920981434130827100196),(413,1035945575865442438),(414,139102583545977),(415,76473450290563068531589279),(424,210014103388219),(425,68009752068149049088393352),(426,5132046384833039917103665514881186),(427,991252),(428,981902380337037398),(429,519970234150792705786515481399957096087596),(430,1139543212245286964),(431,15053020595190753755202),(433,923326993851793540),(435,11843318662559812943920),(436,932334193106534532),(438,35738289143861),(439,986377388634980484),(440,13209264934789843525673),(441,119860593524899),(442,68010121102126211715580016),(445,8120868872),(446,564564738657337358550276563076),(449,1076480171736342663),(454,1139547610023649464),(456,138554573168781),(461,2550390792),(462,196819494387791),(472,127008023117960),(475,9335034403677772824780),(476,130305886814344),(481,1153045213557817489),(482,1612349146651091027),(486,1139543211977056432),(490,222659225337862),(495,3689713644246086500356),(503,13960265861),(504,9335165016312028504233),(515,1031442525456990372),(518,66527366406214),(521,14430027926),(523,1108003719927357575),(524,14430101654),(527,9194422310),(528,186923084324884),(530,121504155836496),(532,1121527164602957921),(533,15369674915),(534,9445872497405590012092),(535,125908847091925),(538,76473007681310685698359348),(539,108312969494662),(540,9335065929423644672132),(553,138553499295956),(555,66526963794000),(557,170427859460137),(559,138549069094999),(563,9187307303954639675477),(566,1080990366486618164),(569,262472305868972655100534734878),(576,1860047126156468231),(578,13960249479),(581,125359158239381),(583,125908847075476),(588,1153058410314866869),(590,127008023134406),(596,140754468741325),(597,77379554481081214960042036),(602,544996034964144169),(603,1121523316177952936),(604,136904701288617),(607,1116968032187777040),(609,9150242661430939549736),(610,9335065929424517562561),(611,210014909087809),(614,633901773564405263816883191967),(616,139104933036225),(617,9335137994716412027049),(618,6778429481),(619,1085494518890553540),(624,2941049),(625,32947139744644019507281964),(628,6936836650514047696515625818144772),(632,1080994217999302828),(633,1135039063399170220),(634,1135037413527748780),(637,8301791526421677801502),(638,1612350795918622767),(639,4169464099250867585028),(641,210560839303228),(646,131957436235982),(647,9298271534214339633365),(648,131957436039342),(649,131407076245678),(651,9150553421901131186296),(652,1819512526996881452),(653,42540427871878387091561147708734701727),(654,86871553228933),(657,76472860093838497959567506),(659,136352327442496),(664,210014103412795),(667,9445818463005819134127),(675,9445872508950126370961),(682,139104395993301),(686,9335065929424383254664),(696,1117009263874285661),(697,9076838540037124849815),(699,194069977014277),(700,1139547611432755384),(706,1153060606586691772),(709,8080529691580627828895),(710,127008023134415),(715,626468994582374937788919840820),(720,129757741752484),(734,108210888628097960200814670),(735,123158187925568),(736,186923486978116),(737,1121527164602982598),(738,9335083926778918805640),(739,9335174030108284944436),(740,4464589483686459064364),(741,7748447747163028619411),(742,1031448573777313925),(743,2629753),(744,1080956279209861169),(745,14430027955),(746,3547445),(747,18858000422),(748,9224493560170953719986),(751,3449113),(753,3514649),(754,3547417),(755,9298118379386046660742),(756,3318043),(757,3416349),(758,32038969482772916761436166),(759,9076838533987394904196),(760,9445602257235134111805),(762,76473745681695617137934504),(763,2892073),(764,3481897),(765,3547433),(766,277330608654923736974124138512),(767,14499618272979467206722),(768,1153045213624918161),(769,1819512527466643500),(770,1842030525603495980),(771,59152937974807478921969944492704645156),(774,9445872508951536099516),(777,1157562007659872340),(778,117659019255848),(780,98966650495028),(783,3547447),(784,14942340130748496445506),(785,1026937277233332422),(791,3547457),(792,35738289143828),(793,30528992813381748808515604),(794,9150553443342144798840),(795,3252549),(796,3099395315889445421062),(798,3252551),(799,3318087),(800,130857387729111),(801,66527366225961),(802,3539065),(803,117111143178387),(804,125908376912020),(805,756685010740740136),(806,1220729),(807,1139528366354800704),(808,981902929958592674),(809,1026900988382969956),(810,1117025213370474616),(812,13577312605488041173069),(813,120960574726291),(814,633901773380099976308758978748),(816,3383639),(817,810742502202318983),(819,93997893635188841955999764),(821,210014841978945),(822,954843394345042004),(825,463906499908206633),(826,292768063861104657),(827,3514721),(828,4362567733),(830,138548264091780),(831,1139533859148005463),(832,1860096054423994406),(833,32040113230447832239292460),(834,139104932864213),(835,3383655),(836,138553499295951),(837,170431214854175),(838,3481959),(839,108206793851776295720755252),(841,1153054010859290784),(842,1080944183911415920),(843,125908376780947),(844,7121258459653295325332),(845,13959225353),(848,34156213174254881468710950),(849,3481969),(850,508963389520224297),(851,8412679167448890220630),(852,981897982156111924),(853,963850593599782998),(854,1035908187637710950),(855,1008886589873487968),(858,66524816064572),(859,1139534415078768788),(863,64986404348308216452513844),(864,125909249466501),(865,66524816048176),(866,3375124),(867,9445872508952140095696),(869,121510062096436),(873,139104932782273),(874,123709823377553),(878,1472735358776606786),(879,9335065928322052685958),(880,15503482966),(883,5570371591),(885,135254359924883),(886,1139543212245418148),(887,136905708413121),(890,125908511531156),(894,127008962543780),(901,1139528365549494324),(905,77380587593330981445533858),(907,2941237),(909,136905372655809),(910,59485184138905808780546430020212064322),(911,9335178524913699397813),(912,1085493419378909320),(913,8264952059480964202548),(914,1117012568181407864),(915,125908377297060),(917,9445872513349314060436),(919,1837528577592639554),(921,131957436063921),(922,136903627808966),(923,32946918338680239438708780),(925,66498779220541854063067284),(926,116560313131060),(927,279808000370424893023302664236),(928,9335047895778849456180),(930,1139543212245418147),(932,9298240002968560173204),(934,7121280983148990349448),(937,12080291892),(944,1950133958419488806),(950,25703202866),(957,1387137825308483604),(961,77380144826431169566670981),(962,77380587633869427754893516),(969,9482765963555997745204),(974,9335038888578990735412),(976,20804182047),(980,66524480446484),(982,32040223973969267557703701),(983,129757741736132),(984,72241841050086833722220694),(985,66524816048159),(987,132506252263560),(989,1116972980930379896),(991,238051180060713),(997,633901772974235567991572135976),(1005,9298240002969432588484),(1012,77380550699847784177729740),(1018,77378373745326614956466321),(1023,1139516821281816738),(1028,1139514621721690274),(1030,138553096519884),(1032,123156577312808),(1036,175926223011871),(1037,169330495365156),(1038,2892057),(1039,3416421),(1040,34156213174254881670037540),(1041,1387155418836803634),(1042,169330495422517),(1043,3383607),(1044,131957436063918),(1045,4161183764),(1046,5704761397),(1047,7637672709877039988872),(1048,1720442135448969278),(1049,47834259308564),(1050,20804755518),(1051,544997681681383441),(1052,20804255797),(1053,3383679),(1054,6936791021115222950025),(1055,18791178248),(1056,117112082432133),(1057,117112082702469),(1058,633901773121827541579848073396),(1061,1157564209166024768),(1062,141303955062848),(1063,1153060609405583580),(1065,9150310206077084893214),(1066,7859209291242790887558),(1067,140754200043689),(1068,1441187618913329169),(1069,16711999672),(1071,2548021),(1072,3416405),(1073,1139543212245663940),(1074,1108012517094514854),(1075,2398355985748044693524),(1076,127008023134358),(1077,846777897163571333),(1078,123709354033357),(1079,8449626707038980866180),(1080,216195324652453896),(1081,14429634695),(1082,3137857),(1084,549499632041312304),(1085,2629943),(1086,1112492474403037332),(1087,216195324518236177),(1088,21475369008),(1089,8120705072),(1090,76472859994752709825937568),(1091,66498779337645340180627590),(1094,6510256196),(1095,463926290513526825),(1097,9445872508951536042172),(1098,1153060608666992819),(1099,262470492037476332793191841836),(1100,959370087072440467),(1101,13154000905),(1102,968383332164452484),(1103,9445872513898734166197),(1104,16711868600),(1105,1153054010859290831),(1107,477902286077402023408285507729),(1108,60479716868155),(1109,13758939272),(1110,123709689569415),(1111,3416373),(1112,1121523315976626344),(1113,1657386792527601711),(1114,8892407117650882560162),(1115,1108003719927292039),(1116,170428664791078),(1118,140752589652175),(1119,1139531666702352538),(1124,9482747967847440818229),(1125,1139536614974202029),(1126,1157562007794753622),(1127,35738154844198),(1128,16912728161),(1129,8449559153044570308740),(1130,125909249728676),(1132,175926222913567),(1134,33853944744784538091667500),(1135,138553566380241),(1136,76171182140342292813521032),(1137,1153054010858930287),(1138,3449129),(1139,169328817643556),(1140,1139547611097522360),(1141,1612350795918647337),(1143,228701170204689),(1145,170428463489062),(1146,7464206541841843005539712053641282),(1147,136351857418281),(1148,170979897262150),(1149,981897982156013608),(1150,14943123743887035875332),(1151,35737349439519),(1153,1387199404939059250),(1155,32946918338681888840368172),(1156,292768063391170577),(1157,175929444278313),(1158,136905372737696),(1160,17181909223),(1162,1787965337157812228),(1163,1531274456545517588),(1165,18790817809),(1166,117658348167254),(1167,186923151433796),(1168,14429528199),(1169,18791604244),(1170,229254349103186),(1171,3800484180132679155720),(1172,139104932913377),(1173,5704687647),(1174,15503941847),(1175,20804059167),(1176,1531277205324840980),(1177,2293845),(1178,16913186913),(1179,1121523316177625223),(1180,26391030841352),(1181,125907370049669),(1182,115465624150921100168511526),(1183,50583239802900),(1184,8120606728),(1185,5704785973),(1186,1139540462862303419),(1187,139104932995303),(1188,35738289045524),(1190,170428664692767),(1192,20804182054),(1193,1603338098971279396),(1194,2293897),(1195,1040449722295435396),(1196,9335174030111373131952),(1197,76171182104325591295041700),(1198,135254360367254),(1199,132506252247176),(1201,15089945617330784911409),(1203,35738289045542),(1204,2547732),(1206,76471347307691621823561876),(1207,118211795779732),(1208,1603340847750209572),(1209,20805214270),(1212,1878060425020194884),(1213,9445872477612233072813),(1214,136903627808903),(1215,1121523316177813670),(1216,135254628819142),(1217,1153060607929049248),(1218,869298644079460514),(1220,12544204851622588293140),(1221,131957435981998),(1223,1657386792527913008),(1224,1612356293946564678),(1225,1153060607928934560),(1226,1153060609606516845),(1227,9335137994716412084412),(1228,9445872513900143747260),(1229,1080990368634101844),(1230,1108012517093875847),(1231,1022420481855627428),(1232,1135039063399170237),(1233,1612349146651205670),(1234,3375225),(1235,127007552766087),(1236,1139543212245557396),(1238,959381083127947397),(1240,9335174030109359071281),(1241,7932901679850289528979),(1243,14228299911),(1244,16979255381),(1246,170428664791071),(1247,1130533264211607716),(1250,17181909207),(1251,136905372737720),(1252,210014841978942),(1253,544992186539229222),(1254,633901773785977887723682726069),(1255,1585329197751640141),(1256,66528037314601),(1260,120960977641668),(1262,124809201172684),(1263,1035945575193837702),(1264,1468220762757849127),(1265,18790817799),(1266,197366498344998),(1267,123314603042287727034376258),(1269,136350046027873),(1270,1783483733065171010),(1273,1139534415078768836),(1274,1612349146651205673),(1275,139104933036273),(1277,139104932995287),(1280,1080983771162443888),(1281,15503909077),(1282,51509735027119074660946957828498800644),(1283,32039854985043497655459884),(1284,136905372475576),(1285,20804255763),(1287,207263780880446),(1289,139104933036257),(1291,8412679160296561352741),(1292,1117010919383040102),(1293,1067478470241157318),(1294,936862535100989575),(1295,15503909074),(1296,18791178293),(1297,118211795656837),(1298,139102516822221),(1299,1612350795918647366),(1300,135254360342735),(1301,9076838540037124849798),(1302,210027525054511),(1303,77380587588826833874542796),(1304,1842018981268070406),(1305,153937332477957),(1306,1085498366040055973),(1308,9335061429123894853728),(1309,114362498031751),(1310,8120336392),(1312,991240),(1313,1026937276561686660),(1314,202317723459632),(1316,981901280825409620),(1317,120960709206164),(1319,136903627784390),(1320,1720442135448633391),(1322,135255165690054),(1323,132504439890055),(1324,9335047913926496157736),(1326,50583239688212),(1328,9335137992517053178016),(1329,140752589545632),(1330,1031448574247477381),(1331,76473708666543750399918110),(1333,1139534415078654100),(1334,9445872513900143747292),(1335,1026929028479910053),(1336,9076766473646993825927),(1338,131957436039345),(1339,68915560935102388437680260),(1340,990912328840544404),(1341,139102919499972),(1343,1108003720128938134),(1345,7859128219301800099880),(1346,1139547611433148600),(1347,1121527164602982497),(1348,141303419248704),(1349,120960709206212),(1350,9335065932723455115348),(1351,125908847075538),(1352,262470492037476332790507159556),(1354,9445872506202488479932),(1355,1153054011597529264),(1358,140753663434912),(1360,8120885315),(1361,66527836299302),(1362,4362567700),(1363,1076486769141743812),(1365,2547833),(1367,9445872508951535943856),(1368,169328817643540),(1369,20804280370),(1371,32988906012692),(1372,1548341),(1373,532533),(1374,2293813),(1375,127008962683044),(1376,136905372737751),(1377,11474338740137854648361),(1378,120960574963845),(1379,11363649242107862130708),(1380,990909029970133125),(1382,1819512527936528430),(1383,139104932864184),(1384,65894242622850078675615876),(1386,1139543212245663908),(1387,140753663434972),(1388,991285),(1390,2793783),(1391,8120705084),(1392,544994935318528068),(1395,125356473065513),(1396,66527366127657),(1397,20804657190),(1398,1878056576527925284),(1399,130857387704535),(1400,991317),(1401,103911969529887),(1402,1040449725517054102),(1404,153934379515921),(1405,12080816263),(1406,125908377288852),(1407,1040455773166305414),(1408,4362510356),(1409,139103723774005),(1410,1139536614974136489),(1411,140754200043701),(1412,197366699671590),(1413,77380144655278989490167977),(1416,139102651064525),(1417,1153060607593439420),(1418,1396172513494868009),(1420,127006747459719),(1422,170431215026217),(1423,810742502202318997),(1424,66526963736656),(1425,1387212592636117012),(1426,66526158225461),(1427,56630687875113),(1428,135805055565988),(1429,132505580740743),(1430,614081130122143145027645145104),(1431,139104932995256),(1434,126455716831366),(1436,1657421977235603536),(1437,16913268823),(1439,1585329197751697425),(1440,98966181159044),(1441,140752589652173),(1442,62871780364728738858016904),(1444,6862963503626974273679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693040 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165c21a83c70e45 0x1b2c217876f0752 0x10ee04d877f0e16 0x165e27b864108d9) (w 0x10f404d84570efd 0x1dfc385842f0ede 0xb2c3b947238136 0x10ec1c384350e46)) (q (w 0xb2e3b483a90d96 0x16c400082330955 0x273c22c88f4886b 0x1df4248876b076a) (w 0x1dfc385835d0b2e 0x32c21b443b8136 0x106c24f84a10192 0x16742a485510aa6))) (q (q (w 0x78409980908957 0x85425584d90a42 0x1c2c38c810500fe 0x1dfc2b386b90d46) (w 0x1b642cb86190136 0x1ae435183950876 0x1df42b386bb0cee 0x1da421a877306ba)) (q (w 0x1dfc385842f0ede 0x1aa432882cb0136 0x26c3bf870b0e32 0x1dc0a582ec80ff) (w 0xb7414884f90962 0x16743bb81b70272 0x121c24684a70066 0xc3411983930aa2)))) (q (q (q (w 0x1ac434384ed0562 0x1dfc1ae877d0ace 0x1f40de40338136 0x1ffc30c8201020a) (w 0x2d2203bc7690e32 0x41445f802901ca 0x14840f084630df2 0x167426c84ef0b2e)) (q (w 0x1ae4351871900ee 0x1da41ae877d0ace 0x26c3bf870b07ce 0xed459040298b0e) (w 0xcc03f80290db2 0x10bc3b784350ee6 0x1df404d877f0e16 0xa6165876906ba))) (q (q (w 0xce04d877f084a 0x1de49887ad07e5 0x158c196848d0169 0x165c2de877700ff) (w 0x26c3bf870b0816 0x17fc31d836b06ba 0x15043b58779083a 0xeac430868700ee)) (q (w 0xcc35986b1075e 0x1074223876f0ace 0xa421984910ef2 0x26c3bf835d0efa) (w 0x1a1c38e87768067 0xac43588487091a 0x1dac1f684510ace 0x165c23a840b0ef2))))) (q (q (q (q (w 0xebc04d877f0e16 0x1de1ae877d0756 0x2c4418886510685 0x10cc03b845681cb) (w 0x1c6438580e50ede 0xb2c019809b0efe 0x1dfc01487410052 0x165c38540298136)) (q (w 0xce1ae809b0efe 0x1504208831d095d 0x764260407787ae 0x14442b1832d091a) (w 0x19ac3bf40e58a1a 0x15bc358883b0136 0x26c3bf80330052 0xce15580868053))) (q (q (w 0xaac0dbc835098d 0x6f64d288271076 0x1a3a100c09b0efe 0xa43ba870b09c2) (w 0x31a10ac09b0efe 0x1af430f82590296 0xcb427b82ab0ad2 0x1c2c28a820108da)) (q (w 0x1cf2100c09b0efe 0x26c3bf870b07c2 0x1c2c588873c8467 0x1572148c09b0efe) (w 0x1dfc38582910266 0x80610087690136 0x1dca0c9c4590325 0x64a165c20108c6)))) (q (q (q (w 0x1dac3bb846d0912 0x1a1c28a840b0ef2 0x15a435d86770d62 0xa43ba82010ee6) (w 0x127404d877f0e16 0x1dfc10a82330e16 0xe5417942dd8136 0x122432c871d0152)) (q (w 0x6343bb846d0192 0xb743b78a030826 0x1ac435c86870d46 0xb2c37c82150ad2) (w 0x1c2c20587790ed6 0x8cc28a80290eea 0x26c3bf82010ee6 0x194401c88be8053))) (q (q (w 0x1dbc1f08b110802 0x1dfc385832f0e32 0xfb406242018136 0x24cc3b740c58402) (w 0x1c2c0628a4b0403 0x802062c09b0efe 0x1af42f280c505ae 0x1dfc38583270ad2)) (q (w 0x1d4c3b740c58136 0x1aa445e87730896 0xa43c9879d0522 0x63435f42158ee6) (w 0x8ce23186f90826 0x38c5258ac50181 0x10cc21e88bf0ede 0x26c3bf870b07ce)))))) (q (q (q (q (q (w 0x30610a84630df2 0xea4119c3ef0465 0x31410a80c108ae 0x30604d877f0e16) (w 0x3043548b110401 0x1c2c2b386bd0bca 0x1c2a060c09b0efe 0x3041de80c50466)) (q (w 0x1dfc10a80290efa 0xce457a40298136 0xa601487808183 0x25f413c809505f5) (w 0xe421840c58e6a 0x69416640398802 0x18bc15585c915be 0x292a100c56f0d7a))) (q (q (w 0x8561f08ac5018a 0x13e4137853b0d41 0x123458242338556 0xa461f480cc84f3) (w 0x2bf214cc2991029 0x20c2a6832b10aa 0x1743cd42cb8aea 0x173417c42d78f7a)) (q (w 0x2a434a42dd8946 0xb7616e814305db 0x1d5a179c0190e85 0x127a19cc7551372) (w 0x26e43ef42eb85d6 0x2bec202435d8f9e 0x112447d439387c6 0x16b434943ab8886)))) (q (q (q (w 0x1f2416b8200884b 0xdf216bc9b900ba 0x1c4c3c182250652 0x2a3422283c1039e) (w 0x1ca44428425089a 0x26e406b85ad052e 0x11bc37f41cf80ba 0x26e402e81cf0212)) (q (w 0x73c16b8786839f 0xf0a0e7c05d1372 0x16c428d42258216 0xad216bc109052e) (w 0x112439240198032 0x23e412c42b58886 0x75c0b0437d87b2 0x13e06383a7009e))) (q (q (w 0x2a320ebc74505e5 0x112c51c43c38896 0x10d62248b42884b 0x12ea21dc5a90e55) (w 0xaec070446d8abe 0xaee2d7871281c3 0x138a050c0190141 0x158c2f7449d8992)) (q (w 0x21611080848957 0xdd208bc48d022d 0x7c443f437386e6 0x12be0f8867486eb) (w 0x1e02162c55f0589 0x199c12b44e1816e 0xc3410644e38442 0x143600682ec841b))))) (q (q (q (q (w 0x2b4496830d06e5 0x12aa26bc51509ae 0x144649681310036 0x146e3ea89b90f89) (w 0x15763cb8af10f0d 0x21922b3c3150945 0x26622cbc563091a 0x17362d784e5137e)) (q (w 0x2cc010801d0c65 0x54c0e488e702e2 0x7609584890442 0x131a010c5ad1529) (w 0x120a059c2ab0a06 0x1743e341238246 0x127428f45039372 0x1d9c02e87548bdf))) (q (q (w 0xdb6144836c8c33 0x1d9c0208abb0f31 0x1d9c40784668c67 0x131a233c7e10fa2) (w 0x1b340db46758a7e 0xaac348868d0c3e 0x4940f081808d1f 0x207c35186070a42)) (q (w 0x14fc12a86170c36 0xaac18384c7064a 0x1ef440781ea8303 0x1b3c23281808d27) (w 0x12c427e814b0d26 0x1224190846b0d1e 0x15ec3cc850f0ff6 0x205440284f90082)))) (q (q (q (w 0x1ef423389c710b6 0x131a0c0c7e10ece 0xaac2a2853d0eda 0x606450818088cf) (w 0x60413086330f01 0x7dc44041818ece 0x18ce224880c8a7b 0x7cc11984d904e1)) (q (w 0x237a119c4f902a6 0xbe017840307c6 0x31c12a84f70ce9 0x18940a588271076) (w 0x203419482cd12ce 0x7cc15584430892 0x5a430342718302 0x11940688487044e))) (q (q (w 0x1a8c2608255148a 0x534413881f0bbe 0x189c314862b0296 0x1fec16689670c4a) (w 0x90c33e8abf0662 0x196c01780a3017e 0x9943de855f04e2 0x7cc15581650582)) (q (w 0x8cc30d402f8302 0x54c35282590ff6 0x60401788050467 0x110c319402f8556) (w 0xdc4402858d042a 0xb3431288270d0e 0x7cc01787e107c2 0xbe15581810e96))))))) (q (q (q (q (q (q (w 0x96c3fd850f0af5 0x216c40a880509f2 0x96e1558181138e 0x13dc3f4402f805e) (w 0x2032138c49113ea 0x1fec1658a8f0886 0x96430d868d04e2 0x1534155815310da)) (q (w 0x24442ba83cf100a 0x1d2c017881502be 0xb0412d826508ea 0x293a017c18102ca) (w 0x22c412dc32d0aae 0x8ca138c18102ca 0x28cc27442338556 0x178433282591416))) (q (q (w 0x402165c3d90c36 0x76c33e81030132 0x45c25e833100fa 0x1234083855f0982) (w 0x11b42b987b08133 0x52c1be831d016a 0x59424686c10132 0xbc3e882c10302)) (q (w 0x5ca04cc1070abe 0x188a080c37d0d36 0x19a208bc3430712 0x45c18e840f03d6) (w 0x2640808151029a 0xf4423e82cb0bf2 0x1c44379846b020e 0x1f841ec846f095e)))) (q (q (q (w 0x201442d827104ca 0x1ef440782ab0466 0xbc3e882c102ca 0x2660c081f30a2a) (w 0xc742f189550695 0x54c12c837d0c3a 0xf3c40287e10556 0x20540af89111582)) (q (w 0x1f440c084750132 0x1a34042402f805e 0x95c0b8861b00c2 0x2712042c12b0392) (w 0x26623a802f109a 0x15d2080c4990135 0x11d4017815f909a 0x26e583809a82e7))) (q (q (w 0x21343cc82570442 0x6040a98475005e 0xbc426857c83b7 0x138433341eb88ea) (w 0x203c28a850f0fa2 0x5cc04c87e10f7a 0x76c1108ac30ff6 0x1e640f5825f0f02)) (q (w 0x1f42119c181005e 0x9c605184e115fa 0x2bf4188802b10dd 0x199c3fd87d10532) (w 0x2b0c3fd823304e2 0x7ac12f87810442 0x5cc2a5854d03b6 0x1ef440780990fc2))))) (q (q (q (q (w 0x1e640c0816508ea 0x21344884099805e 0x2644028475005e 0x26618c896e805f) (w 0x5ce1f18443151d 0xbc40b831d0819 0x103440b41818fc2 0xc9428f41db805e)) (q (w 0x1ef427c82b303d7 0x89c25681ea8467 0x1ef4119825504b2 0x1ae435186bd0c3e) (w 0x122440a84fd083a 0x205c2b686b10d0e 0xea446f83cf005e 0x76e0ed831f0ff6))) (q (q (w 0x76c52080590695 0x20520edc02f102e 0x237c1a141eb82aa 0x6040ed831102e6) (w 0xbc40b8af10fa2 0xbc15641818fc2 0x8ce0a984e283b7 0x2320edc1db1675)) (q (w 0x15cc20d408d83e2 0xd1a138c3e70ac6 0x9c4406830d0792 0x2b42b18a2b0092) (w 0x13a056c48d0b2e 0x2cea138c3bd0a0a 0x9c414cc80d02e6 0x1f840ed87d1041a)))) (q (q (q (w 0x83414c40ad815a 0xca43f081db0fa2 0x2c7a056c0ad065a 0xa5208ac115110e) (w 0x6ec1c7811507ae 0x2afc188849f0fb6 0xcc43f081db0fa2 0x12343a5831d065a)) (q (w 0x15941564115815a 0x1f44188828e841b 0x12340568115041a 0x38e0718194815b) (w 0x1f4208ac3e50b96 0xc1004195887a 0x9c6195834a841b 0x28ea147c48915c1))) (q (q (w 0x18e406a42958662 0x83c102429993c6 0x160028602840b 0x1c9a107c5f703bd) (w 0x23520a4c4010292 0xab62ab88d3005a 0x2bba012c0250611 0x187c57542cb94aa)) (q (w 0x8ac2c543098d7a 0x16b43634319914e 0xdc61cf8358863f 0x80c10d437d870e) (w 0x111422683588407 0xe2614b8028870f 0x179a1cfc0570691 0x1d2c4c286991132)))))) (q (q (q (q (q (w 0x4cc3a643d984ba 0x106e0c08b3a8267 0x174402805d0816 0x41422f87ee8933) (w 0x56c1ec44af8216 0x193434c43d982ba 0x4ca25ec05d0e96 0xf6425e819b04ba)) (q (w 0xc24551413380ba 0x4cc24c419b8ada 0xf6605e85e68267 0x156c11688430cf9) (w 0xe1446f84548933 0x1984207831d068a 0x109c3f085690d62 0xa62207c3d707c2))) (q (q (w 0xa6624b849506fe 0xb401d840f0809 0xee1ec84990496 0xee01d80f30cf9) (w 0xec1ec84990e75 0x28c3908a768077 0xe6c1ab881500b2 0x1c0c6871102aa)) (q (w 0x158c40281530a9e 0xec187803b0ece 0x193437a424b87c2 0x92c3f7803106ff) (w 0xa62125c7670816 0xa662a0825702d2 0x1ec14e803506a5 0xf441a2846f0e22)))) (q (q (q (w 0x16403186f30216 0x15a435e85e501b2 0x1d9c0c088050662 0xec12587e11676) (w 0xee0318a40806b 0x1bd401841818de6 0x2aac58e424b8816 0x280c402429d8572)) (q (w 0x1c4423787e1053a 0x106c3f0429d8ece 0x1fbc326824a86a7 0xb7c5a2880c8737) (w 0x11f413684830892 0x16403186f307a2 0xa7401a87671482 0x89c159827284db))) (q (q (w 0x151414c42738b06 0x179440f86610086 0x1ac403080a50c3e 0x29041ab86bd0d66) (w 0x1fbc05687fb0ad2 0x1f841a9880504da 0x1bd2021c76707da 0x1a5a028c05107b2)) (q (w 0x3f416a8277017a 0x14620980510206 0x32c33e83d90131 0x19f2028c0510192) (w 0x18606480cb1446 0xc7440281531395 0x1844ae84130ac6 0x10c1cd80510ff6))))) (q (q (q (q (w 0x10e01a8767053a 0xc43f7810b0301 0x18c25786f280a3 0x1d9a028c0511482) (w 0x42c1cd403b8076 0x1d9c021803b0de6 0xd4c05688048077 0x1d9c02180510076)) (q (w 0x205c0178b3a8077 0x22843f040438076 0xec40b825f0086 0x17457887c48077) (w 0x158c19682ca8087 0x186114811880a3 0x2663f081db0fa1 0x2052052c25f1411))) (q (q (w 0x29412f807180e2 0x27ca07ec029015b 0x1f34017854d0622 0x2b0c3fb82330aea) (w 0x1ed4403815304ae 0x205208cc221015e 0x8c408c880101ae 0x1043b185b701fa)) (q (w 0x6062db89c48233 0x7ea08cc1190fba 0x11743ee41fb80c6 0x2052114c7eb138a) (w 0x46608c82290b56 0x76a114c5b510ad 0x5ac37141db9372 0x178c3d08af90e02)))) (q (q (q (w 0x206c3058611104e 0x1cb405b82bb142e 0x178c510416b9372 0x5ac13f82370c22) (w 0x2dc04c83390442 0x54c042426d8452 0xaec3e387c5010b 0x8c455c809901ae)) (q (w 0x1d543e082210e52 0x21ba136c22904da 0xc4457e88d5006e 0x7842f8801c84ef) (w 0x54c4478ac311e6 0x1f543ab87d70442 0x152c2a6827708ba 0x8c413689110aea))) (q (q (w 0x3f408c82290b6a 0x116c12981fa84db 0x740b884c90352 0x8c44781c91586) (w 0x760a982210256 0x8e1108ac31629 0x4ae08c871b04d9 0x9dc3e180b70465)) (q (w 0x1f8c377854b0a9a 0x8c40a982571586 0x7263ac87e70442 0x1f4c0e489110fc9) (w 0x72600185b50e36 0x7ee3e189b90fdd 0x24340e442338fa6 0x3f408c812b0452)))))))) (q (q (q (q (q (q (q (w 0x4662a2893e81fb 0x1f5c47482db02d5 0x26e419c87d5060a 0x4ae4fd83ed016e) (w 0x88406b80850f8d 0x8c43aa87c10f8a 0x1f8c22e87d4810b 0x1d620b5c9fb09aa)) (q (w 0x166c225816b0c2a 0x15f42ba82db0a92 0x27ec2da812b010a 0xaec16d8a848257) (w 0x8c409580190bea 0x158413b80988257 0x8c4377854b0a9a 0x20120b5c0fd0256))) (q (q (w 0x24443b387fb003a 0x3f4160812b02d6 0x4ae2da88570b6a 0x29609580a50051) (w 0x4ae3e689b91029 0x2002038c26300e1 0x95c40a815301ae 0x88455e85db104e)) (q (w 0x2b403887630052 0xb842ba4071814a 0x1c43ee85611142 0x5d2038c0fd014a) (w 0x16c4000844b1622 0x3f656c8812815b 0x4531809d1401 0x1744dc87cc813b)))) (q (q (q (w 0x3f603880fc82d7 0x20520e4caf10f99 0x8a6409816b82d6 0x205414b85b10139) (w 0x1f7204ec0fd0052 0xcac1a1416b82d6 0x1f74056881484a7 0x724084870d08de)) (q (w 0x2760388813013a 0x2b6038816b1025 0xa4511818d05d9 0x32414b811482d7) (w 0xa40b580bd1132 0x27407e80ad0392 0xf7a08ac0711026 0x278c093847907ba))) (q (q (w 0x10f405889310b82 0x1acc43086bd0bca 0x12442b586bb0cee 0x45412e87630062) (w 0x3f401480711026 0x2b4205809d0fd6 0x28f40d7845682d7 0x2f421982ed065e)) (q (w 0x92c188842f0146 0xc40b587cd1446 0x102c08a825d0ec6 0x1fac05680fd0052) (w 0x2b60388813013a 0x1fac05684630e19 0xc9c1d3409d813a 0x3f613a87c0815b))))) (q (q (q (q (w 0x1f8404c81330069 0x4560158368806b 0x1f4a099c5030fad 0x10c3ea416b8cfe) (w 0x6be1b382ce8087 0x2125c3eb0bb1 0xbc3f7426d8b52 0x9de4dc87d284eb)) (q (w 0xb12060c0cb0181 0xc401440cb865a 0xa762ab88688533 0x1241a585291051) (w 0x12344bf828103b2 0x6fe0df84f483b3 0xb1611680bd0499 0xb2e20480bf04c9))) (q (q (w 0x24420b3c16704ad 0x98c42d42cf8b6a 0x31c1c1834a85bf 0x1f0a182c34905c3) (w 0x262c0ec427784ee 0x2444246855f054a 0x9540308258854b 0x7c1db40618006)) (q (w 0x112c0068013002e 0x26744d3401f889a 0xa7614e88b086a7 0x22c41b3c32d14a9) (w 0x92a1cdc55f0972 0xedc1768587045a 0xa9415889370a16 0x12e42468a870d82)))) (q (q (q (w 0x16a41cd8277128e 0xce413b8ae71222 0x244425c85a90736 0xa9601480990497) (w 0xfba0ecc1d90b85 0xc43b3401b8036 0x12e425b840b0496 0xa412582a504ea)) (q (w 0xaac2e889668497 0xe6e494802e854b 0xe9e13a845f0fc1 0xca4006844f0b75) (w 0x244425c82fd0502 0x155c2af857b04be 0xf7e17983e507c6 0xfae198899d0691))) (q (q (w 0xb661e4852905b1 0xe9a207c00d15a1 0x1a408881dd057e 0x33c21485070cfa) (w 0x251c16c834d04ea 0xfac14083df0652 0xf8c1f083e507fa 0x97c48884b90aae)) (q (w 0x1aaa034c55f0af6 0x191c067c6af08ba 0x12e422e86a683bb 0x5c2238275057f) (w 0x7741858311019e 0x210c194832d0662 0x111c13a41dd80d2 0x2204576862685b3)))))) (q (q (q (q (q (w 0x1fac16281f3024a 0x244434489f70b26 0x3c14084870602 0x1f8c16c801703ba) (w 0x1e2c25c87590622 0xc2c2af857b04be 0x280c3ab43a78c8e 0x12e4018c03107bf)) (q (w 0xe9c22e86470622 0x12e40ec8030874f 0xe6c0ee845d1222 0xa92018c0290496) (w 0xef41d080c70296 0x7661c28013077e 0x11bc38181110f61 0xa7406387d30223))) (q (q (w 0xc2c02380490026 0x7641a182950696 0xc435782d90f16 0x1a442181dd074e) (w 0x157c2bd825f0972 0xc61cd824b0052 0x136444089790c4d 0x2d42ce81f3090e)) (q (w 0x9d44fb85870fd6 0xbe412087e30662 0x210c20183010622 0x196c1b583e313b2) (w 0x15ec12f878b0e62 0x1a625c87590abe 0x105c545804705c1 0x2d62af83e1053a)))) (q (q (q (w 0x76602380530609 0xe0c00982950221 0x31c2ab84010616 0x157c2bd825f0982) (w 0x76425c80b50fa6 0xa9c15240b580d2 0xd2c4558013077a 0x1e2c05a814b0092)) (q (w 0x12e42af857b04be 0x155c421404980d2 0x12e402482810d5e 0xc4c16540498cb6) (w 0x1abc198804880d3 0x15ec12f80690cb6 0x24e2024c4b90abe 0x12ea05ac1f500c6))) (q (q (w 0x10242ab83e30706 0x11741ef41118806 0x4441218abf15ce 0x4462af857b0972) (w 0xd2c023829d057d 0x12425c81110106 0x12417f82808093 0x15ec12f80690cb6)) (q (w 0x33a024c4b90abe 0x1a4024832d0662 0x92c1cd80310cb6 0x12e42af857b04be) (w 0x6cc03c40318052 0x1432024c0910116 0x13744b840698026 0x18441f825502d2))))) (q (q (q (q (w 0x5c034408b92ce 0x278c4e78a9080d3 0x26e43c440cf9466 0x4c20741118f0e) (w 0x278c51880d48367 0x79c1ad41d98006 0x11e4440846103de 0x189c0018459139e)) (q (w 0x1e220eec6c90ce2 0x198c0b0424b9576 0xe8c285897f02ee 0xfda0bbc0310462) (w 0x2aec3c3428195ba 0x111c2278068852b 0x4d4501824a853b 0x92e018823101ae))) (q (q (w 0xc412581350529 0x244455d884c8497 0x95c1808280852b 0x25fc1eb86fd0296) (w 0x884199858d02ee 0x99413c824b016e 0xc411889110b56 0x251c54380e510b6)) (q (w 0x5dc4a1878882ef 0x8c406b89110b56 0x92a0bbc24b0062 0x4d43c480311286) (w 0x4d6018823101ae 0x251c2af83670195 0x4d40bb824b07da 0x48e08481228197)))) (q (q (q (w 0xc209ac9690f41 0x32e0658177852a 0x32c125c93504e9 0x14a41a54279865a) (w 0x9e423684c102f2 0xc411882cf04ca 0x8742af857b1222 0xcb449a81768063)) (q (w 0x28aa018c0cb0062 0x11b416f83a106a6 0xc40e683290b76 0xc6065855f1222) (w 0x2b14218809705f1 0x96c12541778802 0x32c01780cb0062 0x32e1e380688063))) (q (q (w 0x5e657c881d167d 0x1e120e6c2610051 0xa210eca8f144a 0x96e155826106da) (w 0xbc2d489c50221 0xba020cabb0082 0x1040148261159e 0x10434282748083)) (q (w 0x22b4138404188ea 0x4bc410426180d2 0xcda097c1ef09ba 0xe4201427182a6) (w 0xa6a13cc587088e 0xb3412c81e702b2 0x79e317861f0bca 0x79c3678991098d))))))) (q (q (q (q (q (q (w 0x1d7c3a882ab0d1e 0x13e42d5874f063a 0xc43ae85a70ec6 0x97c01441e78ece) (w 0xa0628a80a484bf 0x298c23f87cb0ecd 0x23ea14ac5b70212 0x1d9a14dc5b7086a)) (q (w 0x16dc23d82a58896 0xf8451442a78776 0xd9451742bf8ac2 0xa6c0b987670597) (w 0x16dc14082a70756 0xae441681008503 0x16dc3b383390ac2 0xa043aa82950dee))) (q (q (w 0x1a1c33d81928503 0x64e27c85db0bca 0x1d9a14ac4470595 0x1964503429b8da6) (w 0x1d5c1408810854f 0x21ac01442818536 0x55c0ac80048537 0x5665788764800b)) (q (w 0xeac56b42cb8502 0xb3e2dc82cb0eaa 0x22f416582a50ea9 0x1862152c5b9059e) (w 0xb3e140876515e2 0xb6620980c90c95 0x1d5216fca23031a 0x1d5c19382df15e2)))) (q (q (q (w 0xa043b286f7059e 0xb7e56c8028859f 0x118c1408765059e 0x1d62167c2a50eb2) (w 0xa9615282e188c6 0x23ec2c3818d02ed 0x1d5c1f08b111496 0x1c543b3861914b2)) (q (w 0xa9437b82cb0eaa 0xa961408765059e 0x10341e282171545 0x23ea10bc68709f2) (w 0x112c2d888bd0002 0x1d9430c87571622 0xb3e3b383ed0502 0x1d5c231818d0ded))) (q (q (w 0xfb414087650c32 0xb7a182c2cf0eb2 0x1d5c52583051506 0xfb414087650c32) (w 0xcce064841285bf 0x118c4d682d90ded 0x115c1d483b50dae 0xb3c3ac82a50ec6)) (q (w 0x1d5c52c83270866 0xfb414087650c32 0xb3e182876705be 0xb3c3a7875f0419) (w 0x187c41d81b685b3 0x6de15586bd0d62 0x1492116c22d0051 0x1f2216fc50101da))))) (q (q (q (q (w 0xb5a182c80f00ba 0x11bc06b86ff04ba 0x174205816b0e52 0x66e0a9819a85af) (w 0x1d540a9830913e9 0x1f1455e8029099a 0x1af42f287290406 0x11740b585b10d0e)) (q (w 0x1bfc205856f0d62 0x1f32101c9b908de 0x15bc3588203042e 0xc22101c9b90f8e) (w 0x80c088866b095a 0x15bc20686b11076 0x4464dc87c70816 0x89c27f812d0c0d))) (q (q (w 0x11ac232812d8a86 0x187c12a8a0b1392 0x20ec359881f0d7a 0x5440a6856f0d62) (w 0x784235809e82a3 0xa84159809f85d2 0x1ae435181510407 0x283a0a8c14d0ade)) (q (w 0x1a8c0a681510406 0x27a0a8c56f0d72 0x96411382a1056e 0x16c4084815104ae) (w 0x1ae435186bd0c3e 0x117413b409f8ade 0x1e6c20587c5013e 0x27e4dc846f0dfe)))) (q (q (q (w 0x68429085891329 0xca402782d309ee 0xba452481e10776 0x5ac2d881090002) (w 0x117415888cb0542 0x1d5404f848d01e2 0x1ac423786ff0e52 0xa5c2b786b90d46)) (q (w 0x102c4dc83170c9e 0xb5a027c11101ae 0x5aa04fc9b908ba 0x13c3e6845d039e) (w 0x44418b864f013e 0x61a027c9b90816 0xa204fc1830486 0x91c01440d7826e))) (q (q (w 0x446124802881e3 0xa209bc24d0051 0x2f40144151849e 0x73e1208028817b) (w 0xa205fc0bf0051 0x97401442038486 0x4ee09d8028842f 0xa2120c83d0051)) (q (w 0x8ac014423d847a 0x90e14980288457 0xa209ec13d0051 0x50c01441418282) (w 0x91e11882648287 0xa20a2c2310289 0x2024014424992f6 0x93e4cf8028849b)))))) (q (q (q (q (q (w 0xa212ec9cd0051 0x210c01440f381e6 0x9de44f802884cb 0xa2149c71f0051) (w 0x215401442979446 0x86610c802885a7 0xa216bc87d0051 0x232c01442e986aa)) (q (w 0xc5e36080288613 0xa219bc3f10051 0x2c2c014435592da 0xd962e2802886b7) (w 0x211219fc33f0051 0x8c45a043678462 0xe0e32d802886db 0xa21cdc6470051))) (q (q (w 0xb7401443a79132 0xe4e118839285bb 0x5221d5c23115f5 0x8c415641498462) (w 0xd601a8028855b 0xa218cc3190051 0xf6401442c5858a 0x6c611881b0878b)) (q (w 0xa201dc03b0051 0xd5c3ef4029813e 0x1f3c01887c6813f 0x1594058809e8463) (w 0x12342b3409f8f82 0x122427c85bc878f 0xf7e210847287b3 0x88456384a70fa9)))) (q (q (q (w 0x9fc11d81250b2a 0x9fc41287c10622 0x8840578ac70faa 0xfae131875704be) (w 0xfe41f8c5410961 0x185c30d88610d1a 0xc443e084f912a2 0x1f5c0a9830100e2)) (q (w 0x2b1c3ea84330062 0x1d5c12f8221015e 0x121c25143f784c6 0x17343ee84f90962) (w 0x98c3ab8153024a 0x186c34680310fae 0x88456387d50472 0x2544131875704be))) (q (q (w 0x97c01887d702a6 0xfac1fb82630eae 0xfd211cc25f015e 0x2bc12f43eb87e2) (w 0xfde2a4857487e3 0x22bc11c85ab0b36 0x185c4578b230c2e 0x95c12f822107e2)) (q (w 0x1d5c0a9825f0442 0x1f8401887d704c6 0x23544818afc8473 0xfc611c857c84af) (w 0xff611c88cd0af9 0x103611889b90fad 0x2532065c3bb0195 0xcc416e440f90f6))))) (q (q (q (q (w 0x105e1cd848d0686 0xb4c16e855715f9 0xe6c1a1834d0096 0x10141c8824485bb) (w 0x1eec0a180bf007a 0xed4596403d8736 0x16e411242458752 0x106e1f0886c8723)) (q (w 0xdce1b9851500d1 0xc3c4c082791009 0x109e496873907c2 0x294424984710649) (w 0x95429f8543044e 0x1ac430f881f1076 0x20042b486bd0d66 0x1c1c3db82b90fe2))) (q (q (w 0x5dc0c68921065e 0x152420084030602 0x1ce410a8803084e 0x10bc1f0841d125a) (w 0x10e440241778006 0x13dc2b481b70f1e 0x254356804d015a 0xc9c4018ac90806)) (q (w 0xafc20c83bb0b1a 0x5dc1b9404d87c2 0x1361f0886d009a 0x2b64ae8ac506d9) (w 0x104c00a8039002d 0x2b141b6819d0832 0xe620d83e10a92 0x5de0c683e1015a)))) (q (q (q (w 0xbb456b85ad0789 0x6340bb82970706 0x43459583c482ef 0x2b5c23e85b90b5a) (w 0x18c21b6c177079e 0x13f41ec863f159a 0xdce27c84890d1e 0xdcc3cb8439102d)) (q (w 0x204c38784710572 0xdce205880b0ff2 0x17fc343863b07b1 0x15a426484db0d62) (w 0x11c423483c5851e 0x2743fd87110837 0x6f220ec40b0872 0x1e343fb81bd89f2))) (q (q (w 0x9fc2ce8814884f 0xae41e287950d6a 0xa3c26c847108d2 0x1c3427c81b6878b) (w 0x109c2b483c50df6 0x9ec001840b083a 0xbcc10a837305da 0x10041c1830106da)) (q (w 0x13421783e1052e 0x332026c1770146 0xeac01c895d012a 0xf842018177009a) (w 0x178c49187b68073 0x1c443d080af0c3a 0xafc2258816809b 0xe42248443002e))))))))) (q (q (q (q (q (q (q (q (w 0x16e41098a9682ef 0x120c56f8a88836f 0x9fc0df81b7021a 0x174c3db806d0482) (w 0xeec064804d02ee 0x106404a86f50ca2 0x112400a8443002e 0x249a086c0390896)) (q (w 0xa7c38286d100c6 0x120c16d82c5024a 0xb3c2dc839102a6 0x13408680f304d2) (w 0xf8406484050602 0x5432882bf0776 0x106404a86f502ee 0x112c2248443002e))) (q (q (w 0x163422588050072 0xe42248443002e 0x106c40a404d87c2 0xc079c7fb0e22) (w 0x13440288170602 0x25406486f5080a 0x5c15f84190b1a 0x110c22583e10816)) (q (w 0x452026c0390892 0x2bf4064c3451242 0x322086c3e10622 0x2743ca40c987fe) (w 0x102c0798816813b 0xc04179810d0006 0x63440283e1080a 0x324202831305da)))) (q (q (q (w 0x32c32882bf0b1a 0x112c1f082f300d2 0x13401c84490886 0x33402387b681e7) (w 0xc9c20c80f3009a 0x3244208368819b 0x1d2a064c32707c2 0x3340c680c90896)) (q (w 0x3cc01c804d079e 0x112c2218449101a 0x247c37f40398072 0x11142268650809b) (w 0xf3c2dc81308193 0x1f0402787d0819b 0x436027823081e7 0xfa429141158f82))) (q (q (w 0x29220bbc58d0832 0x24b40bb83c31686 0x1f1c2d887290a22 0x238c3e14115822a) (w 0x1bfc15084631392 0x1ca4109833f06b6 0x16bc1c486b11076 0x45434586fe82ef)) (q (w 0x13c14c87c3019a 0x187c1c487290576 0x15ac0bb86bd0eaa 0x5de1c482ba822b) (w 0x3ae457886101d5 0x6de18684e7093d 0xaac0d3853f0165 0x37c07784788167))))) (q (q (q (q (w 0x2b3444b85e9087e 0x71c505846308c2 0x17742ed85eb104e 0x18c406a828b0506) (w 0x19ec051879f0fb2 0x2524155826b08b2 0x1e2206fc2ab0146 0x3be14488c910ae)) (q (w 0x101401b81bb0289 0x152c2a68b29093e 0xf4c5538a34834f 0x67c42c87dd0dc6) (w 0x51411d88af0c4e 0x1f820cfc757024a 0xc4425381bb8b1e 0xdc0cf41bf8f82))) (q (q (w 0x15d401880a3037e 0xc440a48289034e 0xb44ef419f8f82 0x67c0d88649000e) (w 0x67e3e083110062 0x1d241de832b0105 0x1aac2c7838f0026 0xf8c0a18575093e)) (q (w 0x1924204854d0aae 0x1f04188839b15fa 0x6ee0dd84008107 0x15f42a5854d093e) (w 0x6fe3e083110af6 0x129c2ab81bb0ae9 0x80c0ddc8d51652 0x1f041888083037e)))) (q (q (q (w 0x1f0418881ba8107 0xe4c1c283708377 0x5f44ef834d0692 0x1e240cf857b0062) (w 0x1f04188857b0472 0xdf424f419f8376 0x5f42ab834d0692 0x67c0a489d90802)) (q (w 0x1f04188857b0376 0x4f425341498106 0x14fc5848196833f 0x65a0ddc2ab04de) (w 0x2c5430d826f0d1a 0xefc50e41bf82a6 0x277427282ea838f 0x250440b423988aa))) (q (q (w 0x2354295817d0afa 0x8ee1888059093e 0x9062958575102d 0x16840be857b102d) (w 0x5243ef417d8482 0x25040be414987da 0xac037823b0a96 0x8e41f1844715fa)) (q (w 0xe141e783d3077a 0xc441a4834300b2 0x115c44d80da82fb 0x36e2b586bd0bca) (w 0xc445888a7b0471 0x2bc06d40898112 0x5aa06dc4330622 0x8ee06d87ef0896)))))) (q (q (q (q (q (w 0x10ac17d811b0d2d 0x46e0be823b0e42 0x1ac01582ad15f9 0x8ec390811b0622) (w 0x5160bd81448237 0x46c01c80890fdd 0x271440b40db81b6 0xdc1a684a70a56)) (q (w 0x46e37a83110056 0x10ac08d80c5102d 0x36c01c80890dea 0x31606d88168113) (w 0x277c51a81450a65 0x2c0c32a80370746 0x29ec4d484e505ce 0x1f7c0be8311018a))) (q (q (w 0x205a01bc08901b6 0x36c18880370dda 0x16cc0d38574806f 0x14ba062c3110082) (w 0x31434484e50b4e 0x277c19d83410746 0x5f404480370062 0x1c8422a40378622)) (q (w 0x6c42ab8067036e 0xeac1c98afd1352 0xde1888037000e 0x155c1f28a650339) (w 0xc4401b84010812 0x4c1de8252806f 0x10041e782388113 0xd8c1b482fd0686)))) (q (q (q (w 0xdc1cd842b05f6 0xf2424240c58622 0x155c13240898112 0x22406240db862e) (w 0x22601b80db0622 0x115c37281d10eb1 0x207406a40c58752 0x5163f684790237)) (q (w 0x2bf40518173018a 0x12141e983a90866 0xe6c21580db06de 0xf8c18880370802) (w 0x80c25340c58112 0x5ee2ba857b0a56 0x3140cf852d0051 0x152c0bd804b00ae))) (q (q (w 0x10ac06d836f090a 0x2241f18afd0736 0x522025c311006e 0x28c0b98a3d03aa) (w 0x12142a5817b061e 0xd2402c83e315fa 0x36c044836f0096 0xc4401b839b0856)) (q (w 0xcbc49083488097 0x1bcc1ba876680af 0x4f4092803b0f32 0x12141e9804b11aa) (w 0x29ec1b78afd0146 0xe6c06d808907c6 0xde188842b006e 0xee1f283e30365))))) (q (q (q (q (w 0x932025c5e51235 0x71a044c5930a6e 0xb9c40b40c580ca 0x2543ef8413064e) (w 0x11743ef86f5085e 0x25449082ec812b 0x11743ef86f50056 0x54c4384095806e)) (q (w 0x19440186f103ea 0x67426182ed082e 0xc4421580a30056 0x5cc06580591026) (w 0xae04a87ed006e 0xc440158a6b102d 0x205a015c0950fda 0xc4401583e513e6))) (q (q (w 0x1f7a015c0950fda 0xbb204ac45d02da 0xdc37a8297017a 0x36c22e87de81b7) (w 0x21cc06d4095812a 0x25604a845d0fbe 0x112c15a832b0079 0xdc0b980cb068a)) (q (w 0x205a01ec02b0622 0xf454785530526 0x259a0a4c0950fda 0x5b60f981530556) (w 0x10ac0b980cb05b9 0x20ca0bdc0370622 0x102420080a307ae 0xc7421787df0622)))) (q (q (q (w 0x5f601583110692 0x1c3a0bdc17b03a9 0x200c0a9818d11fe 0x5ec3ef80db1632) (w 0x204c015831103e6 0x5260a48797006e 0x67c1b2838f11c1 0xc440be81490eca)) (q (w 0x1eea0a4c02b006e 0xb1401480bf073e 0x13cc4d081b5026e 0x2043dd4029871e) (w 0xb9c09b82c5017e 0x156401480818b2a 0xc4409e819f11aa 0x512014c02b006e))) (q (q (w 0x4dc05182dd0752 0xc4421580811342 0xf4219802b006e 0x12c33d4081871e) (w 0xea41df84790de2 0x1fb401487650866 0x2c9c401404b807a 0x12c1a3831d0652)) (q (w 0x13cc37a82e70fbe 0xc4404081410406 0x1d940a4802b006e 0x2352025c38f0052) (w 0x2c9a040c559047a 0x83c3784145863a 0xd1c1d483bf08f2 0x1fb421982e7028a))))))) (q (q (q (q (q (q (w 0x1bd43ef88171026 0x123409282031006 0x204025849f094e 0x52401580370622) (w 0xa60148765007a 0x129401d84ed102d 0x155c10182d30656 0x32c547848f068a)) (q (w 0xa404a87ed02e6 0xdc188842b0292 0x32c1a640298056 0xac01b87ed02e6) (w 0xc9c1a4403d8622 0xac188842f05ce 0x117401e402b902e 0x1042015c02b0fbe))) (q (q (w 0x28a445b806904f2 0xf8438a89f7144a 0xf616c87650ac2 0xf437b803905c1) (w 0x16cc56b403d8ece 0x11ea025c2d90eca 0x9b402580818196 0x1d9401785a90896)) (q (w 0xf430a404b85b2 0x1ada01ec04b0eb2 0x2c92025c59b039e 0x16c4149859b04fe) (w 0xf43aa82810eca 0x51636e8322812b 0x7bc29081ad058d 0x5ee2b08a128293)))) (q (q (q (w 0x1d9c0bec5a7047d 0x67e0ed8756833b 0x2562bf80950ecd 0xf43aa803102b1) (w 0xf40ac8754834f 0xb7c0e5819682b3 0x1ac441d868709f2 0x82a0d6c6b90d46)) (q (w 0x2ee05d88230a8a 0x1d7c15282010e9d 0xc7401941b18ea2 0x16742a485530822) (w 0x27840cb40338ec6 0x63c2d280870c76 0x22cc12882c3072e 0xcc26c898f0a3e))) (q (q (w 0x1a1c205875f0a62 0x1ae435186b11076 0x1d8c27c827f0ad2 0x14ec31d85bc8067) (w 0x21e1a885a5031e 0x3b607681c5032d 0x1d3c01e82cb0ea9 0x69c3ae81b10066)) (q (w 0x1cbc04740338ece 0x63c302849d0c76 0x1ac441d8306811f 0x6ce27d847c8363) (w 0x7e41d483b50eb2 0x23c304898f0a3e 0x21843a881b1031e 0x13e435c86a30d66))))) (q (q (q (q (w 0x1d542b486b10d0e 0xaac3af840b007a 0x1a1c205875f010e 0x13e42b486b11076) (w 0x147c0d8849c811f 0x1a8c047834f072e 0x23e27c85690d72 0x63e1cb81e51489)) (q (w 0x15041f9802507e9 0x11dc4f6871d0c6e 0x1b0c0d9402589f2 0x14941d480250eb2) (w 0x1d443af84df0352 0x1a1c35988610816 0x1a8c27c818f0d62 0xf43aa85690d72))) (q (q (w 0x1d641d780248353 0x147c12883a90366 0x1d443af818f0352 0x1a1c35988610816) (w 0x15a435c86a30d62 0x9627c803d0eaa 0x1cdc21182b70b49 0x3b41cb898f06f2)) (q (w 0x13e4012808f035a 0x1ac441d86870ea2 0x962b486b90d46 0x1d3a047c5ad15ad) (w 0x943b182a515be 0x69c3ae84910066 0x6b448388b2804b 0x18bc1578149010e)))) (q (q (q (w 0x1ac441d86870d7a 0xce27c86b90d46 0x1d3c04a82b90b49 0x23c3b184f90066) (w 0x118c23484710eb2 0x1ac441d8767004a 0x12443a8875f0ad2 0x960d3875d0816)) (q (w 0xce2b081e70821 0xca043c4370941 0x1d942b085750aae 0xcc2ba408f804a) (w 0x25601287650ac2 0xc3437b826105c1 0x15e02b818d1242 0xc5449d802d080d))) (q (q (w 0x194401683b881db 0xc5424f80ed0946 0xfa41f3805705fa 0x1d940ce808f012a) (w 0x1d540cf8715004a 0xc043d74025807a 0x77443085c10066 0x27ec2ba87630b1e)) (q (w 0x1d7c57887650ac2 0x114c19c87550866 0x9601e8475004a 0x1d5401282cb0e9d) (w 0x13e403b4025807a 0xf40ed8754805b 0x5ec1ab87648067 0xf43aa87670162)))))) (q (q (q (q (q (w 0x943ac80330eae 0x15e4fd8766804b 0xf6427e863f1599 0x7c1ca868f0166) (w 0x32c27c848908f6 0x1d7c3b385a904da 0xc43ae80250eb6 0xa043a780330ec6)) (q (w 0x2c40c980d480ef 0x122401987510ebe 0x943ad80310eba 0x1d6401e87550ec6) (w 0xcc3ab805700ee 0x111400f402582b2 0x5044df8598803f 0xe240eb82bd09de))) (q (q (w 0x15242a984108067 0x16c4254403d8b32 0xeec1938a1a80af 0x147203bc039098a) (w 0x1e8402640098012 0x17742ed8861104e 0xd2c180805901a2 0x13619b80af0686)) (q (w 0x28a4026806f0695 0x10e403b800f07d2 0x89409884330012 0xc9c1dd8419117a) (w 0xe42d88057098a 0xae442f82548013 0x8843e78853104a 0x2bc1c687a9001f)))) (q (q (q (w 0xf413f838905b6 0xb0423a832714c6 0xf600480390b62 0x209c3d08b250dfd) (w 0x2bc0078ab10c16 0x9fc1c482db0af2 0x11344c9859f109e 0x2401e84c50246)) (q (w 0x16c416084750072 0x24027809e8013 0x260c5318a48801f 0x152c37f82b10212) (w 0x2140df85750572 0x16c44dc810d1336 0x145402082810062 0x24007835d00e2))) (q (q (w 0x3c1ae85b107e2 0x3c1ae809b0012 0x299a007c0090b62 0xb0423a87df08de) (w 0x9dc2a481010012 0xf6007844b0b62 0xf402e88bd06b1 0xc2c13b85870012)) (q (w 0x16c42258389085a 0x16c445e4009801e 0xd9a01ec00f0896 0xa54040404d82e6) (w 0x13456b844b0b62 0x3c22585b1007a 0x20ec49e40098012 0x189a007c4f90d0e))))) (q (q (q (q (w 0x233c1648545124a 0x17ca01ec2ab04fe 0x1361558271001e 0x1f742d383f71331) (w 0xc42068125009a 0x15442cc404d8aca 0x15e27285a70942 0xb04037c2470af9)) (q (w 0x22203bc5a902ca 0x15c0be83870782 0xe1a02bc72d09ca 0x20639685950112) (w 0xd32042c5a915ad 0x122c34881e10ec2 0xe8c09b84b312b2 0xe1c08b8081063a))) (q (q (w 0xf3c2ba854f010a 0x1dc02b851b0912 0x16a40b280310fae 0x3c312888080af) (w 0xc43eb87dd03e6 0x29bc4af400f8556 0x1b8c10d83cf0a8e 0x5c40f081f100b2)) (q (w 0x4942d3816502de 0x45c34085f28103 0x1e2402b80850102 0x1f5424481530012) (w 0x2061e780310fae 0x1adc22581cf0b35 0x15d42a4854d0102 0x1f5c3ea8023138e)))) (q (q (q (w 0x22d2011c5a70062 0x2240c8831f066a 0xe1c03b80570782 0x8c272817d0896) (w 0x1e242d3872d0556 0x1f5c0a981650012 0x10401240238062 0x1ba011c02300af)) (q (w 0x1de0b282c10b4e 0x1394250854b0ae9 0x1dc01187d30532 0xf402640818b4e) (w 0x5f421980370106 0x59401187d30532 0xc43eb807702a6 0x96c59740238102))) (q (q (w 0xd62011c023004a 0xdac228403d836e 0x2943c4404d86c2 0x3a011c5150046) (w 0x941fe878902a6 0x3e01180310fae 0x1de00781cd0af9 0x19640a483510d05)) (q (w 0x187c35186250d9e 0x1f5412a861b104e 0x4440e1813d043e 0x1f6406f835502a2) (w 0x1f7427c872d0f3e 0xaac0e680310fae 0x8c00785a90fa6 0x20603b85ab0f12)))))))) (q (q (q (q (q (q (w 0x1a7c041c659112d 0x181c410881f03de 0x11641a88461064a 0xb2443a848909f2) (w 0x49409e87d50556 0xc43eb879f0fb2 0x70c13f87d30f12 0x118432c871c810b)) (q (w 0x189431586870d46 0x122427c82ab0592 0x12842a5857a811f 0x1e7c3ec808f0faa) (w 0x2140e680310fae 0x9fc2c8872d049a 0x1e242d487d30102 0x1f7400780770b56))) (q (q (w 0x2dc55b40238046 0x1e2407786788103 0x3e007802307fa 0x41c37185cf10b1) (w 0x224c13f87b30e02 0x932011c5ad0896 0x218429a80bb0a12 0x1af435981e10baa)) (q (w 0xe1c1e0856b0d86 0x139400487890e5a 0x3c3ef827f0b5a 0x161c530803c810b) (w 0x1f040428a6d0aa2 0xba201ec0370b5a 0x15ac07e86b301d6 0x9fc39681070162)))) (q (q (q (w 0x112c3e083870866 0x1e24073800f0fbe 0x9fc00787df0012 0x2bcc3c44085807a) (w 0x23e00787df0012 0x1e2426980230049 0x8e00787df0012 0x28410483cd06b1)) (q (w 0x23c380810701fa 0x29b42c385890046 0x16b4396803d010a 0x86a011c00f0fbe) (w 0xcd439680fd040a 0x26644cb83870142 0x139401180210b5a 0x92010c00f0fbe))) (q (q (w 0xe2408840238312 0x21609e8024807b 0x1942047c1850049 0xcbc1f08b1104f2) (w 0x14e40ff8512812b 0xc43eb409b8a5e 0x2961e7831e8143 0x48205dcae90531)) (q (w 0x9405d86af0072 0xbfc57f86ad0816 0x2ee17689fb0f76 0x2ec272808710c5) (w 0x19f4043c2ff05da 0xd842d6809a8177 0xc6c1c583cf0cfa 0x102c17686e10072))))) (q (q (q (q (w 0x19f204dc0bb05f2 0x26e17c809b0032 0x12a05dc0090cf9 0x1042a4854d00de) (w 0x112c3a389f7138e 0xbb43a585ad00ba 0xbe405d809b0d56 0x12c0ed866c8097)) (q (w 0x2372025c09b0d56 0xe0423c406f88b2 0x6ac1ce806f06f2 0x1ab4244828f12a6) (w 0x207c18082ef0152 0x19dc35886870d66 0x1abc329856b0d76 0x1be17c86e10096))) (q (q (w 0x1d1c17689fb0e95 0x1be35582f900de 0x12c04dc45d0d5d 0x643a5404b80de) (w 0x26a025c2f90096 0x1d1c4fb854d13e6 0x12c17686ab067a 0xd5c3dd406f810e)) (q (w 0x76c05886ab13f6 0x19f4176806f0cda 0x2c44b7872880df 0x27ec3dd83570146) (w 0x21e33e804b05da 0x1d1c22e80410d5d 0x1bc04386ab067a 0x117421240418cfa)))) (q (q (q (w 0x19f417e804b0802 0x25ba037c04106d2 0xbb44fd87bb0c9a 0x1bc355867d0096) (w 0x27ec09087ba8097 0xdbc02583b705da 0x19f4020836906c6 0x1be0ed83048097)) (q (w 0x102043c3cf0195 0x8bc0704015802a 0x26e099840c8083 0x22200cc0190575) (w 0x13e40a740898b2a 0x2ee10380248153 0x92065c0d70049 0x84401240d183fa))) (q (q (w 0x37e109802481af 0x92070c2630049 0x1b401240e7842e 0x19e033802480db) (w 0x92076c13b0049 0x57401240ef82b6 0x40609c802481fb 0x92084c13f0049)) (q (w 0x734012406b80d6 0x4860bf8024821b 0x92091c1870049 0x5940b040258306) (w 0x4e60b281468263 0x91a09dc16504d1 0x6942e4413d82ca 0xaac46c8819027f)))))) (q (q (q (q (q (w 0x52604284a2828f 0x120a0a7c0e70069 0x16e403186f30216 0x1af42f280d9079e) (w 0x1fbc13a88170ad2 0x56613a8817029e 0x145c250854b0829 0x1ff20adc4a7062a)) (q (w 0x1e220aec80b0062 0x274038879913f6 0xa342308a0682c3 0x2974040882d0606) (w 0xb92040c0b10442 0xfbc025416581ce 0x123407283a106a6 0x39619685630c82))) (q (q (w 0x31a0b7c1e10049 0x29fa063c33101fa 0x15ea023c32f008e 0xae40cc4171821a) (w 0x78409141738ad2 0x8c59a808e82fb 0x2c0088014811f 0x4c00b804a8017)) (q (w 0x243c3400d801a 0x4e3068ad48023 0x5600580850112 0x128200bc12900c1) (w 0xd7a030c4ef0202 0xc0a3412992c6 0x5be0a5816e828f 0x5fe06b806d0045)))) (q (q (q (w 0x920c1c0d70dc5 0x1cfc2f7418581fa 0x62624682b0830f 0x2c176889d14e1) (w 0x64e0f988d88323 0x8a0ccc4470019 0x1c0a0cec06b0212 0x67e31787e7028e)) (q (w 0x69626784cb098d 0x69e56280950c69 0x15841f080ad1495 0x284c13a40ad8866) (w 0x4451800c8353 0x6ae070857c8003 0x6b63c5843d0f0d 0x6b20cac19504e9))) (q (q (w 0x6b655d80ad0da6 0x6520d8c0e10af1 0x69a056c1ad015a 0x27ac0cac00b07c2) (w 0x2b43f68433034f 0x205c05687ed0ae2 0x2440b40ad815a 0x2b455d81ad8f2e)) (q (w 0x158423a81a88367 0x2b605681b30353 0x2bc04083db127d 0x46e057811a8103) (w 0xea40d9c06d0761 0x46c59f84790de2 0x6d63f68813015a 0x12a0d3c1a70f9d))))) (q (w 0x4240d081b78082 0x1ec0b180250202 0x41406b809100fa 0x1fe437884bf0752) (w 0x2043878b3f08f2 0x202c056892b0236 0x12c00b0f72 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9445872508951267606732),(1,67),(2,262474421304599456974683562005),(4,16980385985),(5,163),(6,14631420108),(7,139104932773974),(8,1139534415010627648),(9,9445872508951535780004),(10,5192923329040936266926642786893864),(11,93695662184775037441318916),(12,1139543212245393596),(13,123709689479301),(14,4132534598802191327273),(15,9335065932723051700289),(16,9335137994716412035158),(17,828759099466383400),(18,344406966057345638808870555709530423337000),(20,1117018615964434484),(21,136354811519096),(22,13208976760489456230483),(23,16913473761),(24,2040039),(25,633901773121696923445282201652),(26,9298122889585092403252),(27,16175112405),(28,15101255893),(29,117112150016204),(30,9334921797192131969076),(32,1139516821147476115),(33,1139536064412590180),(35,1108003720128438407),(36,62871669612198455084646532),(37,9798992004),(38,123160135106767),(39,139102448984151),(40,15973802199),(42,1108003719927283858),(43,16711950376),(45,1819512527936544812),(46,139102516093015),(47,991251),(48,1139536614974136360),(51,9195020328),(52,131956026753228),(53,9195003944),(54,9731907624),(55,8121049175),(56,16711688304),(57,1157564208629350464),(59,9445872513348574822452),(63,1080990919531618510),(64,32040260898990309553750069),(65,4103490942438518049781845644519863777363345452),(66,125905154768936),(67,15101280465),(68,626470505813431943620986159156),(69,3969954641998704910119137469120925149614645252),(70,2398355975301677326344),(71,8486331026406911295528),(74,1139528917520539810),(76,16913187028),(77,1139537163924963430),(78,16107044928),(79,117661972242518),(80,136903559790678),(82,1139543212849668321),(83,1842008535035191302),(84,34155954888292308963631135),(85,207266062721089),(86,118205553811509),(89,7382507580),(90,62125158744081),(92,193521630584909),(93,106114751766568),(94,117107988783156),(95,117107988668468),(96,1040449725516734599),(98,113812608000135),(99,130857386958888),(100,9335065932723656384674),(101,95118829191208),(102,132506252222623),(103,479164097896708586432722261472236378857490),(104,106114751782952),(109,1031442526463115316),(111,132504104607784),(112,136902151184424),(113,623989487504988896526536442003),(114,1080990919531618450),(115,106115287646248),(117,15384998935372755279892),(118,90718635196456),(119,127005338427432),(120,846777896962129972),(121,117661972242516),(122,123708212650120),(123,1333121018260430853),(124,9335016377178527531072),(126,127004801294376),(134,136901613223976),(136,846777896961998900),(137,9335169517714511872120),(138,76473450376138055299530804),(139,1026942225304125638),(140,50583239548948),(141,2891829),(142,1441214007528095761),(143,20804157471),(144,6789194543930004275240),(145,828759099600601128),(147,18790817797),(148,2292174755704676234238833057022001),(149,131955623329879),(150,32519671573818461152192951072300793648017618124806),(151,34156213151735781605679149),(152,95668719894569),(153,1139537163924217958),(154,3557023764),(155,846774597487591476),(156,1026915284114505769),(157,136352328261673),(158,105565531840553),(159,36573917050359472655409201),(160,125905692565556),(161,125905155432500),(162,262472607952817576271285862406),(163,1441218408326111263),(164,1031448572635545640),(167,9298122889580863979560),(168,846777896022474804),(170,66528037625897),(172,9298244498320507273268),(173,614089594558483054609860649080),(174,8053940326),(175,136905707225152),(176,136896714555456),(178,77378373754336014173110312),(179,1396143375564218405),(181,1139533865389334624),(182,62129319714857),(183,738665108968112167),(184,136905706864680),(185,8121073695),(186,77380107905922524834791536),(187,9335137994714264125492),(188,4169401060402500108305),(189,139104932864215),(190,828753600028483624),(191,869295894159302696),(192,136904298913985),(193,7896075755588321345552),(194,8523188485757311442984),(195,500914421542397684542554080826645390147628),(196,139103724937421),(197,59485184138905808780496886024922054700),(198,14429708423),(199,1657386792661934125),(200,74357793311844454106284164),(201,1441214007527940127),(202,76473708666595985054752888),(203,1612356293946564646),(204,1139532216055480524),(205,8121016361),(206,1031425481549848616),(207,15975889261018542243905),(208,102266259734690),(209,13578406981846893895725),(210,25636462657),(211,76473708666595978813120596),(212,16711950551),(213,140754200043560),(214,136354542321728),(215,34156213174242234870497328),(216,1139547611432755240),(217,1040449725382402088),(218,614090803558130180676345307176),(219,9334921798840124227716),(221,60480052273190),(222,66528037625921),(223,495452588020768809),(224,131957302001805),(228,131955623403632),(231,103916265185332),(234,136354475212887),(236,224868919058473),(237,712789),(239,1333127614860394513),(241,175926222905385),(244,175926222889001),(245,1135039055613714473),(253,123159530176599),(257,101715899752500),(262,8121040961),(266,1121517267924459682),(268,1112492474402897972),(269,1139543212245655728),(270,77380587633869427217965266),(273,1657386792661942317),(276,136355548889175),(277,12550823988),(278,12013690932),(280,116556286443604),(281,123159665344608),(282,544997681681383465),(289,139100906020916),(290,5030473384961714991453310915715153),(292,9445872477611964604468),(293,16913473750),(294,1139514621251829812),(295,1022420481855488052),(299,93095737737042833294401586),(302,633901773785977887723682725940),(303,136902151184436),(306,117112082309172),(307,792315781208162599688567537729),(310,139104932864219),(311,549499634591449126),(313,229252201406490),(314,16913473632),(315,9445872513898734166068),(317,16846086279),(323,9298240002969432629444),(328,968389928965824646),(330,9445872508401713111253),(331,118211795263540),(332,1026874047126208553),(333,846777896961876020),(334,1139542661952872654),(337,1819630178432196649),(339,500914421684389410373760454653303683801132),(340,7637744768021773295752),(350,869299742987010207),(360,1333127614860410897),(363,1112492474402766900),(366,72543998745044592450879540),(376,32040223973969267557703684),(378,32039670540121858879045636),(379,170431214952489),(387,25636487227),(388,1139536614974136372),(391,135254360342663),(395,125909249073204),(396,4442325605485793215848562233057332),(400,6912925703),(402,279807395833728110513388732462),(409,118210788843667),(410,9445872508951535780027),(427,991252),(430,1139547059529613432),(431,15053020595190753755202),(445,8120868872),(447,125908511531129),(449,120960574447668),(451,9335065932723589333078),(452,139101174472756),(454,1139547610023649464),(462,196819494387791),(467,959370087072161844),(481,1139534415615606868),(483,127008962281605),(490,222659225337862),(492,108210888641608759284252750),(495,56494339993987394259689280865868955668),(501,886467830881747137868582928404),(503,13960265861),(519,176475978645535),(521,14430027926),(527,9194422310),(528,186923084324884),(535,125908847091925),(541,1139547610023633044),(563,7382655041),(569,262472305868972655100534734878),(576,1860047126156468231),(597,1040449722295509124),(602,544996034964144169),(607,1116968032187777040),(611,210014909087809),(616,139104933036225),(619,1085494519159070935),(632,1080994217999302828),(638,1612350795918622767),(651,9150553421901131186296),(652,1819512526996881452),(659,136352327442496),(670,175929444278289),(682,139104395993301),(686,136353670496320),(699,194069977014277),(706,1153060606586691772),(715,127008962699430),(734,108210888628097960200814670),(735,123158187925568),(736,186923486978116),(739,9335174030108284944436),(745,14430027955),(747,18858000422),(751,3449113),(753,3514649),(754,3547417),(758,32038969482772916761436166),(765,3547433),(766,277330608654923736974124138512),(768,1153045213624918161),(769,1819512527466643500),(771,59152937974807478921969944492704645156),(777,1157562007659872340),(783,3547447),(784,14942340130748496445506),(791,3547457),(794,9150553443342144798840),(798,3252551),(799,3318087),(800,130857387729111),(801,66527366225961),(802,3539065),(806,1220729),(808,981902929958592674),(810,1117025213370474616),(814,633901773380099976308758978748),(825,463906499908206633),(827,3514721),(831,1139533859148005463),(834,139104932864213),(835,3383655),(836,138553499295951),(837,170431214854175),(838,3481959),(839,24092983361),(849,3481969),(850,508963389520224297),(858,66524816064572),(859,1139534415078768788),(866,3375124),(873,139104932782273),(874,123709823377553),(879,9335065928322052685958),(883,5570371591),(885,135254359924883),(907,2941237),(921,131957436063921),(957,1387137825308483604),(991,238051180060713),(1018,77378373745326614956466321),(1037,169330495365156),(1039,3416421),(1043,3383607),(1045,4161183764),(1047,7637672709877039988872),(1048,1720442135448969278),(1051,544997681681383441),(1052,20804255797),(1053,3383679),(1055,18791178248),(1061,1157564209166024768),(1062,141303955062848),(1072,3416405),(1075,2398355985748044693524),(1084,549499632041312304),(1088,21475369008),(1089,8120705072),(1094,6510256196),(1098,1153060608666992819),(1099,262470492037476332793191841836),(1102,968383332164452484),(1104,16711868600),(1107,477902286077402023408285507729),(1108,60479716868155),(1109,13758939272),(1111,3416373),(1115,1108003719927292039),(1116,170428664791078),(1128,16912728161),(1130,125909249728676),(1132,175926222913567),(1138,3449129),(1141,1612350795918647337),(1143,228701170204689),(1147,136351857418281),(1150,14943123743887035875332),(1156,292768063391170577),(1157,175929444278313),(1162,1787965337157812228),(1163,1531274456545517588),(1166,117658348167254),(1168,14429528199),(1174,15503941847),(1175,20804059167),(1177,2293845),(1183,50583239802900),(1186,1139540462862303419),(1188,35738289045524),(1190,170428664692767),(1195,1040449722295435396),(1197,76171182104325591295041700),(1203,35738289045542),(1209,20805214270),(1220,12544204851622588293140),(1233,1612349146651205670),(1238,959381083127947397),(1240,9335174030109359071281),(1241,7932901679850289528979),(1243,14228299911),(1244,16979255381),(1246,170428664791071),(1250,17181909207),(1251,136905372737720),(1252,210014841978942),(1255,1585329197751640141),(1256,66528037314601),(1265,18790817799),(1266,197366498344998),(1267,123314603042287727034376258),(1269,136350046027873),(1270,1783483733065171010),(1274,1612349146651205673),(1277,139104932995287),(1281,15503909077),(1282,51509735027119074660946957828498800644),(1283,32039854985043497655459884),(1285,20804255763),(1287,207263780880446),(1292,1117010919383040102),(1295,15503909074),(1296,18791178293),(1298,139102516822221),(1299,1612350795918647366),(1300,135254360342735),(1302,210027525054511),(1305,153937332477957),(1313,1026937276561686660),(1314,202317723459632),(1317,120960709206164),(1320,1720442135448633391),(1323,132504439890055),(1334,9445872513900143747292),(1338,131957436039345),(1340,990912328840544404),(1341,139102919499972),(1358,140753663434912),(1360,8120885315),(1362,4362567700),(1367,9445872508951535943856),(1369,20804280370),(1371,32988906012692),(1373,532533),(1374,2293813),(1375,127008962683044),(1376,136905372737751),(1379,11363649242107862130708),(1383,139104932864184),(1386,1139543212245663908),(1387,140753663434972),(1388,991285),(1400,991317),(1404,153934379515921),(1408,4362510356),(1409,139103723774005),(1416,139102651064525),(1417,1153060607593439420),(1422,170431215026217),(1427,56630687875113),(1428,135805055565988),(1431,139104932995256),(1436,1657421977235603536),(1439,1585329197751697425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693040 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x209c50280271035 0x35e1ee828d115e 0x1fb44098025034d 0x20a080c817036a) (w 0x1a8c27e83070446 0x182c30786871076 0x62a041c48909f2 0xa9c41c410989fa)) (q (w 0x1a44343861f0d3a 0x8dc14682850212 0x13e411080af0106 0xd141d484590912) (w 0x18d43fc806b0626 0x118c387802b0ca2 0x200c3dc880b0816 0x113c00583951026))) (q (q (w 0x1f3a041c447053a 0x204c3f68083004a 0x1fc3fc40258202 0x1ee440580ad0102) (w 0x9450187cf009a 0x9640b81010fda 0x25432a83ef0c69 0x4d43878195088e)) (q (w 0x2aba026c00b015e 0x20423c87f90752 0x2b440587b90236 0xacc15b80d68103) (w 0x2adc49f85dd0bb6 0x2bc44680d51056 0x2043e740838442 0xb0403980df009a)))) (q (q (q (w 0x9601287ed102e 0xbd2026cabb0f2d 0xfec23c802706ee 0x218433d881b07ea) (w 0x2dc2ee85e5115e 0x96012804c804f 0x182c34388eb1431 0xac3fc8221158e)) (q (w 0x2064098025015e 0x9c43086e707e9 0x11844f381d90bba 0x2dc08d845908f2) (w 0x3ac2ee8a20804f 0x9c3e74095816e 0x9e056880b0f72 0x22bc4308917158d))) (q (q (w 0x1fb4013881281af 0x200a013c0250102 0xac3fc8a03003a 0x2c040138515004a) (w 0x23dc3fa401d815e 0x35c47740818016 0x6404087f90de2 0x2b405b809504fe)) (q (w 0x9440b80730f2e 0x27ac013801d0f9e 0xb0402640198fda 0x68200cc1ad0032) (w 0x2c15e401d8016 0x9e005824c804b 0x1942026c00b0dbd 0x2c45340738016))))) (q (q (q (q (w 0x25600589568103 0x85206bc00b0955 0x2c18c40eb8016 0x46e00581768203) (w 0xb72064c00b0191 0x2c04441358016 0x2e005889c8113 0x45a00ccabb0031)) (q (w 0x1c5c56340c98192 0x197c34883ea822f 0x3aa0b1c7bf02a6 0x15841f08a29053a) (w 0x1e44001808281d7 0xc43c780eb0f0e 0x6c43c585610362 0x3842bd40838ac2))) (q (q (w 0x6a404185610f32 0x20e05680191576 0x27d2070c06d01e9 0x16ac09e40eb822e) (w 0x3d62b0857b0aea 0x16f2075c22101d5 0x95c3468461090e 0x13e411082f70c36)) (q (w 0xacc3bd86030c7e 0x45e27c81bf056e 0x1fea0bbc82705ed 0x203c20580eb022e) (w 0x5dc30583e109f2 0x3ae0578031100a 0x3ac3e880b702c5 0xc407a880509f2)))) (q (q (q (w 0x20c00c80ad013a 0x27600c856102be 0x20c160813d1141 0x582041c09d0032) (w 0x6404185150816 0x240ea40199576 0x1e5c00c87df102e 0x120405388668107)) (q (w 0x47443c86250a7e 0x1b5204ec4f903ee 0x11bc3f6870f0896 0x2b637880a788ba) (w 0x18841af805b013a 0x1fe4097880b0f72 0x1f7c27c835d0056 0x1f7c23582890032))) (q (q (w 0xecc0d7409d8032 0x136c05386f103ee 0x274144802b0ff2 0x2c0c40184f906ba) (w 0x204c40b80190fbe 0x643ef84650106 0x205c2aa835c8057 0x1f7c22e87ed0107)) (q (w 0xae0158019013b 0x48a053c0bb0039 0x1f8205bc34b0e66 0xac00c80eb801e) (w 0x15242a6821c81eb 0x117407a41178aea 0xbdc42681aa823b 0xc43f285db104e)))))) (q (q (q (q (q (w 0x2bc5808abd0f16 0x45a057c02b023a 0x3c4dc80110896 0x11d413a85a90032) (w 0x3e55d80af0056 0x6653d80c50019 0x12a057c3bf0019 0x1e62035c06b00ce)) (q (w 0x16fa062c5a70b6a 0x3c07a851500e2 0x2894000411d8056 0x442ba844b0a9a) (w 0x3c062811d005e 0x76c07a40018056 0x2b52000cabb0002 0x9d2007ca6d0aa2))) (q (q (w 0x295c025402b965e 0x31618e83d3135a 0x207ac1331009 0x243c8400195b2) (w 0x133c265880f098e 0x4be0048788823b 0x1f82008c0110fa1 0x344053412f825e)) (q (w 0x4ce33f87ee814f 0x1f4a09ec44f0331 0x443e1415f825e 0xd2c1f4806a82c7) (w 0x158c49680870822 0xf2c0574177865a 0x62e03787d8815f 0x4208ec11d0fcd)))) (q (q (q (w 0x5ac0af8af100ba 0x65601087dc82d7 0x1e2206bc01b01ad 0x12a0bbc78f02ee) (w 0xc4c039818d0666 0xf845258405088e 0x24b419680d680e7 0x3941f48a2881af)) (q (w 0x1ca072c56300fe 0x203c10640739622 0xc4414381348333 0xc3a0d0c001091a) (w 0xf8418880db1652 0x1f840d3c001010a 0x10bc344807e8357 0xdc0f588050072))) (q (q (w 0x3d20d5c1ab0fc2 0x53c01b819b0342 0x6ac0cc87990816 0x62c10641998002) (w 0xe24073824e8317 0xfb446a818b01f2 0x40cc81a7010a 0xfb448580f88317)) (q (w 0x40207cc05d0fba 0x4f40068a790406 0x41406c8059105e 0x940ef80790dc6) (w 0x62418481250286 0x55407a848d157e 0x118c38080f90712 0x1af42fd85e50c5e))))) (q (q (q (q (w 0x62c01b87dd0ade 0xc440cc805d06fe 0x27440ca400d8002 0x340af87d30316) (w 0x360cc805d06fe 0xd2203cc00102e1 0xc4406d832f008e 0xa2023c0010ac2)) (q (w 0x11c006c001001a 0x2142d6800e8053 0xa4125400f8002 0x11740754047801a) (w 0xc44594857a81b3 0x34000810d010a 0x4121833481b7 0x54c05a86e481eb))) (q (q (w 0xc4409a8a7b015e 0xc422e87eb0fca 0x36c01b80010d0a 0x11c006802901d6) (w 0x9540a68518801b 0xc3108a0704b2 0xde4a2801c8053 0x2bc400687c90419)) (q (w 0x40068114808f 0x2bc400687870fa2 0x67406140af808e 0x544006801d01a2) (w 0x214078822b045a 0x93c030800101ce 0x21407387d10712 0x2452030c001001a)))) (q (q (q (w 0x49c4f189ed00be 0x1aec2f286770172 0x1e1c030856f0d7a 0x3400187c90f9a) (w 0x11e57880af008e 0x139456a855702b5 0x11743ef8085102e 0x223202fc0011026)) (q (w 0x11e423085fd06ee 0xaac4848459087a 0xa8c50588fc80c3 0x15dc317861f0bca) (w 0x202c02f80610cf6 0x10f4231870f0556 0x46a02fc00d0f9e 0x1e5c40988170002))) (q (q (w 0x1f3c058800300be 0x175a02fc047001a 0x99a030c0d50232 0x1794316867b139e) (w 0x2c423080d50bc6 0x343e7879708b2 0xe2440b40af9016 0x17041808149049e)) (q (w 0x1bc459f867110c2 0x1f3c073817f087a 0x2bc0008085001a 0x2be02f80470006) (w 0x2d600083170321 0x170451980b905e1 0x21842ef867708c2 0x116431386290c5a))))))) (q (q (q (q (q (q (w 0x12443cb81f31102 0x1f3c02f80af1016 0x18206dc047001a 0x2d207cc80302a6) (w 0x153c2ac855b045a 0x3e205ac0010a2a 0x343e7843d078e 0x13bc32e803281f3)) (q (w 0xe24006802505aa 0x12c04b80ff0002 0x3c44db80f90a2e 0xe2423a80b5026e) (w 0x1f7c0bc86f1020a 0x2c421e84630e1e 0xce000800d0f9e 0x1ec04bc1b70039))) (q (q (w 0x9428b810300fa 0x41401981410286 0x76c40b87df01b6 0x118c38781790de2) (w 0x343e780b1087a 0x4023805f015e 0x11e0c6804a8067 0x36202fc001062e)) (q (w 0x1ee0068613138a 0x129c295841f0699 0x22dc0258143062a 0x1bac000805f0aae) (w 0x20140a982ab11a2 0x22844fd89c5021a 0x76c07581610ac2 0xcc000803100f6)))) (q (q (q (w 0x3421e87cc80bf 0x3403087cc80f7 0x4340a9807b0162 0x1f340ed80eb1142) (w 0x40188801001a 0x8c202fc03300be 0x4342b2800d02da 0x43203dc0011142)) (q (w 0x2be00088a102da 0x19dc5058461019d 0x18a431688270bbe 0xaac44084590c4a) (w 0x1ec057815d03e6 0x42b288a1021a 0x2be22e87c080f7 0xcc02f807b01b1))) (q (q (w 0x76c075405f8006 0x97c45080ae80f7 0x343c38001001a 0x2bc450807a815f) (w 0x4019810d00be 0x2c421e8060816b 0x228412f878f02a6 0x1ec00080af0062)) (q (w 0x17c01980b5015e 0x17e00080f08067 0x97a030c0010221 0x409b40af8002) (w 0x33e0008150816b 0x73a05ec0010179 0x405f40d98002 0x36e0008202817f))))) (q (q (q (q (w 0x8aa078c0010459 0x41c440f98002 0x406000824881ff 0x972013c001004d) (w 0x413241038002 0x46600082988223 0x9da08dc0010535 0x414b41258002)) (q (w 0x4d600085c6824f 0xb5a09bc0010431 0x418b41418002 0x52600083828287) (w 0xd20a8c001074d 0x408a40358002 0x2260008088822b 0x212086c0010219))) (q (q (w 0x407340858002 0xf6000803c81cf 0x3b203bc00100ed 0x406540ed8002) (w 0x56600081588197 0x5920a7c001029d 0x400a415b8002 0x564c483f48003)) (q (w 0x340198af10f85 0x5864fd87ee82bb 0xcc3f5815d0fda 0x3401981fa82cb) (w 0x59601981650fa6 0x3c1e183c10001 0x600687d10b5a 0x3c00980890225)))) (q (q (q (w 0x2bc404288170b5a 0x5940008ac1079e 0x4040e9801c801f 0x16b407a80a50436) (w 0x4ec32188170027 0x2012052c2c11582 0x4ec05284d70026 0x59400782c11582)) (q (w 0x340278020814b 0x2940b2800d0132 0xaac0f08672809f 0x26e400082310436) (w 0x600680990042 0x2010c10d138d 0x60b280a5009e 0x13e38880090df5))) (q (q (w 0x4e3cc813b0025 0x334402868b0e21 0x1af430f80130012 0x59426b8ac10ad6) (w 0x2a72009c00f0002 0x2c457c86f10216 0x54c497861d0bc6 0x135c06688030e1e)) (q (w 0x16e4560800d0f9e 0x4c00780010f2e 0x1572007c1651582 0x4e006878700f6) (w 0x4c00680090131 0x60b28001001e 0x2052007c00d0392 0x3c009c81302f6)))))) (q (q (q (q (q (w 0x1e2007c00102ca 0x3409540a58ac2 0x6000800f0fba 0xcc0ae80a50fd9) (w 0x3364e88000801f 0x5b43f240f5801e 0xcc07a87ed0062 0x1f9207ac001001e)) (q (w 0x4060a581530b2e 0xe642a0801508e5 0x13e425a84b10842 0x19409840158d0e) (w 0xe9428581430092 0x1fc2cb81890742 0x543f2848d0c82 0x1c0c37280b1020a))) (q (q (w 0x17ec430892f05a2 0x1af435986b10c3e 0x428a80030ad6 0x102c3f3800d0f86) (w 0x3c08080f50f16 0x1fb2007c0330fde 0x1e2c3f7800f0da6 0x8ca007c03301ea)) (q (w 0x3e006800f0066 0x1f1a00ac10d0719 0x61a024c1bd15e2 0xf7c36d83ad031e) (w 0x102c21984410daa 0x2ca401640658842 0x1941fd83f50602 0x58c00184910162)))) (q (q (q (w 0x13e4019811d001a 0x1641bd402d8002 0x63401680e7011e 0xc1c4e4804f056e) (w 0x218404284f902e6 0x1ac441d86870d66 0x58c2b586b90d46 0x34000800f0092)) (q (w 0x24402402d8066 0x12401680658f1e 0xb60078001001a 0x1b5408382a9003d) (w 0x220425f86f103c2 0x7e00487970a7a 0x110418080b107f1 0x2364378812901c2))) (q (q (w 0x209c43086250a7a 0x160423889bd0c2e 0x202c18388310a7e 0x1e5c27c84670556) (w 0x5ba03fc8170012 0x14f446c894d097e 0x1fc367862f0c3e 0x1fe40b80090f2e)) (q (w 0x20ec418853f1565 0x7c047c625104e 0x1e5c155807f0e1e 0x1f3c40188170012) (w 0x4001800d005a 0x39400780a5010a 0x334016c0010a2a 0x1fc0aa806480ff))))) (q (q (q (q (w 0x196007802d0002 0x5b4401817b1009 0x194007802d0002 0x1fe13a8816805b) (w 0x9bc29f89e5032d 0x240bd8796819b 0xcc032802d00fe 0x374139402d801e)) (q (w 0x294429f88b88067 0x20ec41382ab029a 0xce141803280cb 0x428a80e50059) (w 0x1e3c0c08802805b 0x2bc400680f281bb 0x16a44ad40e1805a 0x15f42a58b29026e))) (q (q (w 0x343e7810d00f2 0x1ec1ae4079810a 0x38403c80858132 0x3c0008515001a) (w 0x6ec0084079805a 0x8c40a984f90133 0x2843ef40e5801a 0x1e404280e48143)) (q (w 0x384000800d001e 0x103c0c94001805a 0x1ac06d8184801b 0x3e0a484030096) (w 0x27ac23187090419 0xb423186fa805b 0x1e2c0cf8644805b 0x11a016c02d0fda)))) (q (q (q (w 0x6941064047824e 0x1e62b586b11076 0x1ce03980bd008d 0x220416481a5027d) (w 0x1af4358862f1076 0x1cc40b40858556 0x15aa06dc02d00f2 0x36c3e78085810a)) (q (w 0x2143ef40db8006 0x1e1a042c00301b6 0x2143c4879900e6 0x1cc3f7402d805a) (w 0x2f405f804a810b 0x3863ec820c81b7 0xa0c44b83031119 0x177c49940e58516))) (q (q (w 0x28b407240f38c52 0x20ec55280f3059a 0x2c423086c5104e 0x1fe43f682ab08b2) (w 0xc01680791016 0xb601685270002 0x4942ce85af09e1 0x104a072c00101fe)) (q (w 0x39c07f81510016 0x9ec07240f3824e 0x2ec065812081cb 0x43c17140bb81ce) (w 0xffc00e801901a2 0x174c13d814104fa 0x2ec00583e100aa 0x49c02580f300a6)))))))) (q (q (q (q (q (q (q (w 0x54422380e900d6 0x39403980e701fe 0x12c07980530176 0x3fc0a8806b024e) (w 0x16bc0ad400b81ce 0x33a00cc0ff01be 0x25cc01e401d81da 0xd5c35e80a30c3e)) (q (w 0x2c4400582a10ade 0x26ca005c8d101ce 0x11c07880bd01c6 0x512023c3e100e6) (w 0x14e2448a27073a 0x7602580bf0039 0x2e01680470015 0xf43e3855b0181))) (q (q (w 0x39c01f89b700a6 0x1f343cd87c90f8a 0x193406740478002 0x1934030405581da) (w 0x11c02a804b01e2 0x19dc08a87cd0172 0x1bfc35886bb0d0e 0x1f4407f84630ad6)) (q (w 0x2e01680e70016 0xd5c10f80a30079 0x1cc3814047823e 0x1af430f80e7008e) (w 0x54400e40478ad6 0x1f0c02387ee803b 0x464005c02d0016 0x280c3f240478002)))) (q (q (q (w 0x187c3e182b9163a 0x1c0a025c5690d7a 0x11c3e1804b010a 0x2ce4091400b8016) (w 0x19c06380fd09ee 0x2e578800a808f 0x32c275889500bd 0x39c2d78019004a)) (q (w 0x3bc04b401981fe 0x48c06580ed01fa 0x30a011c0e70046 0x3e4020803d0236) (w 0x2c3f0403d81fe 0x8c1da81828083 0x14c3eb806b008e 0x743ee803f0172))) (q (q (w 0x10407f801902a2 0x46407387d90f3e 0x1ac434387d3123a 0x1ae435186bb0cee) (w 0xb400587d50ad6 0x2e005809f0002 0x644f5401d902e 0x27ac3f640198fda)) (q (w 0x8e01188028083 0x27b425f863d07b2 0x1a1c33880b9167e 0x202c3dc865710c2) (w 0x11e00084610ff2 0x34c1ec80590045 0x19ec33785e50d0e 0x1052011c0010ff2))))) (q (q (q (q (w 0x9407d81b9026e 0x41404082450126 0x2cfc1d486f1097e 0x27b431e802308f2) (w 0x17041fa830307ae 0x1fe440587b9008e 0x1f7c23080a7087a 0x2c400080ff01ce)) (q (w 0x10403987cf007a 0x1f7c3f680191026 0x2c01680e7003a 0x400587ed0232) (w 0x2c07580a50017 0x400ec1190033 0x1b94031808c8047 0x2c0b087ea804b))) (q (q (w 0x1a9400c402d8046 0x8c3f287e3005a 0x66000800b0062 0x643c586d304e9) (w 0x1f4a005c00b0046 0x2e000800b003a 0x1e6200cc4eb0271 0x2a00ec79700ba)) (q (w 0x6405a402388ba 0x4f41de80890b32 0x6600081110806 0x1fea016c035102d) (w 0xd600087f90086 0x1342013c027006d 0x2f406240378206 0x54c00c8b27004a)))) (q (q (q (w 0x4342a4854d0a9e 0x1f94155802b0aea 0x4cc3f685a70062 0x6601187ef0016) (w 0x1fac00c80710f15 0x8c00581330fda 0x2524035817c8033 0x55c13f85ed02a2)) (q (w 0xc8408680b30296 0x1e8c35282ab019a 0x1f943f184f90fce 0x4cc3f680190062) (w 0x9600080230016 0x213407f80af006d 0x6428a80250f16 0x2c09987ef0fda))) (q (q (w 0x8c0fd80010046 0x32456b400b8016 0x42aa85ad079e 0x1e457880108033) (w 0x58a011c00b0072 0x382012c4750072 0xae01187890046 0x11d401582c102bd)) (q (w 0x132011c0230016 0x6403f402b81b6 0x66005802308ea 0x1f7a01bc1350f2d) (w 0x1fc2d6801900ee 0x66011800b08ea 0x287c04a89210521 0x2c0118012807b)))))) (q (q (q (q (q (w 0x15aa009c0190fba 0x157200cc0130156 0x39c0098019003a 0x5ac016801c8083) (w 0x2bc420584750022 0x4c00580410032 0x4c20580828033 0xd5a00cc0190016)) (q (w 0x2a8403786b50bda 0x15a435e85e513c6 0x7a41ea805a805b 0x278c550806f005a) (w 0x1af431781e30bca 0x6600c80130ad2 0x440b581590039 0x2c578840b08ea))) (q (q (w 0x272008c0190026 0x4600980110816 0x166a00cc00b0042 0xbc35b844b01b2) (w 0x271c2ba85490a9a 0x7600580110b66 0x26415589b112cd 0xbc03d809b02a6)) (q (w 0x6401880130816 0x4400583cf003a 0x1c401b802e8033 0x2c00880190aca) (w 0x4411480128023 0x10042c281748033 0x112c14a80d91626 0x642d48acf0876)))) (q (q (q (w 0xbc00080110016 0x4409580190016 0x4e0b680118026 0x6ca00cc0010fe2) (w 0x2c01c804907a2 0x51c368401d8022 0xe4024801d01ae 0x18bc008853d0016)) (q (w 0x1ac441d811d0d7a 0x8d400584750ad2 0x42200ec2ab0022 0x1a3c23388a908e2) (w 0x7c38788d903de 0x2c23a807f1016 0x4427c87f90912 0xaac008808f0002))) (q (q (w 0x6c01e8a42803f 0x200c196892d01ae 0x740058039003e 0x242c008401b8002) (w 0x177c07b808a803f 0x18a4413881f11ca 0x1f3c00f86250c4e 0x202c3fc800b0072)) (q (w 0x400881f30556 0x181a00dc01d0036 0x2acc0b48543148a 0x207c2ef86a3107e) (w 0x340198469104e 0x189c314862b00ca 0x2a40c987c70c4a 0x64001801103e6))))) (q (q (q (q (w 0x760098230801b 0x18a403185df107d 0x120c08388810dd2 0x7cc00580130e0e) (w 0x21c006801d0022 0x16a400a826d0072 0x2c2b28031005e 0x1f640a3400d8036)) (q (w 0x1f7c2b486bd0c5e 0x1a2009c00d01d6 0x1674013858700ea 0x2441c381c100fa) (w 0x9fc0f082a90126 0xf4428a86b5059a 0x41c2b486bd0c5e 0x4415588370dc6))) (q (q (w 0x1c04000800b001a 0x20dc371806d0026 0x4407587e10fbe 0x282009c2ab001a) (w 0x4c0f986a51106 0x400687d50022 0x1fec004878c801b 0x1406a40138002)) (q (w 0x440d1812f004a 0xc1c005800d0026 0x1acc40f86bd0bca 0x20ec08e86b90d46) (w 0x1ac434389a308ea 0x2c00680130ad2 0x16001801109f2 0x56005800d02ed)))) (q (q (q (w 0x20140b984f700a1 0x13a00dc00b0012 0x24402801b01ae 0x34002812f002a) (w 0x2c00681ad0016 0x2c006812f0352 0x13c30086da800b 0x187c2fd892f05a2)) (q (w 0x23ac0a980870d22 0x1b4c018826d01ba 0x8c03f81ad1096 0x44002812f08ea) (w 0x16005800d0026 0x1404096400d88d6 0x96412a800d008a 0x2a845058a0f1392))) (q (q (w 0x1af430f8799029e 0x119441d86b3103e 0xd400885690d62 0x102c03c816b0aca) (w 0x4e002800b08ea 0x124c24d854302cd 0x7b4235802906ee 0x119400885210a3e)) (q (w 0x168c0094015800a 0x5423583248037 0x4c15b82b30036 0x187c40f86a308ca) (w 0x53c35e86b30d72 0x1e40b587990ad2 0x1bc550800b08ea 0x1594002840b006a))))))) (q (q (q (q (w 0xc400c40138022 0x15c00080130ff2 0x4009800b0ff2 0x25240fb80ac8003) (w 0x122434784fd0bda 0x202c000800309f2 0xac01f80110556 0x560058013000a)) (q (w 0xe8401d8a75001d 0xcc4063834b1156 0x19c00380110a2a 0x13e400a80b2800f) (w 0xac0038803001f 0x112c0088013021a 0x3c00840078016 0xcc405b80c6801f))) (q (q (w 0x19c008851501fa 0x540078802802b 0x2c0038acf0056 0x11d4009807f0026) (w 0x16a408b40078016 0x112c00885150276 0x5c303400f8016 0x119407b8543044e)) (q (w 0x207c4728ab3001a 0x189c314814d104e 0xaac44089670c4a 0x140078acf1016) (w 0x2c16080030026 0x4400381f30002 0x4c005847500fe 0x11d41ae807e8003)))) (q (q (w 0x4c002840b0016 0x2b3c03f40038002 0x434009800b08ea 0x76c00e40038006) (w 0x4c00280010006 0x6b40868ace8003 0x4c005847500fe 0x3c56740038002)) (q (w 0x1fc0d681630012 0x14005847503b6 0x180010026 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h11 h12 h14 h16 h27 h28 h36 h44 h47 h52 h58 h59 h62 h63 h64 h100 h108 h116 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4150,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1216,(R (R Z2164 u108 108) u122 122),Z3521⟩,⟨Z336,Z1501,(R Z2485 u111 111),Z3776⟩,⟨(R Z774 u111 111),Z1712,(R u63 Z2815 63),Z3971⟩,⟨(R Z1037 u116 116),(R u37 Z1913 37),(R u63 (R u57 Z3117 57) 63),(R Z4048 u62 62)⟩⟩,⟨⟨(R u1 Z39 1),(R u57 (R u27 Z1239 27) 57),(R u47 (R u37 Z2287 37) 47),Z3591⟩,⟨Z455,Z1553,(R (R Z2589 u116 116) u122 122),Z3828⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,(R (R Z2881 u52 52) u64 64),Z3990⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R u63 (R u47 Z3227 47) 63),Z4084⟩⟩,⟨⟨(R u1 Z91 1),Z1326,(R u14 Z2347 14),Z3651⟩,⟨(R (R Z506 u76 76) u78 78),Z1606,(R Z2644 u116 116),Z3868⟩,⟨Z927,(R u100 Z1851 100),(R u57 Z2926 57),Z4009⟩,⟨(R u85 Z1112 85),Z2045,Z3318,Z4114⟩⟩,⟨⟨(R u12 Z155 12),Z1435,(R u63 (R u47 Z2390 47) 63),Z3716⟩,⟨Z656,Z1651,(R Z2777 u62 62),Z3907⟩,⟨(R Z983 u91 91),(R u101 Z1889 101),(R u121 Z3028 121),Z4029⟩,⟨Z1182,(R u121 Z2093 121),Z3436,(R Z4131 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4155,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1221,(R (R Z2169 u108 108) u122 122),Z3546⟩,⟨(R Z379 u16 16),(R u14 Z1512 14),(R u57 Z2490 57),Z3786⟩,⟨Z813,(R Z1735 u36 36),Z2842,Z3975⟩,⟨(R Z1041 u116 116),(R u101 Z1936 101),(R u121 Z3138 121),Z4069⟩⟩,⟨⟨(R u65 Z62 65),(R u57 (R u27 Z1251 27) 57),(R u101 Z2310 101),Z3616⟩,⟨(R u12 Z463 12),(R u27 Z1559 27),Z2594,Z3833⟩,⟨Z896,(R u100 Z1797 100),Z2893,Z3996⟩,⟨(R u21 Z1080 21),Z2011,Z3302,Z4088⟩⟩,⟨⟨(R u65 Z117 65),(R Z1337 u122 122),Z2366,Z3668⟩,⟨Z551,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3882⟩,⟨Z933,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2935 121),(R Z4013 u62 62)⟩,⟨(R u21 Z1133 21),(R u100 Z2049 100),Z3327,Z4118⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1445 u76 76) u91 91),(R u63 (R u47 Z2398 47) 63),Z3724⟩,⟨(R (R Z666 u69 69) u78 78),Z1656,Z2793,Z3911⟩,⟨Z992,(R u101 Z1894 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4035⟩,⟨Z1193,(R u121 Z2106 121),Z3447,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4159 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1225,(R (R Z2217 u108 108) u111 111),Z3569⟩,⟨Z404,Z1530,Z2541,Z3792⟩,⟨(R (R Z829 u76 76) u78 78),(R u100 Z1752 100),(R Z2856 u127 127),(R Z3979 u62 62)⟩,⟨(R u85 Z1060 85),(R u101 Z1941 101),Z3199,Z4073⟩⟩,⟨⟨(R u65 Z66 65),Z1288,(R Z2325 u111 111),Z3620⟩,⟨(R u14 (R u12 Z472 12) 14),(R u27 Z1565 27),(R (R Z2616 u52 52) u59 59),Z3858⟩,⟨Z903,(R u100 Z1801 100),(R Z2907 u116 116),Z4000⟩,⟨(R u85 Z1103 85),Z2026,Z3306,Z4092⟩⟩,⟨⟨(R u65 Z127 65),(R u27 Z1352 27),(R Z2377 u78 78),Z3691⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z1634,(R u101 (R u85 Z2736 85) 101),Z3897⟩,⟨(R u27 Z944 27),(R u37 Z1874 37),(R u121 Z2939 121),Z4020⟩,⟨(R u85 Z1157 85),(R u100 Z2055 100),Z3335,(R Z4122 u62 62)⟩⟩,⟨⟨(R u14 Z258 14),(R u21 Z1458 21),(R u63 (R u47 Z2402 47) 63),Z3759⟩,⟨(R (R u14 Z694 14) u16 16),(R u37 (R u1 Z1666 1) 37),Z2802,Z3915⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1901 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4040⟩,⟨Z1199,Z2135,Z3496,Z4141⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1230,(R (R Z2221 u108 108) u111 111),Z3575⟩,⟨(R u65 Z443 65),Z1541,(R Z2566 u58 58),Z3817⟩,⟨(R u21 (R u1 Z847 1) 21),Z1758,Z2863,Z3984⟩,⟨(R u85 Z1065 85),(R u47 (R u37 Z1969 37) 47),(R Z3206 u122 122),(R Z4077 u62 62)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1312 u28 28) u58 58),(R u14 Z2336 14),Z3641⟩,⟨(R u14 Z476 14),(R u63 (R u27 Z1572 27) 63),Z2636,Z3862⟩,⟨Z922,Z1811,(R Z2911 u116 116),Z4004⟩,⟨(R u85 Z1108 85),(R Z2034 u36 36),Z3310,Z4097⟩⟩,⟨⟨Z141,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R u63 (R u47 Z2385 47) 63),Z3708⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z1643,Z2753,Z3901⟩,⟨(R u27 Z956 27),(R u37 Z1879 37),(R u121 Z2943 121),Z4025⟩,⟨(R u85 Z1168 85),(R u57 Z2067 57),Z3399,Z4127⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u85 Z1490 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3763⟩,⟨Z751,(R u101 (R u65 Z1692 65) 101),(R u63 Z2811 63),Z3964⟩,⟨Z1023,(R u37 Z1908 37),(R (R Z3101 u108 108) u122 122),Z4044⟩,⟨Z1203,(R Z2142 u58 58),Z3512,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4151,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1217,(R (R Z2166 u108 108) u122 122),Z3524⟩,⟨Z343,(R u14 Z1503 14),(R (R Z2486 u108 108) u111 111),Z3780⟩,⟨(R Z775 u111 111),Z1729,Z2829,Z3972⟩,⟨(R Z1038 u116 116),(R u101 Z1932 101),(R u63 (R u57 Z3118 57) 63),Z4065⟩⟩,⟨⟨(R u1 Z43 1),(R u57 Z1242 57),(R u47 (R u37 Z2290 37) 47),Z3613⟩,⟨Z459,(R u27 Z1554 27),(R (R Z2591 u116 116) u122 122),Z3829⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1787 u36 36),(R Z2883 u64 64),Z3991⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),(R u63 (R u47 Z3231 47) 63),Z4085⟩⟩,⟨⟨(R u1 Z92 1),Z1328,Z2356,Z3661⟩,⟨(R (R Z507 u76 76) u78 78),Z1608,(R Z2645 u116 116),Z3875⟩,⟨Z929,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u57 Z2927 57),Z4010⟩,⟨Z1129,Z2046,Z3321,Z4115⟩⟩,⟨⟨(R u12 Z158 12),Z1438,(R u63 (R u47 Z2392 47) 63),Z3718⟩,⟨Z657,Z1653,(R Z2778 u62 62),Z3908⟩,⟨(R Z988 u91 91),(R u101 Z1890 101),(R u121 Z3039 121),Z4030⟩,⟨Z1187,(R u121 Z2096 121),Z3437,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1222,Z2170,Z3563⟩,⟨Z401,(R u14 Z1514 14),Z2511,Z3787⟩,⟨Z823,(R u100 Z1749 100),Z2851,Z3976⟩,⟨(R u21 Z1044 21),(R u101 Z1937 101),(R u121 Z3150 121),Z4070⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1268 121),(R u101 Z2311 101),Z3617⟩,⟨(R u14 Z465 14),(R u63 (R u27 Z1560 27) 63),Z2610,Z3835⟩,⟨Z898,(R u100 Z1798 100),Z2899,Z3997⟩,⟨(R u21 Z1083 21),Z2019,Z3303,Z4089⟩⟩,⟨⟨(R u65 Z118 65),(R Z1338 u122 122),Z2367,Z3670⟩,⟨Z556,(R (R Z1630 u16 16) u64 64),(R u37 (R u21 Z2716 21) 37),Z3883⟩,⟨Z936,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2936 121),(R Z4014 u62 62)⟩,⟨(R u21 Z1142 21),(R u100 Z2050 100),Z3328,Z4119⟩⟩,⟨⟨(R u100 Z183 100),Z1447,(R u63 (R u47 Z2399 47) 63),Z3752⟩,⟨(R (R Z669 u69 69) u78 78),Z1657,Z2794,Z3912⟩,⟨Z995,(R u101 Z1895 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4036⟩,⟨Z1194,(R u121 Z2109 121),Z3452,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4162,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1226,(R (R Z2218 u108 108) u111 111),Z3570⟩,⟨Z405,Z1533,(R (R Z2562 u52 52) u58 58),Z3810⟩,⟨Z830,(R u100 Z1753 100),(R Z2858 u127 127),Z3981⟩,⟨(R u85 Z1061 85),Z1957,Z3200,Z4074⟩⟩,⟨⟨(R u65 Z67 65),Z1293,Z2329,Z3632⟩,⟨(R u12 Z473 12),(R u63 (R u27 Z1566 27) 63),(R (R Z2618 u52 52) u59 59),Z3859⟩,⟨Z904,Z1808,(R Z2908 u116 116),Z4001⟩,⟨(R u85 Z1105 85),Z2027,Z3307,Z4093⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2378 u78 78),Z3694⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z1637,(R u101 (R u85 Z2742 85) 101),Z3898⟩,⟨(R u27 Z945 27),(R u37 Z1875 37),(R u121 Z2940 121),Z4021⟩,⟨(R u85 Z1159 85),(R u100 Z2056 100),Z3337,Z4124⟩⟩,⟨⟨(R u14 Z262 14),Z1470,(R u47 Z2404 47),Z3760⟩,⟨(R (R u14 Z695 14) u16 16),(R u37 (R u1 Z1672 1) 37),Z2803,(R Z3916 u62 62)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),Z3085,Z4041⟩,⟨Z1200,(R (R Z2138 u44 44) u58 58),Z3508,Z4142⟩⟩⟩,⟨⟨⟨Z35,Z1231,(R Z2222 u111 111),Z3577⟩,⟨(R u65 Z447 65),Z1544,(R (R Z2567 u52 52) u58 58),Z3820⟩,⟨(R u21 (R u1 Z849 1) 21),Z1763,Z2869,Z3987⟩,⟨(R u85 Z1066 85),(R u37 Z1970 37),(R Z3207 u122 122),Z4081⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1314 u28 28) u58 58),Z2340,Z3644⟩,⟨(R u14 Z478 14),Z1582,(R Z2641 u116 116),Z3863⟩,⟨Z923,Z1817,(R u57 Z2923 57),Z4006⟩,⟨(R u85 Z1109 85),(R u100 Z2042 100),(R Z3314 u127 127),Z4098⟩⟩,⟨⟨(R u12 Z146 12),(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u47 Z2387 47),Z3712⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1644,Z2765,Z3903⟩,⟨Z969,(R u37 Z1882 37),(R u121 Z2944 121),Z4026⟩,⟨(R u85 Z1170 85),(R u57 Z2070 57),Z3432,Z4128⟩⟩,⟨⟨Z331,(R u85 Z1493 85),(R (R Z2482 u108 108) u111 111),Z3764⟩,⟨Z767,(R u101 (R u65 Z1698 65) 101),Z2812,Z3966⟩,⟨Z1027,(R u37 Z1909 37),(R (R (R Z3102 u108 108) u116 116) u122 122),Z4045⟩,⟨Z1206,(R (R Z2143 u44 44) u58 58),Z3515,(R Z4146 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4152 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1218,(R (R Z2167 u108 108) u122 122),Z3525⟩,⟨Z346,(R u14 Z1506 14),(R Z2487 u108 108),Z3783⟩,⟨Z811,Z1732,Z2838,Z3973⟩,⟨(R Z1039 u116 116),(R u101 Z1933 101),(R u57 Z3124 57),Z4066⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1245 57),(R u47 (R u37 Z2291 37) 47),Z3614⟩,⟨(R u14 (R u12 Z460 12) 14),(R u63 Z1557 63),(R Z2592 u122 122),Z3830⟩,⟨Z883,(R Z1788 u36 36),(R (R Z2884 u52 52) u64 64),Z3992⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4086⟩⟩,⟨⟨(R u1 Z104 1),Z1331,Z2358,Z3663⟩,⟨(R (R Z508 u76 76) u78 78),(R (R Z1627 u16 16) u28 28),Z2646,Z3880⟩,⟨Z930,(R (R u100 Z1866 100) u108 108),(R u57 Z2928 57),Z4011⟩,⟨(R u21 Z1130 21),Z2047,Z3322,Z4116⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1441 u76 76) u91 91),(R u63 (R u47 Z2394 47) 63),Z3721⟩,⟨Z660,Z1654,Z2790,Z3909⟩,⟨Z989,(R u101 Z1891 101),Z3052,Z4031⟩,⟨Z1189,(R u121 Z2100 121),Z3439,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4157,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1223,(R u47 Z2181 47),Z3564⟩,⟨Z402,(R u14 Z1517 14),(R u121 Z2516 121),Z3789⟩,⟨(R (R Z824 u76 76) u78 78),(R u100 Z1750 100),(R Z2853 u127 127),Z3977⟩,⟨(R u21 Z1057 21),(R u101 Z1938 101),Z3186,Z4071⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1271 121),(R u101 Z2320 101),Z3618⟩,⟨(R u14 (R u12 Z470 12) 14),(R u63 Z1562 63),Z2613,Z3841⟩,⟨Z899,(R u100 Z1799 100),Z2901,Z3998⟩,⟨(R u21 Z1085 21),Z2021,Z3304,Z4090⟩⟩,⟨⟨(R u65 Z125 65),(R Z1339 u122 122),Z2369,Z3689⟩,⟨(R (R Z559 u76 76) u91 91),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3884⟩,⟨(R u27 Z941 27),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2937 121),Z4017⟩,⟨(R u21 Z1144 21),Z2051,Z3331,Z4120⟩⟩,⟨⟨(R u100 Z186 100),(R u21 Z1449 21),(R u47 Z2400 47),Z3756⟩,⟨(R u14 Z689 14),Z1658,Z2796,Z3913⟩,⟨Z1001,(R u101 Z1896 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4037⟩,⟨Z1195,Z2117,Z3458,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4163 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1228,(R (R Z2219 u108 108) u111 111),Z3572⟩,⟨(R u65 Z434 65),Z1537,(R (R Z2563 u52 52) u58 58),Z3811⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1754 100),Z2859,Z3982⟩,⟨(R u85 Z1062 85),Z1958,Z3204,Z4075⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1310 u28 28) u58 58),Z2330,Z3633⟩,⟨(R u12 Z474 12),(R u27 Z1570 27),(R (R Z2619 u52 52) u59 59),Z3860⟩,⟨Z906,Z1809,Z2909,Z4002⟩,⟨(R u85 Z1106 85),Z2031,Z3308,Z4095⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R Z2379 u78 78),Z3696⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z1639,(R u101 (R u85 Z2745 85) 101),Z3899⟩,⟨Z946,(R u37 Z1876 37),(R u121 Z2941 121),Z4023⟩,⟨(R u85 Z1166 85),Z2057,Z3339,Z4125⟩⟩,⟨⟨Z289,(R u85 Z1481 85),Z2435,Z3761⟩,⟨(R (R u14 Z697 14) u16 16),(R u37 (R u1 Z1677 1) 37),Z2804,Z3961⟩,⟨(R (R Z1015 u28 28) u52 52),Z1905,(R (R (R Z3099 u108 108) u116 116) u122 122),Z4042⟩,⟨Z1201,(R (R Z2140 u44 44) u58 58),Z3509,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1232,Z2276,Z3578⟩,⟨(R u65 Z449 65),(R Z1547 u78 78),Z2586,Z3826⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,Z2875,Z3988⟩,⟨(R u85 Z1068 85),(R u47 (R u37 Z1972 37) 47),(R Z3209 u122 122),Z4082⟩⟩,⟨⟨Z87,Z1316,(R u14 Z2342 14),Z3645⟩,⟨Z495,Z1587,(R Z2642 u116 116),Z3864⟩,⟨Z924,(R u100 Z1845 100),(R u57 Z2924 57),Z4007⟩,⟨(R u85 Z1110 85),(R u100 Z2043 100),(R Z3315 u127 127),(R Z4099 u62 62)⟩⟩,⟨⟨(R u12 Z149 12),Z1431,(R u63 (R u47 Z2388 47) 63),Z3713⟩,⟨(R u14 Z621 14),Z1645,Z2766,Z3904⟩,⟨Z972,(R u37 Z1885 37),(R (R u121 Z2945 121) u122 122),Z4027⟩,⟨(R u85 Z1171 85),(R u57 Z2074 57),Z3433,Z4129⟩⟩,⟨⟨Z334,Z1496,(R (R Z2483 u108 108) u111 111),Z3774⟩,⟨(R Z772 u111 111),(R u101 (R u65 Z1703 65) 101),Z2813,Z3967⟩,⟨Z1029,(R u37 Z1910 37),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4046⟩,⟨Z1213,Z2148,Z3517,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4154,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1219,(R Z2168 u122 122),Z3545⟩,⟨(R Z349 u69 69),Z1511,Z2488,Z3784⟩,⟨Z812,(R Z1734 u36 36),Z2839,Z3974⟩,⟨(R Z1040 u116 116),(R u101 Z1934 101),(R u121 Z3137 121),Z4068⟩⟩,⟨⟨(R u1 Z45 1),(R u57 (R u27 Z1248 27) 57),(R u101 Z2307 101),Z3615⟩,⟨(R u12 Z462 12),(R u27 Z1558 27),(R (R Z2593 u116 116) u122 122),Z3832⟩,⟨Z894,(R u100 Z1796 100),(R (R Z2885 u52 52) u64 64),Z3995⟩,⟨(R u21 Z1079 21),(R Z2009 u111 111),Z3301,Z4087⟩⟩,⟨⟨(R u65 Z116 65),(R Z1336 u122 122),Z2361,Z3665⟩,⟨(R (R Z511 u76 76) u78 78),(R (R Z1628 u28 28) u64 64),Z2700,Z3881⟩,⟨Z932,(R (R u100 Z1867 100) u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4012⟩,⟨(R u21 Z1131 21),(R u100 Z2048 100),Z3325,Z4117⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1444 u76 76) u91 91),(R u47 Z2395 47),Z3722⟩,⟨(R (R Z665 u69 69) u78 78),Z1655,Z2791,Z3910⟩,⟨Z990,(R u101 Z1892 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4032 u62 62)⟩,⟨Z1191,(R u121 Z2102 121),Z3445,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4158 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3568⟩,⟨Z403,Z1527,Z2537,Z3791⟩,⟨(R (R Z825 u76 76) u78 78),(R u100 Z1751 100),(R Z2854 u127 127),Z3978⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),Z3198,Z4072⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1280 121),(R u101 Z2322 101),Z3619⟩,⟨(R u14 (R u12 Z471 12) 14),(R u63 Z1563 63),(R (R Z2615 u52 52) u59 59),Z3854⟩,⟨Z901,(R u100 Z1800 100),(R Z2906 u116 116),Z3999⟩,⟨(R u21 Z1086 21),Z2025,Z3305,Z4091⟩⟩,⟨⟨(R u65 Z126 65),(R Z1340 u122 122),Z2372,Z3690⟩,⟨(R (R Z562 u76 76) u91 91),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3886⟩,⟨Z943,(R u37 Z1873 37),(R u121 Z2938 121),Z4019⟩,⟨(R u85 Z1156 85),(R u100 Z2054 100),Z3333,Z4121⟩⟩,⟨⟨(R Z188 u76 76),(R u21 Z1452 21),(R u63 (R u47 Z2401 47) 63),Z3758⟩,⟨(R (R u14 Z693 14) u16 16),Z1659,Z2797,Z3914⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1898 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4039⟩,⟨Z1197,Z2122,Z3488,(R Z4139 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4165 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1229,(R Z2220 u108 108),Z3574⟩,⟨(R u65 Z437 65),Z1539,(R (R Z2565 u52 52) u58 58),Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),Z1755,Z2862,Z3983⟩,⟨(R u85 Z1064 85),(R u47 (R u37 Z1960 37) 47),(R Z3205 u122 122),Z4076⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1311 u28 28) u58 58),(R u14 Z2333 14),Z3635⟩,⟨(R u12 Z475 12),(R u63 (R u27 Z1571 27) 63),(R Z2620 u59 59),Z3861⟩,⟨Z920,Z1810,(R Z2910 u116 116),Z4003⟩,⟨(R u85 Z1107 85),(R Z2033 u36 36),Z3309,Z4096⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R Z2381 u78 78),Z3707⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z1641,(R u101 (R u85 Z2746 85) 101),Z3900⟩,⟨(R u27 Z954 27),(R u37 Z1878 37),(R u121 Z2942 121),Z4024⟩,⟨(R u85 Z1167 85),Z2064,Z3341,Z4126⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u85 Z1487 85),(R u47 Z2437 47),Z3762⟩,⟨(R u47 Z740 47),(R u37 (R u1 Z1678 1) 37),Z2806,Z3963⟩,⟨Z1017,(R u37 Z1906 37),(R (R Z3100 u116 116) u122 122),Z4043⟩,⟨Z1202,(R (R Z2141 u44 44) u58 58),Z3510,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1235,(R u47 (R u37 Z2278 37) 47),Z3579⟩,⟨(R u65 Z450 65),(R Z1550 u78 78),(R (R Z2588 u116 116) u122 122),Z3827⟩,⟨(R u85 (R u65 Z868 65) 85),Z1782,(R (R Z2880 u52 52) u64 64),Z3989⟩,⟨(R u85 Z1069 85),(R u101 Z1985 101),(R Z3210 u122 122),Z4083⟩⟩,⟨⟨Z88,Z1325,(R u14 Z2344 14),Z3649⟩,⟨Z505,(R (R Z1601 u91 91) u127 127),(R Z2643 u116 116),Z3866⟩,⟨Z925,(R u100 Z1848 100),(R u57 Z2925 57),Z4008⟩,⟨(R u85 Z1111 85),(R u100 Z2044 100),Z3317,(R Z4100 u62 62)⟩⟩,⟨⟨(R u12 Z152 12),Z1433,(R u47 Z2389 47),Z3715⟩,⟨(R Z644 u5 5),Z1650,Z2769,Z3905⟩,⟨Z981,(R u37 (R Z1888 u5 5) 37),(R u121 Z3027 121),Z4028⟩,⟨Z1180,(R u57 Z2083 57),Z3434,Z4130⟩⟩,⟨⟨Z335,Z1500,(R (R Z2484 u108 108) u111 111),Z3775⟩,⟨(R Z773 u111 111),(R u101 (R u65 Z1704 65) 101),(R u63 Z2814 63),Z3970⟩,⟨Z1036,(R u37 Z1911 37),Z3105,Z4047⟩,⟨Z1215,Z2161,Z3519,Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
