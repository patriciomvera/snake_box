import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2732114 : Store4 := (node (node (node (node (node (lf 1106053) (lf 14027432133) (lf 1106053) (lf 1106053)) (node (lf 10268893319) (lf 123710025162959) (lf 10268893319) (lf 10268893319)) (node (lf 1433773) (lf 999474) (lf 1433773) (lf 1433773)) (node (lf 1548349) (lf 117658213859356) (lf 1548349) (lf 1548349))) (node (node (lf 1122313) (lf 15101206733) (lf 1122313) (lf 1122313)) (node (lf 7969822190145161576596) (lf 15504023779) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7449485359) (lf 17181917420) (lf 7449485359) (lf 7449485359)) (node (lf 8523341871) (lf 1884262) (lf 8523341871) (lf 8523341871))) (node (node (lf 918828892453707908) (lf 972894631594852500) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517145063557) (lf 15638257893) (lf 99517145063557) (lf 99517145063557)) (node (lf 1466419) (lf 2105569) (lf 1466419) (lf 1466419)) (lf 954875284611965060)) (node (node (lf 99516071190675) (lf 119311441666201) (lf 99516071190675) (lf 99516071190675)) (node (lf 1384489) (lf 1957999) (lf 1384489) (lf 1384489)) (node (lf 104465954128022) (lf 3252619) (lf 104465954128022) (lf 104465954128022)) (lf 598024))) (node (node (node (lf 10000343173) (lf 14966989007) (lf 10000343173) (lf 10000343173)) (node (lf 14429642887) (lf 140202699579599) (lf 14429642887) (lf 14429642887)) (node (lf 3288703013) (lf 1859795) (lf 3288703013) (lf 3288703013)) (node (lf 11658617006051033448476) (lf 1376296) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 40134926082057) (lf 14430150867) (lf 40134926082057) (lf 40134926082057)) (node (lf 102265051635858) (lf 130307497681061) (lf 102265051635858) (lf 102265051635858)) (node (lf 12819226791) (lf 17181802684) (lf 12819226791) (lf 12819226791)) (node (lf 139650796044462) (lf 123159530176596) (lf 139650796044462) (lf 139650796044462))) (node (node (lf 7674638247921714299016) (lf 770135) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 125906229436549) (lf 15638241481) (lf 125906229436549) (lf 125906229436549)) (node (lf 1466515) (lf 3227943) (lf 1466515) (lf 1466515)) (lf 118211393167559)) (node (node (lf 86321931657349) (lf 123709622395033) (lf 86321931657349) (lf 86321931657349)) (node (lf 26940786647049) (lf 16040911023) (lf 26940786647049) (lf 26940786647049)) (node (lf 12416622761) (lf 125353990062096) (lf 12416622761) (lf 12416622761)) (lf 128106595147913))) (node (node (node (lf 11074183301) (lf 16040845519) (lf 11074183301) (lf 11074183301)) (node (lf 1677885448) (lf 6510329948) (lf 1677885448) (lf 1677885448)) (node (lf 11879686309) (lf 2056315) (lf 11879686309) (lf 11879686309)) (node (lf 103915996946589) (lf 109963242962996) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 84122371432581) (lf 14430134419) (lf 84122371432581) (lf 84122371432581)) (node (lf 123705863938201) (lf 1044961022799544484) (lf 123705863938201) (lf 123705863938201)) (node (lf 1450033) (lf 69826371108926) (lf 1450033) (lf 1450033)) (node (lf 507952) (lf 126458199326806) (lf 507952) (lf 507952))) (node (node (lf 14161191059) (lf 999917878962176198) (lf 14161191059) (lf 14161191059)) (node (lf 1368103) (lf 24428519468) (lf 1368103) (lf 1368103)) (node (lf 32988905898004) (lf 3326251) (lf 32988905898004) (lf 32988905898004)) (lf 118211393151111)) (node (node (lf 117108257235077) (lf 53332555767837) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716705222821) (lf 140203773452495) (lf 101716705222821) (lf 101716705222821)) (node (lf 4228358203) (lf 1245208) (lf 4228358203) (lf 4228358203)) (lf 7969930299079227113608))) (node (node (node (lf 11208302727) (lf 123709085573321) (lf 11208302727) (lf 11208302727)) (node (lf 101715094446217) (lf 1013431976446263456) (lf 101715094446217) (lf 101715094446217)) (node (lf 15906218149) (lf 2056379) (lf 15906218149) (lf 15906218149)) (node (lf 851282596235411612) (lf 1736788) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 110512261243017) (lf 696340) (lf 110512261243017) (lf 110512261243017)) (node (lf 1351717) (lf 843814) (lf 1351717) (lf 1351717)) (node (lf 11879702697) (lf 1153061708313116862) (lf 11879702697) (lf 11879702697)) (node (lf 125908377215173) (lf 139653278580836) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 46731190542357) (lf 119311441764553) (lf 46731190542357) (lf 46731190542357)) (node (lf 11342766215) (lf 1941709) (lf 11342766215) (lf 11342766215)) (node (lf 828761849185206420) (lf 3195245) (lf 828761849185206420) (lf 828761849185206420)) (lf 1035945575462789254)) (node (node (lf 6641530511650192507012) (lf 8523620447) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8560081976655523119240) (lf 1071986469257216176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12685107379) (lf 139648178307096) (lf 12685107379) (lf 12685107379)) (lf 1695949)))) (node (node (node (node (lf 1204357) (lf 15906513101) (lf 1204357) (lf 1204357)) (node (lf 118207768879239) (lf 140202833862871) (lf 118207768879239) (lf 118207768879239)) (node (lf 1532077) (lf 2056419) (lf 1532077) (lf 1532077)) (node (lf 4094074925) (lf 125354795368476) (lf 4094074925) (lf 4094074925))) (node (node (lf 22541666230281) (lf 15101206729) (lf 22541666230281) (lf 22541666230281)) (node (lf 7969822186296669536392) (lf 15436906723) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7449468967) (lf 140754267504828) (lf 7449468967) (lf 7449468967)) (node (lf 1040447) (lf 2080894) (lf 1040447) (lf 1040447))) (node (node (lf 113809185431687) (lf 117112082825364) (lf 113809185431687) (lf 113809185431687)) (node (lf 125906229469349) (lf 128108608659657) (lf 125906229469349) (lf 125906229469349)) (node (lf 168229171789875) (lf 3350935) (lf 168229171789875) (lf 168229171789875)) (lf 1026932878649892996)) (node (node (lf 117108257235091) (lf 123709622493385) (lf 117108257235091) (lf 117108257235091)) (node (lf 26940786663461) (lf 201219084509230) (lf 26940786663461) (lf 26940786663461)) (node (lf 101167016493206) (lf 3219847) (lf 101167016493206) (lf 101167016493206)) (lf 5369307144))) (node (node (node (lf 11074084997) (lf 14966972615) (lf 11074084997) (lf 11074084997)) (node (lf 1253401) (lf 1008928926708973774) (lf 1253401) (lf 1253401)) (node (lf 4094042157) (lf 1859763) (lf 4094042157) (lf 4094042157)) (node (lf 103916399665309) (lf 123156577386536) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 1188972293469110281) (lf 14698586323) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 51131384569877) (lf 130307497435301) (lf 51131384569877) (lf 51131384569877)) (node (lf 16040452263) (lf 69827243663423) (lf 16040452263) (lf 16040452263)) (node (lf 4161241136) (lf 125358553464916) (lf 4161241136) (lf 4161241136))) (node (node (lf 7674638256168252833928) (lf 6308945942) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 810742502202318980) (lf 15638241449) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1482805) (lf 3309863) (lf 1482805) (lf 1482805)) (lf 127008023060679)) (node (node (lf 99516339658901) (lf 16846151899) (lf 99516339658901) (lf 99516339658901)) (node (lf 216195324652584968) (lf 17114718415) (lf 216195324652584968) (lf 216195324652584968)) (node (lf 12416622745) (lf 139647641436176) (lf 12416622745) (lf 12416622745)) (lf 119311039013061))) (node (node (node (lf 13221666949) (lf 8781650092566125265038) (lf 13221666949) (lf 13221666949)) (node (lf 88520954929301) (lf 6510329936) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685025453) (lf 8523833403) (lf 12685025453) (lf 12685025453)) (node (lf 12685058221) (lf 123157382692916) (lf 12685058221) (lf 12685058221))) (node (node (lf 92919001325701) (lf 1744981) (lf 92919001325701) (lf 92919001325701)) (node (lf 123705863938193) (lf 1062977070777794724) (lf 123705863938193) (lf 123705863938193)) (node (lf 3288719401) (lf 1153061709118554334) (lf 3288719401) (lf 3288719401)) (node (lf 491568) (lf 139652339056726) (lf 491568) (lf 491568))) (node (node (lf 7748434236364146507923) (lf 999917878962176150) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56628003282983) (lf 1941733) (lf 56628003282983) (lf 56628003282983)) (node (lf 103915996881045) (lf 3227955) (lf 103915996881045) (lf 103915996881045)) (lf 127008023044231)) (node (node (lf 117110136316053) (lf 1826911) (lf 117110136316053) (lf 117110136316053)) (node (lf 128105521160357) (lf 1144045712428351662) (lf 128105521160357) (lf 128105521160357)) (node (lf 4094124083) (lf 117657945423896) (lf 4094124083) (lf 4094124083)) (lf 8560262138234951729288))) (node (node (node (lf 13355786375) (lf 15101206735) (lf 13355786375) (lf 13355786375)) (node (lf 119309428007049) (lf 1153045214564909216) (lf 119309428007049) (lf 119309428007049)) (node (lf 15906349229) (lf 17114816731) (lf 15906349229) (lf 15906349229)) (node (lf 1564735) (lf 1753174) (lf 1564735) (lf 1564735))) (node (node (lf 7379454313395251101828) (lf 6174711828) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 55528894308389) (lf 1071984270166999238) (lf 55528894308389) (lf 55528894308389)) (node (lf 11879702673) (lf 2105599) (lf 11879702673) (lf 11879702673)) (node (lf 117111478853765) (lf 139653412798566) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 46732801155093) (lf 119311441764505) (lf 46732801155093) (lf 46732801155093)) (node (lf 15503532199) (lf 1941677) (lf 15503532199) (lf 15503532199)) (node (lf 846776247694688404) (lf 3342701) (lf 846776247694688404) (lf 846776247694688404)) (lf 1035945575865442438)) (node (node (lf 1237015) (lf 8523604055) (lf 1237015) (lf 1237015)) (node (lf 8560118005452542083208) (lf 1153052362329948336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12685107355) (lf 92369446043676) (lf 12685107355) (lf 12685107355)) (lf 1794253)))) (node (node (node (node (lf 1204359) (lf 15906480325) (lf 1204359) (lf 1204359)) (node (lf 14429659287) (lf 140202833862863) (lf 14429659287) (lf 14429659287)) (node (lf 1532079) (lf 2056403) (lf 1532079) (lf 1532079)) (node (lf 4094074909) (lf 139648446742556) (lf 4094074909) (lf 4094074909))) (node (node (lf 40133852274697) (lf 14027399313) (lf 40133852274697) (lf 40133852274697)) (node (lf 7969822190145161576584) (lf 884837) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819243183) (lf 17181917372) (lf 12819243183) (lf 12819243183)) (node (lf 17114325179) (lf 139651399532616) (lf 17114325179) (lf 17114325179))) (node (node (lf 44533509398537) (lf 118761551593620) (lf 44533509398537) (lf 44533509398537)) (node (lf 125905424130181) (lf 15638257865) (lf 125905424130181) (lf 125905424130181)) (node (lf 1482931) (lf 3293449) (lf 1482931) (lf 1482931)) (lf 1026937276696404100)) (node (node (lf 117108525670547) (lf 123709622493337) (lf 117108525670547) (lf 117108525670547)) (node (lf 22542605918217) (lf 17114718439) (lf 22542605918217) (lf 22542605918217)) (node (lf 104465954029718) (lf 98965710602256) (lf 104465954029718) (lf 104465954029718)) (lf 119310502125765))) (node (node (node (lf 13221568645) (lf 16040714439) (lf 13221568645) (lf 13221568645)) (node (lf 1677901844) (lf 1144036915530088654) (lf 1677901844) (lf 1677901844)) (node (lf 7315267629) (lf 1728691) (lf 7315267629) (lf 7315267629)) (node (lf 12685107381) (lf 139649252048936) (lf 12685107381) (lf 12685107381))) (node (node (lf 92919001325703) (lf 14295916691) (lf 92919001325703) (lf 92919001325703)) (node (lf 6375858199) (lf 1062977070778040516) (lf 6375858199) (lf 6375858199)) (node (lf 12819226767) (lf 69827176546366) (lf 12819226767) (lf 12819226767)) (node (lf 4161241136) (lf 123159664394326) (lf 4161241136) (lf 4161241136))) (node (node (lf 10134659219) (lf 712726) (lf 10134659219) (lf 10134659219)) (node (lf 1026915284316102788) (lf 15638012073) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 33538661720085) (lf 3244331) (lf 33538661720085) (lf 33538661720085)) (lf 118210990497927)) (node (node (lf 117108525703317) (lf 14967070875) (lf 117108525703317) (lf 117108525703317)) (node (lf 26391030841352) (lf 17114718383) (lf 26391030841352) (lf 26391030841352)) (node (lf 12416524441) (lf 92369177608216) (lf 12416524441) (lf 12416524441)) (lf 119310502109321))) (node (node (node (lf 13221798021) (lf 1712209) (lf 13221798021) (lf 13221798021)) (node (lf 88520954929289) (lf 141302345490593) (lf 88520954929289) (lf 88520954929289)) (node (lf 15906250925) (lf 2089211) (lf 15906250925) (lf 15906250925)) (node (lf 12685058205) (lf 139650057355316) (lf 12685058205) (lf 12685058205))) (node (node (lf 110511187370117) (lf 753749) (lf 110511187370117) (lf 110511187370117)) (node (lf 123705863905425) (lf 901223) (lf 123705863905425) (lf 123705863905425)) (node (lf 3288703017) (lf 1153061709118554302) (lf 3288703017) (lf 3288703017)) (node (lf 117111747322053) (lf 125359358771296) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 1220629) (lf 972895731106496662) (lf 1220629) (lf 1220629)) (node (lf 161631296618535) (lf 15906676941) (lf 161631296618535) (lf 161631296618535)) (node (lf 846777897163571364) (lf 3277117) (lf 846777897163571364) (lf 846777897163571364)) (lf 963883583378350214)) (node (node (lf 117110136348821) (lf 69825498701911) (lf 117110136348821) (lf 117110136348821)) (node (lf 6789194545579406164104) (lf 1153052362330144976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4228341811) (lf 123155503644696) (lf 4228341811) (lf 4228341811)) (lf 8560262142083443769480))) (node (node (node (lf 13355901063) (lf 123709085556937) (lf 13355901063) (lf 13355901063)) (node (lf 6789122479188201341064) (lf 1153045214564843680) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3288719399) (lf 17114816699) (lf 3288719399) (lf 3288719399)) (node (lf 8523341883) (lf 1835104) (lf 8523341883) (lf 8523341883))) (node (node (lf 86321394720901) (lf 118761551708356) (lf 86321394720901) (lf 86321394720901)) (node (lf 99517413531813) (lf 1071984270166999206) (lf 99517413531813) (lf 99517413531813)) (node (lf 11879686313) (lf 17249067233) (lf 11879686313) (lf 11879686313)) (lf 125907571875973)) (node (node (lf 46732801187861) (lf 123709622509769) (lf 46732801187861) (lf 46732801187861)) (node (lf 15503581351) (lf 15906676941) (lf 15503581351) (lf 15503581351)) (node (lf 12819308711) (lf 3244399) (lf 12819308711) (lf 12819308711)) (lf 1646665)) (node (node (lf 5838675991) (lf 123710025195735) (lf 5838675991) (lf 5838675991)) (node (lf 8560118009301034123400) (lf 1153052362061512880) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16845889723) (lf 1277980) (lf 16845889723) (lf 16845889723)) (lf 1794255)))) (node (node (node (node (lf 9798992004) (lf 14027448519) (lf 9798992004) (lf 9798992004)) (node (lf 14429642899) (lf 140202699612375) (lf 14429642899) (lf 14429642899)) (node (lf 12483674284) (lf 2056371) (lf 12483674284) (lf 12483674284)) (node (lf 4094009373) (lf 98967321215016) (lf 4094009373) (lf 4094009373))) (node (node (lf 40134926016521) (lf 15101206673) (lf 40134926016521) (lf 40134926016521)) (node (lf 102814874558611) (lf 827428) (lf 102814874558611) (lf 102814874558611)) (node (lf 16040468655) (lf 16779149500) (lf 16040468655) (lf 16040468655)) (node (lf 17114325167) (lf 117661971955796) (lf 17114325167) (lf 17114325167))) (node (node (lf 7674566190327676371080) (lf 1761367) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 125906229502117) (lf 15638257833) (lf 125906229502117) (lf 125906229502117)) (node (lf 1532083) (lf 3211559) (lf 1532083) (lf 1532083)) (lf 1026937276964839556)) (node (node (lf 117110136283283) (lf 119311307448473) (lf 117110136283283) (lf 117110136283283)) (node (lf 26940786663433) (lf 16040911055) (lf 26940786663433) (lf 26940786663433)) (node (lf 104465551376534) (lf 1179664) (lf 104465551376534) (lf 104465551376534)) (lf 110514274869385))) (node (node (node (lf 13221601413) (lf 13893165199) (lf 13221601413) (lf 13221601413)) (node (lf 1677901832) (lf 53332690051153) (lf 1677901832) (lf 1677901832)) (node (lf 7315234853) (lf 137454121795762) (lf 7315234853) (lf 7315234853)) (node (lf 12685107357) (lf 1474612) (lf 12685107357) (lf 12685107357))) (node (node (lf 110511187370119) (lf 14698602707) (lf 110511187370119) (lf 110511187370119)) (node (lf 88521223381137) (lf 1062977070778040484) (lf 88521223381137) (lf 88521223381137)) (node (lf 16040583343) (lf 69827176415294) (lf 16040583343) (lf 16040583343)) (node (lf 507964) (lf 125358687682646) (lf 507964) (lf 507964))) (node (node (lf 12013707411) (lf 122609976631495) (lf 12013707411) (lf 12013707411)) (node (lf 1026919682631049348) (lf 1941613) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 32988906012692) (lf 3260715) (lf 32988906012692) (lf 32988906012692)) (lf 127008023109831)) (node (node (lf 99516071190661) (lf 1126021967331868826) (lf 99516071190661) (lf 99516071190661)) (node (lf 26391030824968) (lf 16040714415) (lf 26391030824968) (lf 26391030824968)) (node (lf 101716973658265) (lf 98966247473176) (lf 101716973658265) (lf 101716973658265)) (lf 8560262142083443769540))) (node (node (node (lf 10134560903) (lf 53331750363153) (lf 10134560903) (lf 10134560903)) (node (lf 101715631349909) (lf 1153045214564909264) (lf 101715631349909) (lf 101715631349909)) (node (lf 12684992677) (lf 2056411) (lf 12684992677) (lf 12684992677)) (node (lf 12684992669) (lf 1638472) (lf 12684992669) (lf 12684992669))) (node (node (lf 110511187435657) (lf 6174711828) (lf 110511187435657) (lf 110511187435657)) (node (lf 88521156264080) (lf 7382818854) (lf 88521156264080) (lf 88521156264080)) (node (lf 3288670225) (lf 1153061709118423230) (lf 3288670225) (lf 3288670225)) (node (lf 125907840344261) (lf 139653010145376) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 29139004497941) (lf 999917878962077846) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745435815) (lf 15906676909) (lf 11745435815) (lf 11745435815)) (node (lf 846777897163571348) (lf 3318163) (lf 846777897163571348) (lf 846777897163571348)) (lf 1035941177416278150)) (node (node (lf 117110136283269) (lf 6510338135) (lf 117110136283269) (lf 117110136283269)) (node (lf 8560118009301034123428) (lf 1153052362330144944) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12819341499) (lf 125354526933016) (lf 12819341499) (lf 12819341499)) (lf 8560262142083443753096))) (node (node (node (lf 13356032135) (lf 14027432137) (lf 13356032135) (lf 13356032135)) (node (lf 7969714099905612644488) (lf 1153045214162190496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228259887) (lf 16846119099) (lf 4228259887) (lf 4228259887)) (node (lf 516143) (lf 1867876) (lf 516143) (lf 516143))) (node (node (lf 95118293082253) (lf 118761551708308) (lf 95118293082253) (lf 95118293082253)) (node (lf 125905692598437) (lf 1044962122311188646) (lf 125905692598437) (lf 125905692598437)) (node (lf 11879653521) (lf 17249067233) (lf 11879653521) (lf 11879653521)) (lf 125908377247941)) (node (node (lf 86321931657363) (lf 123709622509721) (lf 86321931657363) (lf 86321931657363)) (node (lf 15503515783) (lf 15906676909) (lf 15503515783) (lf 15503515783)) (node (lf 104465954128038) (lf 3285391) (lf 104465954128038) (lf 104465954128038)) (lf 655433)) (node (node (lf 10268893331) (lf 140202833862875) (lf 10268893331) (lf 10268893331)) (node (lf 163831125229612) (lf 1153051262549885104) (lf 163831125229612) (lf 163831125229612)) (node (lf 9224227824150620029082) (lf 116558702215196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14631420108)))))
set_option maxRecDepth 65536 in
private def p2732114 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf21dec14502c1 0x10c02443bf8616 0x70a020c1ff0082 0x8f411f82d30026) (w 0x10e11583170642 0x1261908305047d 0x95a1e0c3150641 0x8fa1e1c2810392)) (q (w 0xb4c1e043c580e6 0xf2618a8324878f 0xf2e18a81930649 0x9521e6c2d30559) (w 0x6d411e43cf8396 0xf460e68256836b 0xcf41e443d38506 0xf56111829e8793))) (q (q (w 0xd421ebc2d30651 0x8fa1a1c0ff0686 0x65419243518452 0xf6e18c810687b3) (w 0xe1a1eec19b0361 0xca21efc16b02da 0x6540ab43e185b2 0x6960d2810687c7)) (q (w 0xbd21e8c27d07a1 0xc340b142f585a6 0xb6c09e82fe87cb 0xf8e0a283e287cf) (w 0xfa6040807f000d 0x5421f5c037013d 0x87c0fb43ed80aa 0x9d613a824887df)))) (q (q (q (w 0xcca1f8c1a30361 0x64c08343f3862a 0xfde0ab83f5831a 0xaba1fcc14502b1) (w 0x65c08342dd85ba 0x2ec153418f831e 0xc7c0a3830e8177 0xff60a3810687f7)) (q (w 0x8da1ffc317061d 0x41a11bc27100ba 0x1f4047431d863a 0x242200c029011f) (w 0xa40f044038052 0x101e09881b0880b 0x102606e83fd02c1 0x552205c0150389))) (q (q (w 0x5f4187440d828a 0x3740838409028e 0xd361a680fe82fb 0x62e0c8818b020d) (w 0x5820c8c2710475 0x45c0ab423b8352 0x104616f82ae881f 0xcd2148c2710521)) (q (w 0x5141fb4413862a 0x8b40a4830e87ef 0xc60188046882b 0x922023c1a3065d) (w 0xf4018441784ee 0xf603d824c8063 0x11a14cc2070531 0x40c0d4404784f6))))) (q (q (q (q (w 0x9f412841038202 0x8c412a4251845e 0x7c0b14419810e 0x24050401d803a) (w 0xb4c1914009814a 0x106e13d824a803f 0x107615082c1057d 0x6920d4c1770351)) (q (w 0x3240ac41a5834e 0xcd4095815e883f 0x58a095c315034e 0x4a60a283bd0252) (w 0x6a20d3c319020e 0x5620d4c3bd0252 0xa0c129440f881e 0x108e0d283bc8843))) (q (q (w 0x10960a281a902ad 0x4ae0a2812b07e9 0xc72213c2a10575 0xc7619c833705da) (w 0xf4a1e1c25d0785 0x2bc01843d384ba 0x3fe1a780fe8063 0xd620a1c3530285)) (q (w 0xd841a4434f86c6 0x50e1b081428693 0xd1207fc35f01fd 0x10240b2434586ae) (w 0x10e0fd804286a7 0x332020c0010081 0xd5e0ac840f0016 0x5821acc0db057d)))) (q (q (q (w 0x68c0d7435f834a 0xd8e0c281b286c3 0x7d2204c05d0471 0xd82214c223059a) (w 0x3040ac442b830a 0x1a217c145085b 0xa5a218c3e501b2 0x552219c2850436)) (q (w 0x4541ed44358022 0xcda08ac329064a 0xc1412a4337862a 0x10de02a823887b7) (w 0x56a21cc28703fd 0xa9c0a280550172 0xc9221dc39f0472 0x3fc1aa443d8632))) (q (q (w 0x1dc00340ff8312 0x96411f418980ce 0xcc221fc07506ab 0x56a08fc11f0242) (w 0x4341684331828a 0x110619d83f2821b 0xd32221c33b066d 0x5d60ba81438286)) (q (w 0x111619682e105f5 0xc921aac22906a9 0xd6a223c15b060e 0x43608683438686) (w 0x6760ce8313065d 0xa94086831384f2 0x6ba086c133026a 0xcdc192819b0302)))))) (q (q (q (q (q (w 0xb3c190432f862a 0xe8c152833b062a 0x8a421f410d821a 0x10141cc837d072e) (w 0x10fe00a800686b7 0xe7a0f1c21703c5 0x9641e7410d821a 0x67c0d844498452)) (q (w 0x61c1a182d0833f 0x5c40cf835b054a 0xc920b8c1b30362 0x10ea0c3c3150676) (w 0x4340b881b30302 0x67e17583f282e3 0x4340d98181030d 0xd0c0d183b88687))) (q (q (w 0x4360b8810d0362 0xfcc0b8c2ed07e9 0xcc21a1c1870676 0x6840d84331832a) (w 0xba406e82bc86b7 0x436086839a8877 0x9521e5c33b0795 0xc8a225c1cd0112)) (q (w 0xb6c191444d8632 0x7fa227c10707ea 0x340f744518392 0x10d40ab41f583ea) (w 0x7340448256886b 0x115616c83c088a7 0xe620f1c02503c5 0x2e407c4457846a)))) (q (q (q (w 0x116e05c815888b3 0x59222ec1df072d 0xd04190445f80f6 0xc82231c2d308c3) (w 0x6c0eb446585a6 0x119e12982550502 0x11a60b180190145 0x952235c2cf0549)) (q (w 0x1a1f2c08507ca 0x82c0eb446d805e 0x8a412a41d784a6 0x11c6114823c88df) (w 0x11ce13181b90479 0x8e223ac08908dd 0x4c11f405b80b6 0x15c0464477847a))) (q (q (w 0x11ee11c839888f3 0xe7a1e2c2650789 0xb3c169847d854a 0xd04113829c88ff) (w 0xa661408298844f 0x7fa240c02103c1 0x12041cb44838436 0x4640654485806a)) (q (w 0x120e1108482890f 0x902244c2ab0485 0xae41d0448b8372 0x94c1058254891b) (w 0x1246124839a891f 0xe62249c0bb0711 0x9640da4495886e 0x1b411f44978452))))) (q (q (q (q (w 0x27a24cc22904b6 0xc14192449b886e 0x8740db81f0893b 0xa7c18b848283e3) (w 0x120e1a082d30642 0xf0e1e183d103fd 0x11321e8c22d047d 0x7c41e1444d85a6)) (q (w 0x20e0178083039a 0x7fa0e6c22d0915 0x9ba0f8c27d0502 0x6aa116c27f0636) (w 0xe41ab427d826e 0xf0e0ca83d686af 0xb241c48405072d 0xbbc17b448b8596))) (q (q (w 0xb40198006893f 0x1cc12d83508067 0x128e0dc84708943 0x114420c846d03e5) (w 0xdf40c8839888a3 0x15402f80630323 0x1c1ce814900a6 0x94c225826d03e2)) (q (w 0xfbc0428451045e 0x59c06880ec80a7 0x17e09b81b10336 0x17a076c3f10745) (w 0xe241b380070292 0x8401c8037005e 0x94a029c08500a6 0x8740ff81f1045e)))) (q (q (q (w 0x4dc112836680bf 0x94c14383a307e2 0x87c0ff421d845e 0x81c0b68389043a) (w 0x21401a81f703e6 0x1a40388190843b 0xe7410e80a300aa 0x7dc0f9820700be)) (q (w 0x14e0428053006a 0xe7202fc07308f5 0x94c13981f10526 0x1a610a8085045e) (w 0x7fc103820904ad 0xdf2034c08500d2 0x9c20483670062 0x3241c4838f03c2))) (q (q (w 0xac41cc8007018a 0x8a411881d1041e 0x21412982570612 0xf32018c053072e) (w 0xc410582550612 0x2bc1b34031810a 0xa4410b837d018b 0x74624d819183be)) (q (w 0xe740e8823d0731 0x8bc129827303e2 0xe5c034803103fe 0xab2018c08500a6) (w 0x9cc12982d50612 0xc4238839903a2 0xc60298397010a 0x102402a83df0145))))))) (q (q (q (q (q (q (w 0xd9c1be8239004e 0x78424d80b50162 0x11c41cc8031073a 0xc60298397010a) (w 0x64158800b000d 0x5840b2830b0292 0x58c06d84668017 0x21401981490462)) (q (w 0xe5c24080308033 0x121c156403180a6 0x6aa029c3090562 0x934124814d015a) (w 0x7341cc80ef0472 0xbc1b38007026e 0x7841cb8037006a 0x5b41c480210132))) (q (q (w 0xc41cd816b071e 0x1a613b839c805f 0x27c1be80998162 0x92402a805d00f6) (w 0xd8a0a6c239049a 0xa841d082b901c6 0x6140a880b90562 0x904036805506fa)) (q (w 0xe24017814d0732 0xe6c0b5838f02da 0x1c412240e38062 0x5341cc80e300a6) (w 0x5ac0b6838f005e 0xe6a017c0310736 0x38e0188053882e 0xe720a6c1e1072d)))) (q (q (q (w 0x6140d740e381c6 0xe64039838f0357 0x93412480ad0472 0x28c058805506fa) (w 0xe6c017803d014a 0xf22056c0e30062 0x2c0cd81af0302 0x77e13d83a28017)) (q (w 0xe6c12480e30016 0x2e056802f0062 0xd9a017c05500bd 0xd40a64031826e) (w 0x2c00b807f000e 0x3ea005c0ad0042 0x18c0e6401781b6 0x17e0408468806b))) (q (q (w 0x84056c4370145 0x214238839903c2 0x28c0f483e481c7 0x8e415c805501a2) (w 0x73616183a1010a 0x9042258071000d 0x7341cc8229006a 0xd600580e3072e)) (q (w 0x922071c2c90015 0x2941b380b500d2 0xe240f08021004e 0x38c1cb800b0596) (w 0xe6c01e80350736 0x9341cd4035806a 0x1a0e6c07b010a 0xe5c0f480830832))))) (q (q (q (q (w 0x126c010848503c2 0xe3c204837d0162 0x840e841e982d6 0xe5c22e81e1051e) (w 0xb240e8c23308ae 0xe620f4c1e9073a 0xd400581e908e2 0x1a605a806883d3)) (q (w 0x37c0b3819b0359 0x39407482b90742 0x6140a781510282 0x1c4036800706fa) (w 0x1a404f805500c6 0x8401383670492 0xe24071839703c2 0xe6c0b5838f02da))) (q (q (w 0xe5a031c03503d2 0x27c01081e10592 0x8e412480550132 0x18c1cc840906fa) (w 0xe3c00581e90736 0x2e0e6803502d6 0xd4a01ac03d0735 0xa841e64063834a)) (q (w 0x15404e40698582 0x1b61b38239016a 0xf5a04cc3dd02c9 0x5040b3409f8682) (w 0x38e0cd832b0602 0x35401583450695 0x38c0d880e7008a 0xad422e80d10246)))) (q (q (q (w 0x77404581e10572 0xb4c19d83208057 0xac1d18045862a 0x984029839c8057) (w 0x2c015839704d2 0x2e03483a1039a 0x344034c0db0919 0x5b4249838e8117)) (q (w 0x96c23840e382d6 0x124a072c4170736 0x7841cb80e78072 0x28c1f18021071e) (w 0x8e4138805506fa 0xe64071808508ae 0xe3c1f1837c81d3 0x8e405d827100aa))) (q (q (w 0xe220d6c39908ae 0x1a606881ad00d2 0x2e407a81310131 0x58c0a48033054e) (w 0x3940d680690712 0x105c1cd80e3010a 0xe7a034c00b073e 0xa5a04cc00b01ce)) (q (w 0xd0418283210406 0xdf2072c069073a 0xa64073c0b10812 0xe6411780e503fe) (w 0x1a41ce824f0452 0xc8414a800881cb 0xe24167816d0862 0x1a41ce80bb054a)))))) (q (q (q (q (q (w 0x95c182800b073e 0x26042823101ca 0xe74058842b06f9 0x26400c40e580d2) (w 0xe240b680e5014a 0xe8c005839f0176 0xe7400480850842 0x2640a6400980d2)) (q (w 0xcf41e040998042 0x5b405280e50746 0x2ec1528389059e 0xe7c034839d0132) (w 0x241cd803d0016 0xd04058829c8013 0x174139821506fa 0xe6c11c824908ba))) (q (q (w 0x9a4132839904be 0x26034839d0012 0xa9a01ec0db02c5 0x2c1cf802f08b6) (w 0x241c7816b028a 0x2e21184248013 0x28c21f81e70831 0x332017c08500be)) (q (w 0x20c1e980d90206 0x540178061087e 0x5140b183bd0012 0x6a40aa405f810a) (w 0x1a6042814507a6 0x20e00680130145 0x79c05a80190075 0x1c20c80a30142)))) (q (q (q (w 0x6600480850106 0x1cc005c40f0015 0x26613d82488077 0x10ac1be84990736) (w 0x7fc1438490814b 0xc841398211040a 0xc540048337066a 0xb7c23e40e58676)) (q (w 0x6bc0c08327059e 0xc54072819b034a 0x39405283a281cb 0x5140b5803a814b) (w 0xee0e680a5071e 0x5940a3812f020d 0x29606d80bf02c6 0x15414781910139))) (q (q (w 0x8411c823508ba 0xe5c01d839903c2 0x7fc18d83268207 0xaac03182f1022e) (w 0x45e0048103036e 0x9841e7830d005d 0x8e413a80550736 0xe8c01d83990012)) (q (w 0xe6a017c103022e 0x40c0e5811784ea 0x7940f380ac825f 0x2b601d83990012) (w 0x2b40e0820105f1 0x4bc1d180630222 0xa8401d802f0576 0xbe00482ab07d2))))) (q (q (q (q (w 0x784010802700d9 0x3aa036c03b0732 0x28c01080370062 0xafc068823900aa) (w 0x1b41cb80ad04d2 0xe741f4803b0732 0xbe15080b9005e 0x8d41be80ab035d)) (q (w 0x8e402a80a10162 0x1c0a481610336 0x2b413482bf01be 0xec1cc806d072e) (w 0x45a018c3e90542 0x18c0be83a30462 0x37c00382a10822 0xfa415080ad057e))) (q (q (w 0xc6018839d005e 0xec01882dd0381 0xbe01780090542 0x2940a4803301f5) (w 0xe2406d82bd02c6 0xbe15083e9005e 0xe240de806d072d 0xbc0068015002e)) (q (w 0x40c1ce40178012 0x2401781bd002e 0x7b41cb4017839a 0x24050809d0056) (w 0xd9c055827c805f 0xc605880b506fa 0x6c41be81370189 0x66c018839d04e2)))) (q (q (q (w 0x154068802f02ca 0x73411c82350572 0x14a018c03b0732 0x40c01c80a304c2) (w 0x1540e680310712 0xe8401d83990472 0x30c03081588067 0xce00b8032806f)) (q (w 0xba031c03b0929 0xdc1c7806301ce 0xe641f480070292 0xe8401883890076) (w 0xbe019839d002e 0x5407d80d10571 0xc41c48009001a 0x101a019c0170742))) (q (q (w 0xb40b280fd0336 0xcc1f4802f01b2 0x5c1d080310712 0xe82017c2cb002f) (w 0xbc1c480310582 0x9840744017802e 0x14c00b839f0076 0xc61fc838e805f)) (q (w 0x77a019c3570145 0x9241398297067a 0xe6c02f8068806f 0xcc0308007006e) (w 0x73404181c70402 0xec017839d04d2 0xce0a28009002e 0xec1cc80e70141)))))))) (q (q (q (q (q (q (q (w 0x734017839d04d2 0xe6421b8033071e 0x6401a402f8076 0x71400980010106) (w 0x2401d8017005e 0x4c20583f88033 0xec00b802f038a 0x2c404e40338012)) (q (w 0x934204807b06fa 0x97c1cd8033071e 0x4c00683990032 0xec00b802f038a) (w 0x4fc1b340198012 0x22c22e80f5042e 0x102c05d8389072e 0xbc0e2800d073e))) (q (q (w 0xe74004803b002e 0x102c00980310032 0x2400b802f038a 0x4e071800d8076) (w 0xe8a00bc285033d 0x97c18a839b0132 0x2c4169848308c2 0xe3c11c805d06fa)) (q (w 0xec1cc800d02d6 0x661ce8013073e 0xaba017c0e501d9 0xb0401f800f0196) (w 0x8541d0804b0542 0x9841cb845d0056 0xe6c04280090136 0x4c407283a304ea)))) (q (q (q (w 0x4dc1b380af05a6 0xdf40b68389005e 0x64009839f046e 0x5ac1c7803b0732) (w 0xfac0e84009801a 0x4dc1b380af0012 0x9d41cd8085005e 0x1541be80e50746)) (q (w 0xe2400c8239046e 0x340b5838f02da 0x50a004c03b0732 0x360ba81af02e6) (w 0xe6c007c07d0499 0x1052009c00906e2 0x10fc08381ff063e 0xabc15680bf037e))) (q (q (w 0x41c1fd81fe8033 0xba400c82d705aa 0x107415e81cf03a6 0x36c16382290542) (w 0xa9c09f84588033 0x784010802506ce 0xb1c06d8019073e 0x241b884050712)) (q (w 0xa9c08782d08033 0x11fc17c402b854a 0xd3c015839f0916 0x48c10a80d5068e) (w 0xae422e813f05c2 0x7840128367056a 0x10141c480190742 0x241b88259072e))))) (q (q (q (q (w 0x30c1fc40198026 0x8c1b3402b82d2 0xbe409a813b01de 0xc0408381eb001a) (w 0xc0c1888319055a 0x2e424582d3064e 0xe5c0ca815b018e 0xdf40158389080a)) (q (w 0x51411c805500b2 0x641cc805b071e 0x34c170800906e2 0xac1c482b9056a) (w 0x8e402a805b071e 0x641cc800906e2 0xa9c05c8330801b 0xe3c006839f0047))) (q (q (w 0x1641be805500b6 0xe6400483710472 0x8c1c7400d8032 0x1641be805500b6) (w 0xe6400483710472 0x29c0bf40238032 0x32408380070632 0xfdc198815d018e)) (q (w 0xafc06e80df0316 0x10141cb82c30396 0xe7c150802b0712 0xdf400683a10046) (w 0x51411c805500b2 0x641cc805b071e 0x3600483710026 0x4e004840506e1)))) (q (q (q (w 0xad415c812301a9 0x8e0d284128033 0xc8408d8177020d 0x1dc216402b864a) (w 0x5a4037842e805f 0xd603e841a8067 0x104a01bc18106c1 0x9a41ea403b85ca)) (q (w 0x12e0c083ec807f 0x14e132849d047d 0xa7a02ec209053d 0xbfa02fc22304c6) (w 0xdc2031c2d90442 0x16e02d80698012 0x128a01dc33b0075 0xcfc219406d84b2))) (q (q (w 0x111c182848880ef 0x1d40ca83250652 0xbf417781fe8107 0x70c07980f103d6) (w 0x41c00a8205019a 0x46411f824302ae 0xc141838319062e 0x6541ec84470652)) (q (w 0xa8c187407580ea 0x26e18a830e8117 0x27616d81930651 0xbb408d802b0639) (w 0xb640ff827f07e6 0xc5400b83c90642 0x88c13182968057 0xb406c80fa8143)))))) (q (q (q (q (q (w 0x28e0e18242805b 0x29613c82770765 0x94202ec05d0535 0xc2412140a78396) (w 0xd341a480d48157 0x8c40438252815b 0x3161838320815f 0x232064c16b0251)) (q (w 0x4140cc40cb80fa 0x5a420640cd8202 0xd7c06b83fc81a3 0x5ac20f40d382ca) (w 0x99c12240d580de 0xba06ec1bb00e2 0x6c0ea40df82d2 0x66c03d816681c7))) (q (q (w 0x39e0cd845e81cb 0xe32074c33d066d 0xf0a075c3c9006a 0x1f412540ed8682) (w 0xb1411181ee81df 0xb4c16482fe81e3 0x3ee19e83c681e7 0x58a080c16b02ad)) (q (w 0xb241594103828a 0x3c034410f85a6 0x2060408006801f 0x44619d8341076d) (w 0x104208bc3030559 0x4240d940bf817e 0x9a401c84288213 0x32e02a80ca8233)))) (q (q (q (w 0x2f406083e90845 0x4e409e81068183 0x1f603e84788237 0xa2a068c0c301a1) (w 0x4a619b84130422 0xf02069c1a501a5 0x64c0aa412f85b6 0x5bc0a284230182)) (q (w 0x56402680808277 0x514060813b0066 0xb3417e403382de 0xb640ff40818446) (w 0xae19e802a8183 0x4ee01e830b06b1 0xa7207ac02101e9 0x4ea09ec3410436))) (q (q (w 0xb4c08b413b858e 0xde208bc4650596 0x3f202cc38500b2 0xc4402340e381c6) (w 0x50e1398248808f 0x53619682e10579 0x89a0aac025011d 0x46c07140b38166)) (q (w 0x4ec0a383bf041a 0x1a01ec0db007a 0x63c192401d803a 0xe404a803c81c7) (w 0x3ca01cc0db01fa 0x10f4083403d8446 0xca416d8106812b 0xc9418183190876))))) (q (q (q (q (w 0xb6c08982f681e7 0x65c176802281fb 0x974053413b831e 0x37e0a280de814f) (w 0xb206ac14501a9 0xcf400b402d82da 0x18e1a08062828f 0x4ea01ec3410079)) (q (w 0x20c03a413b8676 0x20e181832680eb 0x61c011c1710045 0xea0acc3cb0676) (w 0xc8a0adc3cb034a 0xb940d282db01fa 0x3f618a833b0076 0x252069c16d01a5))) (q (q (w 0x394046409587ea 0x6e41e640e5835e 0x19603283d082bb 0x41a008c0110489) (w 0x5040724125824a 0x1182072c185029e 0x50616c81b5060a 0x4260c1810902a1)) (q (w 0x53618183110299 0xf820a7c1bf03fd 0x8840ff41518276 0xfc14f805d0086) (w 0x3ca01fc34104ca 0xe409881b30302 0xd04163816d007e 0x176215837a8073)))) (q (q (q (w 0xa8c0cc81790135 0x26e1158045025e 0xc3a00dc01b0081 0x26c09440418456) (w 0x4ec0cc409b8076 0xc94071809a81e7 0x26e18a841305da 0x119408b8317029d)) (q (w 0x45e182823c81c7 0x4bc04dc1a50135 0x5ec079414f848e 0x8ac1c680f3845a) (w 0x2ec01583b882c3 0xe32015c2db02c2 0x51c0b0c3b90176 0xae16c802b03fe))) (q (q (w 0xae01583c102c1 0xde41b580b5007d 0xe940f08029004e 0xc142398045071a) (w 0xf2c011402788ca 0xcc0a74023830e 0x127c0834029876e 0xc0c18c80bf0236)) (q (w 0x122019c2cb05a6 0x34a05fc0430182 0x88414b40c1825e 0x24c06081ff051a) (w 0x99401f8043017e 0x7fc13f83368087 0xde422a812f034a 0xe401681da8183))))))) (q (q (q (q (q (q (w 0x46406e83e7019e 0x3040218223059a 0x8ac079402d848e 0x11540ff812f0792) (w 0x30613980ee8087 0x664059815506d5 0xb6c060826f02f6 0xc5c1158461064a)) (q (w 0xb8415a83ba819f 0x34e03182fb058e 0x88423083190236 0xe9406781ff05b2) (w 0x8fa021c02d0086 0x28a067c22b0196 0x8b4054800300ce 0x1d422a81ff0456))) (q (q (w 0xe04e8095020a 0x19e1328073017d 0x1540a980f50121 0x5a406b81c30486) (w 0xc5c115832501be 0x34a048c13903f6 0x2440ff82d90442 0x4e4001806706f2)) (q (w 0xde2001c09d012a 0x8ac1e2823f0196 0x20403182ed03fe 0x4e40018263059a) (w 0xd72001c09d012a 0x6409182e30692 0xe41dd82b50572 0x384123826500ee)))) (q (q (q (w 0x5e00b83788033 0xe1401280b306d5 0xe54060807d011e 0x6400b8147074a) (w 0xc3401781c2802f 0xf14039816f048a 0x6c0ec401984ca 0x4f405b812d0426)) (q (w 0x7f40fc82850672 0x27404a82ef0436 0xbbc17e82c70746 0x86c12380950272) (w 0x5c03a8019013a 0x63c05b401783f2 0x46409c813f022a 0x284108820b0102))) (q (q (w 0x38a00bc01700be 0x13403c40198066 0x9613a83a28037 0x402017c1330361) (w 0xd841ba818100e6 0x4a2019c145006a 0xa8c18a81450082 0x91c0d7819b0076)) (q (w 0x4bc19281810136 0x9d41d18315048e 0xee011814e8073 0xe2c05d80330725) (w 0xe401d83b7076a 0xbe0d0802e8067 0x9601980450049 0xeda01cc0450065))))) (q (q (q (q (w 0x1060128039006e 0xedc0208047003d 0x9601980250072 0x6aa019c1170649) (w 0x15c07240398336 0x2ac02583268083 0x2ec1bb404b8606 0x44202bc36f06da)) (q (w 0x105c012805f8132 0x12e05c804a804b 0xc6404b80930475 0x1140628049019a) (w 0x126169809f08c6 0x1741c6802b030d 0xfc0588341070e 0xd9405d836880bb))) (q (q (w 0xb6403881c280c7 0x60419480530066 0x17403181370366 0xfc05a82650682) (w 0x99401f80b10092 0xd8401540338682 0x3ac1c383410302 0xae012803306da)) (q (w 0xe4201fc0bb073d 0x15c015803f0802 0x9a015c0250066 0xd040158463008e) (w 0x2641c64027804a 0x9401383410046 0x9e00983968047 0x98c0a040238046)))) (q (q (q (w 0x8c0a180a08057 0xa2011c0250682 0x105c02f84170132 0x9620b802306ea) (w 0xa61a080170059 0xe1a080170005 0x9401180990052 0x44401d83b6804b)) (q (w 0x7fa014c035082e 0x10c131802b019e 0xa41a080170006 0x9401a8023004a) (w 0x5e02283b68007 0x44400b801908c5 0x26420b80230006 0x5e17384268007))) (q (q (w 0x114c05781f5000d 0xa0412e82190392 0x22404380068033 0x9614180e88047) (w 0x5a014c2890871 0x540084017839e 0x5620183a48023 0x1e2015c1cb01e1)) (q (w 0x74c23a40018002 0x94c135830e805b 0xcba019c04d009e 0xa24220403b8676) (w 0xb0400b403f85d6 0x10e19d8454802f 0x11e0a4808702c5 0xa2000c0050001)))))) (q (q (q (q (q (w 0x8c22440058086 0x44c09240238376 0x8bc1ff402982ee 0x2e0a2800a8093) (w 0xc72015c25d0055 0x6dc0ff404d834a 0x5e0158017014e 0xef2015c0a50521)) (q (w 0xbd2027c0d507d2 0x113c1c740538682 0x17605d83ae80af 0xeca02fc10d071d) (w 0x10d41c74063801e 0xec021843880cf 0x1ac1c7403b807e 0x1ae05e838e8087))) (q (q (w 0xe3a038c157071d 0x52c03c407380e6 0x186030838e80eb 0xe3a037c06f071d) (w 0x5ac1c7407782d2 0x1f60a2838e80f3 0xe3a040c18d071d 0x31c1c7408f8186)) (q (w 0x24e0a9838e8123 0xe3a04ac193071d 0xfd41c74097881a 0x276095838e8137) (w 0xe3a050c423071d 0x6241c740a38686 0x29e250838e814b 0xe3a054c0ed071d)))) (q (q (q (w 0x3541c740af8192 0x2ce0d3838e8163 0xe3a05ac0d1071d 0x56c1c740b782b2) (w 0x6e0a5801a8173 0x2005c00b071d 0x40c1c740018296 0x13e027838e817b)) (q (w 0x2fe18d82870665 0x13e0d7819b009d 0x604038c07d00e1 0x7a039c073009e) (w 0x2cc01583ad0682 0xfa404b80910142 0x1c4021806f0702 0x13c0c08073074e))) (q (q (w 0xae164815c803f 0xac15481b90095 0xf32015c1b9021e 0x10e0dc82c90156) (w 0x43c15680930105 0xac16481b905a6 0xdc04f402b8086 0x12e08e82b68087)) (q (w 0xe22027c13b030d 0xdc1d9406f816a 0x1e400f403781f6 0xde01b809e803f) (w 0x2ba038c08f0711 0x9dc1d44073810a 0xce02880328107 0xe22025c1210095))))) (q (q (q (q (w 0xb2c1c4405180d6 0x216163838880d7 0xe22047c13f0711 0x35c1c4407780ee) (w 0x24e06d83888123 0xe2204fc0d90711 0x3e41c440a181ee 0x23e0478093010a)) (q (w 0x11ba055c33b02a1 0xc2057c22903ae 0xa4050403180e2 0x16400a402982be) (w 0x1460288096802b 0x2e03f80610015 0x1dc04f80890179 0x1dc04a805080b3))) (q (q (w 0x18604e818680a3 0x18203fc45503fd 0x132030c33b00ee 0x7fc194828705b6) (w 0x2ac09d833b007e 0x22602d8398809b 0x1260ff807d0091 0x7fa030c08900c1)) (q (w 0xfc19d8455017e 0xcfc0a3807e812b 0x25e026838280ff 0x8dc04b80bb00c1) (w 0xfc22a8048813b 0xa8c1ce809d0676 0x9cc051403f808a 0xe02024c2370522)))) (q (q (q (w 0xeb40078049009e 0x3f201fc00f007e 0x252024c03f0582 0x2e2027c03f05ca) (w 0x184024804f00ba 0x9201fc00f007e 0xfc02280970072 0x9601f82830146)) (q (w 0x3c0128037075d 0x2ec0514025807e 0xfc141802500c2 0xdfa012c00f0736) (w 0x13405184430072 0x922002c005004a 0x1401283a70106 0x11405d83aa800b))) (q (q (w 0x28a012c02500c2 0x14012807f04fe 0x7fc1518032800b 0x2bc247849700da) (w 0x8a400d800100ea 0xd5411e84770046 0xbca000c22904b2 0x5c02981270032)) (q (w 0x5e111803d0592 0x661dd803b0761 0xdf40088065000d 0x840208367011e) (w 0x7841ce81e3005a 0x2241d08093001a 0x53419240118736 0xd041b081a30302))))))))) (q (q (q (q (q (w 0x441d080850126 0x6e01d83a28023 0x21400d80fd0765 0x4c00780110032) (w 0x66025835a8023 0x94c05682730339 0xe6c1cc82b90452 0x1ec00c800d00b6)) (q (w 0x46008808d0212 0x22400683510735 0xe6a008c01100aa 0x3c00880198036) (w 0x4603481dd004e 0x6e114825908ed 0x112c00380650001 0x8a400683970036))) (q (q (w 0xe6a000c0890022 0x600080890006 0x2008c00500c5 0x2605380018012) (w 0x40048003003d 0x16405280308013 0xc004837300ee 0x39c04640038002)) (q (w 0x26c02a8091035e 0x1dc03780310302 0xe5a001c0010006 0xe00180130056) (w 0x2600080810899 0x26a009c00100f9 0x402b401b8002 0x8600080fe803f)))) (q (q (q (w 0x19a011c00100bd 0x405240258002 0xb600080a88057 0x2ca018c0010161) (w 0x405b40338002 0xe60008078806f 0x1da01dc00100e1 0x4039403d8002)) (q (w 0x106000806e807f 0x142005c0010015 0x402c40458002 0x12600283788003) (w 0x6c048806b0051 0x10401e803b0026 0xa600183988037 0xfc00e83db003d))) (q (q (w 0xe41f4800b04be 0xd0400480130062 0xc4c14880208013 0x4d41ce800b84f2) (w 0xa4017836107e2 0x6612380190036 0x6200ec3110889 0x54024401f8086)) (q (w 0x140168009002e 0x6c00c80290006 0xd41cd4005803e 0xc0088069000a) (w 0xac11f4003800a 0x1a400680230002 0xe6c1cc80030452 0x42c0054005873a))))) (q (q (w 0x9e41f88361023e 0x1604c839d000a 0xc8a004c003073d 0x11ac0028341003a) (w 0xfc41b081310302 0x1600282230346 0x11c01980930115 0x940038231010e)) (w 0x4c01e8001008a 0x61b081810006 0x40048005004d 0xdc1d1800f0736))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2732114 : (runProg 5 (evenMask 217) (s2732114,get4 s2732114 0) p2732114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h16 h28 h32 h33 h44 h52 h56 h58 h59 h62 h64 h79 h91 h110 h120 h122 h123 h126 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R u33 Z3967 33) u79 79)
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2732114 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1932 101),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z546 91),Z2413,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1060 85),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1500,Z3951,Z1500,Z1500⟩⟩,⟨⟨Z141,(R u120 Z2051 120),Z141,Z141⟩,⟨Z614,(R u121 Z2516 121),Z614,Z614⟩,⟨(R u21 Z1133 21),(R u126 (R (R Z3205 u110 110) u122 122) 126),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u32 Z1562 32),(R u33 Z4089 33),(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨(R Z298 u69 69),(R Z2167 u122 122),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z923,(R u120 Z2674 120),Z923,Z923⟩,⟨Z1235,(R u126 (R u120 Z3304 120) 126),Z1235,Z1235⟩,(R Z1760 u97 97)⟩,⟨⟨Z488,Z2258,Z488,Z488⟩,⟨Z989,Z2806,Z989,Z989⟩,⟨(R (R u91 Z1390 91) u123 123),Z3854,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R (R (R (R (R Z1842 u34 34) u35 35) u44 44) u52 52) u164 164)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1986 101),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z558 91),Z2425,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1077 21),(R u121 Z2942 121),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1525 u62 62),(R u33 Z4020 33),(R Z1525 u62 62),(R Z1525 u62 62)⟩⟩,⟨⟨Z161,(R u121 Z2093 121),Z161,Z161⟩,⟨(R (R Z665 u69 69) u79 79),Z2574,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 Z1166 85),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R (R Z1603 u79 79) u96 96),Z4115,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩⟩,⟨⟨Z402,(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z402,Z402⟩,⟨Z929,(R u120 Z2685 120),Z929,Z929⟩,⟨(R u121 (R u91 Z1277 91) 121),Z3501,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z1796⟩,⟨⟨Z496,Z2267,Z496,Z496⟩,⟨Z1001,(R u120 Z2839 120),Z1001,Z1001⟩,⟨(R u91 Z1422 91),Z3910,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z1854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1998 101),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1103 85),Z3105,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1543,Z4038,Z1543,Z1543⟩⟩,⟨⟨Z178,(R u121 Z2106 121),Z178,Z178⟩,⟨Z816,(R Z2591 u122 122),Z816,Z816⟩,⟨Z1182,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1182,Z1182⟩,⟨(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z4126,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z441 65),(R Z2217 u123 123),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z936,(R (R (R (R Z2777 u38 38) u53 53) u56 56) u62 62),Z936,Z936⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3525,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,Z1809⟩,⟨⟨Z500,Z2342,Z500,Z500⟩,⟨Z1026,Z2849,Z1026,Z1026⟩,⟨(R u21 Z1449 21),(R u33 Z3926 33),(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z1866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2042,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z605,(R Z2483 u110 110),Z605,Z605⟩,⟨(R u85 Z1109 85),(R u126 (R u121 Z3138 121) 126),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1547 u96 96),(R u33 Z4081 33),(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨Z187,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z187,Z187⟩,⟨Z883,(R (R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59) u179 179),Z883,Z883⟩,⟨(R u120 Z1215 120),(R Z3262 u123 123),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1752,Z4147,Z1752,Z1752⟩⟩,⟨⟨Z472,Z2251,Z472,Z472⟩,⟨(R u91 Z970 91),(R u126 (R u120 Z2793 120) 126),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1338 u122 122),Z3811,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z1815 u97 97)⟩,⟨⟨Z506,(R u15 Z2392 15),Z506,Z506⟩,⟨Z1038,(R u120 Z2908 120),Z1038,Z1038⟩,⟨(R u85 Z1478 85),Z3939,(R u85 Z1478 85),(R u85 Z1478 85)⟩,(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1934 101),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z547,Z2414,Z547,Z547⟩,⟨(R u85 Z1062 85),(R u121 Z2939 121),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u32 Z1511 32),Z3953,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z158,(R u120 Z2054 120),Z158,Z158⟩,⟨Z615,(R (R (R Z2537 u81 81) u97 97) u117 117),Z615,Z615⟩,⟨(R u21 Z1142 21),(R u126 (R Z3206 u122 122) 126),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R u33 Z4101 33),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩⟩,⟨⟨Z333,(R (R Z2168 u110 110) u122 122),Z333,Z333⟩,⟨Z924,Z2676,Z924,Z924⟩,⟨(R (R (R Z1256 u9 9) u17 17) u27 27),Z3328,(R (R (R Z1256 u9 9) u17 17) u27 27),(R (R (R Z1256 u9 9) u17 17) u27 27)⟩,(R Z1761 u97 97)⟩,⟨⟨Z489,Z2260,Z489,Z489⟩,⟨Z990,(R (R (R Z2830 u39 39) u53 53) u56 56),Z990,Z990⟩,⟨(R (R u91 Z1391 91) u123 123),Z3868,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R (R (R (R Z1844 u34 34) u44 44) u52 52) u164 164)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1995 101),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z565,(R Z2430 u79 79),Z565,Z565⟩,⟨(R u21 Z1078 21),(R u121 Z2943 121),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1532,Z4025,Z1532,Z1532⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),(R u121 Z2096 121),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z690,Z2586,Z690,Z690⟩,⟨(R u85 Z1168 85),Z3226,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z4116,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160)⟩⟩,⟨⟨Z405,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z405,Z405⟩,⟨(R Z930 u81 81),(R u120 Z2686 120),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1288,Z3505,Z1288,Z1288⟩,Z1799⟩,⟨⟨Z497,(R u101 Z2316 101),Z497,Z497⟩,⟨(R (R Z1010 u28 28) u148 148),(R u120 Z2840 120),(R (R Z1010 u28 28) u148 148),(R (R Z1010 u28 28) u148 148)⟩,⟨(R u91 Z1423 91),Z3917,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z1855⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2009,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z592,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z592,Z592⟩,⟨(R u85 Z1104 85),(R u57 Z3118 57),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u126 Z1544 126),Z4041,(R u126 Z1544 126),(R u126 Z1544 126)⟩⟩,⟨⟨Z181,Z2117,Z181,Z181⟩,⟨Z818,(R Z2593 u122 122),Z818,Z818⟩,⟨(R u32 Z1187 32),(R Z3258 u123 123),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z4132,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨Z455,(R Z2219 u123 123),Z455,Z455⟩,⟨Z943,(R u126 (R u120 Z2790 120) 126),Z943,Z943⟩,⟨Z1331,Z3557,Z1331,Z1331⟩,Z1811⟩,⟨⟨Z501,Z2382,Z501,Z501⟩,⟨Z1030,(R Z2858 u117 117),Z1030,Z1030⟩,⟨(R u21 Z1452 21),Z3930,(R u21 Z1452 21),(R u21 Z1452 21)⟩,Z1868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u120 Z2045 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z611,(R Z2484 u110 110),Z611,Z611⟩,⟨(R u85 Z1111 85),(R u121 Z3143 121),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1553,(R u33 Z4083 33),Z1553,Z1553⟩⟩,⟨⟨Z190,(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),Z190,Z190⟩,⟨Z898,(R Z2641 u123 123),Z898,Z898⟩,⟨(R u120 Z1218 120),(R u126 (R u120 Z3292 120) 126),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1753,Z4153,Z1753,Z1753⟩⟩,⟨⟨Z475,Z2253,Z475,Z475⟩,⟨(R u91 Z971 91),(R u126 (R u120 Z2794 120) 126),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1339 u122 122),Z3817,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R Z1817 u97 97)⟩,⟨⟨Z512,(R u15 Z2401 15),Z512,Z512⟩,⟨Z1039,(R u120 Z2909 120),Z1039,Z1039⟩,⟨(R u85 Z1481 85),Z3943,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u101 Z1937 101),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z548 91),Z2416,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1066 85),(R u121 Z2940 121),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u32 Z1512 32),Z3960,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨Z159,(R u120 Z2056 120),Z159,Z159⟩,⟨Z616,(R (R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58) u178 178),Z616,Z616⟩,⟨(R u85 Z1157 85),(R u126 (R (R Z3207 u110 110) u122 122) 126),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u91 Z1592 91),Z4113,(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨Z372,(R (R Z2169 u110 110) u122 122),Z372,Z372⟩,⟨Z925,(R u120 Z2679 120),Z925,Z925⟩,⟨(R u121 (R u91 Z1265 91) 121),Z3357,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R Z1762 u97 97)⟩,⟨⟨Z492,Z2262,Z492,Z492⟩,⟨Z992,(R u120 Z2837 120),Z992,Z992⟩,⟨(R (R u91 Z1392 91) u123 123),Z3901,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,Z1846⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1996 101),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R Z2434 u79 79),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1080 21),(R u121 Z2944 121),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u126 Z1533 126),Z4033,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨Z175,(R u121 Z2100 121),Z175,Z175⟩,⟨(R u15 Z743 15),(R Z2588 u122 122),(R u15 Z743 15),(R u15 Z743 15)⟩,⟨(R u85 Z1169 85),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z4124,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z932 u81 81),(R u120 Z2692 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1305,Z3521,Z1305,Z1305⟩,Z1800⟩,⟨⟨Z498,(R u101 Z2317 101),Z498,Z498⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u120 Z2841 120),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u91 Z1428 91),Z3922,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z1859⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2011,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z596,Z2471,Z596,Z596⟩,⟨(R u85 Z1106 85),(R u126 (R u121 Z3132 121) 126),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u126 Z1545 126),Z4049,(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩,⟨⟨Z182,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z182,Z182⟩,⟨Z821,(R (R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59) u179 179),Z821,Z821⟩,⟨(R u32 Z1193 32),(R Z3259 u123 123),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1749,Z4133,Z1749,Z1749⟩⟩,⟨⟨Z459,(R Z2220 u123 123),Z459,Z459⟩,⟨(R (R (R Z957 u3 3) u17 17) u27 27),(R u120 Z2791 120),(R (R (R Z957 u3 3) u17 17) u27 27),(R (R (R Z957 u3 3) u17 17) u27 27)⟩,⟨(R Z1336 u122 122),Z3602,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R Z1813 u97 97)⟩,⟨⟨Z504,Z2388,Z504,Z504⟩,⟨Z1036,(R u120 Z2906 120),Z1036,Z1036⟩,⟨(R u21 Z1458 21),Z3931,(R u21 Z1458 21),(R u21 Z1458 21)⟩,Z1869⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2048,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z612,(R Z2485 u110 110),Z612,Z612⟩,⟨(R u21 Z1130 21),(R u121 Z3144 121),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u32 Z1557 32),(R u33 Z4085 33),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨Z284,(R (R Z2164 u110 110) u122 122),Z284,Z284⟩,⟨Z920,(R Z2642 u123 123),Z920,Z920⟩,⟨(R u120 Z1221 120),(R u126 Z3293 126),(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z1754⟩,⟨⟨Z478,Z2254,Z478,Z478⟩,⟨(R u91 Z980 91),(R u126 Z2796 126),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1372 91),Z3821,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z1818⟩,⟨⟨(R u15 Z519 15),Z2409,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1040,(R u120 Z2910 120),Z1040,Z1040⟩,⟨(R u85 Z1488 85),(R u33 Z3947 33),(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u101 Z1985 101),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u91 Z554 91),Z2420,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2941 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 Z1514 32),Z4017,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨Z160,(R u120 Z2057 120),Z160,Z160⟩,⟨Z650,(R (R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58) u178 178),Z650,Z650⟩,⟨(R u85 Z1159 85),(R u126 (R (R Z3209 u110 110) u122 122) 126),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u91 Z1597 91),Z4114,(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨Z401,Z2170,Z401,Z401⟩,⟨Z927,(R u120 Z2680 120),Z927,Z927⟩,⟨(R u121 (R u91 Z1274 91) 121),Z3500,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R Z1763 u97 97)⟩,⟨⟨Z495,Z2264,Z495,Z495⟩,⟨Z995,(R u120 Z2838 120),Z995,Z995⟩,⟨(R (R u91 Z1393 91) u123 123),(R u33 Z3904 33),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,Z1848⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1997 101),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z2437,(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1083 21),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u126 Z1536 126),(R u33 Z4036 33),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨Z176,(R u121 Z2102 121),Z176,Z176⟩,⟨Z814,(R Z2589 u122 122),Z814,Z814⟩,⟨(R u85 Z1170 85),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z4125,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z440 65),Z2207,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z934 u81 81),Z2753,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z3522,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,Z1808⟩,⟨⟨Z499,(R Z2325 u110 110),Z499,Z499⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u120 Z2842 120),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1434,Z3923,Z1434,Z1434⟩,Z1865⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2029,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z603,(R Z2482 u110 110),Z603,Z603⟩,⟨(R u85 Z1107 85),(R u126 (R u121 Z3137 121) 126),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u126 Z1546 126),(R u33 Z4079 33),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨Z185,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z185,Z185⟩,⟨(R (R Z824 u79 79) u96 96),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨(R u32 Z1199 32),(R Z3260 u123 123),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1750,Z4140,Z1750,Z1750⟩⟩,⟨⟨Z471,(R Z2221 u123 123),Z471,Z471⟩,⟨(R u91 Z967 91),(R u120 Z2792 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1337 u122 122),Z3756,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R Z1814 u97 97)⟩,⟨⟨Z505,(R u15 Z2389 15),Z505,Z505⟩,⟨Z1037,(R u120 Z2907 120),Z1037,Z1037⟩,⟨(R u85 Z1475 85),Z3932,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z1870⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u120 Z2049 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z613,(R Z2487 u110 110),Z613,Z613⟩,⟨(R u21 Z1131 21),(R u121 Z3150 121),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R u33 Z4087 33),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩⟩,⟨⟨Z287,(R (R Z2166 u110 110) u122 122),Z287,Z287⟩,⟨Z922,(R Z2644 u123 123),Z922,Z922⟩,⟨(R u120 Z1227 120),(R u120 Z3298 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩,Z1755⟩,⟨⟨Z486,Z2256,Z486,Z486⟩,⟨(R u91 Z982 91),(R u126 Z2797 126),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u91 Z1389 91) u123 123),Z3823,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R (R (R (R (R Z1839 u34 34) u35 35) u44 44) u52 52) u164 164)⟩,⟨⟨(R u91 Z541 91),Z2411,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2911 120),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1496,Z3950,Z1496,Z1496⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2732114 ok2732114)
