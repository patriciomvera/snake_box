import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2515110 : Store4 := (node (node (node (node (node (lf 141841429446660) (lf 103366442483872) (lf 136905708339384) (lf 141841429446660)) (node (lf 99516071190675) (lf 14027448519) (lf 3522869) (lf 99516071190675)) (node (lf 12148088997) (lf 68725718556749) (lf 85771570872336) (lf 12148088997)) (node (lf 483379) (lf 9076843046387410583718) (lf 16913186940) (lf 483379))) (node (node (lf 13221568645) (lf 14295867589) (lf 139105000063196) (lf 13221568645)) (node (lf 101165808427156) (lf 123709085573321) (lf 3457353) (lf 101165808427156)) (node (lf 1384489) (lf 139103053717661) (lf 1753240) (lf 1384489)) (node (lf 16711622837) (lf 8389500973) (lf 16711622837) (lf 16711622837))) (node (node (lf 92919001325703) (lf 1646665) (lf 3187075) (lf 92919001325703)) (node (lf 8117414157133615939732) (lf 1744981) (lf 3514795) (lf 8117414157133615939732)) (node (lf 4094009381) (lf 140202833862871) (lf 14228414548) (lf 4094009381)) (node (lf 68723570860061) (lf 1144045712696983758) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 918828892453707908) (lf 1794243) (lf 3375401) (lf 918828892453707908)) (node (lf 123705863938193) (lf 1108007568553951430) (lf 3449251) (lf 123705863938193)) (node (lf 16040452263) (lf 13060772241828601151522) (lf 1753283) (lf 16040452263)) (node (lf 139100905971869) (lf 2023603) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1597573) (lf 811075) (lf 8389615675) (lf 1597573)) (node (lf 99516339658901) (lf 14966972615) (lf 3473719) (lf 99516339658901)) (node (lf 12148056197) (lf 123709890977949) (lf 14362476560) (lf 12148056197)) (node (lf 1482805) (lf 15638257833) (lf 139653010145376) (lf 1482805))) (node (node (lf 13221666949) (lf 56630151028807) (lf 139104060407996) (lf 13221666949)) (node (lf 1269787) (lf 123709085556881) (lf 3359055) (lf 1269787)) (node (lf 1333091880732491784) (lf 9298167940976811278492) (lf 1925272) (lf 1333091880732491784)) (node (lf 16711622809) (lf 16980484269) (lf 16711622809) (lf 16711622809))) (node (node (lf 110511187370117) (lf 1477224663142137864) (lf 3326211) (lf 110511187370117)) (node (lf 516123) (lf 12544200348022960848916) (lf 3408231) (lf 516123)) (node (lf 12685025453) (lf 1144037465621479630) (lf 1925283) (lf 12685025453)) (node (lf 68723570745373) (lf 202317522370608) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 113261375774854) (lf 14027432133) (lf 3506473) (lf 113261375774854)) (node (lf 15100813457) (lf 14832853147) (lf 3416479) (lf 15100813457)) (node (lf 8781505959783715618958) (lf 15637979301) (lf 116561655005256) (lf 8781505959783715618958)) (node (lf 8523341883) (lf 1859795) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 1335443) (lf 1613893) (lf 16980599003) (lf 1335443)) (node (lf 117110136316053) (lf 16040714383) (lf 3277117) (lf 117110136316053)) (node (lf 6912548903) (lf 123709890928845) (lf 1245219) (lf 6912548903)) (node (lf 11363464594523139899412) (lf 15638012073) (lf 16913465468) (lf 11363464594523139899412))) (node (node (lf 13355786375) (lf 127008023060679) (lf 1720444884831944766) (lf 13355786375)) (node (lf 119859250954395) (lf 1008921229187940496) (lf 3490133) (lf 119859250954395)) (node (lf 8560118009301034123400) (lf 6510338139) (lf 98966515908636) (lf 8560118009301034123400)) (node (lf 12819341499) (lf 8523735143) (lf 12819341499) (lf 12819341499))) (node (node (lf 7379454313395251101828) (lf 1044949476249747592) (lf 3514795) (lf 7379454313395251101828)) (node (lf 1318945) (lf 117112082825364) (lf 3285391) (lf 1318945)) (node (lf 15906349229) (lf 1585320401457348640) (lf 14362673192) (lf 15906349229)) (node (lf 16980091067) (lf 1007699) (lf 16980091067) (lf 16980091067))) (node (node (lf 7674638256168252833928) (lf 14832738501) (lf 3260715) (lf 7674638256168252833928)) (node (lf 1368227) (lf 1810525) (lf 3359103) (lf 1368227)) (node (lf 3288670225) (lf 129757540286628) (lf 123159530176596) (lf 3288670225)) (node (lf 17114325179) (lf 17114800375) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 2483101701) (lf 13758963909) (lf 1711436586065690716) (lf 2483101701)) (node (lf 88520954912905) (lf 6510223433) (lf 3178821) (lf 88520954912905)) (node (lf 127005338427527) (lf 123709890863261) (lf 1245251) (lf 127005338427527)) (node (lf 846777897163456660) (lf 1941739) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 891803995215036551) (lf 118211393151111) (lf 1148555360443547838) (lf 891803995215036551)) (node (lf 85837127663781805736280076) (lf 14698586323) (lf 3408225) (lf 85837127663781805736280076)) (node (lf 1532077) (lf 8523604047) (lf 16644276252) (lf 1532077)) (node (lf 9224227824150620029082) (lf 8523735087) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 95118293082253) (lf 1679555) (lf 3522845) (lf 95118293082253)) (node (lf 53328528777233) (lf 122060220809414) (lf 3457393) (lf 53328528777233)) (node (lf 11879702695) (lf 123709958095056) (lf 14362771508) (lf 11879702695)) (node (lf 12684992669) (lf 679987) (lf 12684992669) (lf 12684992669))) (node (node (lf 1220629) (lf 15906480269) (lf 3391797) (lf 1220629)) (node (lf 29139809902597) (lf 53332555767885) (lf 3473791) (lf 29139809902597)) (node (lf 11879686289) (lf 1612345298024710182) (lf 15034138720) (lf 11879686289)) (node (lf 12685090977) (lf 17114783959) (lf 12685090977) (lf 12685090977))))) (node (node (node (node (lf 1106053) (lf 565315) (lf 16712007864) (lf 1106053)) (node (lf 117108257235091) (lf 14966989007) (lf 3359031) (lf 117108257235091)) (node (lf 11342749829) (lf 68725718556701) (lf 10939924496) (lf 11342749829)) (node (lf 12550840499) (lf 9076870067985174806694) (lf 17047404670) (lf 12550840499))) (node (node (lf 11074117765) (lf 14295801989) (lf 139105000063164) (lf 11074117765)) (node (lf 101165338624136) (lf 123709085573265) (lf 3244363) (lf 101165338624136)) (node (lf 1333091880732508196) (lf 139103053652125) (lf 15033630816) (lf 1333091880732508196)) (node (lf 136901614280857) (lf 7315497005) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 110511187370119) (lf 40136939708425) (lf 3227907) (lf 110511187370119)) (node (lf 8117414157133615890572) (lf 1531274456545771588) (lf 3539297) (lf 8117414157133615890572)) (node (lf 3020201997) (lf 140202833862863) (lf 1753123) (lf 3020201997)) (node (lf 33538661785629) (lf 1076488969238724782) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 1171471) (lf 1925339) (lf 3408169) (lf 1171471)) (node (lf 15100813469) (lf 1794139) (lf 3187075) (lf 15100813469)) (node (lf 12819226767) (lf 1892579) (lf 15033983072) (lf 12819226767)) (node (lf 1564735) (lf 2056419) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1204359) (lf 1614019) (lf 8523833435) (lf 1204359)) (node (lf 117108525703317) (lf 13893165199) (lf 3506487) (lf 117108525703317)) (node (lf 6641602578041397330052) (lf 139103053766869) (lf 123154966773776) (lf 6641602578041397330052)) (node (lf 1387141674136125476) (lf 128108608430249) (lf 16644882534) (lf 1387141674136125476))) (node (node (lf 13221798021) (lf 1468229558850871362) (lf 2089087) (lf 13221798021)) (node (lf 3959660571) (lf 1008921229322191048) (lf 3490127) (lf 3959660571)) (node (lf 6789194545579406164104) (lf 9298167940976408625308) (lf 2031768) (lf 6789194545579406164104)) (node (lf 1531963) (lf 15906480301) (lf 1531963) (lf 1531963))) (node (node (lf 92919001391241) (lf 1044949476249747652) (lf 3350935) (lf 92919001391241)) (node (lf 516111) (lf 1531274456545656852) (lf 3424615) (lf 516111)) (node (lf 15906250925) (lf 1843297) (lf 2031651) (lf 15906250925)) (node (lf 11658900734477227884572) (lf 202317522141232) (lf 11658900734477227884572) (lf 11658900734477227884572))) (node (node (lf 1187857) (lf 14832771277) (lf 3522857) (lf 1187857)) (node (lf 303139) (lf 14967070931) (lf 3441021) (lf 303139)) (node (lf 1450033) (lf 15906414757) (lf 14362935368) (lf 1450033)) (node (lf 516143) (lf 1859763) (lf 516143) (lf 516143)))) (node (node (node (lf 1597587) (lf 46734412161093) (lf 16980598971) (lf 1597587)) (node (lf 117108525670533) (lf 1712209) (lf 3326269) (lf 117108525670533)) (node (lf 96218610196615) (lf 139103322218709) (lf 1335448) (lf 96218610196615)) (node (lf 846777897163571364) (lf 893035) (lf 17047683198) (lf 846777897163571364))) (node (node (lf 11208351879) (lf 118210990497927) (lf 1720444884026638398) (lf 11208351879)) (node (lf 119859250946194) (lf 1728595) (lf 3391835) (lf 119859250946194)) (node (lf 8560118009301034107016) (lf 69825498701903) (lf 116558702215196) (lf 8560118009301034107016)) (node (lf 12685107355) (lf 7449927759) (lf 12685107355) (lf 12685107355))) (node (node (lf 24740957921293) (lf 1044949476249731208) (lf 3547567) (lf 24740957921293)) (node (lf 2214830097) (lf 990909030104334484) (lf 3375473) (lf 2214830097)) (node (lf 15906218125) (lf 12986944728738600452128) (lf 16644374568) (lf 15906218125)) (node (lf 12685058221) (lf 1007667) (lf 12685058221) (lf 12685058221))) (node (node (lf 12013707411) (lf 15906480325) (lf 3309867) (lf 12013707411)) (node (lf 1466531) (lf 53332555817045) (lf 3383707) (lf 1466531)) (node (lf 11879702697) (lf 1892455) (lf 15772319828) (lf 11879702697)) (node (lf 17114325167) (lf 16712130791) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 4630585349) (lf 14295834821) (lf 1711436586065690684) (lf 4630585349)) (node (lf 101715094446217) (lf 53331750363153) (lf 3293511) (lf 101715094446217)) (node (lf 783718705347707014) (lf 139103322218653) (lf 1597592) (lf 783718705347707014)) (node (lf 170428463464486) (lf 1958123) (lf 170428463464486) (lf 170428463464486))) (node (node (lf 1122313) (lf 127007486173319) (lf 1148555359906676926) (lf 1122313)) (node (lf 85837127663781805736230924) (lf 14295916691) (lf 3440993) (lf 85837127663781805736230924)) (node (lf 1532079) (lf 123710025195735) (lf 138548935098396) (lf 1532079)) (node (lf 1548349) (lf 140203773452495) (lf 1548349) (lf 1548349))) (node (node (lf 112710479093893) (lf 1794253) (lf 3522847) (lf 112710479093893)) (node (lf 88521223381137) (lf 135254830145746) (lf 3482023) (lf 88521223381137)) (node (lf 12819243183) (lf 123709958095008) (lf 16644472884) (lf 12819243183)) (node (lf 16980091053) (lf 1666398938913718322) (lf 16980091053) (lf 16980091053))) (node (node (lf 46732801187861) (lf 8707854109071898083468) (lf 3424565) (lf 46732801187861)) (node (lf 10773096719422698307588) (lf 68725987057749) (lf 3506559) (lf 10773096719422698307588)) (node (lf 11879653521) (lf 1612349146650951718) (lf 15436791910) (lf 11879653521)) (node (lf 12685025441) (lf 16577781975) (lf 12685025441) (lf 12685025441))))) (node (node (node (node (lf 1204357) (lf 581699) (lf 8523849851) (lf 1204357)) (node (lf 117108525670547) (lf 16040730831) (lf 3408183) (lf 117108525670547)) (node (lf 99517413499013) (lf 123709890978005) (lf 13087408144) (lf 99517413499013)) (node (lf 12148170899) (lf 16712016103) (lf 15033262176) (lf 12148170899))) (node (node (lf 13221601413) (lf 7822338331541218279556) (lf 139104999932092) (lf 13221601413)) (node (lf 101165808427144) (lf 123709085556937) (lf 3293515) (lf 101165808427144)) (node (lf 10920688686960707141640) (lf 8265136760400524181660) (lf 15436284006) (lf 10920688686960707141640)) (node (lf 12416524441) (lf 13429788191944845393964) (lf 12416524441) (lf 12416524441))) (node (node (lf 84122371432581) (lf 1477224663142154308) (lf 3252619) (lf 84122371432581)) (node (lf 778273) (lf 1531274456545771540) (lf 3342691) (lf 778273)) (node (lf 7315234853) (lf 140202699612375) (lf 1753251) (lf 7315234853)) (node (lf 68723570810925) (lf 1144045712696787118) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 5301739535) (lf 1053962173398220994) (lf 3424553) (lf 5301739535)) (node (lf 10805780625) (lf 104576584825608357357961242) (lf 3375485) (lf 10805780625)) (node (lf 16040583343) (lf 15906709701) (lf 2031683) (lf 16040583343)) (node (lf 516155) (lf 2056403) (lf 516155) (lf 516155)))) (node (node (node (lf 1335431) (lf 1630403) (lf 8523833403) (lf 1335431)) (node (lf 99516071190661) (lf 16040845519) (lf 3522871) (lf 99516071190661)) (node (lf 1368103) (lf 121510733455517) (lf 16644177936) (lf 1368103)) (node (lf 1387141674136125460) (lf 16712016073) (lf 2031723) (lf 1387141674136125460))) (node (node (lf 7231862348606289805445) (lf 118211393167559) (lf 1720444884832075870) (lf 7231862348606289805445)) (node (lf 6107144219) (lf 941365585509941392) (lf 3391829) (lf 6107144219)) (node (lf 8560118009301034123428) (lf 1826911) (lf 16912679036) (lf 8560118009301034123428)) (node (lf 4228358203) (lf 1135037413930401964) (lf 4228358203) (lf 4228358203))) (node (node (lf 110511187435657) (lf 936859236700815496) (lf 3416479) (lf 110511187435657)) (node (lf 778303) (lf 120960574963908) (lf 3457383) (lf 778303)) (node (lf 12684992677) (lf 1585320401457348688) (lf 2031779) (lf 12684992677)) (node (lf 12685107381) (lf 202317387923504) (lf 12685107381) (lf 12685107381))) (node (node (lf 6493974569610265067656) (lf 15906513101) (lf 3162411) (lf 6493974569610265067656)) (node (lf 811043) (lf 16846151899) (lf 3506557) (lf 811043)) (node (lf 3288719401) (lf 129757943185604) (lf 16644636744) (lf 3288719401)) (node (lf 8523341871) (lf 1728691) (lf 8523341871) (lf 8523341871)))) (node (node (node (lf 873787397950718084) (lf 46734143692805) (lf 17114816731) (lf 873787397950718084)) (node (lf 6641530511650192507012) (lf 53331750412361) (lf 3350935) (lf 6641530511650192507012)) (node (lf 127005338443943) (lf 123709890928797) (lf 11275534376) (lf 127005338443943)) (node (lf 846777897163571348) (lf 909419) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 13355835527) (lf 127007083520135) (lf 1148555360443678942) (lf 13355835527)) (node (lf 1286173) (lf 6107603027) (lf 3318163) (lf 1286173)) (node (lf 10994736881380318609442) (lf 6510338127) (lf 14362574876) (lf 10994736881380318609442)) (node (lf 12550824091) (lf 7449927727) (lf 12550824091) (lf 12550824091))) (node (node (lf 42333143965709) (lf 12175328519692063703106) (lf 3383707) (lf 42333143965709)) (node (lf 6509830173) (lf 120960574849172) (lf 3408241) (lf 6509830173)) (node (lf 1433647) (lf 1585320401457250336) (lf 13087703092) (lf 1433647)) (node (lf 12685058205) (lf 811091) (lf 12685058205) (lf 12685058205))) (node (node (lf 12013756563) (lf 13758931085) (lf 3326251) (lf 12013756563)) (node (lf 1351717) (lf 68725718605909) (lf 3408255) (lf 1351717)) (node (lf 11879702673) (lf 1612349146651181126) (lf 16644735060) (lf 11879702673)) (node (lf 12819341473) (lf 16712130775) (lf 12819341473) (lf 12819341473)))) (node (node (node (lf 10000343173) (lf 117111478853765) (lf 1711436586065559612) (lf 10000343173)) (node (lf 828750302635262088) (lf 5436416017) (lf 3408201) (lf 828750302635262088)) (node (lf 1035923583082487970) (lf 139103053717709) (lf 13423018056) (lf 1035923583082487970)) (node (lf 12416622761) (lf 1941613) (lf 12416622761) (lf 12416622761))) (node (node (lf 40134926016521) (lf 127008023044231) (lf 1148553160883421374) (lf 40134926016521)) (node (lf 6936696433977169445004) (lf 14698602707) (lf 3473761) (lf 6936696433977169445004)) (node (lf 1053944579064430754) (lf 140202833862875) (lf 12080930868) (lf 1053944579064430754)) (node (lf 33539064504349) (lf 140203773452463) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 774704907479523460) (lf 1695939) (lf 3178789) (lf 774704907479523460)) (node (lf 10805813401) (lf 135254360342726) (lf 3391859) (lf 10805813401)) (node (lf 16040468655) (lf 123709957996704) (lf 14228676692) (lf 16040468655)) (node (lf 16980091037) (lf 2056439) (lf 16980091037) (lf 16980091037))) (node (node (lf 46732801122309) (lf 1695823) (lf 3473717) (lf 46732801122309)) (node (lf 11611218085) (lf 53332555767837) (lf 3539327) (lf 11611218085)) (node (lf 797232803100295312) (lf 9076870068535266394310) (lf 1925334) (lf 797232803100295312)) (node (lf 104466222612640) (lf 16712122600) (lf 104466222612640) (lf 104466222612640))))) (node (node (node (node (lf 1335429) (lf 680003) (lf 8389615707) (lf 1335429)) (node (lf 86321931657349) (lf 14027448463) (lf 3424567) (lf 86321931657349)) (node (lf 12148121765) (lf 139103322218715) (lf 116557896908816) (lf 12148121765)) (node (lf 837768498751226002) (lf 15638257865) (lf 16644833376) (lf 837768498751226002))) (node (node (lf 11074183301) (lf 1630279) (lf 1139548160517701820) (lf 11074183301)) (node (lf 828750302635262088) (lf 114912724066449) (lf 3342667) (lf 828750302635262088)) (node (lf 1333091880732508168) (lf 9298167940976811344028) (lf 1245291) (lf 1333091880732508168)) (node (lf 16711622825) (lf 16980484301) (lf 16711622825) (lf 16711622825))) (node (node (lf 92919001325701) (lf 1477224663142154248) (lf 3293443) (lf 92919001325701)) (node (lf 6375858209) (lf 1531270608053633044) (lf 3359079) (lf 6375858209)) (node (lf 11879686309) (lf 140202699579599) (lf 15033720928) (lf 11879686309)) (node (lf 68723570810909) (lf 202317522370640) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 113261375783055) (lf 1679437) (lf 3457321) (lf 113261375783055)) (node (lf 15100813465) (lf 14967087323) (lf 3391869) (lf 15100813465)) (node (lf 16040452239) (lf 15906709669) (lf 2031811) (lf 16040452239)) (node (lf 8523341883) (lf 2056371) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 1597575) (lf 1728707) (lf 17114833147) (lf 1597575)) (node (lf 117108257235077) (lf 14966972559) (lf 3359035) (lf 117108257235077)) (node (lf 3154452519) (lf 139103053766813) (lf 10470227996) (lf 3154452519)) (node (lf 1387137825643986964) (lf 16712016041) (lf 2031851) (lf 1387137825643986964))) (node (node (lf 11208302727) (lf 113812943986823) (lf 1720444884832075838) (lf 11208302727)) (node (lf 119857237680274) (lf 1008921229322158224) (lf 3424597) (lf 119857237680274)) (node (lf 8560118005452542083208) (lf 69825498701915) (lf 17046896766) (lf 8560118005452542083208)) (node (lf 94905178124558541550665754) (lf 1957999) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 110512261243017) (lf 1044945627757707400) (lf 3449251) (lf 110512261243017)) (node (lf 10551960982613844508686) (lf 120960574963860) (lf 3309933) (lf 10551960982613844508686)) (node (lf 11611185293) (lf 12986944728738600452128) (lf 116559507521576) (lf 11611185293)) (node (lf 12685107357) (lf 1007715) (lf 12685107357) (lf 12685107357))) (node (node (lf 7674638256168252850312) (lf 14027432077) (lf 3244331) (lf 7674638256168252850312)) (node (lf 1351843) (lf 14967070875) (lf 3539325) (lf 1351843)) (node (lf 3288703017) (lf 129757943185572) (lf 14363033684) (lf 3288703017)) (node (lf 1040447) (lf 1126035161941164210) (lf 1040447) (lf 1040447)))) (node (node (node (lf 1409359877) (lf 11953832472922519257092) (lf 2072701) (lf 1409359877)) (node (lf 7822230220957683957892) (lf 5436448841) (lf 3547567) (lf 7822230220957683957892)) (node (lf 127004935774343) (lf 139103322218701) (lf 12080840756) (lf 127004935774343)) (node (lf 828761849185206420) (lf 876643) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 13356032135) (lf 127008023109831) (lf 1148555360443678910) (lf 13356032135)) (node (lf 85837127663781805736280084) (lf 14430150867) (lf 3375457) (lf 85837127663781805736280084)) (node (lf 1433773) (lf 8523620447) (lf 123155772080156) (lf 1433773)) (node (lf 16845856923) (lf 8523735119) (lf 16845856923) (lf 16845856923))) (node (node (lf 95117487743109) (lf 1695949) (lf 3490077) (lf 95117487743109)) (node (lf 6509830161) (lf 1108007568553951430) (lf 3441009) (lf 6509830161)) (node (lf 7449468967) (lf 1585320401323032608) (lf 116560312827956) (lf 7449468967)) (node (lf 16980091061) (lf 811059) (lf 16980091061) (lf 16980091061))) (node (node (lf 945853788618653843) (lf 15906611405) (lf 3375413) (lf 945853788618653843)) (node (lf 29140078370853) (lf 68725718605853) (lf 3441023) (lf 29140078370853)) (node (lf 11879686313) (lf 1612349146651181094) (lf 138552693194836) (lf 11879686313)) (node (lf 12819308705) (lf 17114783975) (lf 12819308705) (lf 12819308705)))) (node (node (node (lf 11074084997) (lf 13490495621) (lf 1711436585126035516) (lf 11074084997)) (node (lf 87971199090824) (lf 6510223377) (lf 3424585) (lf 87971199090824)) (node (lf 1035923583015338118) (lf 121510330736797) (lf 14228324436) (lf 1035923583015338118)) (node (lf 12416622745) (lf 8389501005) (lf 12416622745) (lf 12416622745))) (node (node (lf 84122371432583) (lf 8486430125394151096454) (lf 3162371) (lf 84122371432583)) (node (lf 8117288054694580748428) (lf 14430134419) (lf 3490145) (lf 8117288054694580748428)) (node (lf 7315267629) (lf 123710025162959) (lf 1597603) (lf 7315267629)) (node (lf 68723570860085) (lf 131407143362735) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 918828891648401540) (lf 1794255) (lf 3227941) (lf 918828891648401540)) (node (lf 123705863938201) (lf 135254830145734) (lf 3252619) (lf 123705863938201)) (node (lf 12819226791) (lf 123709823778976) (lf 1753155) (lf 12819226791)) (node (lf 139100905971885) (lf 2023635) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 86321931657363) (lf 100949364644900102929432590) (lf 3506485) (lf 86321931657363)) (node (lf 99517145063557) (lf 68725987057693) (lf 10201726992) (lf 99517145063557)) (node (lf 434227) (lf 9076870068535266394278) (lf 2031830) (lf 434227)) (node (lf 104465954111648) (lf 16712122552) (lf 104465954111648) (lf 104465954111648))))))
set_option maxRecDepth 65536 in
private def p2515110 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7bc2cac4050861 0x10641e882c28b2f 0x7c40f9813c8b33 0x166e1e8843083e3) (w 0x16760ea819f0329 0x167e1fc834705ad 0x165a241c4f30905 0x13a427345a1866e)) (q (w 0x66a2d2c4b90b47 0x3ec09a81ed021e 0x1104222845d08de 0x10fe000843f0886) (w 0x10d2220c3b1085d 0x2ca22ec3df07ca 0x2fe05f80c30366 0xb6a0d9c40f0841))) (q (q (w 0x13cc27845a787f2 0xb641ef82de8b53 0xb7e19f822d05b3 0x108226ac5a309a9) (w 0x103c21245ab87ba 0x6a40d285528b5b 0x16c60eb85ac8b5f 0x16ce27884f3096d)) (q (w 0x8cc01c45b586aa 0x16e624184768b6f 0x12e42ddc4e90959 0x16fe1c8836c8b7b) (w 0x12fa2e0c2310701 0x170e1a984bf8982 0x14aa2e2c23105b9 0x14562d78515034e)))) (q (q (q (w 0x108a257c4e1095d 0x8cc16c45c7881e 0x14c404885328b93 0x172e1f081948a63) (w 0x160a0bbc1770279 0x134a2e6c3f107ea 0x114422b45cf89e6 0x11cc25a84a488af)) (q (w 0xffa2e8c13504aa 0x8cc00a45d387ea 0x4d422584748bab 0x175e15b82ce88eb) (w 0x155a209c4130279 0x14c629880890116 0x9422ecc321059d 0x4f22edc24f04d2))) (q (q (w 0x13a423c45dd828e 0x15342b380148bbf 0x12c4260847e8acf 0xd5a163c2c7031e) (w 0x12c22f0c2cb0b7a 0xbec29645e38982 0x175610685d48bcb 0x10c2263c4f3098d)) (q (w 0x11cc09a440b8816 0x179e1f883fe88e7 0x173e1e585cf09e1 0x77410045e98866) (w 0xbfc20e45eb81ba 0x17be10d82d08bdb 0x29206cc0d906a5 0x88c16845f1809a))))) (q (q (q (q (w 0x11e427484628be7 0x17d61ec818c88f3 0x12ec24fc4e1093d 0x10d2123c355048e) (w 0x138424345f7881e 0x10c40cd848789ee 0x115427885a08bf3 0x13c601e84fe88ab)) (q (w 0x46a2fdc4df0885 0x119208dc0f10242 0x135e26b846589c2 0x17ec25145fd8246) (w 0x10722fdc2550002 0x1272226c44d09ce 0x66a24ec4ad09d2 0x41c0c944ad82fe))) (q (q (w 0x17fe2d9843089cf 0x1392224c44b0891 0x12fc1a6444b88aa 0x11562d0833709f6) (w 0xb122d0c41107dd 0x17e2300c2fd00f6 0xfcc1fe460383de 0xd5614f83548c0b)) (q (w 0xb12257c4af09d5 0x13ac258841d07a2 0x11ec23f844f08a2 0x11142218000889f) (w 0x111619b83508887 0x1232228c45308d5 0x45409e446b88a6 0x114e2298480822b)))) (q (q (q (w 0x632225c44b0839 0x11bc09a444f889e 0xf5e1eb819a88df 0x95220cc3d10831) (w 0x73409e447b8946 0x123626d84d88903 0x61a250c4db0941 0xea41b7407580ea)) (q (w 0xdbe1e98430830f 0x10da233c4db08cd 0xf4c20e44a3881e 0x88c16a44b1831a) (w 0x13ae10d82cc89b3 0x13b6276847f0961 0x1bc036826f0555 0x71c03d844e8557))) (q (q (w 0x181e15b82da889f 0x6de0db81b507dd 0x65a240c1d30901 0xadc16846098212) (w 0x113e181844e8c17 0x1202306c38d0805 0x183e0ff81fd02ea 0xf8421183670325)) (q (w 0xd9e20183ff07ba 0x108c1f381470325 0xec421641478296 0x184e18182c48c23) (w 0x2ae05580ad0ba1 0xb5a2e7c5cf0859 0x4f230ac2bd0676 0xdc20e7c1cf03b2)))))) (q (q (q (q (q (w 0x53c06141d98422 0x185e01780a4829f 0x186618b82a506bd 0x173a1b3c1d706cd) (w 0x136c26645cf880a 0xcec184835a899b 0x29400e80a089b7 0x187604481988c37)) (q (w 0x177230fc15903fd 0x184c29c45dd82b6 0xe02310c0790112 0x60c2ee46238062) (w 0x189610081950332 0x173a313c09105a1 0xfac0c945cf8762 0x18ae14e82488c53))) (q (q (w 0x189a1f5c3eb032d 0x9b41af4627856e 0x112622480008c5b 0x2dc05d80530155) (w 0x8d412840ab81a6 0xf261d883c88c5f 0x141a27fc17109fd 0xcc036463182e2)) (q (w 0x13842654033805e 0x1386196835a8997 0x7460ed81d10279 0xdc222dc49708b5) (w 0x18d6210863387c6 0x18941f383990845 0x18960eb81fd032a 0x10ee21d83dd0879)))) (q (q (q (w 0xf0208ec0f10239 0xe6c1e143c18736 0x8fe106823e8787 0x47a112c20b0449) (w 0xe6c1e2411f81e2 0xe661cc83ac8737 0xff2085c0ef0215 0x6d403a43ad87ea)) (q (w 0x6d61fa840080eb 0x16721e2c0ef0bb9 0xe4c1d2443d8112 0x85e1018216874b) (w 0xd82102c2050455 0x3ac07d422b872e 0x51e0ef814681f7 0x2075c0eb087d))) (q (q (w 0x11b409a4001888e 0x4d6238813483bf 0x9520d7c48f035d 0x129c12a4361894a) (w 0xe5e254827e84ab 0xb9213fc4ab04fd 0x131411542e58966 0xf6e26e83da8457)) (q (w 0xe5a0d7c4f3035d 0x13a4172439789e6 0xf6e27483da85cb 0x116213fc4c104fd) (w 0x138c0ef443f892e 0x111e26f845e83bf 0x126a09ac4d10269 0x12d40004459896a))))) (q (q (q (q (w 0xd8625a83608003 0x5222fc4950925 0x83c00a425d84ba 0x82e1058014841f) (w 0x52106c20d0029 0x98400a425984b2 0x11b62ae801484c3 0x52238c5610029)) (q (w 0x158c00a448f8a36 0x12562aa80148927 0x99200ac5050029 0x14fc13240138026) (w 0x260048264892f 0x125a007c00f04c9 0x3cc03a42658a92 0x3b6076822a80eb))) (q (q (w 0x11c2115c54108d9 0x144c247446d8a8a 0x123e2a3849288e3 0x52249c53d0929) (w 0x4c2b340158a06 0x12562c78009001e 0x125e0ad816300d9 0x92224dc2b50bf5)) (q (w 0x52c20944a58532 0x10e20a5c429084a 0x5d409e4413881e 0xcbc20544a782f2) (w 0x12a61f282dc8817 0x15342c784a70a19 0xd8426783a48957 0x102c2d9835086c3)))) (q (q (q (w 0x104a1d2c2f3065e 0xd1424a44b387f2 0x128c259828d096b 0xcdc21944c187f2) (w 0x9dc21244c583de 0x103c2e384c1099f 0x7a60f484308983 0x704204c4090839)) (q (w 0x10c6118837c8383 0xae077802b0415 0x134616882710651 0x11b226ec0130419) (w 0x15f40098009001e 0x138e11382d889bf 0x13a6199832f08f5 0x13ce07980ef0325))) (q (q (w 0x1372281c22705c1 0xb2a26ec22d0466 0x8412545058b7a 0x5941e1402184a2) (w 0x94625985f70497 0x932259c4cf0b8d 0xafc10744cf854e 0xb5e1a282d68a37)) (q (w 0xc9a29fc2990699 0xd72193c32b04b6 0x234053432b8542 0x2c02845418092) (w 0x186c05080a5012e 0x1556018823e8a93 0x157616d82dd067e 0x642017c02f0c45))))))) (q (q (q (q (q (q (w 0xd4a2b0c0f508a6 0x113427a45638b4a 0xbfc0e38595080a 0xb6c144823e889b) (w 0xecc11483748b2b 0x16961d884328b3b 0xd422eec2b705b9 0xedc21643518bfe)) (q (w 0x17ee15b82cc885b 0x632273c1d309cd 0xa416745ff82fe 0x39c1ad4029859a) (w 0x6540c2802a8c37 0x35c1aa402b8332 0x16e02d80be86ab 0x10a2311c3fb05b9))) (q (q (w 0xfec2e2463783ba 0x18e60ee84248b8b 0x18ee080819d0331 0xea420781db0845) (w 0x3ee22380fa8753 0x100a211c2a306b9 0xb720d3c1a7071e 0xb6a223c2db0512)) (q (w 0x6840ca463d87ea 0x19060d485d28c7f 0x14662b2855f0a32 0x157e167827105a1) (w 0x167a268c4d1059d 0xd1c31e4643846e 0x19160d484028c7b 0xf6a323c1a90bcd)))) (q (q (q (w 0xe1430243db82fe 0x181618882d4870b 0x174a1fec3f107f9 0x6dc05946498342) (w 0x8e611c82d8836f 0x181a325c1a907fd 0xa341cd460787ea 0x19361c0837d0232)) (q (w 0x10e2327c0e306b5 0xfc4125c4350496 0xd9e0d0836687e3 0x10d602081a50261) (w 0x194615b808b0bb1 0x93a329c1c70319 0xf9416d4655846a 0x18b4214465787ba))) (q (q (w 0x194e0bf86528c5b 0x2040c282bf00ed 0xe660a9839880ef 0x108232cc2bb0bdd) (w 0x9b4166865b87ca 0x124126465d84d2 0x198615e82da8cbf 0x10ca2e2c2bf0b89)) (q (w 0x22c2eb44338b6a 0x10c141824c8b6b 0x2442eb466385b2 0x199e10d85fa8ccb) (w 0x29232cc0830cb1 0xc4c16646698086 0x19b604881968cd7 0x8aa337c25b0691))))) (q (q (q (q (w 0x15cc00780090026 0xb6c11e851a8457 0x64a28dc3fb05b2 0x5da2b9c1010306) (w 0x7b42e8417782e6 0x1f4224467183ce 0x3c00984708ce7 0x3a238c5290012)) (q (w 0x4aa33ac2a1054a 0xb5a00ec027003a 0x17b2013c3f9057a 0x107a16bc405038e) (w 0x177c0e2818b028a 0xfb40cb41458b46 0x19de048863a8bdb 0x6d2218c3630861))) (q (q (w 0x135c1e541b5871e 0x19e60d185d289af 0x15ca29fc2fb0a7d 0xd7a2b9c19d039a) (w 0xe341d642838506 0x144432085428cf7 0x69402380a68a23 0x18b618b862c8a87)) (q (w 0x19f60b581bb0401 0x152a18ac315059d 0x82407645118a22 0x82613c839881db) (w 0x197213cc2b70c79 0x103c259439984d6 0x152e0d086248967 0x9421b0c39306c1)))) (q (q (q (w 0x95c157425187f2 0xbe412a42af8562 0x13c428e42b185e6 0x1896139842889e3) (w 0xf6420e84af0c25 0xf5c1bb43d387a6 0xf6604080a087af 0xb2257c0e7014d)) (q (w 0x75c11183710412 0x11c07f819907d6 0xb4a016c19f0122 0x964130820b0652) (w 0x4f4089812a81ff 0x3fc131804102ee 0x3cc1f6818509a2 0x7340ea8101032e))) (q (q (w 0x24433b81d303ae 0x1402016c02d033e 0xd6a07fc0d501ae 0xf4421641138506) (w 0xf2c09f8360832f 0xdc16c413f878e 0x98e01882d88413 0xa0e1fd82310c29)) (q (w 0xd8615482a30011 0x126a055c5110155 0x144422443eb8a22 0x110e2888442885b) (w 0x11ca000c5110001 0x144423a44498a22 0x11be288846e88e7 0x4d20efc51103bd)))))) (q (q (q (q (q (w 0x14442e841358a22 0x126e288867088eb 0x159a280c5110ce5 0x10c2288c07f010e) (w 0x42244431870e 0x17461c4837e8003 0x952309c04b0255 0xa642f445018a02)) (q (w 0x18f614c83ca8c2b 0x189232ec42d04a9 0x39c1af462584e2 0x54c0a880c28ce3) (w 0x456078811482a3 0x114253805700d9 0xc0c03d84b080db 0x19720a9c5a30bbe))) (q (q (w 0x119427b44a78426 0xec4088842f0246 0x17c05e4465880a 0xdfc01b837c80bf) (w 0xdf608884ac817b 0x11d21bfc4050881 0x23c25744b18742 0x4a423c818a895f)) (q (w 0x19761fb843688f3 0x28a339c3f70945 0x1fc10646778106 0x36e06d809f010e) (w 0x64a33fc2b70cd5 0x155404f43e187c2 0xdc16e455585ba 0x1a0e1da84748d03)))) (q (q (q (w 0x15f61ff83f50af9 0x4a2342c08b0141 0xfc052412981ea 0xd601a823e8d0f) (w 0x14a62be81a90a51 0x11ba218c3fb0861 0x14a42c7457d8772 0x24e04984d88a53)) (q (w 0x18441bbc3cf06ed 0x374342458f8762 0x1a1603e84428c23 0x4d60e581350921) (w 0x18e2248c1d70401 0x39c2484639881e 0x10340f44689833e 0x5fc07b80ea83d3))) (q (q (w 0x5bc0b6846e81d7 0x1a2e0cf8198881b 0xdb2346c11106f5 0x14a40f8436d87c6) (w 0x4f6294813c83e3 0x73a240c5290901 0x14a41e241cf8a52 0x74629481d0878b)) (q (w 0x22307c5290c1d 0x14a40a540098a52 0x3e294800e8297 0x1372009c5290025) (w 0x14a40bb44dd8a52 0x19d6294867482ef 0x1b21b0c52906c1 0x14a408a406d8a52))))) (q (q (q (q (w 0x3740738536822b 0x3c00484928a53 0x15cc0bb44938026 0x11cc07644918922) (w 0xb9620382e481db 0x4ca1dac3b50795 0x4042b9839102ee 0x1246279849088e7)) (q (w 0x10ba253c215094d 0x3f40c345378772 0x61e184849481fb 0xc2615182a90929) (w 0x12c230ec1e10c39 0x55c21744b1873e 0x61e18c818682af 0x47a117c22f001d))) (q (q (w 0x16f41a6411f82b2 0xcf424a4159858a 0x16f6181850e867b 0x1a3e18383170929) (w 0x1a462c386190ad9 0xe9c10c836d0841 0x6b40a0813486db 0x50626983c6826b)) (q (w 0x52a075c0f901d5 0xf4315414b82b6 0xea61d481f0835b 0xe341fe43c78872) (w 0x10dc1468412871b 0x80c253428d881e 0x3ae075818e8407 0xea40e883bd0ce5)))) (q (q (q (w 0x5dc08a812c87fb 0xd8c2b9810101fa 0x131c2d4858e81fb 0x2ec02a80aa822b) (w 0x4b618784248157 0xe20bbc36f031d 0xf0c251436f8086 0xe9c19184208787)) (q (w 0xdf424385a48827 0xf0e14683c2890f 0xd6a251c3b30d05 0x3dc0c5433d867a) (w 0x2ce17780b28317 0x11ca1f5c20707d5 0x6742484473833a 0xd5619b83548923))) (q (q (w 0x1b21e9c30307a5 0xe4c258406d800e 0x3f61c480fc8727 0x100a1cac3950945) (w 0x10841ef82cd06ca 0x100e1ff83dd0626 0x1b2248c1d70921 0x71c0a9406d81ca)) (q (w 0x3f60ce80fc82a7 0x6760f080890b95 0x5da121c243024d 0x118c23085a90bbe) (w 0xcf6089833c82ef 0xcf434783430655 0xcf62c3856d0d22 0x11021a1c48d0911)))))))) (q (q (q (q (q (q (q (w 0xaec2ec444186ee 0xc8431b4085810a 0xc861fe85ac8577 0x118e18383170455) (w 0x52e0fe814b0401 0x128e185831d0929 0x1122253c15b0279 0x82a224c1bd0386)) (q (w 0x884132800f0026 0x38c0a544b18446 0xe8c2be44d383ba 0x103414b83cd0796) (w 0x43c256429788f6 0xa4401c43a383da 0x742148c23b0706 0xf360ff820102be))) (q (q (w 0x103618582b90599 0xb4a146c3a90519 0x24007820f012a 0xe9c25882650026) (w 0x46411d838285a7 0x196c3354119877e 0x8ee18984b105a6 0x104c0078265041d)) (q (w 0x19ac042809307ca 0x21618984b10476 0x932049c4f30a79 0x58c0e8422f845e) (w 0x394037820103fe 0x8ee0d2817b0096 0x3bc07886130029 0x560088007001a)))) (q (q (q (w 0xb12078c2b70be5 0x43c00042d38bea 0x3e410a82c68003 0x57e0af861e858f) (w 0x96c12f80e90559 0xefe183835906b6 0x14ac21281f90c19 0xc1c1ad8411077e)) (q (w 0x10a21dfc3070c36 0xcaa0fcc3a703f2 0x4c04b432b867e 0xc6c0738548884b) (w 0xa04007823e88f7 0xc1c073835d05b2 0xcfc34744f3862e 0x11ec0d484f30a93))) (q (q (w 0x11ec0d4868e89e7 0xcfc11b82d888f7 0x11ee279847b0ae7 0x18c431a80f508f1) (w 0x9a401e817f0376 0x141c2ab862d04da 0x19c42b4822b0a9e 0x39c1ad833b0226)) (q (w 0x18d4233812888f3 0x5c403d818d08fa 0xf40dd81dd0a72 0x15b4316826d04d2) (w 0x5fc2a984950a1a 0xcec08986710c82 0x4a623c80e706b6 0x11ee320847b0ab6))))) (q (q (q (q (w 0x44c33884930552 0x11f6073835b0676 0xcec23e83090251 0x1904073867106b6) (w 0xa8c34741298582 0x39c2a4835c8547 0xa8c23d43098c82 0xc2409482c10c82)) (q (w 0x108c23d41298252 0x39c1898463067e 0x82c33f42a38252 0x8ac007801304ca) (w 0xab2115c2a906c2 0xcec11584790732 0xa8c338835b0226 0x108a094c0e70252))) (q (q (w 0x5f4347822b867e 0x51c0fe814b02b6 0x1a240cf81d70126 0x190407381290312) (w 0xaa400e80608253 0x74411d83cd092e 0x542f580a703b6 0x5ec025820103fe)) (q (w 0x560d280e700d6 0x19c418983070849 0x540738491055a 0x4a40d281730bd6) (w 0x57c1f185d0802b 0x6940b981ff02ca 0x16ac2ae842101ce 0x9b404b80a5057e)))) (q (q (q (w 0x5418b86710732 0x6940b985eb0922 0x17fa00ac0e70252 0x1ae242807b0bbe) (w 0x4a40d280150141 0x742a1401581ce 0x39c0b9815f002a 0xefa00ac129034a)) (q (w 0x3bc31a401d8676 0x19c40e8826d04d2 0x125407383170c5a 0x5600e8641002a) (w 0xcfc1ae828105b1 0x125200ac0e7002a 0xcac00e86190c82 0x12a200ac0e7002a))) (q (q (w 0x4a6210809787ba 0xb6416e82eb0691 0x19e14780668297 0x4ee09c813b02f9) (w 0xe4a0afc1c50315 0xbfc0e0841d080e 0x133427e844082cb 0x4441be848908d6)) (q (w 0x1514320851282fb 0x3400380110ace 0x460f7837e800f 0x24e29e81d70125) (w 0xd320c5c1ef090d 0xd041ae41a5866a 0x76e282834c83a3 0x8ee109839f0b31)))))) (q (q (q (q (q (w 0x24e0c481a10125 0x3bc079819f0cd9 0x3ce17a841c81df 0xb720d0c3010475) (w 0xfd4003820f041a 0x7f41e28200841b 0x137c1068566841f 0x1c12e825904c2)) (q (w 0xdc40a6814e841b 0x23c168414d82a2 0x11401f846c829f 0x8ee1b4840082a3) (w 0xb7417382890961 0x9761fd82b70a36 0x107a130c1bf0001 0xc520e4c1c90742))) (q (q (w 0xcec33042658116 0x53e10e814e84d3 0x100c10ec6410b01 0x137411680088547) (w 0x886110860485d7 0x16e12d831900b5 0x94a12dc087013d 0x190428b425384d6)) (q (w 0xc04a43018ab2 0x11ac26583d6812b 0xeb41b282ba860f 0x13f418384f68577) (w 0xc042ad4307885e 0xb6c17683ee8603 0x974168407380e6 0xfec15b8073059e)))) (q (q (q (w 0x167a039c00506c6 0x976142828108ba 0xdd2140c38507e1 0xa7c06c42d1872a) (w 0xa361fc828c81b3 0xb62176c3f9078d 0x5841c042eb85d6 0xfec1188363070e)) (q (w 0x932184c3c10736 0xd0412843138086 0x6060c081ae862b 0x9120d7c2570cdd) (w 0xa541a64205840a 0x7bc21943198666 0xb0e10182c28657 0x91a19ac23d0c45))) (q (q (w 0xb7416d8227065a 0x2560058094848f 0x1802125c4150495 0x130c229807b0bea) (w 0x16a1b0c4b90b76 0x1606f8005010e 0x9601282750449 0x16e0d88149094d)) (q (w 0xf4a0a4c2bd0b41 0xb920d8c44f00f6 0x8aa112c2b505ea 0x61410640e981d2) (w 0x9d60cc8109032a 0x180a15ec23f05b9 0x24c2a542e582fe 0x1b609c806c8127))))) (q (q (q (q (w 0x74207ec00701f9 0xafc16e413981ce 0x9761a3825c83a3 0x6c217ac31b09a5) (w 0x111c2aa41b1838e 0xb1e03e82c68637 0x17fa055c0d30155 0x2410640d380f6)) (q (w 0xcae19b832a8013 0xfec1b183870b81 0xdfe046868a86eb 0xd720d1c1a307fd) (w 0x9ac1ae438184ba 0x12412d435b86b6 0x87610e852c84b7 0xae615c830509d5))) (q (q (w 0xb2c16282b50405 0xe0c1f482dc860b 0x160433c85908733 0xe8607285f08737) (w 0x36e119804d01b5 0xeb623a849b0a6d 0xd2125c25f0495 0x9bc03040358516)) (q (w 0x16c0b1849700de 0x119202dc48103a6 0xf842a8857b01ea 0x160c0b5817b07e6) (w 0x179c10083ff0736 0x15140f1805b06ce 0x3940468089033e 0x394307808102a2)))) (q (q (q (w 0x7f202dc19f0a8a 0x1ec329406183ae 0x546240830080df 0x10e20b1c1d70601) (w 0xbf42bb41d7882a 0x166c0cb849a8517 0xefe1a384b4832f 0x92a1e0c0830419)) (q (w 0xd841a743c7868a 0xf4e0df85fe879b 0x171411883130419 0x27c021820c8627) (w 0xd1433043d784b6 0x19a410643dd87f2 0xfbe0cf854107b2 0xdfa1f8c02b0c15))) (q (q (w 0xbfc2994105820a 0xaa41af437f85f6 0xfce32483008553 0xc02200c6450a41) (w 0x71413043f187e2 0x22405041c58a32 0x3541a8426181ba 0x7121a8c33703de)) (q (w 0xbc31741c580fa 0x8d4017824e882b 0x4c0078008805f 0x4e07082a88013) (w 0x4c26d822b0011 0xedc219401381c2 0xeec1a385f681c3 0x8d61db83928457))))))) (q (q (q (q (q (q (w 0xaa618783230011 0xc2e185831d0011 0x92a152c2a50011 0x754180424b87f2) (w 0xc3e28a85d283ab 0x14541ff431d8aa2 0xe4e1d8832a8647 0x154a1ddc4b10bf5)) (q (w 0x8a41cb43ff863a 0x109628083048847 0x198a217c08b0bdd 0x224180422d845a) (w 0x6160c283008113 0xf7c16a823b0bd9 0x67c180423b859e 0xb5612e8138833f))) (q (q (w 0xc020c9c1930601 0x7341804195832a 0x74e0e98300839b 0xc02048c0910601) (w 0x20418041998332 0x23604683008103 0xc020c1c1830601 0x41c18041018202)) (q (w 0x4260848300820f 0xc02085c1890215 0x62403a41e183c2 0xf7e313830080eb) (w 0xc020a3c1470601 0x182418044338c42 0x113e30783008883 0xc0222ec6290601)))) (q (q (q (w 0x18ec18044638b62 0x11b631f830088cb 0xc02015c02b0601 0x24c180407780ee) (w 0x11e633c83008127 0xc0223dc6650601 0xf64180402d805a 0xf861f0830087b3)) (q (w 0xc0221ec43d0601 0x172c180447388e6 0x120630e830088fb 0xc021b3c3670601) (w 0x67418040fd81fa 0x2160c48084833b 0xc02077c0ef0601 0x62404a44918d16))) (q (q (w 0x62613a8300812b 0xc0213ac39b0601 0xfbc180439b8bda 0x16e02d830087df) (w 0xc02030c0610601 0x68c1804105820a 0x98613083008347 0xc02249c4e70601)) (q (w 0xc7c004423b8476 0x135c0934301861a 0x5d4284803d053a 0x7f40ff81cf02d6) (w 0x1544088830703c6 0xf607183b10a8a 0xf40bac38f0801 0x1604202860d0ad6))))) (q (q (q (q (w 0x15ec2a2853505ea 0x14aa01ec57f070a 0xa8415241cf871a 0xa8617480b083c7) (w 0xd740f182830495 0x7ec0b441e38682 0x197c189416983e6 0xff421441fb8462)) (q (w 0xb62125c54d0b22 0x158c16b42838462 0x23c26c42a585fe 0xba61a0838085af) (w 0xb4a17ac0d50889 0x12b2169c5df0b76 0x9ac30d40c98192 0x1482186c3410272))) (q (q (w 0x3541ab43138352 0x7bc183435d8532 0xec42a88111080a 0x49a183c3850af6) (w 0x177c233818d0cfa 0x7bc1be84850912 0x5fc03d80a50076 0xa8c1b3856f007a)) (q (w 0x160c08883070b02 0x15ec07383130bce 0x5d42a8857f070a 0x404240403d8afe) (w 0xd342d984c482eb 0xc1e0d3857e8547 0xec414f81710bd1 0x154401e85790703)))) (q (q (q (w 0x15fc1c2857b060e 0xe340728508871b 0xf42bc833703de 0x15fc2e6864a871b) (w 0xe541bb438d871a 0x14c411d856e86ef 0x15e417882ff05f6 0x6a62bf81a9007a)) (q (w 0x7860f080890329 0x51c0ad813b0279 0x1840b1805b0402 0xe3418385450126) (w 0x68a030c57f0626 0xc1c09d83c507c2 0xc4c10081fd00b6 0x83a02dc38d0afe))) (q (q (w 0x11b424880938306 0x15fc189838d00b6 0x4ee202844a80b7 0x6ec2c081f30b06) (w 0x107426a83ca828f 0x179c2c184050762 0x113c0b58509053e 0xe142bd814703fe)) (q (w 0xc4c1c6803d0af2 0x1842c081a90afe 0x16c2a281510376 0xec40f7817c80b7) (w 0x15ec2f3858300c3 0xc4c1838551070a 0x65202dc05b0afe 0x9ac1944147830a)))))) (q (q (q (q (q (w 0x68e2e184ec82b7 0xed20d4c2b700b5 0x19d411741f382da 0x13ac10d82b90622) (w 0x53c32c820d0086 0xe1c32a41fd8352 0xc2c173815a8403 0x8cc11682d9049a)) (q (w 0x8340fe805b0086 0x53c217821b0cb2 0xa920a7c1a909d6 0x53c295415b866e) (w 0x7f615b82648353 0x13a20f4c33703d1 0xd1c25840fb81f6 0x86e01f809c841f))) (q (q (w 0x16a4116c3b10989 0x39c323833c845f 0x73e120834b039e 0x73c29780150b05) (w 0x8ce0308524839f 0xe140d3831d06ce 0x8ee0e7803d0a56 0x14ac0d3817d0639)) (q (w 0x540e781ef0762 0xfcc29541a78476 0x69e11d8015034e 0x11c418b83a70251) (w 0x69c292823105be 0x4a611d8015003a 0x118426384e306f5 0x13fc29783b1024e)))) (q (q (q (w 0x44419f8513051a 0x3a427883850a4a 0x14ac2e985150252 0x5401e40e98a42) (w 0x212074c0e9007b 0xcec24a4085803a 0x15fc18984028253 0x174a042c0e9010a)) (q (w 0x143a0d3c31703f2 0x6ec0ee837d00d6 0x14bc0d3862d03de 0xc5429285150012) (w 0x147c1c285d3003a 0x148404280e90a56 0xe9c004401d807a 0xfcc01e852a80d7))) (q (q (w 0xf4290401d803a 0x17242b6401d803a 0x16a40ab84ac807b 0x3ca042c1ed0906) (w 0x5c21640e9880e 0xbf428740178492 0xdfc145853a81e7 0x95c12f832482af)) (q (w 0x73e02d8520834f 0x33e19c8065019d 0x7540e682a100ed 0x11ec077802b0416) (w 0xae048819f07be 0xb9c23e81630651 0x39c01882630bba 0x67c05080a30c22))))) (q (q (q (q (w 0x11ec1ef82710122 0x3bc111802a81df 0xffa015c05b07be 0x11e42c341338266) (w 0x7e61f3844083db 0x42604681090921 0x2820f6c1ed00b5 0x67c04681ed01ce)) (q (w 0x39c1ec820c8417 0x58c0ca4223833e 0x67c1ec848e8477 0x75a124c20b0446) (w 0x60423a41d787f2 0x33c05c805500a6 0x13bc272845b087e 0x162420281ef083a))) (q (q (w 0x55417182ef03ae 0x7340a881f50162 0x2a42c285470376 0x142c181819501a2) (w 0x92406e80e50a52 0x9d403b85710a32 0x123c04081850476 0x82c02d802b0446)) (q (w 0x9dc2e3402b833e 0x932029c16308c6 0xe202ac27304da 0x7d421b816102ce) (w 0xe6c0c9809902a2 0x361f6800d033e 0xa4204cc46507fd 0x8f41cc40a987d2)))) (q (q (q (w 0xebc1d8858b07f6 0xffc0b8829d0bd2 0x14342c981ef0ada 0xd0401f861707e6) (w 0x2940208263065a 0x7b40cf80e70cd2 0x982015c05b0056 0x754248403f833e)) (q (w 0x74c08240b98112 0x41610d8188819f 0x67c04081850475 0x24407783f08303) (w 0xd140574091833e 0x3be1f68492815f 0x616027800708e5 0x164c29c840506a1))) (q (q (w 0x67c08080b9036a 0xe4a0c4c05b0056 0x162c05c853901aa 0x15b414c80fd0202) (w 0x62413a86410b26 0x3f602d802b030a 0x15d417e81750a71 0xd2c016819f0c82)) (q (w 0x40413081568203 0xb402d819f01fa 0xd42016c02b0696 0x16ec16140fd85fa) (w 0xe941e884b9076e 0x35407e82f50656 0x7bc14c858d05fa 0x6bc059805e8203))))))))) (q (q (q (q (q (q (q (q (w 0xfb40c1803105c2 0x784082809d020e 0x14e404480b9033a 0x67c1f7856d0202) (w 0x4240c085670696 0x17e2c980910aea 0xfec1b183870c99 0xf41c085d50b16)) (q (w 0x143408081ef0ada 0x17c06e80e50a72 0x6042b3854d066e 0x164c04885750212) (w 0x16c01683ff0056 0x2e4049843c805b 0x15d202fc19f01ba 0x14e4202809101fa))) (q (q (w 0x17e13a859300be 0x24e33483d90acd 0x17a040c081028d 0xb6015805b005a) (w 0x75429c82ff0275 0x164c0dd816304ea 0xb72016c02b005a 0x17e2a6856d0baa)) (q (w 0xb2059c1830371 0x10e2016c05b08f2 0x2e61fc85a707ca 0x11e42a681d303e2) (w 0x89c1b7856c81fb 0x59403283970b3a 0x131c20e841f079e 0x36425c84b70b46)))) (q (q (q (w 0x143417f8519053e 0x5840b381ff01ca 0x1960aa83af02ba 0xd401881690149) (w 0xf9404b86810baa 0x67c12c8065086e 0x9d40a881bb07f2 0x74c0f8853902c6)) (q (w 0xefc196858b0a9a 0x754058807708f2 0xc607e8345039a 0x7c024839b0579) (w 0xc404680030146 0xfe40cf80fd068e 0x67c0fc865c803f 0x7c1de81d303e2))) (q (q (w 0x23423c854d02a2 0xcd41f2865c8063 0x2c403b803104b2 0x7340ea8345077e) (w 0x7c1de81d303e2 0x10ec23c854d02a2 0x7c40a8801f077a 0xac23c854d03a6)) (q (w 0x178200fc05b005a 0x22429c807901aa 0x168c20c84328063 0xd7429c40358b76) (w 0xbec23182748093 0x33c28d406585e2 0x69c1df81f104a2 0x9d423180530982))))) (q (q (q (q (w 0xfc04884790a9a 0x11740ec803080a7 0xa6408383ab0332 0x1de0cf80910aea) (w 0xefc03b80ef00bd 0x15d403283f90113 0x7c4067802b0122 0x16c01684790a9a)) (q (w 0x2360cf801f0102 0x8e401e80770929 0x159c1ee808d00ef 0x1942a681f1019e) (w 0xb423c80910aea 0x7c040805b0056 0x1dc2b3408d833e 0x2240cf8081019e))) (q (q (w 0x1941fc80cf07ba 0xb423c80910aea 0x7c040802b00b6 0x6c0924077833e) (w 0xffc10b811102e2 0x8042df84990b16 0x7040e4821103be 0x11442dd85a30592)) (q (w 0x4f426184b902aa 0x2cc07a807901b2 0xfa400680a30a1a 0x175402a83e50566) (w 0x17c04980430742 0x15342c683f90ada 0xcb41a580530a72 0xfc0cf8081015e)))) (q (q (q (w 0x7c048857500ca 0x11e41df82670056 0x3602d8003005a 0x26200dc0e50d0d) (w 0xc614c8031035a 0x65401d83ed048d 0x9ec1ce80350146 0xabc02e80310422)) (q (w 0x12ec24f801b0a1a 0x90414c80490972 0xfe40cf8003001a 0xd2c0298417064e) (w 0x3541df8077011a 0x15d4032803f0a72 0x11e4015801f0122 0x962006c05b005a))) (q (q (w 0x15341df800d0212 0x20402d802d08f2 0x10ca006c19f003e 0x12405184b90b76) (w 0x169c01e82630566 0x67c040800d0ace 0xd2c0298109007e 0x7c048857500ca)) (q (w 0x16c01684790056 0x7e0d48574801b 0x2da015c04107fd 0x16a016c4570192) (w 0xa1c03440318c82 0x4dc0bc806d00e2 0xb9201ac04501ca 0x16a4008403f8222)))))) (q (q (q (q (q (w 0x2b41e782d08023 0x2dc0e481c1083a 0x12dc21f85a3098e 0xbfc06c84c30972) (w 0x11fc241802c8083 0x99c020402d88ee 0x71c1528593077e 0x1e4068800d0a32)) (q (w 0x162c30885390146 0x161c2b6829b066a 0xc428680a501ce 0x106113832d0036) (w 0x5ac09583690869 0x121c1d883ff0bd2 0x341a2859303de 0x39c2c3856d0536))) (q (q (w 0x6c018850d014a 0x9cc0d94043865a 0xb340218349001e 0xdc02085910946) (w 0x162c05280e70512 0x1032007c031066a 0xe414783490086 0xfe42c982a50b22)) (q (w 0xa6c30885390bba 0x143407385870ada 0x344006832d0036 0x50201cc031014a) (w 0x10841ce83b1022a 0x16cc06c40418b26 0x43402082f10b4a 0x7bc15285910072)))) (q (q (q (w 0x177404b83f90b26 0x344006832d001e 0xcd42c586110a72 0x39c2c3856d0536) (w 0x6c018850d014a 0xe609783fe801f 0x1041b2836b0222 0x164425182cd0842)) (q (w 0x164c0f78337089a 0x169c32b82090472 0x161c2b6829b001e 0x3429c858b0a1a) (w 0x6c30883350062 0x3e0a780a501ce 0x3aa020c5c50419 0x19a42884043838a))) (q (q (w 0x109a022c03101ba 0xfe41e340498c66 0x16e1fb822a80a7 0xbb202ec3470505) (w 0x1c28d405f881e 0xe001803480cb 0x75a01ac3b90469 0x81c0cb406983e2)) (q (w 0x1c60b983fe80db 0xffa03bc17b07fd 0xe441ff40818712 0x2361c583fe8113) (w 0xffa025c04b07fd 0x11c1ff404f809e 0x24608b83fe808f 0xffa049c10307fd))))) (q (q (q (q (w 0x48408e40978262 0x28e090810a8133 0x93a028c12100a1 0x77409640ad809e) (w 0xbac2b640af8822 0x2c612f82570a9a 0x28a059c33f0251 0x11c25740238046)) (q (w 0x3e015800e816f 0xa1420a80210419 0x10c41c383630612 0x10ac010c23107f6) (w 0x28c1b840cf8b8a 0x26604c8219026e 0xa9c051813700cd 0x15410c824d06e2))) (q (q (w 0x190c18082ce80cf 0x3662ca85dc8147 0x95c2af8095047d 0x862e2802081d7) (w 0x3e15b85af001d 0xcd411e80a90295 0xadc06c40a987f6 0x4cc08f803881b3)) (q (w 0xe02b800281df 0xc2c1a2806b0365 0x1a202bc28d00be 0x19400482ad0006) (w 0x1c16a8139061a 0xf7400440038682 0x832034c30d05aa 0x1292023c02b008e)))) (q (q (q (w 0x6621682030032 0xac2035c3b30845 0x69200cc2f30032 0xcc411240f5852a) (w 0x4061ea859c81fb 0x3ba081c00700bd 0x2201bc039006e 0x103c14680530826)) (q (w 0x12cc0044039800e 0x416003828d00a6 0x234056821f0081 0x1061ba80910462) (w 0x9c02e85db0011 0x236118808d009e 0x12cc1a282a90649 0x1c1fe805f0642))) (q (q (w 0xcc4212405b80b6 0x146429f81a101ea 0x78c001405f85f6 0xba4004400381ce) (w 0x4441bb40ad86b6 0x42602d8104820f 0xd8c01783bd0235 0x8642188375070e)) (q (w 0x5fc0af402f87f2 0x4560df84088217 0x3c208bc0070519 0x23c10640f1811e) (w 0x3fc0258677014e 0x3cc28f40a781a2 0x534011804881a3 0x109c06183e3004a))))))) (q (q (q (q (q (q (w 0x9610182448047 0x6340c780f70395 0xee40b6863c8093 0x63409a818e8187) (w 0x38619980e081e7 0xadc04183350419 0x25433380d88107 0x2561fa83850bae)) (q (w 0xd6412e86570501 0x13c05240d98682 0x17ec15d809481ff 0x17f41e4411b85e2) (w 0x5f424d816f01ee 0x9f419183b10222 0x149428c83a70012 0xe740578527070a))) (q (q (w 0xbf428781dd0852 0xbc428f82f305f2 0x2be291811b07ea 0x14942968405007d) (w 0x2bc303832d070a 0x147a01fc3f50646 0xfc291811b8bca 0x254068403f815e)) (q (w 0x2be178852f0c72 0x181c2fd8345041d 0xbc4057811b0a5e 0x164a01fc523007e) (w 0xfc29540af80ae 0xcec19f83ba807f 0x46e187852a81a3 0x87404a85bd0a3d)))) (q (q (q (w 0xfc29582f1003a 0x14bc27f85ce812b 0xd7c19682930a4a 0x254071864f0026) (w 0x3641c2801d043a 0xfc08d82f10a56 0xa400783c0803b 0xfe2ba82b7059e)) (q (w 0x114c24f8019031d 0x35c26184bb01c2 0x7bc0bf829906aa 0x27404885108033) (w 0x3740258077012e 0x9fc03182aa80ef 0x12c09f827d0452 0x13ec0b5850d091a))) (q (q (w 0x131430a80d709f2 0xa6428c81ef0726 0x162c2c383370762 0x3fc2b682f905e6) (w 0x18e42c980dd0b5e 0x7401f82fd0a72 0x12e2c382f10b22 0xebc05e85110141)) (q (w 0x1dc28680d70656 0x12c1fd808106c6 0x15b414c86390b26 0x14e406e85af01fe) (w 0x742c8803f05fa 0x62a025c58705e2 0x162c0578063866e 0xadc16780290106))))) (q (q (q (q (w 0x164400e82f10aea 0xb1c2164029800e 0x1de0bf85190566 0x43407b81770245) (w 0xee41db838308ea 0x12ac30a81ab075e 0x122040c58d02d6 0x117c0d584ad0b72)) (q (w 0xa44158813d021a 0x5fc17e827d0232 0x52c0198059000e 0x8f4054850d0102) (w 0x1e4288809b0032 0xbe4179858d0a32 0xfec0f7833701ba 0x74031858b06c6))) (q (q (w 0xbf429c86390b26 0x161c01482f10b22 0x1dc0db40338096 0x9f411b82b103a2) (w 0x1d41d381490012 0x90401980c10046 0x774160858d0a32 0x162c1b183fb01ba)) (q (w 0x18e42c9801d00c6 0x164401482fd0a72 0x8e2c3804b05e2 0x144400c801b0a19) (w 0x14e42c6851900f2 0x8c050801d05fa 0x18c2c580210ada 0x164417886390b26)))) (q (q (q (w 0xa417e853901ba 0x6600e85870096 0x6e00e85af0141 0xbfc2ba85b50a71) (w 0xbc42c3801905f6 0x2dc1e04019803a 0xac0524023801e 0x15d418185390a22)) (q (w 0x39c2d7801b0046 0x7400c80150b22 0x106c01a868c8037 0xb641be822703ce) (w 0x34424184c709de 0x10142ff847708a6 0x20c034858b0b26 0x14641788079011e))) (q (q (w 0x15d417b81c70036 0x7400a85910606 0x15d415b82cf0032 0x542c882f10606) (w 0x164a011c019003a 0x1a42c5802980c2 0xae00d801d0032 0x43c08583d301d9)) (q (w 0x13d4172845307b6 0x164c2cb840509fa 0x19400182b3065a 0x16340158373066a) (w 0x6400d80150b22 0x74288808700f2 0x2fa019c0230a72 0x1413780510016)))))) (q (q (q (q (q (w 0x19c40098113055a 0x6c073809f04d2 0x8417883fb0066 0x8c29c802b0006) (w 0x74018801d0032 0x16a4079859a800b 0x130c25b808508a6 0x5fc0ac834d07a2)) (q (w 0x4e00383fc8017 0x1ca00cc0070751 0x1c06d401b800e 0x8e00385d4803b) (w 0x15d2003c00700ad 0x8bc2c5402b8362 0x111c1a983fb096e 0xadc08b8593066e))) (q (q (w 0xfc007830b014e 0x15b414c80050aea 0x1b2007c52b0b5e 0x64405d814301f6) (w 0xccc1d6403382fe 0xcc0e181bd00da 0x16a416283d1056a 0x12dc229843f0b76)) (q (w 0x85410984c30972 0x1ec14c85e106ae 0x15942c6800501aa 0xce2b685870a72) (w 0x143416281010155 0x39421f85bb098e 0x7fc26184b9096e 0x55403880d5069e)))) (q (q (q (w 0xf0c196858b0376 0x40c00c805b0212 0x14019859307f2 0xb0414c85650b1a) (w 0x161c007853900f6 0x3e2b6852b0b5e 0xd2416b801b0419 0xcd422382db0616)) (q (w 0x18c2c583fb056e 0x15d42c3842b0a56 0xc642f183048033 0x1ec069836108fe) (w 0xb2c24e82048037 0x112423a84590426 0xce0de81c300f6 0xd61d183430185))) (q (q (w 0xce19783330065 0x12dc15a85a900d9 0x76c1a681590426 0xa6400d81c30066) (w 0x14031803500f6 0x642b685650b1a 0x6ec1e640198b0e 0x15d40818109065a)) (q (w 0x642c980d5000e 0xa6429c8005001e 0x56a003c5870ada 0xa642c8800f81aa) (w 0x6629c85870ada 0xb6c03c832d0345 0x71c00283dd09a2 0x35415b83f90b22))))) (q (q (q (q (w 0x161c14c85390b0e 0xac00c85930ada 0x1e29c80070b22 0x16a4020822d0b15) (w 0xcdc0028353096e 0xe8428640198a56 0x94c1b6401b853e 0x22408b80090432)) (q (w 0x642c9808d00a6 0x16bc02780d50036 0x14ac00385870a72 0x6ec016818c8033) (w 0x3540bf81110212 0x142c580630b26 0x6400f807b0582 0x6629c8587000e))) (q (q (w 0x92a00fc007019e 0x18940fd826d04d6 0x1740098027092a 0x64118801f0b26) (w 0x4e2958007082e 0x24c10682bf0b4d 0x13c120803d01de 0x158401b40198112)) (q (w 0xefc1a985db0986 0x2240bf8019065a 0x14ac00d804f000a 0x164c0d4857500f6) (w 0x16bc00d80d5001e 0x41a00cc1c70a56 0x107420f80e9073e 0x132427781c9022a)))) (q (q (q (w 0x1594069815308a6 0x640a78575038e 0x14ac29c80050b16 0x6c00785928033) (w 0x3e29585af011a 0x174013802f0929 0x8c4007801b8042 0x1c00985910032)) (q (w 0x2c2003c5870a72 0x44272400f868e 0x1a42c98405083a 0x542c880050b16) (w 0x2cc03240118a56 0x15d403c80f10442 0x71c295806f0bfe 0x101420e84ef08a6))) (q (q (w 0x71c00880030b26 0x14ac00280150b22 0xfaa003c539000e 0x84c1ea83790452) (w 0x178c1658601042a 0xb4c06984c908fe 0xcdc151401180f6 0x15b414c80050027)) (q (w 0x162c2c983b10b0e 0x28403f80468033 0x1c06e8515014a 0xe42c8401f8a56) (w 0x168c02f4021800e 0x31c1be84850b76 0x9e14c853f06ae 0x33407e806b08e9)))))))) (q (q (q (q (q (w 0x68408a81f30196 0x514246837d0192 0x12f423585bb0b46 0x9c26184b9096e) (w 0x9e0bf81110532 0xc6a010c5750042 0x3741fc808b056e 0x7c010852b000e)) (q (w 0x161c2c68565000a 0x6600c856d0b16 0x161c2c98063003d 0x19c04c85b68043) (w 0xf402a82dd07d2 0x1fc288809b0046 0x96c00f83f9008a 0xf7424a800701ba))) (q (q (w 0x9042c58021001e 0x170a011c52b0032 0x49c2d38469065a 0x27c1eb803b057e) (w 0x35c0b8829f0046 0x1c08880dd000a 0x64010801f0a56 0x133a011c58b0b0e)) (q (w 0x8c286804d003a 0x3c1ee84950432 0x842958241000e 0xa2007c58b0032) (w 0x7c295800f00d2 0x102c14b400f8b16 0x16a4246868503d2 0xd3400584b7097a)))) (q (q (q (w 0x4c19b8455076e 0xa642c6856503de 0x4e02d800e8017 0x3d419685030049) (w 0x122c25084bf0a7e 0xad4000819b0912 0x63c16280f90566 0x5142dd85df0532)) (q (w 0x662d1811502fe 0x940b68243002d 0x3d4198847504aa 0x119c25084bf0a7e) (w 0x12b414c84890916 0x68400c807d0002 0x16ec2d18145022a 0x3141ab400182fe))) (q (q (w 0x414c84b90a7e 0xfec2c68565000a 0x15d42c3856d001e 0x110a000c591003e) (w 0x11bc0bf818f01f2 0x177c0a2846f0d0a 0x31c1ab401782fe 0x7ac00b84b90a7e)) (q (w 0x1594002800103ca 0x161c14c801f0b1a 0x62c885750ada 0x164422a80a30b25) (w 0x14328808b056e 0x15b42c38299001e 0x164a00bc52b000e 0x15d400580010026))))) (q (q (q (q (w 0x15b405a8005002e 0x600f80070b0e 0x429581fd000d 0x454021841c8017) (w 0x13d423584530b46 0x10142cb85f909fa 0x61c27081ef02fe 0x164c00585750ae6)) (q (w 0x7c00a80030b22 0x3c2c68565000a 0x14ac003800101be 0x4118801a8003) (w 0x143a000c01f001e 0x41401c81bb0022 0xe08885250a4e 0x1492003c30f0001))) (q (q (w 0x14bc005c38500c6 0x17ec18f80ea801f 0x177413c84b10012 0xe141ee82b707ea) (w 0xc2924009801e 0x147c1c2800b0a5e 0x146401340038012 0x14b41c285250a4e)) (q (w 0x1c004851f0006 0xe28e8001000a 0x400383850465 0xc29140058a5e) (w 0x174c0fb80ac8007 0xc1ee83410172 0x40188001000a 0xc33d80008007)))) (w 0x14ac0068001839e 0xe7800107e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2515110 : (runProg 5 (evenMask 217) (s2515110,get4 s2515110 0) p2515110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h11 h15 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h96 h108 h114 h120 h122 h128 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u27 (R u15 (R u11 Z518 11) 15) 27)
  have u9 := (R u27 (R u15 (R u11 Z524 11) 15) 27)
  have u3 := (R u27 (R u15 (R u11 Z529 11) 15) 27)
  have u43 := (R u27 (R u15 (R u11 Z531 11) 15) 27)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2515110 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R u96 Z1658 96) u128 128),(R (R Z3102 u108 108) u122 122),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨Z488,(R u101 Z1985 101),Z3570,Z488⟩,⟨(R u114 Z924 114),Z2346,Z3896,(R u114 Z924 114)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2644,(R Z4131 u43 43),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z65 65),(R u114 Z1755 114),(R (R Z3205 u122 122) u128 128),(R u65 Z65 65)⟩,⟨(R (R Z614 u75 75) u108 108),Z2042,Z3656,(R (R Z614 u75 75) u108 108)⟩,⟨Z989,Z2374,(R (R Z3930 u12 12) u43 43),Z989⟩,⟨(R u96 Z1433 96),(R u56 Z2768 56),(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨Z175,Z1818,Z3318,Z175⟩,⟨Z720,Z2117,Z3763,Z720⟩,⟨(R u21 Z1081 21),Z2414,Z3996,(R u21 Z1081 21)⟩,⟨Z1510,(R Z2853 u120 120),Z1510,Z1510⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1898 101),Z3508,(R Z298 u69 69)⟩,⟨Z818,(R Z2222 u75 75),Z3861,Z818⟩,⟨(R u85 Z1168 85),(R Z2511 u50 50),(R Z4084 u43 43),(R u85 Z1168 85)⟩,⟨Z1545,(R u121 Z2938 121),Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u37 (R u1 Z1678 1) 37),(R u57 Z3112 57),(R u65 Z23 65)⟩,⟨Z497,(R u101 Z1995 101),Z3577,Z497⟩,⟨(R u114 Z929 114),Z2359,(R Z3908 u43 43),(R u114 Z929 114)⟩,⟨Z1288,(R u114 Z2677 114),Z4140,Z1288⟩⟩,⟨⟨(R u65 Z70 65),Z1771,(R (R Z3210 u122 122) u128 128),(R u65 Z70 65)⟩,⟨Z618,Z2052,Z3680,Z618⟩,⟨(R (R Z1015 u28 28) u52 52),Z2379,(R Z3935 u12 12),(R (R Z1015 u28 28) u52 52)⟩,⟨(R u96 Z1439 96),(R u114 Z2797 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨Z182,(R (R Z1844 u44 44) u52 52),Z3327,Z182⟩,⟨(R u15 (R u11 Z736 11) 15),(R Z2142 u58 58),Z3786,(R u15 (R u11 Z736 11) 15)⟩,⟨(R u85 Z1104 85),(R Z2432 u79 79),Z4008,(R u85 Z1104 85)⟩,⟨Z1520,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z1520,Z1520⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u101 Z1932 101),Z3514,(R (R Z352 u69 69) u79 79)⟩,⟨(R u96 Z823 96),(R u101 Z2311 101),Z3875,(R u96 Z823 96)⟩,⟨Z1180,(R u114 Z2583 114),Z4103,Z1180⟩,⟨(R u15 Z1569 15),(R u121 Z2942 121),(R u15 Z1569 15),(R u15 Z1569 15)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1712,(R u121 Z3137 121),(R u65 Z31 65)⟩,⟨Z501,(R u101 Z2000 101),Z3602,Z501⟩,⟨(R u27 Z945 27),Z2366,(R Z3920 u12 12),(R u27 Z945 27)⟩,⟨(R Z1313 u58 58),(R u114 Z2689 114),(R Z4165 u60 60),(R Z1313 u58 58)⟩⟩,⟨⟨(R u65 Z118 65),Z1799,(R (R Z3234 u59 59) u64 64),(R u65 Z118 65)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z2063 u120 120),Z3713,(R (R Z668 u69 69) u79 79)⟩,⟨Z1040,(R u15 Z2386 15),Z3944,Z1040⟩,⟨(R u85 Z1475 85),(R u56 Z2811 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z190,(R Z1869 u108 108),Z3337,Z190⟩,⟨Z777,(R (R Z2167 u108 108) u122 122),Z3823,Z777⟩,⟨(R u85 Z1111 85),(R (R Z2458 u44 44) u64 64),(R Z4024 u43 43),(R u85 Z1111 85)⟩,⟨(R u96 Z1530 96),(R u57 Z2924 57),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨Z405,(R u101 Z1936 101),Z3522,Z405⟩,⟨(R u85 (R u65 Z868 65) 85),Z2329,Z3880,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u56 Z1201 56),(R (R u114 Z2592 114) u122 122),Z4115,(R u56 Z1201 56)⟩,⟨(R u96 Z1583 96),(R u121 Z3026 121),(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u114 Z1750 114),(R (R Z3179 u58 58) u64 64),(R u1 Z38 1)⟩,⟨Z602,(R u56 Z2028 56),Z3632,Z602⟩,⟨Z981,Z2370,(R Z3926 u12 12),Z981⟩,⟨(R Z1340 u122 122),(R u101 (R u85 Z2736 85) 101),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R Z139 u75 75),Z1809,(R Z3260 u128 128),(R Z139 u75 75)⟩,⟨Z695,(R u121 Z2096 121),Z3759,Z695⟩,⟨(R u85 Z1062 85),(R u15 Z2402 15),(R Z3958 u60 60),(R u85 Z1062 85)⟩,⟨Z1496,(R u56 Z2815 56),Z1496,Z1496⟩⟩,⟨⟨Z287,(R u101 Z1890 101),Z3458,Z287⟩,⟨Z792,(R (R Z2218 u75 75) u108 108),Z3829,Z792⟩,⟨(R u85 Z1156 85),(R (R Z2482 u108 108) u128 128),(R Z4040 u43 43),(R u85 Z1156 85)⟩,⟨(R u96 Z1540 96),(R u57 Z2928 57),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z459,(R u101 Z1941 101),Z3564,Z459⟩,⟨Z897,Z2340,Z3884,Z897⟩,⟨(R u96 Z1222 96),(R (R Z2618 u52 52) u59 59),(R Z4124 u43 43),(R u96 Z1222 96)⟩,⟨(R u96 Z1644 96),(R u121 Z3037 121),(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 (R u1 Z1666 1) 37),(R (R (R Z3104 u108 108) u122 122) u128 128),(R u65 Z19 65)⟩,⟨Z489,(R u101 Z1986 101),Z3572,Z489⟩,⟨(R u114 Z925 114),Z2348,Z3899,(R u114 Z925 114)⟩,⟨(R u121 Z1268 121),Z2646,(R Z4132 u43 43),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z67 65),(R u114 Z1758 114),(R (R Z3206 u122 122) u128 128),(R u65 Z67 65)⟩,⟨(R (R Z615 u75 75) u108 108),Z2046,Z3665,(R (R Z615 u75 75) u108 108)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2375,(R Z3931 u12 12),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1436,(R u56 Z2769 56),Z1436,Z1436⟩⟩,⟨⟨Z176,Z1822,Z3321,Z176⟩,⟨Z723,(R (R Z2138 u44 44) u58 58),Z3764,Z723⟩,⟨(R u21 Z1082 21),Z2416,(R Z3997 u43 43),(R u21 Z1082 21)⟩,⟨Z1517,(R Z2855 u120 120),Z1517,Z1517⟩⟩,⟨⟨Z300,(R u101 Z1901 101),Z3509,Z300⟩,⟨(R u96 Z819 96),Z2276,Z3866,(R u96 Z819 96)⟩,⟨(R u85 Z1169 85),(R u121 (R u114 Z2516 114) 121),Z4086,(R u85 Z1169 85)⟩,⟨Z1553,(R u121 Z2939 121),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 (R u65 Z1692 65) 101),(R u57 Z3117 57),(R u65 Z25 65)⟩,⟨Z498,(R u101 Z1997 101),Z3578,Z498⟩,⟨Z930,Z2361,Z3909,Z930⟩,⟨(R (R Z1310 u28 28) u58 58),Z2683,(R Z4151 u60 60),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1791 u3 3) u43 43),Z3211,(R u65 Z71 65)⟩,⟨(R u15 Z621 15),(R Z2058 u120 120),Z3686,(R u15 Z621 15)⟩,⟨Z1036,Z2381,(R (R Z3937 u12 12) u60 60),Z1036⟩,⟨Z1447,(R u114 Z2798 114),Z1447,Z1447⟩⟩,⟨⟨Z184,(R Z1865 u108 108),Z3328,Z184⟩,⟨(R u15 (R u11 Z741 11) 15),(R (R Z2143 u44 44) u58 58),Z3787,(R u15 (R u11 Z741 11) 15)⟩,⟨(R u85 Z1106 85),Z2435,(R Z4011 u60 60),(R u85 Z1106 85)⟩,⟨(R Z1524 u32 32),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z1524 u32 32),(R Z1524 u32 32)⟩⟩,⟨⟨Z353,(R u101 Z1933 101),Z3515,Z353⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2313 101),Z3876,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1182,(R u114 Z2586 114),(R Z4104 u43 43),Z1182⟩,⟨(R u27 (R u15 Z1570 15) 27),(R u121 Z2943 121),(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1723,(R u121 Z3138 121),(R u65 Z32 65)⟩,⟨Z503,Z2011,Z3604,Z503⟩,⟨Z968,Z2367,(R Z3921 u12 12),Z968⟩,⟨(R Z1336 u122 122),(R u37 (R u21 Z2710 21) 37),(R Z4166 u60 60),(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z126 65),Z1800,(R (R Z3236 u59 59) u64 64),(R u65 Z126 65)⟩,⟨(R (R Z670 u69 69) u79 79),Z2064,Z3735,(R (R Z670 u69 69) u79 79)⟩,⟨Z1041,Z2390,Z3950,Z1041⟩,⟨(R u85 Z1481 85),(R u56 Z2812 56),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z261,(R Z1870 u108 108),Z3339,Z261⟩,⟨(R u15 Z779 15),(R Z2168 u122 122),Z3826,(R u15 Z779 15)⟩,⟨(R u85 Z1112 85),(R Z2459 u64 64),(R Z4031 u60 60),(R u85 Z1112 85)⟩,⟨(R u96 Z1537 96),(R u57 Z2925 57),(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1937 101),Z3524,(R u65 Z440 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2330,Z3881,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u96 Z1213 96),Z2594,Z4119,(R u96 Z1213 96)⟩,⟨(R u96 Z1588 96),(R u121 Z3027 121),(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u114 Z1752 114),(R (R Z3180 u58 58) u64 64),(R u1 Z39 1)⟩,⟨Z605,Z2029,Z3649,Z605⟩,⟨(R Z983 u91 91),Z2371,(R Z3927 u12 12),(R Z983 u91 91)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 (R u85 Z2742 85) 101),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z141,Z1810,(R Z3261 u128 128),Z141⟩,⟨Z697,(R u121 Z2100 121),Z3760,Z697⟩,⟨(R u85 Z1066 85),Z2409,Z3959,(R u85 Z1066 85)⟩,⟨Z1500,Z2849,Z1500,Z1500⟩⟩,⟨⟨Z291,(R u101 Z1891 101),Z3467,Z291⟩,⟨Z814,(R (R Z2219 u75 75) u108 108),Z3830,Z814⟩,⟨(R u85 Z1157 85),(R (R Z2484 u108 108) u128 128),(R Z4047 u60 60),(R u85 Z1157 85)⟩,⟨(R u96 Z1541 96),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨Z478,Z1957,Z3566,Z478⟩,⟨(R Z906 u50 50),Z2341,Z3885,(R Z906 u50 50)⟩,⟨(R u96 Z1225 96),(R (R Z2619 u52 52) u59 59),(R Z4126 u43 43),(R u96 Z1225 96)⟩,⟨(R u96 Z1646 96),(R u121 Z3039 121),(R u96 Z1646 96),(R u96 Z1646 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u37 (R u1 Z1672 1) 37),(R u57 Z3106 57),(R u65 Z21 65)⟩,⟨Z492,(R u101 Z1987 101),Z3574,Z492⟩,⟨Z926,Z2356,Z3905,Z926⟩,⟨(R u121 Z1271 121),(R u114 Z2675 114),Z4135,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z68 65),Z1760,(R (R Z3207 u122 122) u128 128),(R u65 Z68 65)⟩,⟨(R (R Z616 u75 75) u108 108),Z2048,Z3668,(R (R Z616 u75 75) u108 108)⟩,⟨(R Z1012 u52 52),Z2377,(R Z3933 u12 12),(R Z1012 u52 52)⟩,⟨(R u96 Z1437 96),(R Z2778 u50 50),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨Z178,(R (R Z1839 u44 44) u52 52),Z3322,Z178⟩,⟨(R u15 (R u11 Z731 11) 15),(R (R Z2140 u44 44) u58 58),Z3774,(R u15 (R u11 Z731 11) 15)⟩,⟨(R u21 Z1083 21),Z2420,(R Z3998 u43 43),(R u21 Z1083 21)⟩,⟨Z1518,(R Z2856 u120 120),Z1518,Z1518⟩⟩,⟨⟨(R u15 Z309 15),(R u101 (R Z1904 u69 69) 101),Z3510,(R u15 Z309 15)⟩,⟨(R u96 Z820 96),Z2299,Z3873,(R u96 Z820 96)⟩,⟨(R u85 Z1170 85),(R u114 Z2579 114),(R Z4097 u60 60),(R u85 Z1170 85)⟩,⟨(R u27 (R u15 Z1565 15) 27),(R u121 Z2940 121),(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 (R u65 Z1698 65) 101),(R u57 Z3118 57),(R u65 Z26 65)⟩,⟨Z499,(R u101 Z1998 101),Z3579,Z499⟩,⟨Z936,Z2362,(R Z3915 u60 60),Z936⟩,⟨(R (R Z1311 u28 28) u58 58),(R u114 Z2687 114),(R Z4156 u60 60),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z87,Z1796,(R (R Z3232 u59 59) u64 64),Z87⟩,⟨(R u15 Z622 15),(R Z2060 u120 120),Z3708,(R u15 Z622 15)⟩,⟨Z1037,Z2382,(R Z3938 u12 12),Z1037⟩,⟨(R u21 Z1449 21),(R Z2803 u120 120),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z185,(R Z1866 u108 108),Z3331,Z185⟩,⟨(R u15 (R u11 Z743 11) 15),(R (R Z2164 u108 108) u122 122),Z3789,(R u15 (R u11 Z743 11) 15)⟩,⟨(R u85 Z1107 85),(R (R Z2456 u44 44) u64 64),(R Z4012 u60 60),(R u85 Z1107 85)⟩,⟨(R u96 Z1527 96),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z400,(R u101 Z1934 101),Z3517,Z400⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2316 101),Z3878,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u56 Z1189 56),(R (R u114 Z2588 114) u122 122),(R Z4111 u60 60),(R u56 Z1189 56)⟩,⟨(R u27 Z1571 27),(R u121 Z2944 121),(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1727,(R u121 Z3143 121),(R (R u65 Z34 65) u69 69)⟩,⟨Z506,Z2016,Z3613,Z506⟩,⟨Z969,Z2368,(R Z3922 u12 12),Z969⟩,⟨(R Z1337 u122 122),(R u37 (R u21 Z2716 21) 37),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u65 Z127 65),Z1801,(R Z3258 u128 128),(R u65 Z127 65)⟩,⟨Z671,(R u57 Z2070 57),Z3756,Z671⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u15 Z2391 15),(R Z3951 u43 43),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1490 85),(R u56 Z2813 56),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z262,(R u37 (R Z1888 u5 5) 37),Z3341,Z262⟩,⟨(R u15 Z781 15),(R (R Z2169 u108 108) u122 122),Z3827,(R u15 Z781 15)⟩,⟨Z1129,(R (R Z2460 u44 44) u64 64),Z4037,Z1129⟩,⟨(R u96 Z1538 96),(R u57 Z2926 57),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨(R u65 Z449 65),(R u101 Z1938 101),Z3525,(R u65 Z449 65)⟩,⟨Z883,Z2335,Z3882,Z883⟩,⟨(R u96 Z1216 96),(R (R Z2615 u52 52) u59 59),(R Z4121 u60 60),(R u96 Z1216 96)⟩,⟨(R u96 Z1635 96),(R u121 Z3028 121),(R u96 Z1635 96),(R u96 Z1635 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1753,(R (R Z3181 u58 58) u64 64),(R u65 Z63 65)⟩,⟨(R Z612 u75 75),(R u56 Z2030 56),Z3653,(R Z612 u75 75)⟩,⟨(R Z984 u91 91),Z2372,(R Z3928 u12 12),(R Z984 u91 91)⟩,⟨(R u96 Z1431 96),Z2753,(R u96 Z1431 96),(R u96 Z1431 96)⟩⟩,⟨⟨Z160,Z1811,(R Z3262 u128 128),Z160⟩,⟨Z718,(R u121 Z2102 121),Z3761,Z718⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2411,Z3984,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1506,Z2850,Z1506,Z1506⟩⟩,⟨⟨(R Z294 u69 69),(R u101 Z1894 101),Z3488,(R Z294 u69 69)⟩,⟨(R u96 Z815 96),(R (R Z2220 u75 75) u108 108),Z3835,(R u96 Z815 96)⟩,⟨(R u85 Z1159 85),(R (R Z2486 u108 108) u128 128),Z4082,(R u85 Z1159 85)⟩,⟨(R u96 Z1542 96),(R u121 Z2935 121),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨Z479,Z1958,Z3568,Z479⟩,⟨(R u114 Z922 114),Z2342,Z3886,(R u114 Z922 114)⟩,⟨(R Z1231 u120 120),Z2641,(R Z4128 u43 43),(R Z1231 u120 120)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R (R Z3099 u108 108) u122 122) u128 128),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u37 (R u1 Z1677 1) 37),(R u57 Z3111 57),(R u65 Z22 65)⟩,⟨Z496,(R u101 Z1988 101),Z3575,Z496⟩,⟨(R u114 Z927 114),Z2358,Z3907,(R u114 Z927 114)⟩,⟨(R Z1282 u91 91),(R u114 Z2676 114),(R Z4138 u60 60),(R Z1282 u91 91)⟩⟩,⟨⟨(R u65 Z69 65),Z1765,(R Z3209 u122 122),(R u65 Z69 65)⟩,⟨(R Z617 u108 108),Z2050,Z3670,(R Z617 u108 108)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2378,(R Z3934 u12 12),(R (R Z1014 u28 28) u52 52)⟩,⟨(R u96 Z1438 96),(R u114 Z2796 114),(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨Z181,(R (R Z1843 u44 44) u52 52),Z3325,Z181⟩,⟨(R u15 Z734 15),(R (R Z2141 u44 44) u58 58),Z3784,(R u15 Z734 15)⟩,⟨(R u85 Z1103 85),Z2425,Z4000,(R u85 Z1103 85)⟩,⟨Z1519,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z1519,Z1519⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z1905,Z3512,(R (R Z350 u69 69) u79 79)⟩,⟨(R u96 Z822 96),(R u101 Z2304 101),Z3874,(R u96 Z822 96)⟩,⟨(R u85 Z1171 85),(R u114 Z2580 114),(R Z4098 u60 60),(R u85 Z1171 85)⟩,⟨(R u27 Z1566 27),(R u121 Z2941 121),(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z3132 121),(R u65 Z27 65)⟩,⟨Z500,(R u101 Z1999 101),Z3589,Z500⟩,⟨(R u27 Z941 27),Z2365,(R Z3918 u12 12),(R u27 Z941 27)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u114 Z2688 114),(R Z4157 u60 60),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z117 65),Z1798,(R (R Z3233 u59 59) u64 64),(R u65 Z117 65)⟩,⟨(R (R Z666 u69 69) u79 79),(R Z2062 u120 120),Z3710,(R (R Z666 u69 69) u79 79)⟩,⟨Z1039,Z2385,(R Z3939 u12 12),Z1039⟩,⟨Z1470,Z2806,Z1470,Z1470⟩⟩,⟨⟨Z187,(R Z1868 u108 108),Z3333,Z187⟩,⟨(R u15 Z748 15),(R (R Z2166 u108 108) u122 122),Z3816,(R u15 Z748 15)⟩,⟨(R u85 Z1108 85),(R Z2457 u44 44),Z4023,(R u85 Z1108 85)⟩,⟨(R u96 Z1529 96),(R u57 Z2923 57),(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z404,(R u101 Z1935 101),Z3521,Z404⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2317 101),Z3879,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u56 Z1195 56),(R (R u114 Z2589 114) u122 122),(R Z4114 u43 43),(R u56 Z1195 56)⟩,⟨(R u27 (R u15 Z1572 15) 27),(R (R u121 Z2945 121) u122 122),(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1735 u50 50),Z3158,(R u1 Z37 1)⟩,⟨Z510,(R u56 Z2023 56),Z3620,Z510⟩,⟨Z972,Z2369,(R Z3923 u12 12),Z972⟩,⟨(R Z1338 u122 122),(R u37 (R u21 Z2719 21) 37),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z130 65),Z1808,(R Z3259 u128 128),(R u65 Z130 65)⟩,⟨Z694,(R u121 Z2093 121),Z3758,Z694⟩,⟨(R u85 Z1060 85),(R u15 Z2392 15),Z3952,(R u85 Z1060 85)⟩,⟨(R u85 Z1493 85),(R u56 Z2814 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z285,(R u101 Z1889 101),Z3456,Z285⟩,⟨(R u15 Z786 15),(R Z2217 u108 108),Z3828,(R u15 Z786 15)⟩,⟨(R u21 Z1142 21),(R (R Z2461 u44 44) u64 64),Z4039,(R u21 Z1142 21)⟩,⟨(R u96 Z1539 96),(R u57 Z2927 57),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R Z455 u75 75),(R u101 Z1939 101),Z3563,(R Z455 u75 75)⟩,⟨Z894,Z2339,Z3883,Z894⟩,⟨(R u96 Z1219 96),(R (R Z2616 u52 52) u59 59),Z4122,(R u96 Z1219 96)⟩,⟨(R u96 Z1638 96),(R u121 Z3036 121),(R u96 Z1638 96),(R u96 Z1638 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u114 Z1754 114),(R (R Z3184 u58 58) u64 64),(R u65 Z64 65)⟩,⟨(R (R Z613 u75 75) u108 108),(R u56 Z2031 56),Z3654,(R (R Z613 u75 75) u108 108)⟩,⟨(R Z988 u91 91),Z2373,(R Z3929 u12 12),(R Z988 u91 91)⟩,⟨(R u96 Z1432 96),(R u56 Z2767 56),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z172,Z1814,Z3317,Z172⟩,⟨Z719,(R u121 Z2106 121),Z3762,Z719⟩,⟨(R u21 Z1080 21),Z2413,Z3992,(R u21 Z1080 21)⟩,⟨Z1507,Z2851,Z1507,Z1507⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1895 101),Z3491,(R Z296 u69 69)⟩,⟨Z816,(R (R Z2221 u75 75) u108 108),Z3854,Z816⟩,⟨(R u85 Z1166 85),(R (R Z2487 u108 108) u128 128),(R Z4083 u43 43),(R u85 Z1166 85)⟩,⟨Z1544,(R u121 Z2937 121),Z1544,Z1544⟩⟩,⟨⟨Z486,Z1983,Z3569,Z486⟩,⟨Z923,Z2345,(R Z3895 u12 12),Z923⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2642,(R (R Z4130 u43 43) u60 60),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z3101 u108 108) u122 122) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2515110 ok2515110)
