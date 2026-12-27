import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2711032 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906250925) (lf 14295916691) (lf 3473717)) (node (lf 112710479126669) (lf 12617949348) (lf 1135028616763703500) (lf 3539297)) (node (lf 1253401) (lf 69823216672815) (lf 8523735087) (lf 11275567132)) (node (lf 10805780625) (lf 180325276221448) (lf 1720444884026638398) (lf 1884227))) (node (node (lf 2483101701) (lf 7449600047) (lf 1540282755446358038) (lf 3440961)) (node (lf 5570224147) (lf 8254873627) (lf 1585320401457348688) (lf 3482023)) (node (lf 118757994471560) (lf 11806208975238779502624) (lf 811091) (lf 12215148598)) (node (lf 55528894341157) (lf 7315496973) (lf 3449251) (lf 1884256))) (node (node (lf 1543626759) (lf 106114751783081) (lf 136354006220952) (lf 3244363)) (node (lf 46731190509573) (lf 68723839311901) (lf 130307497435301) (lf 3539325)) (node (lf 85837127663781805736230924) (lf 1614019) (lf 16712130775) (lf 1376352)) (node (lf 100617059377319) (lf 7449862223) (lf 3408153) (lf 2031851))) (node (node (lf 1677795333) (lf 12148170899) (lf 53332555767837) (lf 3490135)) (node (lf 100615582834835) (lf 139101174472885) (lf 1925347) (lf 16644177936)) (node (lf 999903581216882830) (lf 1026932878448541828) (lf 1711436586065690716) (lf 125356540198966)) (node (lf 10994736881380318609442) (lf 6510223437) (lf 3211559) (lf 10994736881380318609442)))) (node (node (node (lf 1204357) (lf 12684992653) (lf 51132995510293) (lf 3408183)) (node (lf 11745239183) (lf 1396149973036711958) (lf 69825498701915) (lf 3391845)) (node (lf 10330320810210796666888) (lf 12953575611) (lf 131407344877742) (lf 116558702215196)) (node (lf 106113677893785) (lf 1679555) (lf 17249009856) (lf 1597566))) (node (node (lf 4630814725) (lf 12819226791) (lf 9076798002144061571270) (lf 3162439)) (node (lf 29138736029715) (lf 9224227824150620029082) (lf 1585320401323032608) (lf 3391859)) (node (lf 12550643867) (lf 141300197728417) (lf 2056439) (lf 1884323)) (node (lf 10773348923200854310916) (lf 14832738501) (lf 3383707) (lf 1032288))) (node (node (lf 9597689991) (lf 97318390276241) (lf 104576584825608357357961242) (lf 3359055)) (node (lf 83418980732527781374738436) (lf 68723570745373) (lf 16711999717) (lf 3441023)) (node (lf 990895282853224602) (lf 1613893) (lf 16577650871) (lf 1925288)) (node (lf 127005875314855) (lf 14966989007) (lf 3522841) (lf 2031742))) (node (node (lf 92918464454791) (lf 33538661834789) (lf 68725718556749) (lf 3490139)) (node (lf 14429659287) (lf 103915996946589) (lf 7315693645) (lf 11275534360)) (node (lf 53328528777241) (lf 12027664488512300269574) (lf 1711436585126035516) (lf 138550679928886)) (node (lf 1053944579064430754) (lf 6510223377) (lf 3162411) (lf 1053944579064430754)))) (node (node (node (lf 1335431) (lf 1433647) (lf 1531274456545656852) (lf 3522871)) (node (lf 6493974569610265067656) (lf 1107989974220161174) (lf 69825364451415) (lf 3539301)) (node (lf 1261025489527685128) (lf 12819325111) (lf 7449747505) (lf 15436316700)) (node (lf 319523) (lf 1925339) (lf 3227907) (lf 16644735060))) (node (node (lf 13221568645) (lf 16040583343) (lf 9076798002144061472918) (lf 3375433)) (node (lf 46732801122323) (lf 68723839311931) (lf 59930162520101) (lf 3187075)) (node (lf 1286173) (lf 1153027620231151776) (lf 2056419) (lf 1335422)) (node (lf 99517145063557) (lf 14832738445) (lf 3244301) (lf 138553766936676))) (node (node (lf 13355835527) (lf 1466419) (lf 1810525) (lf 3424597)) (node (lf 30238247673863) (lf 106115557187765) (lf 16644882660) (lf 83572547584016)) (node (lf 14966595735) (lf 5704818693) (lf 8523849851) (lf 100067638165556)) (node (lf 8486322024707295297670) (lf 13893165199) (lf 3293467) (lf 8486322024707295297670))) (node (node (lf 92919001325701) (lf 1387141674136125460) (lf 105181121517887267174711324) (lf 3211615)) (node (lf 12282159251) (lf 9298023808194401632412) (lf 68726792429645) (lf 13087473688)) (node (lf 35736342700049) (lf 1035941177349128326) (lf 1153060609606910140) (lf 125357211287616)) (node (lf 7315267629) (lf 1728595) (lf 3309867) (lf 7315267629)))) (node (node (node (lf 873787397950718084) (lf 4228243495) (lf 120960574963908) (lf 3277119)) (node (lf 7674638256168252833928) (lf 1531963) (lf 14967038159) (lf 3375473)) (node (lf 972865490711134344) (lf 35738356260897) (lf 202317387923504) (lf 10470015004)) (node (lf 1466531) (lf 6241787981) (lf 3326211) (lf 15436791894))) (node (node (lf 1105927) (lf 4362477613) (lf 136903762043033) (lf 3490121)) (node (lf 29138736029701) (lf 35738221977629) (lf 1603336999258325028) (lf 3416479)) (node (lf 51131384602653) (lf 565315) (lf 1859763) (lf 1376323)) (node (lf 8412490009117514285188) (lf 7449747535) (lf 3162391) (lf 2031846))) (node (node (lf 1122313) (lf 3959873587) (lf 68725718605909) (lf 3359063)) (node (lf 47832446984199) (lf 139100906021045) (lf 876643) (lf 105562780467216)) (node (lf 999887088542466190) (lf 125908377247941) (lf 8523833403) (lf 105565330604086)) (node (lf 11879653513) (lf 663631) (lf 3326241) (lf 11879653513))) (node (node (lf 15944059559941) (lf 103366241173668) (lf 139103053717709) (lf 3440993)) (node (lf 14429642887) (lf 35738356211759) (lf 139104127393965) (lf 15436283928)) (node (lf 10625612834976674545680) (lf 180325276237892) (lf 69826438225983) (lf 138551351017536)) (node (lf 7315365933) (lf 6107619411) (lf 3211569) (lf 7315365933))))) (node (node (node (node (lf 155655) (lf 12684992677) (lf 14698602707) (lf 3506485)) (node (lf 112711552966797) (lf 1499191) (lf 1135028616763637916) (lf 3228003)) (node (lf 18143619768341) (lf 11732417495893935570990) (lf 69826438094895) (lf 98966515908636)) (node (lf 12953329817) (lf 745551) (lf 141304224751809) (lf 1884355))) (node (node (lf 4630585349) (lf 91277957943850287122137102) (lf 1540278906820018198) (lf 3506497)) (node (lf 14161207443) (lf 12819341499) (lf 12986944728738600452128) (lf 3506545)) (node (lf 1270046982634954770) (lf 1441187619047604256) (lf 811059) (lf 1597603)) (node (lf 55528357404677) (lf 14832771277) (lf 3482023) (lf 876640))) (node (node (lf 2617434119) (lf 97318524493969) (lf 136354006204568) (lf 3260747)) (node (lf 46732801187861) (lf 33538661785629) (lf 1062975421309026468) (lf 3359103)) (node (lf 103914386186381) (lf 1630403) (lf 16712130743) (lf 15302197348)) (node (lf 96218610196615) (lf 7449731087) (lf 3424537) (lf 16912449643))) (node (node (lf 1677860873) (lf 12550856883) (lf 68725987057741) (lf 3539287)) (node (lf 118207768879251) (lf 106115557073053) (lf 2056427) (lf 9664708624)) (node (lf 1318945) (lf 1630279) (lf 1711436586065690684) (lf 15436529718)) (node (lf 1433773) (lf 794705) (lf 3227943) (lf 1433773)))) (node (node (node (lf 1335429) (lf 15906349229) (lf 1531274456545771588) (lf 3424567)) (node (lf 13892722831) (lf 1396146124410372118) (lf 53332690001999) (lf 3424613)) (node (lf 10330320810210796666888) (lf 106115691372719) (lf 131407344681134) (lf 117658213859356)) (node (lf 106113677893777) (lf 1794253) (lf 3162371) (lf 14227865684))) (node (node (lf 78582687194285503361908741) (lf 11745419407) (lf 8191327264458147414166) (lf 3227975)) (node (lf 46730922074131) (lf 1548349) (lf 13060772240729089523746) (lf 3506547)) (node (lf 14698127515) (lf 141300197630113) (lf 2023651) (lf 1925283)) (node (lf 99517413531813) (lf 15906480325) (lf 3178761) (lf 15436906596))) (node (node (lf 10134560903) (lf 106114751766673) (lf 14967070875) (lf 3457359)) (node (lf 1237015) (lf 95507501207548606221221916) (lf 15504023721) (lf 3473791)) (node (lf 8117414157133615939724) (lf 5704884293) (lf 17249018073) (lf 2031784)) (node (lf 127004935774343) (lf 16040730831) (lf 3195163) (lf 16912466044))) (node (node (lf 92919001325703) (lf 33538661834773) (lf 68725718556701) (lf 3178845)) (node (lf 100615582834823) (lf 139100905971885) (lf 7315693613) (lf 98966247473176)) (node (lf 35736342732817) (lf 127008023109831) (lf 141304224768189) (lf 12214845494)) (node (lf 1417261) (lf 14027440332) (lf 3195179) (lf 1417261)))) (node (node (node (lf 1597575) (lf 3288719399) (lf 990910679573217476) (lf 3178813)) (node (lf 7674566190327676371080) (lf 1107986125593821334) (lf 69825364418639) (lf 3309933)) (node (lf 1261025489527668744) (lf 12819292335) (lf 202317522370640) (lf 10469859356)) (node (lf 811043) (lf 1053962173398220994) (lf 3252619) (lf 138552693194836))) (node (node (lf 11074117765) (lf 8781505959783715618958) (lf 9076798001593970114710) (lf 3408201)) (node (lf 15944596496389) (lf 33539064504349) (lf 59930162274341) (lf 3219847)) (node (lf 33537051025429) (lf 9445602264933595480224) (lf 2056403) (lf 12080971828)) (node (lf 125906229469349) (lf 15906480269) (lf 3293453) (lf 15301853284))) (node (node (lf 11208417415) (lf 3691421747) (lf 53332555817045) (lf 3473749)) (node (lf 47830433718279) (lf 106115557187741) (lf 15436906664) (lf 85771570872336)) (node (lf 14966841505) (lf 6778560517) (lf 8389615707) (lf 15436513332)) (node (lf 11879653543) (lf 16040845519) (lf 3490077) (lf 11879653543))) (node (node (lf 92919001391241) (lf 1387137825643986964) (lf 139103053766869) (lf 3318163)) (node (lf 14429642899) (lf 1564735) (lf 68726792429613) (lf 116558433779736)) (node (lf 53328528744465) (lf 1035945575395639430) (lf 1153060609606779068) (lf 15436611648)) (node (lf 4094009381) (lf 5839167571) (lf 3326251) (lf 4094009381)))) (node (node (node (lf 1089541) (lf 3154436111) (lf 120960776315076) (lf 3350935)) (node (lf 1204243) (lf 4228358203) (lf 122610177982670) (lf 3408241)) (node (lf 118757994471574) (lf 35738221944865) (lf 1007715) (lf 1376291)) (node (lf 1859747) (lf 6241755205) (lf 3350935) (lf 16644751446))) (node (node (lf 1543577607) (lf 3288702993) (lf 136903762026649) (lf 3539273)) (node (lf 46730922074117) (lf 68723839311925) (lf 1603340847750348836) (lf 3441021)) (node (lf 85835946946058649289785356) (lf 581699) (lf 1728691) (lf 1597608)) (node (lf 8412526040113556504708) (lf 6375989319) (lf 3211543) (lf 16913318012))) (node (node (lf 1140924423) (lf 3691405331) (lf 68725718605853) (lf 3408215)) (node (lf 10256632912558071889926) (lf 139100906021021) (lf 1007723) (lf 116557896908816)) (node (lf 999903581619568790) (lf 117111747289221) (lf 16980599003) (lf 13087719478)) (node (lf 792726454291169416) (lf 6510223439) (lf 3178789) (lf 792726454291169416))) (node (node (lf 9887797121270329483268) (lf 12617949362) (lf 121510330736797) (lf 3473761)) (node (lf 14429905047) (lf 69823350956087) (lf 1067481769849749676) (lf 10201423896)) (node (lf 10805813401) (lf 1477224662940811272) (lf 1720444884832075870) (lf 12885934144)) (node (lf 7315234829) (lf 5839151123) (lf 3375413) (lf 7315234829))))) (node (node (node (node (lf 9518817198302440767492) (lf 11611185293) (lf 14430134419) (lf 3522869)) (node (lf 918828891648401540) (lf 34638307680279) (lf 1826911) (lf 3342691)) (node (lf 13745439023113) (lf 11732696719070832541742) (lf 131407143362735) (lf 100066027552796)) (node (lf 12953329809) (lf 12175328519692063703106) (lf 17249042680) (lf 2031683))) (node (node (lf 2483200005) (lf 11879702695) (lf 1540282755446259734) (lf 3522881)) (node (lf 945853788618670227) (lf 16845873339) (lf 1585320401457348640) (lf 3539313)) (node (lf 1270064576834265106) (lf 1441187618913386528) (lf 679987) (lf 1335392)) (node (lf 55528894275589) (lf 15906513101) (lf 3514795) (lf 2031712))) (node (node (lf 4764917767) (lf 106114751783057) (lf 6376104027) (lf 3293515)) (node (lf 46732801122309) (lf 68723570810925) (lf 15503777959) (lf 3383707)) (node (lf 846764701413228684) (lf 1728707) (lf 16577781975) (lf 1884328)) (node (lf 127005338443943) (lf 100949364644900102929432590) (lf 3473689) (lf 1032299))) (node (node (lf 9739988966106397196292) (lf 12282388627) (lf 53332555702301) (lf 3359067)) (node (lf 10268893319) (lf 139101174472877) (lf 1941613) (lf 85772107743256)) (node (lf 18143888220177) (lf 5839118407) (lf 1711436586065559612) (lf 12214689846)) (node (lf 1532079) (lf 6510223377) (lf 3309863) (lf 1532079)))) (node (node (node (lf 1597573) (lf 15906218125) (lf 1531274456545771540) (lf 3473719)) (node (lf 13892706439) (lf 855784546461073558) (lf 69825498701911) (lf 3457381)) (node (lf 1261025489527685140) (lf 12953575607) (lf 7449976913) (lf 10469769244)) (node (lf 864779649611399312) (lf 1794255) (lf 3187075) (lf 125358553464916))) (node (node (lf 9463472261) (lf 16040452263) (lf 9076798002144061571222) (lf 3293511)) (node (lf 29139004465171) (lf 35738222026805) (lf 8634112179769926238370) (lf 3252619)) (node (lf 12550627475) (lf 869299194305052832) (lf 2023635) (lf 2031651)) (node (lf 95119098552453) (lf 13758931085) (lf 3211529) (lf 15301697636))) (node (node (lf 11208302727) (lf 106114751733905) (lf 16846119067) (lf 3375445)) (node (lf 30238247673875) (lf 95509714830349899919622172) (lf 16711999657) (lf 3506559)) (node (lf 990895282853224588) (lf 6778626117) (lf 140754200477912) (lf 16912810108)) (node (lf 127005875364007) (lf 14027448463) (lf 3244315) (lf 127005875364007))) (node (node (lf 84122371432581) (lf 33538661720085) (lf 68725718491165) (lf 3277149)) (node (lf 118207768879239) (lf 139100905971869) (lf 8389501005) (lf 100065759117336)) (node (lf 53328528777233) (lf 118211393151111) (lf 141304224522429) (lf 117660629778496)) (node (lf 3288703013) (lf 14027440272) (lf 3244331) (lf 3288703013)))) (node (node (node (lf 1335443) (lf 4228259887) (lf 120960776315090) (lf 3277117)) (node (lf 7674638256168252850316) (lf 1107989974220062870) (lf 12913288357932669026382) (lf 3342701)) (node (lf 119307280507017) (lf 864796144299327662) (lf 202317522370608) (lf 16644276252)) (node (lf 1351843) (lf 1679437) (lf 3260675) (lf 14228111444))) (node (node (lf 13221601413) (lf 1450033) (lf 136903762043093) (lf 3424585)) (node (lf 29139004497941) (lf 68723570860085) (lf 1603340847750594628) (lf 3375485)) (node (lf 33537319477269) (lf 1153027620231053472) (lf 2056371) (lf 12215189558)) (node (lf 99517413499013) (lf 5436465223) (lf 3178773) (lf 1884267))) (node (node (lf 13355901063) (lf 3959857203) (lf 68725987057755) (lf 3490133)) (node (lf 47832447000599) (lf 139101174472891) (lf 893035) (lf 11275468816)) (node (lf 12819062935) (lf 55531042086981) (lf 8389615675) (lf 12080472116)) (node (lf 11342766217) (lf 8781650092566125265038) (lf 3522845) (lf 11342766217))) (node (node (lf 684626317392527492) (lf 11363464594523139899412) (lf 121510733455517) (lf 3375457)) (node (lf 118209782145171) (lf 35738356244535) (lf 110016824868412175078228012) (lf 117657945423896)) (node (lf 53330676293657) (lf 4765294601) (lf 1139548160517701820) (lf 12885778496)) (node (lf 3020201997) (lf 6107603027) (lf 3457327) (lf 3020201997)))) (node (node (node (lf 872488965) (lf 7449468967) (lf 1761367) (lf 3375425)) (node (lf 1543675923) (lf 4094124083) (lf 53332690051153) (lf 3441009)) (node (lf 118757524684936) (lf 1441187619047702576) (lf 1007699) (lf 1376419)) (node (lf 1351717) (lf 7315497029) (lf 3391749) (lf 14362329174))) (node (node (lf 2617319431) (lf 4362477585) (lf 136354006221012) (lf 3162443)) (node (lf 46732801155093) (lf 35738221912093) (lf 15906676901) (lf 3473789)) (node (lf 85837127663781805736280084) (lf 680003) (lf 1126035161941164210) (lf 14228455508)) (node (lf 1368103) (lf 7449731143) (lf 3277079) (lf 1884286))) (node (node (lf 1677795335) (lf 12282405043) (lf 53332555767885) (lf 3424599)) (node (lf 10256777027746147745798) (lf 106115557138605) (lf 1941739) (lf 9664462864)) (node (lf 999903581619568782) (lf 125908377182341) (lf 16980598971) (lf 116560447045686)) (node (lf 385069) (lf 6510223437) (lf 3227941) (lf 385069))) (node (node (lf 86321394720901) (lf 12148162724) (lf 139103053717661) (lf 3490145)) (node (lf 118209782145159) (lf 69823350956079) (lf 1957999) (lf 16644243480)) (node (lf 10805813393) (lf 180324605132808) (lf 1720444884832075838) (lf 786499)) (node (lf 11879686309) (lf 14430150867) (lf 3391797) (lf 11879686309))))) (node (node (node (node (lf 1106053) (lf 15906218149) (lf 1744981) (lf 3359031)) (node (lf 9731956871) (lf 1396149973036711974) (lf 53332690034775) (lf 3375461)) (node (lf 18143619768329) (lf 106115691405495) (lf 131407344877774) (lf 105563585773596)) (node (lf 88521223381137) (lf 1695949) (lf 17249042624) (lf 2031811))) (node (node (lf 4630683653) (lf 12819243183) (lf 119311441649815) (lf 3547567)) (node (lf 15944596496403) (lf 12819325083) (lf 1585320401457250336) (lf 3359091)) (node (lf 10537361555) (lf 106115557105825) (lf 1666398938913718322) (lf 1884195)) (node (lf 10773132750418740527108) (lf 14027432077) (lf 3547567) (lf 16912449632))) (node (node (lf 4765048839) (lf 106114751766697) (lf 8255135771) (lf 3342667)) (node (lf 83417800140907063963435012) (lf 68723570810909) (lf 9076870067985174806694) (lf 3408255)) (node (lf 990879889489084556) (lf 1859779) (lf 16577781943) (lf 1376363)) (node (lf 100616656707719) (lf 14027448519) (lf 3490073) (lf 16913465468))) (node (node (lf 84122371432583) (lf 1482805) (lf 68725987057693) (lf 3440987)) (node (lf 12282175639) (lf 139101174472861) (lf 8389501029) (lf 10939990040)) (node (lf 35736342732825) (lf 5839052807) (lf 14020088513050138345532) (lf 16644489270)) (node (lf 1925295) (lf 663569) (lf 3326247) (lf 1925295)))) (node (node (node (lf 1204359) (lf 8707709976289488437388) (lf 1531270608053633044) (lf 3506487)) (node (lf 13892968591) (lf 1107989974220161190) (lf 69825498701903) (lf 3506533)) (node (lf 1261021641035644936) (lf 12953575599) (lf 7449976881) (lf 125354795368476)) (node (lf 303139) (lf 1794243) (lf 3195139) (lf 15436775508))) (node (node (lf 11074084997) (lf 12819226767) (lf 9076770979996205891734) (lf 3342663)) (node (lf 46731190509587) (lf 35738222026781) (lf 1876069) (lf 3449251)) (node (lf 981886983818403986) (lf 1153027620231151792) (lf 2023603) (lf 2031779)) (node (lf 125905692598437) (lf 15906611405) (lf 3326217) (lf 16644866148))) (node (node (lf 13355786375) (lf 797232803100295312) (lf 9224371956933029675162) (lf 3391829)) (node (lf 47830433718291) (lf 95509714816837451367415836) (lf 16711983273) (lf 3539327)) (node (lf 10805764239) (lf 6778691653) (lf 2056315) (lf 1376382)) (node (lf 6715398561535624495238) (lf 14966972615) (lf 3277083) (lf 6715398561535624495238))) (node (node (lf 92918464454789) (lf 1387141674136125476) (lf 105180088500219139439820828) (lf 3342685)) (node (lf 118209782161559) (lf 139100905906333) (lf 8389500973) (lf 105563317338136)) (node (lf 53330676293661) (lf 127008023044231) (lf 1153060609606910172) (lf 12885688384)) (node (lf 4094042157) (lf 14027423888) (lf 3260715) (lf 4094042157)))) (node (node (node (lf 1597587) (lf 7449485359) (lf 118761551708356) (lf 3211583)) (node (lf 7674638256168252850312) (lf 9076653868811560468630) (lf 14967070935) (lf 3285391)) (node (lf 87971199107208) (lf 1581121) (lf 202317522141232) (lf 138548935098396)) (node (lf 1368227) (lf 5436448837) (lf 3293443) (lf 14362083414))) (node (node (lf 13221798021) (lf 4362477615) (lf 119311441764505) (lf 3457353)) (node (lf 46731190542357) (lf 35738221977645) (lf 1603340847750594596) (lf 3391869)) (node (lf 51129505521685) (lf 1153027620096835744) (lf 1859795) (lf 12886278208)) (node (lf 125906229436549) (lf 6376005711) (lf 3227925) (lf 1925350))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 53332555816989) (lf 3539285)) (node (lf 47832446984211) (lf 103916399665309) (lf 909419) (lf 100065222246416)) (node (lf 855771900466610318) (lf 55531042021381) (lf 8523833435) (lf 16644472884)) (node (lf 11342749833) (lf 6510223439) (lf 3211553) (lf 11342749833))) (node (node (lf 756683911430455428) (lf 1387141674136010772) (lf 139103053766813) (lf 3408225)) (node (lf 12282159239) (lf 69823350956091) (lf 139104127590573) (lf 10201333784)) (node (lf 53330676293649) (lf 5436383241) (lf 1153060608667254972) (lf 16644571200)) (node (lf 7315234853) (lf 5704933395) (lf 3506479) (lf 7315234853)))) (node (node (node (lf 1409359877) (lf 4228243471) (lf 1540282755446358086) (lf 3408193)) (node (lf 1812127763) (lf 4228341787) (lf 53332690051105) (lf 3457393)) (node (lf 972865490711134344) (lf 1441187619047702560) (lf 1007667) (lf 12080930868)) (node (lf 29140078338053) (lf 7315628109) (lf 3416479) (lf 15301640288))) (node (node (lf 4764803079) (lf 11215908654132681342992) (lf 119311374647448) (lf 3195211)) (node (lf 29139004465157) (lf 68723839311917) (lf 15369543845) (lf 3506557)) (node (lf 85837127663780156267462668) (lf 811075) (lf 16712130791) (lf 14362673238)) (node (lf 1324083581831888902) (lf 5302181903) (lf 3375385) (lf 2031723))) (node (node (lf 1140924421) (lf 12550840499) (lf 68725987057749) (lf 3473751)) (node (lf 10268893331) (lf 106115557138589) (lf 1958123) (lf 15436218384)) (node (lf 999903581619536014) (lf 954875284410613892) (lf 2072701) (lf 12214599734)) (node (lf 483375) (lf 663629) (lf 3309861) (lf 483375))) (node (node (lf 95118293082253) (lf 103366241173668) (lf 139103053652125) (lf 3514795)) (node (lf 7896026202252887867526) (lf 69823216705591) (lf 8523735119) (lf 10201579544)) (node (lf 12953329821) (lf 180325276237832) (lf 1720444884831944766) (lf 1597536)) (node (lf 11879686285) (lf 14698586323) (lf 3424565) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa36146852f0529 0xa562e186af0cf1 0x6d60da82e90501 0xa023e6c25d0521) (w 0x15442bf47cf8362 0x1f4e1f984208fa3 0x1f562b0851d0815 0x16842d186bb0ca6)) (q (w 0xd3c25d868b0d1a 0x14742bf45a389ce 0x1f6635c86888faf 0x196421247db8d36) (w 0x1f7608885bf0b52 0x1f7e12980bd04e1 0x18c43f0c6c50cb1 0x1f9636286068fc7))) (q (q (w 0x43414487e78b7e 0x1fae05e87e984a6 0x19dc3f6c6b90d6d 0x12943f8c5610fdf) (w 0x1fd627884630fe7 0x162c2c685db0351 0x1f842df47f7800a 0x147c14447f98842)) (q (w 0x1b2430787fb8afe 0x197433085a10b4a 0x1ffe29284208ffb 0x20062b785330829) (w 0x1032401c2530511 0x1b14361480587e6 0x10c2404c6b5100f 0x1a6a215c42b0a5a)))) (q (q (q (w 0x2d413844318fda 0x1e9c2c1876e9017 0xc2418781e8901b 0x20460c1811e901f) (w 0x204e32c86c50c99 0x1a9e2d486a70a4d 0x1dea40ac6b90c3d 0x19d240bc7cb0b06)) (q (w 0x206e36188198d8a 0x1abc2ff481d894e 0x208633a84a6903f 0x188c2d2867d094d) (w 0x209640b87c89047 0x193a413c5210971 0x20ae33b88298d72 0x12a240cc8190cb1))) (q (q (w 0x20b6327859f0cee 0x188c33ec67f0cf9 0x20c640a85fc905f 0xa8622382a10249) (w 0x15ea223c5490521 0x1abc32848338aa2 0x16943018272906b 0x14742bd48378caa)) (q (w 0xc9241dc41f1073 0xbec2bf483d9046 0x1872420c551107f 0x1acc2e548438d8a) (w 0x211630e83228b97 0x36a423c6c30b52 0x1f9430e40db8b76 0x21260d581e88b77))))) (q (q (q (q (w 0x7a2425c52f04f5 0x86c143484d848e 0x5ec0ac421b843e 0x213e1298272843f) (w 0x15c2428c6c50d31 0x16942e948538a6a 0x17c433986448ba7 0xa4a42ac1e1070a)) (q (w 0x150c2a64857838e 0x216e130827a90b3 0xefe1df83c31075 0x15ca1e1c1ab0501) (w 0x166c2f9483b8556 0xff420a45f383c2 0xc340e3828c90bb 0x218629184b890bf))) (q (q (w 0x7a2431c2ed0ae5 0x5ec08c48658aba 0x21a623e841490cf 0x7a2435c25d04f5) (w 0x1ae42fe486d83fa 0x1cbc3c3801890df 0x21c633f86028f0f 0x20dc20748738caa)) (q (w 0x194a43ac253106f 0x103c43bc68d0d42 0x49c05248798972 0x9ea43ec26510f7) (w 0x704146487f85da 0x210e42186c29103 0x1042423c8470b01 0x19fc32a4883905a)))) (q (q (q (w 0x221e2ab857e910b 0x2226296853b0525 0x103a445c183022d 0x17c40f0488d8a4a) (w 0x214642886c28be3 0x1b0c447c7d70841 0x482361c5a90cb2 0x119c0a048918312)) (q (w 0x22562a482929127 0x225e0cb81990e42 0xcda43fc25d10fd 0xc7a44cc18905ce) (w 0x181c145489b8b76 0x207c35d46078b52 0xb1c2b28271103f 0x1aea44ec0b508ce))) (q (q (w 0x119c2b2489f8d5e 0x228e41882709143 0xa1a452c8090ac5 0x1ada44dc2fb1136) (w 0x229e18f8815902a 0x1b02225c44b0935 0x1abc32e48a98b4e 0x22b635786349157)) (q (w 0x22c61bf88af8cf2 0x22a42b148b3894e 0x1abc30548a98c22 0x164245ac6c90c17) (w 0x142f688b78d5a 0x22ee17581e89173 0x22ea45ec4510831 0x22ee13d82d985b2)))))) (q (q (q (q (q (w 0xe1400288b70c81 0x1fc63f884a0916f 0x22fe2cf86b70ac9 0x12a4460c7ef0ac9) (w 0x2126424827c9187 0x12da462c25304dd 0x97413e48c78a36 0x232e246841e9193)) (q (w 0x233632786b90c65 0x233e0958477089d 0x9ea468c2fb0645 0x94c14348d38556) (w 0x235e176828091ab 0xb6e16d82ef03d1 0xc5246cc81b0afd 0xc560af8159054e))) (q (q (w 0x166246dc7e50c61 0x148425a45998b36 0x167c32786890816 0xc4410181e88b37) (w 0x9743e6827d04f6 0x1584286857a8d13 0x19d435a86c90942 0x196432e85a90b42)) (q (w 0x196633f86608b53 0x153c2bf465d8c1e 0x98c0f4466185e6 0x237e17d88d491bb) (w 0x238623080c30819 0x129a471c5510ac9 0x1fbc25448e587c6 0x23a6417831e91cf)))) (q (q (q (w 0xd3c3b848eb894a 0x23be41584a491db 0x107a478c4e70ec1 0x229c2b248f387e6) (w 0x23d6418831e914f 0xf8c25448f784e2 0x129247dc17511f3 0x206425248fd9182)) (q (w 0x240640a856291ff 0x158a32ec65d0515 0x19fc31c490389de 0x17262d385c88c73) (w 0xcdc19a82e3101d 0x32c088490582fe 0x24261f484a6920f 0x102a485c34f0821))) (q (q (w 0x2dc381490d869e 0x243e41a86ba8e07 0x19542b2851d0819 0x180c2d085a50d76) (w 0x164400245a58bfe 0xd3c44145918b26 0x1684328840c8b27 0x159413886bb0a4a)) (q (w 0x5cc25445a18b4a 0x1946094815a8bff 0x168605e82bb0b41 0x158232ac34f0ec1) (w 0x23741484911873a 0x9e2489c197039a 0x169c308491584ba 0x245e18b85868c23))))) (q (q (q (q (w 0x213a48cc1290295 0x169c302484f817a 0x181645c81e08b4f 0x17fa45cc8af0951) (w 0x169413845ff87c6 0x168415d80bd0a3e 0x16962f681e08b43 0x15842f6c90f0819)) (q (w 0x247628d84b49237 0x7a2320c6410709 0xb5c0f4491f85a2 0x20542b442d785d2) (w 0x14d4152884885d3 0x14742b242a589c6 0x167c32786b70816 0x205633b88f889c7))) (q (q (w 0x1a8434f48498b3e 0x1464490c67b0d3f 0x22bc1bc49238952 0x24961f1834f0952) (w 0x113a493c34f06f1 0xf8c441444f8256 0x17f435c85c09253 0x24ae44682728bfb)) (q (w 0x9ca101c20304f5 0x1a8431b492d817a 0x1c0a497c5c50c6f 0x23342074703817a) (w 0x24ce28f883e9263 0xc8a49ac07d0299 0x4a415449378c42 0x24ee03186d49273)))) (q (q (q (w 0x24f608982950951 0x24fe0ba81690e0d 0x17024a0c51f0afd 0x162c00249439052) (w 0xc34196458b8b1a 0x167c327840c8b1b 0x193e16b827a8b3f 0x108a4a2c4610949)) (q (w 0x212435b49478cba 0x10344a1810c8d6f 0x25261a4840a9093 0x18842e1c6af0b85) (w 0x2536191810d1297 0x232a4a7c2630551 0x19d4472495187e6 0x2556030811292a7))) (q (q (w 0x114420a49578172 0x256e2c1873692b3 0x22ea288c511094d 0x73e0cb81cf04ba) (w 0x229e2a882fb114d 0x52245dc0b90225 0x21c4138495d824e 0x257e08688718b8e)) (q (w 0x10944b0c819094d 0x24be497811092c7 0x1d3a4b2c4670e01 0x14f24b3c73f091a) (w 0x12a24b4c40104ca 0x18c4493496b905e 0x24e036809292db 0x25c04883a707d5))))))) (q (q (q (q (q (q (w 0x118441688e092df 0x60408f482d87e6 0x23d647a826e92e3 0x25424b9c4e70ac1) (w 0x123422f85510b52 0x13bc16285628b53 0x24e03e809292eb 0x247a190c23d0641)) (q (w 0x243c205491f85ba 0x105a4bbc34f0ad2 0x39c148497987fa 0x25f629184b692f7) (w 0x11ac402890f0ac9 0x247a4bfc2c70186 0x260619a8331048a 0x14bc2b884bd04f1))) (q (q (w 0x9e24c1c54d0a52 0x8042b8853503fa 0x261e235840c930b 0xe024c4c8510a2d) (w 0x227c34548cd919a 0x103244fc4bb0ac6 0x7a24c5c7d31026 0x103a4c6c2d305c6)) (q (w 0x17b42b2498f91da 0x17b605b855108d6 0x1a721bec7e306f9 0xc2c4c6469d8d5e) (w 0x1a2a4c8c335066e 0x21dc25a468b8d5e 0x264e27285708d5f 0x131a4cac4e70ac5)))) (q (q (q (w 0x266627e899786c6 0x227e1a784e7113d 0x1a324cdc3770975 0x1a7431a468d8d42) (w 0x1a7611283348c6b 0x267616e891f101e 0xcc419b824b101d 0x9140448232933f)) (q (w 0xb7448f899d101e 0x14d413d499d933e 0x102c22889a18ae6 0x14d44c984ba9347) (w 0x264e140827b033a 0x7a24d2c1cd051d 0xbc14049a7860e 0x21b6113886c9353))) (q (q (w 0x10c62b084310a31 0x9f24d5c53904f1 0x166400249ad8a72 0x10c62a884308b33) (w 0xa4a4d7c08902bd 0x26c612e87cd0452 0x9f24d9c5471349 0x189c31242038406)) (q (w 0xa34115815e8c4b 0x894146422b8626 0xf9e1f38518936b 0x26de272854f0ae9) (w 0xa3a344c9b10d11 0xb540f449b980a6 0x30c4c349bb85ca 0xc2c4da8334930f))))) (q (q (q (q (w 0x262e1f9898a936b 0xa324dec031082d 0x22943e849bf861a 0x27061a787b0914b) (w 0x65401982050371 0x81626f85068067 0xdc2283c4df0a11 0xd1c25643718686)) (q (w 0xd7e1a0835e868f 0x7421b0c34106c1 0xd0c1b941d1832e 0x12b626f850a86e7) (w 0x6e226ec4dd09f5 0x6540dd41b9832a 0x13ee2a187cc8377 0x21b2284c43712f1))) (q (q (w 0x135427a450b832a 0x6460c881be89eb 0x69a0dfc33b06d1 0x136425541a7831e) (w 0x6a60c781a886d3 0x25ea255c0f710bd 0x61c04947cd8a86 0x217e17589848127)) (q (w 0x267a436c5471225 0x124c1df4913830a 0x25ee0c2899c877f 0x120c7c18f0fed) (w 0x163c00245978b2e 0x162ca80048b1f 0x782015c59d0055 0x17ac0f045958bd2)))) (q (q (q (w 0x7862f781e08b3b 0x88a2f4c5f50445 0x18f41c242238bee 0x17be31f83848bd7) (w 0xe122fac6430709 0x191c1c245f78c8a 0x18f632483c4870b 0x11221e2c64b0789)) (q (w 0x19a4224463f8cca 0x112633384488c87 0xda2322c68306d1 0x1aa429343698d0a) (w 0x149e35585268c8f 0x18fa31ec6c50c79 0x1ae4015463f8d8a 0x191e35c86468057))) (q (q (w 0xf122f4c6a10bd1 0x19fc2e343c58d42 0x190e33f86428b8f 0x16e22eac6270ba9) (w 0x1ac431445b98d62 0x165635885948c4f 0x163a2f5c6b10bd5 0x1acc2ce458f8d66)) (q (w 0x17be35985ee8b3b 0x17722dbc6ad0b6d 0x1ab42f145dd8d5a 0x18a6356862a8bc7) (w 0x12315c6ad0c89 0x1a5c0f040058d2e 0x17d634b85f483c3 0x17422d9c6730b65)))))) (q (q (q (q (q (w 0x19cc31645d18ce6 0x165e33985968c5b 0x179a2fbc6730bed 0x186c2d745e78c36) (w 0x176630d85d88b5f 0x621a2c3450031 0xd0c00c43418682 0xe261c480188687)) (q (w 0x621c7c38f0031 0x1e2400c461b8e76 0x19263ad80188c8b 0x62325c7830031) (w 0x1dfc00c46658de2 0x5e00b83928033 0xe4a333c7230725 0x4c1c9400d801a))) (q (q (w 0xe4e39586668027 0xda20cdc19b068d 0x64c31543478326 0xda638e861a8327) (w 0x192230dc7310c89 0x1ca4325462b8e42 0x192637386648c8b 0xa3200cc7250031)) (q (w 0x1394261464b90da 0x95c12a86048ccb 0x4c00b87868c0b 0x1e1a333c7c1001a) (w 0xa22334c0eb01c2 0x19fe36786738c22 0x1a0e26e820b0ae5 0x9f2342c3ab0a66)))) (q (q (q (w 0x1a860d9869784c2 0xf9e11e84e707cd 0x10941fd83670b21 0xd3c3d946a98842) (w 0x1ab60d8827c8d57 0x1a0c2b746b184ba 0x91412589a68d07 0xcd2359c3370662)) (q (w 0xfd445b46b98616 0x2dc20846c587ee 0x1bc61f183808dcf 0x1c8623080b71105) (w 0x44c391c9430821 0x1cee45c83808e57 0x1484140819d0971 0x81c26e475b8816))) (q (q (w 0x20a43ec875a840f 0x9e41d782068eb7 0x14a429785710ae6 0x20a444682708eff) (w 0x804432478390de 0x1532100c5770ae6 0x9ea3c4c541086a 0x9140f447f784be)) (q (w 0x3342c848658496 0x221e244888690db 0xf6e1ed83e10709 0x9fc26e85350ae9) (w 0x534019807f0102 0x125c20188ce8067 0x3cc052488d8ab6 0x2960938261080a))))) (q (q (q (q (w 0x1a4e2fb869309e9 0x129245bc48f0709 0x122444388b99036 0x96c14448cf88a6) (w 0x102a4c2c0cd1287 0x1224252499d88a6 0x13724d3c453133f 0x1f5c20643af875e)) (q (w 0x19dc33a8829100e 0x78430a49c3894a 0x115c4cf42cf859e 0x271601b8360933f) (w 0x271e24c84970ccd 0x15ea4e4c0a70b2d 0x26de27f8513136e 0x2424e5c51f050d))) (q (q (w 0x12a24e6c08700fe 0x34443643e187c2 0x184440387fa90db 0x12a23fdc6810cea) (w 0x15444ca49cf88be 0xb2e30982ca93a3 0x10aa309c4db0ac1 0x15542b249d38932)) (q (w 0x3cc07c878693ab 0x85410b857c93af 0xcf419c840a93b3 0x84c4e589d893b7) (w 0x136425b49cb842a 0x184e26a861293bb 0x27524efc1ef0ad1 0x24742b049e18562)))) (q (q (q (w 0x10441aa86c493c7 0x19024edc9db081a 0x29c23849e587ae 0x17d42c8866d0156) (w 0x14d42b949e78c82 0x135c2bd427f84fe 0xff420c44db89b6 0x129c1dc857a93d3)) (q (w 0x13544ee43b9891e 0x13cc0f7856293bb 0x247648e856293d7 0xd024f6c3d706fd) (w 0x231c4f549ef806e 0x28420649eb89e6 0x7c44ef40a18156 0x27c62e3810c93bf))) (q (q (w 0x27ba4f9c2f30afd 0x136425a49ef832a 0xea424149f589aa 0x22bc1c049f7882e) (w 0x186418248af894e 0x186645884a8860b 0x22bc458c34913d1 0x27ee1fa840a93f3)) (q (w 0x27f62e18621063d 0x199a4a5c94b0225 0xa2223bc47f08ee 0x24ce3f288071266) (w 0x27fe2e286370701 0x15fa500c2df10d5 0xe543334a03900e 0x281e2e38110940b)))))))) (q (q (q (q (q (q (q (w 0xd82504c3010be1 0x282e20a84170752 0x129245cc8b90fa1 0x154447e4a0d876e) (w 0x28460068360941f 0x284e20a84170752 0x17da480c901063d 0x190250ac48f0912)) (q (w 0x270a50bc48f0912 0x26724e1c461016e 0x10d420a499d87ea 0xf1c1f54a1987fa) (w 0x2604118891e9437 0x25ee0c2891312f6 0x28760cc819504f1 0x287e0898295094d))) (q (q (w 0x288622f84e70b35 0xa22511c2df0501 0xc92512c61d0fca 0xba615f84ef05d2) (w 0x24da499c2fb1265 0x13840cd49378b86 0xbec49988448337 0x2116415840c89c3)) (q (w 0x10141a24933894a 0x129440d857a944f 0x28ae040814c9453 0x2692516c0890129) (w 0x21c04849a58626 0x168e22f85a2945f 0x1912518c05d0221 0x25c04c808700fa)))) (q (q (q (w 0xd82519c17d014a 0x1740df4a358756 0x12a251bc38106f2 0xb404a4a0d941a) (w 0x704147402d812e 0x28e60fb81a6812b 0x28ee1ab80bb0821 0x28f62a084390a99)) (q (w 0x1fca51fc3e30941 0x290e0b48a4188ce 0x2512522c1731211 0x13c1b8494582de) (w 0x29260188368948f 0x292e33a87e10841 0x1c02526c51d0841 0x292c2524a4f88fa))) (q (q (w 0x2946077842c9497 0x1f442a888bf0d8d 0x153245fc467058e 0x1f843e94a538b06) (w 0x8f41f4892294ab 0x10b41e783709247 0x295e2a08405085e 0x296601b84bf0371)) (q (w 0x296e08d804b0241 0xdc09083290501 0x14745254a5d8062 0x3a408d4a5f91fa) (w 0x239e473856894c3 0x6e613e82030371 0x15d2531c2e70e01 0x156442a4a6589ee))))) (q (q (q (q (w 0x16042bf83bd0a02 0x299e3f08807083e 0xcb2125c24b0659 0x5bc41642e385c6) (w 0x204e409890c905b 0x242534c06d022d 0xda2112c089044a 0x13ea535c0f101ee)) (q (w 0x13ee12e85431372 0x2412373c34f0dcd 0x1292169c2d310ca 0x13fc2bd48d991b2) (w 0x42e05a810a9373 0x1aa406780d30b31 0x18f2536c641070a 0x1f8427f8365077e))) (q (q (w 0x219419b43bf900e 0x2144289463d8316 0xb4e169891290a3 0xcb2537c20314b1) (w 0x16fa538c18510ca 0x18c41bf4a5594aa 0x1abe357840e94e7 0xfe45254a75869e)) (q (w 0x29e622a848714ef 0x13b447c87ef0ad1 0x277c1924a7b88c6 0x35421149df857e) (w 0xcc4153850a94fb 0x94c1384a7f866e 0x27c64f886029503 0x482391c7230219)))) (q (q (q (w 0x9844f74a8380e2 0x432542c28104f6 0x5d40864a87816a 0x2a2e54284189513) (w 0x2a3605b84610821 0x2a3e24682fb0ff9 0x9c24a2c48d1289 0x6cc1404a9190e6)) (q (w 0x2a5606182709527 0x46a54bc545085d 0x60c0904a998306 0x29fe53f82809537) (w 0x15d254ec4c10831 0x19cc3314a9f88fa 0x2a862d382708ce7 0x2982551c17b0241))) (q (q (w 0x169c3484aa58872 0x2a9e0c183308d23 0xf3e21683cf085d 0x2aa62a084350859) (w 0x45a555c4791431 0x2a32556c18100e6 0x105a546c61f1052 0x1052557c4150752)) (q (w 0x289418f49f793ee 0x46a559c2bb1563 0x133439c4ab58312 0x1542164ab78f02) (w 0xdb42154ab98852 0x10d455c4abb81f2 0x10ca55ec54107fa 0x1f6c2894abf81f2)))))) (q (q (q (q (q (w 0x18c0884ac1896a 0x2b1624688409587 0x4ba563c36d0865 0x21a2226c55d089a) (w 0xcb2564c3fd086e 0x14cc2b94acb901e 0x14a42998ab8959b 0x2b3e07281169573)) (q (w 0x103a568c4010829 0xafc4814ad39522 0x94c17d82889207 0x160256bc0d515ab) (w 0x5bc18f481d903a 0x2b6e1b8842895b3 0x217256ec1890291 0x2adc3c2485d886e))) (q (q (w 0x100c24b842c956f 0x125e13282928807 0x153256fc6250649 0x7241494ae18876) (w 0x2b96018811c95c7 0x2b9e148825104e1 0x2322096c12d0551 0xaec18f42a98366)) (q (w 0x2bae3ff828a95d3 0x10ac216836f144d 0x97c13c442b8a8a 0x904426442d8366) (w 0x289e2a3828e909b 0x2bb617f830110a9 0x1fce22f85510fe5 0x2bbe22f85511451)))) (q (q (q (w 0x2bc605880c50b31 0x4ba579c45f09c5 0x1ffc14442a7854e 0x2bd63f087e501aa) (w 0x9c2151c2a303d1 0x39443346058c0a 0x566153815890cf 0xa9e2a882c71141)) (q (w 0x223a450c43d0235 0x2be617d8af7891a 0x2bee23382c111f9 0x1c6a4fec9fd0219) (w 0xf8c30c471b899a 0x25618580948c33 0x105a38dc71b0e4d 0xd3c25c47278876))) (q (q (w 0x3f607e885695fb 0x220242bc5471349 0x20e421049a58616 0x2bfe29d827c9073) (w 0x1cb232ec65d0841 0x5b4484471b8e36 0xbec45a857c8e5b 0x2c0e2288a189603)) (q (w 0x15ea582c52f04f9 0x2012583c551091a 0xf94254480588be 0x2b2e0c18aca9613) (w 0x44a216c2d10859 0x1ac08b416582ca 0x1372075c0eb1617 0xf82106c3b3041a))))) (q (q (q (q (w 0x14cc20c43e188ba 0x2c3e2ab8646961b 0xee41da851d1195 0x10944cc88388773) (w 0x64e19f81929333 0x2aa219fc33f068d 0x152407e434787fa 0x2aa616f8adc81fb)) (q (w 0x1a4a52bc00f14ad 0x5a4390469389aa 0x27ae0f689ea8e43 0xefa174c23905d1) (w 0x5a44e143bf8926 0xfbc1c383ec9387 0xefe1ec83be87db 0xfbe229845d0709))) (q (q (w 0x272638d80b31391 0x15dc13f85331539 0x2a76176847d0ae6 0x14cc20c80371469) (w 0xbb4431827f0aee 0x8340a6427f88fa 0x169256ec5770a67 0x7e4110829b0326)) (q (w 0x184c2b087d10af6 0x19643f686470d9a 0x96c06b87d30cb6 0x16920c9c71b07e6) (w 0x15ec0fc82210536 0x1b3430985610fa2 0x108c32d86590fda 0x16dc2c5836701b2)))) (q (q (q (w 0x16de38d8ab70b6a 0x1f440fc829b1411 0x1fb436686130ac2 0x282638d865b0cb2) (w 0x136c2b081f90b49 0x191c35386c70d6a 0x1c6c142829b0602 0x31c09986429623)) (q (w 0x191c309826b070a 0x15fc36386cd0fda 0x107c1b2833f1622 0x16442cb85991412) (w 0x16dc55b80d901aa 0x4cc091426b8e36 0xa6c27f85f70892 0x174430987d10af6))) (q (q (w 0x22ac50487ed0d9a 0x9ac3e9865b0cb2 0xd3c1f98ab70326 0x1a9a099c34b06a2) (w 0x35c1428599067e 0x107c21087d106ce 0x1c6c55b87e1100e 0x1594099840c8327)) (q (w 0xd440c986b50c9a 0xcfa099c3f3069e 0x7e429385f309ce 0x1594142829b0602) (w 0x10843e884db0ac2 0x22143f088070d7e 0xfcc099840b0c9a 0x69413941338e36))))))) (q (q (q (q (q (q (w 0x9ae466840a8327 0x9f2142c3ab0aed 0x14b4297841714de 0x2baa1d5c43b0a9a) (w 0xfba224c7e50fc2 0x1c6c486840f15e2 0x9cc34884b88a4f 0x174652a810c8b6f)) (q (w 0x190e14d829d050d 0x12fe01b84bf06c1 0x191e1f184e711cd 0x1252466c0cf0841) (w 0x12d224ac5ef0ce2 0x19c6290834d09d2 0x96e06b825b0515 0x1c6c2c585b5018d))) (q (q (w 0x2826071811a818f 0x213252ac0711535 0x1b82537c3350f82 0x16145374aeb82da) (w 0x203a537c2e10016 0x8b40ed4b118f82 0x8b626f891f109a 0x1ab4588825f14dd)) (q (w 0x2c0d8828105ba 0x137e52a843b0306 0xe3c1a084830831 0x131c26843898712) (w 0x8b41c4805300aa 0x14bc0cc853b04c2 0xb44170827d135a 0x37c1c4405385be)))) (q (q (q (w 0x65416f82e101ca 0x137c21d811500a6 0x10040728344845b 0x137c0298195045a) (w 0xe22029c1150876 0x9f40cc853b01ca 0x137c02986a10366 0x222a029c2df05c2)) (q (w 0x66429d838900d6 0x137c35081b304fa 0x45602982df05c2 0x222a116c1cb09a1) (w 0x191c3d7405380a6 0x2bac38a438f8f8e 0xb7c17082ab071e 0x14be16f8714871f))) (q (q (w 0xe3c29784670f8d 0xb8408a805300e6 0x90456540538876 0xa040d58a1d03ce) (w 0x1f040f4411580a6 0x9ec12f8a1d022a 0x10ec02982810356 0x4560e181da80a7)) (q (w 0x1e920f3c8c71329 0x2a6a029c0530876 0x4540f4438f83ae 0xe241c8806b109a) (w 0x66429d826113ee 0xb7417082d105be 0x14c26f828104fa 0x31a029c053071e))))) (q (q (q (q (w 0x31e06a80d701b2 0x456109821d0a2d 0x1a4a1c4c51d1371 0xe3e289851703e2) (w 0xbec1298a250639 0x137e2c38ae08723 0x52411782090545 0x56e0ad821f028e)) (q (w 0xa24143804301b9 0x8264c4858081bb 0x12dc1ce84eb10a9 0x15ea10fc71b0972) (w 0x1292117c5570922 0x162a151c4a70732 0x1c6c00243998e36 0xe7638d858e800b))) (q (q (w 0x1662297c71b0d89 0x1c6c2c8457b8e36 0x163e38d85968b17 0x17ca2c8c71b0be1) (w 0x1c6c2d245978e36 0x165638d85948b33 0x7822cec71b0b39 0x1c6c35441e18e36)) (q (w 0x17c638d89da8b4b 0xb3a2f9c71b10a9 0x1c6c4f342cf8e36 0x1aa638d886c8d27) (w 0x29b2356c71b14cd 0x1c6c57646c58e36 0x181638d860490ab 0x17ca38dc71b15e1)))) (q (q (q (w 0xaec471486d87ae 0x1bf421b879a9117 0x10d421d86f4918f 0x133c3d546f5918e) (w 0x14fc3b148c7899a 0x26e633482929313 0x276e2c785e50321 0x16422fac5f50cd9)) (q (w 0x2f447b466d8b1e 0xa4c0e081e893cf 0x27de29485350aba 0x160250ec021031d) (w 0xf8c1044a258926 0x29561f185168413 0x299e24384531265 0xe12536c0d50ba1))) (q (q (w 0xd941bc4a6f8af6 0xea41424a9b87ae 0xea627885f2850b 0x13c605e80b50e11) (w 0x11be2f5866b08dd 0x9bc1388025031d 0xd9c38d833e8bd7 0x36e1ce80da8cd7)) (q (w 0x2bae24584870c81 0xa3414881c111b9 0xae454a48dd8a86 0x2bb61a58a6e952b) (w 0xa22571c54715c5 0x2afa578c25301aa 0x8740c84abf86de 0x154424681329623)))))) (q (q (q (q (q (w 0x2af41fe8ada8267 0x13bc2f94abd8a82 0x2c4e06a842495b7 0x2c56145852514f9) (w 0x31a58bc0d70841 0x1382063c40b004e 0x1386246817501aa 0x1d263a484cd0f81)) (q (w 0x45a3e0c025034d 0x3bc1464b1981d2 0x20be41788e49637 0x165a58ec2210be5) (w 0xc7258fc2ad056e 0x1d243db4b219062 0x168622f85a08e93 0x16023dbc1750645))) (q (q (w 0xbec54787ff0cfe 0x12d2591c48d01aa 0x12342504b258d1a 0x1e0a594c3e3164f) (w 0x13a42f94b2b817a 0x252c1924b2d89d6 0x1ff43ff867e9297 0xbec06a88410cff)) (q (w 0x2cc6487890c965f 0x103a028c05106e1 0x2cce05e8371869e 0x432589c48d1625) (w 0x28e425a4b35819a 0x95413744b98972 0x2f41a787829473 0xd3c22c89fa966f)))) (q (q (q (w 0x994078887a93f7 0x11142b0487b8802 0x11541ed44458aa6 0x15ea59cc4a5094e) (w 0x158a59dc0cf01a6 0x166259ec555056a 0x5d45744b3f8a02 0xfc01e8b1495d3)) (q (w 0x16742f04b1581aa 0xedc1dd83789683 0x2d165a081909687 0x2d1e17e82f70b21) (w 0x5325a4c0310835 0x1c408b4b4b806a 0x2d3e06c858a969b 0x16f606e80050b79))) (q (q (w 0x1d6a5a8c1f90a31 0xd3c413475b869e 0x2d56062858a96a7 0xede1e083b70a2d) (w 0x27ee2bd89fb0709 0xbec2be4b5786ce 0x108c1ba810e96b3 0x15ea5adc3f3081e)) (q (w 0x18525aec38506ce 0x2d7e166861583c2 0x2d8615b81a104ed 0x2d8e1a8836514dd) (w 0x19862b986610661 0x14a42a789f30521 0xc2c0cb81e893e7 0x1d241488293060e))))) (q (q (q (q (w 0xed41de851296cb 0xef42ab8384876b 0x1a9a5b3c5810afe 0xd2c5b1866b0aae) (w 0x19ae05883f3069e 0x27ee2bd89fb067d 0x15fa02bc08700ad 0x19025b4c5590536)) (q (w 0x28e25b5c46908b2 0xd9c5b14a39856a 0x9a43534b6d8696 0x6640cb828e84d3) (w 0x4ee03d813a8d4f 0x7a24a1c0d71285 0x1d2440741e98e92 0x192e3a4864a901f))) (q (q (w 0x2412344c7490d11 0x1d2416d49058e92 0xb5e3a482d685b7 0x263248fc749123d) (w 0x1d240e7498d8e92 0x26463a48990839f 0x244a285c7490a15 0x1d244dd49138e92)) (q (w 0xb663a482d89377 0x324c0c7491301 0x1d24359400d8e92 0x8063a482008d67) (w 0x4a432c74910c9 0x1d2400b40138e92 0x284e3a48a12802f 0x193a508c7491421)))) (q (q (q (w 0x1d244bd464f8e92 0x29c63a48a7092f7 0xb4a53fc74914fd 0x1d2431e42d38e92) (w 0x21363a4884c8c7b 0x2b2a0adc74902b5 0x1d2446e4acb8e92 0x1d263a489f691bb)) (q (w 0x27de55b809d01b5 0xa325b7c1830ded 0xbe42c84b7181ee 0xb2e2ca82ca96e7) (w 0x1c3224ac8550929 0x2134196459582fe 0xda25bbc80f16eb 0xcd25bcc00d002e))) (q (q (w 0xc1c4264b7b909a 0x1ae25bec3370662 0x2df416a89bb109a 0x2340ac815e8d73) (w 0x147c137415981ca 0xab415b859096ff 0x3641b384229703 0x6640ca827c9707)) (q (w 0x1b9406186ea970b 0x20426e46eb8e06 0x13760a6857500fe 0x1b4a381c17b0e19) (w 0x22825c3c17b0302 0x5ec3804b8982f6 0x2e3604480909717 0x1fc5c7c12903d1))))))))) (q (q (q (q (q (q (q (q (w 0x2e4616d814d0292 0x1dca5c9c0e71141 0xc440f44b958996 0x132c3de43118626) (w 0x2dd60948b74972f 0x13742ba83b30109 0x53414085350356 0xbb43e7827b1526)) (q (w 0xb8e12382e28767 0x27da26ecb6d083d 0x21fc39949f7818a 0x1b5a549c7350e02) (w 0x64446a4b9987d2 0x2e760bb89089737 0x2de20adc12702b5 0xadc0c74b798026))) (q (q (w 0xc1c0f4418f8052 0x2e7e1ab8a6e860f 0x2b8a355cb970d55 0x8640c84b9784ba) (w 0x96e12d89431743 0x2dda4a1cb750291 0x2e8e0a48b778252 0xcb41d8824d0109)) (q (w 0x2ddc4078ba3028a 0xec64148370810b 0x56a567c06b159d 0x91c407415b81be) (w 0x2a9e553833716ef 0x2bb2183c30b060d 0x3dc00c4aed86a2 0x2ec2bd4ba381e2)))) (q (q (q (w 0x2bb42074ba58156 0x2ea6280857c974f 0x2c3a0adc01502b5 0x19440f4433f867e) (w 0x26345ba46518622 0x2dd64ec831c961f 0xcc228ac5010a29 0x2e544c74bab9376)) (q (w 0x167430b8302972b 0x2ebe2298b6c975b 0x16025d8c1f30351 0xcfa588c8d51622) (w 0xd441a78aed0af6 0x2644120898c867f 0x21aa5bec18916fa 0x232438f4bb385ae))) (q (q (w 0x3c43c3471f832a 0x13343a94bb581ee 0x1c5405b86fc976f 0x2eee26687bc9773) (w 0x248428b4bbd8f92 0x2ed45cb87b8977f 0x2dc37b4b978d62 0x2edc3ab4bc18e1a)) (q (w 0x14f40518344976f 0x243c4b940a38336 0x7e4165419b921a 0x15942b0829b0442) (w 0x154422f87d11066 0x14f621f8a5283f3 0x2112487c095123d 0x21161f9894508c2))))) (q (q (q (q (w 0x251612e82030621 0x7040e482a50145 0x6c44a284fb051e 0x97415488c904f6) (w 0x28e5c28b970a86 0x28c14981970d11 0x28e5cb854304ba 0x2eda152c25d121d)) (q (w 0x5ec07540a38146 0xaa6414881481d7 0x238a487c0630dc1 0x2516160846b1662) (w 0x2e5e06f80e50f0d 0x2f0e38a846b0335 0x1594420813503f1 0x196c32c87ed0d9a))) (q (q (w 0x117c4c587d31496 0x4d62a883f3091a 0xb7c3e783c30109 0x32c09a87a4810b) (w 0x1bf20fcc0a30ece 0x1e9409a80d51712 0x28c3b3841d080e 0x251438a41f983f2)) (q (w 0x2120fcc3f303f2 0x1ddc1e1c72f02fe 0xfcc2a88bc303f2 0x25160bb8b0883f3) (w 0x1f22584c24d0dc1 0x6c45cb41f983f2 0xbb45c48bc38502 0xaa6154890c978b)))) (q (q (q (w 0x1e1a5e1cbc31141 0x5bc1544bc780d6 0x2f1438a82a988c2 0x2f161f9841d080e) (w 0x2f262468a8f0fa5 0x1bf406a8bcb8f92 0x1f1c3b387a5178a 0x2f360b986e0978b)) (q (w 0xf0e23083c30e29 0x101c52581631785 0x1f225e7c3f3083a 0xb845e78bd1891a) (w 0x2ee40b18084979f 0x1cbc1f9898b1496 0xf0c5e78bd1010b 0xf0e3e387a50eee))) (q (q (w 0x35437e81831785 0x2f143bb82e10786 0x1d9c20381f90f8e 0x1e1a0fcc0a3083a) (w 0x1a84567811700e2 0x4d609a87c88787 0x130c33b834909c5 0xbc41f4820b0952)) (q (w 0x26b4556825f0dc2 0x157c0d9828104fa 0x1c54160816f08be 0x32c06a86fd1712) (w 0x101c18b87a5026a 0x1ebc051841d0ece 0x4d43d2420b83f2 0xbc603489cc826b)))))) (q (q (q (q (q (w 0x138e1df836514e5 0x4d605181350ecd 0x35437e81830785 0x82c3bb81350196) (w 0x7e43d780a30ece 0x1ddc1708280826b 0xf0e27b81e88417 0x1ddc0b78bd11495)) (q (w 0x235c38a8461179e 0x1b824c5c1b307e6 0x70c52281db00d2 0x13dc3e781e90f0e) (w 0x1f8422886750aea 0x213437e87d3010a 0x98429a842d0e5e 0x2f440d982e104f2))) (q (q (w 0x1e944c58bcb0eee 0x2163e387af0ece 0x19dc26188291291 0xfa449184a909ca) (w 0x11844d68aad0dc2 0x6cc46b871502de 0x82c06587a507e6 0x1f1c04280d50dfa)) (q (w 0x7e43d781b3026a 0xcb2042c0a30ece 0x2cc42b241358316 0x194c28d8b248387) (w 0x66e273890d0336 0x13343dd41f988d6 0x155427983a88417 0x70c4bb82110aa6)))) (q (q (q (w 0x9e614082ab05ae 0x1afc25788f113c5 0x243432988850d1a 0x1da432a875f08be) (w 0xea625780a307e6 0x117c279c4cd0f41 0xa0415583f30386 0x117c09941c38aa2)) (q (w 0x216c155889e8267 0x4cc0bd8acf0032 0x70c0d8819d0aa2 0x2a6a0e1c0850752) (w 0x117c57982790c66 0xaac1f9834f0f52 0x9e655b8b850502 0x9e40ce85a30f51))) (q (q (w 0x7e438641c38386 0xfcc0cd41f9869e 0x7e413cc34f08be 0x21410581c307e6) (w 0x7e626787608387 0x133c3cf81330f65 0x28c04281c303f2 0xea616b828083f3)) (q (w 0x70c0fc84cf0f61 0xaa43b941c3810a 0x1e841f981f98e22 0xa0417088d7099a) (w 0x7e60fc87a08ed3 0x231a3d9c6250d49 0x13343b147698ed2 0x264c43b89a28f9f))))) (q (q (q (q (w 0x1ac2a5886690ef 0x9ec130864510ee 0x6c41f981f905da 0x160c43b41f9869e) (w 0xfcc1a781f905c2 0x70c3b481c3010a 0x20ac59441c3810a 0x70a3b4c90d03f3)) (q (w 0x1eaa0e1c085099a 0x20644654867899a 0x70c43348199652 0x70e04284cf010a) (w 0x1d8c3d081330f75 0x21405184cd0f7a 0x14564ec851491e3 0x117405d83670d25))) (q (q (w 0x267420783791536 0x197c4148637121a 0x12341f187d30cb6 0x1e8437c87bd01aa) (w 0x1f3c266834f07e6 0x70c04280a3156e 0x21443388f10abe 0xbc2042c085099e)) (q (w 0x2d1c35640a38492 0xbc62768ada8387 0x2eda356c7b30645 0x18c454d4085810a) (w 0x8742be47b3877e 0x1f3e1a7819a843b 0x18c11e89370221 0x23c611b832290cf)))) (q (q (q (w 0xdf65c1836706f9 0x442486c03d13b5 0x5c4433493793fe 0x181417e8b7490cf) (w 0x169c13b8b61034a 0x1e0c30f86c70cae 0x2c44fd4949881e 0x103c25a83b506ce)) (q (w 0x20d4345869f0846 0x1ad435d86bd0fc2 0xd3c44f8995034a 0xfcc273897708d2) (w 0x108c1da8b56906b 0x1f643f088850d36 0x2c406286870d1e 0x20d428d86af096a))) (q (q (w 0xfcc1a7897708d2 0x17408743b589ce 0x1932357c0d30d1f 0x9a6207887904d2) (w 0xeda41ac7ff04e1 0x1a8c2f588f30472 0x18c431c85a70fc2 0xf641b283790c76)) (q (w 0x94c38d8409070a 0x22145ad43b7810a 0x17ec30187e10b8e 0x133437c46318fbe) (w 0x227e18888dc90f3 0x18c605e80d50c61 0x186e07280df0c35 0x249a46ec45f0f9d))))))) (q (q (q (q (q (q (w 0x5dc49149778c66 0x211606188449247 0xd9c1be803d128d 0x2a6c3f187d286fb) (w 0x1c6c2c583ef15d6 0x1f8e22e80b1018a 0x94c47088731529 0x262e0bd8b4c90e7)) (q (w 0x522381c7031505 0x1144155894302aa 0xfcc1a7819b076a 0x1c0a0aac0cb010a) (w 0x642a8897f0a96 0x1e943d480e501be 0x152c3d2419b810a 0x245c0cd876f1532))) (q (q (w 0xefc42a8af08337 0x193423484590c22 0x246c20782c50cae 0xfcc273834f076a) (w 0x1e821dac551017a 0x55422cc79f0992 0x1c944bf870d0b2a 0x2143be85510f4a)) (q (w 0x55648b876f0f52 0x1dca2f6c2c70bd9 0xb8c44f4703899a 0xed422c42e3861a) (w 0x1bdc06a877d0f4a 0x1c342ca82e30ebe 0x1dbc37b87a90bda 0x66c0aa87a50e4a)))) (q (q (q (w 0x55648b808507e6 0x245c0aa880d0f8d 0xfcc3e788c682ab 0x143448d419b88be) (w 0x117c1f98551160e 0x5540cd858485c7 0x19dc17184a082ab 0x10343268829100e)) (q (w 0x5e20cdc45f07e6 0x19dc37884a700be 0x103c32988290c6e 0x2d8c2ec871b0af6) (w 0x118422e845307de 0xd941f18ab707e6 0x16140aa820a85c7 0x66e246819a82ab))) (q (q (w 0x2384230816911dd 0x1d9c09987c8876b 0x2e2438a445981ce 0x101c22c83e3105a) (w 0x116637e8085083a 0x165647188091589 0x1f1c3bb84590f49 0x18c11e894a88b3)) (q (w 0x16843d245d982e2 0x2143bb84590b43 0x2df438a44598f8e 0x1544099897f0ece) (w 0x12822f6c6fd0e5e 0x1f223b7c40d1056 0x1f1c22c87a50bda 0x1f220aac08502aa))))) (q (q (q (q (w 0x55405e87a50336 0x51a0aac7c7010a 0x82c0aa41478256 0x2374279815488b3) (w 0x178c57545ed87e6 0x17b446381548efb 0xd9c293415588b2 0x17b654d8459924e)) (q (w 0x1bc2404ca83172d 0x2024450480d9262 0x1ddc20e84070306 0x201c2f08b109013) (w 0x17ec1ce87e51057 0x94c43a827306a2 0xc5c2c4482d85f6 0x23be01e837e918f))) (q (q (w 0x101c21e88c71011 0xc8a21ec41d0dfa 0x452404c177047a 0x2c444ed86cb0d3e) (w 0xe742f082fb11be 0x251c31b88ee918f 0x23be5c183670cbe 0xc6422e8453076d)) (q (w 0x19d414484a70942 0x23bc33187e10c22 0xf8c12983f30fa6 0x129a1dbc0850162) (w 0x19d414482710632 0x198c3f086110b4e 0x6a218cc2530fa6 0x23be1388273056e)))) (q (q (q (w 0x22144798baf0819 0x23bc2fd86030fc2 0x2e7a477c3990bb6 0x1a7c28c491786aa) (w 0x250e04481e89263 0x102c4a8845d16cd 0x184441486590d9e 0x251e1f986090c1e)) (q (w 0x2022339c6730fa5 0x25461f481771046 0x694308839d1055 0x103c43a86570c9a) (w 0x35c06c82fb07e6 0x9a44a4482b9792 0x95c48b85230a3e 0x9c40c7892c84d3))) (q (q (w 0x2f443d2418f817a 0x148e11c83248a3f 0x21345878749129d 0x5fc1968881048e) (w 0x5d42e84749861a 0x9342c64881817a 0x16360b181730dc2 0x7cc16683010c29)) (q (w 0x18c43fe884f16d2 0x1b34472858d0ece 0x1f8432c85a70cea 0x209417387d30cc6) (w 0x1c542af88810eee 0x2392166c3f3076a 0x25822c6c8290cee 0xdd459d841f07b6)))))) (q (q (q (q (q (w 0x1f8426e43758046 0xfcc1ba81130b7e 0x163420780cf0f0a 0xfcc05e817514ce) (w 0x1d2226ec2cd06eb 0x1d9c26e877705ce 0x1c5416680cb01aa 0x10f428f87a5076a)) (q (w 0x1cbc0aa808507e6 0x10742038b92859b 0x21140bd8714876b 0x2b543b383b50f92) (w 0x1f243e986630c22 0xfc1bc43b5810a 0x2a9a21ec7e30702 0x238438a818905ce))) (q (q (w 0xfcc3e9865b1052 0x2141da87770e5e 0x147c37e82cd02aa 0x101c45043b58f4a) (w 0x22d446344dd883a 0xfbc1ed84ff144a 0x15ec17d808508a6 0x1c540bd84dc8b1b)) (q (w 0x32c04287c9108a 0x185617a8b7289bb 0xb9416a880f16f5 0x1ddc318c183154e) (w 0x5543d283b509ba 0xed637e82cd0e5e 0x220226ecadf0d49 0xed43d28bd106ea)))) (q (q (q (w 0x7cc5af4375810a 0x128a412c29b0e93 0x1184414867707ca 0x5fc370871511c2) (w 0x1ae40b183f3030a 0x2122251cbd10e5e 0xcca35cc46102d2 0x58c0b982f31612)) (q (w 0xb9c5e88a6d0ce6 0x94c06a86b90e2a 0x1ddc3d284a30ece 0xb341da80bd06ea) (w 0xb360aa808507e6 0x12345dd43b589e6 0x1b7a251c2cd076a 0x13ce0738aad099a))) (q (q (w 0xf8c59484090879 0x197c3f086370cea 0x2adc25183b50fa6 0x19d45ce443d810a) (w 0x11420f87e109e6 0x1b5a424c3f313ee 0x2e740658849155a 0x11420f87e10cea)) (q (w 0x21e4424c3f313ee 0x21425183b5059a 0xb342c18703087a 0x13cc43c488182aa) (w 0x1954264876289e7 0xed41668b9d09e6 0x20a420787e10cea 0xfcc25187d30cb6))))) (q (q (q (q (w 0x196c4148b951102 0xb342c183f30fa6 0x13ce44084a302aa 0x22bc5338b6d1165) (w 0x191402c81770136 0x2ab407581170dbe 0x133425183b507e6 0xf8c166898b02f6)) (q (w 0xb341da84cd0e22 0x3ae04283b5108a 0x21e232ac1270295 0x3ae55b82cd01d6) (w 0x26c533804515d9 0x5dc27188af1166 0x2b3c36b80590c56 0x128c1f98aad022e))) (q (q (w 0x1c140bd83e31316 0xed40658085108a 0x220455b80eb0dda 0x160c38184f30196) (w 0xb32075c155059a 0x1dca075c0eb1776 0x2b5421e898f0992 0x198c32d86111052)) (q (w 0xb342c183f30fa6 0x21407584a302aa 0x182419f8946887b 0xfcc1f184e3118e) (w 0x16ac032871b04a6 0x36455b80d70732 0xed42518951087a 0x21406280eb05f6)))) (q (q (q (w 0x203415b8a1c867f 0x20b4129882b15a6 0xcfc25180d7076a 0x2adc075843d01b2) (w 0x1822279c3f3010a 0xd44463858d0b3e 0xfcc1f184f30b1b 0x36455b84a3076a)) (q (w 0x214075843d01ae 0x19ac33a433f867e 0xfbc594881904d6 0xfa408b805909c6) (w 0x2ab438386d902f6 0xed41f980c30e36 0x32c0428253156e 0x10f419f86ef01b2))) (q (q (w 0xb340aa858301d6 0x23cc1718b2884d7 0x193441487e10cee 0xb8c264898e85c7) (w 0xcfc13583f30ee6 0x21421e80d901ae 0xed40aa82cd0b06 0x204a135c0eb0946)) (q (w 0x128c3e983b70fc6 0xed42af8817156e 0x5541f9808501d6 0x22ba171c26b059a) (w 0x45c371805902ee 0x128c17180cb155a 0x1c6437f83e302f6 0x214075881710e6)))))))) (q (q (q (q (q (q (q (w 0x157c166826b07e6 0x1aaa171c3b502aa 0x3641be433f84d6 0x3ac129833f05c6) (w 0x1282171c3f3010a 0x19dc2bd8a9b07de 0x194c41480210c6e 0xfcc2078875101a)) (q (w 0xf8c18c80d701b2 0xd441a788ee867f 0xc6406c80d7067e 0x9ac40b83e305c6) (w 0xfcc55b80eb04a6 0xb340aa855f010a 0x2e9a075c4a3076a 0x19d441483bf156e))) (q (q (w 0x299c1f184a70cee 0x174406780d307e6 0x3ac05e826b82ea 0x2eec04283b50946) (w 0x160c38140eb859a 0x3ae16680eb02aa 0x11620aac48d0769 0x196c32f88290c6e)) (q (w 0x1f4a171c34f07e6 0xd3c3d982e31092 0x2f455b84cf0f56 0xb342668155010a) (w 0x1b7a18cc3b507c6 0x2f244a880cb155a 0xed40aa831905f6 0x2f443c82cd099a)))) (q (q (q (w 0x70a0aac2cd010a 0x114c44f85f703d6 0x1f4c59480cb08ba 0x193441482e30cee) (w 0x1eac1a7840f0f66 0x13343948763099e 0x5541668085156e 0xfcc1da83e3091a)) (q (w 0x36406b858c8387 0x12341f18bc9067e 0x2140aa83f3076a 0xb345dd81c3156e) (w 0x144c49084a682ab 0xc6621f88588387 0x1dcc19fc7290c61 0x133437c80eb099a))) (q (q (w 0xcc4267898e86fb 0x169c41487df0556 0x58c331865b05e6 0xfcc2e884210ce6) (w 0xed606a8253017a 0x5fc4828b770661 0x123438882e70e62 0xfcc06a83b50d72)) (q (w 0x1d8c2668773017a 0x10740808319099a 0xdf43d08319880e 0x21607584cd010a) (w 0x1e7a075c2270401 0x132438742278992 0x19dc594437d8e22 0x149c38d882907de))))) (q (q (q (q (w 0x1ecc17188cb06ce 0x1d0c1a783f307c6 0x2adc1dac7450992 0xede0428741010a) (w 0x11840b18a630cc1 0xf8c59484a708a2 0x193441488070cee 0x12341f9834f081e)) (q (w 0xfcc0fc840c887b 0x1b2c272893083f3 0x7e422886610aee 0x22640c4823507c6) (w 0xdf6246837d05ce 0x10f41be846103f1 0x21437483b70e82 0x1d3a1bec0850e6e))) (q (q (w 0x1cca1bec37d010a 0xfcc3b443b785c2 0x11661a78876887b 0x128e1f987330e86) (w 0xa0413d84bd10a5 0xedc25184c90ea6 0x21439b837d010a 0x14f21bec08512b6)) (q (w 0xdf4080841d080e 0x6440d08b4086fb 0xcd416a8864876f 0xb5618681850d66) (w 0x1d12251c6a71755 0x1cdc1be853f010a 0x1b3426d4085810a 0x1f1424687d30cb2)))) (q (q (q (w 0xc643a3437d810a 0x7643a343198df6 0x1c4c0c48899022e 0x13243da41d98186) (w 0x12f453a87ac897b 0x136426a83f303b2 0x1dd42c183190b06 0x7661be80cb010a)) (q (w 0xfcc25e84590f59 0x160c0ec875505c2 0x2143d180850eea 0x76628085f2810b) (w 0xb3604282cd0e95 0xb3218cc6770941 0x1f7a042c0850f7e 0x176c166c84f1762))) (q (q (w 0x116618686a686fb 0x250225ec4611265 0xc4432544d99086 0xf0e2ae83c289c7) (w 0xf8c1f9834f0bd9 0x19e445686771052 0x15cc1e1857689e7 0x153c41d43c385b6)) (q (w 0xf641df896c8a4f 0x64c032453d86ca 0x195c2d782690b4e 0x2e741f787d30076) (w 0x14f4171880d081e 0x12341f9834f09e6 0x7e60fc845307c6 0x2e02134c48d04d5)))))) (q (q (q (q (q (w 0x13243a2426b846e 0x9a40fc874305c7 0x1d3c04287390e8e 0x1d3c3a083b50e82) (w 0x7e639987470e72 0x23da134c1771079 0x250413843b589b2 0x187430f880710de)) (q (w 0x2c84138431d863a 0x14ba207c25305f6 0x10d455e44d9867a 0x36e55b80da89e7) (w 0x562297cb850d11 0x60c5534159801e 0xbc626a82f08a7b 0x27ca2c6c4d51659))) (q (q (w 0xc12d459f8a6a 0x87e4ee821e84b7 0x28d22d7c2ed10b5 0x10642608a8b000e) (w 0x9ec29a85750a76 0x1306176828108fa 0x28a13fca9d04fd 0xe340ac40a382fa)) (q (w 0x12f60b784bc82b3 0x146c2ab858d14e9 0x201c2c0857f0a02 0xd942ac83710c9a) (w 0x1f84403841f0afe 0x17461f983710c9a 0x1d0424684bd1525 0x12f6133808507e6)))) (q (q (q (w 0x123426485d10e85 0x12f417d87390e82 0x7e43a78745010a 0x174626687b4897b) (w 0x12f4042815582aa 0x14a429a8296897b 0xc444d786508a53 0x1efc1ba874a8bdb)) (q (w 0x12f625e8375810a 0xc7a315c1670219 0x2dc38043b5876a 0x1184525463190fe) (w 0x18c437f86e5091a 0x1b92318c87f07e6 0x18c4328c16f02ea 0x1d3a318c0cb1782))) (q (q (w 0x21439a80d51792 0x18c429746618dd2 0x1984042854310fe 0x12f625e81f90e82) (w 0x150c0fc80e70a5d 0xbb40194631897a 0x254422887010daa 0xbec21e82a91716)) (q (w 0x12341f987350e86 0x1d043a782e3010a 0x1d2c25e81f90c62 0xfa44b588088067) (w 0x140442341f982ee 0x2140aa803285c7 0x21611b85968067 0xcc1ba41558472))))) (q (q (q (q (w 0x14ac29c82908067 0x10f617d873486eb 0x36a25ec0cb15c5 0x15ca06dc421008a) (w 0x1fe4086452b8a62 0x9ca318c0cb0a63 0x198612b80cf13e2 0xb8e5a382e30b21)) (q (w 0x14c61fd80cf0a61 0xb8e15682b705c5 0x2d8413b81a50c09 0xb8e13582e28c0b) (w 0x163c1718b47063d 0x44c5b080d300c2 0x18942e485a7021a 0x259c29884a70d02))) (q (q (w 0x1ce40ba841d0e9e 0x1ccc3a183e30e8e 0x156c341466b8e82 0x19ae33586e88ab7) (w 0x19ce239847916f1 0x19ac353c4c90e95 0x1aae5df84a68cd7 0x43235cc40110d1)) (q (w 0x1b6625386d7852a 0x18c16ac2d50da9 0x10744b3871d143e 0x1b940b982d48dcb) (w 0x1cdc2c1874107c6 0x1ba4335871d0e6a 0xccc122820085ab 0xb5616a874a8cd7)))) (q (q (q (w 0xa4a372c48d0b3d 0x129a0cbc199032e 0x94414b41998772 0x1bbe1de8b1c8773) (w 0x9ae18f826b0645 0x65c2714703968e 0xf2404b44e38a8e 0xcda383c08b02be)) (q (w 0x1e42075c33101d6 0xee2387c033099a 0xae4475827105e6 0x13343bb871517a2) (w 0x1f221dcc1c90a8e 0x1294389c48d099a 0x32c1dc471b8d02 0xee623e893f08a2))) (q (q (w 0xee408685c90e35 0xee6228847d127e 0x266225ec5350979 0x4342df87e1100e) (w 0x13343bb87c902ea 0x14ac2b98713097a 0x12f62c481c90a8e 0xc12295caf70f91)) (q (w 0x12f20f0c23703c2 0xb5438783b9099a 0xbcc1da87c8860b 0x9442928631052e) (w 0x7242a38bd104e2 0xaac266877702ea 0x239214bc2d5060a 0x13343bb817517a2))))))) (q (q (q (q (q (q (w 0xb5414b86030cfa 0xc1626687a4852f 0x1b6214bc2d5052e 0x1d5a1dac3e3091a) (w 0xb5414b83b9899a 0x1c0c1718522852f 0x1a0403086250b1e 0x5d41f184a7143e)) (q (w 0x1a0424688e485c7 0x2adc06982e2897b 0x12340ba85310eca 0x172425e42e38ed6) (w 0x1dac17183b4897b 0x1d443af875902ea 0xd6c20c4297852e 0xed61ef851285c7))) (q (q (w 0x105c01889ef03b5 0x14ec131884d0882 0x26fc14780f1176a 0x7242a384ab061a) (w 0xf7e3c8841d0e5e 0x1d9a255c033099a 0xb5414b84ab099a 0x12ae11c8b46852f)) (q (w 0x148e15782bd0b21 0x12ae18f84ab0649 0x8bc1c284e90769 0xacc1618590876b) (w 0x64c1a9886089d3 0x19c43204531834a 0x18c621085a507f2 0x1c0c25581dd1701)))) (q (q (q (w 0x289a36cc58f03bb 0x13f417984c70a72 0x109441c87d706c6 0x151c3f088070842) (w 0x13f44cb841e8e07 0x1bf2387c5810fae 0xa5e16a8297099a 0xc1216ac3fb13b5)) (q (w 0xb52182c0d51512 0x2bd422484210602 0xb5606a8ab70fc2 0xc14389c4cd0eed) (w 0x1f9456a8712860b 0xa5c06a83050b7e 0x35454487a8860b 0xd9c1cd837a8e27))) (q (q (w 0x178c1ee81910952 0x121c24585990be6 0x9dc0f6832486f7 0xdec2d241ed856e) (w 0x178c0c88001162a 0x1f1406a8ab70b32 0x354145817503da 0x2bc417c82f504a6)) (q (w 0x188c34080018f52 0x21bc3f287e10c6e 0x16fc2e285c70b92 0xa5c18287130b82) (w 0x15fa17ac3050ef6 0x572182c6110d9e 0xf2c1e48233171e 0x24404b808107d6))))) (q (q (q (q (w 0x72c0518087101e 0x24d44ae824d0f0e 0x1c5437082e708fa 0x1640b1816902e6) (w 0x1cbc06a810f021a 0x28e3d280330f22 0x11c3d7819305a9 0x1f842248b130996)) (q (w 0x28c2e085bf10de 0x94c06a87a5091a 0xa5c17a84cd0f92 0x21bc00040a38772) (w 0x171431b87e10b82 0x172434085c70c46 0x2a242df87e515aa 0x28c14b874101aa))) (q (q (w 0x1d2a000c0a30e6e 0xc1457842f58146 0x15cc335854f05e6 0x1b5438082e708fa) (w 0x434031816302d2 0x1cf438e80d5021e 0xb52182c48d0066 0x132402387430a62)) (q (w 0x1f643f084491626 0xc142e085bf10de 0xc162c180d5091a 0x1d3a1bdc29511f1) (w 0xa5c0518741060a 0x28c39982f50002 0xadc11c840e8003 0xa5e00086fc8147)))) (q (q (q (w 0xa5c17ac4cd0dd1 0x1a1440040018002 0xa5e23e88690836 0xd02182c41d0882) (w 0xd641c98013002e 0xd1420c434186ba 0x4c0068a11002e 0x132c18243598726)) (q (w 0xe4e0ba8952860b 0x405a83050e29 0xee60be8adc860b 0x1d2a207c4410829) (w 0xc160198791060a 0x2e406981030db1 0xd345ae454f8152 0x107a2d2c38106fe))) (q (q (w 0x18c2335c33b067a 0x187430f87e10fb2 0x1741b387dc8d0b 0xc162c483048e27) (w 0x1d9c3a5803307bd 0x148a182c757060a 0xed61da84ab0a02 0x1e921efc0d30e25)) (q (w 0x184432c86cf15f2 0x3543bb8ad50c1e 0x1c4e06a8af88957 0x12ae18284ab0ead) (w 0x112416a80471625 0xb5624680d50fc2 0x1ff430886cf0a55 0x14ae24680d515e2)))))) (q (q (q (q (q (w 0x1e1c08889351799 0xe64ed8039007a 0xe432e83f1081d 0x14ac180817f12ba) (w 0x35420e82d50b7e 0x1e942468253156e 0xcc3c8847d05ce 0x2d418284ab0e2a)) (q (w 0x1d5c00080a90172 0x1a141b386d88073 0x103e2668038860b 0x5d418244ab8e82) (w 0xcec24687370e86 0xef426d80a90172 0x123421288071072 0x153a182c4c90fc2))) (q (q (w 0x123439c8737105e 0x123440384db0206 0xe4c39b4305860a 0xe40008305091a) (w 0x802182c4ab081e 0x7344dd832f149e 0x160c29f84590e06 0x1f8421087d705e6)) (q (w 0x1d0439a8807091a 0x14ec1728b648677 0xd2452784190ae6 0x160c29f86e5115e) (w 0x40c1f18735091a 0x201c19d80cb020a 0x3aa081c0b50e82 0x160c29f845914c6)))) (q (q (q (w 0x1cd433a8b2908a2 0x12341f184a702c6 0x2d43a081030cea 0x103c0008039060a) (w 0x40e20780330e7a 0x223a182c4cd0e81 0xbec56a8a8f116a 0x35439b833b891a)) (q (w 0x132456e4393899a 0xb5433a84a702c6 0xf8c380847d05ce 0x133424680b9016a) (w 0xe425583930b06 0x1cf2000c1030002 0x401c8103899a 0x133439940018066))) (q (q (w 0x1f24000c0010072 0xe4e266874e8073 0x1bf4000c0010072 0xef61fc84208073) (w 0x16d4064440f8922 0x2c5a064cab70732 0x5f45c8445987f6 0x129c4cf89e48957)) (q (w 0x6842cc44db8546 0x417a80388a57 0x153e11e86d48073 0x257a2dac071178d) (w 0x94c06a8169016a 0x21bc3f088348d0b 0x2d408685c10b7e 0x55c225815e8db3))))) (q (q (q (q (w 0x294a225c0890e0e 0x150c4c446e58876 0x1cc6497837e8e37 0xa0429a82070ae1) (w 0xb844d0847904f6 0x96612c866c840f 0x1be2336c43b10b1 0x12a23a8c71102d2)) (q (w 0x26fa3a9c3dd08ca 0x8e430a475581ce 0x11c23abc325063e 0x14cc54f45f58bea) (w 0x1f840cc453388fa 0x2fc2984199900e 0x148c17c88f08a63 0x1d962fb87598eae))) (q (q (w 0x18c23b4c0e71559 0x1da4369477b86ca 0x35c5a747058e0a 0x135426b85128ed3) (w 0x1f4e29187568f67 0x2a1a3b2c7530ec9 0x203c19647dd81aa 0x1f8e01c86f88fbf)) (q (w 0x2332291c58f0a45 0x27243e947f987f6 0x1092400c1670c56 0x25542c7477b8ef6) (w 0x274064480d9392 0xbec15c88ea813b 0x259c3a7870102de 0x1074228847d0e82)))) (q (q (q (w 0x1d2c1d586e89027 0x172448386888757 0x20fa344c4a70d02 0x1894403831f0a4e) (w 0x149e17d86810cea 0x1b4a25ec4bd0221 0xa5a40bc16f02ee 0xa5e13f80390876)) (q (w 0x5bc4098527094d 0x1ccc380873507c6 0x1d2c14b80390cda 0x149e3a7848d0e8a) (w 0x1842c7857b0769 0x1c4c39a868900ba 0x201c1df869f0ff2 0x19d433d86250fc2))) (q (q (w 0xf8c0ba84a70d02 0x1ce438e83ab0e02 0x123429f87470e86 0x289a14bc745052e) (w 0xa5c29343ab85e6 0xa5e3a0874b0e9e 0x14ec20b8aaf1389 0x10ec140827b076b)) (q (w 0x14ec52c827c8a4f 0xbac2b684150836 0x73a293c43b0a4e 0x97427d828f039a) (w 0x1d3a0e6c0390a7e 0xbcc0e681cf887a 0x35425e41cd8e8a 0x10f6328874f0e6a)))))))))) (q (q (q (q (q (w 0x259c39a82d51041 0x10f403083e30e9e 0xb56328841d0dd2 0xc7c3fc82370a45) (w 0x19d431287e10646 0x129c02e80610d02 0x1ba44b383e30d12 0x1d1c39c871d0e02)) (q (w 0x73416a8651083a 0x1d1429f80390982 0x32c0c0811a839b 0xc9429886310a9e) (w 0x169c3ec87e1077e 0x1a0433b86750c4a 0x10ec0b782b9094e 0x10744b38747156e))) (q (q (w 0xb563a783e30e86 0x10f60908a5b1491 0x11f435c841b1716 0x10ec39982d50e02) (w 0xa5c3a081cd0a4e 0x256c3a541cd8e96 0x81c39b4297839a 0x1d1414b81cd0072)) (q (w 0x81c3728736840f 0x7343a2874b0a7e 0x1e402f802a839b 0xae0d28353017e) (w 0x17e2ac82ff0afd 0x1eca03cc34f1441 0x17443a3420787c6 0xd3c4fa42978f7e)))) (q (q (q (w 0x12f605e810c85ab 0x32227dc4e70fe5 0x162c3208b6b08b6 0xe8403d445b956e) (w 0xe86233864680f7 0x11ac138881f0acd 0x261a291c2c70186 0x1a72293c0c31522)) (q (w 0xb942bb45318452 0x1cf4019873e85cb 0x159e019879a8ab3 0x174624784ff0b01) (w 0x2ec08980230821 0x19dc41486810b92 0x194616386848c63 0x4321b9c42706e5))) (q (q (w 0x12da213c111003e 0x27842cc41a38346 0xec2f844b793be 0x19b651d810d0226) (w 0xe12223c30d088d 0x8c26c468988aa 0x44c208840d0076 0xd14214469d821a)) (q (w 0x1a5427a43438686 0x280c30e43458b2e 0x15542a982f089eb 0x1a56081878e85e3) (w 0x1342372c98d0661 0x1c4e0ed884d085a 0xda238ec02513b5 0x1cbc39487b3899a))))) (q (q (q (q (w 0x2e008800b002a 0x16f2008caaf06c1 0x5612980b1018a 0x29522dec0b116a9) (w 0x28545a346ad8d5a 0x204e1b284248e53 0x206622f80790631 0x8fe2ce85f9047d)) (q (w 0x1f522cec3e31031 0x64a2fcc34b09da 0x69443787d912fa 0x17b607d85ec8fab) (w 0x1d5e3ab82bf0c29 0x191240cc2531565 0x96240fc369099a 0x109c4c2828900ba))) (q (q (w 0x9662e1860b0222 0x17e2213c81f0f0d 0x2ec2c7446988d2 0x189c0df40bb8156) (w 0x182e21a84168bf3 0x2dfa313c0891319 0x207e4ba82c50342 0x20861f1807912ed)) (q (w 0x108a28ac5150be5 0x2a41ce44238a3a 0x2abc25f84169057 0x149a25fc281082f) (w 0x1df422c4527858e 0x15ac13d477d84b6 0x2d4c205456b8a6a 0x1c9a416c8290fb2)))) (q (q (q (w 0x1d3a008c43b0022 0x20343e947279776 0x118c25447d3819a 0x1d3a41ac3dd105f) (w 0xdc20d483b977a 0x2641e68090907b 0x2632422c18b079b 0xaec47a4849848a)) (q (w 0x122c1eb8962909f 0x182e1fe860a90a7 0x21865b2826303d1 0x11ec23a88450019) (w 0x11ec23a800c90e7 0x2d4163827688f7 0x56e0bd815a90eb 0x23da43bc43b0235))) (q (w 0x21e61298167016a 0x116c42083c10af9 0x940568043100e 0x23dc558846d0c3a) (w 0x226c453831f109e 0xbec43c855104a6 0xad8582 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9335092931777203462169),(2,1805979735667294212),(5,163),(6,119860593524869),(8,9187505486534479650948),(9,119860593524871),(10,51509329334361160360861263421866418182),(11,119860593524883),(12,80273342496864),(21,15385039450175134900229),(22,7674638256168252850309),(25,16979255381),(28,1139537711398584407),(40,126457663250575),(41,959372835650085017),(43,7305658333200229924999),(47,1720444882952609847),(60,1878069770869022805),(61,9887945740058032709636),(66,15089914069592935112748),(73,7674552683927042113669),(74,9076667379610442653865),(78,25388475337674377253666820),(80,12544200348019135275027),(81,4685765758938132094996),(82,118209647976595),(86,314474552821352054828417941533),(93,14942245541958624911366),(99,462799306899207946952516221462738133770261),(100,25388475337673277540712452),(109,6936816843473419098913175859511300),(110,767606847874518221259964350482),(117,77380587498735597725696160),(126,968374537145360519),(129,136904701542484),(133,84626762872026988114264072),(138,202315508604967),(150,9224227824150620029075),(153,4686035998007800537143),(154,7121298999746992775313),(157,386605299501656585157741767432309592686596),(163,990912325283455116),(170,1842030526073356337),(172,8191286701821307068551),(173,999920074092650643),(178,10330307299411780313096),(199,419244493120719170420776521546877722836998),(200,161631296610310),(201,11363649242107861958661),(203,135252212474006),(204,1022644862607760090003017424928),(205,4686035998007800537108),(209,13134568224772871004165),(211,1315079681447600132),(212,1315106069726666756),(218,99517413433477),(220,1026920232789540996),(221,1026919682631049348),(223,1468220762757849094),(225,4058770138308480204832),(230,1139536064345866327),(231,100066832949311),(232,1035927981531652230),(236,2576140874392338483305826174320684),(238,122113314269300151913193504),(240,311992928832496105195936555052),(243,114861087508179586625536036),(244,102266259734690),(246,96725429056282854917668884),(252,436899745752399889),(256,77380587498732848208527522),(257,12148162733),(258,16040902862),(259,24696938593),(260,4685968444013859553328),(261,138555176591484),(262,15906668685),(269,1396146124410445839),(270,14093884496541143916583),(271,7220787912409933663549492291813412),(273,129359121261711106125381646),(274,6457112614906776092808),(275,136904700624992),(277,999899734335553686),(278,1117018063256215687),(279,1720444884026613847),(287,32038895664264827462058000),(293,7121298999746791473297),(300,69952773377026010453851045877095014422),(301,1396277518533058579),(308,29319919473864323226796049),(309,122113314174702019548717088),(316,563005485268787285),(319,1153060607123431581),(322,1153060606586691772),(326,104465886920854),(330,2892057),(331,107),(336,155039394127890),(337,1585320401457225760),(338,74356059200793093166407842),(339,14020097521897922011165),(340,3726679198787932004381),(357,262462633392378466706752110620),(358,762659319474357768217977626628),(359,307041168527758110209454997532),(361,1153027618351849617),(362,195720251220053),(363,851279847053607069),(364,1139514621721690274),(365,1139514621251829917),(369,990909030104408197),(370,9445872506202152771757),(372,563000535318634528),(376,4612240021110173220910),(378,136904701050904),(386,16711999584),(387,869299743725289634),(392,105015642783906),(394,67102467358087024095707278),(396,1873550777609060432),(398,314465182133603519358027825172),(400,11806208975238779371537),(413,38386973832963681350492182),(415,9445872502901805752473),(416,1031444175731146949),(417,609133602681357510002217107588),(418,307042076882518952194490089516),(419,1121518367436087446),(428,8412706209390640349388),(431,116561924366468),(432,125358017388676),(436,92368775725188),(440,1531279404348096532),(441,1035947224662728838),(442,124807321936022),(445,154487894016032),(446,960734561463297070718536327172),(450,15053020595190753755202),(452,1720444882952806479),(455,7464233776522707283905759834374210),(456,38385793119740276307787798),(457,16711999614),(460,1751936540138848260),(462,1769950938648330244),(464,4612140935320093065245),(468,815247201072857245),(469,1040432131183263807),(471,130307430523052),(472,1878056575655624724),(473,9335043392732199649437),(474,1026939476591927461),(475,262473815845506916287219277830),(476,77380587534779238151594129),(478,1540282755714834454),(479,227057674674255),(481,77380587539282836839481501),(482,128452427041132916653998094),(486,7637744768020833730696),(487,9076770979996205965462),(493,15053020599039849799746),(495,423386195876323335),(496,1585320400853245984),(499,1657393389127606289),(502,1712272),(503,123314344747336099095494722),(513,1108005919353659542),(519,1540300897656692758),(523,118761551708325),(529,1540298698364862486),(531,9798992004),(533,69823657410009289765077124),(534,1031430430090764457),(536,4686036004055449993264),(542,7969880741338833690770),(546,1711436585126060123),(547,968380035039117462),(548,15237433991081509568534),(549,529895767284616584394173456520),(550,1139548704904274066),(551,9224371956933029675165),(556,1540282755446136851),(564,1711554783766814797),(567,2150173130585465956269840052797468),(571,1139547059999326365),(573,995412629462950021),(586,17614218290707897049534109230584750124),(587,1107986124788383891),(593,633901773748872709502720655520),(597,9335043388883439165585),(598,16040706222),(603,8032775134194596109512938606673952),(604,107605171299158485925003268),(606,10330559516384881221654),(607,972894631594786997),(608,139102516584605),(620,32039670540121858879045636),(621,8032705751221024315005588545470493),(622,1661864000654540832),(623,9298280544711055245465),(624,38386973832963681350451225),(625,127005875339414),(628,14905446626656480772125),(632,954848886466486293),(633,9187514498681872752846),(634,1445725307562344510),(637,38388006913699798672121888),(643,16040902830),(644,118211795779737),(645,105015844151461),(648,12987007780782785044512),(650,4259943249667425795935813604264818132923138092),(655,16643776599),(657,37783433354946639397535773),(659,4612068869479248314397),(660,1130507972356915350),(661,119687567306487366479626277),(663,135252212621462),(664,1153027619224346784),(665,76473782489599975722582173),(670,9445602263832808669337),(679,92368640942129),(684,139102583947432),(685,9445872501804106473676),(691,139104865665109),(693,141304224768181),(701,1842008532686258180),(709,1787965337157812228),(710,32946955232168386186657838),(711,1823994134176776196),(712,1819512527466643500),(713,30528956027997586645581844),(714,314474552489432276284576596023),(715,1842030525603495980),(716,1783483730447679532),(717,15385071001765033975876),(718,563005485268844629),(719,14094442976435948740702),(720,9150148057246965604377),(721,563005485268770852),(722,446468079719961639672241948649216935002116),(723,3547445),(724,4686035998007800537158),(727,139100368904339),(729,3318029),(730,1116985626589282441),(731,30528992813381748808515604),(732,3186967),(733,2629943),(734,14647097636781151133702),(737,3449113),(739,3514649),(740,3547417),(741,3219739),(744,1720444883154100286),(745,3514653),(746,3547421),(748,292766962805800977),(750,3252517),(753,3252519),(755,3350823),(756,128452426897000134244352014),(757,6247229765882061438279230744051718),(758,549710363957796167558135783569),(759,14499618272979467206722),(760,6896281739058667973788143892611076),(761,262470492037476332793191841836),(762,2515281262251981731506388558430236),(763,14942340130748496445506),(764,1751947539282190342),(766,2531609),(767,1585320401322582033),(770,51177428023221085793878941840464576518),(771,1860016886029533206),(773,136903627808964),(776,3547447),(777,208915598762076),(778,14905446628856175190060),(780,436899746087698440),(781,84122774044798),(786,3547457),(787,7121294481852439077007),(788,3252551),(789,10330469431197724491796),(790,3318087),(792,13023815693936053395461),(794,3023177),(795,3481929),(796,3514697),(798,77378373745327714468077713),(799,124826092304153396034289690),(800,14610298737421724516418),(801,1396149423549374502),(802,126453636186244),(803,4612140935322240778272),(804,684627416702812184),(805,1040435979809554582),(807,815249400767201437),(808,37782510923150869070585881),(810,8117414157133615882380),(812,3514711),(814,28412966863738020437475350),(816,26296092093637178211598355),(818,1031448572636463213),(819,136354073264332),(820,1116993323170717828),(821,188022797295683),(822,56497869158021764166160151371535556628),(824,195719848419405),(825,1139532216055480488),(830,3514721),(831,115759333124481663594061846),(833,9445872513899271258316),(834,29319661129369800717606937),(836,1010196854899879905402200621122),(837,3449189),(838,3481957),(839,1261021641035644935),(840,2924853),(841,168797668150216573936684183442075429158916),(842,16711843924),(843,12148048019),(846,56497869158019043824780075127055523860),(847,3481969),(848,125906229469331),(851,15504023720),(852,14647012062339038109700),(853,4058720597062371901472),(854,4058720581118245339168),(855,1261055726097432583),(856,100617462030469),(857,77378373745326065200660625),(859,209463475404832),(860,1139529467276009619),(865,15237582613719651172374),(866,56826646987983072070380302455355416580),(875,1589788262325731348),(876,232759023736076107085114449942),(882,77378373754328316653076637),(883,12544240884268098887705),(885,810733705034899477),(887,2251609936497299083896645445173292),(888,180326417072136),(890,119311306506264),(897,1022608294668062850242652594198),(898,6235702142571961876496),(899,62568921720526574835605640),(903,63477573991950504935607605853692813374),(905,5030607092461034819025519951233160),(909,16712130614),(910,19948973299756890503397382),(911,12282257460),(912,3579051200253008257049),(913,27808430103891370167156756),(915,2039934),(916,2576128492272046993798201755557932),(917,27808430103891370167140360),(918,1585320401456832529),(920,2951794321361308139528),(925,3579082725450399875080),(932,307041168638452088749129244700),(936,1035913686403522593),(937,1585320400316006429),(938,106115154362521),(939,1000352270420319868178714255392),(940,122113314174702019078783005),(941,15385431333716292763733),(946,479170743894688358749754958936048268476445),(948,14647106643980540108804),(951,29319919527918515348176916),(957,7221384601927126756510013075931140),(958,6937351639313341500753323632287763),(959,9445872512250003554485),(961,15384967400829514850324),(963,136349240836228),(964,140754200223957),(985,1121523310607253636),(987,11806353092076257017881),(992,1315079681447600149),(998,1121500773102272665),(999,563005484933226578),(1000,1720444885033271358),(1001,3568500365629460897857599763771208290642616326),(1002,15385071001762416197637),(1003,1720444882952806462),(1004,3416421),(1005,3023205),(1006,84628017354219986402648089),(1007,7121289985950399873184),(1008,3383639),(1009,1139509671972495384),(1010,3383607),(1011,2547993),(1012,18740379584583234373206036),(1013,25691961310803128658108438),(1014,3416445),(1015,3121505),(1016,37783433354953239219109968),(1017,38388006945224996063715360),(1018,37783433323428041827393568),(1019,12617998517),(1020,1540282755445891091),(1021,13023973324872827199510),(1022,12655038443398636167190),(1023,1540282755446104086),(1024,435607954788752551008007783661828038639622),(1025,1396149973036736534),(1026,12544348973408069525524),(1027,3383679),(1028,1441205211435089937),(1029,11363464594523139842073),(1030,1002816059063645395572853194758),(1031,106115691282594),(1032,972883632652992648),(1033,1540282755446333462),(1034,228704928890912),(1035,702640713217089569),(1036,37781330218940160975044630),(1037,3137889),(1038,38387453493361538668937248),(1039,14020912673430744506413),(1040,563005485268770886),(1041,1445708813008764960),(1042,307041168638461097597651427356),(1043,1603336998251692068),(1044,3416405),(1045,118779396986059571631013892),(1046,15385039471619370156068),(1047,12987070831176628936736),(1048,2629941),(1049,1720444885033402462),(1050,1585335794821341216),(1051,25692699239112873404039188),(1052,115465033918161135642271766),(1053,126),(1054,990910679572848773),(1055,14093884496543291547703),(1056,14093884498192558989367),(1057,3137857),(1058,62569032400989367489888392),(1059,38387453479834795660148768),(1060,7121294490099111927953),(1061,16577429685),(1062,869296994543542434),(1064,210563859578960),(1065,3579060206902641426454),(1066,2576128490155799620174094440783916),(1067,127005875388591),(1068,140754200232119),(1069,12617949331),(1070,120960709206169),(1071,1153060604975915181),(1072,74356059173766546995822742),(1073,9445872513898734067869),(1074,869296994543485073),(1075,292768062317445137),(1076,1139529467276443805),(1077,12617965749),(1078,2150175605558518084890695901233196),(1079,3416373),(1080,1265544484197122068),(1081,4482939943200919493154118489407621),(1082,11363757328497979400217),(1083,1121513415942283414),(1084,19647332235249081842376729),(1085,117110270566547),(1086,945856537599066259),(1089,29319845709414273399390228),(1090,3514709),(1091,1720444883154198590),(1092,116010759012502),(1093,14020097521897586565173),(1094,139102919516317),(1096,972883632921452680),(1097,703187724824897537175839735820),(1098,968374537145335958),(1099,118208439959606),(1102,37783433305389451108917273),(1104,9150548947439166103702),(1105,1445688469291941908),(1106,38388007008281438160666684),(1108,1400688211777126460),(1109,3449175),(1110,3449161),(1111,3579091732649654616072),(1112,120960709206085),(1113,3579091732649788833800),(1115,1010197459362789713817104908354),(1116,38388006895683750760792096),(1117,10330415389651463372805),(1118,117112082825309),(1119,38388006895683748747452445),(1120,1589839396126556220),(1121,37783433305410893599178784),(1122,1387141674270367780),(1124,12282405028),(1127,4685909893919564873760),(1128,11806488200064608370720),(1129,12148162621),(1130,1396149973036736550),(1131,139100368961693),(1132,38387896215219308503482400),(1133,2695479),(1134,563005485268770898),(1135,11437553318590417379366),(1137,1711437685778513980),(1139,37782916796576829731733536),(1140,1589806406750928928),(1141,29319919527907518889558048),(1142,1026926273861558336),(1144,1441187619047596064),(1147,19647332235247982129446932),(1148,193520556802080),(1149,1585320401322909721),(1150,37783433305411993916112928),(1151,1544788004811014176),(1152,37783433354935644885319712),(1153,1711436586065338413),(1154,1153027619291414685),(1156,1585320401456857105),(1157,1531279404817883156),(1158,2435177404754204631044),(1159,136349105725449),(1160,14020088513049064480837),(1161,1153027620096721041),(1162,103366375415972),(1164,8117414171977224265868),(1165,37783433354950489835978772),(1166,114861087508179586625601596),(1167,869298644079460514),(1169,486442092244508689),(1170,3726679202636424069152),(1171,1477236208819634246),(1172,3579082728199178944532),(1173,102770058244436240212721684),(1178,8117414157133615865989),(1179,2951785314162053398536),(1180,9224227824150620029085),(1181,92368640614409),(1182,29319845686869884097691656),(1183,864776896871931929),(1185,837764099563724943),(1186,1585320401322909713),(1189,19647258394216945212882952),(1190,19647332181193240051105812),(1192,436900845264027665),(1195,1261037034869563397),(1196,118761551708253),(1198,990895282853224595),(1201,29319919505397767626555414),(1202,756690507694612573),(1203,117659019255903),(1204,9224480046622218576019),(1207,7600851279873414643848),(1208,972861642219069576),(1209,1711436586065633372),(1210,1711436586065240109),(1212,118761685950660),(1213,1153027619626958993),(1216,77378373754332164943773841),(1217,77380587629359780008001717),(1218,1396149973036507155),(1222,869298643609600157),(1224,77378373722804218773110941),(1226,1711436586065633340),(1229,13134568224771730079753),(1230,1531277205727518788),(1231,12987079838376621506589),(1234,869295345141883030),(1235,12987079838376621940768),(1236,103366240837765),(1237,124807187701924),(1240,1107986125795221654),(1241,1040435979809603759),(1242,9445602261084432236694),(1243,7748791668936527646594458492469327),(1244,74962477438447873416175748),(1245,1139516821281816738),(1246,972894631594369157),(1248,1135032458745126981),(1249,38386973864499874327928857),(1251,136354408882380),(1253,14094708658021262041135),(1255,12987070831176964505632),(1256,1711437685778587708),(1257,972895730905170070),(1258,1711436584052031547),(1259,136353871487108),(1260,1720444884831576111),(1261,2435177404754204606468),(1264,1711436584052072507),(1265,114861087508179586625798212),(1267,210469454010749894714980565017),(1268,120960709206212),(1269,14021128846212858257453),(1270,1477234009393643528),(1276,544758604907121483520294518792),(1278,19647332235236435579551764),(1280,106115154485405),(1282,136354073264205),(1283,1932061834005889032),(1284,972895727750684819),(1285,1026939476592181380),(1286,1585320401323024416),(1287,38388006895683750760775712),(1288,1026940575633998021),(1289,8412697201091874013390),(1290,122408425186410819356295234),(1291,119688342092277903713206338),(1292,136903963369685),(1293,14027423943),(1295,29319919473846178935898120),(1297,106115020128413),(1299,1040435979809603750),(1300,38387896273767753061204000),(1301,8117490733720645378193),(1302,7674638264415596716172),(1303,6493974569610130817159),(1304,1261025489527685127),(1305,569517405508739995735025655944),(1306,130307430326404),(1307,99143944872889204607582233),(1308,1387177408666705956),(1310,140754200223897),(1311,193520556818524),(1312,37783433354953239218618397),(1313,37783433354953239218593817),(1314,1585320401456799761),(1315,126457663250569),(1317,29319919527919614859411478),(1318,1540298698834763798),(1320,74357129233564152391721113),(1321,1139547611432943809),(1323,9187514495383337353363),(1324,108313439436965),(1325,118757994471559),(1326,77681453790995008613195909),(1327,309514329740872988338164072470),(1328,118761685516441),(1330,9335178527112722612397),(1332,720660063086321797),(1333,100616589467780),(1335,262470492037476332790507159556),(1336,7121298999747663904913),(1339,29319919527921814218211350),(1340,4612122917624860639254),(1341,563003284903133216),(1342,12617964804669589348377),(1343,9445602263833613959323),(1344,1387141674270367764),(1345,972870438983245957),(1346,108314513285254),(1348,10330613566177009647636),(1350,11843246591219194896409),(1355,8523368657784919343254),(1356,118760209064086),(1360,1950091627557437460),(1361,118757793144968),(1362,136903627374745),(1364,8117436686676624883865),(1365,1139547609352544461),(1366,92919001432209),(1368,19647332235249081641074710),(1370,972883632921452694),(1371,67),(1372,1130525566757953671),(1373,999917878962151559),(1375,9076838537839242788999),(1376,4058770140507771895876),(1377,1261025489527685137),(1378,115457101809195093984813111),(1379,74357129229057803783684231),(1380,1139528917520195737),(1381,7121289985950399873177),(1382,1153060607593439420),(1383,92919471218823),(1384,120960776315027),(1386,11437553318590417379350),(1387,93696436884977388666396697),(1388,11806353092076257116189),(1390,77380587534779238151618717),(1392,1153058410315030681),(1394,972885831676248197),(1395,762645420148287538240942415892),(1396,96718677692073663508422681),(1399,38388006954232195318456352),(1400,11437373172956055117849),(1401,15385147560759206117436),(1405,37783433305411992103944221),(1406,1603336999258464292),(1407,14161453220),(1408,11474446838077608960055),(1409,136903627808861),(1410,16577372324),(1411,14093884498193632993367),(1413,761196308224721031),(1414,138003474981060),(1420,118208238657672),(1421,968378385771577497),(1423,15089914069593136472110),(1425,38387453493357689371549721),(1427,12987079838376689066064),(1428,1585336894333091927),(1429,15384967400829514850329),(1431,38388006882169101775986713),(1433,12544240880419607060505),(1434,10330424396850718212115),(1435,15385039467769401614361),(1436,1010265462141159845005571407904),(1437,15089828501747556081668),(1438,1711436585125765173),(1439,14610393324560650289196),(1441,180326282944580),(1442,3910970977696532979718),(1443,14905541226988472623148),(1444,990910679572619397),(1445,8117454704923626414213),(1448,1657368647431487533),(1452,14093884496544365289527),(1456,11363649248705133256724),(1463,106113677393944),(1464,104465886920839),(1472,14905446628856040955950),(1473,1540278906819895303),(1475,88520953921552),(1477,92369782513692),(1478,6494042131851214160008),(1483,136349710737540),(1484,819734303528853558),(1485,93702597984902519279960070),(1486,1585320401457127441),(1488,161632437460998),(1489,100615448461408),(1490,15089819494548301324294),(1492,1720444884831682607),(1494,32038895686787773938122796),(1497,824258249289384093),(1499,12080980020),(1500,1116978479696093205),(1508,38386973832974677137874966),(1510,1116971878934913049),(1512,136345952182359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711032,get4 s2711032 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711032 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf061c3838d0905 0xd0a22dc48d141d 0x3ce21580f901e6 0x12821a1c5dd142d) (w 0x11b622f842b9182 0xb2a03cc0791029 0x1cca165c2ff0602 0x19fc3e84483976e)) (q (w 0x19fe24680d50bbb 0x1aca399c4fd1065 0x512359c9911092 0x1b5c25441458252) (w 0x3ec2a484328daf 0x18402e858a902b 0x213e2a48a509093 0x576196862702b9))) (q (q (w 0x10a2165c2fb0595 0x189e2a0843507fa 0xe8c50d838d0902 0x92e125864a871b) (w 0xde41c0803f037d 0xe8e0be85ec837f 0x120624783d70941 0xa4a2f6c36f152d)) (q (w 0x3d62a4826501ea 0x113a325c5870f11 0x11d40a3444f88ea 0x11d60b98ac2828f) (w 0x246226dca1709b5 0x9161228865131a 0x2b1a1aec35d13d1 0x1bd420a486581f2)))) (q (q (q (w 0x1f643f6891c90ff 0x12b611884ac9103 0xd7e01a83ad06bd 0x124c5a3839f0bed) (w 0x20cc2be85630aca 0x169c40386c1045e 0x20aa117c5510bf6 0x3a4408439f8172)) (q (w 0x6662468198875b 0x158e1e78a47085d 0x16da2bec16f15f5 0x132c35345b78a42) (w 0xd7e1af84c28d4f 0x592261c5670f21 0x13e41724165816a 0x129c22a886c85cb))) (q (q (w 0xa2a151c2a3094a 0xdc22b3c2891742 0x177c1cc80bb07ee 0x2ee02e80610bb6) (w 0x8863e882211065 0x28f2408c54314a5 0x7ec03d482b8b06 0x15602a837280f7)) (q (w 0x111a0fdc183159d 0xffc227437381f6 0xd1626a834487ff 0xe32079c54501e5) (w 0xd94429438d8792 0x113e1a7882c888f 0x1982122c18b0489 0xce40c744d58152))))) (q (q (q (q (w 0xce630984b6831f 0x5225bc66b0ef5 0x5bc3b24015956e 0x3600684268c27) (w 0x44c08880d11749 0x1aa43498a888cc3 0xe14330806100ba 0x114c22f81750c82)) (q (w 0x2e9459a466b88ba 0x1984030805d0af6 0x1a4e183828e8cc3 0x202a3b2c55112e5) (w 0xa6c144477b858e 0xeec24a429d853a 0x1f8453e8af10842 0x16621ddc0d50fca))) (q (q (w 0x8c428344959092 0x3e41b6815f07aa 0x5c411e88d08463 0x1d3410587c686db) (w 0x141e080843e8417 0x440dcc53b0371 0x97444a40118992 0x20b605b869c9017)) (q (w 0x121c1c283db105d 0x27b21edcb390916 0x1234597482f86ca 0x21b62e4866090a7) (w 0x163c19c875711e1 0x444055805d1092 0x18942e487ed1512 0x2ae47c86810cee)))) (q (q (q (w 0x1874311867d0331 0x5bc16083a08333 0xce629f84de8583 0x1eda1d0c6610709) (w 0x1aa42cc823705f2 0x189417486310156 0x19dc3f689e10d02 0x22ca055c17511f2)) (q (w 0x266a174c3d706ca 0x13ac192851903e6 0xf5c25341f38472 0x137e068868e85f3) (w 0x1d5e2f988551751 0x8fa05dc0bb034d 0x69e289851703e2 0x562028c3d100a1))) (q (q (w 0x2441d383eb0792 0x2460438067012e 0x120a0acc91f0905 0xb8424141f1885a) (w 0xe6e1cd8910874f 0xf463ec87e1096d 0x14ba216c4610f25 0x9145c647b78a5a)) (q (w 0xc3c4c64245931a 0x1f5c1c48854911f 0x20a42868318912b 0xc6622f840d1236) (w 0x1dfa286c0df084d 0x294c17085831306 0x1dfe2a888a485c3 0x59244cc5590415)))))) (q (q (q (q (q (w 0x285a44dc77b0bfa 0x8a40e8489f8d52 0x292c28e88d8914b 0x272c2f448a7891a) (w 0x22ce52d84268bd3 0x25e2336ca0d0cd9 0x12c14648b5950a 0x2cf42f9404d809a)) (q (w 0x231e50084829183 0x232e22f84670e11 0x17ae13880a90bd5 0x1a6c2d388291255) (w 0x2f440246a58d4a 0x23664038b06919b 0x109a470c8ff0849 0x191a472c93512ba))) (q (q (w 0x1bc2323c2bb02ea 0xd4c05c87d50c66 0x28540ee47d580c2 0x2d1c28e8ba891df) (w 0x2cac5b083711702 0x187c403886f1052 0x11744778a150c3a 0x5d41a783e31106)) (q (w 0xdc41fb858e91e3 0x184312882903ba 0x22bc340867700ba 0x5d41f188f1094e) (w 0xfc421448f1869e 0x16743e78363090a 0x1812479c45f1042 0xff450546058d5e)))) (q (q (q (w 0x1abc572860a8d5f 0x2c1a305c43b0992 0x133439a46af90a2 0x165e15f85968e6b) (w 0x2eca302c2370c09 0x215e12e800b10ae 0x182a185c30b1365 0x1692305c73501de)) (q (w 0x207c0f0482f905e 0xc945748a3913a2 0x18cc31285a70fda 0x5d426a882f0c76) (w 0x139c3ea82bb07c6 0x78226ac64708aa 0xc9457489d1167a 0x18ec31986250fda))) (q (q (w 0x78627382bb02ea 0x95c05488710211 0x6840f0882f019e 0xaec1f1817509aa) (w 0x191c22a84e70faa 0x146404283da8213 0x1fb434f8681167a 0x5d42e085c50b92)) (q (w 0x21242238640810b 0xc92082c0a9020a 0x1a0431285a70c0a 0x5d40868b3b07b6) (w 0x78627387d50576 0xf6c1928b3d02a9 0x169c33e861f0d82 0xaec0ba860310de))))) (q (q (q (q (w 0x1d3c39c88f087b7 0x1e226ac7430e7a 0xfc440a407988be 0x208446e848506c6) (w 0xd1a2cec7430b3a 0x11443f8848501f6 0x1d3c1f18551082a 0x167439e843507fa)) (q (w 0xd1e3a1874d09ce 0x105433980fb079d 0x167629f843507fa 0x160c186817f0945) (w 0x120c05e84d50e6e 0x78c390870110ae 0x1cf41a780fb09c6 0x14fc1a383e30b3a))) (q (q (w 0x131421743478e86 0x14fc3e6828d0a76 0x46a251c0ef0872 0x1316077884f02a6) (w 0xfc41548b8b0235 0x20ac39b84a3098a 0x3bc21c88f30e9a 0x1ba430586950a7e)) (q (w 0x13342648743068e 0x247a1a3c2970e6a 0xc2e12e886b0616 0x128e01981cd0d29) (w 0x296c070806d084d 0x10ec0c388770242 0x13161868b7081c3 0x24d40a681ff049d)))) (q (q (q (w 0x7fe005898d065a 0x2f4326831911b1 0x154424683f3119a 0x1cfc0e68558849f) (w 0x2b4421e841a8633 0x114423387010312 0x259c3a785510fe2 0x13741f3443d8876)) (q (w 0x38436a854f02ee 0x1cdc16082bb0e02 0x3861f184e7087a 0x4140f08b610109) (w 0xaec0848a7b08aa 0x139c0ba83db0c8e 0x1fbc4e8408587c6 0xf8c4b3874f094e))) (q (q (w 0x1f841df86c48213 0x1ad423181e188aa 0x1d3c2a889d10fe2 0x139c39c874712ce) (w 0xf6e374873f07c6 0x1fc4535845103fd 0x29c42a8824b03ca 0x1b544b3874f061a)) (q (w 0x1ba4005816302e6 0x1fc43fa81e083cb 0x1d3c25385510cea 0x139c39c874712ce) (w 0x1c040f2873f07c6 0x1cdc1ed82ab058e 0x38437487d5010a 0x1ce43a3873507c6))))))) (q (q (q (q (q (q (w 0xc643a684e70e7e 0x13342648743068e 0x21413c873c810b 0x1d0c39f83190e9a) (w 0x2161a384cd0992 0x6742d183390d29 0x128c185874d1192 0x422070c7430016)) (q (w 0x1d0c0e6874d11a6 0x13ec3a641098e7e 0x1d3c08485590e7a 0x9740ba874312ce) (w 0xc2c39b41098dd2 0x2c39f80e10212 0x13241a380850906 0x79a042c735099a))) (q (q (w 0x38627387d90fda 0x21626680850e81 0x1f42084c47b0829 0x159a0f0cae91086) (w 0x201410541e58196 0x121c1de41e78066 0xdac24c862683ff 0x1f643f689e28497)) (q (w 0x10d4209430b89ce 0x288c241431987fa 0xd1e06a862a8673 0x1f8431b877d0b49) (w 0x16fc2e2834d0fca 0x111c53c8111126e 0x1a621dec0d5156e 0x1b121e8c69b07a2)))) (q (q (q (w 0x2cf411f43db9026 0x196c3ec87ed13d6 0x1464289821707b6 0x8fe27387d507a2) (w 0x179408687e70acd 0x94c55b85f7020a 0x41602e80d5088e 0x24321e8c2bb1501)) (q (w 0x8f413443e78432 0x3641b38424847b 0x11542a9842a84d3 0x10f64ba88c08857) (w 0x128e04281330725 0x9cc00ac0430029 0x18442d38ad511be 0x201226ac25305f6))) (q (q (w 0xaec4148bc9018e 0x2adc56285950d8e 0x2d62063c45f07e6 0x144c28d8699100e) (w 0x5414344dd9582 0x1d0a00ac2530512 0x13240e642878992 0x12d429087ce89f7)) (q (w 0x120a2a7c6bb0d16 0x133439b4595916a 0x168e0c18a608b3b 0x3a44e945a58872) (w 0x26a4459460586d6 0x62444882df1412 0x14fc529874c8c17 0x1cf2313c59d099a))))) (q (q (q (q (w 0x189e26686270876 0x133431384071131 0x1cfa313c59d0b4a 0x191e2d2862b899a) (w 0x133439e84a30609 0x189c21d84a38c8e 0x128c2ce46478b3a 0x8ec0bc44a38c4e)) (q (w 0x1f4428c84a710aa 0x1afc403869f0cfa 0x154421e86b50d7a 0x17bc2eb8501091a) (w 0x2adc35784d709fe 0x4452e841a82f3 0x128c57081790906 0x1144233845508c6))) (q (q (w 0x21429f848d0fe2 0xf8c1c98551099a 0x189c32384e7060a 0x1694266873f0b3a) (w 0x132426687430b3a 0x9ec29d84be8023 0x44374417985be 0x9ec2414011899a)) (q (w 0x106e26682868477 0x2d2436a84511245 0x296c06f836900da 0x2e2c21d81210236) (w 0x139c13c82c10e7a 0x106c0088305099a 0x28f2160c2f50c56 0x4418b82f50b0e)))) (q (q (q (w 0x2262160c2c10abe 0x13343a642f58876 0x1da251c2c106d3 0x61c017853b0bda) (w 0x235c08d811d04f6 0xd3c39e407785da 0xdc41fb89da8b3b 0x540d28043022a)) (q (w 0xbec26a8ad511be 0x1a8c1c98611156e 0x18ec31986391052 0xf8c39e859d0702) (w 0x2142668011060a 0x120c02c841d0836 0x3a40bd80770232 0x792021c4a3099a))) (q (q (w 0x163c21786110bca 0xd8c01f80c10d02 0x12a429283f107ee 0xaa449288830e76) (w 0x1c042ce816f08c2 0x2adc29f83e30e7a 0x10c20d8085099a 0x2842008c011060a)) (q (w 0x286455584730c0a 0x106c257801112f2 0x73439f40118946 0x13340088559095e) (w 0xbd2008c4a30836 0xb0426680110872 0x1442008c4cd0dd2 0xbec45340438ff6)))))) (q (q (q (q (q (w 0x105441e8afe80b3 0x282a03bcad10f66 0x1dc00384cd0372 0x3203bc4830992) (w 0x5a435b400d8026 0xc143a187010eca 0x1d34264839302f2 0x1144266801105c2)) (q (w 0x161c2b684be8027 0x46629f854d0026 0x4640e683fd0e7d 0x1dc00984cd0b0e) (w 0x14fc241854d0992 0x3540ba80588027 0x1de3f7876480b3 0x1cf43a188f30e99))) (q (q (w 0x133429f81198e82 0x15ac2ba41798992 0x21426e84e50aee 0x21241c041b985da) (w 0x17143f28637130a 0x13fc33586410b7e 0x114c1f187010372 0x73c1a7846108ba)) (q (w 0x1d1c39b873d0e86 0x4455b84510e82 0x2142648283099a 0x7cc05d417982f2) (w 0x20a43ec844f0d3e 0x19ec318873b0c4a 0x23ec1f186810cee 0x1cdc39e859d02ea)))) (q (q (q (w 0x4c0bc8ab70e82 0x120c26684c90e86 0x1d3205dc3930022 0x1cf43a1855904f2) (w 0x2ec0bcc73f0e82 0x2ee2648013099a 0x1d92006c0170019 0x2aa00bc4e70a9e)) (q (w 0x13fc40e40ab88be 0x73650b86410373 0x132417084cd0231 0x2ec26481790a7e) (w 0x4e0098483099a 0x1e4407885f0e99 0x5fc48281730662 0x25ec38086d505be))) (q (q (w 0x152c1a783e30e42 0x10d4264873d0e86 0xc1400980110e7e 0x5a03cc4830016) (w 0x2ee22f8017869e 0x15fc27f882d0595 0x46622f855115de 0x46424784890709)) (q (w 0x1984234856109de 0x172441487ed100e 0x230c34086770cea 0x15441f18ab7139e) (w 0x133403c411988be 0x5cc4c086d280f3 0x11d20bcc16302d2 0x1e404280d506f6))))) (q (q (q (q (w 0x1b520e7c3050022 0x152c00581cf12f6 0x73e24184cd0026 0x152c005817912ca) (w 0x107421f84fb0e9a 0x4c008810100f2 0x5e624184cd060a 0xe4a0f2c4cd0e01)) (q (w 0xbcc04280d5114e 0x794233816902f2 0x107421f84fb0e9a 0x4c008810100f2) (w 0x281a0bcc4cd060a 0xa2419b860f02c6 0x22f20f2c2f30a16 0x58c0fe81cf14b2))) (q (q (w 0x24ec0f28331065e 0x1fdc128853b0c7a 0x5e416f8a2304f6 0x35421f84cd0a96) (w 0x2140058079083a 0x4c24180110202 0xe4a0bcc73700f3 0x130439b874d10a6)) (q (w 0x10fc04280790906 0x4c0088101083a 0x154c3f841cf860a 0x73a0f2c48708aa) (w 0x22b451b41cf899a 0x18bc1c286790696 0x2adc335866111f2 0x17441f18175119e)))) (q (q (q (w 0x3440c841f385f6 0x179c14e86430323 0x8dc11c83850be6 0x1a04468831f07c2) (w 0x7cc2e385c90c46 0x2adc3f288070ba2 0x7ce0ba82fb119e 0x19841f088b7094d)) (q (w 0xf8c0f985bf0cea 0x2adc3a3873d119e 0x21400882fb02ea 0x120c2608737060a) (w 0x46439e41f380f2 0x1cfc3a3874d086a 0x4c0f9817902ea 0x21400881cf060a))) (q (q (w 0x2ae55b80aa8233 0x19da08cc1190725 0x133408c40e181c2 0x1cdc55b86128233) (w 0x1a042e386230e8e 0x96c42481110b92 0xc1449f8ab70fca 0x1e4042801101aa)) (q (w 0x5e62f181190e02 0xd1c08880a71091 0x2adc32081790b7e 0x4406a8305127e) (w 0x1d1c03c8737010a 0x29da053c1190e02 0xe4a0bcc48708ae 0x5e4053846500b2)))))))) (q (q (q (q (q (q (q (w 0x35439b8701088e 0x1e408c893f010a 0x16639f83050022 0x19dc414890b050d) (w 0x118403c893f11f2 0x46438080b7060a 0x16421a873d0022 0x285c25240138026)) (q (w 0x1a3433b884905aa 0x194c41480cd07ba 0x242c391872b1106 0x4a02cc34f156e) (w 0x2ac3c64013899a 0x5a4230866c80f3 0x99c000862a814f 0x2ae00881010026))) (q (q (w 0x40a08cc2b910f1 0x64a0e7c0ab086a 0x21240f9c8bb0bfa 0x73406680d10b16) (w 0xf8c1298ab70fd6 0x2f402c845308ba 0x7ce03081f283fb 0x13ac0d086a50a25)) (q (w 0x946320859909fe 0x171c02e860f0acd 0x178c35484bd126e 0xbfc18081f304a2) (w 0x16422e845303fa 0xf8c05e8253156e 0xfdc1d8860883fb 0x178c354858b0ace)))) (q (q (q (w 0x16dc41b4251956e 0x9442e0868e84f7 0x1d242cc8b370d52 0x94c55b82ff0602) (w 0xe02143c1a1017a 0x34402e880311b6 0x174433884d8853b 0x20a43ec86cf06e2)) (q (w 0x452154c6090c22 0x41c4ed83810c6a 0xaa44c2828911aa 0x1c8455b8287053a) (w 0x2f413d81fd07c6 0x7f613d81a504a6 0x94c3ba877111da 0x140c40e427b817a))) (q (q (w 0x285c320859907ae 0x81c3ed82d4850f 0x7cc22e86a9050e 0x233c3f58ab700b2) (w 0xbec47b82b7055a 0x81e1298175017a 0x287c2e3862311dd 0xa1c35488491176)) (q (w 0x33417d8175156e 0xd2c441428987c6 0x1eb41f1828908ba 0x233c15682b7040e) (w 0x5d417d88f70fd6 0x81e13d80bd04a6 0x1d1c3a1859d03f9 0x81c18b80bd04a6))))) (q (q (q (q (w 0x13240e78207899a 0x4c2af80ab086a 0x43a055c0850022 0x2b5402e860f0b8e) (w 0x94c55b86a904a2 0x2ac18241cf817a 0x2e40f940ab8726 0x94615688f683e7)) (q (w 0x420a83fd0c55 0x44080801304ce 0x9ee081847d0156 0xa2623984790019) (w 0x2ae055853f14a5 0x1db438582fb0231 0x92c1448a188233 0x21405583930232))) (q (q (w 0x4408082670002 0x6081827b0026 0x157c04282070025 0x13240088001080e) (w 0x626687410726 0x2ae2a88b0115a9 0x142e782a11139 0x4f406680d1003a)) (q (w 0x174c089810d1126 0xb1c23386030b8e 0x2141298ab70ef6 0x440b48013016a) (w 0x140008368800b 0x77c14f8b9a800b 0x178403d813f024a 0x1aa41ce85b10b9a)))) (q (q (q (w 0x14741fa852306a2 0x1e2c23585270822 0x226c08780cd01a2 0x1f9416380b5156e) (w 0x22142e985c70bf6 0x143d3877b0c06 0x21400982530002 0x276c46a401d8022)) (q (w 0x173409281df053e 0x34408386a9027a 0x1f9416380b5156e 0x1dec30185d30bf6) (w 0xf9c401407b84a6 0xfdc011807b0516 0x11ac293841107ea 0x17ec3f280b5156e))) (q (q (w 0x94c3bd8603110a 0x1e2c00880850026 0x400287a7003a 0x8e27f8854803b) (w 0x24741a484510631 0x1a3416384e70ad2 0x1dec2d386c10c02 0x4c12980010f4e)) (q (w 0x1e5c1138011010a 0x422002c005003a 0x761fe84350496 0x1ee1fe84351415) (w 0xa1a081c4c9003a 0x233c22e82ad056e 0xbec0e7805913ce 0x5d40f980bd156e)))))) (q (q (q (q (q (w 0x1f0c3d8839304a6 0x21400880130002 0xe4a02cc0010ef2 0x270402c831703fa) (w 0x1f0c04282530f62 0x440008793017a 0x1c5c26481030026 0x28c42b340598002)) (q (w 0x7438041038b92 0x7626484cd00f6 0x133439e80bb0e85 0x132400e80590726) (w 0x163158305000a 0xc0428088511751 0x16fc0238606803b 0x34402e81110e62))) (q (q (w 0x146410b8590808f 0x1a7c40f8b3d0a26 0x1824306886f0fda 0x4141de405989ce) (w 0x35453c825303e6 0x135c3578392820b 0xc2c33b4107800a 0x426231834d11f2)) (q (w 0x4c04281070209 0x4241f184e7000a 0xddc44041058022 0x17842b3860900b2) (w 0x43402e839f0b1e 0x7cc2738ab70222 0x154c1dd410784a6 0x207c4ca834d0a3a)))) (q (q (q (w 0x16fc43787ed1102 0x4262738ab70b82 0x42408680a9020d 0x8645a2410781aa) (w 0x4342df87e50516 0x94c00180a90fd2 0x19c41ec843c8007 0xd9c5c180470846)) (q (w 0x12dc10c844513b6 0x1f943f08af10516 0x17042df87d90fda 0x7cc27380d5156e) (w 0x1f644cd404784a6 0x17842b3860900b2 0x174136839f0b1e 0xc0238111021a))) (q (q (w 0x1e8c08382c5056a 0x94c55b81f3020a 0x214008800501aa 0x11e20d84e70026) (w 0x2b5c055850f1151 0x154406a82bb0722 0x1404280130726 0x118c11f40ab8022)) (q (w 0x7942a8848d0fe2 0x5cc1c984e707c6 0x13343a380ab0e82 0x4c04280d5156e) (w 0x106c0088005008e 0x2062000c00106d2 0xbec47b400585f6 0xb7c241401184a6))))) (q (q (q (q (w 0x11e00087448027 0x156a042c3410825 0xc2449c40ab8716 0x2352082c2df04be) (w 0x11cc05541078c22 0x4261e984ac8157 0xd741ad814706b1 0x5f423d807d13d2)) (q (w 0x49613084828233 0x4fe28089d90a2d 0x51e0b380b503d9 0x120a0d5c1ab0905) (w 0x6d424141cf84fa 0x77e1688482836b 0x120a0f2c2dd0905 0x6c424141fd8502))) (q (q (w 0x81e12e84828363 0x120a10bc25f0905 0x6dc24141b38366 0x6ee13381ba836f) (w 0x120a10cc2ed0905 0x218c241422785d6 0x92e48a8482847f 0x120a12ec52f0905)) (q (w 0x2324241425f85ae 0x80e101848284c3 0x120a136c2d90905 0x2604241427b9362) (w 0xa064d5848284fb 0x120a052c0a50905 0x193c241428790d6 0xa864bd8482853b)))) (q (q (q (w 0x120a154ca330905 0x2aa424142c194fe 0xb4635084828597 0x120a16ac84b0905) (w 0x9fc241405380a6 0xa96152848284ff 0x120a16bc2670dd5 0xecc24142d990b6)) (q (w 0xb7e1d4848285bb 0x120a170cb050905 0x130424142eb91ae 0xbd62d7848285db) (w 0x120a182c2670fc5 0x1c4c241430991a6 0xe613380388617 0x120a133c80b0905))) (q (q (w 0x1edc24143198d62 0xd063ad8482866f 0x120a1a3c60b0905 0x41424143498d2e) (w 0xd6634a8790820b 0x5921adc9b50dc9 0xcc3cc416580c6 0xac42cb435d86b2)) (q (w 0xdde019820a86d3 0xdee0f482630521 0x1532151ca150545 0x43cc438b85c2) (w 0x105a1c9c79b0723 0xe2e570838b0a5a 0x20e21cfc4d91665 0x20e21d4c7e1100e))))))) (q (q (q (q (q (q (w 0xec640387e1091a 0x16421d9c03f0af5 0x20721ddc58f00be 0x1b044ba43bd87c6) (w 0x8be2a885a7045e 0x45a1f3c1750779 0x52033c06701da 0xae40084015817a)) (q (w 0x105e17d8ad88827 0xe5c34e441b951a 0x31c1bb43978822 0x1724414869c818f) (w 0x4162ae81048847 0x16b45a18b9d00c9 0x2c42de839d0c82 0x1bc422e8379007e))) (q (q (w 0x24a2222c3e3133a 0x1d2a234c46102de 0x9061208047808e 0xb5e27882d70de5) (w 0x1ee20d8c1b103f9 0x41ae446b8072 0x2460c0809088e7 0x126c3c383c90125)) (q (w 0x55c0af812b024e 0x4ae55680468127 0x55e2b883af0ae5 0x23520a5c20d0295) (w 0xc043f28807043a 0x8760998376841b 0x11c03780690f0d 0x6be0d78046875f)))) (q (q (q (w 0x11a23cc9590ac9 0x7c1d941c98392 0xe6200fc38106f2 0x1c5a1bcc0cd01a2) (w 0x12a21c0c8cb085a 0x11a1ccc3e902da 0x1aa426d407380e6 0x44c086875300c2)) (q (w 0x227a1d9c5c70cfa 0xd5e4fe835506ae 0x11a216c3a70475 0x6c4023447b80a6) (w 0x168c21c87a48907 0x6ac02344878726 0x128e03580468937 0x11a256c4cf008d))) (q (q (w 0x14ec11d41cb8396 0x13060c18b18897f 0x7f2264c1250859 0xb0416541b7836e) (w 0x16141c080130312 0x3b458542c188a2 0x13241d381b1084e 0x6ac11681da8597)) (q (w 0x1ae035800b1596 0x13dc140835f041d 0x2c565806b0356 0x23cc3c7406b874e) (w 0x10e400080530f56 0x5c3d7422d8a82 0x14c11687910f92 0x562116c393090e))))) (q (q (q (q (w 0xc2c0c1853d0a62 0x133c2c285b50996 0x157c11682d10366 0x1ac21341b38016) (w 0x2c0f881b7109a 0x1ae02984c9074e 0x19dc25481630595 0xf8c03587af0682)) (q (w 0x82c1d3882b0f22 0xe4c24380530366 0x1c540c482dc80d7 0x14c415879108c2) (w 0x10e41a341b388a2 0x1ac0d982c10702 0x1ae24380530726 0x6ce1a783e51105))) (q (q (w 0x11a035c06b008d 0x71402341b783b6 0x13c25f842e838b 0x9f2027c0ed023a) (w 0xe9c0c1872f0b0a 0x76e0b6845a81db 0x119c3e482ab00d6 0xe9c3e380130e2a)) (q (w 0x7c407686e083e3 0x3b639781e5101e 0x4b20f8c5350475 0x2b2c213884d024a) (w 0x6ac0d881fb101e 0x4960fe819503e2 0x296c090802f084d 0x4960928046825b)))) (q (q (q (w 0x14e02380530f15 0x76a0cac84d008d 0x1c243ca86db1196 0x4c155806b08f6) (w 0x14e02983a70416 0x2dbc40781950669 0x2c0ef81e50202 0x4cc5cc4195824a)) (q (w 0x6ae2a8848d08da 0x166424587691495 0xbc427781e7004e 0x239c4148af30aaa) (w 0xfa40b686771186 0x1dac38c86e30732 0x65422f81ab0f8a 0x1ac55b805307e6))) (q (q (w 0xe9c10580130556 0x49400581590422 0x1e92013c00b0542 0x2a0c286405381da) (w 0x49401383291532 0x14c023854b03f6 0x1e82013c125004e 0xa9402340538002)) (q (w 0x150c18c866880d7 0x5640238095134a 0x9c10381250e3e 0x19d43f080da804f) (w 0x3142d483e3164e 0x404246819b0162 0x9c3de845f07e6 0x1ef204ac0530002)))))) (q (q (q (q (q (w 0x14c04a80010266 0x40718a56812b 0x16941c940db8872 0x38a04ac09501c7) (w 0xeb204ac09506ee 0x10e400080e90ac6 0x1eea071c3fd0a82 0x419f40ed8002)) (q (w 0x49602380ed0b06 0xe4a04ac09506b1 0x1afc33e8b2901c6 0x49401382a708ce) (w 0x19943f840e3812a 0x26f426984510a6e 0x12345418b490062 0x37c1c98645025a))) (q (q (w 0xf8c092855101d2 0x62452d8121156a 0x10ec00080e30e22 0x38e00087a1012a) (w 0x3942138a83008d 0x10ec09040df81be 0x2a62072c183012a 0x11c07280710c36)) (q (w 0x25607180950876 0x38e2b783290ae9 0x29a405280670f0d 0xef43e4406781d2) (w 0x276012809c81cb 0xc42092c36b0019 0x136103804d0406 0x205c36e816b0e19)))) (q (q (q (w 0xbc170827b05be 0x2c0b1811700da 0x21f400c406d81ce 0x2c08b8337009a) (w 0x4b62a1825c8033 0x1c340b5812b0db9 0x58c073806d0032 0x1b607e80468033)) (q (w 0x5bc1418705008d 0x24a07ec01902ee 0x1b8402683130112 0x2c1038437053a) (w 0x58c08d811702ee 0x3f40738019025a 0x1b8403388a0809b 0x5dc09680fd009a))) (q (q (w 0x6607381630032 0x1b72026c20700d9 0x1bda033c6d102ea 0x1e92036c17102ee) (w 0x4b437e4093825a 0x24e00c809302ea 0x97c0178225051d 0x8ec0e7807d0622)) (q (w 0x1924017c5430406 0x3f6103800b0dfa 0x1c943d2802f1745 0x3dc07880fd02ea) (w 0x81c03680670126 0x11a017c01902c6 0x1b62138067838e 0x24e38a81670df9))))) (q (q (q (q (w 0x1be2078c49b0495 0xbc04980f78002 0x59c38840fd8032 0xbc049800101fa) (w 0x126455d40198032 0x24e00084f2805f 0x1a4a07ec18b0d65 0x93c1bb412b840e)) (q (w 0x4ce0cb8860825b 0x23920acc2bb0611 0x1f4439416b82fa 0x65624582e882e3) (w 0x8f20cbc1850489 0x6140ae419b87d2 0x236046823082bb 0x11a0d5c33d1129))) (q (q (w 0x92402341b1848e 0x6b60d68046838f 0x11a0e7c24d008d 0x74c02341db8486) (w 0x1c6038804683a7 0x11a037c06f008d 0x754023406980d2 0x7060e0804683ab)) (q (w 0x29a023c1d7008d 0x33400140a7816e 0xc340e4828c8007 0xcb40e0898c83af) (w 0x3ec1868897051a 0x8413941df8506 0x109a010c0b9021e 0x77a087c07101ea)))) (q (q (q (w 0x25a403641e5839e 0x1b62a18375051a 0x437c80950ee5 0x75424b842683cf) (w 0xb8a0eac0710946 0x11dc3c881fb87fa 0x76c5164203870e 0x8b62a88478844b)) (q (w 0xa4c17985390e1d 0x72438180cb051a 0x8c640387e10a8e 0x43a11ec0710239) (w 0x7040f4410f8392 0x9160e487548487 0x109a123c0530f49 0x128c03880470692))) (q (q (w 0x9260348a2e808f 0x7a2047c08f02c1 0x71c107424b8362 0x109a126c1af00fe) (w 0x47a038c4a300e2 0x9aa08fc0e703aa 0x89c07841d58b1e 0x5560aa838481e3)) (q (w 0x7a113c4090889 0x2d4200fc0b10812 0x26140ea40b183de 0x2ae421341d5956e) (w 0x486039812083df 0x3bc127c071022d 0x9ee037842684bf 0x4d2126c4f70499))))))))) (q (q (q (q (q (q (q (q (w 0xe941f54135839e 0x1fc04c83cd041e 0x1a407c805680ff 0x162a04cc36f0396) (w 0x28aa0e5c5e304b6 0xad44ea4187830e 0x15b4027859484b7 0x9ea13ec43710ba)) (q (w 0x204124406980d2 0x46608c800d084e 0x5aa0c5c18b12dd 0x1f4c40042498132) (w 0x83e27c820e84f7 0x1524148826504bd 0x524093807084bf 0x3ec09941278982))) (q (q (w 0x26ea099c1b10482 0x2c6c19682658382 0xadc1888ae68503 0xa02141c00b03d6) (w 0xc52140c00b061a 0x209413942298452 0x95412842a584e2 0x7ac131824284a3)) (q (w 0xf9a121c291051a 0x17ca15bc48f09fe 0x187c280886f0506 0x17dc0aa81dd0d5a) (w 0xa0c065894c8507 0x5d412882b702aa 0x13fc0e142c18f02 0x13945a385f3142a)))) (q (q (q (w 0xb6c0f4857503d6 0xa3429a82630382 0xbf417b82f30522 0x23bc25341c38016) (w 0x171c2e486230d02 0xb040e180cb097a 0x2f41f180010f02 0x7ac0ec42cb82ea)) (q (w 0xb040aa84e30d5a 0x70c0ba8251056e 0x5d4165878501f6 0xf8c14b8549017a) (w 0x6e624781b88583 0x22b400f82510505 0xfbc2fb81dd0c42 0xf8c22e84530372))) (q (q (w 0x9dc2598344803f 0x8e411b85130f06 0x8242d3869f0636 0x13fc36786c70d96) (w 0x2c7a13bc3e30ba2 0x554104831d0a02 0x1174229827707de 0x10e40904209893e)) (q (w 0x5dc00086f90dbe 0x152400f812182c6 0x7e07d8ab7052e 0x114400f81210385) (w 0xa5c2a4845d08a6 0x7e07d8ab707c6 0xc4c16d83c315b9 0x1bf42c4817b04be))))) (q (q (q (q (w 0x114416080fb003e 0x20ec22e8453062e 0x6e40ec401f8016 0x5ec5524121903a) (w 0x70e33e822682ef 0x18843118829115a 0x1ab20ecc0c50c3e 0x89e0aa85f30a02)) (q (w 0x97e3b380010ec5 0xadc12882270146 0x97a13bc175156e 0x97e05e827705f6) (w 0x89a0bbc1770dd9 0x7740ec82510146 0x117422981b90bee 0x2a8436740a387c6))) (q (q (w 0x94c104805f055a 0x18dc0e141d9893e 0x1824306860f1052 0x28c0ec8015018a) (w 0x3160bb87668147 0x117412f8ab70146 0x312051c41d08a6 0xa5c12f80a305f6)) (q (w 0x1174229855f1076 0x169c0f6401f803e 0x16ec00a40a38c4a 0x41a00ac2fb063e) (w 0x160442386cf0426 0x31617d848f0a06 0x1aa200ac0150021 0x17242d384bd0326)))) (q (q (q (w 0x23a2083c0bd04a6 0x31433784a7163e 0x17d4238848f07ae 0xf944fc40c585f6) (w 0xee20bbc6e1121e 0x2ac435386e10556 0xdac21980cb10ce 0xe544e3888d001a)) (q (w 0x114412982fb018a 0x1e143df81310abe 0x1f242c4817507fa 0x1e4456486fd062e) (w 0x2052062c545003e 0x2640bb4125824a 0x17d4213848f0327 0x157c22883950406))) (q (q (w 0x1bf43c287bf0262 0x4920e1c7911592 0x223443d81c3138e 0xff43dc80c50ece) (w 0x1e4456486fd02ea 0x6fa062c7c9003e 0x22b40ee862d1162 0x129c34086790c4a)) (q (w 0xf8c06283830912 0x5d43df8451083a 0x7c3c88ac90dfa 0x7c1ac40c58f92) (w 0x7e22880c51432 0x95442481551295 0x4ea062c64104ae 0x43440685b3013e)))))) (q (q (q (q (q (w 0x17242ea80a303ba 0x1a0402e80610c4a 0x17640b784a7143e 0x4961f182b9016a) (w 0x123c47780c51145 0x107437a80b5024a 0x5bc15c87850f7e 0x1c543e484150f22)) (q (w 0x119422b879107fa 0x7c228871508c2 0x423087108277 0x7e09d801f06b2) (w 0x7a0e1c4130ec5 0x7e228813b1432 0x4ee1fe841d10fd 0x140f080b9113d))) (q (q (w 0x5d415d82fb0022 0x460fd8666800b 0x7ec3708099084d 0x66e24289c70336) (w 0xffc1b58011084d 0x14a40cd8815157e 0x3ec43d854907fa 0x1a9c3d740118392)) (q (w 0xbcc48084e70337 0x143b387b90022 0x4ec0ba87c90aa2 0x1e4415d87850f7e) (w 0x117c23384630e2a 0x1600f84510f8e 0xd62008c3170c95 0x7c002801108be)))) (q (q (q (w 0x1600f800501da 0x2c1798243168d 0x2c188837a8023 0x4ee0028052803f) (w 0x12aa0ecc2ef0499 0xc7a0f0c00b03c6 0x1f421341e389ea 0x1409d87a483db)) (q (w 0x4ee0008772800b 0x1504002843514a6 0x80e0ed8b8c83f7 0x2c173817f01d5) (w 0x11441ac84610e22 0x7ec09d85830002 0x3ae00087a1000a 0xc3407d817f06b5))) (q (q (w 0x117c3c7413b8016 0x169c15241fb8f76 0x129c40e86810602 0x40fd420984a6) (w 0x40758b030f42 0x219450285f481d7 0x1efc2428489091e 0x84e1fe84070f0a)) (q (w 0x78440787070231 0x257444681cf00d2 0x89e005817f05ce 0x15141ca808d0ccd) (w 0x122424782130bea 0x101c3c287bf090a 0x2340b98176811b 0x3e411386e107da))))) (q (q (q (q (w 0x4c42af87a508a2 0x27a2046c88d02fe 0x234109c4271696 0x1144173817f12ba) (w 0x200a046c0050eee 0x17942bc88d50322 0x6462478a15071e 0x123c0c88501071d)) (q (w 0xc0427f81a68323 0x43435481cd0c82 0x1a0403080630b92 0x6442538a1f00be) (w 0x183c35186cd07c6 0x157c3c287bf0766 0x1e9425780b502d2 0x7a44dd8a648323))) (q (q (w 0xa3429a82630382 0x2c18680fb06e6 0x69c0c88766834f 0x23438a845708ca) (w 0x114400287770f4a 0x86c08a82228323 0x17cc42a85011396 0x73636686a30c1e)) (q (w 0xacc0e6848f136d 0x9cc13881a10556 0xecc35186cd0c06 0x5a43c287bf07c6) (w 0x73612987af016a 0x3ec14681c909a1 0x7343b38223861a 0x1194002877708a2)))) (q (q (q (w 0x644046871508ae 0x23607587a50dfa 0x1f220c8c1c90f71 0xb32046c0eb011a) (w 0x177c00d86610bfa 0x123c50a80f307de 0x736005845d090a 0x13fc340886d07dd)) (q (w 0x1ee40e68209094e 0x157c3c287bf000a 0xf8c2578461017a 0x7640e787de839b) (w 0x110c0e681730dc2 0x143bb817f05ce 0x1e4423087150dfa 0x2c07587a5011a))) (q (q (w 0x7340d38766839b 0x3ac002877708a2 0x1ebc1a781be834f 0x4a40a58574837f) (w 0x18ec0df414b8aba 0x123c50b8629020e 0x1efc20e849d093e 0x6fe3d7845d0f0a)) (q (w 0x13fc34081070c81 0x41e05e8209094e 0x199c03480810ca9 0x71411985050316) (w 0x52c0f480890f72 0xb9c22881e1101e 0x1e94230871502fe 0x2c3bb86e1039e))))))) (q (q (q (q (q (q (w 0x6fc1f1810702e6 0x157c3c287bf111a 0x118438a845d08a6 0x2063d787a5000a) (w 0x77c0a5822b0495 0xb9c242817f01f6 0xe241cf41078016 0x174414880706e2)) (q (w 0x287c33b867500c2 0x1efc05e83e3094e 0x1b820a5c7af0f22 0x52c0b1817303ca) (w 0x11440408767020e 0x1e44230871508ba 0x69c00287770f4a 0x1f24075808d0dfa))) (q (q (w 0x40c360408181d6 0x7cc00e843d0d52 0x1a9c3d784e700b2 0x154422a82530f72) (w 0x285c247849f093a 0x1e142318a150bca 0x4ec3b340598f7e 0x143bb8059011b)) (q (w 0x1f4202cc4670e2a 0x201c4ba88330046 0x154433b86750fda 0x40e35387b88047) (w 0x1ad411988070e65 0x223c4e88089038a 0x2640b582ab131a 0x1ebc3dc800b039e)))) (q (q (q (w 0x8c52286e10206 0x1efc002877708a2 0x1c5422a84630f0a 0x1ddc02c808d08ce) (w 0x1f1c2338715000a 0x1e9404086fd0b0a 0x1aa4088405981d6 0x65a046c8490103)) (q (w 0x5fc49a807d00de 0x5fc0ef41078016 0x52e2a28abe8277 0x16607580590f91) (w 0x2c4c881b1060d 0x1e441fe887e81d7 0x49a0b5c101083a 0x118438a818905ce))) (q (q (w 0x1ddc3d2845102d6 0x5ae3e38059000a 0x1bd40c48a6100b1 0x117c23387910e2a) (w 0x40420e87a502d6 0x79c002877700b2 0x1600280590202 0xc0410d81150bd1)) (q (w 0x163c13884e90a02 0x43426f8061019a 0x1b3430185c90226 0x1a0433d860f0d46) (w 0x141f188f90766 0x2d40b487850f7e 0x1bf438a87c904a6 0x1a9c11140598f4a))))) (q (q (q (q (w 0x1663dc80590ece 0x2afc04c848502ed 0xb9c0bf895d0426 0x2662a2847d07fa) (w 0x2640b982490dc1 0x1e9423e82e70f72 0x1f403788448133 0x22c0af89d7021b)) (q (w 0xdf2045c1cf02fe 0xde42d388290be2 0x19dc318848f01a2 0x12a410486d70d02) (w 0xd2c2114115817a 0x220c340867709fe 0x45605e88f9022a 0x1bc0c581291285))) (q (q (w 0x5fc079808b0292 0x1be005880f039e 0x169c40382a50fad 0x14743408675041a) (w 0x22e129876f0942 0x5cc37081e100dd 0xb9c3c28443022a 0xf8c04584850f72)) (q (w 0x1bf404c8791017a 0xc5c02c81310abe 0x1be00287bf0f4a 0x5cc37081cf0219) (w 0x1bc08a80f308ee 0xf8c04584850886 0xc5c3c287bf000a 0x2f43d2855f0262)))) (q (q (q (w 0x1bf402c80990f22 0x1be3e4800b0f72 0x7e0d88241003d 0x1d9c2a481330275) (w 0x1be02c806f0117 0x166442488bb0101 0xb142e4820d0006 0x230c3408675056a)) (q (w 0x1efc2a883e311f2 0xb4c37040038f0a 0x142c2800302e6 0x1e9403787c700b2) (w 0x22c3e4800b0dfa 0x994197400380b2 0x3ec1868059851a 0x2c02c406f8016))) (q (q (w 0x243c1f2893c80b3 0x185413540818dc2 0x137c06680610b1e 0x5d436b80a30226) (w 0x1a042e4862507c6 0x3440ea408b91f6 0x2e43e482fb15aa 0x23ec34086250c22)) (q (w 0x1e943bb808b02ea 0x1bf400287bf0f0a 0x27c24a408b8006 0x1b5c0898215053e) (w 0x2b640a3813d064a 0x2660ba82b9016a 0x4640ed82db0401 0x22340f083a30932)))))) (q (q (q (q (q (w 0x27e005817d08fa 0x26c04f888b0f8d 0x1efc0ee85890b1e 0x1a0431281750f0a) (w 0x1e9447d86770fda 0x1843e480050eee 0x20436b81130076 0x175404c871502ea)) (q (w 0x1a0431285c90b4e 0x1e943bb83e311f6 0x20600287bf0f0a 0x186204dc1030f5d) (w 0x11602e8111008a 0x1142c781dd0f91 0x5d404080b90152 0x1a0431285c90ece))) (q (q (w 0x1e143d2877711f6 0x63a022c0050f7e 0x44c01d80a10a4a 0x220c25e840d1216) (w 0x20a40228791017a 0x1a0433b85c90b4e 0x5d400283e311f6 0xc04587a50eee)) (q (w 0x1d4c39440038dfa 0x1a040a38ad9094a 0x171c2e4886f0c46 0xee15c81750b82) (w 0x203a022c00b03d1 0x2c482405d8016 0x22e00582da8103 0x244a04fc00b1319)))) (q (q (q (w 0x2c4dd40a18016 0x2a6005826c8147 0xa7205cc00b0401 0x2c56540cd8016) (w 0x436005831081e7 0x3f2088c00b0955 0x2c0ae40fd8016 0x456005812a8227)) (q (w 0x1aa08cc00b0541 0x1bd42d1400b8016 0x40420e879100d7 0x6a2094c0030eee) (w 0x5040fa81ab0686 0x1d5a095c25304ea 0xb0c15981ab091e 0x103428e83f50256))) (q (q (w 0x169c2ea8829100e 0xd2c34086770cea 0xf8c44184a906a2 0x1a9c452412b8186) (w 0xcb407981af036e 0x224383896e81e7 0x24407980a3061e 0x1b8403981cf01d2)) (q (w 0x1d9c095816302da 0xc3c287bf000a 0x24625787a50e2a 0x3bc0c1801f0501) (w 0x1f2200fc0030a92 0x1ddc094801f0122 0x1942fc85aa8123 0x163201fc03f034a))))) (q (q (q (q (w 0x12ec28d82b3027e 0x122401f8afd04ea 0x107425083990902 0x94c00181010f0a) (w 0x193440386570b4e 0x20a433b869f0d1a 0x18dc37883e3124e 0x30c002890b0ca6)) (q (w 0x2443e487af069e 0x1c54094801f0ece 0x21200fc7a50eee 0xff41e784030512) (w 0xf3c2018a12807f 0x40437a83fd0a8a 0x1aa032c0e9083a 0x1ae0018101083a))) (q (q (w 0x1f1c00280170135 0x1ddc03587910f92 0xfc032401f803e 0x1f1c3c880e90dea) (w 0x1efc20e80ad002a 0xae40b780030202 0x7c38a87c90a8a 0x8f200ac7b90f4a)) (q (w 0x249421387910dea 0x40420e836306de 0x10cc08484c6807f 0xa4c4448539007e) (w 0x7243d780f5051a 0x543b380ef0d4e 0x1c540b78003000a 0x1ee42a287a5003e)))) (q (q (q (w 0x7e02e8330802b 0x20412081b1013e 0x1c4260403f8b0a 0x199c1b58433080a) (w 0x1ddc3dc8545138e 0x11fc09340658006 0x624173888d00ca 0xfc00180150eee)) (q (w 0xc00a87770312 0x11201fc00301d2 0x196101808b028a 0x22c0e381ad00fd) (w 0x19603e820300ca 0x1b843b382fb03f1 0x142518073021e 0x45a035c7b90006))) (q (q (w 0x1ac001801502f6 0x3a43d2803f0f92 0x1d4444140038006 0x1e3c00ac3e3069e) (w 0x28201fc7ab05ae 0x59413886dd0556 0x1b9c32b85c90b4e 0x1bdc3c5870d0f3e)) (q (w 0x412982d7007e 0x74c146403f8b06 0x3ec186806f00d7 0x1d7c00a876080df) (w 0x401f806f0eba 0x160c256843505ae 0x7a00ac0010ee6 0x7e040817f0362)))))))) (q (q (q (q (q (q (w 0xfe3b982e70b06 0xe2200ac0150002 0x1be4206869d11de 0x17244148807052e) (w 0x1a0433b86750c4a 0x1e0444184a90696 0x10d434a406f87c6 0x5d4037407d8006)) (q (w 0x437c806f817a 0x1e84001800500fa 0x543de80030002 0x560018001000a) (w 0x2ec03ec4ad0f55 0x1e3c03fc0010f76 0x540018001086a 0x1ef400180010f42))) (q (q (w 0x282a00ac0030002 0x1b7c1c68051005a 0x2864214809302c6 0x8d424288f90bfe) (w 0x1afc21887f10cfa 0xff42a8876509ce 0x1ef43dd87ab07c6 0x12b42a080010f1e)) (q (w 0x1462a08a53005b 0x294c000807f0f79 0xc00a80510a82 0xc00086f9000a) (w 0x1c441fe886880a3 0x17243c086250132 0x1a042d385d507c6 0xb400087b511f6)))) (q (q (q (w 0x1dcc3de806f0f1e 0x5400180050002 0xc00086f900a2 0x1e3a002c00300a6) (w 0x563de87ab002e 0x1c421c80e90239 0xe001800501b6 0x8b2002c2b9082d)) (q (w 0x62c35a80690802 0x8cc27e85050752 0xaac04f81c50112 0x5fc37081cf0666) (w 0x177401182f3148a 0x12343df878501aa 0x1e6c3dc812d0f22 0x19d452240238006))) (q (q (w 0x1d9c07e82310dc2 0x118c23387150046 0xe43e3858508aa 0x1f2424684410f72) (w 0x8e37e80030f36 0x1e92016c1430225 0x1f1a011c7770046 0xe6001879b08d6)) (q (w 0x59c05a80c50ef5 0x20c40ee40518576 0x17dc237816700a2 0xc28f879a80a3) (w 0x5d441181dc80df 0x1462fb805107c6 0x1e9203fc4630f49 0x1bc03f805108aa))))) (q (q (q (q (w 0xe437e87bf0f0a 0x1bf42d087c90046 0x17aa028c0230072 0x109420f80410a4a) (w 0x1e141b283d9078a 0x240c4ca80030f36 0x1b2436587ed1156 0x124c11788330d8e)) (q (w 0xaec2a8805109fe 0x1efc3c280230072 0xc3cd87c90dfa 0x19f459487a48047) (w 0x15442b280418d7e 0x1e6c01187c90072 0x1a7c28a40518006 0x1ad435e8807077e))) (q (q (w 0x1e1404d84e712e6 0x1544011879b0f7e 0xb1415a80030f92 0x1582028c03900a2) (w 0x1f242a884ed0082 0xe401180030f36 0x67c43a404180a2 0x185c2e5839d0246)) (q (w 0x3540698303175a 0x1fe43e88221053e 0x1f84403863f081e 0x1e1436086b50b4e) (w 0xfe424885510f7e 0x66a028c0030f36 0x8c37e80510eca 0x1043e487b90072)))) (q (q (q (w 0x19f447d87a48083 0x1f2415d88e30d7e 0x10437e80390046 0x196401083da8047) (w 0x1824307886f0b8e 0x5d415c86d88043 0x11d414a8a448073 0x5fc04f832c8083)) (q (w 0xfec38e844880a3 0x1d9c280827104de 0x8c41d487ff0842 0x1a0433a85a70fc2) (w 0x1ee44b184a706ce 0x1e6c3c287c9091a 0x12da037c3e30006 0x1efc35387af034a))) (q (q (w 0x1eba03fc0030f36 0x1fc10f4085843e 0x108402f85010a42 0x201c1d4868d081e) (w 0x9c42fd86010fc2 0x1ee43c286a70f5e 0x1e6c1b282530f92 0x1a44462408b8006)) (q (w 0x276c5a281a50346 0x17c280858d0a42 0x1124207842108b2 0x2463f088070752) (w 0xc0417f8b450cb9 0x12dc06487fd07f6 0x2ca401281a1026e 0x17ec33a868704de)))))) (q (q (q (q (q (w 0x22c08187af0122 0x1efc3c2836506ce 0x8c5e883770202 0x94c001879b0f92) (w 0x9bc01e83b6804b 0xa2c08187af06fe 0x169c31b830105fe 0x198c32f87fd0c22)) (q (w 0x1efc1298025084a 0x1e6c3e48bd107c6 0x9143b340258006 0x1bc3dc8023004a) (w 0xc9c05c40258eee 0x28fa01ec32b0482 0x1be23382a70fde 0x20400f8241013d))) (q (q (w 0x16140378715003f 0xc3cd855f091a 0x2060d8804480df 0x94037c06f0f91) (w 0x29342b240258eee 0x19dc33a87ed0fc2 0x904051408b947e 0x14aa048c331066a)) (q (w 0x201c46281cb00be 0x19d430885a70056 0x26639686810cee 0x1b8204fc0730895) (w 0x28c108809f0132 0x32c3df8785065a 0x3643e487c717a2 0x8c001879b0306)))) (q (q (q (w 0x146427585908133 0xac34f85010b1e 0xa6433b867b0d56 0x1b84022872d02da) (w 0x8d40e782410362 0x27e1f187bf0f0a 0xeea050c073022d 0x207401588070a02)) (q (w 0x1cb40b686770cea 0x1740f580a10dc2 0x1c5404f809905e6 0xf8c5e887bf0f0a) (w 0x1ebc0c180d901ae 0x1e6c3e487b90d4e 0x26600180230196 0xb9c23e895d049d))) (q (q (w 0x32c01181830132 0x26600187c70986 0x1ee404c81d70ecd 0x1bc01287770196) (w 0xefc33a40258eee 0x119422b84a70bee 0xf8c246813909d2 0x115c18081208133)) (q (w 0xb0c04c813908ca 0x2661f1848d0566 0x1a9c01a8b0d0a65 0x2e5c1274035829a) (w 0x2b601a802312ba 0x114404c87150312 0x1ddc01187bf0f0a 0x8743c880250556))))) (q (q (w 0x1f24001879b0f72 0x1fc35380848133 0x7fc21083010a42 0xefc3dc87850d86) (w 0x1e6c403848d00be 0x2cfa03fc7e10006 0xbcc01585810ed2 0x27c050832d0dc2)) (q (w 0xaac3df87850e2a 0x123402f826908b2 0x1a9c05887af0306 0x19dc3ec807f0196) (w 0x1ee433a87e1100e 0x941f180230eee 0x264594867b0d3e 0xae001879b0f92)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,1761333),(2,96718751479049957876867101),(5,1107991623890296884),(6,14631420108),(8,1000329907432677502560640704575),(9,106115556941876),(10,1035953272848883804),(11,572025878931538005),(12,100609676443681),(14,4686022493255762370607),(15,17181450397),(16,423328878627360956931023154373296054804502),(17,16644243509),(18,1116946038197289013),(19,12953264180),(21,76473708378300727716929589),(22,549703715124119273019653890189),(23,118761685901447),(25,16979255381),(26,626467483462011926451460481157),(28,240188780588150949056281255958),(29,46691709480437441972014520205010247705),(30,1139531664957251745),(31,1139547610358718528),(32,436900842579345425),(33,2576140871672402891056360156561430),(34,12483674284),(35,10268778548),(38,118209782014004),(39,74356907868116821017157684),(40,869299193499730077),(41,2039904),(42,126458401448087),(43,7305658333200229924999),(44,77380587377136758183821462),(46,12953575596),(47,1720444882952609847),(50,9334773163558807076997),(51,12282290311),(52,9799082121),(53,104465887010966),(54,75567051163834217292546180),(55,1116998818849366069),(56,10268852361),(57,10268844169),(59,1589840495839584348),(60,4624914313992080881010612069916697),(61,1121521665970970756),(62,16711991396),(64,106115355779246),(69,37782510954696409709248534),(70,983009018435182895615164170244),(71,8191286718315256561814),(72,1153060605781328032),(73,1121518367436087502),(74,16711688345),(77,2031716),(78,25388807397082652425232390),(81,139101174472878),(82,118208037281844),(83,7140250064340820585500926894383129),(84,139100905914420),(85,1153060608130375893),(86,5132063717806941775382357044600885),(93,572025878931578965),(99,38386973832974677137874972),(102,97868213100596),(110,767606847874518221259964350482),(111,118757994471575),(112,1589839394717007908),(113,9335178530961013350561),(114,9150080509851571044384),(117,9445602265483015618717),(118,16913473660),(120,139100503253044),(123,16711352344),(126,1153027619761135761),(129,2031845),(130,1139516821147459636),(131,990898031430869125),(133,84626762872026988114264072),(134,12819292332),(136,1139531663682019473),(138,9076667379610039926836),(140,140750441553972),(143,1108004267871174809),(146,21103644608692306741739965123565690905),(154,869299194304897169),(165,1040453574143393927),(170,262470492037476332793661702193),(171,9445872513899270996140),(172,97864924012605),(173,999920074092650643),(184,547233879785268492816664821893),(188,3579078225696647258134),(195,8117490733720444018833),(200,16644497575),(201,41210753650709440503178572640079314969),(202,436896997912608776),(204,11843381705806361255968),(217,30528956027997583424258065),(218,95118292983860),(219,96768164659336),(220,4685909887871848267808),(221,1026915284114505781),(224,12282355879),(225,569507428881833149918257324052),(226,15503581351),(228,15503646887),(231,12953460881),(232,1035927981531652230),(237,11879702673),(238,122113314269300151913193504),(241,38387896201692564689485856),(243,16710631448),(246,707145415577936006),(247,9261265442881156563076),(248,16845865012),(253,1135033564162433117),(254,12617809972),(258,16040902862),(259,12282388532),(261,2064508),(263,76472122102469014796402828),(267,12550823988),(268,139100905775156),(270,572010484829167671),(271,7220787912409933663549492291813412),(272,1720444885033271343),(274,936844940499099788),(276,549703412929526327364786765966),(280,15238051037011849756759),(285,12617924660),(286,118757524684933),(287,9445872513898733871156),(288,12953460911),(291,96),(300,69952773377026010453851045877095014422),(301,1711436584052023349),(302,135252212367412),(304,12282265652),(307,968374536339898420),(316,563005485268787285),(317,435607954788752551008007783663477574541318),(318,77682819070744941636558900),(319,1153060607123234868),(322,1153060606586691772),(323,12617965620),(324,139103053717710),(330,2892057),(337,4516380041379105864276142906638129327247818784),(340,569517405508717467290722959412),(359,307041168527758110209454997532),(362,16577429556),(364,12617670708),(370,9445872497405053116589),(373,139099228053556),(374,139102516387892),(378,139098758209588),(380,1585320401457242144),(386,1139494274447351832),(400,11806208975238779371537),(412,106113879220276),(413,38386973832963681350492182),(427,778587062603543563924094323620244463963240719766211731476),(428,1736788),(430,139103657705684),(432,125358017388676),(436,15089999660526313381934),(438,11806488200064608182289),(443,8322211925),(448,1135023664799686749),(453,9445854480808056922164),(456,16711860310),(457,1753174),(459,56497869158019043824793587025449263124),(461,1711436586065436741),(464,46525130010744942251767831228198420505),(467,139101174472756),(469,1040432131183263807),(471,136349240926345),(472,15237582622516415488022),(473,71282427402458384661454701247846359060),(474,1026939476591927461),(480,138553297854620),(486,7637744768020833730696),(488,11363757335096324431892),(495,423386195876323335),(496,1585320400853245984),(502,1712272),(521,38385793097221177249865748),(525,2576106205723566224386490624090137),(531,9798992004),(533,4612122919274396909628),(534,139101174382644),(547,436896997912608790),(550,1139548704904274066),(551,1878056576125411364),(564,3579051193655737163796),(569,139104932774100),(571,1139547059999326365),(577,12617556020),(589,11611185204),(598,2040037),(603,881516675039932465394288345092),(604,107605171299158485925003268),(609,139104865665236),(610,106115154362503),(621,8032705751221024314995692940820509),(624,38386973832963681350451225),(643,119311374647321),(644,118211795779737),(665,76473782489599975722582173),(702,4612235510914549817373),(710,32946955232168386186657838),(711,1823994134176776196),(712,1819512527466643500),(713,30528956027997586645581844),(717,15385071001765033975876),(719,14094442976435948740702),(723,3547445),(732,3186967),(737,3449113),(740,3547417),(761,262470492037476332793191841836),(763,14942340130748496445506),(767,1585320401322582033),(776,3547447),(786,3547457),(808,37782510923150869070585881),(830,3514721),(831,38388006895679900456771609),(833,9445872513899271258316),(834,29319661129369800717606937),(836,1010196854899879905402200621122),(842,16711843924),(847,3481969),(851,1892581),(860,1139529467276009619),(865,15237582613719651172374),(866,56826646987983072070380302455355416580),(887,2251609936497299083896645445173292),(888,180326417072136),(899,62568921720526574835605640),(909,16712130614),(912,3579051200253008257049),(915,2039934),(925,3579082725450399875080),(936,1035913686403522593),(937,1585320400316006429),(940,122113314174702019078783005),(946,1711437685778587740),(959,4686036004055584063548),(964,140754200223957),(992,1315079681447600149),(1000,1720444885033271358),(1004,3416421),(1006,84628017354219986402648089),(1008,3383639),(1010,3383607),(1014,3416445),(1017,38388006945224996063715360),(1018,37783433323428041827393568),(1020,1540282755445891091),(1027,3383679),(1028,1441205211435089937),(1030,1002816059063645395572853194758),(1032,1139547609419489463),(1037,3137889),(1041,1445708813008764960),(1043,1603336998251692068),(1044,3416405),(1050,1585335794821341216),(1053,126),(1055,14093884496543291547703),(1056,14093884498192558989367),(1065,38388006895679900658098201),(1068,140754200232119),(1074,9076798001593970188423),(1085,117110270566547),(1091,1720444883154198590),(1094,139102919516317),(1106,1035932929870848134),(1110,3449161),(1111,3579091732649654616072),(1116,38388006895683750760792096),(1119,38388006895683748747452445),(1121,37783433305410893599178784),(1123,106115154288692),(1127,4685909893919564873760),(1128,11806488200064608370720),(1136,29319919527919614054105110),(1141,29319919527907518889558048),(1150,37783433305411993916112928),(1152,37783433354935644885319712),(1156,1585320401456857105),(1178,8117414157133615865989),(1186,1585320401322909713),(1192,436900845264027665),(1195,1261037034869563397),(1207,7600851279873414643848),(1208,972861642219069576),(1209,1711436586065633372),(1210,1711436586065240109),(1218,1396149973036507155),(1231,12987079838376621506589),(1235,12987079838376621940768),(1244,74962477438447873416175748),(1248,1135032458745126981),(1249,38386973864499874327928857),(1253,14094708658021262041135),(1285,1026939476592181380),(1290,122408425186410819356295234),(1292,136903963369685),(1295,29319919473846178935898120),(1299,1040435979809603750),(1300,38387896273767753061204000),(1306,130307430326404),(1310,140754200223897),(1312,37783433354953239218618397),(1313,37783433354953239218593817),(1327,309514329740872988338164072470),(1335,262470492037476332790507159556),(1361,118757793144968),(1371,67),(1378,115457101809195093984813111),(1382,1153060607593439420),(1394,972885831676248197),(1425,38387453493357689371549721),(1428,1585336894333091927),(1475,88520953921552),(1486,1585320401457127441),(1494,32038895686787773938122796),(1500,1116978479696093205),(1510,1116971878934913049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711032 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x60c015847d0159 0x9415587770046 0x1e6c3dc821d0f22 0x1f1a015c7c90006) (w 0xae3bb802b00de 0x14cc01a85351371 0xd62a381c90986 0xd42c280eb0661)) (q (w 0x11440b181390e2a 0x8c433a8b29094e 0xaac1f187b90d4e 0x1d9c3cd87c9091a) (w 0x943bb80230056 0x208c00240258006 0x56c213402b82de 0x25bc1e383c900ae))) (q (q (w 0x1940ed81c5012e 0x444044818100e6 0x1b84015871508fa 0xcec4a887b90196) (w 0xbec246802307c6 0x1e6c3e384c30f92 0x29ba01ac0250006 0x6641ee80bf0aae)) (q (w 0x14015841303c6 0xbec246816f0572 0x1619d80d901ae 0xf4413780d90139) (w 0x1b3c06385a70676 0xd415d8ac5117e 0x8c080825305f6 0x1e6c3e4848d004a)))) (q (q (q (w 0x8c433a40358006 0xf8c246816f094e 0x1cc073811680cb 0x19d45ce86e1170e) (w 0x1e6c3dc848d0462 0x9401187b900ca 0x1e6c01a87670f92 0x230a011c7a50006)) (q (w 0x154438882c708ce 0x8c00083e301da 0xd60b18247004b 0x1c643d486510ed5) (w 0xd437f87cb0f3a 0x12b401140358006 0x79c06a876280cb 0x10641f884210002))) (q (q (w 0x123425386750fc2 0xc1c883171076 0x23a037c02307c6 0x4bc07f81d1114a) (w 0xd842ae8009000e 0x1d8a004c683001a 0x172400081e70fba 0x123425380738d02)) (q (w 0x1bfa042c31700ff 0x214047c76b0d0a 0x400482850556 0x160c001839102c6) (w 0xb940dd40098046 0x240db803706c2 0x160c055816300de 0x1c441f18023007a))))) (q (q (q (q (w 0xe42004c0230002 0x23c011800300fe 0xe4420c8acd0556 0x58201bc0230006) (w 0x12c024805d089a 0x1d417280e3001e 0xdc0188361146a 0x41f187110012)) (q (w 0x8c2c1831702c6 0x3e03984a88013 0x114421f80650011 0x91c1f18711001e) (w 0xc01a83910002 0x8c0b1818d062e 0x14d41c386828013 0x704119828f040a))) (q (q (w 0xcbc02c80a3029e 0x162007c30d007a 0x18c085403180d6 0xf5427e83b10dfe) (w 0xc40658055029e 0x12a434086750b92 0x12b400784510512 0x160c18681630002)) (q (w 0xc1c887110a86 0x3e1f180230002 0x3c012c0250f79 0x91c0b180230002) (w 0xfb40c6843f0012 0xc01180010dbe 0x18c05a8a1e8013 0x1c441f1807f0dfe)))) (q (q (q (w 0xc5c0b18391048e 0x8c00086df031a 0x3e00484850006 0xc601185830061) (w 0xd601180010049 0x54c00780310f42 0x40c6800902a2 0x614004c1630046)) (q (w 0xc605a81c2801f 0xc437d80050dd9 0x1c443de8ab70ee6 0x40018391048e) (w 0x58c00780058046 0x23ac4068010801f 0x1ed409284650076 0xae42a180010f02))) (q (q (w 0xe406980cf0196 0x1dcc008c6f9091a 0x614018c7bd0002 0x240b180010e22) (w 0x8c0018391001e 0x1fa004c02300a6 0xe44388816307c6 0x204418b80010006)) (q (w 0x43de80090046 0x400840098046 0x240188004801f 0xe440b180010e22) (w 0x8c02980230006 0x1401a8246800b 0x10ec3c7400582c6 0x8f403640098002)))))) (q (q (q (q (q (w 0x201c190859f05e6 0x19d436f80e70c4a 0x129c0c087630d02 0x58c1f1835d0056) (w 0x2543b982b9091a 0xcc00480010e22 0x140018393048e 0x1c9c01140058046)) (q (w 0x58c1238035000a 0x160c1868090800b 0x1f743b1800f0ee6 0xc1425386810b92) (w 0xe44246800107c6 0x143a880230006 0x1ef401180010e22 0x8a007c0230002))) (q (q (w 0x3c123401180a6 0x1d440118001004a 0x3e12380230002 0xac3b1871b023d) (w 0x1234011800107c6 0x243b980030726 0xcc01180950002 0x1c4439380030726)) (q (w 0x5bc01a80230002 0x25412387110ee6 0x8c0008005001e 0x40018798800b) (w 0xfc3dd40098046 0x3e01180050002 0x7743fc89570b1d 0x19d431285c90fc2)))) (q (q (q (w 0x12341ef84a70d02 0x1e043de83e302ea 0x2a8a012c0010f6a 0x1be421d86b900e2) (w 0x43d087bb004a 0xc0118391000a 0x37c08d400f801e 0x1e4a015c43b02f6)) (q (w 0xc61c8837708e6 0xe00780030046 0xf2c1e9802d0449 0xa2c0de8233040a) (w 0x10ac04584630042 0x4d402882ab0112 0xbcc36f817f039e 0x94c06a867f0082))) (q (q (w 0xf8c24687b50f02 0x109c03384c4801f 0x115412d402190f6 0x8843e88bad0d8a) (w 0x1f8440389750736 0x22bc33b86750fda 0x5cc0318909032a 0xb61f1848d0aa2)) (q (w 0x73c083806902e1 0xcc01686de8067 0x1d8c43d80210036 0x1ed43d08773001e) (w 0x1401180010f02 0x8c39380030012 0x240128022801f 0x1be2007c011001e))))) (q (q (q (q (w 0x3c01180010056 0x403e4005800a 0x1e3a008c023001f 0x2400887a104f2) (w 0x8c0008003000a 0x2adc0b483b28007 0x18401486f0800b 0x4624c88648013)) (q (w 0x17da00dc2410101 0x1d4c4cf8a1505f2 0x148410f402182de 0x9623186888047) (w 0xc51e854104f9 0xae25681028053 0x412016c0030671 0x269c1d040338006))) (q (q (w 0x188c2e1867d07c2 0x7f201ac1750c42 0xc0da40378006 0xee001823a8073) (w 0x85a01ec003040d 0xc1d3403f8006 0x12600182188083 0x972025c003047d)) (q (w 0xc13040518006 0x15600180a880a7 0xa1a02cc0030149 0xc16740618006) (w 0x19600180cc80c7 0xb52035c0030551 0xc13f406d8006 0x1c600182d880df)))) (q (q (q (w 0xbd2039c00305d5 0xc17640758006 0x1fe00184b880fb 0x99a040c0030229) (w 0xc46340858006 0x22e00181188113 0x9a009c0030025 0xc21640278006)) (q (w 0x24600181f0811f 0x62027c003009d 0xc24d40198006 0x25e001838a812b) (w 0x120a023c003008d 0xc07840998006 0x27e00187c0813b 0x2a026c0030099))) (q (q (w 0x4c01d40038006 0x19d41cb84a88017 0x282a050c5bf0c9a 0x142421b80e915ca) (w 0x28e37e802b07fa 0x29641a82a30b21 0x1d4c059808d09b5 0x164c2867d000a)) (q (w 0x14607d854900a1 0x1d6413d82950041 0x170c002408d82ea 0x187431086230fca) (w 0x19e40688258800b 0x8e411b8021011a 0xbec00288d10eb2 0x1dc052400582ea))))))) (q (q (q (q (q (q (w 0xda415882bf004a 0x15442738901003a 0x1438a806f0f8e 0x28c0ba83e30372) (w 0x1d9c3df87af05f6 0x1e440158ab70b12 0x1443bb87a50f36 0x16e42ed401d8f36)) (q (w 0xfdc0fb809f01ba 0x10442cd844f0a4a 0x861a788290816 0x82012c5df00fd) (w 0x8634086770c22 0x1cc048809502ad 0x12a2037c02b0092 0x1c54230816f0042))) (q (q (w 0xf8c2c4820b00de 0xbec3d7801d0176 0x8601587a50ece 0x166c2c784b10049) (w 0x2bc02d87d9089e 0x6cc39d86770182 0x5bc23083e5128a 0x206c02f4025869e)) (q (w 0x24d40f7405b894e 0xf32025c0490096 0x12c23b802f03da 0xebc0be805b090a) (w 0x8e411b86e100c6 0xc8c18f8809046a 0x1f1c0dc803500b2 0x110c05d83e30b12)))) (q (q (q (w 0x1efc55b84070262 0x1d9c08082fb0f5e 0x12e01587a502ea 0x270c0ba83570835) (w 0x19f4053405f85f6 0x188431188290b86 0xd5423440638c3e 0x18c19189cb0be6)) (q (w 0x201c02f82af057a 0x270c24780a10fca 0x12c38a8bb908c2 0x840808175119e) (w 0x1efc3d787a505f6 0xac55b801d0ece 0xe4086401d8eee 0x3ec02c8291084e))) (q (q (w 0x6440424021807a 0x763cd801d01f6 0x4c0bf805d0659 0xfc02282410073) (w 0xb400980950076 0x12e04c8426808b 0xfc047405980e2 0x1afc33e85fe807f)) (q (w 0x119c04589730dc2 0x1ebc2c2801f0e2a 0x1f1c2a880270dfa 0x7e00e802b0f4a) (w 0xe40418095041d 0x2234017801b001a 0x1f401384430066 0x1e6c02080750096))))) (q (q (q (q (w 0x42006c01f003a 0x461fe828900da 0x440b481930f71 0x52c3dc401180b2) (w 0xff402c8011090a 0x4601386fd0082 0x1e441f1834f0e41 0x1e6c3d287af0022)) (q (w 0x7400f80270dfa 0x36015800d0e2a 0x462a0804d0041 0x154447e82ab0075) (w 0x1eb403c401d807a 0x2ec1ac401f8056 0x1eec07b8773003e 0x1e2451e87630002))) (q (q (w 0x7e1c880010022 0xe0400080150415 0xe4400f87890056 0x43d0800d0b0e) (w 0xa407b401f801a 0x1ed400287108043 0x1d8c03e80010042 0x341c88ab70002)) (q (w 0xe4400080510ee6 0x13a002c00d003e 0x15a010c5410872 0xf1c1e487070452) (w 0x5f4043806b12de 0x3e436f823500d2 0x6e401a836d11a2 0x1e3c17d817507c6)))) (q (q (q (w 0x43da87630df2 0x12c0108011156e 0x7c1c8804900ea 0x43b98005001a) (w 0x3a44b84011801a 0x10e401280470dbe 0x2adc37c87110f1e 0xe44002800f0002)) (q (w 0x164a00fc011001a 0x1c443c78461016e 0x400f817507c6 0x440068005001e) (w 0x1e8400680010ee6 0x24a002c00d0002 0x1ea008ca190782 0x5c3dd401f8056))) (q (q (w 0x7c1ac81fb0f56 0x4c038804b000e 0xac00680050002 0x15442738a40800f) (w 0x1eac3dd87110ea2 0x9c0008011090a 0xac003800d000a 0x4e01380f68023)) (q (w 0x1e4c4e087210e2d 0xf8c00980150056 0x400380110702 0x1e84015800d000a) (w 0xda003c00d0002 0x6c197805d012a 0x1c2c18041007e 0x341c88005001a)))))) (q (q (q (q (q (w 0x19c02a8058800b 0x43451340078382 0x434147400d8f72 0x72008c007013a) (w 0x424687630032 0x560f3869508be 0x1bba00bc0270df9 0x28a4470829b0592)) (q (w 0x5e452f87f51172 0x1544246816908ce 0xb41da800a8037 0xd340aa400b8056) (w 0x146c2c68519096a 0x201c34f883f110e 0x19dc33a867b0fb2 0x6e4253805b0a02))) (q (q (w 0x1c540b783e301ca 0x82c04d807d0f7e 0x1ddc17d8ab7091a 0x10c591401d800a) (w 0x12340ba80d509c2 0x1e4200fc2fb000a 0x760028377003a 0x1f1c003809d0019)) (q (w 0x3600e8767007a 0x1b8420c818706c1 0x2e7404c853b08a2 0x19f415581590eca) (w 0x1b343bf87150fda 0x210417d857d0d8e 0x1bf404d84e70eee 0x760158551091a)))) (q (q (q (w 0x1400e88530eed 0xeac3dc401d801a 0x70401d82ab0efe 0x15f401e871500ca) (w 0x26c27387770ece 0x1544002848d003a 0x8743c8401d801a 0x1d9c00c87f28043)) (q (w 0x26c27387770f22 0x1234006801d0042 0x32c361400d800a 0x11c253811d0cea) (w 0x1c4421d816f07c6 0x1424682fb0df2 0x82c3b9807d0002 0x1dca00cc00d0002))) (q (q (w 0x340008019003e 0x1d8c01e80108033 0x6407680010e36 0x10ec04b4011801a) (w 0x1dca00cc0010df2 0x4002801910a6 0x442af8587001a 0x442c8762803b)) (q (w 0x129c15580e0803f 0x14c1f1803b033a 0x1dcc0ba8763007a 0x64000848d001e) (w 0x442af8587003a 0x32008c00d000a 0x44002841d0062 0x1410e83588033))))) (q (q (q (q (w 0x141c00a401d8022 0x1420e801d003e 0x157c2c38011001a 0xd4c413400d8032) (w 0x22b425b84210012 0x19d433c87d90fc2 0x3541f184a70cee 0x1c540b487bf091a)) (q (w 0x1c262401180fa 0x10402c80110ece 0x1437e809b0f8e 0x8a008c00d004e) (w 0x12dc21083010012 0x1f643f086c3115a 0x16c33b86750cf2 0x5e41f18447094e))) (q (q (w 0x1ed403e87110ea2 0x2adc06a87bb0f56 0x4c0008027091a 0x27404040098056) (w 0x1c6c3dd8763000e 0x1400880010012 0x6c38a4007801a 0x1104005809b0f7e)) (q (w 0x5c06a8027083a 0x2adc002800d000e 0x22452187148013 0x2404d84e70ece) (w 0x34002848d002e 0x1c42004c0070aa2 0x3c2738a43008a 0x79c0008551091a)))) (q (q (w 0x140038009062e 0xddc1ac4007801a 0x1bf2004c007000a 0x2e013831703ce) (w 0x1c543f980fd1799 0x139c52187910ece 0x12342c280210136 0x2400585510abe)) (q (w 0x26002800d000e 0x182005c21d0f1d 0x2c38d87630006 0x3400380090002) (w 0x41d8247000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h51 h56 h58 h59 h64 h74 h79 h92 h100 h112 h116 h120 h122 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2711032 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1106 85),(R u121 Z2100 121),Z3568⟩,⟨Z288,(R (R (R Z1340 u74 74) u92 92) u122 122),(R Z2376 u112 112),Z3764⟩,⟨Z565,Z1571,(R u56 Z2815 56),(R Z3943 u20 20)⟩,⟨(R u79 Z808 79),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z3236 u59 59) u64 64),(R Z4089 u51 51)⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1144 21),(R (R Z2193 u44 44) u59 59),Z3616⟩,⟨(R u1 Z421 1),(R u21 Z1467 21),(R (R Z2456 u44 44) u64 64),Z3830⟩,⟨(R (R Z617 u74 74) u92 92),(R Z1630 u64 64),(R u57 Z2926 57),Z3986⟩,⟨Z901,(R u37 Z1915 37),Z3333,(R (R Z4134 u51 51) u112 112)⟩⟩,⟨⟨(R u1 Z99 1),Z1213,(R (R Z2274 u100 100) u112 112),Z3665⟩,⟨Z477,Z1516,Z2586,Z3879⟩,⟨Z697,(R u101 (R u65 Z1692 65) 101),(R u121 Z3028 121),(R (R Z4025 u20 20) u112 112)⟩,⟨Z967,(R u37 Z1972 37),Z3433,(R Z4157 u60 60)⟩⟩,⟨⟨(R u36 Z156 36),(R u121 Z1271 121),Z2342,Z3722⟩,⟨Z541,Z1539,(R u101 (R u85 Z2745 85) 101),(R Z3915 u60 60)⟩,⟨(R u79 Z776 79),(R Z1761 u100 100),(R (R Z3179 u58 58) u64 64),Z4057⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 Z2025 56),Z3500,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1110 85),Z2135,Z3574⟩,⟨(R u79 Z334 79),(R (R Z1364 u28 28) u59 59),Z2385,Z3776⟩,⟨(R Z586 u28 28),(R u79 Z1582 79),(R (R Z2854 u120 120) u127 127),Z3950⟩,⟨Z815,(R u101 Z1890 101),(R (R (R Z3315 u112 112) u120 120) u127 127),(R Z4102 u127 127)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1166 85),Z2217,Z3642⟩,⟨Z462,Z1496,(R (R Z2461 u44 44) u64 64),Z3835⟩,⟨(R u79 Z647 79),Z1648,(R u121 Z2935 121),(R Z4004 u51 51)⟩,⟨(R Z906 u20 20),(R u101 Z1936 101),Z3341,(R (R Z4140 u112 112) u127 127)⟩⟩,⟨⟨(R u65 Z115 65),Z1220,Z2299,Z3680⟩,⟨Z481,Z1520,(R u116 Z2675 116),Z3883⟩,⟨(R Z720 u74 74),Z1712,(R u121 Z3041 121),(R Z4029 u20 20)⟩,⟨Z971,(R u101 Z1986 101),Z3439,(R (R Z4166 u60 60) u127 127)⟩⟩,⟨⟨Z173,Z1293,Z2346,Z3739⟩,⟨(R u79 Z545 79),Z1543,(R u56 Z2765 56),(R Z3922 u20 20)⟩,⟨Z790,(R Z1791 u51 51),(R (R Z3184 u58 58) u64 64),Z4063⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u56 Z2031 56),Z3517,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1129,(R (R Z2143 u44 44) u58 58),Z3579⟩,⟨Z400,(R Z1390 u92 92),Z2394,Z3783⟩,⟨(R (R Z590 u28 28) u44 44),(R u79 Z1591 79),(R u56 Z2869 56),(R Z3954 u51 51)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1901 101),Z3321,(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1170 85),Z2221,Z3652⟩,⟨Z469,Z1504,Z2548,Z3866⟩,⟨Z671,(R Z1655 u92 92),(R u121 Z2939 121),(R Z4016 u127 127)⟩,⟨Z923,(R u101 Z1940 101),Z3375,Z4146⟩⟩,⟨⟨(R u65 Z127 65),Z1235,Z2329,Z3710⟩,⟨Z520,Z1527,(R (R u116 (R Z2694 u100 100) 116) u120 120),Z3895⟩,⟨(R u79 Z757 79),(R u36 Z1727 36),(R u57 Z3106 57),Z4034⟩,⟨Z988,(R u101 Z1997 101),Z3447,Z988⟩⟩,⟨⟨Z181,(R (R Z1311 u28 28) u58 58),Z2354,Z3752⟩,⟨(R u79 Z550 79),Z1550,Z2770,Z3927⟩,⟨Z794,(R Z1814 u100 100),(R Z3206 u122 122),Z4071⟩,⟨(R u21 Z1080 21),Z2064,Z3524,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1140 21),(R (R Z2168 u74 74) u122 122),Z3610⟩,⟨Z405,Z1447,(R u79 Z2426 79),Z3826⟩,⟨(R Z613 u74 74),Z1609,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3960 u127 127)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1907 37),Z3327,(R Z4126 u51 51)⟩⟩,⟨⟨Z88,(R u56 Z1197 56),Z2259,Z3658⟩,⟨Z473,Z1512,(R (R Z2565 u52 52) u58 58),Z3875⟩,⟨Z687,(R u37 (R u1 Z1666 1) 37),(R u121 Z2943 121),(R Z4020 u20 20)⟩,⟨Z932,(R u37 Z1961 37),Z3422,(R (R Z4151 u51 51) u60 60)⟩⟩,⟨⟨Z141,(R u57 Z1248 57),Z2335,Z3716⟩,⟨Z532,Z1533,(R u37 (R u21 Z2719 21) 37),Z3903⟩,⟨(R u79 Z772 79),Z1755,(R u57 Z3118 57),Z4050⟩,⟨(R u116 Z1034 116),(R u56 (R u36 Z2017 36) 56),Z3475,(R u116 Z1034 116)⟩⟩,⟨⟨Z258,(R (R Z1336 u92 92) u122 122),Z2372,Z3760⟩,⟨(R u79 Z556 79),Z1558,Z2799,(R Z3933 u51 51)⟩,⟨(R Z798 u15 15),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3231,Z4077⟩,⟨(R u21 Z1085 21),(R u57 Z2076 57),Z3546,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1107 85),(R u121 Z2102 121),Z3569⟩,⟨Z293,Z1341,(R Z2379 u112 112),Z3769⟩,⟨Z566,(R Z1574 u15 15),Z2826,Z3944⟩,⟨(R u79 Z809 79),(R u37 Z1879 37),Z3303,(R Z4090 u51 51)⟩⟩,⟨⟨(R u1 Z39 1),Z1154,(R (R Z2194 u44 44) u59 59),Z3618⟩,⟨(R u65 Z447 65),(R u85 Z1475 85),(R Z2457 u44 44),Z3831⟩,⟨(R (R Z639 u5 5) u15 15),(R (R Z1631 u28 28) u64 64),(R u57 Z2927 57),Z3992⟩,⟨Z902,(R u101 Z1933 101),Z3335,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z102 1),Z1214,(R (R Z2275 u100 100) u112 112),Z3666⟩,⟨Z478,Z1517,(R Z2592 u122 122),Z3880⟩,⟨Z705,(R u101 (R u65 Z1698 65) 101),(R u121 Z3029 121),(R Z4026 u20 20)⟩,⟨Z968,(R u37 Z1974 37),Z3434,Z4158⟩⟩,⟨⟨(R u36 Z159 36),(R u121 Z1274 121),Z2343,Z3724⟩,⟨Z542,Z1540,(R u101 (R u85 Z2746 85) 101),(R Z3917 u127 127)⟩,⟨Z777,Z1765,(R (R Z3180 u58 58) u64 64),(R Z4058 u51 51)⟩,⟨(R u85 Z1060 85),(R u56 (R u36 Z2028 36) 56),Z3501,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1111 85),(R (R Z2138 u44 44) u58 58),Z3575⟩,⟨(R u79 Z335 79),(R (R Z1365 u28 28) u59 59),Z2387,Z3778⟩,⟨(R Z587 u44 44),Z1584,(R (R Z2856 u120 120) u127 127),Z3951⟩,⟨Z817,(R u101 Z1891 101),Z3317,(R Z4115 u112 112)⟩⟩,⟨⟨Z61,(R u85 Z1167 85),Z2218,Z3645⟩,⟨Z463,Z1500,(R Z2511 u51 51),Z3840⟩,⟨(R u79 Z648 79),Z1652,(R u121 Z2936 121),Z4008⟩,⟨Z920,(R u101 Z1937 101),Z3351,(R Z4141 u51 51)⟩⟩,⟨⟨(R u65 Z116 65),Z1222,(R u101 Z2317 101),Z3684⟩,⟨Z512,Z1521,(R u116 Z2677 116),Z3884⟩,⟨Z721,(R u36 Z1723 36),(R u116 Z3095 116),(R (R Z4031 u20 20) u60 60)⟩,⟨Z972,(R u101 Z1987 101),Z3443,(R Z4167 u127 127)⟩⟩,⟨⟨Z175,Z1294,Z2348,Z3742⟩,⟨Z546,Z1544,(R u56 Z2766 56),Z3923⟩,⟨Z791,Z1808,Z3188,(R Z4064 u127 127)⟩,⟨Z1076,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3519,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1130 21),(R Z2164 u122 122),Z3598⟩,⟨Z401,(R Z1391 u92 92),Z2399,Z3816⟩,⟨(R (R Z591 u28 28) u44 44),(R u79 Z1596 79),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3955⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),Z3322,Z4122⟩⟩,⟨⟨(R u65 Z67 65),Z1180,Z2222,Z3653⟩,⟨Z470,Z1506,Z2560,Z3868⟩,⟨Z677,Z1656,(R u121 Z2940 121),(R Z4017 u20 20)⟩,⟨Z924,(R u101 Z1941 101),Z3378,(R Z4147 u127 127)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1239 57),Z2330,Z3712⟩,⟨Z521,Z1529,(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3896⟩,⟨(R u79 Z760 79),(R u36 Z1728 36),(R u57 Z3111 57),(R Z4043 u51 51)⟩,⟨(R u116 Z1022 116),(R u101 Z1998 101),Z3456,(R u116 Z1022 116)⟩⟩,⟨⟨Z184,(R (R Z1312 u28 28) u58 58),Z2361,Z3756⟩,⟨(R u79 Z551 79),Z1553,Z2771,Z3929⟩,⟨Z795,(R Z1815 u100 100),(R Z3207 u122 122),(R Z4072 u51 51)⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),Z3525,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1141 21),(R (R Z2169 u74 74) u122 122),Z3613⟩,⟨Z406,(R u21 Z1449 21),(R (R Z2429 u112 112) u127 127),Z3827⟩,⟨(R (R Z614 u74 74) u92 92),Z1620,(R u57 Z2923 57),(R Z3981 u20 20)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1910 37),Z3328,(R Z4130 u60 60)⟩⟩,⟨⟨(R u1 Z90 1),(R u56 Z1198 56),Z2265,Z3660⟩,⟨Z474,Z1513,(R (R Z2567 u52 52) u58 58),Z3876⟩,⟨Z692,(R u37 (R u1 Z1672 1) 37),(R u121 Z2944 121),(R Z4021 u20 20)⟩,⟨Z934,(R u37 Z1969 37),Z3424,(R Z4152 u51 51)⟩⟩,⟨⟨(R u36 Z148 36),(R u57 Z1251 57),Z2339,Z3718⟩,⟨(R Z533 u15 15),Z1536,(R u37 (R u21 Z2720 21) 37),Z3907⟩,⟨(R u79 Z773 79),Z1756,(R u121 Z3137 121),Z4052⟩,⟨(R Z1036 u92 92),(R u56 Z2019 56),Z3488,(R Z1036 u92 92)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1337 u74 74) u92 92) u122 122),Z2373,Z3761⟩,⟨(R u79 Z557 79),Z1560,(R Z2802 u120 120),Z3934⟩,⟨(R u79 Z804 79),(R (R u36 Z1840 36) u44 44),(R (R Z3232 u59 59) u64 64),(R Z4078 u127 127)⟩,⟨(R u21 Z1086 21),(R u57 Z2080 57),Z3563,(R u21 Z1086 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1108 85),(R u121 Z2106 121),Z3570⟩,⟨(R Z296 u69 69),Z1353,Z2382,Z3774⟩,⟨Z567,(R Z1579 u15 15),Z2851,Z3945⟩,⟨(R u79 Z811 79),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3311 u112 112) u120 120) u127 127),(R Z4097 u60 60)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1156 85),(R (R Z2195 u44 44) u59 59),Z3619⟩,⟨(R Z455 u74 74),(R u85 Z1482 85),(R (R Z2458 u44 44) u64 64),Z3832⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1632 u28 28) u64 64),(R u57 Z2928 57),(R Z4000 u112 112)⟩,⟨Z903,(R u101 Z1934 101),Z3337,(R (R Z4138 u60 60) u112 112)⟩⟩,⟨⟨(R u1 Z103 1),Z1216,(R u37 Z2278 37),Z3668⟩,⟨Z479,Z1518,(R u116 Z2630 116),Z3881⟩,⟨(R Z718 u74 74),(R u101 (R u65 Z1703 65) 101),(R u121 Z3039 121),(R (R Z4027 u20 20) u51 51)⟩,⟨Z969,Z1983,Z3436,(R Z4160 u127 127)⟩⟩,⟨⟨(R Z162 u20 20),(R u121 Z1277 121),Z2344,Z3733⟩,⟨(R u79 Z543 79),Z1541,Z2753,Z3918⟩,⟨Z788,(R u36 Z1770 36),(R (R Z3181 u58 58) u64 64),Z4059⟩,⟨(R u85 Z1066 85),(R u36 Z2029 36),Z3505,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1112 85),(R (R Z2140 u44 44) u58 58),Z3577⟩,⟨(R u79 Z344 79),(R Z1388 u92 92),Z2388,Z3780⟩,⟨(R (R Z588 u28 28) u44 44),(R u79 Z1585 79),(R u56 Z2862 56),(R Z3952 u112 112)⟩,⟨(R Z829 u112 112),(R u101 Z1895 101),Z3318,Z4116⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1168 85),Z2219,Z3649⟩,⟨Z465,Z1501,Z2537,Z3854⟩,⟨(R u79 Z656 79),(R Z1653 u92 92),(R u121 Z2937 121),(R Z4011 u60 60)⟩,⟨Z921,(R u101 Z1938 101),Z3352,Z4142⟩⟩,⟨⟨(R u65 Z117 65),Z1225,(R u101 Z2322 101),Z3707⟩,⟨Z515,Z1524,(R u116 Z2682 116),Z3885⟩,⟨(R Z723 u74 74),(R u36 Z1724 36),(R (R Z3101 u92 92) u122 122),(R Z4032 u20 20)⟩,⟨Z980,(R u101 Z1988 101),Z3445,Z980⟩⟩,⟨⟨Z178,Z1305,Z2349,Z3746⟩,⟨Z547,Z1545,(R u56 Z2767 56),Z3924⟩,⟨Z792,Z1809,Z3200,Z4069⟩,⟨(R u21 Z1077 21),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3521,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1131 21),(R (R Z2166 u74 74) u122 122),Z3602⟩,⟨Z403,(R Z1392 u92 92),(R Z2406 u15 15),Z3817⟩,⟨Z600,(R Z1601 u127 127),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3958 u60 60)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,Z3323,(R Z4123 u127 127)⟩⟩,⟨⟨(R u65 Z68 65),Z1182,Z2252,Z3654⟩,⟨Z471,Z1507,(R (R Z2562 u52 52) u58 58),Z3873⟩,⟨Z683,(R Z1657 u92 92),(R u121 Z2941 121),(R Z4018 u20 20)⟩,⟨Z926,(R u37 Z1959 37),Z3412,(R Z4148 u51 51)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),Z2332,Z3713⟩,⟨Z522,Z1530,(R u37 (R u21 Z2710 21) 37),(R Z3900 u20 20)⟩,⟨(R u79 Z762 79),Z1729,(R u57 Z3112 57),Z4044⟩,⟨(R u116 Z1025 116),Z2009,Z3458,(R u116 Z1025 116)⟩⟩,⟨⟨(R Z189 u100 100),(R Z1313 u58 58),Z2362,Z3758⟩,⟨Z554,Z1554,Z2778,Z3930⟩,⟨Z796,(R u36 Z1822 36),(R Z3209 u122 122),Z4073⟩,⟨(R u21 Z1082 21),(R u57 Z2070 57),Z3540,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1142 21),Z2170,Z3614⟩,⟨(R u1 Z408 1),(R u21 Z1452 21),Z2437,Z3828⟩,⟨(R (R Z615 u74 74) u92 92),(R (R Z1628 u28 28) u64 64),(R u57 Z2924 57),(R Z3982 u20 20)⟩,⟨Z883,(R u37 Z1911 37),Z3330,(R Z4132 u127 127)⟩⟩,⟨⟨(R u1 Z91 1),(R u56 Z1202 56),(R (R Z2270 u100 100) u112 112),Z3661⟩,⟨Z475,Z1514,(R u116 Z2580 116),Z3877⟩,⟨Z694,(R u37 (R u1 Z1677 1) 37),(R (R u121 Z2945 121) u122 122),(R Z4023 u20 20)⟩,⟨Z936,(R u37 Z1970 37),Z3427,(R (R Z4153 u51 51) u127 127)⟩⟩,⟨⟨(R u36 Z150 36),(R u121 Z1265 121),Z2340,Z3719⟩,⟨(R Z534 u15 15),Z1537,(R u101 (R u85 Z2736 85) 101),(R Z3909 u112 112)⟩,⟨(R u79 Z774 79),Z1758,(R u121 Z3138 121),Z4054⟩,⟨(R u21 Z1044 21),(R u36 Z2022 36),Z3491,(R u21 Z1044 21)⟩⟩,⟨⟨Z284,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2374,Z3762⟩,⟨Z558,Z1562,Z2806,(R Z3937 u60 60)⟩,⟨(R u79 Z805 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z3233 u59 59) u64 64),(R Z4085 u112 112)⟩,⟨(R u85 Z1103 85),(R u121 Z2093 121),Z3564,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1109 85),Z2117,Z3572⟩,⟨(R u79 Z331 79),(R (R Z1363 u28 28) u59 59),Z2383,Z3775⟩,⟨Z570,Z1580,(R (R Z2853 u120 120) u127 127),Z3946⟩,⟨Z814,(R u101 Z1889 101),(R (R (R Z3314 u112 112) u120 120) u127 127),(R Z4098 u60 60)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1157 85),Z2205,Z3620⟩,⟨Z460,(R u85 Z1487 85),(R (R Z2460 u44 44) u64 64),Z3833⟩,⟨(R u79 Z645 79),Z1646,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4003 u51 51)⟩,⟨(R Z904 u20 20),(R u101 Z1935 101),Z3339,(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z104 1),Z1219,(R u37 Z2296 37),Z3670⟩,⟨Z480,Z1519,Z2646,Z3882⟩,⟨(R Z719 u74 74),(R u101 (R u65 Z1704 65) 101),(R u121 Z3040 121),(R Z4028 u20 20)⟩,⟨Z970,(R u101 Z1985 101),Z3437,(R Z4165 u60 60)⟩⟩,⟨⟨Z172,Z1288,Z2345,Z3737⟩,⟨(R u79 Z544 79),Z1542,(R u56 Z2764 56),Z3921⟩,⟨Z789,(R u36 Z1774 36),(R Z3183 u58 58),(R Z4062 u60 60)⟩,⟨(R u85 Z1068 85),(R u56 (R u36 Z2030 36) 56),Z3506,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1128,(R (R Z2141 u44 44) u58 58),Z3578⟩,⟨(R u79 Z346 79),(R Z1389 u92 92),Z2390,Z3782⟩,⟨(R (R Z589 u28 28) u44 44),(R u79 Z1587 79),(R u56 Z2863 56),Z3953⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z3319,(R Z4117 u51 51)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1169 85),Z2220,Z3651⟩,⟨Z466,Z1503,Z2541,Z3861⟩,⟨(R Z669 u69 69),(R Z1654 u92 92),(R u121 Z2938 121),(R Z4012 u60 60)⟩,⟨Z922,(R u101 Z1939 101),Z3359,(R Z4145 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1231 u120 120),Z2325,Z3708⟩,⟨Z516,Z1525,(R u116 Z2688 116),Z3886⟩,⟨(R u79 Z755 79),(R u36 Z1726 36),Z3105,(R (R Z4033 u20 20) u127 127)⟩,⟨Z983,(R u101 Z1995 101),Z3446,Z983⟩⟩,⟨⟨Z179,(R (R Z1310 u28 28) u58 58),Z2351,Z3749⟩,⟨Z548,Z1546,(R u56 Z2768 56),Z3925⟩,⟨Z793,Z1811,(R Z3205 u122 122),(R Z4070 u112 112)⟩,⟨(R u21 Z1078 21),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3522,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1133 21),(R (R Z2167 u74 74) u122 122),Z3608⟩,⟨Z404,Z1393,(R u79 Z2421 79),Z3823⟩,⟨(R (R Z612 u74 74) u92 92),Z1606,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3959⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1906 37),Z3325,(R Z4124 u112 112)⟩⟩,⟨⟨(R u65 Z71 65),(R u56 Z1191 56),Z2253,Z3656⟩,⟨Z472,Z1511,(R (R Z2563 u52 52) u58 58),Z3874⟩,⟨Z684,(R Z1658 u92 92),(R u121 Z2942 121),(R Z4019 u20 20)⟩,⟨Z929,(R u37 Z1960 37),Z3415,(R Z4149 u51 51)⟩⟩,⟨⟨Z139,(R u57 Z1245 57),Z2333,Z3715⟩,⟨Z528,Z1532,(R u37 (R u21 Z2716 21) 37),Z3902⟩,⟨(R u79 Z771 79),Z1732,(R u57 Z3117 57),(R Z4047 u60 60)⟩,⟨(R u116 Z1031 116),(R u36 Z2016 36),Z3470,(R u116 Z1031 116)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1314 u28 28) u58 58),Z2365,Z3759⟩,⟨(R u79 Z555 79),Z1557,Z2797,(R Z3931 u112 112)⟩,⟨Z797,(R u36 Z1831 36),(R Z3210 u122 122),(R Z4076 u60 60)⟩,⟨(R u21 Z1083 21),(R u57 Z2074 57),Z3542,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1143 21),(R (R Z2191 u44 44) u59 59),Z3615⟩,⟨(R u1 Z417 1),(R u21 Z1461 21),Z2439,Z3829⟩,⟨(R Z616 u92 92),(R (R Z1629 u28 28) u64 64),(R u57 Z2925 57),Z3984⟩,⟨Z900,(R u37 Z1913 37),Z3331,(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1203 u20 20),(R (R Z2271 u100 100) u112 112),Z3663⟩,⟨Z476,Z1515,(R u116 Z2583 116),Z3878⟩,⟨Z696,(R u37 (R u1 Z1678 1) 37),(R u121 Z3027 121),(R Z4024 u20 20)⟩,⟨(R (R Z959 u20 20) u51 51),(R u37 Z1971 37),Z3432,(R Z4156 u60 60)⟩⟩,⟨⟨(R u36 Z154 36),(R u121 Z1268 121),Z2341,Z3721⟩,⟨(R u79 Z539 79),Z1538,(R u101 (R u85 Z2742 85) 101),(R Z3911 u51 51)⟩,⟨(R u79 Z775 79),(R Z1760 u100 100),Z3158,(R Z4056 u112 112)⟩,⟨(R u21 Z1050 21),(R u56 (R u36 Z2023 36) 56),Z3495,(R u21 Z1050 21)⟩⟩,⟨⟨Z287,(R (R Z1339 u74 74) u122 122),Z2375,Z3763⟩,⟨Z562,Z1566,(R u56 Z2814 56),(R Z3939 u127 127)⟩,⟨(R u79 Z806 79),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z3234 u59 59) u64 64),(R Z4086 u112 112)⟩,⟨(R u85 Z1105 85),(R u121 Z2096 121),Z3566,(R u85 Z1105 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
