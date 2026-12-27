import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2733144 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125354795368476) (lf 155653) (lf 155653)) (lf 1333091880732508196) (lf 7315497029) (lf 17181909176)) (node (node (lf 84122371432581) (lf 117659958689846) (lf 84122371432581) (lf 84122371432581)) (lf 3288719401) (lf 14832787653) (lf 3293443)) (node (node (lf 47830433718279) (lf 16912449643) (lf 47830433718279) (lf 47830433718279)) (lf 1116994424628641944) (lf 15101321435) (lf 3522875)) (node (lf 15100813469) (lf 13490495621) (lf 876643) (lf 3244399))) (node (node (node (lf 4630585349) (lf 13422362659) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 7449747535) (lf 9372081034554964132026)) (node (node (lf 95117487743109) (lf 15302418532) (lf 95117487743109) (lf 95117487743109)) (lf 3959857203) (lf 1794139) (lf 3457297)) (node (lf 12282159239) (lf 139100905971885) (lf 53332690051153) (lf 3375433)) (node (lf 1351717) (lf 118211393167559) (lf 15906480301) (lf 3539325))) (node (node (node (lf 4764917767) (lf 17046683683) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 53331750412361) (lf 2089087)) (node (node (lf 1187857) (lf 15772221512) (lf 1187857) (lf 1187857)) (lf 12416622771) (lf 53332555702301) (lf 3522845)) (node (lf 828750302635278472) (lf 140200551866551) (lf 1859683) (lf 3424599)) (node (lf 125906229436549) (lf 40136939708425) (lf 140203773452463) (lf 126453501706256))) (node (node (node (lf 40134925950983) (lf 100067638165556) (lf 40134925950983) (lf 40134925950983)) (lf 4228259887) (lf 15101206733) (lf 17249067261)) (node (node (lf 1466515) (lf 16644833376) (lf 1466515) (lf 1466515)) (lf 855785096552530086) (lf 14832738461) (lf 3326251)) (node (lf 103914386186381) (lf 680003) (lf 61029808365607) (lf 3375461)) (node (lf 100617059377319) (lf 745549) (lf 1007715) (lf 126454038577176)))) (node (node (node (node (lf 1204357) (lf 16644276252) (lf 1204357) (lf 1204357)) (lf 101716168335525) (lf 14832771277) (lf 8523849851)) (node (node (lf 110511187370117) (lf 12214689846) (lf 110511187370117) (lf 110511187370117)) (lf 3288670225) (lf 1761367) (lf 3416479)) (node (node (lf 10256632912558071889926) (lf 16913465468) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12819341499) (lf 140202833862863) (lf 3440961)) (node (lf 123705863938193) (lf 15369543813) (lf 1925347) (lf 3359091))) (node (node (node (lf 9463472261) (lf 15033172003) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 7449731087) (lf 208915598884956)) (node (node (lf 112711552868493) (lf 1597547) (lf 112711552868493) (lf 112711552868493)) (lf 12282405043) (lf 14967087323) (lf 3293463)) (node (lf 7896026202252887867526) (lf 1135011022429913244) (lf 193520556818512) (lf 3490121)) (node (lf 29139809902597) (lf 118210990497927) (lf 1957999) (lf 3441023))) (node (node (node (lf 11208302727) (lf 11274838056) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 53331750395921) (lf 1720444884831944766)) (node (node (lf 10035389090457605734408) (lf 123159664394326) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12685058213) (lf 12839492372788972978204) (lf 3309863)) (node (lf 14698127515) (lf 17114325175) (lf 1876069) (lf 3178845)) (node (lf 8412526040113556504708) (lf 1477224663142154248) (lf 16040960209) (lf 85772107743256))) (node (node (node (lf 40134925950981) (lf 117659824472116) (lf 40134925950981) (lf 40134925950981)) (lf 4228243471) (lf 14027399313) (lf 17249067233)) (node (node (lf 1482899) (lf 15301697636) (lf 1482899) (lf 1482899)) (lf 855784546461073558) (lf 1826911) (lf 3391797)) (node (lf 14966595735) (lf 1728707) (lf 1612345298024710182) (lf 3506533)) (node (lf 127005875314855) (lf 1794253) (lf 811059) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 11275624488) (lf 1335431) (lf 1335431)) (lf 97318121808009) (lf 13758931085) (lf 8523833403)) (node (node (lf 110512261177481) (lf 139650191573046) (lf 110512261177481) (lf 110512261177481)) (lf 11879702673) (lf 1540282755446259734) (lf 3514795)) (node (lf 10268893319) (lf 12819325083) (lf 14967070935) (lf 3547567)) (node (lf 303139) (lf 56630151028807) (lf 68726792429613) (lf 3187075))) (node (node (node (lf 13221601413) (lf 15435874339) (lf 13221601413) (lf 13221601413)) (lf 1532079) (lf 14027448463) (lf 141304224768221)) (node (node (lf 1216014783430647814) (lf 16913031292) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12550824083) (lf 16846151899) (lf 3424537)) (node (lf 153933305790472) (lf 4228341815) (lf 141302345474257) (lf 3244363)) (node (lf 55528894275589) (lf 127008023044231) (lf 13503584176538449985582) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 14027448521) (lf 141304358887647)) (node (node (lf 7674566190327676371080) (lf 15772336214) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396149973036711974) (lf 14832853149) (lf 3457321)) (node (lf 981886983818403986) (lf 21475344432) (lf 13134568224772871192612) (lf 3293535)) (node (lf 30239321546759) (lf 114912455598217) (lf 17248919729) (lf 98966247473176))) (node (node (node (lf 40134926082057) (lf 12080472116) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 6107619411) (lf 17249018081)) (node (node (lf 1286277) (lf 139653278580836) (lf 1286277) (lf 1286277)) (lf 101717107875993) (lf 69825498701911) (lf 3522869)) (node (lf 10403111055) (lf 42336097181701) (lf 130857387704518) (lf 3424615)) (node (lf 127005875298439) (lf 1794243) (lf 2056403) (lf 92369446043676)))) (node (node (node (node (lf 873787397950718084) (lf 12215148598) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 8707854109071898083468) (lf 16980598971)) (node (node (lf 1155085) (lf 14362894422) (lf 1155085) (lf 1155085)) (lf 11879653521) (lf 122060220809366) (lf 3178765)) (node (lf 118209782161559) (lf 103916399665309) (lf 17114587351) (lf 3293509)) (node (lf 1351843) (lf 56630687883271) (lf 15906676941) (lf 3416479))) (node (node (node (lf 1105927) (lf 2031651) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 16040845519) (lf 1153060609606910140)) (node (node (lf 13892722831) (lf 123158724870216) (lf 13892722831) (lf 13892722831)) (lf 20669964338) (lf 68725987057755) (lf 3293467)) (node (lf 101715094462601) (lf 8523341871) (lf 1153045214564941984) (lf 3178833)) (node (lf 125905692598437) (lf 8486466154191170060422) (lf 17114718415) (lf 109960827043856))) (node (node (node (lf 1122313) (lf 15771959336) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 14027448465) (lf 1153061709118423230)) (node (node (lf 7674638256168252833928) (lf 125359358771296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107957927) (lf 15101304989) (lf 3195179)) (node (lf 1279072873654468620) (lf 2621488) (lf 125909249589412) (lf 3440993)) (node (lf 56628540137479) (lf 110514207752328) (lf 130857723101360) (lf 109961363914776))) (node (node (node (lf 110510650499207) (lf 139650057355316) (lf 110510650499207) (lf 110510650499207)) (lf 16040583343) (lf 1794259) (lf 3195139)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 136901614280857) (lf 12913153249393756520526) (lf 3473719)) (node (lf 999903581619568782) (lf 13758963909) (lf 1071983720075411622) (lf 3178861)) (node (lf 8486322024707295297670) (lf 6241787981) (lf 1728691) (lf 13087506460))))) (node (node (node (node (node (lf 155655) (lf 126454307012636) (lf 155655) (lf 155655)) (lf 1333088032240467976) (lf 7315628109) (lf 2039992)) (node (node (lf 92918464454789) (lf 123157516910646) (lf 92918464454789) (lf 92918464454789)) (lf 3288719377) (lf 1728709) (lf 3318163)) (node (node (lf 47832447000599) (lf 16913358972) (lf 47832447000599) (lf 47832447000599)) (lf 1116994424494424216) (lf 123710025162959) (lf 3277119)) (node (lf 10805780625) (lf 125907571875973) (lf 1007723) (lf 3285391))) (node (node (node (lf 2483134469) (lf 13423108168) (lf 2483134469) (lf 2483134469)) (lf 483373) (lf 6375989319) (lf 2072701)) (node (node (lf 112709673787525) (lf 15435874371) (lf 112709673787525) (lf 112709673787525)) (lf 3557187603) (lf 6376104027) (lf 3522833)) (node (lf 14429642887) (lf 139100905971869) (lf 1585320401457348688) (lf 3408201)) (node (lf 29140078370853) (lf 127007486189767) (lf 139104127590573) (lf 3359103))) (node (node (node (lf 4765048839) (lf 17046986878) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 53331750412305) (lf 69826438225983)) (node (node (lf 44533509398537) (lf 16644636744) (lf 44533509398537) (lf 44533509398537)) (lf 103915996995749) (lf 68725987057693) (lf 3227941)) (node (lf 1269787) (lf 17114325179) (lf 6913040483) (lf 3473751)) (node (lf 6641602578041397330052) (lf 44535120453641) (lf 131407143362735) (lf 16644177936))) (node (node (node (lf 13745036271621) (lf 12080144436) (lf 13745036271621) (lf 13745036271621)) (lf 7449485359) (lf 14027432081) (lf 141304359002337)) (node (node (lf 12013756563) (lf 138553498501216) (lf 12013756563) (lf 12013756563)) (lf 855785096552530070) (lf 16980353181) (lf 3178801)) (node (lf 12684894365) (lf 811075) (lf 61029808136231) (lf 3391845)) (node (lf 96218610196615) (lf 12175328519692063703106) (lf 1007699) (lf 10201423896)))) (node (node (node (node (lf 1335429) (lf 138548935098396) (lf 1335429) (lf 1335429)) (lf 92919941079177) (lf 15906513101) (lf 8389615707)) (node (node (lf 110512261111941) (lf 15772074038) (lf 110512261111941) (lf 110512261111941)) (lf 11215841098488869093392) (lf 1540282755446358086) (lf 3449251)) (node (node (lf 10256777044238822162438) (lf 17047683198) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12685107379) (lf 15101321423) (lf 3473729)) (node (lf 123705863905425) (lf 8412634141899923931268) (lf 2056427) (lf 3539315))) (node (node (node (lf 1122437) (lf 15033720928) (lf 1122437) (lf 1122437)) (lf 1417379) (lf 14027448519) (lf 1711436586065690716)) (node (node (lf 112711552966797) (lf 2031683) (lf 112711552966797) (lf 112711552966797)) (lf 12550840499) (lf 16846135515) (lf 3326231)) (node (lf 1253401) (lf 1135011022429847708) (lf 193520556802128) (lf 3539273)) (node (lf 55528894308389) (lf 127007083520135) (lf 69826438291535) (lf 3506559))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 53331750363153) (lf 1720444884026638398)) (node (node (lf 114909770817679) (lf 125358687682646) (lf 114909770817679) (lf 114909770817679)) (lf 846777897163571364) (lf 15101305051) (lf 3375401)) (node (lf 12550627475) (lf 17114325167) (lf 1603340847750594628) (lf 3277149)) (node (lf 1368103) (lf 1477224663142137864) (lf 17248936145) (lf 10200834072))) (node (node (node (lf 22541666230281) (lf 123157382692916) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 15101206673) (lf 17249050873)) (node (node (lf 1286297) (lf 15772450916) (lf 1286297) (lf 1286297)) (lf 101717107974313) (lf 53332690034775) (lf 3424565)) (node (lf 12819112079) (lf 1859779) (lf 1612349146650951718) (lf 3539301)) (node (lf 127004935774343) (lf 1695939) (lf 679987) (lf 139648178307096)))) (node (node (node (node (lf 1597575) (lf 12080021539) (lf 1597575) (lf 1597575)) (lf 101716168319113) (lf 15906611405) (lf 8255135803)) (node (node (lf 110512261243017) (lf 13422362691) (lf 110512261243017) (lf 110512261243017)) (lf 97318390276241) (lf 12617996332616565440534) (lf 3547567)) (node (lf 12282175639) (lf 16845889723) (lf 17114587355) (lf 3178821)) (node (lf 319523) (lf 56630687899719) (lf 13429720636300764741676) (lf 3219847))) (node (node (node (lf 1351813) (lf 15436374118) (lf 1351813) (lf 1351813)) (lf 1925295) (lf 14966972615) (lf 141304224653533)) (node (node (lf 9731956871) (lf 17046683715) (lf 9731956871) (lf 9731956871)) (lf 6863008549520194945170) (lf 14967070875) (lf 3473689)) (node (lf 153933305790472) (lf 8523341883) (lf 141302345474209) (lf 3260747)) (node (lf 88255274378863047984037892) (lf 8486466157489772093634) (lf 17114718439) (lf 92368640737296))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 114912858284177) (lf 141304358887615)) (node (node (lf 7674638247921714299016) (lf 16644751446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396149973036711958) (lf 139103053766813) (lf 3506473)) (node (lf 1286173) (lf 2621502) (lf 1603340847750348836) (lf 3318163)) (node (lf 56628540153895) (lf 114362699792580) (lf 17248690353) (lf 100065759117336))) (node (node (node (lf 79791760605864921497911300) (lf 15772057652) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745419407) (lf 5839151123) (lf 1157564759124410592)) (node (node (lf 1482909) (lf 15435915366) (lf 1482909) (lf 1482909)) (lf 136901614297257) (lf 69825498701903) (lf 3359031)) (node (lf 855771900466610318) (lf 55530236715013) (lf 130857387704486) (lf 3457383)) (node (lf 6715398561535624495238) (lf 1053962173398220994) (lf 2056371) (lf 98966515908636)))) (node (node (node (node (lf 1089541) (lf 1597475) (lf 1089541) (lf 1089541)) (lf 828755251310133384) (lf 1695823) (lf 17114816731)) (node (node (lf 42333143965709) (lf 15033172035) (lf 42333143965709) (lf 42333143965709)) (lf 797232803100295312) (lf 118211594469526) (lf 3244301)) (node (lf 12282159251) (lf 139100906021045) (lf 17114587343) (lf 3342661)) (node (lf 1368227) (lf 98530627489893313900199942) (lf 15906676909) (lf 3441021))) (node (node (node (lf 1543577607) (lf 2031779) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 16040714383) (lf 1153060609606779068)) (node (node (lf 11745222791) (lf 125357748158536) (lf 11745222791) (lf 11745222791)) (lf 169328347856932) (lf 53332555816989) (lf 3391773)) (node (lf 12416458905) (lf 69823216672815) (lf 9445746397716005126304) (lf 3211601)) (node (lf 125906229469349) (lf 8486466157489704943750) (lf 17114718383) (lf 117657408552976))) (node (node (node (lf 13745036271623) (lf 16644374568) (lf 13745036271623) (lf 13745036271623)) (lf 8707709976289488437388) (lf 123709085556937) (lf 1153061708313116862)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 105015777091751) (lf 139103322218701) (lf 3244331)) (node (lf 156136825397260) (lf 1597507) (lf 1062975421309026468) (lf 3490145)) (node (lf 88858040197222780681601030) (lf 114362699792520) (lf 1153052362329948336) (lf 117657945423896))) (node (node (node (lf 92919001325703) (lf 12214362166) (lf 92919001325703) (lf 92919001325703)) (lf 16040452239) (lf 1728659) (lf 3227907)) (node (node (lf 30238247673875) (lf 139653412798566) (lf 30238247673875) (lf 30238247673875)) (lf 136901614182553) (lf 12913288357382577635406) (lf 3506487)) (node (lf 999903581619536014) (lf 125907840344261) (lf 1925227) (lf 3309933)) (node (lf 1384489) (lf 7315529805) (lf 137454121795762) (lf 109961632350236))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732508168) (lf 7315496973) (lf 17181909176)) (node (node (lf 110510650499205) (lf 125356540198966) (lf 110510650499205) (lf 110510650499205)) (lf 3288703017) (lf 1810629) (lf 3326211)) (node (node (lf 47832446984211) (lf 17046683755) (lf 47832446984211) (lf 47832446984211)) (lf 4228341787) (lf 140202833862871) (lf 3375425)) (node (lf 15100813465) (lf 15369609413) (lf 1941739) (lf 3342703))) (node (node (node (lf 4630814725) (lf 14362001443) (lf 4630814725) (lf 4630814725)) (lf 876591) (lf 7449731143) (lf 1711436586065690716)) (node (node (lf 95118293082253) (lf 15436636262) (lf 95118293082253) (lf 95118293082253)) (lf 3959873587) (lf 6376087635) (lf 3211543)) (node (lf 14429905047) (lf 139100905906333) (lf 193520556818524) (lf 3424585)) (node (lf 24741763391493) (lf 113812943986823) (lf 130307497500845) (lf 3383707))) (node (node (node (lf 9597689991) (lf 98967321215016) (lf 9597689991) (lf 9597689991)) (lf 7315234829) (lf 53331750395977) (lf 1720444884832075870)) (node (node (lf 10035389090457605750796) (lf 138551887888456) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12685090997) (lf 68725718491165) (lf 3211559)) (node (lf 1270064576834265106) (lf 12819292335) (lf 15504023779) (lf 3490135)) (node (lf 8412490009117514285188) (lf 1477224663142154308) (lf 9372022478413690945710) (lf 138548129792016))) (node (node (node (lf 22541666164741) (lf 13087703092) (lf 22541666164741) (lf 22541666164741)) (lf 4228243495) (lf 15101206729) (lf 17249067257)) (node (node (lf 1253523) (lf 139653010145376) (lf 1253523) (lf 1253523)) (lf 828762948696850582) (lf 139103053652125) (lf 3211569)) (node (lf 10805764239) (lf 1614019) (lf 1612349146651181126) (lf 3424613)) (node (lf 127005338443943) (lf 1695949) (lf 1007667) (lf 15771828248)))) (node (node (node (node (lf 1597573) (lf 139648446742556) (lf 1597573) (lf 1597573)) (lf 101716705222823) (lf 14832738501) (lf 8389615675)) (node (node (lf 92919001391241) (lf 16644489270) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 1540282755446358038) (lf 3457285)) (node (node (lf 10268893331) (lf 139654889193596) (lf 10268893331) (lf 10268893331)) (lf 16845873339) (lf 17114603743) (lf 3506497)) (node (lf 1008894837687255184) (lf 1630279) (lf 1941613) (lf 3252619))) (node (node (node (lf 11074084997) (lf 15301640227) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 14966989007) (lf 1711436586065690716)) (node (node (lf 918820095555379332) (lf 2031811) (lf 918820095555379332) (lf 918820095555379332)) (lf 12550856883) (lf 14832853147) (lf 3375385)) (node (lf 153933305790472) (lf 1135011022027194524) (lf 141302345490653) (lf 3162443)) (node (lf 55528088969221) (lf 127008023109831) (lf 69826438291503) (lf 3539327))) (node (node (node (lf 11208351879) (lf 109962437656616) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 12396576851988690042896) (lf 141304358985951)) (node (node (lf 97317584773257) (lf 126458199326806) (lf 97317584773257) (lf 97317584773257)) (lf 1499191) (lf 139103322218715) (lf 3408169)) (node (lf 14698111123) (lf 1144019321196298414) (lf 1603340847750594596) (lf 3293533)) (node (lf 30239724216359) (lf 110514274869385) (lf 17248936113) (lf 10939990040))) (node (node (node (lf 40133852274697) (lf 125356405981236) (lf 40133852274697) (lf 40133852274697)) (lf 11879702695) (lf 8265082710607389065360) (lf 141304224751841)) (node (node (lf 1253509) (lf 16644866148) (lf 1253509) (lf 1253509)) (lf 101717107974297) (lf 69825498701915) (lf 3473717)) (node (lf 14966595727) (lf 1613893) (lf 127008828350631) (lf 3359079)) (node (lf 100617059360903) (lf 1794255) (lf 1666398938913718322) (lf 10469269532)))) (node (node (node (node (lf 1335443) (lf 12080930868) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 14832738445) (lf 17114833147)) (node (node (lf 6198790635083801870468) (lf 13423370312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686313) (lf 122609976533143) (lf 3383707)) (node (lf 14429659287) (lf 16845856923) (lf 140202699579599) (lf 3227973)) (node (lf 417827) (lf 47833655336967) (lf 13429788191944845393964) (lf 3375485))) (node (node (node (lf 1613957) (lf 1335403) (lf 1613957) (lf 1613957)) (lf 1532067) (lf 16040714439) (lf 139104127525053)) (node (node (lf 96216999387271) (lf 17047249022) (lf 96216999387271) (lf 96216999387271)) (lf 1482805) (lf 9224371956933029675162) (lf 3490073)) (node (lf 18790686728) (lf 4228309039) (lf 1153045214564942032) (lf 3293515)) (node (lf 99517413531813) (lf 7896134315035445444742) (lf 16040911055) (lf 98965710602256))) (node (node (node (lf 13356032135) (lf 126455112319016) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 15101206735) (lf 1153061709118554334)) (node (node (lf 7674638256168252850316) (lf 138552827412566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396146124410372118) (lf 15101305037) (lf 3522857)) (node (lf 156132597514252) (lf 21475344432) (lf 129757741859012) (lf 3375457)) (node (lf 56627600613383) (lf 936859236700815496) (lf 140753462198480) (lf 10201096216))) (node (node (node (lf 84122371432583) (lf 16644472884) (lf 84122371432583) (lf 84122371432583)) (lf 16040452263) (lf 6107586579) (lf 3162371)) (node (node (lf 1482885) (lf 15772467302) (lf 1482885) (lf 1482885)) (lf 136901614297241) (lf 69825364451415) (lf 3408183)) (node (lf 999887088542466190) (lf 11953832472922519257092) (lf 127008761233574) (lf 3506535)) (node (lf 8486322024707362447522) (lf 1679437) (lf 1859795) (lf 100066027552796)))) (node (node (node (node (lf 872488965) (lf 1335363) (lf 872488965) (lf 872488965)) (lf 828759099802173576) (lf 5436465223) (lf 17114816699)) (node (node (lf 9887797121270329483268) (lf 15033983072) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1466419) (lf 122060220711062) (lf 3293453)) (node (lf 14429642899) (lf 139100906021021) (lf 9371954918371161194702) (lf 3227975)) (node (lf 1466531) (lf 98531217785703672605851654) (lf 16980484301) (lf 3473789))) (node (node (node (lf 4764803079) (lf 16912449571) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 8781650092566125265038) (lf 1139548160517701820)) (node (node (lf 13892706439) (lf 126457259802696) (lf 13892706439) (lf 13892706439)) (lf 20669964324) (lf 68725718605853) (lf 3440925)) (node (lf 12416393353) (lf 11732696719070832541742) (lf 1153045214564843680) (lf 3359063)) (node (lf 125905424130181) (lf 1646665) (lf 16040714415) (lf 123154966773776))) (node (node (node (lf 22541666164743) (lf 138549740404776) (lf 22541666164743) (lf 22541666164743)) (lf 1433647) (lf 14027432137) (lf 1148555359906676926)) (node (node (lf 1237139) (lf 15033262176) (lf 1237139) (lf 1237139)) (lf 101717107859607) (lf 123709890863261) (lf 3260715)) (node (lf 10805813403) (lf 565315) (lf 129757741613220) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 114362699776136) (lf 140753461969072) (lf 123155503644696))) (node (node (node (lf 110511187370119) (lf 13087719478) (lf 110511187370119) (lf 110511187370119)) (lf 8781505959783715618958) (lf 14698602707) (lf 3252619)) (node (node (lf 47830433718291) (lf 2031723) (lf 47830433718291) (lf 47830433718291)) (lf 833265998702641304) (lf 123710025195735) (lf 3522871)) (node (lf 999903581216882830) (lf 112713432342661) (lf 893035) (lf 3342701)) (node (lf 26940786663461) (lf 5436448781) (lf 2097401) (lf 117658213859356))))) (node (node (node (node (node (lf 1106053) (lf 15771861020) (lf 1106053) (lf 1106053)) (lf 1333091880732491784) (lf 14027432133) (lf 2056315)) (node (node (lf 92919001325701) (lf 126456051843126) (lf 92919001325701) (lf 92919001325701)) (lf 3288702993) (lf 14765670596) (lf 3350935)) (node (node (lf 47832446984199) (lf 17047576702) (lf 47832446984199) (lf 47832446984199)) (lf 11585104751532957909018) (lf 15101321431) (lf 3408193)) (node (lf 15100813457) (lf 13758931077) (lf 1958123) (lf 3482023))) (node (node (node (lf 9592613182895642705925) (lf 14362632278) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 10994736881380318609442) (lf 7449862223) (lf 208915598884972)) (node (node (lf 112710479126669) (lf 1925187) (lf 112710479126669) (lf 112710479126669)) (lf 3691405331) (lf 6376087579) (lf 3277079)) (node (lf 118209782145159) (lf 851282596235411612) (lf 1585320401457348688) (lf 3457353)) (node (lf 55528357437477) (lf 127008023060679) (lf 9298226494919463764140) (lf 3408255))) (node (node (node (lf 10134560903) (lf 100066832859176) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 44535388905489) (lf 1720444884832075838)) (node (node (lf 10035389090457605750792) (lf 139651399532616) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12416622757) (lf 12839366271999406604316) (lf 3227943)) (node (lf 12550643867) (lf 140200551833775) (lf 8634112179769926238370) (lf 3539287)) (node (lf 8412526037914533249156) (lf 1477220814650114056) (lf 17248936173) (lf 139647641436176))) (node (node (node (lf 40133852209157) (lf 109963242962996) (lf 40133852209157) (lf 40133852209157)) (lf 7449468967) (lf 123709085524113) (lf 141304358969569)) (node (node (lf 1286291) (lf 126459138850916) (lf 1286291) (lf 1286291)) (lf 855785096552431766) (lf 9298167940976811278492) (lf 3375413)) (node (lf 12819112087) (lf 1630403) (lf 1612349146651181094) (lf 3457381)) (node (lf 100616656707719) (lf 1679555) (lf 811091) (lf 16644243480)))) (node (node (node (node (lf 1204359) (lf 11274616867) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 15906480325) (lf 8523833435)) (node (node (lf 110511187435657) (lf 138550679928886) (lf 110511187435657) (lf 110511187435657)) (lf 11879702697) (lf 1540278906820018198) (lf 3482023)) (node (lf 118207768879251) (lf 12819325107) (lf 140202699612375) (lf 3522881)) (node (lf 1335331) (lf 47834058006599) (lf 68726792429645) (lf 3449251))) (node (node (node (lf 11074117765) (lf 15302156388) (lf 11074117765) (lf 11074117765)) (lf 1925293) (lf 16040730831) (lf 208915598770268)) (node (node (lf 918828892453707908) (lf 16912449603) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282388627) (lf 14967070931) (lf 3408153)) (node (lf 18790686742) (lf 1564735) (lf 123710025212065) (lf 3195211)) (node (lf 55528894341157) (lf 118211393151111) (lf 13503516619794991923246) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 12396644407632502292496) (lf 141304358985919)) (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 34638307581975) (lf 16980353243) (lf 3424553)) (node (lf 14698373275) (lf 21475344432) (lf 1603336999258325028) (lf 3211615)) (node (lf 56628003282983) (lf 114912455614601) (lf 17248919761) (lf 92369177608216))) (node (node (node (lf 40134926016521) (lf 126455917625396) (lf 40134926016521) (lf 40134926016521)) (lf 12819243183) (lf 1728595) (lf 17249050849)) (node (node (lf 1482905) (lf 138553766936676) (lf 1482905) (lf 1482905)) (lf 136901614297269) (lf 53332690001999) (lf 3506485)) (node (lf 14966841505) (lf 55530505183301) (lf 131407143297191) (lf 3408231)) (node (lf 127005875364007) (lf 1925327) (lf 2056419) (lf 10940022812)))) (node (node (node (node (lf 1597587) (lf 12214255651) (lf 1597587) (lf 1597587)) (lf 828759099802173604) (lf 15906480269) (lf 16980599003)) (node (node (lf 7379454317793297612932) (lf 14362001475) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879686289) (lf 122060220809414) (lf 3178761)) (node (lf 118207768879239) (lf 9224227824150620029082) (lf 14967038159) (lf 3260741)) (node (lf 811043) (lf 56630687948871) (lf 16980484325) (lf 3391869))) (node (node (node (lf 13221798021) (lf 1925283) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 13893165199) (lf 1153060609606910172)) (node (node (lf 11745239183) (lf 117661166649416) (lf 11745239183) (lf 11745239183)) (lf 169328347856932) (lf 1810525) (lf 3522841)) (node (lf 12416393367) (lf 8523341879) (lf 1013431976714698912) (lf 3342667)) (node (lf 95119098552453) (lf 8486430125394151096454) (lf 16040911023) (lf 100065222246416))) (node (node (node (lf 7305658333200028598407) (lf 11275165736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 123709085573265) (lf 1153061709118554302)) (node (node (lf 7674638256168252850312) (lf 139652339056726) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396149973036613654) (lf 16980386013) (lf 3162411)) (node (lf 156136825397274) (lf 21475344432) (lf 129757741858980) (lf 3408225)) (node (lf 56628540203047) (lf 936859236700815496) (lf 140753462198448) (lf 13087473688))) (node (node (node (lf 92918464454791) (lf 138550545711156) (lf 92918464454791) (lf 92918464454791)) (lf 12819226767) (lf 1761491) (lf 3187075)) (node (node (lf 810733705035399300) (lf 16644882534) (lf 810733705035399300) (lf 810733705035399300)) (lf 136901614280873) (lf 69825364418639) (lf 3424567)) (node (lf 999903581619568790) (lf 11953940561512599404548) (lf 130857387475110) (lf 3539303)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 1859763) (lf 10469531676)))) (node (node (node (node (lf 2483101701) (lf 1597603) (lf 2483101701) (lf 2483101701)) (lf 828759099802157192) (lf 6376005711) (lf 16846119099)) (node (node (lf 86321394720901) (lf 15301640259) (lf 86321394720901) (lf 86321394720901)) (lf 3691421747) (lf 999917328870719638) (lf 3293455)) (node (lf 118209782145171) (lf 103915996946589) (lf 1843297) (lf 3293511)) (node (lf 1859747) (lf 98531217821735768159698950) (lf 16980484269) (lf 3506557))) (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 1712209) (lf 1153060608667254972)) (node (node (lf 927837190414786694) (lf 13422649416) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716973740197) (lf 68725987057741) (lf 3490077)) (node (lf 101715631349897) (lf 12819325111) (lf 1153045214430625952) (lf 3408215)) (node (lf 125906229502117) (lf 44535120453701) (lf 140203773452495) (lf 125353990062096))) (node (node (node (lf 40133852209159) (lf 139649252048936) (lf 40133852209159) (lf 40133852209159)) (lf 3288719399) (lf 114912724066449) (lf 141304359002361)) (node (node (lf 1269907) (lf 15772418144) (lf 1269907) (lf 1269907)) (lf 105015642742935) (lf 16980353229) (lf 3309867)) (node (lf 121506840682651) (lf 581699) (lf 1892455) (lf 3539297)) (node (lf 88859811120685952352403462) (lf 647245) (lf 140753327751344) (lf 125354526933016))) (node (node (node (lf 110512261111943) (lf 109963377180726) (lf 110512261111943) (lf 110512261111943)) (lf 1450033) (lf 14430134419) (lf 3260675)) (node (node (lf 30238247673863) (lf 2031851) (lf 30238247673863) (lf 30238247673863)) (lf 1116994424628740264) (lf 140202833862875) (lf 3359035)) (node (lf 10805813393) (lf 15369576645) (lf 909419) (lf 3211631)) (node (lf 26940786647049) (lf 6241755205) (lf 17181909176) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122a487c3930915 0x1d62488c39709de 0x245635889138f1e 0xaa417149178a4a) (w 0x246e30486489233 0x1d8a48ec5e30c91 0x1cf4248491f8f32 0x248609986ad0d2a)) (q (w 0x1cf2491c515092d 0x249e39089258f4a 0x1ab4494c7a50de5 0x24b63cc87969257) (w 0x24c6312892f8eae 0x163c25f89338a4a 0x1740328004926b 0x24e613d80be926f))) (q (q (w 0xe2a49dc5f70ae5 0x18dc2438597006a 0x1ab249ec4790c2e 0xb4a49fc48d124a) (w 0x1bec4a0c6490bca 0x1d1434586910f52 0x14041f949438e82 0x17ac24649458a16)) (q (w 0x25260738018928f 0x18da4a5c487006a 0x45424c494d8c2a 0x25463d287a2929f) (w 0x254e28183a10939 0x5424aac5eb0571 0x180a4abc2af055a 0x150c2b2495985ee)))) (q (q (q (w 0x25763cc86ba92b7 0x1e3c35e495f8eae 0x1e6438346bd8dd6 0x1cba35dc6bb12c3) (w 0x185431d49638f26 0x259e3d2875492cb 0x25ae29489698f46 0x1e2634a87890bd9)) (q (w 0x17f24b6c34b0471 0x1e3c375496f8cbe 0x25ce28c849892e3 0x1e1c3a1497588ee) (w 0x24a437349778ee6 0x25ee1a482e692f3 0xb8a4bec5e70a9d 0x259c39e497f8692))) (q (q (w 0x1b9a4c0c48b12cf 0x1d743ad49838d2a 0x1ba24c3c70d130b 0x262e1a7898992c2) (w 0x126a4c6c9850a4d 0x141c24c498f874e 0x264e2f186449323 0x1d5a4cac6910f55)) (q (w 0xde424349978f32 0x266e30a86389333 0x12724cec2a912fd 0x268628c899f8752) (w 0x1c124d1c3370c91 0x1e943ca49a58f4a 0x26a63528108934f 0x1fca4d5c9290e09))))) (q (q (q (q (w 0x1bcc16849ad81de 0x26c6232853e935f 0x18fa4d9c0ef1089 0x1a0c35449b58b2e) (w 0x1aa64d583568d07 0x21e24dbc6910d7d 0x1d4c39a49b981de 0x26ee11383e30dbe)) (q (w 0x624dec0e10031 0xea400c49bf81d2 0x89c34386e09383 0x270e48e848a8dc3) (w 0x253a4e2c5e90a9d 0x3ac4d6494f8a32 0x134427083f2935b 0xf6420383da938f))) (q (q (w 0x1aae34386aa9393 0x1ba24e5c2470471 0x22b400c49cd8f32 0x167431f48ad9076) (w 0x1bba272c4e5139f 0xea424d49d18eba 0xd061a0823893a7 0xd624d2c9a50f45)) (q (w 0xd9c4e049d59312 0x6640cd821a9383 0x27663d2876c93af 0x17524edc60f0c91) (w 0x136c29a49dd8b2e 0x1b7e36f822693bf 0x27860c2850d0a79 0x177a4f1c4350b89)))) (q (q (q (w 0x12324f2c59f052a 0x130c0ad49e7923a 0x674172881893d3 0xe8c45b49eb8336) (w 0x26ac1a949ed875a 0x1a5437982d493df 0x219c14f82b90dce 0x21fc06e801901ea)) (q (w 0x66c24c80f905ba 0x27c630184770396 0xae44b8c9710f35 0x27d6261862913e7) (w 0x231a4e3c9c71295 0x27d430489f78a32 0x1e3c3cd49f9853e 0x27f64b8862893f7))) (q (q (w 0x6ac30389ff857a 0xbcc16c884d0bf6 0x26fa4fcc9f910fe 0x27e443389bf81ea) (w 0x103446285551176 0x12a41f984df0826 0x271c3fd8603096e 0x28060cd88c108ee)) (q (w 0x23124fcc4c313f1 0xe1445d89f90cd6 0x219c2fd84b107e6 0xd400c80e901c2) (w 0x271c3fd8a01090e 0x11dc30185fd13e2 0x66c1b388c1076a 0x235a460c56d00aa)))))) (q (q (q (q (q (w 0x27c61a983370cca 0xae437486890e0e 0x27e60f48881053e 0x280630484c30c51) (w 0x199433588d711aa 0xaf4375868b0f36 0x27e64fc884f0356 0x82412980330385)) (q (w 0x232c1bf85550ab2 0x180c0cd886913f2 0x3c400c49f98bfa 0x62501c9c708f6) (w 0xd9c502c0ed01ca 0x282623b8498940f 0x8c4258864d0c41 0xb042fd4a0b8466))) (q (q (w 0x24a43ca4a0d9416 0x47407a8018941f 0xbf423b8a0d0932 0x283c1684a0d859a) (w 0x283e30483370c52 0x1f4a508c6650fd5 0x2182509c7d105de 0x284e50982f505f2)) (q (w 0x1f7a502c19b1409 0x10fc0d585d90b32 0xd6429382bd04fe 0x1a2c38387570dd6) (w 0xfcc3cb879b0d12 0x13a425886070c52 0x1f2424c85fb0986 0x1f4c4e382dd05b2)))) (q (q (q (w 0x11dc50287e50fd2 0xb42502ca130336 0x1c141a94a15866e 0x28664f782d0942f) (w 0xa7c5088a1b866e 0x7a417b87d30fa2 0x287630181cb0f9e 0xd4c4b0c9610f2d)) (q (w 0x1b3c3c78708943f 0x1472511c3591443 0x5cc2198a258966 0x66c5034a2782f6) (w 0xdfc2ac4a0780aa 0x6840d587df1453 0x28b630f85fa9457 0x137c15e89fd0fd1))) (q (q (w 0xf72517c487096e 0x28ce1bc8a3188ba 0x130c51ac9fd056d 0xb340fd82fc946f) (w 0x1f3c1078a329473 0x286c3f54a399472 0x18245084a3b8cbe 0x1fa45158a37147b)) (q (w 0x19743f54a3f8cd6 0x13a4521c4f11483 0x1e5434a873d0916 0x130c51f85e50c52) (w 0xb6c3e7866b0fd2 0x1f4451c87d305e6 0x26fa522c5fd0c06 0x17c45224a478336))))) (q (q (q (q (w 0x28fc2f285eb145e 0xbcc3e78a2b06f2 0x180c2fe8a390fa6 0x122a515c38d0fa2) (w 0x1cf43758a2f92aa 0x1e543cd86950d16 0x28e626184f10c52 0x185c30d87e90fd6)) (q (w 0xcbc50c4a3f8c0e 0x290250cc7eb0cba 0xc3c24384a91436 0x38400c82b30702) (w 0x17ec14e82d90fa6 0x28ac1f98479147e 0x280c3e48a470fa2 0xe9c1d187db0c06))) (q (q (w 0x72c0cd838d06ce 0x1f942b6856f00aa 0x121c01a89bc861f 0xb643e98a3b09ce) (w 0x66c28f85fb053a 0x290a4dec1530396 0x1cf4168848b065e 0x28f43144a2b8de6)) (q (w 0x130c51586950f2a 0x28ae2fe8a3b0fd2 0x1494261866b0fd1 0x122c39e86950eaa) (w 0xb6c32e87eb09e2 0x1f4c14f8a2a947b 0xd9c4de846f147a 0x180c02a81cb071a)))) (q (q (q (w 0x19ac2fe49bd8bfa 0x1f4c16d817c9457 0x37c37582b9053e 0x1e6c00c868b01ba) (w 0x130c2438629006a 0x181c51587e909ce 0x10dc21989bd0be2 0xd9c24483b507da)) (q (w 0x180c02a819b0a3e 0x37400c49bd82a6 0x12c42438499006a 0xbf251ec4770956) (w 0x28f42fd8a3f85b2 0x11dc50e83f303f6 0xd9c4de87db075a 0x15b42b780550336))) (q (q (w 0x17f4301830f0fca 0x28ec50549bd8fa2 0x66c3e981f3053e 0x19ac5024a3b8396) (w 0x17f43018a3b059a 0xbf2502c1fb07ca 0x17ec502849905ba 0x287423b81fb147e)) (q (w 0xd9c4de83e5076a 0xc3c2b6856f00aa 0x26f63e886030bfa 0x1f4c14f8a0f1421) (w 0x28163e887e90396 0x1994310831502f9 0x138c50282dd05b6 0xfb421b8433096e))))))) (q (q (q (q (q (q (w 0xd9c2f889c71296 0x180c3f280550336 0x252e4de87c90bfa 0x16bc1f189630efd) (w 0x12e4507c339140b 0x18a448d8645097e 0x1a5434587950f52 0x1824245873d0e82)) (q (w 0x10cc32e87eb09e2 0x11dc3ed83b50836 0xb6c16c85fb08de 0x1541c6836705fa) (w 0x28463f487d50fc6 0xd9c1da8477138d 0x180a50ec0550336 0x19ac5084a3b85fa))) (q (q (w 0x15b42b7855f03f6 0xc3c4a585fd0c06 0x1ea43a289c29423 0x1bdc37d868b0d22) (w 0x1a4619b84f105a2 0x7a43e9829f1432 0x10cc3ed8a110f9e 0x1f244a58a1d075a)) (q (w 0x72c1c687d1137a 0xc3e18787e50ade 0x1d024a5c6650bf9 0x122c3d487418f1e) (w 0x1a442f285eb1346 0x19ac506469189e2 0x252c3f586910fb6 0xbdc1778a1303e6)))) (q (q (q (w 0x180c2fe830f056a 0x72c0cd838d06ce 0x1c92187c56d00aa 0x26f63ac87258f1e) (w 0x283629489c38792 0x1bda508c6150ca9 0xb4437bc7a90f1e 0x1bc3d74a198c92)) (q (w 0x28fe3c6867a943b 0x8e2520c0050db6 0x1e3c3674a438642 0x290e18d8a42948b) (w 0x16ba51fca3f0e61 0x182448d86450672 0x292e18a86209493 0x18a2526c5f30cb9))) (q (q (w 0x18a2527c6890f2e 0x294e2958a51925e 0xf8a52ac29f056d 0x17842a64a3f947e) (w 0x2966278848a94af 0x296e0a484d30969 0x8e252ec29f05a1 0x153a18ec31d064a)) (q (w 0x25a43244a5f8356 0x5d4188834c94c3 0x1a1c342434d82f6 0x1a1e15685fa8d0b) (w 0x1d12531c7570a49 0x1bee37d8a658eba 0x8e2533c1ab0401 0xcdc52e4a69855a))))) (q (q (q (q (w 0x29b619b8a1894d7 0x18a2537c6170bf5 0x265c3744a718c12 0x29ce497852a932f) (w 0xd4a53ac7950c51 0x29e62928a77930e 0x18a24c0c9810a49 0x26241a94a7b943e)) (q (w 0xfca53ec2b91313 0x17742eb842b0b42 0x29442924a7f86ce 0x177412685d494a3) (w 0x2a064b38524849b 0x2a0e2ea824d0b4d 0x2a16136820d03e5 0x189a543c61d0471))) (q (q (w 0x2a2e1ac8a8992c2 0xb52546c29f1435 0xa7c24886fb8df6 0x17ea547c4f10206) (w 0x24b43574a4b9496 0x1ca2548c1350c5e 0x1b4e3698a938eba 0x4d435bc6930d6d)) (q (w 0x2a5e07c8132952b 0x19f454cc67b0009 0x26be34a89ae8cfb 0x4d254dc6af0269) (w 0x51c0bb4917922e 0x28b623e8a2c953b 0x1e1254fc071078d 0x16342ec4aa18dc2)))) (q (q (q (w 0x4ba552c43f1547 0x10fc2ec4aa781f2 0x7bc53482e29553 0xaa41654aab8336) (w 0x244e48986ce955b 0x1bf236ac6930da9 0x79411c46fd8d26 0x1a4e34986f0955f)) (q (w 0x14aa520ca41044d 0x1b6c1134ab1937a 0x2ace2f482d08db7 0xf8a55ac5e10a95) (w 0xc6411c4ab78e62 0x25843174319863e 0x2ae63328906863f 0x2aee332866b1219))) (q (q (w 0x144c55ec1490969 0x16409a4abf8c36 0x1ba43cc86ae9583 0xcdc3548a149587) (w 0x1c9e3c387268d53 0x38c1594ac58d66 0x2b1e562813481c7 0x1e8c50a85e51345)) (q (w 0x5fc3d94ac98de6 0xbbc5564acb82f6 0x2b3e3848356959b 0x4d4568c9150a55) (w 0x2466177891895a7 0x285456ac5e50c91 0x24ae495813295af 0x19d633b86750009)))))) (q (q (q (q (q (w 0x1b9a33bc70706b1 0x1e1c3684ad9924a 0x23ba56ec6b315b7 0x2b7e0d081ab0ab2) (w 0xa7c37dc6fb091d 0x3e42484ae18206 0x2a1e2c58a8695c7 0x2b9630d85130cb9)) (q (w 0x298e34484e914c5 0x1ac2573c0ff0265 0x2bae3848ae98f1e 0x2a062788a8114b1) (w 0x2a12576c6150cad 0xccc5504a858336 0x1914324826b0b5e 0x4d456182ba9543))) (q (q (w 0x2bc6033813495df 0xcdc5648695142d 0x1541b38a469593 0x2bce1778602948f) (w 0x2bd624785eb05a9 0x26fa57bc3890ab1 0x17ac24749bf86ce 0x1bcc39e8af495f3)) (q (w 0xd64575813295eb 0x2bf6038813295f7 0x2bfe304833714f5 0x2a92580c3490cb9) (w 0xd64294862704fe 0x2a9638287550f2a 0x2972581c1ab0405 0x13a424c4b0593de)))) (q (q (q (w 0x4bc583c52501f2 0x1e5c34486af0eae 0x271c3fa84c30c52 0x2a3423b888f1116) (w 0x1540e5819b06ce 0x182450d888e938f 0x72c1d689c70bca 0x223a4e3ca2b061e)) (q (w 0x280a547c8d5151e 0x280e02a819b06ce 0x17ea584c1cb1519 0x5f40a3862101c6) (w 0x280c1f684370866 0x3e419789f50fea 0x124448d846f0bd6 0x1a5439e87a314b2))) (q (q (w 0x222c44084f1154a 0x271c54786091612 0x72c0cd838d0c82 0x28ac187856d0ade) (w 0x179431440e3948e 0x1e5c547c2b9138f 0x1d5c584c6890dd2 0xa741978a7c9617)) (q (w 0x11e430d85fb0cba 0xcbc3838352961b 0x181c374865d0d12 0x1ba2587c9f50572) (w 0x130c15c8b0f14c6 0x38c332889094c7 0x2c4655c8a02961f 0x189c551c27f1545))))) (q (q (q (q (w 0x1a54382879506b2 0x2b8408185e315ea 0x10ac1d6866511ae 0x15bc0e5838d1622) (w 0x2c461878b0f01c6 0x2c4407186651019 0x11dc58382d49623 0x1a2446b86f30eae)) (q (w 0x1b9c3748ae10d2a 0x298c4fa82b90bc6 0x72c1c68b110986 0x2c3c14f80e30ade) (w 0x274415c46f3861e 0x1bcc55d49d18d6a 0x259c29440e381c6 0x2b1409946f38922))) (q (q (w 0x28e63048a3894c7 0x4d2562c29701a9 0x1cf434a8ae18d5a 0x1c41c6846f14b2) (w 0xb6c16c817d1496 0x13c449080f90c06 0x231403886651576 0xfb421b83a30866)) (q (w 0x240c187856d071a 0x235407181e910ba 0x255452c4a4b9456 0x1a2439e86e9160f) (w 0x2c3e35686af0d2a 0x1cf43b3897d14b1 0x1b9c37686950d1e 0xdfc47781ab057a)))) (q (q (q (w 0x1f1423483dd06da 0x2c3c09a805900d6 0x235452583b51576 0xc3c02a838d06ce) (w 0x28ac07181e910ba 0x2b7c1c288ee92fb 0x1ba436882bd1606 0x1acc1f986890d1e)) (q (w 0x17ec09a8a3d0d5e 0x2314301807105b2 0x25f41d383ad08ee 0x66c1b3890310ba) (w 0x28ac2b680550396 0x1a3e18780e303d2 0x200409a8add1605 0x121c3f8838500e2))) (q (q (w 0xfcc52884b70986 0x162c3038a3d1406 0xb6424c85fb09d2 0x11dc460860305ba) (w 0x66c1b383a7075a 0x7a42b680550396 0x1b46347830f01c6 0x10cc32684b10a39)) (q (w 0x1643448a9a8c9b 0x102431483dd0f2e 0x17c41bc8487096e 0x1d5c294497d8c0e) (w 0x191437484210d12 0x6ac3d182bd1542 0xdfc55288010d2a 0x8e424384f10476)))))))) (q (q (q (q (q (q (q (w 0x186c30f84ab101a 0x20143f8897d07e6 0x280c1da87fd0fda 0x162c02a819b06ce) (w 0x5f234ac6070be2 0xd9c01a801901be 0x2b2a4bec0550336 0x14ac15e80c303fe)) (q (w 0x1d5c375813506b2 0x1a2434586af0e0e 0x139c31487970f36 0x121a0ffc51f096e) (w 0xb7416d81ff12fa 0x193430385f10c06 0x10dc1f683e50a3e 0x7bc34786d10d2a))) (q (q (w 0xc3c51580e303d2 0x5ea0ffc55f0ade 0x23c20afc17d02be 0x217c0d081ab0ab2) (w 0x189c2f28609056e 0xd6413f85d90b1a 0x193637387050f2a 0xa240bd817f0f8d)) (q (w 0x1a261a98359065e 0x1a2e3c786b10269 0x1ac603886958e12 0x35406b80290031) (w 0x9fc344817f0236 0x1a261ac82890f8e 0x1a2440684c31521 0xd6413f85d90b1a)))) (q (q (q (w 0x217c46380710d62 0x1c445b46898336 0x5ea358ca39026a 0x1c40bf813301f2) (w 0x1bae45b87bb0ffa 0x1e8438886f1160d 0xa2435886ea8de3 0xeb421b8433071a)) (q (w 0x1e64357830f0746 0x17642c686270f2e 0x18242b7842b04fe 0x189c378884f0d1e) (w 0xcbc13f85d90b1a 0x1e9439e835306b2 0x38c34486090c9a 0x10ac21b83ad0746))) (q (q (w 0x15b42b7830f0866 0x1a3c1c6836700aa 0x13c42c88aa08d63 0x1824407884f10a6) (w 0x1c458146eb8afa 0x296445b88cb0de3 0x16342aa86eb12aa 0x1ba43cb86cf0c4e)) (q (w 0x1c1c38487990f1e 0x1e8c34486090d62 0x72c32687a50e7a 0x1541b3838d0abe) (w 0x10cc20d856f0ada 0xe8c1d684370856 0x199434780e3061e 0x213c278885e8c9b))))) (q (q (q (q (w 0x27b427888c68d13 0x1a2454f86b18746 0x1c8c3ab85250cca 0xdb418783ad071a) (w 0x297c47846cf8c9a 0x684332855710be 0x1784304858d056e 0x1e5c314862f0bca)) (q (w 0x1b3c3cc86e90ec6 0x19341b6868f0ada 0x11ec15785fa8d9f 0x2a7c3698b028dd3) (w 0x40454c46d380e2 0x1cc4490878d01fa 0x23a446583e309e2 0x1b4c478882d113e))) (q (q (w 0x1e8c52446d380e2 0x2a943c987a50efe 0x1bae1f186090e5e 0x224c45f88c70d62) (w 0x1ac61d1841b0abe 0x215c42f86890dd5 0x6c35886d31092 0x199437480190712)) (q (w 0x130c25f84b903fe 0x1a3c326836d0d9e 0x157c0cd81cb01c6 0x15b402a8367071a) (w 0xc3c1d6841b0ade 0x12e42388a808c9b 0x13c43048a508d63 0x1400d89488d9f)))) (q (q (q (w 0xf8c398878d0cf6 0x1b3c26184bf0fe6 0x248407e81010d62 0x1c4332887909e2) (w 0x218c4388867108a 0x193443488771026 0x1541b3838d0336 0x106c5238a2b061e)) (q (w 0x1972326c3a3075a 0x199443c467b8686 0x21a443086910d63 0x72c32681e901c6) (w 0x17f41d68a47071a 0x1b4e54a875e8c9b 0x126403884e9122d 0x11dc17982dd108a))) (q (q (w 0x1bae02a8367076a 0x21dc2618aff0d61 0x1fcc26186eb10c2 0x1b4443b88731406) (w 0xd9c1da86031182 0x17f45238a2b061e 0x1ac2368c0550c9a 0x1d5429286b189e2)) (q (w 0x2bd43f987a50986 0x21dc43981031406 0x72c071886110d2 0x291c515830f071a) (w 0x1b441d3864d0bfa 0x1634304862a81c7 0x11a433285d910f2 0xd6413f82890f6a)))))) (q (q (q (q (q (w 0x1d6c3ae870d0f3e 0x1fcc26186b10a4a 0x21a443988451406 0x19342fe8a470ade) (w 0x180c07182f3074e 0x1bbc547462b8da2 0x28fc49b46b18f3e 0x1a2448288411166)) (q (w 0xf741bc83f3161a 0xff421f84e909de 0x149402c80fd094e 0x4bc0ab815b0a56) (w 0x1ad435f875b026a 0x27e451c86b10eba 0x15b41b3838d0986 0xbcc1d38a470ade))) (q (q (w 0x180c326830f01c6 0x28c2187c62b0da2 0x11e41c083f30056 0x7fc37485fb0032) (w 0x15b41b3819b061e 0x19342fe80e305b2 0x18ac368860300aa 0xc3e5408ab883ff)) (q (w 0xc3c26180f1100d 0x1ba42fd801908de 0x66c0ff858b11a2 0x17f42b68367071a) (w 0x38c16c83a700aa 0x21da071c6d10c06 0x291c2fe80e30d1e 0x14aa071ca071456)))) (q (q (q (w 0xbd430141ff930e 0x15b63d286ca861f 0x17f2315c2fb0c05 0x262415b464d9576) (w 0xf8c4b1874e8d1f 0x19ea368c4fb0d7f 0x9cc05f467b8c3a 0x1cc614483588dd7)) (q (w 0xcb239ec2f90c05 0xae2194c329045a 0x26ac16b432d92f2 0xbbc2ff474f86ae) (w 0x1d8e28385368eb7 0x155a3cbc5071411 0x19c44724799881e 0x17f433285fd01c6))) (q (q (w 0x2306177899c900f 0x5f249bc7a50ec1 0x252619f811b0296 0x258e2ee840b0bad) (w 0x35a4bcc0710409 0x24dc3d1497d816e 0x26763c787a8926f 0x17fa4cac9951235)) (q (w 0x15142ba49ab8ce2 0x27ee4fd876493f3 0x140c24b4a038c4e 0x11f427e8496940f) (w 0x28f623f849a9473 0x22b251fc4770935 0x1ac3dc4a47823e 0x143432c4a4980e2))))) (q (q (q (q (w 0x269e4d3876c9497 0x8b415581c50595 0x269e4d38564838b 0x2a3e029805505c9) (w 0x2a462d585ad1375 0x15ca54cc5e70ad1 0x116c29f4a9b8a8a 0x1d963c7876488b7)) (q (w 0x69c31689fb0a99 0x260c3d1462d8b22 0x260e4ce87708f47 0x251643288731289) (w 0x14f23b9c7870ee5 0x141c29e499d88aa 0x1154281853c954b 0x15b62b6876c9597))) (q (q (w 0x16a42bcc38d0af1 0x72c07c82e48edb 0x1d9e3c3876695bf 0xc5a57ac0b704f9) (w 0x135c31f4147828e 0x2c362cb8638960f 0x15d24e5c26f1395 0x1ca41e44b0f8096)) (q (w 0x17bc32b47298eba 0x2c4e20b80ae9623 0x1272342c6850009 0xbc06c4b1589fa) (w 0x2c6605b817a962f 0xd0258dc0b301ad 0x8c41954341868e 0x2c7e2a18566963b)))) (q (q (q (w 0x1c3a590c3ab07b5 0x11ac06c470f8e22 0xe4c2a185689647 0x2c9e14487c2964b) (w 0x1d12594c0b90879 0x1441704745932a 0x1dc63c78770932b 0x1e3e2cc837b0aa9)) (q (w 0x191a595c5450ae1 0x16ec5434b2d8c12 0x25b4597c65b0cb2 0x156a4b6c5b30cf6) (w 0x2cce31b8b318bde 0x2a1c11c83430cb1 0x24e621d8938966b 0x7d2026c04d0dd5))) (q (q (w 0x67415941f58336 0x18862c586208567 0xeea2e2c5870b89 0xd9c1d943bb86ce) (w 0xede1b383b68767 0xed22a3c36b0a8d 0xd941c543b586ce 0x7ce0cd81f28717)) (q (w 0x7da0fcc19b03f1 0xd9c1dc41f78336 0x169e2c285a68773 0x71a0e1c1990385) (w 0x6640e441c78332 0x1bae2c389e28393 0x16524e5c1991395 0x15f42c945958afa))))))) (q (q (q (q (q (q (w 0x76e0c981da8b27 0x7720efc19303bd 0xd741bb41dd8326 0xe6e1af839a86ef) (w 0xe721cfc35f073d 0x15fc2d8439d86be 0xdd61ae83748b63 0x6ca2d7c57f0b5d)) (q (w 0x48c4d041b38322 0x278e17986029343 0x29fa59bc66d0c01 0x8d40e24a7f845e) (w 0x24f61f8893c838b 0x12548c57f1521 0x19e400246818d02 0x1633f80048cf3))) (q (q (w 0x89a013c68d004d 0x1b64113467f8dae 0x89e36e82268d1b 0xc1a36bc6ff060d) (w 0x1cb41f143078e02 0x1b7639783e28db3 0xf8a37fc73307c5 0x1cdc1f147018e6a)) (q (w 0x17b63c585ec87c7 0x1a8236bc7a50dad 0x1e1c01346a18f0e 0x1ad63ae86b4804f) (w 0x1a8a360c7110d81 0x1c4418346a38e22 0x19fe3c8867e860f 0x19e236cc7910db1)))) (q (q (q (w 0x1e4c34646798f26 0x1b763c986dc8d1b 0x1b1a361c78d0d85 0x1e3438a46c78f1a) (w 0x1c563c6871c8e23 0x1238bc7830e2d 0x1e0c11340058f06 0x1bfe3c186fe844f)) (q (w 0x1a7a34ec7530d39 0x1d4c35c469f8ea6 0x1c663a987188d73 0x1d3238ec7530e3d) (w 0x1d4c3a8471f8ea6 0x1a063a986808e5b 0x62380c7530e01 0xda400c43eb87d6))) (q (q (w 0xd961b2801886d3 0x62397c81b0031 0xd6c00c47339152 0xd9e1b3801886b7) (w 0x621b5c36b0031 0xfc400c43e787ce 0x1cd6425801887e3 0x6239bc8a10031)) (q (w 0x22c400c474d912a 0x1d4e45a80188ea3 0x623aec8990031 0x229400c478390fa) (w 0x1e2e3eb80188f0f 0x623c6c89d0031 0x1fe400c479190ca 0x5e00b83f28033))))) (q (q (q (q (w 0xfca3c9c81f07e5 0x4c1f9400d801a 0xfce41b87928027 0x1cba2a3c19f0a8d) (w 0x20d4399418f831e 0xd6e40e835a8e5f 0x1cd21b5c19f06d5 0x20bc39b47339022)) (q (w 0x1cde411874c8e6b 0x1d4a3a6c83f0ea1 0x209c3ae47519086 0x1d7640c87828ea7) (w 0x1e2a3c1c8330f0d 0x20ac3c647878f9a 0x1e3640a87908f17 0xb9a00cc7ef0031))) (q (q (w 0xfa449e47919556 0x6ac4e282b68f27 0xa8c1508a408f4b 0x1fbe1bf83dc8faf) (w 0x1e964e6891f0f49 0x3400980171159 0x1bf416947f991fe 0xa54193481b8f5a)) (q (w 0x18fc31b85df0c32 0x95c31d481d8b2e 0x20de1a082e2903f 0x212e07280ed0e65) (w 0x15f412084011375 0x21ba432c54d0a9e 0x19f243ec8670726 0x12342488473072a)))) (q (q (q (w 0x226622a8534912b 0x22762d981e90ae5 0xada450c4e30c7d 0x3e424d48a593aa) (w 0x22c601982ca9153 0xf2a0e2c1c50556 0x75452048b59562 0x185432c41cf839e)) (q (w 0x271607d867c927b 0x2c7a4eac4ed13b5 0xaac0a349db83a6 0x64c0c882009483) (w 0x144423e8a5a9557 0x143534a5b8c2e 0x17434240058216 0x25a42924ab180ca))) (q (q (w 0xa9407d82d29673 0x7440e686e10d0a 0x81c10281ad034e 0xa9e15382d29677) (w 0x2ac459d4b3d81f6 0x13b42924ab1967a 0x2cfe28787f89677 0x2d06576893d0872)) (q (w 0x18ea5a1c5eb05a5 0x12ec59d4b458c32 0x2d1e07d812e9677 0x15a25a4c70f06b1) (w 0x3e44a04b4b83a6 0x2d3624b849b09d2 0x18ea5a7c0f31011 0x266c5a08b518826)))))) (q (q (q (q (q (w 0xe844914b418c2a 0x2d4e26f89989247 0x2d5628b85110ff1 0x11dc5a981250932) (w 0x2d660e882d496af 0x241c00680130ea1 0x27c04280d896b7 0x2c6e03c8b1a96bb)) (q (w 0x267a4e2c0ff1389 0x3a4456899f8246 0x11dc243838116bf 0x25064a8894096c3) (w 0x2d8e3af87550dfa 0x15f42c186271201 0x2d9e2c1862496cb 0x2da6314860b0da1))) (q (q (w 0x12724e9c12313a5 0x18343144b6b8a2e 0x2d7458d88ac96db 0x2dc62618b4e96df) (w 0x2dce08e81231159 0x191a523c127148d 0x126a5bac26104c6 0x1de42ca4b77824a)) (q (w 0x9041fd8b798db2 0x15f45bc4b7b8afa 0x1b6439c4b798482 0x125a5bec44d0e73) (w 0x1a1438d4b7f874e 0xd1457a4b8186ea 0x2e0e3308a1095eb 0x28225c2c3491279)))) (q (q (q (w 0x3e45044b87824a 0x1aae35583e29713 0x80a5c5c5810a99 0x15f45b34b8d835a) (w 0x2e3e2c8862e96cf 0x163c1fb8ab50c49 0x10602085689723 0x2e4e131825f163d)) (q (w 0x108c5cac4270ac9 0x2e5e03281348847 0xb42020c03f0081 0x16cc2ee4b99865e) (w 0x2e762a1854a9737 0x2ada5cfc0710405 0x4941744ba18882 0x160c2bf86449747))) (q (q (w 0xccc3088648974b 0x2ea62a18040974f 0xf225d5c32f06a5 0x10843224bad80e2) (w 0x2e2a5d7c4f30a52 0x16443134b8b8afa 0x2ece19983529763 0x224255acab50c4d)) (q (w 0xdc1b24bb58a32 0x2ee60388134976f 0x2eee2c88a571761 0x1cd2573c05d15cd) (w 0x2ef600680170026 0x19725dfc2410c5d 0x1941034bc18b66 0x11dc4c74bc3835a))))) (q (q (q (q (w 0x4d456e8206978b 0x2f262d98576978f 0x2eda5e5c5e1175d 0x1e042d74bb78332) (w 0x2f3e3088646979b 0xc845e8c59f1335 0x7160e2823897a7 0x11642da83ad0879)) (q (w 0x25925eac5170172 0x72c17449658cc2 0x5c1b34bd781f2 0x1c043bd859297b3) (w 0x2f763c285ae97b7 0x1b7a5efc5bb1485 0x15ca5f0c281050a 0x2f4a5f1c5b703de))) (q (q (w 0x4c3a94be58cc2 0x2f9e4688017001a 0x26f629489bd0795 0x19225f4c70f1765) (w 0x2dba5f5c70512a2 0x2e1c4694b6f82fe 0x1cb45f04bed89d2 0xd4c0ac830509f6)) (q (w 0x18bc3d0870f0d82 0x107c1f0858f07fa 0x1cb65f6888c89f7 0x176219ec7030679) (w 0x197428787f908c6 0x11dc2fd85470b66 0x16342c789bb0836 0x18bc303860b065e)))) (q (q (q (w 0x22ac47f8a5106a6 0x1c3c485888d0552 0xa243e1827f0ebe 0x1d5c4968b6d0502) (w 0x20e447e88ed0a4a 0xd6439688d3050a 0x1cb4292875f0e1e 0x2db44b08bb28e07)) (q (w 0xd5c510820497db 0x18243968a5097df 0x55a381cb710e06 0x2f8430586b9028a) (w 0x24b45a38b6d0c52 0x1d7c3ab86b70d82 0xcc415283068e5b 0x1cec314868d0f42))) (q (q (w 0x1b44226860b094e 0x1cb4295841f09f6 0x23f441c80f31012 0xa1414082891156) (w 0x3cc3968808889b 0x23f441c852b09f7 0x1b6c5c6867c8e5b 0x4cc19880fb059e)) (q (w 0x1adc36a835315ce 0x182c31487a10e1e 0x1cb420f84450da2 0xa04142844d00e2) (w 0x2dc445588fd1072 0x1d7a167c8ed0e06 0x2e445b4444d9692 0xd64383891f125a))))))))) (q (q (q (q (q (q (q (q (w 0x23f4226852b083e 0x14aa396cb711156 0xb3c396473b889a 0x20e427d42cf91da) (w 0x11345b8852511fa 0x1c0c1678b710a4a 0x6b40328026859f 0x14ac33e83f707fa)) (q (w 0x1adc4c28b3d15ce 0x1e843ce879f0dfa 0x1b6c4dd858f0c4a 0xf8a226c281050a) (w 0x29143128ab10b1e 0x1c1c3848929125a 0x13b422683570e0a 0x2fb419b860909e6))) (q (q (w 0x113459c89a2889b 0x1c0c167860916e2 0x23b445588fd1072 0x11362f7865c859f) (w 0x2d7a27dca470931 0x126a381c0f509d2 0x22b2396c3a9024e 0x11dc07a872d01d2)) (q (w 0x11c4e487f88f3b 0x248c24b849b0a1e 0x1962491c3a908ee 0x18543308bd30682) (w 0x2ac63878352948f 0xf244dd8be90e55 0x127c404838d0982 0x23f441c847701e6)))) (q (q (q (w 0x1c414082851156 0x11dc24f4ae79186 0x1cac1e4838d1673 0x1c42908ae71692) (w 0x13b427984e91186 0x270e4e1852a95cf 0xccc5a3c69506a5 0xe344e184451376)) (q (w 0x23f441c8477093e 0xa1414080711156 0x2da634a835896bf 0x13b40928ae716be) (w 0x13a4523890b09e6 0xb3c48488ff1076 0x234c44688c300e2 0x2bb45ef8b40948f))) (q (q (w 0x20ec3308bd30682 0xd4a573c90911fe 0x18463088b4197d6 0x80a5afc9bb0666) (w 0x2dc636a82e90396 0x11045af84bb169d 0x1b4c2944b4f87f2 0x23f441c8b4f0da7)) (q (w 0x242c14082851156 0x2d3e461807115ce 0x2d3c5afc07116d1 0x2e9c4dd4b4f9186) (w 0x1d7c0388a9496d3 0x291c5a78a958a4a 0x230c16788d3111a 0x71652181c4948f))))) (q (q (q (q (w 0x16742ed84090c6d 0x143c28a826f0ff2 0x7142dd8a110cae 0x20ec30a866117a6) (w 0xd4a0e2c90911fe 0x2d1a5a7cae90e12 0x242c5c6c33700e2 0x4ac1668301038a)) (q (w 0x234c4618a4703f6 0xc040e24a47859e 0x186431e41c595ce 0x234c3ce888c8603) (w 0x1a045f0479d948e 0x12dc5aa8b6095cf 0x1bf44a88b4c96c3 0x2d84292875f0eaa))) (q (q (w 0x3d45a988ad0752 0x1c0c19b847701d2 0x242c4848a470f3a 0x7ec46982cf038a) (w 0x2d5424e41c58256 0x24a44a042cf96e6 0x1e762b682048e07 0x250635987270795)) (q (w 0x1fe2523c5f1090d 0x24ac16b4b4d89be 0x2d8630b87f89257 0x150c4ed84250ad1) (w 0x11dc5bf4b9183a6 0x2e9e2d4864496ff 0x59606c816501a5 0x1fe25e9c3a707b5)))) (q (q (q (w 0x29c25efc45108ba 0x186431c4a1f943e 0x2fb651588c497d7 0x14c07480f50e6d) (w 0x1c423b8499092e 0xd5c59e8ae697e3 0x1eb438786fd1766 0x224c5f683371236)) (q (w 0x19402e8821117e 0x13a428c88c700e2 0x714579887f17e2 0x16dc2bb4ae780e2) (w 0x2fc634a835697db 0x125c09180f506cd 0x2fce23b80e90932 0x2fd60e28af31032))) (q (q (w 0x121c48bc4b7122d 0x2fe60098bb697ef 0x1fd45fdc4c314a1 0x2ffe006838a97fb) (w 0x18240798bfd111d 0x137c4e74c01911e 0x3d4162875d0026 0x2ed4600866b0c02)) (q (w 0x13a407485110a2e 0x7145fa8af31116 0x2ed64218bf2939f 0x2ebc2a7835d10c9) (w 0x17a415281cd03fa 0x27541ab81950bca 0x2ed419b82d305ae 0x254449486af123e)))))) (q (q (q (q (q (w 0x2ba43ac87090d5a 0x11dc24c80f90266 0x2ed44178bf2976b 0x17bc2b94bb59296) (w 0x2fce33285b30caa 0x19545fac5ef0ae1 0x2fcc2d980e31803 0x1bf43bb4bf38cca)) (q (w 0x30161a58b2e9807 0xd4a53dc4c314f5 0x13b43804a899512 0x13b455b4c0789e6) (w 0x2ac43d64c0989e6 0x2b9c5da81c49817 0x27b42bb4bb5939e 0x26bc36549ed8b6a))) (q (q (w 0x241c00b8b5a981b 0x2fde23b8bf696b7 0xf1a607c36d09d2 0x1acc24d8727071a) (w 0x3d41f381350246 0x241c288851717fe 0x3a44fb85191086 0x13a419b847717ee)) (q (w 0xe345638a9e93ef 0x11dc28c849b118e 0x24a44a88ad697ff 0x24ac07c8bff15c2) (w 0x2b5e60784e913ee 0x27da454c38d1151 0x27de2748bf706da 0x2ffc09180f50ea1)))) (q (q (q (w 0x13a45fb836d01d2 0x182453d4bff8a32 0x3cc46287fb181f 0x192a608c5fd0cd6) (w 0x4cc35b85af0f5a 0x126c38a80f90f02 0x1caa1cfc38d073e 0x11041cf8a9f1562)) (q (w 0x2fdc608836d137a 0x2ffc27481c508ee 0x74c4fb81cd03a2 0x2ed44e78ae715ae) (w 0x273e4c38524873f 0x150c0e9879d0ad1 0x27de092897e8f3b 0x2b5e1028add0265))) (q (q (w 0x197256ec4b70a49 0x11242954ae7886a 0x2fde2618524976b 0xb2e0ce81990595) (w 0x126a48ac9150a51 0x30460918bff8762 0x304e07980f50031 0x2f661d083a917b1)) (q (w 0x3056304833714f5 0x305e382892905a5 0x29ec60cc3530bca 0xdf61be83dc9837) (w 0xd6260ec31f06b1 0x145c24b496192c2 0x274c3ae4c1f8742 0x308623b80f501d2))))) (q (q (q (q (w 0x304a611c07907b5 0x1c0c50b4c1381d2 0x3e408e8751066e 0x309624b849b09d2) (w 0x3a43a88c150e99 0x11dc4e98c1301ea 0x67453783f29827 0x2d4c074836b06ce)) (q (w 0x307c4e98c251826 0x1c0a537c47701ea 0x9d40f94703866e 0x2b3a609c5750ae2) (w 0x11a41ed4acf95d2 0x151a613c079184b 0x199453745478b12 0xd5a610cc2114df))) (q (q (w 0xcdc3818c298e0a 0xe7c1778c209857 0x3a41b34c2d838a 0x274c092849b13d6) (w 0x3d423b8c2d1842 0x2fba610c39f038a 0x29bc6104c2d83a6 0x14921cfc39f038a)) (q (w 0xe7c2fe4a6f930a 0x11fc1b4439f838a 0x14944b486449843 0x30be091875092d3) (w 0x2a0a618c6090c89 0x137c4a64a838b72 0x252c0e24c338b3a 0xa4405b80d4986b)))) (q (q (q (w 0x16ec1a58656986f 0x30ee07987fc9873 0x220261ec66b0c01 0x30fe1cf81c515e6) (w 0x30ea620c0b3019d 0x30fc19b860914f6 0x235461a88d7073e 0x28ac0e2439f873e)) (q (w 0x2e4c1ab41c5873e 0x2e561c88b94986b 0x152e1b7858f0a95 0x86261dc40f0715) (w 0x108c2944c3f83d6 0xe6e021839a8847 0x310e19a81d705a1 0x3116210841d0ac9))) (q (q (w 0x1dfc2d844238846 0x35c01480d4988f 0x312e14383589893 0x15c4626c8070ae5) (w 0xc4c3104c4f8c82 0x1de42c9464f8c9e 0x1a9e353810898a3 0x2ba629c44b0a51)) (q (w 0xa606a80d70052 0x5dc0ba8277017d 0x315621983ba84ef 0x18da62bc66f0c6d) (w 0x4544c84c598b2e 0x2c3e0248b0e9323 0x149a62dc3931419 0x130c42e492f925e))))))) (q (q (q (q (q (q (w 0x317e2f1848c98bb 0x259e29289670919 0x1e9a630c1190931 0x246c527c609149e) (w 0x19943024c638986 0x319e03e836898cb 0x126c24c8433076d 0x502635c47f18d3)) (q (w 0x31b603a81830222 0x31be52885e312cd 0x362539ca730c5d 0x2a644874c71814a) (w 0x166c0df85569533 0x15c4071857298e7 0x31de2a2855698eb 0x1cca63cc5450aa9))) (q (q (w 0x31f607a8c7b81d2 0x265615489951231 0x149263fc3930921 0x151463a4c8194c2) (w 0x3f408086849907 0x321655b83e3112a 0x321e24889770ac9 0xf4a644c9770ad1)) (q (w 0xdb42434c8b874e 0x323e23b8486991b 0x191a648c37f090d 0x49c51f4c939306) (w 0x325e2a1854c992b 0x13ac64cc47112cd 0x2efc1ac4c9b8972 0x3276232853c977f)))) (q (q (q (w 0x17ea64fc103091d 0xd42434ca18a8a 0x13c419b89429947 0x329e2d48c82994b) (w 0x14d2654c5bb0cb5 0x61c29b4cab88ca 0x32be235853a995b 0x1e2450b4cb18cde)) (q (w 0x32d61d185709967 0x16cc32a4cb78b7e 0x253e23b894e9973 0xd8414f878914e9) (w 0x142432d478986c6 0x19a44f04a758b72 0xd8c1ae8a5e93c3 0x32f612981c29977))) (q (q (w 0x32fe1b1835f1695 0xf62660c50d0cb5 0x146c32d4cc3874e 0x138c31e4cc58b72) (w 0x332634982b8998f 0x1daa665c6151871 0x10cc24d4ccd8d26 0x1af40ab4ccf8932)) (q (w 0x197c49e46bd8572 0x1bb43b3854e927b 0x334e48f8cba99a3 0xd5a66acc1706a5) (w 0x16a42b24cd78512 0xc54188865899b3 0x336e30489a2862b 0x15924c8c4771321))))) (q (q (q (q (w 0x19c42fe4cdd9306 0x338625b8afe99bf 0x17f2671c3370c8d 0x11dc24b4ce58cce) (w 0x125c029849899cf 0x126a675c47719d3 0x11f40094ced8096 0x272424d849d085a)) (q (w 0x33be024805107b6 0x3042678c123093d 0x165c2ab4cf38bea 0x15d40288a3e99eb) (w 0x126a679c3b119e6 0x16940e14cf780a2 0x33ee34982b699f3 0x14d267ec4e90a69))) (q (q (w 0x16741c54cff8a16 0x1bf450a4d018b2e 0x337c44d4d038eee 0xd841af8c9e9a0b) (w 0x34262788cda9a0f 0x2d4a685c29f0571 0xebc24f4d0d88ee 0x343e22883dc875f)) (q (w 0x267a688c3ab07b1 0x165c5f54d138a0e 0x34562d985d497d7 0x281a68bc26f0bb5) (w 0x18243c44d1988ee 0x121c2f886368f13 0xb4a68dc4070816 0x22ca68ec29f066e)))) (q (q (q (w 0x17f445547898f12 0x346a68fc8ab0ce2 0xbe43004d1b8812 0x348e492848a9a43) (w 0xe9c6098cef0ae9 0x34964b5864a99df 0x1fda3c4c6650f11 0x218c3c484c301d6)) (q (w 0x347c44d887b0e7a 0x1e262fe866b115e 0x362348c1d30d21 0x4ba3fbc463014e) (w 0x34a635b8d278206 0x1e243ea8d070e8e 0x1e2451d4d0790f6 0x191c65388a29477))) (q (q (w 0xcdc3bb87ad197e 0x22cc33588af0c12 0x17f451d81c50cca 0x341c68f889b03f6) (w 0x2ac443d87890faa 0x17f433288b3066e 0xa7c659478990f6 0x22cc43183370c12)) (q (w 0x19ac33282f7115e 0xd8c1b085fd0c06 0x1e263c4884910f6 0x22aa43dc6611995) (w 0xdfc1e947898f12 0x2ac61d084511477 0x323a653c3b7092d 0x11f424c4cb386fe)))))) (q (q (q (q (q (w 0x332e08c8a08997f 0x32f62ac8cbd0aa9 0x11941ee4d078bea 0x34ae17a88aa9a3f) (w 0x26d2696c34905d1 0x198431b4d2f8cde 0xb82698c6150b2e 0x180c4554d338692)) (q (w 0x121a695c7891a56 0x7a41724d3589ae 0x34e614e82b89a6f 0x70a69dc6c703bd) (w 0x29346964d3d84a2 0x15a42b281cb0b52 0x34fe04283d4949b 0x19a41f284551505))) (q (q (w 0x35064a382d49507 0xc64520c3431481 0xa5c1488239150e 0x12641d88c209a87) (w 0x12c1dd4c21893a 0x35161e983dd086a 0x351e20184a307c5 0x93c6a4c0370385)) (q (w 0x17bc2ab824f8aaa 0x19ac2cb89b50c6e 0x15a413381da936b 0x114c59441db8aca) (w 0x8e418e83009653 0x4c00b87868603 0x5426a5c7e5001a 0xd045764d4d8622)))) (q (q (q (w 0x40c4a382d29a9f 0x8e26a8c9251252 0x18ec31b82570612 0x38416082b29aa7) (w 0x1f5e3eb82b88583 0x26626a6cd4d02e9 0x2d640d9499989aa 0x1b6c34086c3020e)) (q (w 0x90c31741b38dbe 0x1b0e49689cd056e 0xada5acc41d0739 0x26246aac191032a) (w 0x29bc37749899026 0x2c944bb849094df 0x302c48d4d578726 0x356e5a7812e9ab3))) (q (q (w 0x2fc6035828917e1 0x2e7a6aec1190935 0x20e25cfc1910326 0x11a41ee4d5f95e6) (w 0x2a6e0f78a9a9ac3 0x358e235818b01ad 0x20b24c9c9930919 0xf741b6837f0a9e)) (q (w 0x4d2416c1970322 0x40c16a4d6580d6 0x35a62fa8a289acf 0x20e26b5c5b315d9) (w 0x19ac41c4d6d8bfa 0x30944104d6d9ada 0x15a402c8071071a 0x2b6c3b987b10406))))) (q (q (q (q (w 0x285435486f90512 0x64c2fe86651082 0x1f2c0cb8191032a 0x205c17b880f05f2) (w 0x1bdc32341979abe 0x64c3048a15066e 0x20f46af8817032a 0x16cc42046a99ada)) (q (w 0x20c464185a90d52 0x337c414839f032e 0xbdc17c880f0f96 0x65e30184891ada) (w 0xe7e30484f10c89 0x210430484f114d9 0x205c0ca81931296 0x20a40cb88251abe))) (q (q (w 0x65e6b6883d19be 0x20e2354c4c30a55 0x112c5064197832e 0x20c6225852a8df3) (w 0xed250ac1e517d9 0x2fb62b98a6d886a 0x65c40989cd1aa9 0x1ec4234882c984b)) (q (w 0x80c144882100b2 0x6440c98aab173e 0x355437687670d9a 0x203c61281971026) (w 0x205a3d8c83905e6 0x6540c987b11ace 0x20e23d8cc250dea 0x204c53588411296)))) (q (q (q (w 0x309437a8817032e 0xbd441c482d8326 0x180c3d887cb105a 0x16cc62747b19072) (w 0x2aae33685fc905b 0xada410cb9f1041 0x313e37a8b9f939a 0x14fa146c28d12f9)) (q (w 0xfe42644d5f885a 0x10742f18a589acf 0xab40a34d6d975e 0x12443b68992828f) (w 0x26260cb89888edb 0x1f2c0c7872d1041 0x12dc65180eb01ce 0x205c3d087ed14e2))) (q (q (w 0x286c34986cd146e 0x21046aa8c250c12 0x19c4332883d1052 0x6440ca81930cd6) (w 0x204c3d8882508ee 0x26220c7c5fd032e 0x252c40b8841066e 0x63e0c7880f13c6)) (q (w 0x18fa0c8c0590405 0x11842ef41938b3e 0x16a455441958b3a 0x63e0c78838832f) (w 0x26523d8cd2b0fa9 0x19846b547cb85de 0x1fb62be8d468fab 0x31aa3c9c4cf0f25)))))))) (q (q (q (q (q (q (q (w 0xfbc541480f801e 0x204e11e8bba87df 0x205e42d80910f85 0x208642d807f1159) (w 0x297a412c0dd1479 0x5c5fc48298a86 0x292450e87d89073 0x210614f8cfa907b)) (q (w 0x2e4c1358c0d0401 0x1b324c4c9db03a6 0x26560d5829f173e 0x841e0840106e9) (w 0x21043b5854f0a9a 0x1b7c38c89950406 0x26242a181d30ad2 0x276c2bf81ab053e))) (q (q (w 0x11d42f64719831e 0x1c441ba44758c26 0x2e022f6c401156e 0x90438c85ed08ea) (w 0x153c2a683c10802 0xb343c488410ed6 0x8044ed857f1722 0x74c2b48203007a)) (q (w 0xaea1e0c18f0a86 0x17410144018362 0x19a4657447583aa 0x184e17985fe8bdb) (w 0x18fa420c5470bf5 0x24946a0440f881e 0x3f424749899252 0xaea50ec39308e6)))) (q (q (q (w 0x2acc2b34a3d99a2 0x297e1c985649493 0x23ac5de4a838a86 0x167c190863e9567) (w 0x2e4607e848c9703 0x2e4e08b810f0ea1 0x355a5cfc393091d 0x144c3fc4bbb81f2)) (q (w 0xecc02b4bbd8a36 0x197213dc27b0b7a 0x16a413e4bf98b82 0x30966af8538981b) (w 0x14ea635c65f1421 0xd4226ec46109ba 0x305e19b829f182e 0x1912657c3811a7d))) (q (q (w 0x26ea668c60f09ea 0x34ae0c784f509ee 0x1492331c6631709 0x2a8269fc52907f2) (w 0x63c5484aa1831e 0x73e0c781ce9523 0x19d2432c18f10c9 0x63c33c4675831e)) (q (w 0x1a160c786848cf3 0x1a0233ec18f0cf9 0x63c36f4681831e 0x1b860c786e08dbf) (w 0x19fa36dc18f0db5 0x63c346467f831e 0x89e0c782268d1b 0x1244ac18f1129))))) (q (q (q (q (w 0x63c5b44005831e 0x26ee0c789ba96d3 0x27125f0c18f17c1 0x63c64249c5831e) (w 0x1f5e0c787d6990b 0x26ea0c7c18f0365 0x1b240ee41b38882 0x1bfc3a541dd8d02)) (q (w 0x1e026a3cd671a83 0x10941ca85af0cfa 0x26ea3c0c90f14b2 0x15da6aacb7d050e) (w 0x357e5e283a705ba 0x359e46581ab109d 0x1f126afcd5f0c05 0x17626b5c8c50896))) (q (q (w 0x1a5a6b7c253048e 0x192a039c0730cea 0x4c3c5469789e2 0x35c646f8017001a) (w 0x2f826b9c68507c5 0x35d61a983590662 0x159a6bbc4cf1a95 0x35e64ec82d50bd2)) (q (w 0x35ee23f811f0931 0xaea206c40d081d 0x17cc31b440f8356 0x2abe0cd8aae9afb) (w 0x131e36c8749098d 0xc9a3a4c6791351 0xcf24d4c2290462 0xbac5564227844e)))) (q (q (q (w 0x13bc2758ab6867b 0xb8c0f08a689aff 0x1972534c2f305ce 0x72c2bc4d818682) (w 0xa7c08182d28af3 0x361602583b49b07 0xe7655b87150739 0xb9238ac3b119e1)) (q (w 0x74c52e4cf18232 0x33ac23b8ca69b0f 0x362e4e68a549b13 0x12424cac9950401) (w 0xe345714d8d8206 0x31d46b84ae385d2 0x155c6a485549b1f 0x16242c2822f1a93))) (q (q (w 0x19c423585d49b23 0x16142c38c7511be 0x136429b4d938b12 0x365e08c81409b2b) (w 0x366601a80df06cd 0x30ae27881031855 0x366e2788ca50921 0x8bc14d8d9311fd)) (q (w 0x2d0c64f422f8466 0x15cc10686028467 0x8bc2c4858711fe 0x8be23b8d34841b) (w 0x2d0e26b84771945 0x23fa553caa705d1 0x24744874d939296 0xaca6cec92512a2)))))) (q (q (q (q (q (w 0x234423b85fb01c2 0x162c4398c170206 0x222c13f8589046e 0x364c48389e312b2) (w 0x18ac3f24c1791fe 0x222a60bc8ff182e 0x23426cfc33713c6 0x237c6158da188ee)) (q (w 0x368e2fe85fb0ce2 0x19c446f8c2b0389 0x9fc3f282fd0bfa 0x2652615c859059a) (w 0x30aa4cac1d30356 0x2654439860305f2 0x83447a827f11d6 0x368c3f2499590b2))) (q (q (w 0x364430182bf05f2 0x16142c589950aae 0x73a4cac27f0b12 0x2f0c10082a10546) (w 0x16444e68a45056e 0xd6454587070e12 0x240c47586090356 0x229c2bd866b1b22)) (q (w 0x216410688f504fe 0xbbc3f285fd10e6 0x180c4ca888b05ea 0x1c45f74201982e) (w 0x80610088fe841b 0x15ee19780f905d1 0x241a4cac3931531 0x292a100c2011b26)))) (q (q (q (w 0xcbc6604a998692 0x288e51182069787 0x325260bc071040d 0x7d60fb81f500aa) (w 0x2652615c05519ed 0xeda4cac92513b2 0xbd43004cf780aa 0x16242c285568c03)) (q (w 0x368e4f78d829b27 0x32944a3881b0c95 0x36962788103066e 0x21cc0e98a8d1571) (w 0xbec17c888b10b2 0x31d447a860305ea 0x2ae62fe85890b0e 0x2ae655c8cdf11bd))) (q (q (w 0x1b260ed86810d91 0x366c4a385631431 0xcdc6d284f1194a 0x21640e28a198206) (w 0x1f9417782f71116 0x240c30486031572 0x161c63a88f51456 0x369e4a589070b12)) (q (w 0xd644098a91073d 0x247c49689511766 0x1d5c3aa84b90e1e 0x14a449a8a510ebe) (w 0x23d430488a709e2 0x10fc483858918ea 0x161c100894b0bb2 0x204e51589030b0a))))) (q (q (q (q (w 0x2a4211bc2370581 0x2ec42c782c18972 0x1e842b2854d0a4e 0xccc4ec8767130a) (w 0x1b9c37686ef0d26 0x13a41c682b70d1e 0x2164504849b0356 0xa7411b82f3024a)) (q (w 0x204c46884770bf6 0x15242a18da710e6 0x182430188a70b16 0x162463a88f51206) (w 0x28ac2ec843f120e 0x16142c382011296 0x17ec50c8da08403 0x162c17782bf1116))) (q (q (w 0x18243018ab90fca 0x31d447a8a2b1206 0x16244a589070b0e 0x8de10088eb1b26) (w 0x222c6cf829f0d1d 0x8dc4398d9105e6 0x8044758d930342 0x8064a589070c06)) (q (w 0x17f4100867111bd 0x8de39487748403 0xafe48785e714bd 0xe7c3d487410ee2) (w 0x3ac273458589e2 0x273c1ac4587890e 0x162e0d588a48b13 0x336c4a189471035)))) (q (q (q (w 0x1f9619b81030e53 0x361a409ca770a51 0x206e0d5829f189e 0xeda42cc3371859) (w 0x13c46c64873809e 0x229e19789d49117 0x1912468c2a1056d 0x1d8a46fc4f30b56)) (q (w 0x13d4245476389b2 0x1de2475c39308e2 0x73c2b447798cfe 0x240e3408be091eb) (w 0x69e0d38285040d 0x14aa227c739089d 0x1ce622283cb07fe 0x19c02f86790dc9))) (q (q (w 0xccc5e749078516 0x4d403286809287 0x2ae603883ca939f 0x74636d81d10cf9) (w 0x1a125e7c4730cf9 0x189a616c0fd0202 0x4943cb4c4f8c1a 0xce419986de8f2f)) (q (w 0x80610088fe9b1b 0x265247fc5e10acd 0xfec3174d9183a6 0x2ed625f8bb49b27) (w 0x159a6cfc1070cf9 0xada132c26504d6 0x1a4c1a88a5d03fa 0x5d26d0c70f0dfa))))))) (q (q (q (q (q (q (w 0x4040984da7809e 0x1434331405d80ba 0x1a141cc848e8cc7 0x10946184da9985a) (w 0x17b26d5c4f70916 0x19a432d45ed8a1a 0x36b62d9850d0692 0x80c103825f03bd)) (q (w 0x10e021820283bf 0xaf26d7c1ab0579 0x69c6c64db1835e 0x34ee69d86da9b67) (w 0x15d26dac5f705d1 0x1b140ef4db783e2 0x36e60d182bc8d8b 0x81a6ddc60f07c5))) (q (q (w 0x2cc02b4dbd8482 0x36fe2d98b2a80af 0x156a6e0c5970ab9 0x9a4058455b8c6a) (w 0x10e01e80428163 0x123c01f803b0405 0xbc69e403f8086 0x10e2d98572805f)) (q (w 0x1841e342698a8a 0x74c2b54061872a 0x18d62f785548ad7 0x70a153c105054d) (w 0x80411c4d3d8b46 0x1e4610087908473 0xc6218ec2010639 0x8044b643198402)))) (q (q (q (w 0x272e10089ca92db 0x290a1a0c2010681 0x80459a4a438402 0x20de1008836966b) (w 0x4a006c2010019 0x80400b40138402 0x2f661008bd8802f 0x33ba6a9c2011aa5)) (q (w 0x8046a74cef8402 0x350e1008d429a9f 0x20e2180c2010601 0x80453448398402) (w 0x36061008d8094d3 0x1e32100c201155d 0x4841734aaf801a 0x371619a86de9b87))) (q (q (w 0x371e00680170eb9 0x1e0a6e4c0170e99 0x372e00680170026 0x2abe00b8013155d) (w 0x37360dc859b0aad 0x373e00680170e65 0x32a261ccc391669 0x37465218ca98696)) (q (w 0x30e630a8be51871 0x5ea6e9c34b0471 0x353608880bd1a9a 0x123a0edc04103b5) (w 0x179415b403d807a 0x340098dc89bab 0x37566ea86289b93 0x30e26ebc5bb1485))))) (q (q (q (q (w 0xe542474c398cc2 0x37662a1854e891f 0x25925fcc34b17f1 0x4ca6e8c6611ba2) (w 0xa5411c4ddb80b6 0x6ec19e4ddd851e 0xd1419f8238867b 0x5c00980189bbf)) (q (w 0x6bc15b4019801a 0x16cc14a85d69bc3 0x373e0098dce9bc7 0x14ea6e3c0131b8d) (w 0x379e3378de588aa 0x37a66ef8a9d0471 0x18d25bacb7506a1 0x22b231acc590b2e))) (q (q (w 0x15d26f5c1210236 0x17844324bed97da 0x37be11d89ba9bdb 0x37c608681111159) (w 0x29026f9c5b70ae5 0x327a520c239150e 0x142c3fc4c9f9912 0x379e2858de69beb)) (q (w 0x124a6fbc66f18b1 0x4343ae4493924a 0x25de4bb8a829bf3 0x34aa6fdc3970de5) (w 0x14c6d34dfd8b22 0x2b3e56781329b4f 0xf224a0c9410265 0x301459a4dff8e4e)))) (q (q (q (w 0x16641bd855c980b 0x8e41008df29c03 0x2dd619c8b748403 0xf641ee842b0775) (w 0x38162d485769c07 0x381e0de83830ab9 0x37e2534cddf14d1 0x4343a84df98222)) (q (w 0x2b0c09741118222 0x2c7e6498b1e9c13 0xd9a4bbc977121d 0x33243d64a8f951e) (w 0x1de63bc85929927 0x1fe254ec3431539 0xd141744e0b88aa 0x383e230853e9c1b))) (q (q (w 0x2c92708c2fb1355 0x66c10b4e138ede 0xe5c6b94e158332 0xe347024d738732) (w 0x1cfc01e81309c0b 0x1fe201ec1010d5e 0x1fe270bc4cd09b6 0xcc46e24e19885e)) (q (w 0x17041a58aec9b8b 0x37dc2f78cf48b83 0x181c64989a295db 0x8e270dc29f18b2) (w 0xba42fb82ad1be6 0x118441c4e1d9bbe 0x207431a861708aa 0x242a31acdf715da)))))) (q (q (q (q (q (w 0x207627484f1170a 0x81a5d3cba718e9 0x13c1da49139226 0x10e421d834c9c3f) (w 0x29b4609443b8b86 0x29b613a82e68b87 0x1fe2710c5b50aed 0x34f42ac4e238952)) (q (w 0x7042ac4d3d8aaa 0x1442ba4e258706 0x208c04989d69c4f 0x5cc280895693af) (w 0x4c39b4e2982f6 0xaf2715c017001a 0xe8c7104e2d9586 0x378e2cf8de29c43))) (q (q (w 0x38be2d985b516b5 0x18fc718c59f0471 0x18ec2f7861917c6 0x38d61a182389c67) (w 0x38de2cf82490bad 0xed24bec29112f9 0x379c2bb8e1d0242 0x379e18e818103de)) (q (w 0x177265ac5b51969 0x377c174827504da 0x16ec6a74e398472 0x2b5271dc31d064a) (w 0x388c32c4ad5934a 0x16746a783410b72 0x20ec4cd863b0b3e 0x2e12711c6610c2a)))) (q (q (q (w 0x91c2ab4e3d977a 0x72c7024e3f9a92 0xa8c15088f49c83 0x19141998a9091eb) (w 0xd0c6e94e438c92 0x39161c986909ba7 0xc7419285b71bcd 0x391e6ef817a9bcf)) (q (w 0x2e9e2f78607174d 0x5023c8cddf0f21 0x392617a81418226 0xfa725c06b178d) (w 0x363201fc6cd0e7e 0x1c43694e4d8e02 0x394615089ba9c9f 0xada706c1ef1c19))) (q (q (w 0x2b5453e4e538346 0x395603a88ac95ab 0x6526fcc1131bf1 0x61c2f641958cde) (w 0x1d8e0c087628bdb 0x29023a4c7b10e91 0x198471d43198632 0xe761af839c9483)) (q (w 0x10ea6a6c00f1a99 0xd7c6b9443b8b7e 0x9ee2db827a9ae7 0x2a821e0c1ab0781) (w 0xfb46a64aa1974a 0x9d613a827a9a9b 0x38c213dc42b0ae1 0xc7431d863f0c32))))) (q (q (q (q (w 0x38ee03681349c63 0xf064ec8adb0781 0x37d272bc5f305d1 0x32a47184df58a02) (w 0x2ee65dc885a9cb3 0x2c666ef8b191bd1 0x353a72dcc030ad1 0x198441d8e231bae)) (q (w 0x1df42ca4d4f97ca 0x375e2868dd08b2b 0x2ca24cdcb511335 0x22b2594c51b0b7e) (w 0x2b541a94b518072 0x327c2f486fa95ab 0x1ac5674c9f8206 0x388e3d286cc959f))) (q (q (w 0x16e42dd83f31669 0x9a272ec65f1422 0x14ea72fc7d504e2 0x37d44ce4e6188ae) (w 0x37d226dc4db1c2e 0x136c29f853908c2 0x37d429d44db830a 0x38dc31c453b8302)) (q (w 0x1f542d983410b3e 0x31da70bc6150cc2 0xd02127c545049e 0x378e33087d51bc6) (w 0x22766f1819f1139 0x192a1cec41d0739 0x17dc2d482e9065e 0xe3407c85750aee)))) (q (q (q (w 0x24944a88a59091a 0x4843a84de389e2 0x290c5a282389c6f 0x67c0218842968b) (w 0x341b540438336 0x18ea731c013002e 0x19344854e658bde 0x39a651588e09ccf)) (q (w 0x261438e8b590a51 0xaf411d86ef1b1a 0x23b40d5879115aa 0x23f4181887510b6) (w 0x2df42944b598abe 0x26145d78d651a7e 0x1b9c37789510d6a 0x23b40d58e6b8576))) (q (q (w 0x39b647e887510b6 0x15ee1a9857b025d 0x1f9a737ca2b1075 0x3e45ac4e719456) (w 0x249401f848d14b2 0x6ac15e86e7139a 0xfe43a885b11da 0x399c27883bd0bfa)) (q (w 0x2d663118e6f1c2e 0xd8423885fd1cd9 0x13c45ac85eb0bc6 0x385c73383bd1ce2) (w 0x1f0a5acc6231cde 0x61c739c13500d6 0x26c415e86ef0d6a 0x216c47684d70356)))))))))) (q (q (q (q (q (w 0x2d647348aab10ea 0x19ac01f4b599ce2 0x19bc73484f1077a 0x39bc70b8e6716b2) (w 0x11c4736403f8c46 0x13c401f85eb0bc6 0x19ac33788ab1cd2 0x385c7388e6716b2)) (q (w 0xfe31183bd1cde 0x4d25acc9cd0579 0x399e0d58e2d9c5a 0x23c443c8e6d80e2) (w 0x1b9a73ac8c710be 0x38c40f782bd1bc6 0x2cec1ce4e7789c6 0xf452c8d3f0a52))) (q (q (w 0x1bbc4e68925130a 0x39dc3fd82bd0dce 0xf645f84f10abe 0x17ac2f184711cd5) (w 0x22ec45f81ab007a 0x13c44338893109a 0xcbc3568aa6807b 0x7bc56a85f71bc6)) (q (w 0x138c2788e3117c6 0x2a9e3498954873b 0x24743228baf141d 0x1d7c3d68d3f174a) (w 0x1c46f18ae0941f 0xe74718884503de 0xf0c294439d89c6 0x1bbc492898514b2)))) (q (q (q (w 0x2b546c68db10dce 0x212442b88530d02 0x3f4080807100ce 0x39ae278812f026a) (w 0xd642f2823d1541 0x29641c782b9057a 0x273449289510e1a 0x39ac35786ad0d6a)) (q (w 0x2da2735c4f10abe 0x69c1028b3b0502 0x378c56d875f0396 0x1ab435986b712a2) (w 0x393c09a8441088a 0x21b443187f300e2 0xe74735884510e2 0x178c507420589e2))) (q (q (w 0x1c4422439d86c2 0x1adc5538a0f826a 0xf41028471073a 0x385c73a84f10abe) (w 0xaec2f28aa0807b 0x1ab414289cd12a2 0x4d42208bc70d5e 0x230c0388e4f0356)) (q (w 0x19ac43a885b11da 0x157c73a84f1007a 0x17f4461403d9c2e 0x2a9e0d58b58840b) (w 0x2ee442d88ed0d5e 0x21d2735c5fd1773 0x39ae7358e758bfa 0x2bba73bc29115e9))))) (q (q (q (q (w 0x39e60388aef8356 0x2382735ce6b0409 0xf4735866b0cde 0xf67388e6f007e) (w 0x223401fc2fd1879 0x24fc097403d807a 0xaea735c0f9127f 0x39ee15180fd1c12)) (q (w 0x24fa73ecbaf1541 0x1f5a49fc47301fa 0x39fe6d882bd0362 0x34f2740cd8d06a5) (w 0x34f61bf8a290066 0x34fc726c4411c99 0x13c46688e4f0c96 0x1adc3af86ad12a2))) (q (q (w 0x1552741c071026a 0x3a162a2837f0b2e 0x13c474181971c9d 0x165c70b8e3f1216) (w 0x20ec45588fd0a8a 0x4d435789cd1b72 0x223474288c300e2 0x165c1278d2e832f)) (q (w 0x115e22b8536849f 0x65c47084d7049d 0x216a01ec03d1456 0x21d201ec03d1456) (w 0xf6738803d1456 0x15a0cbc6170dd1 0x7c41d5812100f2 0x34be3af8adc849f)))) (w 0x253270bc03315ed 0x296240fc615103e 0x16fc32e494d88e2 0x1c7f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25994340335139282386731012),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(19,15680038727219794739205),(20,515044718053547161499015979150),(23,98967322140813),(30,76473081297127651217694774),(31,9335173997671887470744),(32,1612345298024325127),(33,15503483006),(38,113260906021007),(43,7305658333200229924999),(46,1261055727171215367),(48,12101455965657785245703),(57,178283314408939000453610389508),(88,1216014784571498502),(113,1121523314164293729),(136,1143998428126150782),(160,828762947488784520),(163,9224227824150620070045),(175,8191349768708831756430),(178,7674638251220450508936),(199,28317776298909169624835092882556359134184931999748),(200,1333140808999944228),(201,1153060607593250989),(202,139103322087600),(203,1139534965237014675),(211,1333121018059104264),(217,17614238560735380151456110419145769004),(225,810742502202318980),(226,8412530502476195242009),(227,1026919682362613892),(228,1026919682631049348),(231,2150190453584585897409895756611588),(232,17613609726801645310645872814238875652),(237,886453927976544622506294968343),(238,252559716987521837668862312452),(239,732949363068065805943653335046),(249,819750800968704134),(250,1035946123473518759),(251,1035923583082487942),(252,1035927981531652230),(255,176478126571600),(256,8523413677835724071074),(258,17181507656),(262,2693503884329522348057),(275,38085074311363111413989420),(279,139103322169540),(281,846844681832268996679970267158),(283,1616836251590639624),(284,102266259734690),(294,140753461969069),(295,1040442027123286151),(306,1612345298024652847),(308,140203236565158),(314,72241213829253783685759111),(315,67102983767830900373586054),(317,1071983720075501775),(326,7674633757517434462344),(339,1396163717401862163),(345,837769598330101906),(351,108211478923908318638039113),(352,21104030009139818081447655068085469228),(357,103366442524835),(359,1117010918779699332),(384,76473265944715673285705885),(387,15975429841075831193626),(391,16711606425),(394,1153061707239088283),(396,9408654724793481052317),(398,1139514621251829917),(399,176480005750876),(404,138551150149788),(406,20871290930),(414,1031427681043259561),(416,1148522920622260386),(422,76774980719648480066453646),(429,80273342496835),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(442,1459208065542299652),(443,1459221259950268420),(446,936861435924906117),(453,1026932878649892996),(461,12027664488512367419431),(462,130568674450795167709085779),(463,14093884498193632993367),(471,8191322758109539254407),(473,1035945575865450695),(474,963883583378350214),(475,1035941177416278150),(476,1035945575462789254),(477,1035945575865442438),(480,8621046651157975999391358970568708),(497,15053020595190753755202),(499,923326993851793540),(501,932334193106534532),(503,1148556458747240655),(504,986377388634980484),(505,119860593524899),(512,1387164214124494853),(518,1153060606586691772),(519,1387164214124494889),(529,13209454080476299665487),(541,8818584112558756855958),(550,1148548762098712766),(551,262472305868950137102397882384),(555,8302034753246746378385),(557,9445746396615486808224),(570,10920936384940078211079),(583,12617964804669790404615),(585,15237433991083321770006),(611,262472305979671133941301526556),(621,1153060609472602265),(622,9445746397714998100125),(626,1153060606586618013),(637,9150584977888808198276),(669,77380403053827703516528797),(675,15436906723),(677,13134644785966536564809),(685,76473007717346079250292900),(693,13208364209364596613161),(694,2941225),(700,1071983720074371111),(701,11807177315687037452313),(706,38388006954235494054682697),(707,76170591758966841065111705),(708,53332622934064),(709,454892702778392617),(713,1639370194458083372),(714,1837536825003573292),(723,1135037413527748780),(727,1648378493358686254),(728,1648386740299874350),(736,1153061709319823535),(737,591805162583386717836973244550),(738,1144045712428351662),(758,140202833838225),(768,140754199961753),(776,69825297104955),(777,140754199961769),(784,1144052860663316666),(789,16711491737),(790,37783433323428591448727593),(794,633901773121827542677144805532),(806,16711139452),(807,1157563659545428159),(817,140204712927415),(826,1751936540138848260),(827,3407920),(828,1769950938648330244),(829,140203706269883),(830,1787965337157812228),(831,1751958533056086060),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(835,1126024165750956215),(836,9371909852130196578344),(837,28253036552),(838,1769972931565568044),(839,34088417640484),(840,38387195238940657773371433),(841,3547445),(842,21542150152),(843,14093884489946423287870),(846,3318029),(847,3318031),(848,3481873),(849,3547409),(851,14757638466543202484230),(852,1585335794821365789),(853,10293760624173689438274),(856,235303877705781),(858,3514649),(859,3547417),(860,3318043),(861,2629917),(862,414360306131902490),(863,12950091770787864870978),(864,3547421),(865,15385147558008279416877),(866,970634455073768626038872539142),(867,3252519),(868,59485042142221567771490256506192969732),(871,572025878663102551),(872,311992929939422362203222278210),(873,436900846270357512),(874,3547433),(875,15237560078127449128986),(876,14352044320389790793794),(877,1783483730447679532),(878,14499618272979467206722),(879,1819512527466643500),(880,1842030525603495980),(884,137454121574547),(885,1144045712428294318),(888,89464237222577360865640473),(889,3579091736498750930966),(891,3137847),(892,3579091728801498013704),(893,26297162157928486757777430),(894,3547447),(895,14794766178158820032578),(896,14942340130748496445506),(897,1860056471401062422),(903,3547457),(904,3252549),(906,1040453574143393927),(907,3285317),(908,886396201694690895436865437737),(910,3318087),(911,3318109),(914,3449161),(915,3481929),(916,38388006882169101574660118),(918,968389382095954055),(919,80273342496875),(920,21475172369),(921,756685010740740136),(922,1026900988382969956),(923,900800198816596040),(924,12987985061900783788040),(925,53332488618032),(926,16711590041),(928,3449175),(930,1544804499565822014),(932,1992356458997280194564),(934,1134987379439861884),(935,279253416688271382),(936,1143994578694602878),(937,963850593599782998),(941,140754199961781),(942,819735405523927094),(945,123709488234653),(946,3449189),(947,3481957),(950,7748727289405614060789395989651478),(952,3449191),(953,3481959),(956,32947139744644019507281964),(960,3813600310836138461948333715317828014259191812),(961,1035908187637710950),(963,684627416702812184),(964,1491011),(965,1008886589873487968),(966,810728206269186100),(967,125909249663177),(968,8523224525002107011222),(969,140754468692168),(971,15101255863),(972,1031448573240713380),(974,31133566412661804285370376),(977,3137845),(978,1878056574514536489),(984,548888),(997,1121500773102297223),(1002,140204712976574),(1003,762603103169222970812621963268),(1010,4686035996358532849689),(1014,15053034108739421585474),(1015,125908041670792),(1019,7563957791726800871560),(1020,136354073264332),(1027,1121523314164293758),(1031,1035946125218201747),(1033,53332622835774),(1035,1117003217700716560),(1037,3800484176835083935785),(1038,77380587624830883626475607),(1039,1153061709319733421),(1040,9150490364358582894632),(1042,14430027923),(1044,13134545706772720951337),(1046,140204444541154),(1048,1585320401322975249),(1051,77075810226508334890238102),(1052,981897982156251301),(1054,900803498021822473),(1056,1126026365982359730),(1061,92369245487144),(1068,4685936895723636596744),(1074,59152694578462176571797440854736879652),(1081,1035941177416278159),(1085,17114833071),(1086,8486403092793753395252),(1093,103367843486942513972305945),(1098,983027757818548728225922727940),(1100,1153045214564942031),(1102,1148557008704037033),(1104,1153060608666992797),(1106,29140413972516),(1107,1720480069539602523),(1108,118211593429015),(1110,136349240836228),(1112,846777897163571333),(1114,3579082725450735714312),(1120,1148554806459539606),(1128,169328750534692),(1135,14093884496543895789647),(1141,12618144960200965808201),(1146,487301963791058876397327453678848872620036),(1151,1612356293946564646),(1153,262463237744567271133242507268),(1155,12130544221903226470881691335905116169),(1159,12618036868861838114889),(1160,12618036870511105556559),(1161,1589797059492610056),(1162,154487894032464),(1163,995348850271264776),(1164,1121500773102297238),(1165,1720444885033271358),(1166,1720444882952806462),(1167,3416421),(1168,3468379737509561810952),(1169,1148554258851373191),(1170,3383639),(1171,2810185),(1172,3383607),(1173,2287643984011888607240),(1174,3416445),(1175,1715924790651093072),(1176,1589839396126687324),(1177,4612235516962065334364),(1178,4612235513113774637133),(1179,3137893),(1180,131401304367238),(1181,130857387319462),(1182,1148557009912316094),(1183,51682885181459),(1184,2951807851951399550984),(1185,210015244632123),(1186,1013432525396541492),(1187,1540282755446104086),(1188,999901933895573646),(1189,2089209),(1190,12618144956902430924870),(1191,17114521753),(1192,3383679),(1193,1013428127551529110),(1194,20670210101),(1195,981885336094474395),(1196,16711590057),(1197,1612349146651205702),(1198,3416349),(1199,2892061),(1200,3121200),(1201,140753461944496),(1202,140204712886460),(1203,3579091739247999860758),(1204,4686022494356415168604),(1205,210562987049040),(1206,9445881510652762488994),(1207,17114833145),(1208,3121461),(1209,140202162667670),(1210,17114521750),(1211,33249260523596731722121289),(1212,10920801280799883444249),(1213,1148519072331514006),(1214,936844940499099784),(1215,1148519072331612310),(1216,3579091739247999860806),(1217,3137895),(1218,3514721),(1219,2892097),(1220,15237433991081509568534),(1221,20737146928),(1222,1932097572764876880),(1223,1040449725517078678),(1224,15101255833),(1225,115465033918161135642271766),(1226,15237474527328594370598),(1227,2892085),(1228,123709152665801),(1229,9445881522749269713084),(1230,1153045214564835488),(1231,122060220735623),(1232,140202162593927),(1233,1720444884831944759),(1234,3137857),(1235,1715931938080702534),(1236,103915929854108),(1237,16711950520),(1238,10268082204),(1239,1860020734655873062),(1240,1153045214430568608),(1241,92369244815400),(1242,9335174023513095176360),(1243,3514653),(1244,139648245415988),(1245,262470492037476332793191841836),(1246,3579091732649990455304),(1247,109413554995334),(1248,7933005284632488460420),(1249,3579082725450735730696),(1250,14647012062339038109700),(1251,208915598639155),(1252,112713432350856),(1253,105015844151461),(1254,3416373),(1255,122414069709922598360596486),(1256,18858025010),(1257,118211594494087),(1258,1720444883154198590),(1259,828755251108716616),(1260,3383655),(1261,13208364209366676987945),(1262,1153060608801546448),(1263,9445872500154973159629),(1264,140202833739929),(1265,16711606441),(1266,1153060606787821737),(1267,115465033918152339079282710),(1268,1279091020159754252),(1269,101166009729078),(1270,1040445324516835400),(1271,2547774),(1272,11807073769181906911287),(1273,25568911410),(1274,4612235510911798231069),(1275,1148536114828992690),(1276,127008962560166),(1277,3121509),(1278,169882936098908),(1279,563017029805056036),(1280,1711437685778554909),(1281,196271215165548),(1282,274854729019115366590001463342),(1283,1013428127752904902),(1284,14899929238),(1285,1157563659545469103),(1286,3579091732649990471688),(1287,10330987421574151700505),(1288,1153061709319880926),(1289,1121498015665127448),(1290,127006881996969),(1291,3375166),(1292,38387896242242555199545369),(1293,69822679760934),(1294,12618036865012607426579),(1295,69827377725502),(1296,2629929),(1297,26391030824968),(1298,9371954918370892693659),(1299,628941247698974383220416757902),(1300,125909249630372),(1301,2072825),(1302,1017933926738911410),(1303,12618960106785448968245),(1304,112713432334472),(1305,13758963848),(1306,4612235508163019161636),(1307,37783433305389451108974621),(1308,123709756727494),(1309,125908041670854),(1310,3726683693039764258852),(1311,14430027926),(1312,9408978992213727133853),(1313,1139514621721690274),(1314,3449129),(1315,16846127300),(1316,108210298332287599078989862),(1317,1153061709118447806),(1318,7261734054629727131314445433454662),(1319,210565000568924),(1320,563017030140936284),(1321,563017030140919888),(1322,169328482099236),(1323,1603349094557589540),(1324,12618144956902162448454),(1325,139102919516317),(1326,1396149973036736550),(1327,13208364209366475923529),(1328,1589840495638200382),(1329,180871340670984),(1330,3514711),(1331,10920927384338698674214),(1332,9187302802008508219542),(1333,1396185707164639270),(1334,8818399452329718177942),(1335,169881056821340),(1336,208915733127260),(1337,563009333559525456),(1338,1153061707440578750),(1339,2891838),(1340,53332622934078),(1341,563017030140674077),(1342,4161183794),(1343,9445804942310728138925),(1344,4685909894469455069254),(1345,13208364209366677250121),(1346,833265998501306502),(1347,1148555905367113890),(1348,68727664902206),(1349,68727664902192),(1350,69822679785510),(1351,60150848751903525773131908),(1352,314470321470415540720478142508),(1353,3514697),(1354,3579091739247060000793),(1355,153941761531912),(1356,1153061709118447799),(1357,1071983720276615343),(1358,9408839379524223475862),(1359,12101392913613734617113),(1360,115457101795687044351639596),(1361,130855843242033),(1362,1153045214095081632),(1363,229254952820777),(1364,130857722839121),(1365,16980582625),(1366,846777897297813668),(1367,981897982156111924),(1368,125908511482057),(1369,1026940575633997924),(1370,14021128846213328445508),(1371,14610298737421724516418),(1372,12101424440460393652249),(1373,141303955308668),(1374,9224371956933029675165),(1375,1148538865957093533),(1376,18791604249),(1377,2531609),(1378,7674624745369370738828),(1379,22079021064),(1380,69825297047590),(1381,1153045214095073440),(1382,1121499673590669476),(1383,2287612460463764455441),(1384,154487894016080),(1385,436899746758729736),(1386,69825297104949),(1387,1771072099553237975048),(1388,2810165),(1389,3481897),(1390,193528878342238),(1391,828762948695810071),(1392,27649056776),(1393,846811137941312940441556729943),(1394,140203706245310),(1395,9408965499558397796542),(1396,3449113),(1397,2629913),(1398,1139536614907412644),(1399,3726481021160122425352),(1400,153936527040517),(1401,16711606453),(1402,8781474434586324025489),(1403,125909249327237),(1404,1540278906014556182),(1405,26389956968456),(1406,1261048030589820950),(1407,69827377725495),(1408,1148555359906676919),(1409,10920927384338228887560),(1410,34088551882790),(1411,1153060608667295932),(1412,229256563753013),(1413,194072191664181),(1414,1153060609606852796),(1415,127008760733831),(1416,1153061708313157822),(1417,1067447680156934276),(1418,1013430327111630998),(1419,62870636617056572025143429),(1420,549700692145365843807141281937),(1421,7674750854956036792455),(1422,1135011021691650204),(1423,38387896273771052065603622),(1424,1040445876621869191),(1425,8301827554674377588872),(1426,13208332683068834390054),(1427,136349105922089),(1428,9408879922918737887377),(1429,130857387729094),(1430,1720444885033402430),(1431,9445881505702812680354),(1432,1130533264211607716),(1433,77380587570812985120686244),(1434,9445881505701738938530),(1435,139104932864184),(1436,122060220711062),(1437,1585336894333083677),(1438,1396149973036507155),(1439,9408956492909435797708),(1440,69827176415294),(1441,139103322169477),(1442,77380587498728999716487330),(1443,4160954376),(1444,3547184),(1445,13208332681418425950249),(1446,1139547059999424718),(1447,2302014),(1448,136349240819719),(1449,139102315454665),(1450,136354408882380),(1451,1139547059596632247),(1452,27984830500),(1453,1144034165945630846),(1454,62871559003799854209179781),(1455,40135395975193),(1456,1139548711078707404),(1457,13023973324872827199510),(1458,25503432811),(1459,208915598762076),(1460,63473212927221098099327446318045315116),(1461,118211393142934),(1462,208915598639163),(1463,74961075566961964667256977),(1464,1072113504749881067125931802632),(1465,136353871487108),(1466,1720550988039798831),(1467,118211594469559),(1468,37480722203628425615786033),(1469,37480722203630075017445425),(1470,262470492148165809933201719312),(1471,127008492937417),(1472,1153060607593193645),(1473,140204713033950),(1474,1153061709319749815),(1475,14899929271),(1476,14899929111),(1477,195720251220004),(1478,571997288541790233),(1479,1711436584656273453),(1480,12617996332616565071891),(1481,9371914347487110922366),(1482,13208332681420103868489),(1483,153934379556869),(1484,1396220891536703526),(1485,1153061707843240112),(1486,1603340847884836932),(1487,12618036865013211799574),(1488,980480551227314684194674253890),(1489,968378385771675814),(1490,210015244607582),(1491,115461677160245397711233118),(1492,1612345298225651719),(1493,2621631),(1494,12101424440460527869977),(1495,14094897809210108289103),(1496,1711436586065633325),(1497,21475876923),(1498,1585335794821341201),(1499,108312969494662),(1500,9150611973638854189081),(1501,45640750174646680762785830),(1502,140204377366732),(1503,1711543788650594349),(1504,1148555359436914878),(1505,1153061708313141311),(1506,127008023060630),(1507,216195324518277128),(1508,140203236311206),(1509,14094897809208564785231),(1510,1783486482179801134),(1511,14647106653327127003140),(1512,1153061709319471277),(1513,1040449725382860936),(1514,127008023109777),(1515,855784546460033047),(1516,65894390187793823386845316),(1517,269902968788186869195566759980),(1518,1837529677708247086),(1519,136354073288905),(1520,1819512527466668073),(1521,127008761110703),(1522,140204712566957),(1523,981902380337037398),(1524,29059178555),(1525,1153060608197230779),(1526,8523413693230765883526),(1527,279249567927812104),(1528,34087612129297),(1529,1148554809681100897),(1530,138004683088070),(1531,1585335794821480477),(1532,1148555359436914863),(1533,563017030140936221),(1534,55011880739633654970171446),(1535,1040449725516660871),(1536,9445881514501657575622),(1537,2941239),(1538,1153061707238965410),(1539,122408425186410819356295234),(1540,119688342092277903713206338),(1541,3137598),(1542,7010555477762455486575),(1543,572025878662856733),(1544,127008023134343),(1545,8523413684433464918150),(1546,572025878662799389),(1547,10920801280799883427865),(1548,67624126308374),(1549,4612122901679794528278),(1550,68726725247024),(1551,118211594543305),(1552,8523395679379461947524),(1553,936859236700397703),(1554,1153045214430617760),(1555,110514207334535),(1556,27649359920),(1557,118211594215559),(1558,15089828501747556081668),(1559,9371914346387263750270),(1560,1720444885033402462),(1561,140754603188429),(1562,13209309965288424849455),(1563,936844940499099788),(1564,1148557008100040866),(1565,1067478469435760772),(1566,16980582584),(1567,8523188488507969568903),(1568,6493974569610130817159),(1569,1396172513025081391),(1570,1612345298024800335),(1571,1765480330611507246),(1572,7674638256168252850309),(1573,21475205137),(1574,9187550532427432124542),(1575,208915598770235),(1576,1747456585514975276),(1577,1585320401457192977),(1578,1035950524204638342),(1579,1139548160517742812),(1580,1153060609606852828),(1581,31133418946813199999639560),(1582,9297915671219567656989),(1583,1540298698834763798),(1584,999917328870596761),(1585,4686035998008270110749),(1586,17114800312),(1587,63778253305456582278062212),(1588,8486470663288422318214),(1589,1148557009912447198),(1590,101165338599559),(1591,4612122919274464075798),(1592,62870636653085369849487496),(1593,125909249466541),(1594,1121527164602957921),(1595,129757876101284),(1596,129757876101316),(1597,815243900524462120),(1598,99517077700648),(1599,12618036868861838041110),(1600,4686022487209388245054),(1601,1121527164602982497),(1602,465523892125557326400555437718122614956036),(1603,33249260510085932839911446),(1604,1544791303614152742),(1605,1040449725382860996),(1606,14765670469),(1607,14765711556),(1608,125908847050953),(1609,25703129138),(1610,118210789040263),(1611,1603340847884836900),(1612,3579091739248268337174),(1613,563003285842878486),(1614,1153045214564786336),(1615,31133049957879182753316889),(1616,1126026915805282482),(1617,14765670533),(1618,12655038445049581330454),(1619,69521425950599287018160262),(1620,140754602934447),(1621,1153045214564942025),(1622,1013431976714698897),(1623,936859236700397701),(1624,9335065933273747423377),(1625,125908847091913),(1626,127008761307337),(1627,1148544913740783817),(1628,1153061709118496990),(1629,1603336997177827369),(1630,8449626707038980866180),(1631,122060489285782),(1632,1153061708313141438),(1633,1040449724913057928),(1634,140754602811582),(1635,1139548160517439645),(1636,29058572338),(1637,122060220588185),(1638,2924853),(1639,118211594543254),(1640,1720444884026613847),(1641,1878056574447427625),(1642,34088551858198),(1643,175926021529617),(1644,1612420065151172678),(1645,1720444885033271351),(1646,1724939137335443526),(1647,2040033),(1648,121504558719031),(1649,1720444884832075831),(1650,17114800353),(1651,14899929286),(1652,122060220809351),(1653,14899929223),(1654,968389378673025159),(1655,8523413693780588937384),(1656,7932928714643804045465),(1657,15503908999),(1658,139103590695076),(1659,1035941177416278183),(1660,71637304344289428509073540),(1661,238047824592932),(1662,1153045214430625887),(1663,1153045214430625999),(1664,1139541011276013700),(1665,1616862088905768998),(1666,16710893635),(1667,8449559153044570308740),(1668,14093884498192760496183),(1669,20669980725),(1670,139102650998985),(1671,113812943962248),(1672,1040442027995627655),(1673,123709488177287),(1674,1153061708178972880),(1675,9445804952206936891567),(1676,123709488226502),(1677,140754468610253),(1678,1396185707164639254),(1679,123708548612232),(1680,140754199945369),(1681,1860038328989663302),(1682,4685968444013859700798),(1683,153937466810393),(1684,238050106335257),(1685,2576128491667288936085707345477676),(1686,1148518522240155798),(1687,237509343453278),(1688,140204712960220),(1689,1148519072331612326),(1690,139103322128580),(1691,8523224525002509721750),(1692,20670996533),(1693,262474118076966323544475885574),(1694,9335083949870005256360),(1695,193520556818509),(1696,12876304794493026664514),(1697,9408654726442077364369),(1698,8818579612809165349060),(1699,2515281262251981717995589676318748),(1700,8707894651362471149736),(1701,981897982155882520),(1702,8191286701821307068551),(1703,1148557009844887733),(1704,15237433991081979469849),(1705,77380587633858430155210914),(1706,17614096561584327188257083268694155310),(1707,31133566520765789206003734),(1708,69827377741886),(1709,4160954390),(1710,968389381894627481),(1711,9187550532426693943479),(1712,110514073116808),(1713,8301827550826086908040),(1714,153934379556881),(1715,8412679160296561352741),(1716,125908242997412),(1717,9298059812248247607377),(1718,945892588104301574292467490895),(1719,130855843766437),(1720,1008926177124515936),(1721,262474421489161483201370275844),(1722,1819630178432114729),(1723,9335047910078071111704),(1724,124833028351988749761298454),(1725,122060220588179),(1726,1153060608667254963),(1727,119687567288493311217205314),(1728,77078245444448234050519202),(1729,11437373172956055117849),(1730,963883583378350217),(1731,11437445230550093045801),(1732,1035949974515990728),(1733,229251865813028),(1734,1819524075560099884),(1735,616566079173800146065191190732),(1736,124825391327875845084078121),(1737,1711436584052203597),(1738,1013431975908999325),(1739,7932928714642595979400),(1740,896324638614970502),(1741,4685909891719534927894),(1742,124826276812127629019258942),(1743,119989097627488584571437060),(1744,15975159621249495613481),(1745,391847256133115929),(1746,4685968444013389733913),(1747,999908529421893767),(1748,8296352310013454361379438493581316),(1749,115465033918169381509677135),(1750,140203236532407),(1751,169331569106985),(1752,169331569106989),(1753,1000345016939189176489713410056),(1754,1022421581300023446),(1755,1040455772025577607),(1756,169328347815977),(1757,123315119627687931564097602),(1758,10920963408737201324040),(1759,140203236565190),(1760,139103590449316),(1761,855785096552431751),(1762,1819512527802261548),(1763,981897982156128310),(1764,1135026966690889852),(1765,1035947774888738918),(1766,125909249401001),(1767,981897982156013608),(1768,9408979010358152175778),(1769,140200551743650),(1770,14020912673430140526628),(1771,9408979012007419617442),(1772,1603338098971279396),(1773,1261021641035620359),(1774,102266461036706),(1775,105015642783906),(1776,1387164214124494893),(1777,1022608294668062850242853920850),(1778,9445746397716005118112),(1779,42041521160455924511058045794920972445),(1780,549700692219197857197966205078),(1781,136351724003460),(1782,59153140798901097144259049343659917348),(1783,428359293447726618612752400430),(1784,136349710737540),(1785,127008761045158),(1786,136354543165644),(1787,1139548160047980764),(1788,84122774044726),(1789,31133418946813199999688726),(1790,172884213794315999365151217887529065201710),(1791,1914073826997092360),(1792,125907840344228),(1793,8486466154740724072582),(1794,127004733988935),(1795,1062975419631083653),(1796,20736843798),(1797,1117016417277452492),(1798,1040432131183337622),(1799,1153045214430601376),(1800,136904298537113),(1801,15348154995619142377510),(1802,101166882300067),(1803,15369781381),(1804,1117024113858846924),(1805,633901773121804973545944965173),(1806,8523220015354763034774),(1807,963883583378350223),(1808,127007486189734),(1809,1337624619230076969),(1810,1031448572972146821),(1811,1040455772025315463),(1812,557130448407167381872800088206),(1813,981897982156275784),(1814,29139474259976),(1815,1076487319165960318),(1816,9445872497402972487837),(1817,77380587548290037033918626),(1818,1148522920018280610),(1819,9371770231199187894398),(1820,633888171119747713485277249686),(1821,153936527040529),(1822,9445881522749135487159),(1823,9408965504507206820030),(1824,127001042673703),(1825,7748194942240954539450896461873196),(1826,38387195238940657974698025),(1827,67102135271651103980306574),(1828,1121496923267866760),(1829,216195324518277137),(1830,21103644608691098000432831626679410732),(1831,3579091732649990234137),(1832,2150158270771006118239079124811820),(1833,1387137825644060713),(1834,9150274191577006022788),(1835,1130507972356915350),(1836,77380661434346625333215389),(1837,1400676115538296870),(1838,77078356174452274557976748),(1839,1148557008704413871),(1840,77379554490089513927573649),(1841,124809201172684),(1842,1153060608063275196),(1843,454892702174224392),(1844,16980377696),(1845,680095226618593305),(1846,454903698095939609),(1847,2072739),(1848,16979787800),(1849,1261144244769595417),(1850,17181343796),(1851,1071957328373530769),(1852,3726571094802541387801),(1853,391842307055493139),(1854,945892580172179107348673708076),(1855,93091199274969922682601478),(1856,1819630179841818668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733144,get4 s2733144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a0e0ce819b05c9 0x29626b6cd6d0a51 0x352a742c35f06c2 0x1e42743c4cf09be) (w 0x2e40bd47919d06 0x28a2745c50b1d13 0x255c0b94e8d8a8a 0x5ec21680d692af)) (q (w 0x328c07b4e8f8172 0x3a4e309881c9d23 0x38fe4858bab1c7d 0xbcc74acad51215) (w 0x3e472b8d37065e 0x34de30a85f303d2 0x1ab449289510ed9 0x34dc309890b025e))) (q (q (w 0x399431d8e930c2a 0x11c41ce476d83d2 0x2d362678b4c9a6f 0xba4696832f1d29) (w 0xae414e85eb1cd6 0x9be13782389ccb 0x3994278889d1215 0x399601e89e303d2)) (q (w 0x8e4193817f0519 0xba41568d7d04ae 0xd4c061832f0f86 0x12dc21f876d06b2) (w 0x1494294805901f2 0x184c41d8135025e 0x38fa146c1e91d26 0x2d3429284e909e2)))) (q (q (q (w 0x378a193c4b70c62 0x7a42af890b1a6e 0xc947484631913a 0xabc11c859f0c7a) (w 0x34b45fc85f9055a 0x13a4278890b0c2a 0x4bc07c83270c62 0x1c1c14689e31076)) (q (w 0x273434986b5130a 0x7a473286e70dde 0x278c470428d807a 0x21d2146c03d051a) (w 0xa3601e828d13c6 0x1f52193c4b714dd 0x34dc24646319aa6 0x251c15c476d89e2))) (q (q (w 0x1abc35689cd124a 0x28ac446489d825e 0x19b4309428d851a 0x65422a8b608c27) (w 0x95c14a89e50c6e 0x20ec0f48e331c3a 0x3e426b82578c26 0x26c40b48caa93cb)) (q (w 0x39fc4aa848e82d3 0xce447689cd124a 0x356c31a86af0d5a 0x5a44618de7025e) (w 0x23f42448e3304ae 0x21d426b883b1156 0x184c331890b13ca 0xd4c02c869482d3))))) (q (q (q (q (w 0x123e6ff86b284af 0x22320b4c66f02d1 0xf414681691556 0x133c26f801882d3) (w 0x34e42bd401989c6 0x15140de8af6851b 0x15dc49d8ae28af7 0x2474322832f0b52)) (q (w 0x24942788de30bc6 0xde46e3461392a2 0x1a56010854e8c6b 0x16745a985f118ad) (w 0x29be141835693cb 0x1f9a571c2a10571 0xf40b487d313c6 0x26247208992807b))) (q (q (w 0x39c3c641699116 0x262607388ac9117 0x2d4e15e823d06b1 0x1abc5b0c9cd1a15) (w 0x34de01e8c579a4e 0x40c492895102d1 0x25bc43c416989e2 0x21ac09786ad02d2)) (q (w 0x40c69b88751556 0x34e63f38d37807a 0xe342008ad914b1 0x72c133857703ba) (w 0x347453582a7020e 0xa7c16687890abe 0x1f7c19685a9066e 0x247432585a91906)))) (q (q (q (w 0x7ec19b84f1053e 0x77412f8356865b 0x192e3c4855f0802 0xb343258e1b0fbd) (w 0x1a4c38781fb09e2 0x41c14f8337054e 0x1eb437e8a6b1a3a 0x1eac4c28add065a)) (q (w 0xb3401f84f1065a 0x1f4469c8aab0fba 0x34e4335803d1a6e 0x16fc7438d52807f) (w 0x13a449e8c6b0696 0xcb632f86150f9a 0x170429284b70c61 0x18543e686ef130a))) (q (q (w 0x197c3e8829f0572 0x1f7401f87eb065a 0x34dc69c803d1556 0xfe0c38cb0807b) (w 0xfcc009801706c9 0xb9a196c389070a 0x7bc718438983e2 0xd8424545c18336)) (q (w 0x10945e6436186be 0x10962488993112a 0x18c602f83951241 0x33444ea83390f01) (w 0x13c42208c8508e2 0x19e633c86c48c97 0x2472318c1010c61 0x10944c9848d04d6)))))) (q (q (q (q (q (w 0x185c23c8abc884b 0x382c29d448d89c6 0x6ac0d1818e8d8b 0x1ce43258528831f) (w 0x13c45d28a93130a 0x225619b8da28f03 0x347465286f713cd 0x109237bc4f1066e)) (q (w 0x2a7a212c92512a2 0x1ab4099491d86da 0xccc5f04425884a 0x63a4c9c35906a6) (w 0x63e1668789053e 0x4ca272ca4109c9 0x146c6354915922a 0x6ac74687de93cf))) (q (q (w 0x2cec5d04a6b8342 0x38a255ecd3f0a52 0x2cc0684ad98166 0x101c217801295bb) (w 0xda41b28d34880f 0x4c006801707e6 0x14fc612879308c2 0x14fe33784d71362)) (q (w 0x2e8601e89b1830a 0x31da5e6c6e117b9 0x2e844704bdd8b2e 0x30961c58d349743) (w 0xba25d0ca2b1741 0x262c2074c6b855e 0x32c614f840e9317 0x133c68ec479090d)))) (q (q (q (w 0x27464e8812e9a6f 0x5ea69cc5e70915 0x2dc7478173144a 0x35f61a18cc4944b) (w 0x378e3e1806d1185 0x32a45a68d7d0471 0x30cc5f28bbd1ba2 0x11e42fd4d7d9076)) (q (w 0x6740cf83f31ba3 0xc2e18585fa9bcf 0x167e2cf82490bb5 0xc2a6ffc6e7081d) (w 0x34009823906d2 0x144c2a383f3002e 0x185449e87d5198a 0x146c72e430b90f6))) (q (q (w 0xc2c6a98de707da 0x1854698881f0c76 0x279a185c87b1866 0x1a4c207481f8b72) (w 0xa7c0d58c970ed6 0x24f62f58a5890f7 0x1d843498925081e 0x72c5dd49e78ed6)) (q (w 0x4d25ddc2e105c6 0x15b4581448f891e 0x298c1e4456d964a 0x274614f89d094c7) (w 0x1bec16a85e71cb5 0x379e03687c68df7 0x30cc185881f1aed 0x35de69087eb1a42))))) (q (q (q (q (w 0x386e0cf882d1065 0x327e64f85eb0df5 0xaf2714cb811bbd 0x13fc65c4ccd999a) (w 0x38fe0e98b249c67 0x219272dc51b1951 0xd3c2f482a503fa 0xb4c16b84f709ea)) (q (w 0x247c4948d510e1a 0x4bc35786ad0d6a 0x153a432c3370206 0x2c926a8c1ad06e6) (w 0x24944ec849115be 0x328c6124adf8726 0x40c64f4c2589ae 0x327a72ec1d3193f))) (q (q (w 0x3da732c1d30726 0x39944614e6b81ba 0x30962f88c249d0f 0x18ec61d85f11a69) (w 0x30ee16280f5160e 0x2cdc16689b105f9 0x33fe22a8cfe9a6b 0xda261dc4d71875)) (q (w 0x1a4c65843f387e6 0xe341194e8f8eee 0x1ab42bb8929124a 0x40c49581330396) (w 0x2d165c08b448467 0x38d66628e5b1c69 0x396e11482910051 0x110425d87011ae9)))) (q (q (q (w 0x3a4629485251a7e 0x3a4e22284c10a55 0xcd474ac28106ad 0xf2c5bd82069d2f) (w 0x1a040d680690aa6 0xf2e380836f00c2 0x1f222a9c0b90051 0x150c2114b7b81e6)) (q (w 0x273e49f89ce9d33 0xa274ac3391d29 0x2982014c0d504aa 0x2cca06ac525065e) (w 0xa4411c42558592 0x5c1b5855a8593 0x133c009800d065a 0x23c1ee455b89be))) (q (q (w 0x291e523863a94c3 0x1cca165c2cb1029 0x2c6e0bf8b5d1636 0x30b2599cd410991) (w 0x24946b64d4180ca 0x2e944824d6d92a2 0x396e05b8e5a9d37 0x10743d4874114b1)) (q (w 0x2ebe2788529175e 0xe2a74ec28506b1 0x9ac2d74e9f813e 0x19d438945af8c8a) (w 0x11bc64683c68ceb 0x373a646c90f0726 0x1242229c45f08a6 0x243c1c985e703b6))))))) (q (q (q (q (q (q (w 0x179e1488a2483b7 0x11c436388df156d 0x249448781db0bc6 0x76e4a88ba513b2) (w 0x23ca512c1051b3d 0x311a6cfc57f1506 0x2a0c59286dd04ce 0x841bb4b259b3e)) (q (w 0x35fa1e2c3c9078a 0x39626cfc3c50e22 0x6c434a4e598cc2 0x2cc3a84695826a) (w 0x38de08d8e369d43 0x28a2751c4cf155d 0x2a7a752c199033e 0x11cc3a44ea78726))) (q (q (w 0x24761c9891c9d53 0x2f0a4f2c4d713c9 0x11e455f4bc38b52 0xf7402583d2957f) (w 0x26e64dc87ea9d57 0x32756c12105d1 0x1242757c45108ba 0x2e42758c1010732)) (q (w 0x28743644b9188e6 0x260c52f46c98726 0x297e10983dc9307 0x3ab2578caf10d01) (w 0x8c45a24ead83e2 0x3a3c71f4eb3846a 0x23ec43d88f09d1f 0x23dc74788749d6b)))) (q (q (q (w 0x3ade46188ed10b6 0x3ada40dc3371035 0x19844854eb78bfa 0x230c42d88f71c8a) (w 0x3ade75b866b11c2 0x279a71ecc331c79 0x2ea475449e78726 0x1cfc3b7890f0922)) (q (w 0x279c6a88393154e 0x207471e890b1d53 0x23dc2a1888d0256 0x2de45a44eb990b6) (w 0x25dc25d87470b56 0x13c41c98a8114b2 0xadc193848692ef 0x1ec44bb85eb08de))) (q (q (w 0xc9e27881ab0256 0xc9c237c0eb1011 0x153c64b836d06de 0x3ae4330890b13ce) (w 0x23dc43a85430356 0x238446188ed10b6 0xc9e75b8a2b0c46 0x1b222a7c1030ded)) (q (w 0x19c3aa892513b2 0xe4c506852900be 0x17f471e888c8d93 0x19fc37146f79d6e) (w 0xccc19c86e38516 0x15341a98359035e 0x16524bbc6370b1a 0x2e740978db1185a))))) (q (q (q (q (w 0x150c34a848706da 0x149425b89770be2 0x1ab437387550ec2 0x111422581db0e0a) (w 0x1a2442f85430d92 0x215c42988490f9e 0x76e244862310aa 0x1fac2a184f11d51)) (q (w 0x367450b45958fbe 0xddc39083c68be3 0x1a046c6871b1b3a 0xe4c0d481a3185a) (w 0x1a5607e810100e2 0x5840f68e570c75 0x312461b8173012e 0xd1405b829112fa))) (q (q (w 0x586271817f1c62 0x248422286951c59 0x23a447884f1141a 0x16540388e6d113e) (w 0x39b43f045958726 0x76e0ed859511ce 0x23644288e6d0fb9 0x3adc19386f703b6)) (q (w 0x165633587e683b7 0xc9c2ca866b1771 0x19ac10281db83b6 0x3a8a0edc1db1186) (w 0x19ac619830b103e 0x69c59d8a90840b 0x2b6c3af8a830666 0x1acc35b89d91b3a)))) (q (q (q (w 0x5843f981350d5a 0x111422580f90f6a 0x13c45068921087e 0x21d4335820510f2) (w 0x21140388863102a 0x21f443087d110ce 0x76c437886d10d6 0x1f9a0b0c3271d6e)) (q (w 0x58433789b10bfa 0x19bc2fe885a83b7 0xc2e73388ec840b 0x58410280711556) (w 0x2aac46141db83b6 0x32320edc16103b6 0x2494393846119fa 0x33fc35686b3155e))) (q (q (w 0x1e4c5098071026a 0x21143368b371a6a 0x76c43a886f10ce 0x1f3a0b0c16109ae) (w 0x285a0edc85b1a42 0x8165dd8adf065e 0x1a4444682ed0552 0x1f9c6be890b09e2)) (q (w 0x76c1c988e111da 0x12dc714432782c2 0x2eec56f87550a4a 0x1a4450987d30552) (w 0x1f7c3e68d7709e2 0x76c1938d210fba 0x76e0b08393056a 0x24944a88d510c95)))))) (q (q (q (q (q (w 0x4d435786ad123e 0x2834222892101fa 0x22346a7881d1216 0x216c2a180711cba) (w 0x238445588fd11da 0x76e0ed81610726 0x76a193c1031b35 0xbb410241db9456)) (q (w 0x3232102c2a911da 0x1ab435989250e4e 0x1c409a86b71a5e 0x1a4444682050fce) (w 0x238442d890b09e2 0xe4c0b0866b0cc2 0x28ac47b41db83b6 0xbb62208b68840b))) (q (q (w 0x317a0edc1db0409 0x13c40818a19194a 0x165619989ba840b 0x76c325ca2b1185) (w 0x76c26d87e683b7 0x36744e78db28d23 0x1cac39086b70daa 0x1c41c989210202)) (q (w 0x2eb421f8e388d2b 0x22ac49080f90d2a 0x20ec5c08eb311fa 0x1c46a7890b0552) (w 0x190c54146958726 0x1c8438789d906ae 0x30b457d46f78e56 0x3a9c1b7837307c6)))) (q (q (q (w 0xfc3e182890dee 0x1a5427484f709ea 0x3a1c4468d4f1216 0x76c26b869100e2) (w 0x23b40b088fd1156 0x1a4646188f710b6 0x5843488c3b166d 0x5860ed866f03b6)) (q (w 0x76e03789130a51 0x185465c8c331779 0xa7c19b868e8d23 0x1bde55387568d2b) (w 0xe541df8e2303bd 0x2a9c39f43958356 0x17ac67d839c8ec3 0x29641e18394903b))) (q (q (w 0x2af43638761103a 0x6ac37b8b3b0a52 0xe5647e88ab09e2 0x14a42258e770f85) (w 0x170471885b70dee 0x157c1ca880909c6 0x1a5444684f11076 0x230c47688750356)) (q (w 0x216c0b086911216 0x170619b8a76872b 0x29645b483c3034d 0x11044928951148a) (w 0x1c14384870f073a 0x3a4459d85291a7e 0x13c45a2825d0b82 0x35d44ea83ca873b))))) (q (q (q (q (w 0x247c4a88725020a 0x1d645b1870f0daa 0x106c3af87570eaa 0xe7425b8b4d0a4a) (w 0x23f44558623066e 0x13c407988091076 0x1adc492876c873b 0x29e21e1c1330d5a)) (q (w 0x1b544e781a71b1a 0x12dc292875f0d6e 0x3e40808e0d168a 0x3bc3f380710786) (w 0x13c41ce888d0552 0x22ac2af8d7d1216 0x216c476883b11fa 0x23844618161072a))) (q (q (w 0xa2422581da872b 0x13c437b852883b7 0x2a843078b68873b 0x254474a82850797) (w 0x1d7c3aa870f1692 0xad4075803c8b83 0x3634150868e8d23 0x296237bc28517c2)) (q (w 0x1c1c3a387a5077e 0x1c0437b83591692 0x1a444048b3b103a 0xe7422084450b82) (w 0x6ac47e88ab0abe 0x58446188ed09e2 0x3a541e5439d90b6 0xe3c1dfc70f12a2)))) (q (q (q (w 0x28343af875506de 0xf2e2788529137a 0xefe3af83bf0ea9 0x14a459d828105d9) (w 0x261410381a71d26 0x1c243868951148a 0x1c0474042ed8e0a 0x110422283bf1676)) (q (w 0xefe74e84f10796 0x24944a881ad0f01 0x13c4382870d05da 0xf0c07e83bf00e2) (w 0x202407787e700e2 0x22ac0b0855f01e6 0x216c47688c311fa 0x242c1ce88751216))) (q (q (w 0x28ac47083950cc2 0xe560d5869485db 0xe7642f8337108d 0x13a41ac803f164d) (w 0x6c35a84250e1a 0x383407c8deb0266 0x1c4455855f0552 0xefc432888c877f)) (q (w 0x97442d88ed1156 0x1f9c26b883b168a 0x136c01e8d7d1216 0xbb451581611186) (w 0x7720b0c2ed0cde 0xa9c16981070802 0xa7c37e869314ba 0x23f44a58904820f)))))))) (q (q (q (q (q (q (q (w 0x6ac5018b8a83bb 0xb9a153c5830afa 0x15f431342ed99ee 0x269432343bf8b06) (w 0xf2e2da8b2a8787 0x141c4448b87119d 0x2bcc47e4425919e 0x170623b8b7689b7)) (q (w 0x25a2348c4e9170d 0x160c4f189b5096e 0x33745d246958afe 0x39c1b283b111e6) (w 0x201423b8ca3090e 0x240449984c3096e 0x160c41a857d0d2a 0x1a561c685810afe))) (q (q (w 0x23cc5d289371739 0x39c1b683650762 0x201423b8ca3090e 0x15f449984c3096e) (w 0x24022c1c583106a 0x1a5447485831456 0x160e47e85c10d22 0x77421288dd09b6)) (q (w 0xeea0eec889119e 0xfb425483f11af6 0xf74273804b0056 0x17d42e7848707a6) (w 0x28a4700855d033e 0x35ba212c37f1d1a 0x8a41f2845d0b8a 0x11a40c6827689b7)))) (q (q (q (w 0xfb425485c51ade 0x166c63c84db09ce 0x37406f84870452 0x3dc68381c3001e) (w 0x180c17e84250066 0xeea13bc37f0cca 0x12a42558a091942 0x38424384e707da)) (q (w 0x12c1b3847b01ba 0x16641e983dd0116 0x3a94338837f0b9e 0xeec2548498884b) (w 0xf74215845d002e 0x84c00780dd07b2 0x180c315848701ee 0x15542ae85f50376))) (q (q (w 0xdfc2128e0718f2 0x13c254834c884b 0x136c1b583d909ce 0x4ec09e81370452) (w 0x9dc0e182f501ca 0xcc3018487058e 0x31e42aa855d0bea 0x1094338837f0cca)) (q (w 0x4f60e681d0826f 0xada0e8c67111c5 0xa7c37e8693031e 0x14042658536831f) (w 0x1096285845684ef 0x34e204ec4050139 0x8e2202cc45083e 0x5d46b18311052e))))) (q (q (q (q (w 0x11544be8e8b0172 0x145c1db43118316 0x75c58f44578936 0x11943c9433b8676) (w 0x4d2266c4cd0a6a 0x67c2fd45358076 0x15417445c1833a 0x2c0c12f82068d23)) (q (w 0x352234ac1ab00e2 0xeda37bc55704a2 0x13323b0c42b0026 0x134455f44cd89fa) (w 0x1e061bf855c8edb 0x1e962df83ad0ae1 0x2016093811f06c9 0x122e6188e050915))) (q (q (w 0x356a40ec2851445 0x15413448358206 0x135424348659b7e 0x12e41f14913865a) (w 0xa0e1418b7c9267 0x24de1b38369092d 0x16a42d986470ea1 0x25de2618a7892d3)) (q (w 0x152c5cf84a51649 0x107c48f892513b2 0x4cc53186af0d5a 0xe4c2a1855f1242) (w 0x26d62748c30894b 0x27344928955173d 0x26f609786af0d5a 0x15d24e7c1c5109d)))) (q (q (q (w 0x209c1d3819b033e 0x275c1ca873293cf 0xa7c6498968872b 0x440058015066e) (w 0x27aa4b4c8330c12 0x2c00a875d05ea 0x25a42b949d78022 0x210c0cf819b1066)) (q (w 0x74c315881093d7 0x4544eb89eb151a 0x2c00a873d0f1a 0x275e4a788430022) (w 0x20fa4f5c81b0e65 0x38fa4ebc9d71456 0x30a250ccd871806 0x20ac13f84f11b3a))) (q (q (w 0x204417d8e111c2a 0x3a0a50cc3371432 0x543ae82f51bf2 0xe52511c0110016) (w 0xe56008800b002a 0x28641ca82fb13d5 0x288c008800b002a 0x1e344eb88271086)) (q (w 0x54005801101de 0x25a441f43959296 0x15cc70d88431cde 0x20cc0cd819f1076) (w 0x3bc3c683951446 0x5400580111076 0x15cc2e385fc872b 0x67c0cc85570336)))))) (q (q (q (q (q (w 0xa7c0e98a1a904f 0x1d7439988431067 0x54187862b1296 0x209c3c180110016) (w 0x3bc3c68395105e 0x5400580111076 0x445f643958f9a 0x131a3e6c19f0336)) (q (w 0x1afc27c48278806 0x67c0cc855689f3 0x46422b8cca833f 0x1984586445788ee) (w 0x16ac27c46bf8c2a 0x25a622289ba89f3 0x116a4ebc9711401 0x12c46c4445b89aa))) (q (q (w 0x36324f5c62107da 0x3cc1954a19980e 0x2e8c3ae42cb8596 0x2c0ce8015066e) (w 0x676197819b0022 0xcae2b3839b0ac9 0xa7c37383c10dd9 0xf0620485388737)) (q (w 0x205411a822b0595 0xb2e26585388457 0x2c622b3c1251a59 0xa7c66a4a23824a) (w 0x2a061b38b7694ef 0x12fc25c84ef1375 0x142c0c28d4c957f 0x2c0e2818ce895bf)))) (q (q (q (w 0x3742586c4fd19d1 0x99461a4b1f8c36 0x3cc43c42658a86 0x2d2603c8adc964f) (w 0x103a5b1ce651121 0x271e4e6892d138e 0x2dde4e6892d1ba9 0x2afa5bcc5e10c51)) (q (w 0x14ac29482610662 0x39ea55fc35906a6 0x13144dd4b878356 0x210c71b8a689717) (w 0x13bc1c7892094d3 0x111425f852a973f 0x24560388914975b 0x231a5dcc3ad0795))) (q (q (w 0x21e25ddc8fb1cca 0x2c9c4064bed858e 0x2fb43014b278986 0x337c4724bed9216) (w 0xdfc6838c909807 0x272614c033038e 0x4dc34c81c70036 0x163414083050cfe)) (q (w 0xd6474e83530c46 0x17f455d862f0e62 0x1c1c42f82b5120a 0x55c34987a1139a) (w 0xaf437789b702b6 0x38da00dc80d0342 0x5fc05c817b16ba 0x180c17e852509d2))))) (q (q (q (q (w 0xcbc3e3827f08d2 0x1d5c1a9873106b2 0x24345ad8b770e0e 0x6c27184d109c2) (w 0x239442f82b50342 0x38b200dc4b719be 0x30d60d0869980e2 0x1fac00d88c710be)) (q (w 0x684716401b9216 0x30a434c88c69877 0x217c15a81a10036 0x2ddc3ab401b8fd6) (w 0x29545618132988b 0x16642aa4c5f8206 0x33c0728ea0991b 0x1f1c0c88cdd8306))) (q (q (w 0x273456d87070e62 0x217c0e98a550dda 0x33ee2888cbe8323 0x10ec609832d1b0a) (w 0xdfc2a2813f161e 0x1cc46c58706827f 0x217c09f8cdd0f8e 0x44464182f51122)) (q (w 0x9440c888fb18f2 0x71c0e1824704a6 0xbd444882b50342 0x7fc39841118c06) (w 0x3abc1ee413f8896 0x74c1c986fa8323 0x300c019811083ff 0x371200dc90b0036)))) (q (q (q (w 0x18ac4854111850e 0x110437942478036 0x278c44846f389de 0x337646b8d270df7) (w 0x231a617c11d185d 0x28244c784e918a6 0x1a34372828b185e 0x11dc48281c90476)) (q (w 0x1bac554852899fb 0x94c504849b09d2 0x7246178cfd0452 0x278c44883310066) (w 0x7ec15a8cdd08ee 0xd4c1ac826104fe 0x273435a89850e0e 0x91c60187eb0dde))) (q (q (w 0x1bae4858bed0036 0x1bac0d08a550df5 0x1bae4858bed0036 0x1fac07c8e0914a9) (w 0x1bbc35a8d268df7 0x203a554c7eb14aa 0x104c07b83dd18f2 0xcb424384e10812)) (q (w 0x84c28b851116b6 0x235c23b86031412 0xad40d086fb1552 0x6e45348891048e) (w 0x2fb400d86eb037a 0x10e424b401b9216 0x134440642478ae2 0x1bee7138c128dd7))))))) (q (q (q (q (q (q (w 0x203e27084d10019 0x362503c3ad140d 0x383a0b6c0d302da 0x376c1454a6989aa) (w 0x1a3434086e50202 0xd641a982610dbe 0xd4c13082268517 0xfdc1bb46e586b2)) (q (w 0x2aa627e8cbe86ef 0xcb25f6c5450ab1 0x8f415e4cdd8a22 0x15146268b2a99fb) (w 0xcc0708366989b 0x34be04483dc99ff 0xcdc69ac29f14f9 0x2e6e3348b9a9a73))) (q (q (w 0x35361f283ed09cd 0x2f665ec83a10019 0x12a42168409155d 0x26b626189ac9a9f) (w 0x14e422a84cb155d 0x61453489450a7a 0x293c66d45398ce2 0x293e0958a13128b)) (q (w 0x1e3260ccc191511 0x2ad2087c117021e 0x1da255ac91f125a 0x28ac43b4d63930a) (w 0x112c5688e3a90ef 0x48c08e89369aef 0xe3453149379842 0x11dc504849701f2)))) (q (q (q (w 0x24544548a0c892f 0x3da24bc49709d2 0x1dc452448a9800e 0x49417e49158dfa) (w 0x11845574a49822a 0x18245454c2188aa 0x35f61d88c949517 0x1ea2588cb1118e9)) (q (w 0x245632387ad122a 0x38424c84b10bf5 0x361e23b8d8581ba 0x166463c4d8b8a8a) (w 0xf4a6d9c32d1b37 0x37465bf83a71a9e 0x127a087c0ed021d 0x17c33e4dd5824a))) (q (q (w 0x21941da4ddb80ce 0x45465f4df99b7e 0x3084265886a9c0b 0x2bfc4304c2190d6) (w 0x12dc65f8e07824a 0x38362cd8c789c13 0x1ed2707c9111375 0x1d7c38784690e62)) (q (w 0x308421f84b70a56 0x21d443089e3108a 0x10c40af8d4c9c23 0x5f4065817682bf) (w 0x57c557846d095a 0x21e4278891b065e 0x353c57e80f90cca 0x39d428f86230812))))) (q (q (q (q (w 0x1d544a8875f0d6e 0x308421f84b70a56 0x32e433887510ee 0x32c0afc9e31089) (w 0x32e43088751c22 0x32c3e8830f10c1 0x26343d540cb90ea 0x199443c84f11a12)) (q (w 0x21dc61084b7087e 0x32e0658e7510ea 0x21da218c42b19cd 0x39d433288791c12) (w 0x21a42048431155e 0x32e43a8d4f0196 0x3622218c7110789 0x26361f6846d89fa))) (q (q (w 0x121c1bc8511155d 0x32c087849d085a 0x145c557410f88ee 0x2246334c218a22) (w 0x16e428a8b8298cf 0x16be2d786489707 0x30ca6a7c07515b9 0x5fc5114c338cc2)) (q (w 0xabc08f82e49447 0x243c5e78ab69c13 0x3da5e7c4f10b56 0x30841bc848709c2) (w 0xea4003800f093a 0x3846433812308ee 0x12741ea83791841 0x384403e8117021e)))) (q (q (q (w 0x21e2087c8670752 0xa243ce4e11929e 0x384452786028f3b 0x14e4274886b135a) (w 0x45443a88771412 0x5fc6768adc8a73 0xe2c3c684110246 0x12dc651848701ce)) (q (w 0x14943da87f3087e 0x11dc6298bf70a52 0x21ac43384e910ee 0x21844f18a0e8717) (w 0x1d5435b895119b6 0x21dc433838b0ebe 0x14e43e885fd0ce2 0x282c0fa438b89d2))) (q (q (w 0x1ba419789e305d2 0x3dc53d886101c2 0x138401587f3128a 0x121c1ee8495096e) (w 0x11dc1bc845d07a6 0x21ac30486230a72 0x21dc2a385fd0ce2 0x222a1c5c38b09d2)) (q (w 0xe2c610449581e2 0x35341ee8d888717 0x328c01a802b0196 0x33ac50484951cd6) (w 0x188c29c84770716 0xd62fe867110ee 0x139c73584a9197d 0x4dc1ee84130056)))))) (q (q (q (q (q (w 0xdfc08784950196 0x188c29c83bd1966 0xd9a087c67110ee 0x339c6758a0901ba) (w 0x1c40af8860826f 0x1adc4a881351346 0x1824292875f0eaa 0x12546a6415f90ee)) (q (w 0x57c2748ceb1b12 0x21dc31185390fa2 0x43c433867110d6 0x43e25b85fd006a) (w 0x121c09b83851841 0x205401a810f1946 0x57c433403588ee 0x1fcc73584c3178a))) (q (q (w 0x11dc6518cf3092a 0x21ac43b85390fa2 0x13a401a85fd0ce2 0x57c6e88866821f) (w 0x13a408784b7090a 0x19c443585390fa2 0x381a01ac0350bfa 0x282409b8ca3096e)) (q (w 0x21dc23b8815006a 0x43e00788a8806b 0x57e2438d990969 0x2af201ac03510e9) (w 0x9e4508438b9812 0x9e630a86591aa6 0x121623b8ca3026d 0xeba13cc66104f1)))) (q (q (q (w 0x252c43c43af8246 0xd643a8035092b 0x2fea29cc33719ad 0x20145e2478d8c12) (w 0xbec3f447f38702 0x100c380481590ba 0x189c31484f71b1a 0x1e846688c310c8e)) (q (w 0x1824373869312a2 0x195430e8ddc9117 0x107420248a98bba 0x26b62788d6c880b) (w 0x926184824904dd 0xdd2137c55f1649 0x10cc57343098042 0x28c20c4375876a))) (q (q (w 0xeac6db4387870e 0x284675287cc941f 0x11e41968c8d0025 0x14c17483130bf6) (w 0x8e4154856f076a 0x28442a28be318e6 0x70445643138b6a 0x2bdc1b24a4f83e2)) (q (w 0x1d6c5274ae78ab2 0x15d40f88ae70b8e 0x28442a280e90626 0x7c45738bb70aaa) (w 0x3a42a283130aea 0x70457343139422 0x15cc2b881f106ce 0x284650880e90a8a))))) (q (q (q (q (w 0x293e2e3875b1159 0x283c712837f0aaa 0x3a42a28a110626 0x155452785708627) (w 0x2b9c0e08bb706ce 0x20ea0e0c54501d2 0x67c2b985c70eb6 0x7062a281c10336)) (q (w 0x704508c3b11b6d 0x89a0e0c5450626 0x2c7c00943138502 0xcb42aa4a4f8b7e) (w 0x43a2d2c5a515cf 0x2c7e23c848709a2 0xcb45738cf917d9 0x199c3ad4b258a8a))) (q (q (w 0x272e15689ca8ccf 0x30863d686930579 0xf64234802b0129 0xdfc7064cd187a6) (w 0xd9c1b283d899af 0x9841fd89ba99db 0x2db41ac83530c5e 0xfa428e4cf9977e)) (q (w 0x17433e4d5387ca 0x12e40d94d6d972e 0x6ce69f85250a52 0x181c2f08cd90cb9) (w 0x246c1358c3099b3 0x132c26a87f884d7 0x9ce13981f29b33 0x33fa04ec2450139)))) (q (q (q (w 0x14447024cff8332 0x37460c38e8a9b6f 0x2c325e8c66117a1 0xeb41234b0d88fa) (w 0x2f362bf8bcc848f 0x1bca58cc17f1631 0xa2472546f3871e 0x2b3e1448ace9c0b)) (q (w 0x18fa56cc12115b1 0xfe46a3425584aa 0xc46285831087f3 0x8966aa82250505) (w 0x366a141cb6719f1 0x186c7194b6786f6 0xd045974cf98cd2 0x30b41df83e29a8f))) (q (q (w 0x2a1c1368572877f 0x115421e426d8bde 0xf8c27a85ae9aab 0x2c726cdcdbb0f0a) (w 0x35743ae4b1d8452 0x18a26aec36706d2 0x10626ddc60b0946 0x259a055c0ab0b42)) (q (w 0x8f42a64e078206 0x38462828ce89c1b 0x338a583c66f160d 0x2a9270ac3371816) (w 0xf1a1e0c5070782 0xb2a1bbc3c906ee 0x7442fe42cb8a02 0x2a964a5890c8793))))))))) (q (q (q (q (q (q (q (q (w 0x25fa56bc06b15ad 0xdda711ca990be6 0x132c64846758cea 0x1d7c4d64e2588f2) (w 0x304a713c6ad0d6e 0xa245f743b5876a 0x19942d98b109c53 0x186c28986589623)) (q (w 0x187c23c8ca09c67 0x32d411c8dc9055a 0x335c2a2883f17c6 0xbe4484483f96ce) (w 0x32d43018908996b 0x335e15482e4996b 0x35060978d410269 0x307271bc94b10e9))) (q (q (w 0x21e271cc2850b22 0x105c2d34e379c6e 0x13c4135441784b2 0x38fe3038b0084d7) (w 0x32aa353c6ff0d4d 0xeac61146ff8cd2 0x1f9627887e49847 0xb4a152c2a519a9)) (q (w 0xb4e494892515f2 0x14e2164c2970591 0x2aba57cc7ad0e1e 0x32c215845f1a3a) (w 0x1ac1ee83d90f6a 0x30a46b4445f80b2 0x1f9424a47b5890e 0x337c435887710c2)))) (q (q (q (w 0x12564f1803510d2 0x2da2557c4bf0e01 0x254474a8bb11b56 0x1d54387892d124a) (w 0x30a6304875f0eae 0x2da44dd8be90f59 0xa144b08bb097d3 0x246c4d28e9492c3)) (q (w 0x2ebc3808d8d17d2 0x21c436784b91852 0x2584278893510c6 0x21dc66f886b0c12) (w 0x3a544d2826a9ad3 0x1c344c289ac9c97 0x2e5c33e4e578e0a 0x17472b8bb30db6))) (q (q (w 0x11cc7258be91c4e 0x24d44b08d6908e2 0x218c438860909e2 0xd424a884510d2) (w 0x38dc43b8cdf10d6 0x6960d2881c9ad3 0x283422289bb179e 0x296423884f11d62)) (q (w 0xdfc48b87b4979f 0x218c4388bcf10ce 0x246c19989251c96 0x16a4641886f11be) (w 0x182443484f11862 0x21b44a5887912a2 0xd424a88451ad2 0x218e66f886b10ee))))) (q (q (q (q (w 0x28ec1bf80cb0f69 0x320c431838d10fa 0x13c44a88c310b52 0x35a4436894b10f2) (w 0x337c4358877092a 0x32e570803510d2 0x1c4433837f08bd 0x21146b4886d0196)) (q (w 0x302c68440cb892a 0x218443c845f866e 0x1f4443b830f1296 0x21ac01a88690196) (w 0x130c39d403599be 0x125657c8d088197 0x283239dc33706a5 0x2fa43e8c441071e))) (q (q (w 0x21862d085d8908b 0x218e27584711301 0x2b12433c9fb1739 0x15bc32e4869814a) (w 0x1104294456f893e 0x130c141852a90d7 0x2db45df86e490db 0x148c1fd86248dcb)) (q (w 0xcd433f43fb897e 0x189625f86dc8a47 0x2c4a33fc4b91409 0x3734100425984b2) (w 0x3652437c5450c3e 0x3122438c50d0302 0x21d243bc35904fe 0x10dc4394035806a)))) (q (q (q (w 0x21d633789dc90e7 0x183e30784ed1541 0x102c215c42b17cd 0x21e62848de48817) (w 0x21f65868b030025 0x277a48bc54518e5 0x251c66a49dd8cde 0x2f6a4efcca509e2)) (q (w 0x2b1648d8647084e 0x1066231859d0831 0x2cfa351c6a30e55 0x45c5ff45158a2a) (w 0x2be6690803495c3 0xdfc51480331979 0xae456181349607 0x2cfe4fe8e529627))) (q (q (w 0x2202548ca911799 0x178c6404bcf9a16 0xaf24b3c4f112ce 0x47450449d793ae) (w 0x32962878cbe823b 0x346265fc3a507a5 0x11c1734d198742 0x8a42d34d218092)) (q (w 0x3be07780348b4f 0x2d60f680b504f9 0x1fa20f6c2430579 0x12fc1604d69996a) (w 0x37362a28dcc8583 0xec44a8839f1101 0xac415b875d0dce 0x11e44fc85fb053a)))))) (q (q (q (q (q (w 0x15ec0d0820910de 0x171c2da855715ce 0x223c4418c750b52 0x19ac33882011122) (w 0xbdc01a8dcd0cca 0x180c2fe88190a8a 0x180c09582fc8403 0x15ee44582bc8563)) (q (w 0x35242ab823b0342 0x16a433285c71122 0x1e242a2888318ea 0x220410085fd1112) (w 0x17f4338888f006a 0x171c163855690df 0x19c44418c751b9b 0x17f4301854510de))) (q (q (w 0xec437d8bfe90df 0x371c0748b248763 0xec4123875d1b16 0x385c2a2820108ee) (w 0x17f4335886f0a8a 0x1d0449e82b68403 0xe7c3d687a90d26 0x250c74a86e08df7)) (q (w 0x25443868d9b1b72 0x1ad47138445139a 0x4d472786af0d5a 0x2312437c4f100e2) (w 0x171c2ab883f186a 0xd42a28c750bfa 0x1fa44f1885d0382 0x26d449b483f861e)))) (q (q (q (w 0x2ddc3d3839f0fb6 0x28442bd87da927b 0x130c3e480e7176e 0x1ec43f187eb127a) (w 0x6840cc81c1006a 0x15ee2a28557006e 0x189c294841d17b5 0x12fc496898516ca)) (q (w 0x1e9c3d5835f0972 0xe7c27886fb0d9e 0x1a6445b441d8c12 0x684427837f127b) (w 0x12c431049b58aae 0xabc23f8ca10932 0x26d45088805176e 0x8ec2bd801b083a))) (q (q (w 0x6640d08037045a 0x171c2aa85571a92 0x20fc4f1830f0bfa 0x70401a8549105a) (w 0x10762a28c750b52 0x149223fc30f0fd1 0x28ac20e44b1988a 0x362c5db441d8402)) (q (w 0x201616e849a8af7 0x189a41fc5e50c4d 0x2c6419449b592e2 0x187c3438317095e) (w 0x12be1568ddf029e 0x10dc4a48e170f15 0x1ef42578d710866 0x1e8416e870f0e62))))) (q (q (q (q (w 0x189c2b985711d5a 0x16342cc85c7055a 0x2f8c6a482391bbe 0x704428882b0a8a) (w 0xdfc34c88b8895f 0x166c2aa85570342 0x21442fe8603095e 0x20b447287dd0c12)) (q (w 0xc3c51583c90a8a 0x80466f81c1006a 0x80610089e3083a 0x35b220ec62b0fa5) (w 0x3946ae44af9722 0x187e41f82b88ae3 0x126a24bc071092d 0x71401a468781c6))) (q (q (w 0x25262fa898e907f 0x118c0b6802b012d 0x2ffc6b880978152 0x33ec5ea8e1d1412) (w 0x1ef413f81cb024a 0x1b343988c170406 0xef40388aa70e0e 0x11dc0fd81ab1056)) (q (w 0x80446c830f0fba 0x172c645498f9106 0x263c45c87f31abe 0x263e441882b0bfa) (w 0xa241ac8b590e0d 0x284645c84690f7a 0xd6431385a91545 0x1c1c3d0888b1547)))) (q (q (q (w 0x36bc4e6869312c2 0x252c0e888e50c12 0x226c50885fd1456 0x80446c81ab11ba) (w 0x28f20e8c98f1192 0x34ec2ba82a10a82 0x157c54f8061071a 0x1c410181cb0d2a)) (q (w 0x3f433c40618356 0x1841b9813100ba 0x1abc3668723034e 0x6ac46e889b0abe) (w 0x6ac5ac80711192 0x220c46c830f0fba 0x1860e88201131e 0x220c03089e310a1))) (q (q (w 0x4c6579803480c3 0x18666f888300c2 0x74639e81c50fa5 0x299a33cc94b1121) (w 0x122c55081cb050a 0x1b3439f87a71b56 0x19e430484f1154e 0x80444280610abe)) (q (w 0x2ffc07685708917 0x180c23b82fd1492 0x206415a848b1102 0x74401a448b83f6) (w 0x2fa46148bae8ae3 0x392c4b089350972 0x19e630484f10d9e 0xcbc07989770fe9))))))) (q (q (q (q (q (q (w 0x22445f98b1109d2 0x221444487890cf2 0x122c01a82010ae2 0x284c301448b80c2) (w 0x392c49a88448cf3 0x1fd234ac96109e2 0x2fcc2748bfb01e6 0x19e403886951122)) (q (w 0x18401a857108e2 0x80444288890f12 0xac22b8c48b0bc6 0x19e62b882b503f6) (w 0x28dc34ac0eb0fe9 0x15c40d586790fa6 0x18424585eb0bc6 0x211a245c201110a))) (q (q (w 0x6ca20ec48b083a 0xce41998e7f132e 0x15c6278863115aa 0x26b429289350cfd) (w 0x1824278839f04d6 0x1e7c4c2879512a2 0x15c62b88bb10cf3 0x2614294843f1a29)) (q (w 0xd4c544870d0b1a 0x199458884e9065e 0x157c2b8889117e6 0x80444288890f12) (w 0xbdc01a8061083a 0x19fe24588470c06 0x24944c2886b1909 0x1c1438684bf0362)))) (q (q (q (w 0xcbc1a98a790d1e 0x22445f98b1109d2 0x19fc2f286090c16 0x80444288890f12) (w 0xbdc01a8061083a 0x107624588470c06 0x13a433fc0e717f9 0x304440c89370eba)) (q (w 0x20c10c484588ee 0x339c3db80e30532 0x294452984e90896 0x21146518033096e) (w 0x11dc4a588910c12 0x122c423841d1102 0x11746e3441d80c2 0x74417e448b88a2))) (q (q (w 0x371c710820f108e 0x322c5e983790272 0x180c03082010916 0x1444440887f178a) (w 0x107443f888116fe 0xf6c1d186348273 0x12413941d187ba 0x16d4710843d041e)) (q (w 0xf4c30183791b8e 0x107443f848b03a2 0xac33f836684e7 0x20640e882730096) (w 0x2fcc44884f10c12 0x21fc24580610272 0x172c2bb4273883a 0xbf403f81eb07b6))))) (q (q (q (q (w 0xfc407980eb0756 0x180c40c80f101ce 0x7ae5fe887f0bfa 0x224430484f104e6) (w 0x4e4030841d17e6 0x13a40f5806084e7 0x1994448860904e6 0x17620f5c41d0bfa)) (q (w 0x83c54281f30b4e 0x16d471081d10092 0x354c0f5851d0916 0x80430185fd0cca) (w 0x21fc31180610a3e 0x9cc09c8489083a 0x746515888e8273 0x1ce460341398272))) (q (q (w 0x264c74a81eb8366 0x20120f9c071103a 0x9ce09c806101c6 0x107603881ab178d) (w 0x2d643ab87a71cf9 0x6ac278860912c2 0x26941cf448b806a 0x392c3808a051326)) (q (w 0x18d62208e4e8b4f 0x23a425f84b90b4e 0x18242458a51113e 0x203c65145a789e2) (w 0x16d41d685768cff 0x203e1878138900b 0x12dc39b85cb070d 0x29c4157893b0f72)))) (q (q (q (w 0x1c1c3d082e90e62 0x2b544e68693065e 0x38ac27485a1057a 0x49470e8cfb1412) (w 0xd442689ed0356 0xbbc17982731afa 0x22dc41184770c06 0x17f409c82011176)) (q (w 0x2b5425c8e4c8f73 0x8ec1fa8a511c9e 0x126470e8ab309d2 0x4941398cfb199e) (w 0x227c417860308ee 0x8040e280351cda 0x18430481dd0272 0x39c07883669047))) (q (q (w 0x126c2748bfb0fe2 0x11dc6be81251412 0x4e403088231022 0xa5c04b449b8c12) (w 0x1cc45048d4b0f5e 0x1c1c0928cfb1c3a 0x9cc5098805154e 0x1f3c6be860308ee)) (q (w 0x80424d83950fbe 0x20fa04bc7b90272 0x1f6c42782739cda 0x18410080971196) (w 0x278c09c40978f72 0x126c18780968937 0x9cc47740978272 0x231440787e90402)))))) (q (q (q (q (q (w 0x9ce03085fd0cd6 0x25c13989e310b9 0x25e2fe866b0272 0x21bc57782a11799) (w 0xa1427880710fa2 0xbbc01a841d0502 0x11fc24d885d0c06 0x23bc4578901118a)) (q (w 0x19ac09c82010abe 0x9ce03080970bfa 0x182442b857110a5 0x157c2d3849b1092) (w 0x25c15a82730402 0xc3c3e7441d80c2 0x6ac61045718272 0x106c3168bcc8b4f))) (q (q (w 0x1e1c651867f096e 0x17dc2fa85411d5a 0xcbc19985a918ea 0x169c48d839f04d6) (w 0xc3c3ef87c901ce 0x2fec09c82010abe 0x1824030809709e2 0x107424d857104e6)) (q (w 0x126c245884c84d7 0x157c15a826b1176 0x9cc04b80610402 0x9ae5798138812f) (w 0x356204bc097006a 0x1fcc668427389e2 0x12241d38d7d13ce 0x4e430182f3061e)))) (q (q (q (w 0x16a41e18730873f 0xeac61385770f76 0x283c2fb8ead065e 0x39c078875303e2) (w 0x359c30489d70ffa 0x18410088d5109e 0x9ac01a85fd0cd6 0xe7c09c860305e6)) (q (w 0x2b041ed439f812e 0x15dc35685cb0787 0x4e40f883ab0c26 0x1841cf80970bfa) (w 0x1b9c146803483e3 0x9ac30987050d5a 0x1076030839f0272 0x1d54294843f0785))) (q (q (w 0x8e21e1c0610d5a 0xca4056831704b6 0x174c2e780e701be 0xccc11240ad88d2) (w 0xd4c1ac8d3f0c1e 0x8e4386875f0476 0xc5c35a86b71c4e 0x37c09a86d30652)) (q (w 0x2b41ed805901ce 0x25447428e9b174e 0x71c1b283c3124a 0xb64668838106f2) (w 0x66c0f780e305b6 0x8042af81f1083a 0xef42fe86650cd6 0x180c179830f04d6))))) (q (q (q (q (w 0x1842788139012e 0x3c41b540ad873e 0x1f2463a824f01ce 0x1cc450085a90f5e) (w 0x254438387a11862 0x13c437389cd0d26 0x180c17987cf073e 0x17f433587e9012e)) (q (w 0x2b409c830f00c2 0x2b43e78a6b057a 0xd4301830f05e6 0x25e04b813904d6) (w 0xcbc07c80e318d5 0xd4c09783db0ea2 0x1c1c35784691846 0x1640358aa70f8e))) (q (q (w 0x39b446381ab1c5a 0xbbc01a89e310be 0x23c403081390c06 0x25c2fe86650402) (w 0x1c1c3d086e4815b 0x130c15e89c70d26 0x3c4406419b8356 0x2b44f1885f0336)) (q (w 0x241410088f100c2 0x2aec09c8af3006a 0x1862fe8665012e 0x4e4030830f0fd5) (w 0x1862fe8665012e 0x304c02485cb07b5 0x151403082cd13f2 0x330c1c08c2e812f)))) (q (q (q (w 0x20943a840ad978a 0xe9c056807f0116 0x132c0c68178815b 0x5ca09cc4d10952) (w 0x12d47358501031a 0x11ec0a6813901ce 0x2d6c21c817c8273 0x39c1bc8e6b01be)) (q (w 0xf4a0cdc47b090e 0x66c71783790812 0x15dc2f789390272 0x1fc3a8820f0aea) (w 0x2446d1832f0116 0x18ac05688d70fd6 0x1843018959006a 0x4b435a86b08123))) (q (q (w 0x2441e68487096e 0x1fc045875108f6 0x1843f5810300b2 0x2b446b803d121a) (w 0x2464ac80350c56 0xd6438389cd0571 0x201c10c827f053e 0x256401a801b00c2)) (q (w 0xcbc09c412d8122 0x368c05f8b5b17ea 0x285422884690b96 0x3c09689c907b6) (w 0x1fac2fe80610012 0xd431580ad11ae 0x30fa056c09112b2 0xf641c08ced0ba6)))))))) (q (q (q (q (q (q (w 0x174c1ee40bf87b6 0x201c67682190702 0x210c05680bf0756 0x24604885fd0036) (w 0xb3407480e505f9 0x1ac1448afa815b 0x180c04880ac817f 0x1e43a840ad80c2)) (q (w 0x6ac51e412d810a 0xeac6134139853e 0x33b41c08d608337 0x66e05688430336) (w 0x7be07680f505f9 0x7c621f80cb11c9 0xf641d581ef19d9 0x7c437542019086))) (q (q (w 0x14c4486845116b6 0x83c3118aba841f 0x3ac07982fc841f 0x28ac48681f1101a) (w 0xf6c42f87c70512 0x8041c08ced0756 0xb3430180910336 0x337c42180ad00c2)) (q (w 0x17d458783688337 0x184166848703de 0x102410741f18c06 0x17f442183d103e2) (w 0x66c09687c70512 0x7c6048885f015a 0x2243f58103017d 0xf4c46b83ab0ea2)))) (q (q (q (w 0x24442f80611916 0x2b40cd812d0f8e 0x2fc42f41f183e2 0x40c09687c70122) (w 0x1fac0238bc511ae 0x7c41c0875100fa 0x246030819b015a 0x129c056c3051375)) (q (w 0xd4c140852b083e 0xd642618bf702ae 0x3a7474985fd1576 0x1adc4ae870d0ebe) (w 0x1c409a86af0d6a 0xad407989b9101a 0x231c48282cd0f12 0x2fe03088e50122))) (q (q (w 0x1840fd82cd0561 0x17f451b8aba825b 0xa7c0d581390bc2 0x171c2ab419b80c2) (w 0x151462681f18bfa 0x3ac406819b11e2 0x2fc01a812d0fd6 0x86205fc8e50036)) (q (w 0x40c13f88d70d0e 0x4bc1ac805901f2 0x273435a8707026a 0x18400d8d0b0dde) (w 0x18ac3f58959006a 0xdb424180bf10be 0x379c57d40bf91ca 0x4b6081827f0532))))) (q (q (q (q (w 0xb520cdcb610de9 0x317c57d892903fa 0x1c408181330d5a 0x80601a829f0fd6) (w 0x83e7498d7f17ed 0x335205fccdf017d 0x2adc38089c51b8a 0x18a42c8858f0c16)) (q (w 0xa7c16687890c5e 0x2f840e6820c849f 0x1ce438089bb1b8a 0x1d7c71c8c9b16da) (w 0x1adc486892d0e4e 0x2bf40b086af0d66 0xb343c481fb00e2 0x40c37988f1120a))) (q (q (w 0x148455f426b918e 0x1c343af81b3049e 0x1adc0d881af125a 0x4cc62f86af0d6a) (w 0xcc40e5821900b2 0x4b46c182d5066a 0xf414f890d0336 0x2ffc3a8412d806a)) (q (w 0x11dc07280ed1726 0x93e664875e8337 0x3a401a829f0a4a 0x14b44728cf30ea2) (w 0x210c030813709d2 0x2fc64784b70bfa 0x243458585248563 0x14b45ad88e509be)))) (q (q (q (w 0x333c50484e90952 0x274216ac4b708ee 0xd403082d501f2 0x66c3f582b101ea) (w 0x66e2fe80bf191e 0xb343c489590259 0x2fc5f688f1120a 0x40c379812b0036)) (q (w 0x239404888c700c2 0x4b60cd88d719be 0x9ac48682b5164d 0x4b442f81610402) (w 0x6c05f8bed00c2 0x66c46b8cdf11ca 0x4b60958091118e 0x13bc27582811bd9))) (q (q (w 0x2fdc2c58a3716da 0x1e84075880d0986 0x1bb434987570ece 0xa7c0d582b7154e) (w 0x243430182f9006a 0x1fac315885f02c2 0x1e2466f88e5025a 0x23c40488061059a)) (q (w 0x235c00d80bf17da 0x1c345df40918336 0x2fe35786b5125a 0x258a096c3310549) (w 0x146c1a18d4b1bba 0x2fcc58882fb0a26 0x386c33285b318ca 0x25dc3e442018abe)))))) (q (q (q (q (q (w 0xa9620383da84d7 0x41a158c3d90aee 0x3422083c35104be 0xa7c10080911926) (w 0x80617b803500c2 0x201433f80e70f0d 0x29ec0e587c91822 0x66c3048337151a)) (q (w 0x8043ed84771296 0x66e17b803500c2 0x7ec0cd8a2b1029 0x337c3ee419b85f6) (w 0x66e17d819b0403 0x180a12fc29f1991 0xcdc048419b8336 0x368216ac94b00c2))) (q (q (w 0x262c2c942d9853e 0x28143bd82210502 0x128c20184270e02 0x8863138cdb0c8e) (w 0xb643d087ad14e2 0x157c39e8035053e 0xb5410082cd0f12 0x1840cd885111ba)) (q (w 0x8064a580910c12 0x8061008a2b0791 0x1eb45388b650441 0x1e2430482d90f42) (w 0x1b5a110c29f059a 0x109c5e68a05094e 0xb6e4a5809085ab 0xd2100ccdf0401)))) (q (q (q (w 0x2b841b243058e7a 0x11dc6478ca301ca 0xd0e08a8b6a862f 0x36141b24351875a) (w 0x385c1d88247065a 0x1841668477191e 0x2ca2123c5450336 0x3a43c3439f8746)) (q (w 0x180c17e80f11846 0x11a40cd8061059a 0x125453d87af0f92 0x252c04883370c12) (w 0x1843e782010fb2 0x26140d943c38336 0x19e44b087ab189e 0x182468484f11c96))) (q (q (w 0x9aa1e6c2cd0f12 0xbf4274832f01e6 0x2446328bf31622 0x8042af83c3079a) (w 0x18416687cf0fc6 0x802135c7db0336 0x2dea1e1c06108be 0x175c21f827f0196)) (q (w 0x31942d985d505fa 0x16341e180910cca 0x184166820104d6 0x352a065c7db0336) (w 0x29ec5bd426b9b66 0x24419b83c38c12 0x8040308545105a 0x24419b8221006a))))) (q (q (q (w 0x32c3ef8545105a 0x66c030855f0f9e 0x60c6a740cb8c46 0xf462e680d8879b) (w 0x320c2e185fd011e 0x66c03082cd0a8a 0xcdc110441d8402 0x1cf404880350873)) (q (w 0x157c429894b0907 0x122e311819b00c2 0x32c0c183cd083a 0x1cf42e386f6883b) (w 0x66c64185450bfa 0x32c20e848b0402 0x122e0748034883b 0x804641854503e1))) (q (q (w 0x1b9c4a88d0883e3 0x293c14f82b70122 0x8b40df82b3006a 0x320c2a28061059a) (w 0xace0d0800f0402 0xacc24dc73d0385 0x126a159c19b03e2 0xf942a285a50336)) (w 0x1e645f6449b87d2 0xb342e182b30936 0x1514065819b00c2 0x159c2011906)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,25994340335139282386731012),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,139103053660188),(13,17047003262),(19,15680038727219794739205),(20,515044718533180521813973803150),(23,98967322140813),(26,1474612),(30,1139537711398584407),(31,1139534415682830481),(32,1612345298024325127),(33,15503483006),(38,113260906021007),(43,7305658333200229924999),(46,1261055727171215367),(48,16711999542),(57,178283314408939000453610389508),(72,139654688727166),(75,636376444643540596618935451816),(78,1207024624592855044),(85,8117504253867792375965),(86,2150158270771006118244576347389979),(88,1216014784571498502),(90,71938096854073946101915783),(95,154489773064237),(101,9187518997879225032728),(106,7047228260386444394588),(113,1121523314164293729),(119,1253428),(131,589422230695952685110458828501714244796455),(135,98966516727943),(136,14905446627756126642193),(142,14899929235),(150,3959873558),(152,16711606324),(155,122060220416132),(156,3726683693039898501161),(158,2150098843603716459575852614696964),(159,436899746289098769),(160,828762947488784520),(163,9224227824150620070045),(175,619037123143232545581432062086),(176,1139536063473451095),(178,7674638251220450508936),(180,124830113842983000930181145),(182,8228184702363708260488),(199,71946615422695656987404639681611186180),(200,981895232839811205),(201,1153060607593250989),(202,139103322087600),(203,1139534965237014675),(205,136904701190168),(206,118208439771199),(207,15839568035),(210,24741763153925),(211,1333121018059104264),(217,58488567378209363114513462012817031212),(224,127008962437301),(225,810742502202318980),(226,8412530502476195242009),(227,1026919682362613892),(228,1026919682631049348),(231,2150190453584585897409895756611588),(232,136901412487222),(237,3579091728799552012305),(238,7181353014),(239,732949363068065805943653335046),(245,36998185572564990936971705281908684104896126222344),(246,169332105977901),(247,101717040758917),(248,1121523316177535000),(249,32156693779074956911474270014088737384130859532313),(250,1035946123473518759),(251,1035923583082487942),(252,1035927981531652230),(255,31133049917338539434254358),(256,136904700592152),(258,4685936918815998140441),(262,2693503884329522348057),(263,8032705750616561405194426137460765),(272,623960167806749842703387107369),(274,2150158271677774314972788484948017),(275,38085074311363111413989420),(277,138550814466100),(279,139103322169540),(281,71939609054679745840750600),(283,1616836251590639624),(284,102266259734690),(291,75264155698217995314937880),(292,105016045478050),(294,140753461969069),(295,23689863218),(298,77380587570812985120686261),(299,9194422297),(300,130302598029444),(303,29058588725),(306,1612464595372122159),(308,140203236565158),(309,8523427206229073788952),(310,77078282337941328869294242),(311,59485508650031222213458178638443257922),(313,572025878663061566),(314,72241213829253783685759111),(315,123709756670112),(316,1148557008100360354),(317,1071983720075501775),(321,940931148534558578333876600898),(325,435607954788804544791999896000321412022276),(326,96725430024628251178475545),(338,72241361407722620527378567),(339,563008784071827497),(344,69823509768493360097591431),(345,5050891988826315061443438536482840),(351,108211478923908318638039113),(352,2576175538225075449395465035399212),(356,102266460979345),(357,140752589643936),(359,1117010918779699332),(361,15237402456538739040278),(362,4605269959736819726199473570351369113693437996),(364,1950092727203307561),(365,16711999614),(374,569514685130579030131716055190),(384,76473265944715673285705885),(386,16711360564),(387,15975429841075831193626),(388,1459208065542299657),(389,9150611910414787878920),(391,16711606425),(392,68009715035036669172654216),(393,311992928758686608703602655273),(394,1153061707239088283),(395,1040452474631372953),(396,9408654724793481052317),(398,1139514621251829917),(399,176480005750876),(403,4685909891719534927897),(404,138551150149788),(405,886463599641378489965073776712),(406,125908712800453),(413,38387896273771052065546287),(414,1031427681043259561),(416,1148522920622260386),(417,118211393142937),(422,76774980719648480066453646),(424,127008023109785),(429,80273342496835),(432,188022797295683),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(442,77078245336349749439611014),(443,99143871148959455724503044),(446,936861435924906117),(451,8707854109071897665669),(452,8523251547150365147271),(453,8032705751221024314995693410861085),(458,1335320),(461,93393320049403090404974596),(462,1144014372185038888),(463,1148544912465666193),(471,999917328870793351),(472,69823804979455532377374855),(473,1035945575865450695),(474,571996610354788228586070671494),(475,1035941177416278150),(476,1035945575462789254),(477,1035945575865442438),(479,63140865323839464507713281792051175428),(480,1153045214095057056),(481,54709501719786256522002456),(482,99143871148963304418385990),(484,138555176222816),(485,127008962633926),(486,936832844864520327),(488,77682302390743850795761800),(497,15053020595190753755202),(499,923326993851793540),(501,932334193106534532),(503,1148556458747240655),(504,986377388634980484),(505,65894242622850078675615876),(508,307041169708493862060008423452),(509,114860939934234693262360653),(512,1387164214124494853),(514,13209409044479287631951),(515,1076480171736342663),(517,8744738593318865789014),(518,1153060606586691772),(519,1387164214124494889),(523,138554371768461),(524,9335043405928150999180),(526,616563962926345413727766741016),(529,13209454080476299665487),(530,1013430876330262673),(533,8043744301370278731862),(536,119997989111268247358480454),(540,76167012671722392438349865),(541,8818584112558756855958),(550,1148548762098712766),(551,262472305868950137102397882384),(553,8043721778971679006760),(555,8486470657789723353222),(557,1153045213423935648),(559,572025878663061559),(566,8486515704233505439944),(567,16644251676),(570,10920936384940078211079),(575,1135044007576961048),(577,5152356036371479475233340233539625),(578,122060556394658),(581,1204276),(582,139103120875677),(583,360328107061878792),(585,15237433991083321770006),(586,38388006895679899986894865),(587,64987510873690425371467801),(594,20937876489859058136833828505528745992),(599,983027764680769056539849072665),(600,4612122919274463797284),(611,262472305979671133941301526556),(614,1153060607929049303),(621,9371981930072179581093),(622,9445746397714998100125),(626,77380661434337277001351325),(636,21103746043025966528323443807335579714),(637,9150584977888808198276),(650,1148554259388358860),(657,14352044305545041469484),(666,153933305798663),(668,1441221703438245905),(669,77380403053827703516528797),(671,16980385952),(675,15436906723),(677,13134644785966536564809),(679,4685909891718528278553),(681,515045625780947561594479673489),(685,9335083947121561804964),(691,1148536114761842854),(693,13208364209364596613161),(694,255046176679795866753950859272),(695,5172633488774476053746941877870742),(700,1071983720074371111),(701,69823915677937122929844358),(705,7932924209391486197857),(706,38388006954235494054682697),(707,76170591758966841065111705),(708,53332622934064),(709,454892702778392617),(713,1639370194458083372),(714,2576128490155799620174094440710188),(719,9445872507300859060397),(727,115465919361883271307444302),(728,1648386740299874350),(736,16778936483),(737,591805162583386717836973244550),(738,1144045712428351662),(755,5152286701149666038394332898271368),(758,140202833838225),(760,4685936917166730846270),(768,140754199961753),(776,69825297104955),(777,124830114095222515898785879),(783,1711537191580958773),(784,1144052860663316666),(786,973058653721318497156032217154),(789,16711491737),(792,423386198627786759),(794,3579091732100234420249),(805,16980181064),(806,16711139452),(807,1157563659545428159),(817,140204712927415),(819,1148554809278128309),(826,6652877960071084024494451570294788),(827,3407920),(829,140203706269883),(830,1787965337157812228),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(836,9371909852130196578344),(837,28253036552),(838,1769972931565568044),(839,34088417640484),(840,7342659925882862485639),(841,3547445),(842,100065826226204),(843,14093884489946423287870),(844,328791912607940633),(846,3318029),(847,3318031),(848,3481873),(849,2695441),(851,17614096554156082120619024945135108102),(852,1585335794821365789),(853,10293760624173689438274),(856,235303877705781),(858,3514649),(859,3547417),(860,3318043),(861,2629917),(862,414360306131902490),(863,140204712960188),(864,3547421),(865,15385147558008279416877),(866,77380403053827704187617437),(867,3252519),(868,140212620182001502745039476981979731525657),(871,572025878663102551),(872,311992929939422362203222278210),(873,436900846270357512),(874,3547433),(876,14352044320389790793794),(877,1783483730447679532),(878,14499618272979467206722),(879,1819512527466643500),(880,1842030525603495980),(881,32038674262801896899411984),(884,137454121574547),(888,89464237222577360865640473),(889,436896997912944662),(892,3579091728801498013704),(893,314474552969070140199497277476),(894,3547447),(895,1148541614937571529),(896,14942340130748496445506),(897,1860056471401062422),(903,3547457),(904,3252549),(906,1040453574143393927),(907,3285317),(908,886396201694690895436865437737),(910,3318087),(911,3318109),(914,3449161),(915,3481929),(916,38388006882169101574660118),(918,968389382095954055),(919,80273342496875),(920,21475172369),(921,756685010740740136),(922,1026900988382969956),(923,900800198816596040),(924,12987985061900783788040),(925,21475876919),(926,16711590041),(928,3449175),(930,1544804499565822014),(932,1992356458997280194564),(934,1134987379439861884),(935,279253416688271382),(936,1143994578694602878),(937,963850593599782998),(941,140754199961781),(942,819735405523927094),(944,8486484173537817460935),(945,123709488234653),(946,3449189),(947,3481957),(950,17114554525),(952,3449191),(953,3481959),(956,32947139744644019507281964),(960,129757741654180),(961,1035908187637710950),(963,684627416702812184),(964,1491011),(965,1008886589873487968),(966,572025878663118877),(967,125909249663177),(968,1040432681274671254),(969,140754468692168),(971,15101255863),(974,31133566412661803815411720),(977,3137845),(978,1148544913740849359),(984,548888),(986,8449599688191069552808),(997,1121500773102297223),(998,127007955943587),(1000,3579091736498683846664),(1002,140204712976574),(1003,762603103169222970812621963268),(1010,4686035998007800291353),(1014,15053034108739421585474),(1015,125908041670792),(1019,7563957791726800871560),(1020,136354073264332),(1026,127008023109798),(1033,53332622835774),(1034,9298280511169976664088),(1035,1117003217700716560),(1037,4685936921012873895977),(1038,24741763383304),(1039,140204713124047),(1040,9150490364358582894632),(1043,269902968640626434001976442908),(1044,13134545706772720951337),(1046,140204444541154),(1048,1585320401322975249),(1049,572013781216305193),(1050,47832917008409),(1051,77075810226508334890238102),(1052,981897982156251301),(1054,900803498021822473),(1055,8412152194057900466201),(1056,1126026365982359730),(1061,92369245487144),(1068,4685936895723636596744),(1072,1071971074282225837),(1073,436899747497435206),(1074,140203236565127),(1075,1715930838569099332),(1076,7674624745370176069774),(1077,1585320401457242185),(1078,7708187255893969360900892949757981),(1080,140202833739933),(1081,126457260597391),(1082,1139541562978214096),(1083,11806853043867268268165),(1084,9445881507354093674656),(1085,3984960646211910934569),(1086,1013428127752880263),(1098,572004985123282969),(1100,1153045214564942031),(1102,423386197285609494),(1104,1153060608666992797),(1106,29140413972516),(1107,1720480069539602523),(1108,77380661366792630117408930),(1110,136349240836228),(1112,846777897163571333),(1114,3579082725450735714312),(1120,1148554806459539606),(1128,169328750534692),(1135,14093884496543895789647),(1141,12618144960200965808201),(1146,487301963791058876397327453678848872620036),(1151,1612356293946564646),(1153,262463237744567271133242507268),(1155,12130544221903226470881691335905116169),(1159,12618036868861838114889),(1160,12618036870511105556559),(1161,8449622215535994978509),(1162,38387896273771049448300582),(1163,127008962420909),(1164,1121500773102297238),(1165,1720444885033271358),(1166,99139185689483229163495449),(1167,3416421),(1168,3468379737509561810952),(1169,1148554258851373191),(1170,3383639),(1171,2810185),(1172,3383607),(1173,2287643984011888607240),(1174,3416445),(1175,1715924790651093072),(1176,1589839396126687324),(1177,1010196854899879905402200621122),(1178,4612235513113774637133),(1179,1040453574143000708),(1180,131401304367238),(1181,130857387319462),(1182,64684910434350852431183897),(1183,51682885181459),(1184,2951807851951399550984),(1185,210015244632123),(1186,572025878461775927),(1187,1540282755446104086),(1188,1040456322922389654),(1189,2089209),(1190,12618144956902430924870),(1191,17114521753),(1192,3383679),(1193,1013428127551529110),(1194,20670210101),(1195,539799287857172058024212349070),(1196,16711590057),(1197,1612349146651205702),(1198,3416349),(1199,2892061),(1200,563017030408970281),(1201,140753461944496),(1202,140204712886460),(1203,4685909894469454905366),(1204,17614238560735380225243086713983975468),(1205,210562987049040),(1206,9445881510652762488994),(1207,17114833145),(1208,3121461),(1209,140202162667670),(1210,17114521750),(1212,10920801280799883444249),(1213,1148519072331514006),(1214,936844940499099784),(1215,1148519072331612310),(1216,3579091739247999860806),(1217,14130701413051953504329),(1218,3514721),(1219,2892097),(1220,136349979033732),(1221,3726521555206640369705),(1222,1035951624051941576),(1224,15101255833),(1225,1819630179841818665),(1226,15237474527328594370598),(1228,123709152665801),(1229,9445881522749269713084),(1230,1153045214564835488),(1231,122060220735623),(1232,140202162593927),(1233,1720444884831944759),(1235,1715931938080702534),(1236,103915929854108),(1237,16711950520),(1238,15238595941778422685775),(1239,1860020734655873062),(1240,16980385945),(1241,92369244815400),(1242,169882936098924),(1243,3514653),(1245,262470492037476332793191841836),(1246,3800421132487480254486),(1247,109413554995334),(1248,7933005284632488460420),(1249,3579082725450735730696),(1250,14647012062339038109700),(1251,15385147562958699012137),(1252,112713432350856),(1253,860288146155643045),(1254,3416373),(1255,68916667739741308687400985),(1256,30240126738454),(1257,118211594494087),(1258,1720444883154198590),(1259,4686035998005518434333),(1260,3383655),(1261,13208364209366676987945),(1262,1139534415682732237),(1263,4685909891718998056982),(1264,140202833739929),(1265,16711606441),(1266,139103322087625),(1268,1279091020159754252),(1269,76776087835072066945089722),(1271,2547774),(1272,11807073769181906911287),(1273,25568911410),(1274,4612235510911798231069),(1275,1148536114828992690),(1277,3121509),(1278,169882936098908),(1279,563017029805056036),(1280,1711437685778554909),(1281,196271215165548),(1283,1040455223410835663),(1284,14899929238),(1285,1157563659545469103),(1286,3579091732649990471688),(1289,1121498015665127448),(1291,3375166),(1292,314468810091802611547632033836),(1293,69822679760934),(1294,12618036865012607426579),(1295,69827377725502),(1296,2629929),(1297,67103315912816914985099409),(1298,14647106643980540108804),(1299,628941247698974383220416757902),(1300,125909249630372),(1301,2072825),(1302,1017933926738911410),(1303,12618960106785448968245),(1304,112713432334472),(1305,13758963848),(1306,4612235508163019161636),(1307,37783433305389451108974621),(1308,123709756727494),(1309,125908041670854),(1310,3726683693039764258852),(1311,14430027926),(1312,9408978992213727133853),(1313,1139514621721690274),(1314,3449129),(1315,1153060607593316540),(1317,1153061709118447806),(1318,7261734054629727131314445433454662),(1320,563017030140936284),(1321,563017030140919888),(1322,169328482099236),(1323,1603349094557589540),(1324,12618144956902162448454),(1325,139102919516317),(1326,1396149973036736550),(1327,7674750865952830988453),(1328,936859236566245521),(1329,2951807853050911178760),(1330,3514711),(1332,140752589529248),(1334,8818399452329718177942),(1335,175926021578769),(1336,208915733127260),(1337,563009333559525456),(1338,1153061707440578750),(1339,34088551882774),(1340,53332622934078),(1341,563017030140674077),(1342,4161183794),(1343,9445804942310728138925),(1344,64987511261045078201778308),(1345,13208364209366677250121),(1347,1148555905367113890),(1348,68727664902206),(1349,69827377856560),(1350,69822679785510),(1351,60150848751903525773131908),(1352,2576140869556192473976843096408108),(1353,3514697),(1354,3579091739247060000793),(1355,153941761531912),(1356,1153061709118447799),(1357,1071983720276615343),(1358,9408839379524223475862),(1360,115457101795687044351639596),(1361,14020966762257616683119),(1362,138555176239228),(1363,229254952820777),(1364,123709756727446),(1365,16980582625),(1366,846777897297813668),(1367,1002769214664167623753611198530),(1368,125908511482057),(1369,1026940575633997924),(1370,1878069771338817604),(1371,14610298737421724516418),(1372,12101424440460393652249),(1373,141303955308668),(1374,8032705751221024315005589015511069),(1377,2531609),(1378,4259615217133407014786686390476987362814967852),(1379,22079021064),(1380,69825297047590),(1381,1153045214095073440),(1382,1121499673590669476),(1383,279245718563242001),(1384,154487894016080),(1385,436899746758729736),(1386,69825297104949),(1387,1771072099553237975057),(1388,557130448407167381872800047239),(1389,3481897),(1390,7674566190327542120583),(1391,1013423726082072711),(1392,1040449725516685447),(1393,20670013493),(1394,140203706245310),(1395,1062975421309206734),(1396,3449113),(1397,2629913),(1398,1139536614907412644),(1400,122414069741461539647537158),(1402,8781474434586324025489),(1403,125909249327237),(1404,140754199715892),(1405,26389956968456),(1406,1261048030589820950),(1407,69827377725495),(1408,1148555359906676919),(1409,1031448572972138664),(1410,34088551882790),(1411,139104060448956),(1412,229256563753013),(1413,194072191664181),(1414,123709756727431),(1415,127008760733831),(1416,1148554809680838753),(1417,29140413784072),(1418,1013430327111630998),(1419,62870636617056572025143429),(1420,67102135271651103778979985),(1421,515043811359164434478686937128),(1422,138551150108828),(1423,986396082614501511),(1424,1040445876621869191),(1425,8301827554674377588872),(1426,571997517196726894896272965764),(1429,130857387729094),(1430,1720444885033402430),(1431,9445881505702812680354),(1432,1130533264211607716),(1433,307041169708493860410606764060),(1434,9445881505701738938530),(1435,139104932864184),(1436,122060220711062),(1437,1585336894333083677),(1438,1396149973036507155),(1439,37783433282871452972195881),(1440,69827176415294),(1441,139103322169477),(1442,9445872497403442348194),(1443,4160954376),(1444,7674750846158937096327),(1445,13208332681418425950249),(1446,139104865722574),(1447,2302014),(1448,136349240819719),(1449,175942530408493),(1450,136354408882380),(1451,1139547059596632247),(1454,62871559003799854209179781),(1455,40135395975193),(1457,628928550730809070446285496345),(1458,25503432811),(1459,127008962617545),(1460,63473212927221098099327446318045315116),(1462,208915598639163),(1463,74961075566961964667256977),(1464,1072113504749881067125931802632),(1465,136353871487108),(1466,1720550988039798831),(1467,1878069770264682532),(1468,208915598696540),(1470,262470492148165809933201719312),(1471,127008492937417),(1472,1153060607593193645),(1473,140204712845519),(1474,1153061709319749815),(1475,3726634145196720463891),(1476,14899929111),(1477,20771337599841348607198328976205774877),(1478,571997288541790233),(1479,1711436584656273453),(1482,13208332681420103868489),(1483,153934379556869),(1484,1396220891536703526),(1485,1148544913673683120),(1486,1603340847884836932),(1487,29319661214948087363190792),(1488,1139537711398125655),(1489,968378385771675814),(1490,210015244607582),(1492,1612345298225651719),(1493,2621631),(1494,1585335794821341257),(1496,1711436586065633325),(1497,21475876923),(1498,1585335794821341201),(1499,108312969494662),(1500,127008962699471),(1501,628943060570866151695617171481),(1502,140204377366732),(1504,1148555359436914878),(1505,1153061707439792191),(1506,127008023060630),(1508,140203236311206),(1509,14094897809208564785231),(1510,4095636594410358423596),(1511,1387226345188802613),(1512,140204712624301),(1514,127008023109777),(1515,855784546460033047),(1516,8043748802220925706402),(1517,269902968788186869195566759980),(1518,139103724937380),(1519,136354073288905),(1520,1819512527466668073),(1522,140204712566957),(1523,981902380337037398),(1525,1153060608197230779),(1527,279249567927812104),(1528,34087612129297),(1529,1148554809681100897),(1531,1585335794821480477),(1532,1148555359436914863),(1533,563017030140936221),(1534,55011880739633654970171446),(1536,9445881514501657575622),(1537,139654687866976),(1538,1153061707238965410),(1539,122408425186410819356295234),(1540,119688342092277903713206338),(1541,3137598),(1542,7010555477762455486575),(1543,572025878662856733),(1545,8523413684433464918150),(1546,572025878662799389),(1548,563009331210412054),(1549,4612122901679794528278),(1550,68726725247024),(1551,118211594543305),(1553,1040445876621942919),(1554,9335183030162929844424),(1555,110514207334535),(1557,118211594215559),(1558,15089828501747556081668),(1559,1144032512986611838),(1560,1720444885033402462),(1561,17114833101),(1563,936844940499099788),(1564,1148557008100040866),(1565,90713266266120),(1566,16980582584),(1568,6493974569610130817159),(1569,1396172513025081391),(1571,1765480330611507246),(1572,7674638256168252850309),(1573,21475205137),(1575,208915598770235),(1576,1747456585514975276),(1577,1585320401457192977),(1578,1035950524204638342),(1579,47832447229977),(1580,1153060609606852828),(1581,31133418946813199999639560),(1582,9297915671219567656989),(1583,3209981195944441618440),(1584,999917328870596761),(1585,4686035998008270110749),(1587,7785431311701242953865),(1588,8486470663288422318214),(1590,101165338599559),(1591,4612122919274464075798),(1592,62870636653085369849487496),(1593,125909249466541),(1594,1121527164602957921),(1595,129757876101284),(1596,129757876101316),(1597,815243900524462120),(1598,99517077700648),(1599,12618036868861838041110),(1600,4686022487209388245054),(1601,1121527164602982497),(1603,33249260510085932839911446),(1604,1544791303614152742),(1606,125909249663172),(1607,14765711556),(1608,125908847050953),(1610,118210789040263),(1611,1603340847884836900),(1612,3579091739248268337174),(1613,563003285842878486),(1614,1153045214564786336),(1615,3800421130838347137049),(1616,1126026915805282482),(1617,14765670533),(1618,140202431144086),(1619,69521425950599287018160262),(1620,140754602934447),(1621,1153045214564942025),(1622,1013431976714698897),(1623,936859236700397701),(1624,1387164214258737193),(1625,125908847091913),(1626,138550613057660),(1627,1148544913740783817),(1628,1153061709118496990),(1629,1603336997177827369),(1630,8449626707038980866180),(1631,936862535437025415),(1632,1153061708313141438),(1633,1040449724913057928),(1634,140754602811582),(1635,1139548160517439645),(1637,122060220588185),(1638,23958298660),(1639,118211594543254),(1641,1878056574447427625),(1642,34088551858198),(1643,828762948898177174),(1644,108208269694890482143649862),(1646,1031446924644434117),(1647,2040033),(1648,121504558719031),(1649,1720444884832075831),(1650,17114800353),(1651,14899929286),(1652,122060220809351),(1653,14899929223),(1655,8523413693780588937384),(1656,7932928714643804045465),(1657,15503908999),(1658,139103590695076),(1659,1035941177416278183),(1660,140203236532443),(1661,14698602646),(1662,169328347848749),(1663,109413420802182),(1664,1139541011276013700),(1665,1616862088905768998),(1666,16710893635),(1667,8449559153044570308740),(1668,14093884498192760496183),(1669,20669980725),(1670,139102650998985),(1671,113812943962248),(1672,1040442027995627655),(1673,123709488177287),(1675,9445804952206936891567),(1676,123709488226505),(1677,140754468610253),(1678,14765744324),(1679,123708548612232),(1680,855785096552194183),(1681,1860038328989663302),(1682,4685968444013859700798),(1683,153937466810393),(1684,238050106335257),(1685,2576128491667288936085707345477676),(1686,1148518522240155798),(1687,936859236566245509),(1688,140204712960220),(1689,1148519072331612326),(1690,4161200181),(1691,16980336836),(1692,8523276341),(1694,9335083949870005256360),(1695,193520556818509),(1696,15090697708023262289945),(1697,9408654726442077364369),(1698,8818579612809165349060),(1699,9445881505702342918306),(1702,1135030266232430748),(1704,13134536697924534214661),(1705,1144037465621446861),(1706,8781663611061588770958),(1707,31133566520765789206003734),(1708,69827377741886),(1709,4160954390),(1713,2924897),(1714,153934379556881),(1715,8412679160296561352741),(1716,138550612819992),(1717,9298059812248247607377),(1718,119996218165282677155110930),(1719,130855843766437),(1721,262474421489161483201370275844),(1722,1819630178432114729),(1723,436899746288967697),(1724,124833028351988749761298454),(1725,122060220588179),(1727,119687567288493311217205314),(1728,77078245444448234050519202),(1731,124259512541331),(1732,1035949974515990728),(1734,1819524075560099884),(1735,616566079173800146065191190732),(1736,124825391327875845084078121),(1737,1711436584052203597),(1738,1013431975908999325),(1739,7932928714642595979400),(1740,136354543149262),(1742,124826276812127629019258942),(1743,446468079699696563647250176208109058965570),(1745,391847256133115929),(1746,4685968444013389733913),(1747,999908529421893767),(1748,8296352310013454361379438493581316),(1750,140203236532407),(1751,169331569106985),(1752,169331569106989),(1753,1040457422635385037),(1754,1022421581300023446),(1755,14698602649),(1756,169328347815977),(1757,208915598663771),(1758,10920963408737201324040),(1759,140203236565190),(1760,139103590449316),(1761,855785096552431751),(1762,1819512527802261548),(1764,1135026966690889852),(1765,1035947774888738918),(1766,9482702940106900578485),(1767,981897982156013608),(1768,1013423728363749521),(1769,140200551743650),(1770,999917328870719671),(1771,9408979012007419617442),(1772,1603338098971279396),(1773,14647043593583743614985),(1775,105015642783906),(1776,1387164214124494893),(1777,1117002668414541833),(1780,549700692219197857197966205078),(1781,136351724003460),(1783,428359293447726618612752400430),(1784,136349710737540),(1785,127008761045158),(1786,136354543165644),(1787,1139548160047980764),(1788,9408879935014238273736),(1789,31133418946813199999688726),(1790,172884213794315999365151217887529065201710),(1791,1855538575371026473),(1792,125907840344228),(1793,8486466154740724072582),(1794,22542404493329),(1795,29319919527919614859599897),(1796,968375087236694163),(1797,1117016417277452492),(1798,13134568224772871036973),(1799,3813571725788089097428966604677465285943738412),(1800,1148541614467727495),(1801,15348154995619142377510),(1802,69827176546359),(1803,15369781381),(1804,1117024113858846924),(1806,8523220015354763034774),(1807,963883583378350223),(1808,127007486189734),(1809,9445881507351677558934),(1810,125909182669001),(1811,1265581320789745743),(1812,279245719435616264),(1814,29139474259976),(1816,9445872497402972487837),(1817,140754602909886),(1818,1153061706232332450),(1820,563005484932898857),(1821,153936527040529),(1822,1153061709319962807),(1823,1148548761762848891),(1824,127001042673703),(1825,7748194942240954539450896461873196),(1826,38387195238940657974698025),(1827,67102135271651103980306574),(1828,1121496923267866760),(1831,3579091732649990234137),(1832,2150158270771006118239079124811820),(1833,1387137825644060713),(1834,9150274191577006022788),(1835,1445725305884565583),(1836,9408979010358152020125),(1837,7674764365205163180177),(1838,3800421130838347161625),(1839,1148557008704413871),(1840,77379554490089513927573649),(1841,124809201172684),(1842,3800421132487614603289),(1843,454892702174224392),(1844,16980377696),(1845,810733705035440260),(1846,454903698095939609),(1847,2072739),(1848,16979787800),(1849,1261144244769595417),(1852,3726571094802541387801),(1853,391842307055493139),(1855,93091199274969922682601478),(1856,1819630179841818668),(1858,1540300898059345987),(1860,8191286718314249896081),(1862,127008962584740),(1863,31133566489232894025179177),(1865,1585320400316342301),(1866,175930383654953),(1867,175925551816745),(1868,13209454080476500992079),(1870,21475205161),(1871,68916298890444174362026125),(1874,15369576611),(1875,99135717629532080812924953),(1877,114362699776135),(1878,1040435979809603719),(1880,12618036868861837647879),(1882,628943061603883831368224251945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f224dcb0f1641 0x2440a685130ca6 0x25441bd8d091072 0xadc12986e718f2) (w 0xd9c0d081c3021a 0x304c49c8e8d0746 0x1cf401a829f0936 0x18416682b30bfa)) (q (w 0x151406583950336 0x34ba086c2011906 0x43400385c30706 0x18416685451906) (w 0x43606582010336 0x214c159c49505b5 0xe0e10080610336 0x43442982b30f7d))) (q (q (w 0x8040cd8061083a 0xace2898bf2821b 0x11642318ab30906 0x157c42983830f7e) (w 0x188c100819b00c2 0x17f21c1c10d0196 0xe0c1008c830b96 0x1cf4065410d821a)) (q (w 0x20b421c80908707 0xd431180610abe 0x213c46585450706 0x2f9a086c19b021a) (w 0x16cc4b185dd085a 0x9fc3328bf30566 0x157c110898b0122 0x213c08682010c46)))) (q (q (q (w 0xace030829f0336 0xcbc19b8b110121 0xc121c1c20100c2 0xace06583830566) (w 0x41a20eca570c4d 0x2a3411087ad0e1e 0x188c16687891a12 0x804030855f05b6)) (q (w 0xc141c182b3021a 0x188c21c40cb8196 0xb344a48cee820f 0xf0c048410d80c2) (w 0xe0c100873d1296 0xf0e1c183528567 0x37841fa826705a9 0x27346e7891b0c8e))) (q (q (w 0x1c1c4028db712a2 0x72c42b87cf0e0a 0x182454682210786 0xd414f894b0122) (w 0xb343c4855f0566 0x32c31180610336 0x171c57342678706 0x151464185fd1b6e)) (q (w 0x8840e58853100a 0x157c39e8035151a 0x80431180610336 0xace13383830196) (w 0x8e41558a2d04d5 0x2ee401a8c730b6e 0x1f7c11085451906 0xe542af82b30f9e))))) (q (q (q (q (w 0x80431180610336 0xb6c13383830196 0x3284161863c8197 0x88630b84cf08f2) (w 0x32c133ca2b0fd1 0x5841a888ca84d7 0x66c2da8c8311de 0xace13582010196)) (q (w 0x58446584df062d 0xe540cd88ef1566 0xb0e159826b0196 0x11dc31984130b0d) (w 0x147c123832d15ce 0x17f42a283950402 0x91e16182b304d6 0x1c009873d1649))) (q (q (w 0x1841668247076a 0x1514159826b0336 0x34f46e442478586 0x17f404b843516ce) (w 0x8040cd85451906 0x28ac47742b38196 0x91c39e82b30587 0xb0a123c26b0196)) (q (w 0x1cf458142b38196 0xacc2a2826b0336 0x14e41e687c48587 0x172c01787ad0e1e) (w 0x235442e81f10d2e 0x32c2fe873d1456 0x9ac4a58091066e 0xed41008c830b52)))) (q (q (q (w 0xfb415985450586 0x184166819b048e 0x155c2bd8c78805f 0x11f42fe83b10b8e) (w 0xacc2a28c83005e 0x66c03082cd048e 0xe0c347402f8402 0xd40d58061053e)) (q (w 0x66c42e802f196a 0xbe1358a2b0196 0x32e05b834b02f1 0xf6204bc0971655) (w 0x363a0bcc3ab161e 0xfca0cdc45d0b96 0x24e41a641f1801a 0x4ac1668085031a))) (q (q (w 0x1d4a100c02f00c2 0x16dc100874d0fca 0x184166812918ea 0x4a6048802f0256) (w 0x13840948aff0791 0x14740cd83dd03e2 0xe8c51586650122 0x11ec24081791826)) (q (w 0xb342fa847908ee 0x12dc2fe895900c2 0x1d4c19380428253 0x3a44df80438f16) (w 0x10c1b34179871a 0x2bfc16d4043871a 0xeac0bc419b8792 0x3d40178061074e)))))) (q (q (q (q (q (w 0x184267819a82f3 0xcdc4b3419b896e 0xbc08184b705b6 0xa9466141f180c2) (w 0x30ac02384a90aee 0x213c399810d16fe 0x25640178097038a 0x4a40f880f50bfa)) (q (w 0xd466f80e902f2 0x4a62288012812f 0x63421d41f18812 0x12471080128403) (w 0x7c41e983db06f2 0x3a404b878b0336 0x337c01a80f502f2 0x24419b8bf0812f))) (q (q (w 0xbc03087bd0cca 0xd941d58851184e 0x3a42fe8d1d01ea 0xac20bcc9591056) (w 0x802028c04700a2 0x101c07980131846 0x15dc2fa848706f2 0x4ac03082cd0aea)) (q (w 0x1460bc8051005e 0x1241ed89c90251 0x1e2a028c17900a2 0xeac074805101ea) (w 0x180c0f780e90f16 0x14603082cd12b2 0x4bc356816905b5 0x71401780610206)))) (q (q (q (w 0x197c62e4129805e 0x5a43af80910a56 0x18469386ad0d6e 0x11dc4e94179805e) (w 0x4a43f88179109e 0x10fc16380f31d1a 0x4a630185fd12b2 0x1844278da505b5)) (q (w 0x194c0bd4179805e 0x7146d280910ca2 0x2564017806102f2 0x4342bb818d0b52) (w 0x11c022804901e6 0x4a451d8c2307b6 0x17f44ac802f0256 0xdac609404580a2))) (q (q (w 0x7bc074804500a3 0x18416689590c06 0xe9c1d58042808b 0x25c07481ef008a) (w 0x184166860319be 0x11601a8959005e 0x12242e3819f0389 0x38c2fe87cd0ae6)) (q (w 0x1e2c399836b06ce 0x3a407a8959005e 0x25c07a8050812f 0x3a44ac8061059a) (w 0x8cc2d48e1480a3 0x24404bc609066e 0x1c40b083c90cca 0x18442888b91192))))) (q (q (q (q (w 0x38e2fe8959005e 0x1ab457e87e51189 0x58416d810302d2 0xbc4ac8061139e) (w 0x1f943328090821b 0x5842fe810d10ba 0x2564030802f139e 0xbe0288cf301c6)) (q (w 0x15143018dcd0bf9 0x4360178b2b01c7 0xbc2a280e30ae5 0x337c028810d00aa) (w 0x2ba017c045006a 0x11606b80d10496 0x1ab2028c9cf1191 0x3cc01a40af8e06))) (q (q (w 0x13ac25d8c9881c7 0x4a63878baa821b 0x19c09a8ac30801 0x5e62748a0882d3) (w 0x18419b8d35005d 0x39e2017c94b0122 0x1e8420e4061853e 0xadc37686930ece)) (q (w 0x268c3d18d0a8123 0x67e4b88d0a8337 0x337c46e41c58c4e 0x7c617b803483df) (w 0x3802100c33714ed 0x8ce22e837b14be 0x57a123c3310a45 0x31220afc617099e)))) (q (q (q (w 0xc34310424b8592 0xa966d383ba84d7 0x323a158c1b11479 0x349c3e742b3865a) (w 0x22c401a42c39366 0xb6e28d8e8885ab 0xa0a17bc3a10685 0x11844ee430d9b76)) (q (w 0x16ec68b8656862f 0xd0e28c8c04864f 0x323c5d8838510a5 0x29c432284b70582) (w 0x215442487a10f5a 0x2b541998609005e 0x211c0928a0909d2 0x1884420434b9a72))) (q (q (w 0x7d467b82311c02 0xae40d0829d05d2 0xcbc1a58693057a 0x28fc50484e915aa) (w 0xbc69c8847024a 0x252c42f83e907ca 0xe720fac47710ba 0x130c640832f1232)) (q (w 0x3cc63e87f10246 0xbc1f28d8909d2 0xd44a5885f0c12 0x3d44e98c7a8697) (w 0x7d401a834b08ee 0x7403941f590ba 0x4bc09a80db0076 0x1adc36089e902ae))))))) (q (q (q (q (q (q (w 0x3e4460868880e7 0x349c0978bf7108e 0x1c243868ae9130a 0x13bc5fb434b909e) (w 0x1adc05f89bb0ebe 0x40c19882c3021a 0xcbc13087cb108e 0x130c1a5835306b2)) (q (w 0x3cc63e87cf0fe2 0x213c42b88491366 0xfd442e82c3806a 0x12e4431434d83ea) (w 0xe0e277886a86a3 0x3f46bf801d0cf9 0x4d45fb89e90202 0x1abc3ab89b7025e))) (q (q (w 0x762618b090d62 0x18c3d984531635 0x21246ed867d109a 0x29c0bf8adc873b) (w 0x14a421f80c30f66 0x212413f839d1afe 0xe41f483f510ae 0xefa1d0c05901fa)) (q (w 0x12e42f5801f1222 0x24b458482b9057a 0x1c143838925139a 0x33f415086da8757) (w 0xe743af86930572 0xd6413f82610742 0xbc42a83ab06a6 0xfd400e87f107d2)))) (q (q (q (w 0x3f401c884910ae 0xa841308e0e873b 0x12e41a983590bd6 0x249438682b916a6) (w 0x1ab435a89cd1612 0xe7409a43a18d5e 0x39c39983a1025e 0x212400e87f101e2)) (q (w 0xfd4017885510ae 0x13bc11f80ac873b 0x27a40ab826109d6 0x26dc1a9835917ee) (w 0x2c2435887070eae 0x3ac3f840ad8986 0xfd442b8849015a 0xd34427839d0f9e))) (q (q (w 0x56a0fac1f510ba 0x1d5c4db852b07fa 0x130c0568b090d62 0x21244d980eb0fe2) (w 0x373a056c85d10ae 0x45c11fcccf0a22 0x213c23b884b19d2 0x2822056c1f5015a)) (q (w 0xd211fc477047e 0x49463e88470402 0x48e11f80f90246 0x27d4197876f19b1) (w 0x1fc414f8cd51612 0xe340788847006a 0x3e409284b718fa 0x12146758ce7026e))))) (q (q (q (q (w 0x215440885191412 0x7d4091885f005e 0x1994719412390ba 0xd41a58353065e) (w 0x1e8209bc76d0fe2 0x21b47498bb500e6 0xf7c039c7070eae 0x130c09b801d1612)) (q (w 0x2124250876d0fe2 0x1ca09bc84f10ae 0x130c00e8b0907c2 0x5f40ae817a803b) (w 0xd246d1884680e7 0x1ccc05e8073065e 0x743f880f101ce 0x146c20d88571092))) (q (q (w 0x544332831482bb 0xd2c1a9832f02fa 0x31f407487f1017a 0x146c0ae803501e6) (w 0x2f642781371b9e 0x56c29583fd0585 0x215c42484c3003a 0x1d7c357895d109e)) (q (w 0x12fc584401d8d6e 0x1fc2074c6af0742 0xb0c07983df003a 0x215c42480e9006a) (w 0x76427802f10aa 0xb0c48c84bf01a9 0x2d4a06ac609006a 0x1bea079c241136a)))) (q (q (q (w 0xb043408397003e 0xd640798d8d1376 0xce425c84bf0756 0x35413986cf0666) (w 0x211c42f86890c12 0x40c08080fd017a 0x74097813501f2 0x215442b8849109e)) (q (w 0x2b43e78123005e 0x4d200ec1f510ba 0x394415c401f8742 0xd4c1ac826116a6) (w 0x182c25c8a50815b 0x163c2248a72817b 0x3ce3328cc481ab 0x48e1a982d30e09))) (q (q (w 0x4de53d85e514f9 0x57635789cd1cfd 0xd20fac3491c65 0xbe401a41b5836a) (w 0x9ce1778034847f 0xd207bc2b501ed 0x3d401a42c3858a 0xb16163803481eb)) (q (w 0xd2163c2eb0069 0xaac01a42a98552 0xbae18d80348557 0xd20ddc1bb0069) (w 0xad418141bf837e 0xbe615a82fc85df 0x70a17ec2b505fd 0xad40e341c3856a)))))) (q (q (q (q (q (w 0x72615a81c8838f 0xd217fc2b50651 0xc8401a43038646 0xc6e5568034862b) (w 0xd2190cacd0069 0x290c01a43238eb6 0xd2e5f280348653 0x341a1a6c7cb0069)) (q (w 0x350c01a439d856a 0xeae5c080348743 0x26a21d8c9bf0069 0x30e401a43b5856a) (w 0xc6618c8034877f 0xd219ec33d0069 0xad401e43c39bae 0xf7e15a8ba0807b))) (q (q (w 0xd212ac2550069 0xad465e43e1968a 0xfce15a858287d3 0xd2203c2b51cd5) (w 0x199c01a41c18382 0x107615a8b1e8827 0xd2087c2b5021d 0xad43da443999ae)) (q (w 0x10ee6b48034856b 0xd2224c9170069 0x14401a42218442 0x14623180d8806b) (w 0x46e090811b0ea5 0x48630e82ab0bf5 0x114e261892f1401 0x12ba23ec0f11311)))) (q (q (q (w 0x1c14384892515d2 0x1c0455b89930903 0x120e26084bb09e2 0x1b6c02e893f0cf9) (w 0x3a7474a8b970666 0x120c72b8e2706a6 0x34fc5b4448389e2 0x389c4a8875f1676)) (q (w 0x3a5474e86ad0d6e 0x3a643ea88f6892b 0x1cc41a98b7d065e 0x34c44768161077a) (w 0x12ec0fd88ab11fa 0x14942948d3f096e 0x1d7c4858bf71212 0x1ab435b849513b2))) (q (q (w 0x22ac47e84811ada 0x178c5fd4481927e 0x2734496861e892b 0xcbc3348a4a8937) (w 0x181c24d870706a6 0x130c47086091216 0xae434987a10c5e 0x11dc4cc44a78bca)) (q (w 0x12d66518406895f 0x4a28eccdf1159 0x148e1d48953162a 0x3744a98aa9002d) (w 0x3d428e40dd895e 0x328c07b452d9a26 0x37623b80dd0a5a 0x121c1b281170a45))))) (q (q (q (q (w 0x4ac07680e5072a 0x1d8a08bc4af08ee 0x37608b80dd08ca 0x37466f8d191b31) (w 0x45e144885881bb 0x1372257c4bd09f1 0x17a45a544dd8302 0x383227cc9d905a2)) (q (w 0x143c32a45238482 0x12e45ed452d8c36 0x18a431388df097e 0x340411745318c12) (w 0x14e606e8b071686 0x35ba2b8c1a31b79 0x1cc43dd84691a8a 0x70c15e89cd0e0e))) (q (q (w 0x15a22bac84f0342 0x28ec15e838d03fa 0x1e842e783590d26 0x2c2431787070ede) (w 0x15042c6863311aa 0xbc4668a290aba 0x15d20fec4b706fe 0x213c01781fd0066)) (q (w 0x15d61bf82b50bfa 0x18cc46a831f13e1 0x17f42c68487096e 0x2204514855d0bea) (w 0xdfc3018273058a 0x17d40fe8486863f 0x7f61bf85fd1452 0x213c34989e3179d)))) (q (q (q (w 0x235431781fd0f42 0x163424384b70c66 0x28a42ae85f50bfa 0x102421541fd86fe) (w 0x380c1ee83d9083a 0x180c017862b0426 0x10760fe837f0aea 0xf741ec840b0aa9)) (q (w 0x347424382130bea 0x180c0fe841d056a 0xd20fec31f06fe 0x7c418287db0ce2) (w 0x2d2201ac6030bfa 0x16a43a985d9082e 0x11a40bf832b16ba 0x237c13f87bb0e3a))) (q (q (w 0x39c1ac87311326 0x1ff4383876f0f4e 0x235430489d7154e 0x233c4a5866b11ae) (w 0x23346b38543077a 0x213c33888c9005e 0x17f40fe88cb006a 0x1d5c5d981f2806b)) (q (w 0x2a9c45b87070e46 0x220418787db006a 0x225c46781ab1036 0x235c427802f119a) (w 0x235433888c91296 0x14c201ac5fd0cd6 0x1c143838951125a 0x189c201859283e7)))))))) (q (q (q (q (q (q (q (w 0x301c0d942b58c52 0x1c944c281ea863f 0x1df415a879b0f3e 0x3a544c98bb30dc2) (w 0x1c434c81a303e6 0x15d445b41eb8c12 0x220418787db03d6 0x232401a88cb1066)) (q (w 0x19ac33888d711aa 0x233444b88cf1296 0x234c42785fd005e 0x233401788d2806b) (w 0x80c010882883e7 0x179468188fe8043 0x339446b42b5922a 0x26ac11f829f1436))) (q (q (w 0x2334300888103a6 0x2452195c84f005e 0xcaa205c1d3066e 0x234c31588d30ce2) (w 0x105e31588d28657 0x234a20ec94b11ad 0xcc438c442b9456 0x1b9c49489d914ba)) (q (w 0x74c43d8cb10b22 0xd620b80348a63 0xd4c74a8e9d0b29 0xd418288d2882f) (w 0x3a9463387ee806b 0x3b41ce457581ca 0x1024273457786fe 0x11e43158bde8af7)))) (q (q (q (w 0x2c222bac5770aea 0x15d407745778986 0xf4c03e83668aeb 0x24c1f4458387ba) (w 0x3a941b3836b07b2 0x3b41bf80ef01ca 0x180c09d82a487d3 0x4c25684a91a22)) (q (w 0x3b42c184510812 0x15d46488ea501ca 0xdfc03e83d90752 0x165619781368b27) (w 0x242440488e102fa 0x133c029804f0b26 0x4c1ec84a9095a 0x3ac07783e900fa))) (q (q (w 0x11442328c910812 0x3942ba80ed0b06 0x2b9a03ecea506fe 0xfa62738e630b2e) (w 0x242440484f10f19 0x173c32a85fd1216 0x317c44645758b92 0x82c30182e50fce)) (q (w 0x15d43c081a10426 0x234a105c05900fa 0x2bfc44141fd83fa 0x252c4f188e50aeb) (w 0x7f410588e111c6 0x101c070849d08ca 0x12ac01580f7012a 0x11441f484a9099e))))) (q (q (q (q (w 0xf4c204846508d2 0x12dc03e837f07b2 0x343469b83e881c3 0x5d20fecab106fe) (w 0x3342ee420b8a66 0x8440e140cd8a7a 0x714092888c893b 0x14b4484890b0c12)) (q (w 0x16342e485cf0bfa 0x6441ee855d1412 0x7161bf802b0066 0x1f40e284070931) (w 0x6844eb41c588ee 0x146400d44999c02 0x12a42738e010932 0x70a24cc0dd03fa))) (q (q (w 0x252c30184db0466 0x126447042339c02 0xb411989091012 0x139c2bd8e0107ba) (w 0xe9c0fe81c50952 0xb6070837f01ba 0x7161f28b670775 0x17643d0858d0c5d)) (q (w 0x70c15e82110d26 0xf3c01584351ade 0x12dc1bf8e030776 0x24240d0802d01c2) (w 0x12ac67f8ca083fb 0xe8c6cc83e908f2 0xb407081c503fa 0x35bc24e85d8838b)))) (q (q (q (w 0x2f7c01984351c06 0x34dc2cb8b4d007a 0x1f4070837f038a 0x242a019c02d11a6) (w 0x9fc2e88a8b1152 0x177406680950b1a 0xd9c20380df0416 0xac21b8d4d086a)) (q (w 0x31541dd8909079e 0x3a346e0855d1c06 0x1f41bf8ea50066 0x1752019c02d01c2) (w 0x337c6a685970cd6 0x380c1dd83cf086a 0x3840168033005e 0xb603e810f06fe))) (q (q (w 0x17d423d8e1701ed 0x1f41bf802d090e 0x1fc6878012805b 0x11e41ce83690f1e) (w 0x121c07880e70bea 0xce016837f1d4a 0x37e0098451197d 0x25410986051159)) (q (w 0x28a42aa84690b9e 0xd9c1b583d907a6 0x37c03e8ea501ce 0xb401984e109a2) (w 0xac0c840e186fe 0xb401984d101c2 0xce071802d86fe 0xf4c243846507d1)))))) (q (q (q (q (q (w 0xd9c1f383eb06d2 0xdfc016848b1d4a 0x117475540e18066 0x3d41bf80e101be) (w 0x63415240df805a 0x38941f6803300fa 0x15147558469095a 0x3a9407a83f119d2)) (q (w 0xb424384a90916 0xce06f847906fe 0x180c2e782c50ab9 0x2b446b240e18bfa) (w 0x1f9c47087c3031b 0x38401983d91042 0x121c25b8e2500fa 0x3aac234843f08f2))) (q (q (w 0x3a9407a80df07e2 0xce1bf802d0916 0x1f0c42d818d0fcd 0xb142e7860511c2) (w 0xcc51485550376 0x12dc755843f08d2 0x389423c83f1090e 0xb424580f501be)) (q (w 0xb603e837f1d4a 0x1572019c0530d21 0x1132029c59b037e 0x8941ac40df8a36) (w 0x6365748d4081c3 0x12e430584eb14a1 0x12e430586288323 0x55401182bc838b)))) (q (q (q (w 0x29d2011c95d139a 0x337c42d41558cd2 0x2144515801c83fb 0x250a00ec85b03fa) (w 0x7f65ed8779084e 0xc32105c02f1319 0x30c1ac4211883e 0x89634d809c8187)) (q (w 0x234a119c50b1cc1 0x372a152c8c318fe 0x1fe2186c7f9005e 0x10bc13d436789fa) (w 0xdfe0f88b3684f7 0xdfc41d83c31215 0xe761a9833709ae 0x349a1d1c37f0fcd))) (q (q (w 0xe8c1ce870915d2 0xe741bf88d2873b 0x40c4de437f81de 0xf7c47b89b10fce) (w 0x234a1cecaab0a3e 0xdfe1bf839d1556 0x291c31d840d1849 0xbe4161439d89ae)) (q (w 0x234c3368b37073a 0xdfc1de82cd02c2 0xb0c0b0832a8587 0x176a161c37f077a) (w 0x23c0b0432b8b3a 0x1a044c94161811a 0x1dc456437f972e 0x131a1cec01d0106))))) (q (q (q (q (w 0x2ec42d58e4309e2 0x390a1d1c6091506 0x113c21843a783fa 0xa8418343bb956e) (w 0xcf619e801c860f 0x18e21e1c06f1c51 0x165c33585570bde 0xf660328e2c879f)) (q (w 0x1adc36a847506fd 0x27141c543e98e1e 0x4d40978e9300ce 0x3a221c5c6b5130a) (w 0x87c00e43ed8306 0x6ee0dd801c843f 0x1d3a206c0b31159 0x11643fc441f839a))) (q (q (w 0xe846388318885f 0x1ec00e431992fa 0x221403e887e80f7 0xc36489830c80fb) (w 0x721d0c4c30c5d 0x133c009421b8436 0x57c5ec443189be 0x57e1d484771a1a)) (q (w 0xd6419982850dc1 0x2b721d4ce9506a6 0x2c646908df5014e 0x20ec05988691bbe) (w 0xa5c12d447588d6 0x126630a899a88f3 0x12761b28cdf1075 0x252c0f88d390ea1)))) (q (q (q (w 0x12a64f1875d0c06 0x12ae41481ab1999 0xdb4254801d107e 0x1e0c39a849d0f16) (w 0xe541b2883b005e 0xe541b244ad86ca 0x2e1c1f4876a898f 0x206409881ab1052)) (q (w 0x252c3c18751040a 0xd6c397883b005e 0x131c39a836506da 0x139e256849d0f16) (w 0x20ec28dc94b1085 0x8143ae453386ca 0x12b424e878b13c6 0x1e0c273801d098e))) (q (q (w 0x14cc1b2883b005e 0x1cbc0f5851a895b 0x152424e878b06b6 0x1d340178783072a) (w 0x1cdc5db836b19ea 0x7425683651d4a 0x19944f544a98952 0x8d423b85fd0b82)) (q (w 0x9cc40c4235805e 0x12a43a8822b040a 0xe5424e878b0cca 0x8d43a9802f0f06) (w 0xdac5db8cf51d4a 0x7224ec365095a 0x7c43ae8c9f03a6 0xe4c1ca822b0646))))))) (q (q (q (q (q (q (w 0x2edc67a82350ea6 0x1cdc017878306d6 0x127425683651d4a 0x1d3211ac8ad0952) (w 0x28ac3fc43659cde 0xd941f383f107d6 0x49408d43658e9a 0xfae0178d888237)) (q (w 0x36ca24ec66910f1 0x61c21244a987ca 0x8ce0c38232884b 0x1de2125c00b0495) (w 0x61c56c44ad8afa 0xcee2d6833a898f 0x277a273c57d17b5 0x13bc3e8451b866e))) (q (q (w 0x14f63048b748a67 0x2f6a066c46b0199 0xbec00e457b8482 0x722c1c60505f7) (w 0xa5400e42938526 0x6de0db801c852b 0x720dac1b50039 0xa6400e42f385e6)) (q (w 0xa3e147801c8533 0x72046c08d0039 0x21c00e40938126 0x20e041801c810f) (w 0x7203bc0770039 0xbc400e407f80fe 0xb1e163801c85e3 0x720f0c1e10039)))) (q (q (q (w 0x79400e41e383c6 0x7a60f4801c83cb 0x720dcc1b90039 0x22c00e41bd837a) (w 0x826104801c8117 0x72109c2130039 0x7c400e41e783ce 0x85e10b801c83e3)) (q (w 0x7210ac2150039 0x86400e421d843a 0x7de0fd81f6803b 0x71a0e1c1fb0385) (w 0x7ec14d41c783f6 0x2560fd80948433 0xbe214dc1fb05dd 0x7ec17e42ef83f6))) (q (q (w 0xbe62be8ac483f7 0x156217ec5191671 0xbcc171457d8376 0xa743ae811b1bbe) (w 0x1e8434982b714aa 0x19943a886090c4e 0x12242be85fd06ca 0x6842aa82530b1a)) (q (w 0x8d41b588ad0ab2 0x70c16286028237 0x15542ac82530236 0x46e11a836b115a) (w 0x15542ac82530385 0xade17d860284a7 0x180a162c9ab0b0d 0x26aa104c8ad0412))))) (q (q (q (q (w 0x188c11a858705f6 0xfc41f3836906ca 0x161e09588ad072a 0x1d7412985310e69) (w 0x8d41b282f5047e 0x22b4017878306d6 0x188c11a82c50b0e 0xfc41f3836906ca)) (q (w 0xb1609588ad072a 0x2bfc0ce8a810eb9 0x252c3a88365143e 0x11dc11a8c8f096e) (w 0x3a021cac8ad033b 0x252c3a843e79896 0xbcc3ae85318fca 0x14743c582c50f0e))) (q (q (w 0x180c1ca875306ca 0x1abc02e837e8a3b 0x252c55387510e0e 0x94c39a81ab1cf6) (w 0x8d4397835b0a3a 0x1e1c1ca875306d6 0x98473f4253858a 0x94c456435b86a6)) (q (w 0x25462a80cc84a7 0x7c41ee8d4507a6 0xb1411a89ab08ca 0x256338802f04a6) (w 0xb143c3853106c9 0x39940f88604819b 0x1e2c33880950e6e 0x94c1628787019a)))) (q (q (q (w 0x256244802f0f06 0x94c04a83230eb9 0xc840fb8208819b 0x188413582e10462) (w 0xda41f885fb0c9e 0x9cc06686650456 0xdac04a875d0552 0x22b401783650c46)) (q (w 0x7c4301409584a6 0x82628e88ac819b 0x8d408d81990ab1 0x46e04a875306d6) (w 0x82441f8cdf0f15 0x25416287870236 0x2c8a04ac253115a 0x27e04f82990312))) (q (q (w 0x36208dc2f119e1 0x20e05082930106 0x1420c4c1e70129 0x27443f340518532) (w 0x23f401788f28333 0x8ae2d5895a8413 0x8d614a828f0471 0xd9a135c09307b5)) (q (w 0x1cb423e43218a06 0x1984272436588ee 0x4c006809486cf 0xe142ae400d802e) (w 0x2cc0fb40178b32 0x754012867486d3 0x291450e8979040e 0x3a9c03883930e82)))))) (q (q (q (q (q (w 0x31fc43f42078e4a 0xbb21b5c881110e 0xbb623b8a3f199e 0x293215dc2a30575) (w 0x23821cac5610ac6 0x46417643d39296 0x1e845bc8b4a85db 0xf76373869313b2)) (q (w 0x16a42f48b990cb9 0x24a44ec856b1696 0x9fc00e43f183a6 0x14764e08a3e89cb) (w 0x6f62a281bd15ed 0xede1f2810f076d 0x8d21f2c4db0385 0xbc408d821d055a))) (q (q (w 0xdee1bd8a308237 0x25226dc66b0b05 0x180a298ca8f192a 0x9440e4455985e6) (w 0x13c02a801d01a6 0x1c2348c270532 0x72623b8c6881a7 0x31a4025c04b147d)) (q (w 0x12a128c02f08ee 0x9c40fb404b808e 0xabc08f8e0905c6 0xb944e5821c84e3) (w 0x78411c456185ce 0xd0415682e70ad7 0xa5410f4587906e 0x25ec15781888b27)))) (q (q (q (w 0x20cc46d418992fe 0xc3c4414599805e 0x252c47280ef0b32 0x12b22ccc8e1056e) (w 0x178431345a58806 0x16d624580948b4f 0x86a03bc0771881 0x16b459645618ac2)) (q (w 0xc3eb45b78672 0x1706383837e8007 0x2cc2e1c0f10129 0x16440d7854c8b93) (w 0x2b9a0d7c5911406 0x2f742a28bb90442 0x102419342218b2e 0x167424c86370652))) (q (q (w 0x6d410f43278c2a 0x1260f180490472 0x226210fc1e51be5 0x8642ed44098a06) (w 0x351a10cc5c50b3e 0xdc0e141938326 0x166c14a85de806f 0x15360dd855c8933)) (q (w 0x167e2828e11194d 0x16cc5cd824d04d9 0x23e4732888e84db 0x196c21a859e8b9b) (w 0x10d6282847719ce 0x3da024c049042d 0x2b2c00645cf855e 0xda21e0c3c10596))))) (q (q (q (q (w 0x142c0064369816e 0x13fc00645d38596 0x116e22d8c9d0a12 0x6e62d181b90aad) (w 0x1ee03d808704a5 0x6d418d4253855e 0x79c093843889ff 0xc5427f4439858e)) (q (w 0x171c32e4315858e 0x14c2f783431ba6 0xd0e28c857d0a9a 0x3227fc2f11b2d) (w 0x142633481551c66 0x2522a6c0b90019 0x2e00a800b0022 0xbdc08a8ca50019))) (q (q (w 0x143c26981928023 0x2e0c1b38a41001a 0x92410a40158cc2 0x16643ee419385be) (w 0x1e94230800c85bf 0x141465c85ef04da 0x32136ccf90cd2 0x2e0c33083270a5a)) (q (w 0x29414980d8864f 0x17bc5fc40a582fe 0x8d453f4293843e 0x143433d896d1802) (w 0xd9e3348cf90b66 0x8a41a38a6d1b01 0x25ec2fc856e868f 0x134e4fb81250be6)))) (q (q (q (w 0x28b2090c1210471 0xd2444742ab8556 0xc9c2dd83288a0b 0x169c211450f8d7e) (w 0x252296c9bb095a 0x1b4483455780f2 0x166617882ec8adf 0x322d1c073021d)) (q (w 0x2e0c13c84cf899e 0x29c03b45a79866 0x16ee078800d012a 0x16ea2e3c1bb0039) (w 0x3c0a845bb82fe 0x87c54345d582fa 0x2c2d98bc1089a 0x11240f281208bb7))) (q (q (w 0x48600582690a8a 0x79611184e7189d 0x88e0f4893b0acd 0x25d406e81670869) (w 0x9b20b3c6690782 0x59e0b382698016 0x1541a384d303ed 0x37544fb897b0be6)) (q (w 0xb1202ac349024a 0x7a4173426d81da 0xb1617881190b32 0x1ea1a3c0931465) (w 0x46e0f4811b1c12 0x5fc3fb854d01ad 0x32269c299086b 0xa643fb843508b2))))))))) (q (q (q (q (q (q (q (q (w 0x21a428b8e468a9b 0x5fc09284590172 0x111420b45678016 0x103c256459989da) (w 0xab42b545dd9ca6 0xb8e17182e70476 0x15ae387869316a5 0x1642a6c17f0a99)) (q (w 0x38ec09a87b70bc3 0x273438680ac8bc7 0x1f0a2f9c6af0d6a 0x178671d81350bc2) (w 0x349208dc00b0235 0x17d627984410b56 0x1ddc3d68bcb0845 0x2ba429a45f98ebe))) (q (q (w 0x356c15187090216 0x6e2085ca7d06a6 0x165c31e83010bde 0x6e6005831d11da) (w 0x2f7c40b84d30f85 0x17d4355810a89a7 0x30cc28a410b83ba 0x275229ac00b04f2)) (q (w 0x1ce22fdc3371816 0x310c59e8de10ade 0x1a4c549898506ae 0x1dac3b4870f0dfa) (w 0x127a1abc29f173a 0x15be6f1894101f2 0x16f42ec84590ec2 0xa3c52d8b550ff2)))) (q (q (q (w 0xd5c47685970372 0xfe41fa83ff0806 0x23dc2fa85fb1666 0x22ac47e81530c46) (w 0x3ac3f388c308ee 0x12dc29a890b066e 0x13cc220881286af 0x15ba201c3371666)) (q (w 0x2d543fc8bd5075a 0xffc22288c314b6 0xd5c2fd840307ea 0x22ac47e81530c46) (w 0x12dc29a890b08ee 0xd5e07587e71186 0x8ae1c8822b0789 0x3634092823b1c39))) (q (q (w 0x7a400588fd06a6 0x2764392822b11ee 0x1d7c3aa87590e1e 0x1d2c38f85290e2e) (w 0x2ccc26484f30882 0x16ea115c8ab11fa 0xeb607382990ace 0x1f0c6f1844b0da5)) (q (w 0x100e1d683c59186 0x14d448584a109da 0x170a264c0eb0fce 0x39c5aa87f9075e) (w 0x2f321d7c47714b6 0xfd41d7426384c6 0xd5c44684c90456 0x242c0a986231186))))) (q (q (q (q (w 0x2232115c4b70a6a 0x242c1b283579a72 0x28ac25b822b0a6a 0x1cec1c5870c8457) (w 0x2541578ba2875f 0x2b542318387065e 0x5bc27f4387878a 0xb1669c888d058a)) (q (w 0x1ec16284fb06ad 0xe1a162c47701ca 0x13a45aa81e90b3a 0xebc4468d7b0392) (w 0xb143f3810f01ee 0x23f44618ca316e6 0x14d448584771156 0x57c16743579012))) (q (q (w 0xd5c6868ca316aa 0xa320afc00b08ee 0xa3638786b70d26 0x11dc0728ae10129) (w 0x8ac25b815e859f 0x342a38d8682bf 0x333c6868cb30457 0x101c08780f70392)) (q (w 0x28ac0af435788ee 0xe1e4a787e682bf 0x1db46858ac30bc1 0x202427dc88d0993) (w 0x242426183871186 0x21cc03944ff82be 0x14641a481251baa 0x202427f890b08ee)))) (q (q (q (w 0x57c48484c31216 0x11f6491847c89ff 0x13fc2d9822309f5 0x242c1c3847d1186) (w 0x57c48484c31012 0xe1e07587e68447 0xe1c27485110805 0x34e4197810a8807)) (q (w 0x100c24f887300e6 0xe1c69c888d024a 0x11dc455848911ee 0x378c36940739186) (w 0x16842ef843f08c6 0x170a085c4e916aa 0x387414a810b0e2a 0x22340f480e7024a))) (q (q (w 0x11dc03983871a72 0x39c04a40738016 0x3c469c888d0e5a 0x190433980730217) (w 0x12e425f851f0446 0x242423b84c31012 0x13941ac407382be 0x674383804b1856)) (q (w 0x224468580e7139a 0x252c179880d0036 0x12dc23b8ca30c06 0x2212025c4c300e6) (w 0xcb42f1803902ba 0x39c28b8511033a 0xce40ee87f510fe 0x13a42448ad51a72)))))) (q (q (q (q (q (w 0x57630182f30f12 0xbec0ae819b0fa5 0x328c30184e905e6 0x182423b8485191e) (w 0xb8c6c6415d8016 0x12a111c00b065e 0x130c03984b702ba 0x39c4e9819c82bb)) (q (w 0x13a40cd84770fea 0x11dc2428ca30ab2 0x574025800b0c12 0x12e03984b70986) (w 0xbcc0aecd39111d 0x12c0cec64d0c06 0x152025c15f00e6 0x1fe202ac00b0a32))) (q (q (w 0x2072039cbb90952 0x1ddc3d0852d0346 0x97c19a83310ebe 0x1cc47b81d3160a) (w 0x154446806111da 0xa6c03884770eda 0x15647e88ab0256 0xc7a030c0710d15)) (q (w 0xd644c98e95050a 0x18438487591766 0x22ac47e80551216 0x147202ac3871186) (w 0x1540788b7301ce 0x2b202ac00b1012 0x273438688e9113e 0x110435786b50356)))) (q (q (q (w 0x1c472781351c5a 0x6bc3d38e4280c3 0x22ec3048543154e 0x18444988bd118e) (w 0x146428b8511065a 0xbc2428c8f09d2 0x12fc25c80550016 0x18625b804b0986)) (q (w 0x307c056c5110019 0x11dc2428c8f06f2 0x18625b80610016 0x57e40180eb0fc1) (w 0xb8e3ef80eb1001 0xb8c17dc51719b9 0x323c1b6815f0956 0x184005802f090a))) (q (q (w 0x130c25f84b900aa 0x2cca02ac04b096e 0x15445588fd0c6a 0x1cc18540618096) (w 0x202452d88c300e2 0x12c02a890911ee 0xa7c3818dfe85c7 0x2f14476888d01f2)) (q (w 0x242c171802d06ca 0x12c25b84e90a6a 0x23dc40480551212 0xc2e005827885c7) (w 0xb8c00580f1126d 0xdfa171c80911ee 0x11e218fc70f0d6e 0xbec18e8301038e))))) (q (q (q (q (w 0x16742318419186e 0x2d540bf80f1014e 0x242425b84e9078a 0x2c025880900aa) (w 0x242425b8278814f 0x229a13cc00b00aa 0x1ab405985a312a2 0x39c09a8b73012a)) (q (w 0x182180c12b01e2 0xf141808e4f088a 0x9e448580711012 0x18602588c3014e) (w 0x2ccc1ff8ac71571 0x184276852109e6 0x1c405382791216 0x22ac47e804b1186))) (q (q (w 0xdb409c406180aa 0x23b444684870a86 0xb8c030802d06ca 0x11dc02584b71012) (w 0x6845ee88ec80c3 0x230c0388e2d1cce 0x29c25a8bc4814f 0x29e0a984770256)) (q (w 0x1c3448585f9082d 0x4d435a86b70a6a 0x22ac47e88c300e2 0x9e61b684aa8273) (w 0x4e401688ed090e 0x130425d80a711ee 0x12c25b847700c2 0x2232030c0551212)))) (q (q (q (w 0x242c17d8c611066 0x12ac47684770a6a 0xb3c47b890906da 0x12dc23b8ca3090e) (w 0x1843f380550096 0x15451588f880c3 0x1552053c061005e 0x31642f78cf5006e)) (q (w 0x121417d8c8e806f 0x328c1ab413991de 0x4e2171c02f08ee 0x323a09cc00b1456) (w 0x12c25b813904f2 0x12e053806100aa 0xde3358597006d 0x15666f82fb11b1))) (q (q (w 0x12ac030ccdf11b5 0x1214647836d00aa 0x66a02ac00b005e 0x239444180a78c12) (w 0x252c2748cdf05e6 0x15400584850c06 0x12dc51580558792 0x2bac39841398096)) (q (w 0x9c213ccd650337 0x8aa007c02f001e 0x7246678cb306f2 0x328c087840701ee) (w 0x43e0178477191e 0x14e433781630781 0x8ae3cb888c82c7 0x1fe2138c337142d))))))) (q (q (q (q (q (q (w 0x1d8c230845508da 0x12c47080dd0abe 0x328c49b43018272 0x12dc18088f70a0e) (w 0x4e402588e108ee 0xe1443e43018016 0xd960b3890a86af 0x127433484dd0019)) (q (w 0x34e411543ff8302 0x1334204800c8807 0x238218bc66f062e 0x12e09c804b0806) (w 0x242c23b84b512e9 0x4e418084b70096 0x101e4a7890a8603 0x12e09c83010096))) (q (q (w 0x237a09cc99f0129 0x1be2180c44112d6 0x102646187c31bc6 0xace27e85030565) (w 0x342a20cc00b0909 0x1344006446d93fa 0x112c569447989c2 0x121646187c31bc6)) (q (w 0x2bc41ac82411b89 0x3ec38386af094e 0x4dc2bb846d01fe 0x14642d389090332) (w 0x23f402583af1216 0x2c3f388091156 0x2e0c5a685348333 0x14947498a1888db)))) (q (q (q (w 0x1c343af8b5306a6 0x1abc35a86b7139a 0xa8c06d86bc893b 0x4d401d8067000a) (w 0x169a253c49d025e 0x1d7c484852509d2 0x12c35786b70aee 0x26dc35844b58016)) (q (w 0x36c2d381571212 0x12c24480050a32 0xec033800b1156 0x242c25a812f026a) (w 0x23f40258489094e 0x1f9c40481991156 0x2d3a002c8c311c2 0x1114295403b866e))) (q (q (w 0x27143868c09130a 0xcdc66a835314f2 0x242452d85e081b7 0x666025803b15fe) (w 0x1782253c4e30a69 0x12ee58486af0eda 0x1d7c29282110a55 0x1ad435b892d0e1a)) (q (w 0x12ec48442118d5e 0x12c0cc890b094e 0x296c1d641999186 0x13b42798968875b) (w 0x294c19c83330ad6 0x182450f87a114a2 0x12141d6890914e2 0x230c45588fd0096))))) (q (q (q (q (w 0xeb60cc888d11c2 0x13a421f80a51445 0x1d5c02c85250a56 0x8442428b09026a) (w 0x2424005804b1156 0x23841d6890b002a 0x140058199111a 0x25cc48540058fce)) (q (w 0x11dc4e88d3901f2 0x2424274878c802b 0x6660928b571412 0x1645048a330a29) (w 0x12d4097813501f2 0x5444681991216 0x11f4085890a802b 0x54404810b88ee))) (q (q (w 0x1647087e7000a 0x4d425a849d1215 0x23f402588c300e2 0x1f9c47080051156) (w 0x34e45ab888c802b 0x202400a846d1216 0x11f62218526875b 0x1ae404e80010289)) (q (w 0x1cc41ac8be10d3a 0x2db41d086290c16 0x26dc3d0815702b6 0xaf435887070d26) (w 0x6ac1d689090aee 0x202400a802d11da 0x1447088fd0096 0x39c39685c28003)))) (q (q (q (w 0x1664485401588ee 0x242429584a70882 0x1adc108870d0ebe 0x1c454a81350d6a) (w 0x22ac47e804b1186 0x1447087e70216 0x1c3c2cc40018002 0x294c52887a10882)) (q (w 0x32002c60914e2 0x2c11c409d99f6 0x55e0058a868217 0xd0211cc00b0639) (w 0x2c194431d8016 0xd060058b348653 0xec21d6c00b165d 0x2c1df43b18016))) (q (q (w 0x12160058dde877f 0x387224ec00b1bd1 0x2c71844a78016 0x12ee0058b18896b) (w 0xf82260c00b1481 0x2c18843e18016 0x13360058dd28623 0x351a124c00b0491)) (q (w 0x2c16444d18016 0x13960058e588593 0x38d218cc00b0631 0x2c29844ed8016) (w 0x64e005819289f7 0x12211ac00b0469 0x2c1a140498016 0x13f600585868687)))))) (q (q (q (q (q (w 0xd9a193c00b064d 0x2c28743678016 0xd9420180008017 0x141c18b40018002) (w 0x328c167431789ae 0x1ee072807a859f 0xd96485894f0001 0xb3a201c9910001)) (q (w 0x242a167c477169a 0x34e420344ff9a72 0x67c538450f8002 0xbec25588ec833f) (w 0x242c243836d058a 0x423b846d0862 0x60c4ab42c5800e 0x33ec19787c31746))) (q (q (w 0x230c2298c630896 0x28fc0278c2b1012 0x333c162890909d2 0x115c665811908ee) (w 0x23dc287888d0002 0x13e4708001080e 0x143c44682f10235 0xb3a08dc04f0002)) (q (w 0x13c6658a3f0866 0x4287888d0232 0x22ac0258004809f 0x238408d88c311fa) (w 0x100c1b2804f1212 0x4664048199009f 0xdec700808907c9 0x143c08c888c8113)))) (q (q (q (w 0xdf445641199216 0x2684008811d08ba 0x402780930a32 0x12c2008c8e10232) (w 0x23b427489090356 0x12c0168ccb08da 0x143c446804f0002 0x37447081190022)) (q (w 0x4ac1c34011809e 0x1662000c0010022 0x5e4292401195d6 0x2c24097875701f2) (w 0x3761088134809f 0x3464784e1076d 0x236c3cb88868233 0x5e626a800c8237))) (q (q (w 0xbba0ccc5030566 0x1e8453842b38f2e 0x1e1a162c33705b2 0x15643e942cf823a) (w 0x1dbc306871885b3 0xac61b982b086cb 0x1bbc50486b5152d 0x4d403380da86f7)) (q (w 0xa7c48689010076 0xdf6108804e8077 0xdf4447403b8076 0x21fa01dc7890076) (w 0xe1e46388c515fe 0xede47285750791 0x28ac17983870076 0x1f4a01dccdf0c06))))) (q (q (q (q (w 0x28ac1798815033e 0xee01d87eb0c06 0x228c47d800511f1 0x2a540088134833f) (w 0x269a008c44100e2 0xd7c1b18a510c86 0x143048a1f14e2 0x1c40088ad2800b)) (q (w 0x333c17d811886bf 0x4945048a3f19f6 0xbc23b860305de 0x5a406d41198076) (w 0x23bc4478901053e 0x36e3c4837d0f12 0x28ac66f82f3076d 0x28ac00041698c06))) (q (q (w 0x125c457801086fb 0x36c1f9819f000a 0x423b802f0096 0x4630489fe800b) (w 0x1445d88c50356 0x401d811906fa 0x39b447840058096 0xec08c8005118e)) (q (w 0xb8a002c04b0002 0x220a06dc16309ae 0x23620b1c2ef1356 0x32ec0e742e38f2e) (w 0x69c46882bb1aa2 0xb8c0d585430de2 0x1a4c3b2811b02c6 0x1e843cd81dd0daa)))) (q (q (q (w 0xdf41e48a71058a 0xbc025848900e2 0xacc4d5411b8002 0xec08c811b1172) (w 0x46e002804b0002 0x15600084d900a9 0x43c297837b0579 0xf0406d81ab00aa)) (q (w 0x239447880710ce2 0xec08c811b118e 0x16002804b0002 0x1fac1be80110fd1) (w 0x143ef803b0356 0x252c000804b0232 0x28ac0ce40058002 0x2c24357804e8023))) (q (q (w 0xba2008c1690022 0x1ba43278a0b03ee 0x28cc01580f70b9e 0x545048cfb001a) (w 0x17f45158125183e 0x1cb4017802d0a8e 0x5623b860305de 0x4002804b0022)) (q (w 0x156468587d28023 0x18a43d08693002a 0x1fac51587e90c12 0x4002804b0022) (w 0xbb2002c0011296 0x4617a8e4902de 0x10441da80d10431 0x346c09d84870c7e)))))))) (q (q (q (q (q (q (w 0x19ac61e84310b3a 0x243200ac0eb005e 0x2641e6402b82ba 0x1fd43db815b08c6) (w 0x342c1ee88fa8077 0x26dc398803b128a 0xac58486b10e0e 0x4c07580150022)) (q (w 0x333c274838d10e6 0x282451f81c904a2 0x45415b802f08ee 0x41c47c40119b6e) (w 0x464a780108027 0x5647c88331219 0x6ac4e383651469 0x22475a88f10b22))) (q (q (w 0x23ec17b8db7001a 0xbc14f8015058a 0x5615b80111456 0x340448daf1109) (w 0x1e8417b8db70d26 0x224444786090c52 0xbc15b830f002a 0x144a580111456)) (q (w 0x5ea000c04b0002 0x3652002c2dd06d2 0x13c4470818108ca 0x32b200ac4e90023) (w 0x3a4097402b9bea 0x35fc6ed801e8077 0x68c4ec88f48097 0x38b435685e90352)))) (q (q (q (w 0x13e0388e3b1626 0x325c6b6822513d1 0x1d9c35a89b700d6 0x1bb43778e2d07b2) (w 0x1560d58e7b057a 0x175c2ef8d1b1c31 0x255448740898f26 0x1abc35689cd124a)) (q (w 0x15ac6c68d9c81a3 0x376c55e875f0eaa 0x13c4068813515e2 0x3464de80fd0202) (w 0x242c06dc6611c79 0x23f445580d101ef 0x230c4de8103111a 0x34600088d30fce))) (q (q (w 0x4d43ab8ddb041d 0x34448480e90aee 0x23f445589bd01fa 0x1f9c00088c311a6) (w 0x84c6da8cf481a3 0x2ec13e82e704ea 0x37ac04a834503c2 0x39c2a480f10372)) (q (w 0x3a7c69b40bb89c6 0xe7421a80d90fee 0x1024364817f087e 0x22ac05d88ed0a86) (w 0x39c46988c30726 0xcfc0a340bb911a 0xa3c11a82390c32 0x814278888d0176))))) (q (q (q (q (w 0x2ef427240bb91a6 0x138c05d890b1866 0x3a409a40bb9212 0xf8c44e8c2d00ce) (w 0x13c43678301097e 0x132448540e98c12 0x230c1c9835101d2 0x22ac47e800111a6)) (q (w 0x23dc06888090fce 0x1642a68de2820f 0x23f4455803a821f 0x202400080bb11a6) (w 0x4563f388e101a2 0x1fe452985b91c7d 0x12c1fa84bf088a 0x234c47e88ab09d2))) (q (q (w 0x1f9c3b680011186 0x1532025c0d11012 0x3f40258409073a 0x41c44680e7022a) (w 0xd44074890b0eda 0x22ac06888090176 0xe4c3f388e111fa 0x230c00088d311ee)) (q (w 0x13ac3d082828177 0x2fdc1c186a9051a 0x2234383875703d2 0x22ac62b84c30aee) (w 0xf448487e71186 0x6ca083c00111a6 0x3e43aa84a70476 0x22340f4889d0c26)))) (q (q (q (w 0x13c46ac83390666 0x230c47e88ab0fca 0x234c01e89090fce 0x12fc10841158002) (w 0x29dc6e281330e02 0x23f4455888d0206 0x4663f3800111a6 0x7a41a4844d0ae5)) (q (w 0x19ec085823b0232 0x13a427584ef0526 0x4469803d1212 0x40c44e411b8b66) (w 0x4469813b911a 0x17bc1ba41478fce 0x2f242b9893b0066 0x46c0a381e90692))) (q (q (w 0x242c2d9876d021e 0x20243f38001022a 0x2ee47080bb020e 0x1d1a083c3f91529) (w 0x3f408388eb063e 0x13c43188921141a 0x41e03885330726 0x242c087c4c112c9)) (q (w 0x34440484e3020e 0xf447b8e65111a 0x234c47e88ab1212 0x23843f380011186) (w 0x148410840d18176 0x4560388afd14c6 0xe4c08a80fd0095 0x7ac4858e65111a)))))) (q (q (q (q (q (w 0x234c47088fd1cda 0x2ec3f380d10002 0x7a025c8ab1186 0xe4c0258a0d088a) (w 0x234c47e88ab11ee 0x230c05d80710002 0x12e47080d10fce 0x2bea06ec4c301b9)) (q (w 0x223408c8103050a 0x234c27784eb0fce 0x35bc57b41198002 0x2a6c073810b115a) (w 0x37e433d827b0232 0x13c448585b310ca 0x23b4025854509d2 0x37440488d31cda))) (q (q (w 0x230c05d807101a2 0x22ac3f3800111c2 0x37ac1c480948233 0x39c6ac832f01e2) (w 0x219407888ac8237 0x51c073811b1216 0x39b4476829b0232 0x34406e88090096)) (q (w 0x238446180bb00e2 0x8a025c8ab0fce 0xccc35c8681028a 0x2d4c4858d8d09ea) (w 0x22344e6870d0cc6 0x40407e86af0d6a 0x26f471d8b470206 0x23dc46188fd1156)))) (q (q (q (w 0x1f0c6f188d3007a 0x426b84e9007e 0x1b12011c7e70096 0x8c404848d09ba) (w 0x13a4025866f09ae 0x249451740239212 0x2ee35786ad139a 0x25f42e2832b1be9)) (q (w 0x11ac1198299007e 0x4d43e18059030e 0x223433180bb1c76 0x135c3f389bd0206) (w 0x23dc1c9804b0cde 0x44698909007a 0x4d201fc0231186 0x1f9c00088d30176))) (q (q (w 0x8c01f80710177 0x242401e88f70726 0x1f9c00088c311a6 0x14f45a98b8a8047) (w 0x24b427a84f714e2 0x1ad438686ad12a2 0xf635789cd15c6 0x16a424c8a8311d9)) (q (w 0x23dc284865b08c2 0xd9c33484d10692 0x1ab44ec803d1216 0x12c46188fd1156) (w 0x202462b888d09d2 0x8c3f3800111a6 0x1ac44db815a807f 0x13d427b8ab7098a))))) (q (q (w 0xd24054850881a3 0x344485866909a2 0xa646ed80d90132 0x3f402c818708d6) (w 0x38ec09781350f86 0x230c47e88ab007e 0x315c44684e90096 0x1f9c00088d31012)) (w 0x3f8046 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,762603103169222970812622069764),(2,4665503911648129457602633107906601),(5,1148557008570081332),(6,14631420108),(7,9187446923794593243177),(8,74961592075785581160554583),(9,76170812710008775860723753),(10,9150490370405225455703),(11,15369609380),(12,139103053660188),(13,17047003262),(14,792724804889280552),(15,20771337624602265345176693796805746696),(16,7221270710536817952140875106910213),(17,1117002668952223797),(19,15680038727219794739205),(20,515044718533180521813973803150),(21,9150598491436335333521),(22,1876169),(23,2040039),(25,896320791733747847),(26,14362550358),(27,76473745600619275146928169),(29,2535563674878206218888140948709398),(30,5699671573178940876309587909058589),(31,74960780216381603781713960),(32,1612345298024325127),(33,4685791280266009529418188837019673),(34,515044717463179285298995593348),(36,56221839806623085169639464),(37,1117015866313211957),(38,113260906021007),(39,2150190455700648902679054847778833),(40,7563885725885284810792),(41,125907236134964),(42,20771276772421694232978857711550832665),(43,7305658333200229924999),(46,1261055727171215367),(48,136904633532512),(57,1117019716550607063),(59,6493974569610130808872),(61,84121833873448),(62,819739251532431414),(63,110510113611816),(65,7674624745369370665000),(67,84121834528808),(68,9445872512800296337584),(69,110510113595432),(70,84122371432488),(72,4612172462716038299684),(73,110511187370024),(74,9798992004),(75,69820152118737342933704712),(78,118211326083222),(79,8301741978034516303912),(82,7674624743720103247912),(83,572025878461472821),(85,8117504253867792375965),(86,122609976590540),(87,1265581320588156950),(88,1216014784571498502),(90,71938096854073946101915783),(93,9150269659385042477064),(94,68725987065947),(95,154489773064237),(97,175927296401417),(101,9408839372927153684625),(102,16710533160),(104,65799361966890049331720370642537914380),(105,68916187962248216017543208),(106,4612140935322240917521),(109,140204713115831),(110,4612122903877072920584),(111,1148548762098589886),(112,6490633543660682701473053613244474),(113,1286196),(116,172884213733461341704850207277022378893337),(119,1253428),(121,140204444344510),(122,1089588),(123,139104865411198),(131,172884047579961868590255350782452834730009),(133,12483674284),(134,436899197472710678),(135,1148557007965839517),(136,14905446627756126642193),(138,2535541389538761922537201885978646),(139,4685936895723166638088),(142,14899929235),(144,9408879935013968576552),(145,391851654649405462),(148,3547327),(150,3959873558),(152,16711606324),(155,563003283896442909),(156,999917328266313860),(157,9150404767375004442649),(158,2150098843603716459575852614696964),(159,436899746289098769),(160,828762947488784520),(170,140202833731774),(171,140204578291884),(174,1135007170179334197),(175,126450682527768),(176,9335079406134445023319),(178,7674638251220450508936),(179,17114603735),(182,8228184702363708260488),(188,123709890969806),(196,9408668240538688847912),(198,15534000530144222322713),(199,71946615422695656987404639681611186180),(200,68725987041367),(201,472950223541218124266982146088),(202,139103322087600),(203,1139534965237014675),(204,1031448024693031127),(205,18857926673),(207,5152356030624469916346449436155945),(210,24741763153925),(211,1333121018059104264),(215,4612235513113841410093),(218,95118829191208),(219,95118829854760),(221,125905154768936),(222,127008962027560),(223,125905692565556),(224,127008962437172),(225,774709854475821097),(226,208915598680155),(227,1026911433608568873),(232,136901412487222),(237,3579091728799552012305),(239,732949363068065805943653335046),(240,100617059360808),(241,96218475716648),(242,940872212478506147679471943739),(243,100616522227752),(244,127005875298344),(245,172884213733461342611802763350782247247897),(246,169332105977901),(247,16710983776),(248,136901613223976),(249,14362132566),(250,140754602909879),(251,1035923583015108649),(252,1035927981531652230),(253,1116994424627699753),(254,519972560360672178024530102026839299309612),(255,31133049917338539434254358),(256,69822679785494),(258,4685936918815998140441),(259,8539149489011801589452036743962649),(260,876646),(261,1121520016971981000),(262,2693503884329522348057),(264,1265580221278158914),(266,6789194543930004275240),(267,828759099600830504),(269,828753601908244520),(270,828759099600601128),(271,127008761045032),(272,1139537714687434804),(273,1000311169082473475808432742440),(275,38085074311363111413989420),(277,136354543099958),(279,139103322169540),(282,12483698728),(283,1616836251590639624),(287,136901614051380),(291,1751958533391704108),(292,12819341489),(293,7674683292164526555269),(294,140753461969069),(295,23689863218),(296,1121514518138241161),(297,6752314559432829083688),(298,77380587570812985120686132),(299,9194422297),(300,130302598029444),(303,29058588725),(305,4095636594410358448172),(306,1612464595372122159),(307,136899399221272),(308,140203236532439),(309,936859236700463144),(310,10268852358),(311,59485508650031222213458178638443257922),(312,27649892407),(313,136901614297140),(315,123709756670112),(316,2751668241),(325,435607954788804544791999896000321412022276),(327,11879702568),(329,1148544913472086056),(330,11879686184),(332,11879456808),(333,1116994422614433833),(338,103372308125991632708026390),(339,563008784071827497),(340,12282388532),(341,1017933926738911284),(344,3726683695788543328261),(346,4685968447310246895654),(347,16711360552),(351,108211478923908318638039113),(352,2576175538225075449395465035399212),(353,9335079445721493610551),(355,101717106917416),(356,12483698833),(357,140752589643936),(359,8191322726218802954264),(361,15237402456538739040278),(362,846777896961876020),(364,1121479873723170840),(365,9408771827179080302737),(367,15033171992),(373,139100906020916),(375,833265996822650921),(376,101717107744808),(377,136901614297128),(380,519972560685230348484481522552444830597164),(381,125909048418501),(382,140202162569366),(383,138551149953077),(384,38387896242242555669504073),(385,139100905775156),(386,16711360564),(387,15975429841075831218202),(388,1459208065542299657),(389,140204712902876),(390,8449622215535994978406),(391,16711606425),(392,8301967162414870962312),(393,311992928758686608703602655273),(394,1139511322648936488),(395,16980386007),(396,77076695566629534834950196),(397,846777897297674292),(398,140200551833772),(400,1117016417613045964),(401,140754199961652),(403,1148557009174061108),(404,139100905914420),(406,125908712800453),(413,4686022490508392587311),(414,1031427681042202664),(416,1153061707238981804),(417,9408870920117192917032),(419,112713431982120),(421,140204712501300),(422,1121500773101920308),(424,563003285842878534),(427,8449622213886727463047),(429,792374716341918345858122129414),(431,314468810091789099099482300441),(432,188022797295683),(435,140203236532264),(437,846820508001935232743575568406),(443,99143871148959455724503044),(447,6491064357977840128385283715645446),(449,1585320400987480137),(453,8701468188776658315400228334968857),(458,7261734054629727131314445970366503),(461,93393320049403090404974596),(463,1148544912465666193),(464,1711436585126076445),(465,2341937568904152678801177276535324404637974842568505573404),(467,4259615216634682837613948536345555779667214380),(468,1842148177978671145),(469,1153060607593127988),(470,1153061707239112876),(471,314468810091703526857533267993),(472,13355761716),(473,1035945575865450695),(476,1035945575462789254),(477,446468079699694086255682271519898042122256),(479,140204712902708),(480,140752589611168),(481,328796860410282001),(482,9150485859656759230489),(484,138555176222816),(485,127008962633926),(486,936832844864520327),(487,1139547610291863716),(488,77682302390743850795761800),(489,17114595424),(492,238713322655129605),(494,93394131715169874986065961),(495,1139537705760907317),(496,1153060607593136180),(497,15053020595190753755202),(499,1819630179841818641),(500,8782597827191486326485959292690450),(501,1121518367436030152),(502,8191286718313780134033),(503,1148556458747240655),(504,1022615550695096432278163087401),(509,114860939934234693262360653),(511,9408852909568586104989),(512,1387164214124494853),(514,13209409044479287631951),(517,4686022494356817502249),(518,1116972981668667524),(519,1387164214124494889),(521,1148554809278128180),(523,792320012448531250890679009321),(524,14899970263),(526,136903559987286),(527,2287643989510923296790),(529,13209454080476299665487),(530,123709823770769),(533,16980295766),(535,1117012568382734481),(540,968374534258720808),(541,138546787024920),(548,127008962355252),(551,262472305868950137102397882384),(557,1153061707440529568),(559,572025878663061559),(567,16644251676),(570,5030594710340632617528804766785671),(572,14832746653),(574,12986944728738600443921),(575,1135044007576961048),(576,982999348172499781774869766169),(577,2576128492271973256361501207535641),(578,12819292332),(581,1204276),(583,360328107061878792),(585,15237433991083321770006),(586,563003286044172317),(587,64987510873690425371467801),(589,229256563884085),(590,67102135280663800793243798),(594,20937876489859058136833828505528745992),(595,1040432130780610710),(596,127008962724045),(598,4021840609816753848364),(599,1416267479735343670697610428981491993435193373),(600,4612122919274463797284),(602,1153060607593136285),(605,8191178622027387027601),(608,1148557005885464733),(611,68009087940328049276493959),(614,17114325164),(615,139103053660364),(616,1153061707239055532),(617,9150566955790159380496),(621,139104932274216),(622,1153045214564819101),(626,1148557008100360349),(627,32946918338680239438708780),(630,140754602811564),(636,1022632168001088806074351689766),(637,7932928714643803881604),(638,9408668240540165390376),(639,139654620176437),(642,1148556456263385142),(644,140202833707198),(653,572010484828921878),(657,1603336999258169389),(665,436896997912944648),(669,77380403053827703516528797),(670,1720550988039823407),(671,16980385952),(677,13134644785966536564809),(679,4685909891718528278553),(681,515045625780947561594479673489),(683,905303799182205060),(684,16711606312),(685,9335083947121561804964),(688,6789226069126456344616),(693,29058572333),(694,255046176679795866753950859272),(696,10920963413135516311560),(700,1071983720074371111),(701,269902968788186869195566759985),(702,1031448572635545640),(705,140754199715880),(706,38388006954235494054682697),(708,53332622934064),(709,454892702778392617),(713,828757450198941736),(714,860256254814494749),(719,77077507516134644034158792),(722,4021840619162602684460),(727,115465919361883271307444302),(728,1648386740299874350),(730,8993669172),(731,1720444885033345071),(736,8438175679928400489084219839102982),(739,8449401510561984184360),(740,86321461862543),(742,623991299749632836744430034969),(745,1153045214631919776),(746,549711270910478342657527627911),(749,9408879931164336685096),(750,762604010232545085105524555817),(755,5152286701149666038394332898271368),(758,140202833838225),(760,4685936917166730846270),(761,84930949943038178465693749),(764,1945624864925425743),(768,140754199961753),(776,69825297104955),(786,973058653721318497156032217154),(792,423386198627786759),(805,16980181064),(806,16711139452),(817,140204712927415),(827,3407920),(829,140203706269883),(830,1787965337157812228),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(838,1769972931565568044),(839,34088417640484),(841,3547445),(842,100065826226204),(847,3318031),(848,3481873),(849,2695441),(851,17614096554156082120619024945135108102),(852,1585335794821365789),(856,235303877705781),(858,3514649),(859,3547417),(861,2629917),(863,140204712960188),(865,15385147558008279416877),(867,3252519),(871,572025878663102551),(872,311992929939422362203222278210),(873,436900846270357512),(876,14352044320389790793794),(877,1783483730447679532),(878,14499618272979467206722),(879,1819512527466643500),(880,1842030525603495980),(881,32038674262801896899411984),(889,436896997912944662),(893,314474552969070140199497277476),(894,3547447),(895,1148541614937571529),(896,14942340130748496445506),(903,3547457),(904,3252549),(906,1040453574143393927),(915,3481929),(916,38388006882169101574660118),(920,21475172369),(924,12987985061900783788040),(925,21475876919),(930,1544804499565822014),(932,1992356458997280194564),(946,3449189),(950,17114554525),(952,3449191),(953,3481959),(964,1491011),(966,572025878663118877),(968,1040432681274671254),(971,15101255863),(974,31133566412661803815411720),(984,548888),(1010,4686035998007800291353),(1014,15053034108739421585474),(1020,136354073264332),(1039,140204713124047),(1043,269902968640626434001976442908),(1048,1585320401322975249),(1049,572013781216305193),(1050,47832917008409),(1054,900803498021822473),(1055,8412152194057900466201),(1072,1071971074282225837),(1074,140203236565127),(1075,1715930838569099332),(1078,7708187255893969360900892949757981),(1080,140202833739933),(1081,126457260597391),(1082,1139541562978214096),(1083,11806853043867268268165),(1098,572004985123282969),(1102,423386197285609494),(1104,1153060608666992797),(1106,29140413972516),(1110,136349240836228),(1114,3579082725450735714312),(1128,169328750534692),(1135,14093884496543895789647),(1141,12618144960200965808201),(1153,262463237744567271133242507268),(1159,12618036868861838114889),(1165,1720444885033271358),(1166,99139185689483229163495449),(1167,3416421),(1168,3468379737509561810952),(1169,1148554258851373191),(1170,3383639),(1171,2810185),(1172,3383607),(1173,2287643984011888607240),(1174,3416445),(1176,1589839396126687324),(1177,1010196854899879905402200621122),(1178,4612235513113774637133),(1182,64684910434350852431183897),(1183,51682885181459),(1187,1540282755446104086),(1189,2089209),(1190,12618144956902430924870),(1192,3383679),(1194,20670210101),(1197,1612349146651205702),(1199,2892061),(1200,563017030408970281),(1202,140204712886460),(1204,17614238560735380225243086713983975468),(1207,17114833145),(1210,17114521750),(1212,10920801280799883444249),(1214,936844940499099784),(1215,1148519072331612310),(1216,3579091739247999860806),(1217,14130701413051953504329),(1218,3514721),(1219,2892097),(1225,1819630179841818665),(1226,15237474527328594370598),(1230,1153045214564835488),(1232,140202162593927),(1238,15238595941778422685775),(1239,1860020734655873062),(1243,3514653),(1245,262470492037476332793191841836),(1249,3579082725450735730696),(1251,15385147562958699012137),(1254,3416373),(1258,1720444883154198590),(1259,4686035998005518434333),(1260,3383655),(1261,13208364209366676987945),(1264,140202833739929),(1266,139103322087625),(1268,1279091020159754252),(1271,2547774),(1273,25568911410),(1277,3121509),(1283,1040455223410835663),(1284,14899929238),(1289,1121498015665127448),(1291,3375166),(1294,12618036865012607426579),(1295,69827377725502),(1296,2629929),(1298,14647106643980540108804),(1299,628941247698974383220416757902),(1301,2072825),(1305,13758963848),(1306,4612235508163019161636),(1307,37783433305389451108974621),(1308,123709756727494),(1311,14430027926),(1314,3449129),(1321,563017030140919888),(1324,12618144956902162448454),(1328,936859236566245521),(1329,2951807853050911178760),(1330,3514711),(1332,140752589529248),(1335,175926021578769),(1336,208915733127260),(1337,563009333559525456),(1339,34088551882774),(1340,53332622934078),(1341,563017030140674077),(1348,68727664902206),(1349,69827377856560),(1352,2576140869556192473976843096408108),(1356,1153061709118447799),(1358,9408839379524223475862),(1360,115457101795687044351639596),(1361,14020966762257616683119),(1362,138555176239228),(1363,229254952820777),(1364,123709756727446),(1365,16980582625),(1367,1002769214664167623753611198530),(1370,1878069771338817604),(1371,14610298737421724516418),(1372,12101424440460393652249),(1373,141303955308668),(1374,8032705751221024315005589015511069),(1380,69825297047590),(1383,279245718563242001),(1386,69825297104949),(1387,1771072099553237975057),(1389,3481897),(1391,1013423726082072711),(1393,20670013493),(1394,140203706245310),(1396,3449113),(1398,1139536614907412644),(1400,122414069741461539647537158),(1402,8781474434586324025489),(1404,140754199715892),(1405,26389956968456),(1406,1261048030589820950),(1407,69827377725495),(1408,1148555359906676919),(1410,34088551882790),(1412,229256563753013),(1413,194072191664181),(1414,123709756727431),(1419,62870636617056572025143429),(1422,138551150108828),(1430,1720444885033402430),(1432,1130533264211607716),(1433,307041169708493860410606764060),(1437,1585336894333083677),(1438,1396149973036507155),(1439,37783433282871452972195881),(1440,69827176415294),(1441,139103322169477),(1443,4160954376),(1445,13208332681418425950249),(1446,139104865722574),(1448,136349240819719),(1449,175942530408493),(1454,62871559003799854209179781),(1455,40135395975193),(1457,628928550730809070446285496345),(1458,25503432811),(1460,63473212927221098099327446318045315116),(1462,208915598639163),(1463,74961075566961964667256977),(1464,1072113504749881067125931802632),(1465,136353871487108),(1467,1878069770264682532),(1470,262470492148165809933201719312),(1474,1153061709319749815),(1476,14899929111),(1478,571997288541790233),(1479,1711436584656273453),(1482,13208332681420103868489),(1487,29319661214948087363190792),(1490,210015244607582),(1492,1612345298225651719),(1494,1585335794821341257),(1496,1711436586065633325),(1497,21475876923),(1498,1585335794821341201),(1500,127008962699471),(1501,628943060570866151695617171481),(1502,140204377366732),(1504,1148555359436914878),(1505,1153061707439792191),(1510,4095636594410358423596),(1512,140204712624301),(1515,855784546460033047),(1518,139103724937380),(1519,136354073288905),(1520,1819512527466668073),(1525,1153060608197230779),(1527,279249567927812104),(1531,1585335794821480477),(1533,563017030140936221),(1534,55011880739633654970171446),(1537,139654687866976),(1542,7010555477762455486575),(1543,572025878662856733),(1546,572025878662799389),(1548,563009331210412054),(1549,4612122901679794528278),(1550,68726725247024),(1555,110514207334535),(1558,15089828501747556081668),(1559,1144032512986611838),(1560,1720444885033402462),(1561,17114833101),(1565,90713266266120),(1566,16980582584),(1571,1765480330611507246),(1572,7674638256168252850309),(1573,21475205137),(1576,1747456585514975276),(1577,1585320401457192977),(1579,47832447229977),(1581,31133418946813199999639560),(1590,101165338599559),(1591,4612122919274464075798),(1595,129757876101284),(1596,129757876101316),(1603,33249260510085932839911446),(1604,1544791303614152742),(1606,125909249663172),(1607,14765711556),(1613,563003285842878486),(1615,3800421130838347137049),(1620,140754602934447),(1621,1153045214564942025),(1623,936859236700397701),(1624,1387164214258737193),(1627,1148544913740783817),(1628,1153061709118496990),(1632,1153061708313141438),(1634,140754602811582),(1635,1139548160517439645),(1639,118211594543254),(1641,1878056574447427625),(1647,2040033),(1648,121504558719031),(1649,1720444884832075831),(1650,17114800353),(1651,14899929286),(1652,122060220809351),(1653,14899929223),(1658,139103590695076),(1661,14698602646),(1666,16710893635),(1669,20669980725),(1670,139102650998985),(1679,123708548612232),(1680,855785096552194183),(1681,1860038328989663302),(1684,238050106335257),(1685,2576128491667288936085707345477676),(1686,1148518522240155798),(1688,140204712960220),(1689,1148519072331612326),(1692,8523276341),(1695,193520556818509),(1696,15090697708023262289945),(1702,1135030266232430748),(1705,1144037465621446861),(1706,8781663611061588770958),(1707,31133566520765789206003734),(1708,69827377741886),(1713,2924897),(1717,9298059812248247607377),(1718,119996218165282677155110930),(1721,262474421489161483201370275844),(1722,1819630178432114729),(1723,436899746288967697),(1724,124833028351988749761298454),(1727,119687567288493311217205314),(1734,1819524075560099884),(1736,124825391327875845084078121),(1737,1711436584052203597),(1740,136354543149262),(1742,124826276812127629019258942),(1743,446468079699696563647250176208109058965570),(1748,8296352310013454361379438493581316),(1750,140203236532407),(1751,169331569106985),(1752,169331569106989),(1756,169328347815977),(1759,140203236565190),(1761,855785096552431751),(1762,1819512527802261548),(1768,1013423728363749521),(1772,1603338098971279396),(1777,1117002668414541833),(1781,136351724003460),(1783,428359293447726618612752400430),(1784,136349710737540),(1786,136354543165644),(1787,1139548160047980764),(1788,9408879935014238273736),(1789,31133418946813199999688726),(1790,172884213794315999365151217887529065201710),(1794,22542404493329),(1795,29319919527919614859599897),(1797,1117016417277452492),(1800,1148541614467727495),(1801,15348154995619142377510),(1802,69827176546359),(1803,15369781381),(1807,963883583378350223),(1809,9445881507351677558934),(1814,29139474259976),(1817,140754602909886),(1820,563005484932898857),(1824,127001042673703),(1826,38387195238940657974698025),(1834,9150274191577006022788),(1835,1445725305884565583),(1837,7674764365205163180177),(1838,3800421130838347161625),(1839,1148557008704413871),(1842,3800421132487614603289),(1843,454892702174224392),(1844,16980377696),(1846,454903698095939609),(1848,16979787800),(1849,1261144244769595417),(1853,391842307055493139),(1855,93091199274969922682601478),(1858,1540300898059345987),(1863,31133566489232894025179177),(1865,1585320400316342301),(1866,175930383654953),(1867,175925551816745),(1870,21475205161),(1875,99135717629532080812924953),(1878,1040435979809603719),(1880,12618036868861837647879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242c26c876d07fd 0x234c44681030402 0x46602587e70002 0xd643f682410dc1) (w 0x189c2db8bb30237 0x24b44a8870d14e2 0x182435786ad0d6a 0x51e09a87e6828b)) (q (w 0x189c5d9853d0235 0x24b44a8870d14e2 0x51c35786ad0d6a 0x23f4455860909ee) (w 0x46e011800111a6 0x19a41a484dd0a11 0x25f46f5849c828f 0x378c04f846b014a))) (q (q (w 0x51c485811b00b2 0x60427487e70232 0x189a01fc04b007e 0x27e3048a71104e) (w 0x1f9c46180710235 0x24745984119807e 0x2a64393859b11ee 0x223435984d11b5a)) (q (w 0x315c09a88ed0342 0x44698e671c5a 0x230c01f807109d2 0x46448586690fce) (w 0x8ec550403f8096 0x36b41c784a71216 0x179447b80bb03d2 0x25444aa82b9121e)))) (q (q (q (w 0x1abc35689cd124a 0x227409a888d01f2 0x446188d318ae 0x2ee01f804b0fce) (w 0x1c345a98e7f0b49 0x1ad44e68b090936 0xccc08cc1350d5e 0x46e3188b410672)) (q (w 0x6a40adc3331205 0x24fc3188b4116be 0x230c47e88ab1c5a 0x234c05d803f0fce) (w 0x58e01186090002 0x388a08dc6090235 0x315c44e888d01f2 0xfc3f3800111a6))) (q (q (w 0x242c33480bb0536 0x176205dc04b02c6 0x189c618858d0b52 0x36342b587a10f5a) (w 0x22ac49f8b410d02 0x19c02f803f11fa 0x378c14c804b08d6 0x1f9c46180bb00e2)) (q (w 0x8c304800111a6 0x17e28084ba8047 0x17b41a482db1b31 0x227444680f9030e) (w 0xfc00088d318ae 0x242c3f380bb1bc6 0x32aa011c04b0046 0x34201fc4d70cde))))) (q (q (q (q (w 0x30b433e83e30136 0x4d427b84f500c6 0x12e07e8101007a 0xac02280b91b31) (w 0xe0402587c3030e 0x11940978d1f1466 0x242401e813500b2 0x13a427888e1007e)) (q (w 0x202445588fd0046 0xf600088d30fce 0x19845c28c571119 0x13a43f3800111a6) (w 0x2df2025c03d1216 0x27a435480c307fa 0x2c244db89850e0e 0x13bc26180dd0d62))) (q (q (w 0xfbc6cc406789d6 0x2ee011802d0dfe 0x12c484806711c2 0x22ac404803d1216) (w 0x1f9c00088d311fa 0xf62748023077a 0x138c00a84e51215 0x5627488d31212)) (q (w 0xf4274801111a5 0x17ca008c0010046 0x2ed2025c211097e 0x19f46bf84bf1616) (w 0x2a74164406780c6 0x19c3e1817f16de 0x4bc07c810101fa 0x22ac073804b026a)))) (q (q (q (w 0x13bc27584e911fa 0x1f9c00a876d17be 0x234c01e80111216 0x35200ac0230002) (w 0x136437f4067897e 0x44485801511c2 0x4601184e9007a 0x34fc4d68b3b01c1)) (q (w 0x27344c287070a52 0xccc73f86e70dde 0x3dc00acad50672 0x23f4455802d11da) (w 0x22340808023077a 0x2024008889d18ae 0xf63f3800111a6 0x24242618b0b17ed))) (q (q (w 0xf64048011007a 0xfe01f89e51be9 0x34601e88e10046 0x1c1c3d08aa31861) (w 0x1b9c4e6869312a2 0xce401688ed1cfe 0x22ac485860915aa 0xf4470846511fa)) (q (w 0x40406889090046 0x44698011113a 0x143405d40e18fce 0x34401e88e101c2) (w 0x2ccc25084d2807b 0x14944d6837f0186 0x1c1c09a85291a7e 0x1bbc4e686b5130a)))))) (q (q (q (q (q (w 0x40419c8e7f0dce 0x23f4455889d15aa 0xb4476803d02a6 0x234c3f3893f0046) (w 0x4ea05dc0110002 0x2ec48589650982 0x138c46980110fce 0x2ee01e80011212)) (q (w 0x119433789e50a75 0x242427180bb11c2 0x2a4205dc03d0046 0x1e8461889ad1762) (w 0x1bbc3498951130a 0xccc49a8e7f0dce 0x242c6ac86090672 0x40405e88fd1156))) (q (q (w 0x44698011113a 0x1f9c05d802d11da 0x110c02540d18046 0x12e05e86d3026a) (w 0x2734386835b06b1 0x348a070c6af0d6a 0xa2c49a87051ae6 0xae457185e50bd6)) (q (w 0x40407080fd017a 0x30c29440e1913a 0x1bbc4e689850e0e 0x18c07088f68187) (w 0x23f402580c31b62 0x3443b684d31156 0x4400088d3007a 0x1f9c05d802d11da)))) (q (q (q (w 0x7a469640e18046 0x30c15c80e1053a 0x23f445584d30096 0x3e462b888d0046) (w 0x227401e80d10eda 0x446980bb0022 0xb245b7404b8fce 0x9e44bf87c3055a)) (q (w 0x1db45ef804b0536 0x223407c80e701a2 0x44698c57113a 0xf400880230fce) (w 0x2a2c4e681ec8097 0x1b6c1f382870e0e 0x18e031867d0d02 0x119426980a500bd))) (q (q (w 0x8ec3c8405f8f86 0x11d433e81f70db6 0x17c14d806505ce 0x16403187c312fa) (w 0x24fc07c81010232 0x119447e88ab113a 0x60400088d30046 0x223402588e1007a)) (q (w 0xccc19c832f1a72 0x4405d87e715aa 0x119443840119216 0x12c470803d0046) (w 0x10dc70f40118022 0xfec2ee4023944e 0x1e5437387550c4e 0x394076840c807b))))) (q (q (q (q (w 0x13c42f8404b82f6 0xb94129856080bf 0x9b2032c2f103d2 0x2ee05980a581ca) (w 0x60c04680c381ae 0x14a413f87c3087e 0x1c143aa835518a6 0x230c48584f11b3a)) (q (w 0xb9c0f380a481a3 0x19447b80d1065e 0xbc400088d30226 0x19600884ff111a) (w 0x346037844b18b5 0x354c259842f0089 0x22b4059817b02e6 0x1160c180e501da))) (q (q (w 0x1a0c0d48be11149 0x17ac23981090e92 0xa9448780e183aa 0x4ac47e8925132a) (w 0xccc27f84f10022 0x234c461806500be 0xf8a07bc90b0002 0xea47498b3b0706)) (q (w 0x1cc208cc7050eaa 0xae209dcc53130e 0x1c1c2d789cd0bca 0xe0c36e84170efe) (w 0x25442788e931676 0x54c02241638232 0x1d7c3878353065e 0x23f408c80f702c6)))) (q (q (q (w 0x13fc44681131156 0x230c032813b0f86 0x4448588d309e2 0x252022c0010a3e) (w 0x15141e5832d032e 0x20403a859718f2 0xcbc011804502c2 0x58c3af870f06a6)) (q (w 0x23dc09d87c30306 0x2424089811901ee 0x4447e88ab0f1a 0x13fc446890b09e2) (w 0x147c00088d31186 0x20472a402380ca 0x1960758010808b 0x202203ac3450bcd))) (q (q (w 0x8e011806580ca 0x3940768b510029 0x23f4455802d11da 0x4469890b09e2) (w 0x11bc0088023077a 0x4a43af40158022 0x12dc5a68831198a 0x54011c6610616)) (q (w 0x20c207bc8c309d2 0x3dc48484c31616 0xa45e840f79186 0x13b422c80b90053) (w 0x1984619830b169a 0x13a40a980150532 0x4407b87c30306 0x4ee05180508253))))))) (q (q (q (q (q (q (w 0x10fc12d858d14e5 0x20e04180a1036e 0x1fe405b814f0215 0x60c1f6817b02ee) (w 0x58622c8552829f 0x264295895f02b1 0x5c462480cf087e 0x2c5c00e40cf8286)) (q (w 0x7e41d6865d0b96 0x186c5e080cf0196 0x13340a781610ff2 0x54c003813b0106) (w 0x2424261808d0306 0x1aec1a940078532 0x264197814302b2 0x2cc03b817b02ea))) (q (q (w 0x1fe40548050803b 0x2dc0a5814d0216 0x60c1f6817b02ee 0x7404a8595011a) (w 0x130c14c80071be2 0x60c094890905fe 0x4427480f70f86 0x3312003c153002a)) (q (w 0x12dc5a68a79065e 0x19846198bbd0616 0x24241278bf6803b 0xa7c00a8007003a) (w 0xa5c0144007911a 0x60c27684590172 0x8c18587c3169a 0x25a2011c6611866)))) (q (q (q (w 0x2f043038a53167e 0x4b447b832f066a 0x23f445581ff14ee 0x446988c3002a) (w 0xa648484c3053e 0x60c27480bb02f5 0x4f2028c0f90022 0x2c1411d860d0352)) (q (w 0xcbc2668a7b0d1e 0x1f0c014810500a2 0x8c48484c3027e 0x22ac27484eb09de) (w 0x54c00a801111fa 0x234c461888d053e 0x63a014c0070002 0x1d7c08283350352))) (q (q (w 0x31bc53c84b10c1a 0x24242618bfb17ee 0x22340038029003a 0x4469801511fa) (w 0xbc42c984fc800f 0x13f404381b70226 0xa608982f10312 0x28c23183d11601)) (q (w 0x2dc268814f02ae 0xd24089818302f6 0x172c57240518102 0x54406c807783ea) (w 0x14411682970142 0x60c0bb80090102 0x96a004c3490226 0x2a42d08df9038e))))) (q (q (q (q (w 0x42c16487f9000a 0x52c0a6897f1a5a 0x2cc0048095055e 0xb6c0bd8177016e) (w 0x130c09f87c30306 0x54c011890905fe 0x1c01481130692 0x44618011002a)) (q (w 0x9841428226800b 0x2fec53c85890c1a 0x13a400e89090986 0x1c1668029000a) (w 0x54320801111fa 0x130c24a8980800b 0xd4c0888358800f 0x1600280648013))) (q (q (w 0x13b200ec4e3021d 0x2d342dc8451049a 0x29ea011c6610616 0x1c044dd8dc50c1a) (w 0x37145128a7680a3 0x1c1c4e686c30802 0x3546bf87010012 0x13bc27584c3053e)) (q (w 0x1f0c06980a48013 0x234c47e88ab0012 0xb44768001111a 0x2ef401189090126) (w 0x540028011068e 0x163c4f983a08013 0x19619a829f00a2 0x20636182870ced)))) (q (q (q (w 0x196261829f00ca 0x59453080311be1 0x60c14c84690096 0x4dc40440318f86) (w 0xd1c5de80231212 0x12e00a80050022 0x1e541c68a250925 0x28dc314826b0362)) (q (w 0x1284305847117be 0xa7c00088d31156 0xb44768011111a 0x149a041c4c3000a) (w 0x20c03284431616 0x23b447e88ab0db6 0x24242618005005a 0x2044468331066a))) (q (q (w 0x2424261888d053e 0x24025832f0062 0x24c1a38bbd0046 0x20240088005002a) (w 0x8e63680a48013 0x7ec2c582890f86 0x44446829f0012 0x3ac002802d11da)) (q (w 0x5401480098022 0x60c06140298022 0x1f0c13f808f08d2 0x2ddc383873106b2) (w 0x6ac00888090986 0x1401688ed0052 0x5400480db1212 0x382a002c01101d6)))))) (q (q (q (q (q (w 0x19a44f08a690596 0x223427f8009830a 0x56008800511c2 0xbc40c2807b0281) (w 0x4400288e1002a 0x23840c280108053 0x13141d34031800a 0x16dc5388571097a)) (q (w 0x25444968aa7148a 0x2a2c38287070e12 0x242430482890e62 0x238447e88ab0a7e) (w 0x242c47b8031000a 0x230c014806f1012 0x2a9c709404b8f86 0x72c0e1855d11da))) (q (q (w 0x15c12c80a90822 0x3940528045079a 0x230c014800111a6 0x44235802b01da) (w 0x10941d9800511c2 0x238447b804b0002 0x16a45964045800a 0xee41978951087a)) (q (w 0x142c6e880b90f2a 0x12dc6cc8a7115be 0x14fc4848113008a 0x11ac48580310002) (w 0x1447080150096 0xce417c40318022 0x70c468823b095a 0x13140768c770342)))) (q (q (q (w 0x2a9c53888ed097a 0x16344a889cd125a 0x1cc454587050e0e 0x4445587c30512) (w 0xf7c48486090052 0x242c00088d3000a 0x2942638eac808b 0x2a9c3d38649065e)) (q (w 0x14dc25484e911da 0x11ac13b86090056 0xf7c484890b002a 0x62c00088d30052) (w 0x23844048031008a 0x2f32025c011000a 0x8ec0a1853d060e 0x5d43878951165a))) (q (q (w 0x1e843ca832f090a 0x106c2858dd10172 0x12c25b8d9914e2 0x1824022818b0226) (w 0xc42af83df1212 0x4400088d31216 0x202400a800511c2 0xc400480108063)) (q (w 0x44075800511c2 0xc628681468013 0x27340168daf11d9 0xa414483590e0e) (w 0x3662014c7c30012 0x23c00a81130622 0x1447080290012 0x28cc01540158022))))) (q (q (q (q (w 0x240478467002a 0x4400288e10052 0x260d483d8800b 0x29e42c4810102b5) (w 0x315c36788908023 0xd43ed40158986 0x11651588d48053 0x12e045807f0129)) (q (w 0x15e25f84451385 0x1c22032c07d0fa5 0x1be1448731040e 0x220203dc4f30601) (w 0x40028d390ab2 0x20666f88c880fb 0x14000807d0839 0x7ac01688b680fb))) (q (q (w 0x233446788971196 0x14022807d005e 0x6ac49e40838002 0x2d742ab80d6810f) (w 0x9fc23485c902fe 0x1c1c39883590f76 0x1ff40738087154e 0x1f404181ab13ae)) (q (w 0x10740008005008a 0x140408001000a 0xbcc2ff407d8002 0x13bc6f783ac8103) (w 0x24fc031408389d2 0x21e2fe800480c7 0x22e447854f0791 0x1f40178895110d)))) (q (q (q (w 0xd44074408d800a 0x18c00f408f8726 0xccc19c86cf097e 0x34c3db84f11ab2) (w 0x39c02580950072 0x1fd443f802d01e2 0x22244418015011e 0x22c3c48665112a)) (q (w 0x1f4043866b0ce2 0xea00ac08d000a 0x239447d89050206 0x1e2400a8abb1122) (w 0x21c3388665005e 0x142ac807d000a 0x224c45f803a802b 0x174c4ce800c803f))) (q (q (w 0x3232031ca690596 0x180a043c00d065a 0x4ac00a800505de 0x231c01688f08117) (w 0x24e241835e811b 0x16f412580b50129 0x354c0a4800d085a 0xa4405b84bb02e6)) (q (w 0x6ac0ed87c102fe 0xdc24280e711ce 0x12d407c82290462 0x433584e3113a) (w 0x13c428f86410116 0x228c47980931006 0x14017807d002a 0x1a0472b89928133)))))))) (q (q (q (q (q (q (q (w 0x30b407e80a187c6 0x12fc25c8009113a 0x18c404c88f9033e 0x228c320801509e2) (w 0x1f4002802f11e6 0x186002802f00c2 0x3c434080390129 0x258440180e71b1a)) (q (w 0x275c73d80091682 0x6ac30488db09e2 0x17f447388f90ce2 0x18445e802d1456) (w 0x5401788a311e6 0xda01cc07d000a 0x19ac27188a1064a 0x322201bc597000a))) (q (q (w 0x17ac1748a590396 0x41a030c29d0bd2 0x249c75340938126 0x2e9204cc35d1d0a) (w 0x28e2bf85811306 0x264051808f0125 0xfdc380408f89e2 0x1c9c3868ea71326)) (q (w 0x298c09986b30d6a 0x13dc27a839300e2 0x240ad8b468127 0x1204cc07116be) (w 0x18c46c40a59456 0x3f408080988153 0xf24038811b0126 0xe40478005014a)))) (q (q (q (w 0x12049c07d002a 0x7bc04940999a0a 0x1400a808f0132 0x252047c03900fa) (w 0x24e2348caf184e 0x24fc24180090021 0x1bea008c4f1113a 0x35cc1f181a30b56)) (q (w 0x12fc61686810dbe 0x3f408083390666 0x356436780bd0012 0x7e27888c5003e) (w 0x40425f8c2d0141 0x1b3c05e800901fa 0x2df201dc4f10076 0x14a469f838d129a))) (q (q (w 0x1d1c3af85f90126 0x39ec70283e90f8a 0xb447780e70356 0xec052801f1016) (w 0x23c01c80150022 0x227a008c07d09e2 0x3a14016873f19a6 0x24b45b2401f9126)) (q (w 0x445d28a2b0f4e 0x1f400a84f1003e 0x1702008c005011e 0x4bc26280fd1612) (w 0xa14001401f80ba 0x1a4c74a835906fe 0x7c04f87a10e1e 0x51402e8d4107c6))))) (q (q (q (q (w 0xe00484f509ee 0x7e0168cdf1171 0xee00f8cdf11b1 0x36343a38eb10d01) (w 0xc73d8b4107d2 0x6ac03e86090012 0xec2a18015035e 0xf243048039011e)) (q (w 0xa9c0028011014a 0x2941e4803b1a0a 0x1400a808f0022 0x1b642388da88007) (w 0x28741bb87130e36 0x111422089250e4e 0x4d424786ad0d66 0xe4c0388e6d0012))) (q (q (w 0x3461d80168023 0x22c1a480f303ea 0x239c00188fb0cca 0x540388005005e) (w 0xe600a80711cce 0xee03881151241 0x5400189050021 0x156a02ec07d0072)) (q (w 0x23a41e78d31103e 0x38b400889010342 0x5401c807101ba 0x4602e800500fa) (w 0x202c698881f0031 0x70c21f80aa8033 0x3400b80f1091e 0x7d4079832d08f2)))) (q (q (q (w 0xb3400c80370a0a 0x199400a80710116 0x744004019800a 0x66045801911de) (w 0x15c4968b6507c5 0x30b438d83770e46 0xd4401d80090a66 0x62004c0710c46)) (q (w 0xe41c980090022 0x39b402e807d002a 0x13a41ca4009802a 0xd842b2856901f2) (w 0x1adc49289d915fa 0x3a9c1a4872b0e42 0x241ae83631166 0x5403e80390726))) (q (q (w 0x1dda004c0030116 0x321c2b280f916e2 0x195c0d084e90b52 0x17dc2a080170cb2) (w 0x3cc043800d0bde 0x46332834903ea 0x2a40c3804f0f7d 0x199400888e911b2)) (q (w 0xe41c980031806 0x1f400a808b00e2 0x1c473380050012 0x260048099002a) (w 0x46017894b11f5 0x256c00cc38d0125 0x1f1c3c285b101ce 0x9943988d410846)))))) (q (q (q (q (q (w 0x1c1c35787570ede 0x243402a8aa7101a 0x231c0468a2b0a86 0x2400880151166) (w 0x252c03e80050006 0x252c0024009800a 0x2400280031806 0x2669c88868007)) (q (w 0xbc3f088fb061e 0x342a00ac0050006 0x13c419b8d9d0dce 0x1fac04087d3003b) (w 0xa400a80050b06 0x57201cc0010006 0x19ac0018abb08fe 0x74014403b800a))) (q (q (w 0x1f4a00ec0010006 0x13c4003801d0d2a 0x400180290726 0x13e15b87ea803b) (w 0xe401d8005003a 0x26ea00ec003002a 0x14f425c81e503da 0x29c431383fb11be)) (q (w 0x1a4c49687550f56 0x1cfc4928a650e1e 0xa427887b10e8e 0x15630480010006) (w 0x1b3c03d8aaf0445 0x23ac24880f90be2 0x17630484f10726 0x29c41fd84b90745)))) (q (q (q (w 0x24b43b987550f56 0x1d0c4928a6500aa 0x1824003805d0e7e 0xbcc3f187eb09e2) (w 0xe401d801d061e 0x541c980050f62 0x5600080030052 0x763f5830f1121)) (q (w 0xba42eb82ad0591 0xafc0e580f90b52 0x24944ec89950922 0x1f2402f8119065e) (w 0x1f8c3d880370b2e 0x13c406887af0726 0xbc3f08e450fa6 0x19ac00180010052))) (q (q (w 0xac43a44037800a 0x12445d485eb08e6 0x46449289d914b2 0xe4c3f184f10f62) (w 0x150c00080291c8a 0xc002802f0fc2 0x321c0e58c0c8073 0xee2a183931aae)) (q (w 0x15b42de81cb15e9 0x354c02c8149001a 0x3e425d807502e6 0xd1414880b70076) (w 0x138c0bf84b50452 0xdc3ef80390f92 0x39143e9851f0cd6 0xbc3f080d10f5e))))) (q (q (q (q (w 0x401484f1000a 0x25445b440378006 0x28d42c786e70972 0x13c43d88091081e) (w 0x182400080030052 0x271c39f40398356 0x17ac1508a590582 0x1ec42a181af0072)) (q (w 0x182400080030052 0x139a01dc5ab0b5a 0x189c1fd84b91b72 0x1a4c49687550c52) (w 0x12443a3873f124a 0x16ac30484f10f62 0xa41c985850076 0x28d202ac0010006))) (q (q (w 0x4240d486a50c4a 0x79202ec7b10e92 0x1e543aa803d07f6 0x11cc02e81d5132a) (w 0x13c43d888eb14b2 0x16ac2d686091c8a 0xa41c985850076 0x17602a80010006)) (q (w 0xf43d583331235 0x13c402e892514ca 0xa42c285ad0c12 0x1d1201ec0010006) (w 0x17ac0308a59065e 0x1fa402a80f9007a 0xe4c72287d3006e 0x1401787e10fc6)))) (q (q (q (w 0xc01484f1002a 0x180400440378002 0x1401780370cd6 0x23e43c6815e8013) (w 0xa4278802f0012 0x2600280010006 0x26541b580e114b1 0x17c08c8333124a)) (q (w 0x1401780eb0fea 0x39141c983bd0f62 0xc01484f10146 0x8c3e2405d8002) (w 0x17430082f50cd6 0xa427880d1000a 0x1a9a011c0010006 0x29c41fd80410972))) (q (q (w 0x249449687730eaa 0x16ac52c873f0e86 0x16142f485eb0546 0x8c3048055007a) (w 0x241c98e450146 0xa427880150f62 0x2601b80010006 0x367a011c64d0009)) (q (w 0x1c9c25f8d910a42 0x342c37386ed07ba 0xe4c48287b11d1e 0xa4002802f11f6) (w 0x2401180010006 0x14004801d002a 0x26002894b0006 0x19940fa881f0019))))))) (q (q (q (q (q (q (w 0x13c402740159866 0x40018029000a 0x1f6401687de8047 0x29469c890c806f) (w 0xc3c26d888e807b 0x14001803d05b2 0xc05387ea8083 0x8c0208005056e)) (q (w 0xc3c5fd8694809f 0x13c00e82d90c12 0xc00280230082 0x99a011c0051296) (w 0x223a020c0050006 0x10401e80a5061e 0x4c47d403d800a 0x82009c005005e))) (q (q (w 0x2a9c1cd876b0d9a 0x2340d58cb104be 0x188c00981d31066 0x1ebc00c803a8027) (w 0x1e9c07387311862 0x2fec55387c90e0e 0x1fac01b84f10c12 0xbc3f087e30fb2)) (q (w 0x1400180010052 0xbc18788868033 0xde18780648043 0x1a0c1518109128d) (w 0xec6c680390732 0x14f4618891b11be 0xa42788609035e 0xa9c2a180010006)))) (q (q (q (w 0x1c1c39f87a7003a 0x640108037154e 0x24002803d0026 0x144a580230006) (w 0xc66f82de8003 0xe2a000c001000a 0x133a001c2cd0f12 0x16fc06f400589be)) (q (w 0x145c0564009996e 0x6625f89328027 0x1bfc1f784cb02f1 0x158c671401d805a) (w 0x8e00080ee8043 0xde0008303198d 0xcb408580010555 0x11245dc821f0afa))) (q (q (w 0x10a01cc0010a8a 0x36fc0de812108f6 0x16d201dc00110ca 0xf6000843901ea) (w 0x33a2020c0010441 0x3d404a847705f6 0x332021c0010916 0x1054647404f8002)) (q (w 0x333c17d816d001a 0x3e467d8a0904a2 0x24ac21f8d6b04fe 0x23140388497041a) (w 0x23e402781d308ee 0xf2401187e9005e 0x2a9401683371212 0x3c27d40559212))))) (q (q (q (q (w 0xaa413980f500bb 0x24240278055111e 0x13c3f340558002 0xebc404405f8046) (w 0x165c67a85ef006e 0xf43c481bb11fa 0x242c000802d0c96 0xf4027888d0016)) (q (w 0xde02a805f0002 0x8bc24583571159 0xdc02fc8e11686 0x402a8477009e) (w 0x1860118e70806f 0x4071406580aa 0x2cec749841680eb 0x1adc386875f0bf2))) (q (q (w 0x202403ec1350d6a 0x242c47b808180ea 0x23f402a800b0082 0x19401b80711156) (w 0x17c000802d1186 0x28ac000805508ee 0x124456400b80aa 0xca4175848b051e)) (q (w 0x2234163833d01ea 0xde00081bb040a 0x6ec01b8bdd11ed 0x6ec57640378002) (w 0xdc47084d70002 0x2c46980230fce 0xbac11a40379212 0x165c33086bf0112)))) (q (q (q (w 0x242c4848001005a 0x36343084037806e 0x3a7474a8af10db6 0x2af43af870f0d6e) (w 0x13c43188481127e 0x23da020c8ab11fa 0x22341948e651cbe 0x10448580db0d7e)) (q (w 0xb446180751012 0x234c01187e70002 0xde01b89090016 0xcb422a85bd10e9) (w 0x37dc1f0861704aa 0x238426b85970cde 0xde0008909006e 0x4c44474041809e))) (q (q (w 0x23e40058045040a 0x8c3f483c9005e 0x1732024c001006e 0xb433288c50646) (w 0x2c01b8045005e 0x402080230fd2 0x154024890c80ab 0x40f88c3c8093)) (q (w 0x17e030804880ab 0x22f445c820510fd 0x41758bea80c3 0x10fc16485de80cb) (w 0x39940688c5b0f6e 0x2bc57e408780e2 0x13c404388870206 0x236c7328882810f)))))) (q (q (q (q (q (w 0xc8c0308065010e 0xbc2cb802d0cd6 0x17c02080011556 0x12401b800b008a) (w 0xc8c5b188fa8083 0x19ac02a896f118e 0x104000802f005a 0xdc022804900be)) (q (w 0x8c3f3400b8016 0xb4c2bc82d6806f 0x1c1449484f88083 0x3d2022c1d306a6) (w 0x1d440440498002 0x182419b8a7b00ab 0xd0a02fc8e10016 0x22b2021c0010086))) (q (q (w 0xa642e340618916 0x19600080591bc6 0x10e02f80431215 0xdb41218245004d) (w 0x323c0fe868500ca 0x13143f681cb03b2 0x306416b84b7097a 0x254459e8b8915fe)) (q (w 0x16b4382870b1252 0x38541a98b410b56 0x1e242a48609066e 0x5c190802d11fa) (w 0x2c16680370376 0x23dc02180e31012 0x9e00088d30072 0x9c4858e1100c1)))) (q (q (q (w 0x234c021804908ee 0x2dcc4ba40278002 0x2fc4dd40399216 0x75c032813300ae) (w 0xb343c48c9f0396 0x1bcc64d812d11fa 0x130c46183930206 0x122401d88f700aa)) (q (w 0x9c00587e51216 0xee470802d006e 0x242a021c0010915 0x17e19783370a12) (w 0x1861c981030245 0xdc01680271186 0xec0dd801700be 0x40c60c40658002))) (q (q (w 0x19447b8c770b1a 0x6ec005801700be 0x401d8037004e 0x28245548198804f) (w 0x1ab45788d748077 0x3ec16687890e0a 0x122c0a8405f81fe 0x17c1f8861d0c36)) (q (w 0x21cc022832f02fa 0x54c07c82fd071a 0x11600085190abe 0x91c3178bad18a1) (w 0x1adc05f892d0ebe 0x114099892b0d5e 0x1c447e8aff1216 0x15240e984c31186))))) (q (q (q (q (w 0xb401b80550016 0xec424f4045804e 0x385c2888b730e2a 0x42a2847700e6) (w 0x116469804511ee 0x1314251857b1511 0x2bfc5648bef084e 0xb343c483370816)) (q (w 0x1c447e860903a6 0x2c2a480391186 0x1540168027006e 0x28e201cc8d30092) (w 0x281c1868b0d0762 0x114470803911ee 0xe600088d308ee 0x399447b8071012d))) (q (q (w 0xe401688c3004e 0x36fa022c00b006e 0x11448588650762 0xdc01c8e6511ee) (w 0x401688c3004e 0x86c1248d20804f 0x40f382c7042e 0x47c09380948073)) (q (w 0x22b201dc03b0092 0xcf402180f50072 0x4013888d0376 0x22ac47e80808073) (w 0x23dc461803900e2 0x238401680370382 0x9c44688d30076 0xcc1d8403b8002)))) (q (q (q (w 0xaa4092834905fa 0x242c0008027111a 0x18ba01dc8d30076 0x1abc05f892d09ce) (w 0x1d440484c31a82 0x15c1a883e30a92 0x14cc47e88ab0726 0x1c40e088f70016)) (q (w 0x230c01d80370072 0x4013888d005a 0x24b42628d92808b 0x1abc27b84f5089e) (w 0x17e099892114c6 0x10141dd83711d4d 0x2764393868111d6 0x1acc1998be1124a))) (q (q (w 0x2d1c5af848f0d5a 0x17c07e8101026a 0x152403a880900de 0x1c445588fd0016) (w 0xec1c980370072 0x70447b802d1186 0x40228027111a 0x2cc41c285088073)) (q (w 0x6fc2cd8a990692 0x242c286866909a2 0x2384013888d0072 0xb3a013c001008a) (w 0xe648d84e919d6 0x17a451f838d1695 0x1dc416b82d101f2 0xe43d687a90dfa))))))))) (q (q (q (q (q (q (q (w 0x284c3f0833703a6 0x40178603060a 0x9c02780490016 0x252c18287ea8073) (w 0x9c01c80010077 0x33ac08e80948073 0xa2022c20b0332 0x30543fd40398072)) (q (w 0x17e5c688b900ea 0x1c403a807d0fe9 0x2224443887f1106 0xb43c4802f00be) (w 0x1140058027009e 0x1160138049005a 0x5c6178ccf0139 0x12423b894b0036))) (q (q (w 0x9a00bc045004e 0x2e3446b401b809e 0x9c016894b116e 0xe400b88810036) (w 0x177c21f88b4802f 0x166c029829706da 0x20f408b40398002 0x1f8403181870f5e)) (q (w 0x117c16f867115f2 0xb5a022c001005e 0x14e08181d313de 0x4b4213828504c5) (w 0x1c470a8afb0e52 0x1140818053117a 0x182400d802f002e 0x9c01683370016)))) (q (q (q (w 0x401d8026808b 0x1254703403b808a 0x38cc00683f50106 0xcbc19a84c301e6) (w 0x4b403a80530ff6 0x399400f88bf1936 0x199408187890016 0x11401d802d1776)) (q (w 0x9c01780170036 0x4602280270022 0x1f4a00fc9291af1 0xee008800101de) (w 0x30b45a081a51b19 0x15c490870107c6 0x1c4278807b06a2 0x1eda022c6090726))) (q (q (w 0x19c4031818700de 0x22243c480451106 0xd02022c02f110e 0x13a43db8ca90072) (w 0x1fd4261800700de 0x3394332888300ea 0x1c41c980451122 0x2c2a4802d10fe)) (q (w 0x221c00d80170f12 0xec013802f0022 0x80c01283c68017 0x4639086cb00d2) (w 0x40058131004d 0x9cc154805c8017 0x17944d740178002 0x6e53d83530e0a))))) (q (q (q (q (w 0x96000817f0631 0x9e03c80850129 0xc6a016c0010551 0x418240398002) (w 0x11600083288077 0x20fa029c0010695 0x41a640578002 0x17e00082d480bb)) (q (w 0xefa032c0010755 0x41f040698002 0x1ce000832280df 0x4c203cc0010825) (w 0x421d407b8002 0x206000827280fb 0xb1a041c001047d 0x40da40858002))) (q (q (w 0x2260008314810f 0x2422000c001064d 0xcbc02e408b8792 0xd2403b8bde811b) (w 0x23e58e81f680ef 0x10c00980490271 0x303c48440139a1a 0x4e03a80131012)) (q (w 0x1cec386800300a9 0x23f419b80131186 0x23844698037111a 0x10c02f80948007) (w 0x10c02480948027 0x1f9c02b803c80bf 0xe00580030046 0x7840f380450025)))) (q (q (q (w 0xb4044848505ce 0xc469403d810a 0x16c058400391c2 0x2eb202dc0c9018a) (w 0x2eb2044c54b1ac6 0xa048c58f1262 0x35341f54093809e 0x30543e940978832)) (q (w 0x15c04cc07d0f92 0x5c301800b0106 0x28ac00180930092 0x13ea00bc00300ea) (w 0xb4040800f0092 0x163c257400f9106 0x2a2457f82b51592 0x20e0e983370c12))) (q (q (w 0x23640418a2b11c5 0xbc46d88dd1136 0x5c03a87ff0006 0x24c007800b0126) (w 0x1f6a001c003002e 0x2324049803500ae 0x23b2001c00b0006 0xe9404a400f8016)) (q (w 0xdc081851a802f 0x79c6e140358006 0x174410e4083810a 0x1bc02f863d00fe) (w 0x1160858619008a 0xa3c10e80430095 0x37ac01e4045808a 0x242401ec88d0092)))))) (q (q (q (q (q (w 0x2fec02a4035806a 0xc27880350c12 0x12e10288f8806b 0x2ada01ac04f0069) (w 0x162203fcd3f1ada 0x24e27882850906 0x25619c83330db5 0x2ba44c289d500fd)) (q (w 0x1c243868e5712a2 0x184436d8e950e0a 0x25404984f1127e 0x22ac27884810126) (w 0xdc001805511fa 0x28ac03e4035806a 0x28ac025407f806a 0x1fc03d81d1005e))) (q (q (w 0x1f4a025c0350006 0x26203fc07b0076 0x1fc166803b00ea 0x1fe0258623006a) (w 0x1f94304807517f9 0x1fc001807b09e2 0x238a01ac04b006a 0xb5a025c0351cd2)) (q (w 0x24a44a882d30042 0xc01a82df0206 0xbc46d8271066e 0xe0258609006a) (w 0x2384001807b1105 0x13146fe4003806a 0xc66f88ec8043 0x337c00140358016)))) (q (q (q (w 0x147c18b808a8097 0x147c045842b0006 0x338420c407f8006 0x1fe03f80030a0e) (w 0x1fc66f822b0005 0x19c4039407f8006 0x1fc02588d280e7 0xb0c01f88c28097)) (q (w 0x2c042888d00ff 0x2a240108b408127 0x12c404812d15fe 0x182419b88ab11fa) (w 0xcec03a8021806a 0xd4304804b0206 0xb5c7208b2c812b 0x285c494895105a6))) (q (q (w 0xcdc081809511ee 0x12240498909012b 0x21444680030096 0x78c0224093806e) (w 0x19bc032806f00be 0x230c161803c808b 0x147c04584d7008a 0x25400584890006)) (q (w 0xf602580370126 0x21c14a82570429 0x79c041832f090a 0x24c01e888d00be) (w 0x2c03f403d806e 0x84140841e808b 0x1144848075066e 0x40c01e84890006))))) (q (q (q (q (w 0x860258037111a 0x19142108429018d 0x12f426283e31a56 0x254449686a10c52) (w 0x1cc438287070e16 0x1b84304806b0512 0xf54019805e808b 0x10c015802706f2)) (q (w 0x1c3c43b402b805a 0x2e46e887a11bd6 0xac25b8d9914e2 0xccc02287c3030e) (w 0x1fb2015c32f0672 0xd4c27b8709031a 0x12c5a08a89143e 0x258401580338c12))) (q (q (w 0xfc40489090c12 0x12c01a846500ea 0xdc45588fd007a 0x2b3a015c0210006) (w 0xd1401683c317ae 0xa440ca8e5a807f 0x11603a846b030e 0x1b6c33e81ad1c09)) (q (w 0x288474e40658666 0x18c4032406b834e 0x19601a804b127e 0x26c55c86a300b5) (w 0x13dc695844706de 0x1ac6c6869f00ca 0x1f0c144803f0666 0x1d412e8809008a)))) (q (q (q (w 0x12c33784d700de 0x8400188ab11fa 0xac4618071006a 0x77a01fc03d006e) (w 0xdcc48f8adb1bb2 0x19f435786b3035a 0x1c449f86311ada 0x3f46b640458d8e)) (q (w 0xdbc55a86af0266 0x1b6c0228d2b0b1e 0x258401983390666 0x1c401f89090c12) (w 0x12c01a802b1186 0xdc45588fd007a 0xc66f8021059a 0xb8404780128007))) (q (q (w 0x204016802f00ba 0x1a46198bbc8027 0xc2a010c0031216 0x13b4002800d0a26) (w 0x16619866100a6 0x17a010c0211211 0xc48588d31342 0xce19883528057)) (q (w 0x2e5201ac33514dd 0x641e28391046e 0x1b846bb88c311fa 0x3042258c4b006a) (w 0x1b401988c311fa 0x27ec5c740199186 0x6419a86e30a46 0x1e241a983590066))))))) (q (q (q (q (q (q (w 0xac44688fd0a86 0x20242618037001e 0x1b4200cc02100ea 0x26140e28bf70846) (w 0x1c1c38689d9125a 0x202400c80030e0a 0x150c3c4808900ea 0xac46188fd0042)) (q (w 0x2c1f74019801e 0x188c2af84770b3e 0x64470802b0042 0x66001890b11a6) (w 0xae2778397000d 0x1c3c496898510d9 0x9bc3bb876f0eea 0x1c01584eb0112))) (q (q (w 0xd600183930a86 0x37ea00ec50d0039 0x2ad201ec4ef0886 0x1c443838afb0612) (w 0x2adc2c88c4b050e 0xf419a80671376 0x219a01ec103106a 0x163c539862f07ee)) (q (w 0x2df42c88a72807f 0x1b8a022c4c300a2 0x1d941ac8551047a 0xfdc3d0879b0e1e) (w 0x1142c78a730c5e 0xf460d83350986 0x150c0158c9b025a 0x74470403d8206)))) (q (q (q (w 0x1e2403a8809007a 0x23f40108623001e 0x6444680371216 0x129200ec003077a) (w 0x15201ec00300da 0x5546cc404b82a6 0x2384001890b0bda 0xcbc0258809006a)) (q (w 0x230c01e87c300c2 0xdc4468103003a 0x1e2400780210032 0x21c0c98038801f) (w 0xb941708047063a 0x214016805f03ce 0x3e001800f1216 0xc485892300bd))) (q (q (w 0x762618d768033 0xcc1ac83350dc5 0x1104368402186a6 0x7145fb8e930a56) (w 0x1c1c386892d130a 0x42c11d801d0042 0x230c28c82930cf6 0x1d440484c30032)) (q (w 0xdc44688fd0f12 0x23842d980011212 0x23dc48588d304d2 0x2182000c003001e) (w 0x176c5ef800d046a 0x13a457280090cf6 0x130c60d8c6f065e 0x242408180751012))))) (q (q (q (q (w 0x401b85b3000a 0x242c446800f11ee 0x2444dd40098006 0x2f042ed86070476) (w 0x31bc197833509d2 0x1bcc02a84c31836 0x4b464d80091186 0x23f43c480051212)) (q (w 0x242c00788f711da 0x401b888d0206 0x23da000c00b0006 0x2384485800f06ce) (w 0x34ca000c0030002 0x21448588f703d2 0xc0078001005a 0x146404b4001809e))) (q (q (w 0x1fac01d890a8013 0x73400d400f8006 0x11f200cc001066a 0x18a430589bb09de) (w 0x24b44c2858f16da 0xa24383870d183a 0x42618e390e62 0x3c4a580368037)) (q (w 0x11a40138024803b 0x41448ad68043 0x1a34623801e804b 0x1ac35683350662) (w 0xf6c02c81331256 0xe5c01287c708d2 0x23ec0e98e5d071a 0x15c081890b005e)))) (q (q (q (w 0x231c4788905003a 0x7e00580010006 0x7c448807b1215 0x300c485401f8006) (w 0x15a00fc003003e 0x1e82012c0010016 0x1142c7862f1a52 0x64637801b09de)) (q (w 0x326c03a88090986 0x23f43c480051212 0x94081894b11da 0x2234005801d003e) (w 0x7c1e9801f1296 0x252c06d89088037 0x39c0108e72804b 0x1f0c0cd80011296))) (q (q (w 0x252c00e80e70042 0x1622010c001003e 0x414480d51afe 0xac01f8ab68067) (w 0x1a015c1910986 0xde46bf83d7071a 0xe7c572800d07ea 0x10c01340078b66)) (q (w 0x1f0c01588f7000e 0x23f407e8d6d0066 0x15c47684c31156 0x4bc00580011296) (w 0xd641898352800f 0x1ad4496870d16da 0xd2403b80070d5e 0x8440484c31c72)))))) (q (q (q (q (q (w 0xb344a588fd11da 0x400f8025003a 0x4a003c00b0006 0x1c00d400d8692) (w 0x32003c01f07a6 0x230c00d801500ea 0x1e000801f000e 0x35540218049002d)) (q (w 0x36640aa85b902d6 0x116c4a5850d0dfe 0x36003801f0cd2 0x1c00f8ce51185) (w 0x3a5c0004007801a 0x2eec017890a801b 0x23941de800f00ae 0x2c00080031122))) (q (q (w 0x17c0468b46801f 0x8c3f580711216 0x1c00780010006 0x2401a8028801f) (w 0x1f243f3802f0fc2 0x1d401187df0fba 0x1c1de800500fa 0x5e00587b1001e)) (q (w 0x69c39c800d1375 0x2b6c393870d0ebe 0x239c35986b50d6e 0x2e7c0968c9b0412) (w 0x1c40818e6515fa 0x36005800100ae 0x14435b875f1759 0x64086853315fa)))) (q (q (q (w 0x2424404810300d6 0x1c447e88ed111a 0x2c00080570f12 0x1fd401a88868033) (w 0xbc2e6800d110a 0x2c3c480570032 0x3994464400d8002 0x2384017800911b6)) (q (w 0x1d4002800d1106 0x5c0078007077a 0x5406d40058002 0x19f40e580108013) (w 0x9bc55b8d2d13b2 0xd4407c80fd0202 0x150c1c984a50112 0x22ac47e802d11ee))) (q (q (w 0x403888ed0a66 0x17a006c00b0006 0xb4484800d1d5a 0x402b83490012) (w 0x1d4009400d8016 0xd24004800d0023 0x44470400d8002 0x140048349001a)) (q (w 0x40078007002e 0x1f1c1c6879c800b 0xf04283818719ce 0x19c447d8bbb11ae) (w 0xef4448890b005e 0xc00088f100e2 0x1cc48540098016 0x7400280070012))))) (q (q (q (w 0x2f0c1a740098006 0x2b6c4ec870b13b6 0x1eec14489790d96 0x232c0e98063030e) (w 0x59c334888103e6 0x102006c00b0002 0x17bc356832f1252 0x16cc65c81331982)) (q (w 0x1434081866911ee 0x40388e6519ca 0x3c66f888c801f 0x2400e8007001a) (w 0x17540fb400d800a 0xd240fa8d2d009a 0x17b4114822d0062 0x143407c8d9909a2))) (q (q (w 0x1c447b84a507de 0x198c045802d0cd2 0x1e447688ab0a3e 0x36b4001800b0002) (w 0x7403c879711a6 0x340028009000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h116 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733144 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3953,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1911 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z178,Z4055,Z178,Z178⟩,(R u32 Z1187 32),(R u106 Z2148 106),Z3325⟩,⟨⟨Z521,Z4158,Z521,Z521⟩,(R Z1445 u96 96),(R u79 Z2412 79),Z3596⟩,⟨(R u79 Z807 79),(R u106 Z1753 106),(R u37 (R u21 Z2719 21) 37),Z3821⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3993,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),(R u37 Z1961 37),Z3155⟩,⟨⟨Z285,Z4088,Z285,Z285⟩,(R u57 Z1242 57),Z2276,Z3395⟩,⟨(R u79 Z555 79),Z1544,Z2437,Z3652⟩,⟨Z883,Z1796,(R u120 Z2795 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4015,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),Z2016,Z3211⟩,⟨⟨Z353,Z4109,Z353,Z353⟩,(R u74 Z1317 74),Z2344,Z3458⟩,⟨(R Z616 u108 108),Z1592,Z2488,Z3719⟩,⟨Z929,Z1822,Z2850,Z3911⟩⟩,⟨⟨⟨Z151,Z4034,Z151,Z151⟩,(R u21 Z1131 21),(R u120 Z2051 120),(R u120 Z3292 120)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4138 u60 60),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R Z1389 u123 123),(R u106 Z2373 106),Z3525⟩,⟨Z705,(R u37 (R u1 Z1677 1) 37),Z2607,Z3775⟩,⟨Z967,(R u37 Z1875 37),(R u57 Z2923 57),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3958 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1017,(R u101 Z1933 101),(R u57 Z3106 57)⟩,⟨⟨Z182,Z4059,Z182,Z182⟩,(R u32 Z1199 32),Z2170,Z3331⟩,⟨⟨(R Z533 u15 15),(R Z4165 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,(R u85 Z1475 85),Z2416,Z3616⟩,⟨Z818,(R u106 Z1758 106),(R u101 (R u85 Z2745 85) 101),Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3999,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R u37 Z1974 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z289,Z4093,Z289,Z289⟩,(R u121 Z1265 121),(R u101 Z2304 101),Z3428⟩,⟨Z562,(R Z1549 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3658⟩,⟨Z897,Z1800,Z2806,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),Z2026,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z379 u16 16),Z4124,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u74 Z1331 74),(R Z2354 u42 42),Z3505⟩,⟨(R u79 Z648 79),(R u79 Z1598 79),Z2541,Z3742⟩,⟨Z934,(R (R Z1843 u44 44) u52 52),(R u120 Z2888 120),Z3918⟩⟩,⟨⟨⟨Z157,Z4040,Z157,Z157⟩,(R u21 Z1143 21),(R u120 Z2056 120),(R u120 Z3298 120)⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4142,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,(R Z1393 u123 123),Z2382,Z3564⟩,⟨(R u79 Z757 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u52 52) u59 59),Z3782⟩,⟨Z971,(R u101 Z1891 101),(R u57 Z2927 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,(R u101 Z1938 101),(R u57 Z3118 57)⟩,⟨⟨Z186,Z4064,Z186,Z186⟩,(R u120 Z1218 120),(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨(R u79 Z543 79),(R u85 Z1487 85),(R u79 Z2421 79),Z3620⟩,⟨(R u21 (R u1 Z836 1) 21),Z1771,Z2771,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4003,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1066 85),(R u101 Z1988 101),Z3187⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4100,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1280 121),(R u101 Z2316 101),Z3434⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R u32 Z1554 32),Z2475,Z3665⟩,⟨Z903,Z1811,(R Z2830 u56 56),Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R u120 Z2043 120),Z3245⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,(R (R Z1363 u28 28) u59 59),(R u106 Z2362 106),Z3512⟩,⟨(R Z669 u69 69),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2566 u58 58),Z3755⟩,⟨Z944,Z1857,(R u120 Z2900 120),Z3923⟩⟩,⟨⟨⟨Z161,Z4044,Z161,Z161⟩,(R u85 Z1166 85),(R u57 Z2076 57),(R u120 Z3307 120)⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4147,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,Z1428,Z2388,Z3570⟩,⟨(R u79 Z761 79),Z1725,(R (R Z2641 u116 116) u123 123),Z3787⟩,⟨Z982,(R u101 Z1898 101),(R u121 Z2940 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3986,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1038 u116 116),Z1957,(R u121 Z3138 121)⟩,⟨⟨Z247,Z4084,Z247,Z247⟩,(R u120 Z1227 120),(R (R Z2219 u108 108) u123 123),Z3372⟩,⟨Z548,Z1532,(R u79 Z2427 79),Z3639⟩,⟨(R u85 (R u65 Z862 65) 85),Z1785,(R u120 Z2791 120),Z3875⟩⟩,⟨⟨⟨Z88,(R Z4011 u60 60),Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R Z3206 u122 122)⟩,⟨⟨(R u79 Z335 79),Z4105,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2332,Z3447⟩,⟨Z599,(R u32 Z1562 32),(R Z2484 u108 108),Z3689⟩,⟨Z922,Z1815,(R u120 Z2840 120),Z3906⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,(R u85 Z1112 85),(R u120 Z2047 120),(R Z3260 u123 123)⟩,⟨⟨Z405,Z4133,Z405,Z405⟩,Z1369,(R u106 Z2368 106),Z3519⟩,⟨(R (R Z695 u16 16) u30 30),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2591 u116 116) u122 122),Z3760⟩,⟨Z956,(R (R Z1868 u108 108) u116 116),(R u120 (R Z2908 u116 116) 120),Z3928⟩⟩,⟨⟨⟨Z174,Z4049,Z174,Z174⟩,(R u85 Z1170 85),(R u121 (R u106 Z2096 106) 121),Z3319⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,Z1436,(R Z2404 u15 15),Z3577⟩,⟨(R u79 Z774 79),(R u106 Z1749 106),(R Z2646 u123 123),Z3810⟩,⟨Z988,(R u37 Z1907 37),(R u121 Z2944 121),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3954,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1913 37),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z179,Z4056,Z179,Z179⟩,(R u32 Z1190 32),(R u106 (R u74 Z2152 74) 106),Z3326⟩,⟨⟨Z522,Z4159,Z522,Z522⟩,(R Z1446 u96 96),Z2413,Z3610⟩,⟨(R u79 Z808 79),Z1754,(R u37 (R u21 Z2720 21) 37),Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3994,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1046 21),(R u37 Z1969 37),Z3158⟩,⟨⟨Z286,Z4089,Z286,Z286⟩,(R u57 Z1245 57),(R u37 Z2278 37),Z3399⟩,⟨(R u79 Z556 79),Z1545,(R (R Z2456 u44 44) u64 64),Z3653⟩,⟨Z894,Z1797,Z2797,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4016,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),Z2020,Z3231⟩,⟨⟨Z372,(R Z4111 u60 60),Z372,Z372⟩,Z1319,Z2345,Z3491⟩,⟨Z618,(R u79 Z1595 79),(R u57 Z2490 57),Z3721⟩,⟨Z930,Z1825,Z2851,(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z152,Z4036,Z152,Z152⟩,(R u21 Z1133 21),(R u120 Z2053 120),Z3293⟩,⟨⟨(R u65 Z449 65),Z4139,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1390 u123 123),(R u106 Z2374 106),Z3545⟩,⟨(R u74 Z709 74),(R u37 (R u1 Z1678 1) 37),Z2613,Z3776⟩,⟨Z968,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1018,(R u101 Z1934 101),(R u57 Z3111 57)⟩,⟨⟨Z183,Z4060,Z183,Z183⟩,(R Z1205 u56 56),(R (R Z2191 u44 44) u59 59),Z3333⟩,⟨⟨(R Z538 u15 15),(R Z4166 u60 60),(R Z538 u15 15),(R Z538 u15 15)⟩,(R u85 Z1478 85),(R u79 Z2417 79),Z3617⟩,⟨Z821,Z1761,(R u101 (R u85 Z2746 85) 101),Z3841⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4000,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1061 85),(R u101 Z1985 101),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z293,(R Z4097 u60 60),Z293,Z293⟩,(R u121 Z1268 121),(R u101 Z2310 101),Z3430⟩,⟨Z565,(R Z1550 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3660⟩,⟨Z898,Z1801,Z2823,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),Z2029,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z388,Z4125,Z388,Z388⟩,(R Z1336 u122 122),(R u106 Z2356 106),Z3508⟩,⟨(R u79 Z656 79),(R u79 Z1599 79),(R (R Z2562 u52 52) u58 58),Z3746⟩,⟨Z936,(R (R Z1844 u44 44) u52 52),(R u120 Z2893 120),Z3920⟩⟩,⟨⟨⟨Z158,Z4041,Z158,Z158⟩,(R u21 Z1144 21),(R u120 Z2057 120),(R u120 Z3301 120)⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4143,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,Z1422,Z2383,Z3566⟩,⟨(R u79 Z758 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2619 u52 52) u59 59),Z3783⟩,⟨Z972,(R u101 Z1894 101),(R u57 Z2928 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1029,(R u101 Z1939 101),(R u57 Z3124 57)⟩,⟨⟨Z187,Z4079,Z187,Z187⟩,Z1220,(R Z2196 u59 59),Z3339⟩,⟨(R u79 Z544 79),(R u85 Z1488 85),(R u79 Z2424 79),Z3632⟩,⟨(R u21 (R u1 Z842 1) 21),Z1773,(R Z2776 u56 56),Z3868⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4004,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1068 85),(R u101 Z1995 101),Z3198⟩,⟨⟨(R u79 Z331 79),Z4101,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1282,(R u101 Z2317 101),Z3436⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1557 32),Z2477,Z3666⟩,⟨Z906,Z1812,(R u120 Z2837 120),Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),Z2044,Z3246⟩,⟨⟨Z402,(R Z4130 u60 60),Z402,Z402⟩,(R (R Z1364 u28 28) u59 59),Z2365,Z3514⟩,⟨Z671,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3756⟩,⟨Z945,(R (R Z1865 u108 108) u116 116),(R u120 Z2905 120),Z3924⟩⟩,⟨⟨⟨Z164,Z4045,Z164,Z164⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R Z3313 u96 96)⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4148,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,Z1429,Z2390,Z3572⟩,⟨(R u79 Z771 79),Z1728,(R (R Z2642 u116 116) u123 123),Z3789⟩,⟨Z983,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z3944⟩⟩⟩,⟨⟨⟨⟨Z35,Z3990,Z35,Z35⟩,(R Z1039 u116 116),Z1958,(R u121 Z3143 121)⟩,⟨⟨Z262,Z4085,Z262,Z262⟩,(R Z1229 u96 96),(R (R Z2220 u108 108) u123 123),Z3375⟩,⟨(R u79 Z550 79),Z1533,(R u79 Z2428 79),Z3641⟩,⟨(R u85 (R u65 Z868 65) 85),Z1787,(R u120 Z2792 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4012 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R u101 Z2000 101),(R Z3207 u122 122)⟩,⟨⟨(R u79 Z343 79),Z4106,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2333,Z3452⟩,⟨(R u74 Z603 74),Z1571,Z2485,Z3690⟩,⟨Z924,Z1817,(R u120 Z2841 120),Z3908⟩⟩,⟨⟨⟨Z146,(R Z4031 u60 60),Z146,Z146⟩,Z1128,Z2048,(R Z3262 u123 123)⟩,⟨⟨(R u1 Z417 1),Z4134,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1372,Z2369,Z3521⟩,⟨(R (R (R Z697 u10 10) u16 16) u30 30),Z1659,(R Z2592 u122 122),Z3762⟩,⟨Z957,(R (R Z1869 u108 108) u116 116),(R u120 Z2909 120),Z3930⟩⟩,⟨⟨⟨Z175,Z4051,Z175,Z175⟩,(R u85 Z1171 85),(R u121 (R u106 Z2100 106) 121),Z3321⟩,⟨⟨Z515,Z4153,Z515,Z515⟩,Z1440,(R Z2408 u15 15),Z3578⟩,⟨(R u79 Z775 79),Z1750,Z2700,Z3816⟩,⟨Z989,(R u37 Z1908 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3955,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1915 37),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z180,Z4057,Z180,Z180⟩,(R u32 Z1193 32),(R u106 (R u74 Z2161 74) 106),Z3327⟩,⟨⟨Z528,Z4160,Z528,Z528⟩,(R u21 Z1461 21),Z2414,Z3614⟩,⟨(R u79 Z810 79),(R u106 Z1755 106),(R u101 (R u85 Z2736 85) 101),Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3997,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1052 21),(R u37 Z1970 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z287,Z4090,Z287,Z287⟩,(R u57 Z1248 57),(R u37 Z2287 37),Z3424⟩,⟨(R u79 Z557 79),Z1546,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3654⟩,⟨Z895,Z1798,Z2798,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4017,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1086 21),Z2022,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4112,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u74 Z1326 74),Z2349,Z3500⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1596 79),(R u121 Z2516 121),Z3722⟩,⟨Z932,(R (R Z1839 u44 44) u52 52),Z2858,Z3916⟩⟩,⟨⟨⟨Z155,Z4037,Z155,Z155⟩,(R u21 Z1140 21),(R u120 Z2054 120),(R u120 Z3295 120)⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4140,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,(R Z1391 u123 123),Z2375,Z3546⟩,⟨(R u79 Z755 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u52 52) u59 59),Z3778⟩,⟨Z969,(R u101 Z1889 101),(R u57 Z2925 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3960,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1020,(R u101 Z1936 101),(R u57 Z3112 57)⟩,⟨⟨Z184,(R Z4062 u60 60),Z184,Z184⟩,Z1214,(R (R Z2193 u44 44) u59 59),Z3334⟩,⟨⟨(R u79 Z539 79),Z4167,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u85 Z1482 85),(R u79 Z2418 79),Z3618⟩,⟨(R Z829 u96 96),Z1765,Z2753,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4001,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u101 Z1986 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z295 u69 69),(R Z4098 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 Z1274 121),(R u101 Z2311 101),Z3432⟩,⟨(R (R (R Z586 u10 10) u16 16) u28 28),(R Z1552 u96 96),Z2464,Z3661⟩,⟨Z899,Z1808,Z2824,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4022,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R Z2034 u56 56),Z3240⟩,⟨⟨Z396,Z4126,Z396,Z396⟩,Z1341,Z2358,Z3509⟩,⟨(R u79 Z657 79),(R Z1601 u96 96),(R (R Z2563 u52 52) u58 58),Z3747⟩,⟨Z941,Z1848,(R u120 Z2894 120),Z3921⟩⟩,⟨⟨⟨Z159,Z4042,Z159,Z159⟩,(R u85 Z1156 85),Z2059,Z3302⟩,⟨⟨(R u106 (R u74 Z500 74) 106),(R Z4145 u60 60),(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,Z1423,Z2385,Z3568⟩,⟨(R u79 Z759 79),Z1712,Z2636,Z3784⟩,⟨Z979,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1036,(R u101 Z1940 101),(R u121 Z3132 121)⟩,⟨⟨Z188,Z4080,Z188,Z188⟩,(R u120 Z1221 120),Z2214,Z3341⟩,⟨(R u79 Z545 79),(R u85 Z1493 85),Z2425,Z3635⟩,⟨(R u21 (R u1 Z847 1) 21),Z1774,(R Z2777 u56 56),Z3873⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4007,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 Z1069 85),(R u101 Z1996 101),Z3204⟩,⟨⟨Z332,Z4102,Z332,Z332⟩,Z1288,Z2325,Z3437⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R u32 Z1558 32),(R Z2482 u108 108),Z3668⟩,⟨Z920,Z1813,(R u120 Z2838 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1110 85),(R u120 Z2045 120),(R Z3258 u123 123)⟩,⟨⟨Z403,Z4131,Z403,Z403⟩,(R (R Z1365 u28 28) u59 59),(R u106 Z2366 106),Z3515⟩,⟨(R (R (R Z692 u10 10) u16 16) u30 30),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z2588 u116 116) u122 122),Z3758⟩,⟨Z946,(R Z1866 u108 108),(R u120 (R Z2906 u116 116) 120),Z3926⟩⟩,⟨⟨⟨Z172,(R Z4047 u60 60),Z172,Z172⟩,(R u85 Z1168 85),(R u57 Z2083 57),Z3317⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4149,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,Z1430,Z2394,Z3574⟩,⟨(R u79 Z772 79),(R Z1734 u42 42),(R (R Z2644 u116 116) u123 123),Z3791⟩,⟨Z984,Z1905,(R u121 Z2942 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3991,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1040 u116 116),(R u37 Z1959 37),(R u121 Z3144 121)⟩,⟨⟨(R Z270 u5 5),Z4086,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1235,(R (R Z2221 u108 108) u123 123),Z3378⟩,⟨(R u79 Z551 79),Z1536,Z2429,Z3645⟩,⟨(R u85 (R u65 Z873 65) 85),Z1788,(R u120 Z2793 120),Z3877⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4013,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),Z2009,(R Z3209 u122 122)⟩,⟨⟨(R u79 Z344 79),Z4107,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z2339,Z3454⟩,⟨(R u74 Z605 74),(R Z1579 u15 15),(R Z2486 u108 108),Z3716⟩,⟨Z925,Z1818,(R u120 Z2842 120),Z3909⟩⟩,⟨⟨⟨Z149,Z4032,Z149,Z149⟩,Z1129,(R u120 Z2049 120),(R Z3263 u123 123)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4135,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1375,Z2370,Z3522⟩,⟨(R u74 Z698 74),(R u37 (R u1 Z1666 1) 37),(R (R Z2593 u116 116) u122 122),Z3763⟩,⟨Z959,(R (R Z1870 u108 108) u116 116),(R u120 (R Z2910 u116 116) 120),Z3931⟩⟩,⟨⟨⟨Z176,Z4052,Z176,Z176⟩,Z1180,(R u121 Z2102 121),Z3322⟩,⟨⟨Z516,(R Z4156 u60 60),Z516,Z516⟩,(R Z1441 u96 96),Z2409,Z3579⟩,⟨(R u79 Z776 79),Z1751,(R u37 (R u21 Z2710 21) 37),Z3817⟩,⟨Z990,(R u37 Z1909 37),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3956,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1932 101),Z3105⟩,⟨⟨Z181,Z4058,Z181,Z181⟩,(R u32 Z1196 32),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3328⟩,⟨⟨Z532,Z4161,Z532,Z532⟩,(R Z1470 u30 30),(R u79 Z2415 79),Z3615⟩,⟨(R u79 Z812 79),(R u106 Z1756 106),(R u101 (R u85 Z2742 85) 101),Z3830⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3998,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z288,Z4092,Z288,Z288⟩,(R u57 Z1251 57),(R u37 Z2291 37),Z3427⟩,⟨Z558,(R Z1547 u96 96),(R (R Z2459 u16 16) u64 64),Z3656⟩,⟨Z896,Z1799,Z2804,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),Z2024,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4113,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u74 Z1328 74),(R Z2351 u42 42),Z3501⟩,⟨(R u79 Z647 79),Z1597,Z2537,Z3724⟩,⟨Z933,(R (R Z1842 u44 44) u52 52),(R u120 Z2887 120),Z3917⟩⟩,⟨⟨⟨Z156,Z4038,Z156,Z156⟩,(R u21 Z1142 21),Z2055,Z3296⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4141,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,(R Z1392 u123 123),Z2379,Z3563⟩,⟨(R u79 Z756 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u52 52) u59 59),Z3780⟩,⟨Z970,(R u101 Z1890 101),(R u57 Z2926 57),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3981,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u101 Z1937 101),(R u57 Z3117 57)⟩,⟨⟨Z185,Z4063,Z185,Z185⟩,(R u120 Z1215 120),(R (R Z2194 u44 44) u59 59),Z3335⟩,⟨Z542,(R u85 Z1484 85),Z2420,Z3619⟩,⟨Z830,Z1770,Z2770,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1064 85),(R u101 Z1987 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4099,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1277 121),(R u101 Z2313 101),Z3433⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),Z1553,Z2465,Z3663⟩,⟨Z901,Z1809,(R Z2829 u56 56),Z3895⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),(R Z2035 u56 56),Z3241⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,Z1358,(R u106 Z2361 106),Z3510⟩,⟨(R u79 Z660 79),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R (R Z2565 u52 52) u58 58),Z3752⟩,⟨Z943,Z1851,(R u120 Z2899 120),Z3922⟩⟩,⟨⟨⟨Z160,Z4043,Z160,Z160⟩,(R u85 Z1157 85),Z2064,(R u120 Z3304 120)⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4146,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,Z1424,Z2387,Z3569⟩,⟨(R u79 Z760 79),Z1724,Z2639,Z3786⟩,⟨Z980,(R u101 Z1896 101),(R u121 Z2939 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3985,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1037 u116 116),(R u101 Z1941 101),(R u121 Z3137 121)⟩,⟨⟨Z191,Z4083,Z191,Z191⟩,(R u120 Z1224 120),(R (R Z2217 u108 108) u123 123),Z3351⟩,⟨Z547,Z1496,(R u79 Z2426 79),Z3637⟩,⟨(R u21 (R u1 Z849 1) 21),Z1782,(R u120 Z2790 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4008,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),(R u101 Z1997 101),(R Z3205 u122 122)⟩,⟨⟨(R u79 Z334 79),Z4104,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2329,Z3439⟩,⟨(R u74 Z594 74),(R u32 Z1560 32),(R Z2483 u108 108),Z3670⟩,⟨Z921,Z1814,(R u120 Z2839 120),Z3902⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,(R u85 Z1111 85),Z2046,(R Z3259 u123 123)⟩,⟨⟨Z404,Z4132,Z404,Z404⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2367 106),Z3517⟩,⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2589 u116 116) u122 122),Z3759⟩,⟨Z954,(R Z1867 u116 116),(R u120 (R Z2907 u116 116) 120),Z3927⟩⟩,⟨⟨⟨Z173,Z4048,Z173,Z173⟩,(R u85 Z1169 85),(R u121 (R u106 Z2093 106) 121),Z3318⟩,⟨⟨(R u74 Z506 74),(R Z4151 u60 60),(R u74 Z506 74),(R u74 Z506 74)⟩,Z1435,Z2399,Z3575⟩,⟨(R u79 Z773 79),(R Z1737 u42 42),(R (R Z2645 u116 116) u123 123),Z3792⟩,⟨Z985,(R u37 Z1906 37),(R u121 Z2943 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3992,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1041 u116 116),(R u37 Z1960 37),(R u121 Z3150 121)⟩,⟨⟨Z284,Z4087,Z284,Z284⟩,(R u57 Z1239 57),(R Z2222 u123 123),Z3388⟩,⟨Z554,Z1543,Z2435,Z3649⟩,⟨(R u85 (R u65 Z875 65) 85),Z1791,(R u120 Z2794 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4014,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1079 21),Z2011,(R Z3210 u122 122)⟩,⟨⟨(R Z349 u69 69),Z4108,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1316,Z2343,Z3456⟩,⟨Z608,(R u79 Z1591 79),(R Z2487 u108 108),Z3718⟩,⟨Z927,Z1819,Z2849,Z3910⟩⟩,⟨⟨⟨Z150,Z4033,Z150,Z150⟩,(R u21 Z1130 21),Z2050,Z3291⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4136,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1384,(R u106 Z2372 106),Z3524⟩,⟨Z701,(R u37 (R u1 Z1672 1) 37),Z2594,Z3764⟩,⟨Z962,(R u37 Z1873 37),(R u120 (R Z2911 u116 116) 120),Z3932⟩⟩,⟨⟨⟨Z177,Z4053,Z177,Z177⟩,Z1182,(R u121 Z2106 121),Z3323⟩,⟨⟨Z520,(R Z4157 u60 60),Z520,Z520⟩,(R Z1442 u96 96),Z2411,Z3589⟩,⟨(R u79 Z805 79),(R u106 Z1752 106),(R u37 (R u21 Z2716 21) 37),Z3820⟩,⟨Z1001,(R u37 Z1910 37),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
