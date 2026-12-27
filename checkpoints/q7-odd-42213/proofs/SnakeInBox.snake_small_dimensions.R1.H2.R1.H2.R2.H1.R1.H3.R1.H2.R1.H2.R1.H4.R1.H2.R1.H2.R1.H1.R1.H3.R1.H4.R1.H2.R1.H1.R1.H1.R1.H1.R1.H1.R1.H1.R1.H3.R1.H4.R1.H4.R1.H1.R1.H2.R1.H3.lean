import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s2652720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201423896) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 565315) (lf 1117020816129425576)) (node (node (lf 10268778631) (lf 136352327729216) (lf 10268778631) (lf 10268778631)) (lf 7315365933) (lf 1794255) (lf 1126035161941164210)) (node (lf 10182981044251920580612) (lf 12148170899) (lf 46734747664404) (lf 3326217)) (node (lf 14832328845) (lf 35738222026805) (lf 1135028616763703500) (lf 3342663))) (node (node (node (lf 1089541) (lf 14362001443) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 15369674949) (lf 7315497005)) (node (node (lf 13758505101) (lf 16643981379) (lf 13758505101) (lf 13758505101)) (lf 7449468967) (lf 15906513101) (lf 1024123)) (node (lf 14295670933) (lf 846777897163571364) (lf 47834259308566) (lf 3178785)) (node (lf 104463940632718) (lf 16980091067) (lf 106993846205060452603936802) (lf 3293533))) (node (node (node (lf 7231862348606289805445) (lf 11274838056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222821) (lf 14430036103) (lf 7449927759)) (node (node (lf 2951695242168969035784) (lf 15772336214) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416622121) (lf 16040714439) (lf 563017030879117372)) (node (lf 14429659287) (lf 1107989973884518550) (lf 136903762043033) (lf 3162411)) (node (lf 12953329809) (lf 12953575611) (lf 1044961022799544484) (lf 3252619))) (node (node (node (lf 11208417415) (lf 12080382004) (lf 11208417415) (lf 11208417415)) (lf 10994736881380318609442) (lf 972891882010476680) (lf 1007699)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 6107603027) (lf 17249042624)) (node (lf 17593863929864) (lf 136902151184537) (lf 68725987057755) (lf 3277117)) (node (lf 55528088969221) (lf 106115691323553) (lf 131407143297191) (lf 9664552976)))) (node (node (node (node (lf 548871) (lf 11274616867) (lf 548871) (lf 548871)) (lf 8412526037914533249156) (lf 1614019) (lf 876643)) (node (node (lf 9731907717) (lf 14362001475) (lf 9731907717) (lf 9731907717)) (lf 12684992677) (lf 1053962173398220994) (lf 16577781975)) (node (lf 117108257235091) (lf 33538661834789) (lf 121510330785941) (lf 3178773)) (node (lf 990895282853200020) (lf 68723839311925) (lf 794711) (lf 3260747))) (node (node (node (lf 2483134469) (lf 15301640227) (lf 2483134469) (lf 2483134469)) (lf 1384489) (lf 125908377182341) (lf 139104127590605)) (node (node (lf 9731956871) (lf 117661971955796) (lf 9731956871) (lf 9731956871)) (lf 11879702695) (lf 15906611405) (lf 1007675)) (node (lf 47830433718291) (lf 846777897163456660) (lf 118211661586583) (lf 3178789)) (node (lf 53330676293657) (lf 12953559213) (lf 59930162520133) (lf 3293535))) (node (node (node (lf 2617319431) (lf 11275075624) (lf 2617319431) (lf 2617319431)) (lf 6789194545579406164104) (lf 8486466157489704943750) (lf 131407344877742)) (node (node (lf 7674566190327676371080) (lf 15435874400) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719377) (lf 1712209) (lf 139104127525053)) (node (lf 1237127) (lf 16711622837) (lf 16711884953) (lf 3309867)) (node (lf 319523) (lf 1564859) (lf 61029808365639) (lf 9663963152))) (node (node (node (lf 1122313) (lf 15772057652) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 1044953874766004360) (lf 679987)) (node (node (lf 14161207443) (lf 16912449643) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 102157552558725185994768402) (lf 3195139)) (node (lf 7969822190145161576596) (lf 8254890043) (lf 68725987057741) (lf 3211583)) (node (lf 88253503491431971867082756) (lf 106115557105825) (lf 9076870068535266164902) (lf 10200834072)))) (node (node (node (node (lf 1335429) (lf 12885426211) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 1613893) (lf 1925347)) (node (node (lf 10268844169) (lf 15301640259) (lf 10268844169) (lf 10268844169)) (lf 15906218125) (lf 7315529805) (lf 141303956185273)) (node (lf 10268876933) (lf 32988906012708) (lf 990910679573217476) (lf 3326229)) (node (lf 10403111055) (lf 11658900736126696767532) (lf 1576312652178309198) (lf 3211601))) (node (node (node (lf 10000343173) (lf 1925155) (lf 10000343173) (lf 10000343173)) (lf 26391030841380) (lf 56630687883271) (lf 1067481769849749676)) (node (node (lf 13892722831) (lf 14227955796) (lf 13892722831) (lf 13892722831)) (lf 12819226791) (lf 5436465223) (lf 2072701)) (node (lf 10268893331) (lf 12013854871) (lf 9076770979996205891734) (lf 3309861)) (node (lf 1319065) (lf 139100905971885) (lf 59380406698052) (lf 3228003))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123400) (lf 14564253833) (lf 7449747505)) (node (node (lf 7674638256168252833928) (lf 16912449632) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 53331750395921) (lf 1139548160517701820)) (node (lf 1253401) (lf 12416524441) (lf 1007707) (lf 3260721)) (node (lf 1368227) (lf 35738356260897) (lf 60480052543558) (lf 105562780467216))) (node (node (node (lf 22541666164741) (lf 13087801408) (lf 22541666164741) (lf 22541666164741)) (lf 1532067) (lf 745551) (lf 2023635)) (node (lf 29138736029715) (lf 864788446912544912) (lf 14698602707) (lf 3293443)) (node (lf 155037179535378) (lf 12819341499) (lf 12839492372788973043788) (lf 3227973)) (node (lf 95119098552453) (lf 141300197630113) (lf 128108608659625) (lf 105563317338136)))) (node (node (node (node (lf 1597575) (lf 1335363) (lf 1597575) (lf 1597575)) (lf 10847144907794593103878) (lf 11953940561512599404548) (lf 7315693645)) (node (node (lf 1206988890464952324) (lf 876611) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 4228259887) (lf 6241755149) (lf 1153058410315055288)) (node (lf 117108257235077) (lf 103915996995749) (lf 990910679573102740) (lf 3293463)) (node (lf 87971266216078) (lf 12953559227) (lf 53332555735073) (lf 3227987))) (node (node (node (lf 13221601413) (lf 16912449571) (lf 13221601413) (lf 13221601413)) (lf 97318121824421) (lf 14430101703) (lf 7449927759)) (node (node (lf 44533509529617) (lf 14362083414) (lf 44533509529617) (lf 44533509529617)) (lf 16040583343) (lf 7449731143) (lf 68727664902236)) (node (lf 1253527) (lf 1107989974287270054) (lf 136903762043093) (lf 3227943)) (node (lf 12953329817) (lf 4362592315) (lf 128108474179749) (lf 3260781))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 876589) (lf 15638143185) (lf 60480387940400)) (node (node (lf 5570207763) (lf 136354743648356) (lf 5570207763) (lf 5570207763)) (lf 3288670225) (lf 14027432081) (lf 909375)) (node (lf 18143619751945) (lf 106115288703129) (lf 16846119067) (lf 3277107)) (node (lf 29140078370853) (lf 35738289143840) (lf 495452590436827174) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 125357211287616) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 1679555) (lf 2056371)) (node (lf 46730922074117) (lf 3959840787) (lf 46734814781461) (lf 3178761)) (node (lf 12550627475) (lf 12550824091) (lf 139103053717709) (lf 3162439)) (node (lf 125905424130181) (lf 9445602264933595480224) (lf 16712016101) (lf 117657945423896))))) (node (node (node (node (node (lf 155653) (lf 15771828248) (lf 155653) (lf 155653)) (lf 6641602578041397330052) (lf 581699) (lf 1925227)) (node (node (lf 11342520455) (lf 138551351017536) (lf 11342520455) (lf 11342520455)) (lf 11879686309) (lf 1925327) (lf 16712130791)) (node (lf 10182981059645083369476) (lf 1532083) (lf 50583239688212) (lf 3195149)) (node (lf 14832607373) (lf 68723839311931) (lf 6510305367) (lf 3162443))) (node (node (node (lf 1409359877) (lf 14362632278) (lf 1409359877) (lf 1409359877)) (lf 15503581351) (lf 14295801989) (lf 68726792429645)) (node (node (lf 918828891648401540) (lf 16644595832) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243471) (lf 14832738501) (lf 8389615707)) (node (lf 117110136283269) (lf 846777897163571348) (lf 119311441748167) (lf 3211553)) (node (lf 1318945) (lf 106115557138605) (lf 15504023779) (lf 3342685))) (node (node (node (lf 1105927) (lf 13087604776) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 15503777927) (lf 7449927727)) (node (node (lf 97316511015053) (lf 136353804124246) (lf 97316511015053) (lf 97316511015053)) (lf 26941189333009) (lf 13893165199) (lf 68726725247036)) (node (lf 1237139) (lf 12953526453) (lf 16711885013) (lf 3195179)) (node (lf 106113677861009) (lf 12953575599) (lf 1062975421309026468) (lf 3187075))) (node (node (node (lf 13355901063) (lf 125356405981236) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 1044949476048404616) (lf 1007667)) (node (node (lf 14161191059) (lf 138553901154406) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 5704933395) (lf 17249009856)) (node (lf 101715094446217) (lf 9150449853405299277976) (lf 68725718605909) (lf 3309885)) (node (lf 29140078338053) (lf 141300197744817) (lf 9076870068535266394310) (lf 15771762704)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275624488) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113556504708) (lf 1630403) (lf 1007723)) (node (node (lf 92919001325701) (lf 14362894422) (lf 92919001325701) (lf 92919001325701)) (lf 11611185293) (lf 1679437) (lf 2023655)) (node (lf 12147925139) (lf 33538661834773) (lf 117112149942421) (lf 3227925)) (node (lf 990895282853200012) (lf 68723839311917) (lf 794703) (lf 3293515))) (node (node (node (lf 2483200005) (lf 15302156388) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 8412670172895966150788) (lf 139104127590573)) (node (node (lf 96216999387271) (lf 14227865684) (lf 96216999387271) (lf 96216999387271)) (lf 12819243183) (lf 15906480269) (lf 16980599003)) (node (lf 47830433718279) (lf 12416606375) (lf 1108004270019068102) (lf 3195173)) (node (lf 53330676293649) (lf 139101174472877) (lf 59930162520101) (lf 3318163))) (node (node (node (lf 4764803079) (lf 125355600674856) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034123428) (lf 14564253893) (lf 131407344681134)) (node (node (lf 7674638247921714299016) (lf 876640) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605737) (lf 6510223439) (lf 1153060609606910172)) (node (lf 14429642887) (lf 12953526441) (lf 761947) (lf 3326251)) (node (lf 417827) (lf 1564847) (lf 61029808365607) (lf 10939924496))) (node (node (node (lf 13745036271623) (lf 136351522422836) (lf 13745036271623) (lf 13745036271623)) (lf 1433763) (lf 647245) (lf 67076786634802)) (node (node (lf 14161240211) (lf 16913358972) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 14430150867) (lf 3227907)) (node (lf 7969822186296669536392) (lf 4228341811) (lf 68725718556749) (lf 3277119)) (node (lf 88255274378863047984037892) (lf 141300197728433) (lf 9076870067985174806694) (lf 10939990040)))) (node (node (node (node (lf 1597573) (lf 12886237248) (lf 1597573) (lf 1597573)) (lf 56627600613383) (lf 55531042086981) (lf 2056427)) (node (node (lf 11342585993) (lf 15302418532) (lf 11342585993) (lf 11342585993)) (lf 8707709976289488437388) (lf 6241755205) (lf 141303956054201)) (node (lf 12147957909) (lf 32988906012692) (lf 990910679573217428) (lf 3211543)) (node (lf 12819062935) (lf 11658900734477227950124) (lf 6510321745) (lf 3244369))) (node (node (node (lf 11074084997) (lf 1335403) (lf 11074084997) (lf 11074084997)) (lf 22542538801160) (lf 12027736550504854511682) (lf 1135037413930401964)) (node (node (lf 13892706439) (lf 15772319828) (lf 13892706439) (lf 13892706439)) (lf 11745419407) (lf 663631) (lf 68727732019293)) (node (lf 10268893331) (lf 12819161239) (lf 1108004270018969750) (lf 3326245)) (node (lf 1319057) (lf 16980091061) (lf 59380406698020) (lf 3309923))) (node (node (node (lf 4765048839) (lf 136350717116456) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034107016) (lf 14564335813) (lf 7315529777)) (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 4362477613) (lf 6510223377) (lf 1153060608667254972)) (node (lf 18143619768341) (lf 16711622825) (lf 14832853203) (lf 3309873)) (node (lf 1466531) (lf 35738356162593) (lf 60480052543526) (lf 9664225296))) (node (node (node (lf 22541666230281) (lf 116561118134336) (lf 22541666230281) (lf 22541666230281)) (lf 1053944579064430754) (lf 745539) (lf 2023603)) (node (lf 46730922074131) (lf 1466419) (lf 14430134419) (lf 3318163)) (node (lf 1269907) (lf 16845873339) (lf 139103053766869) (lf 3260741)) (node (lf 125905692598437) (lf 7121298999747529801888) (lf 16712016103) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 11745435815) (lf 14295867589) (lf 7315693613)) (node (node (lf 9731940485) (lf 1925187) (lf 9731940485) (lf 9731940485)) (lf 3288719375) (lf 3984911095072614285324) (lf 1121531562716496056)) (node (lf 117110136316053) (lf 103916265447589) (lf 1761367) (lf 3326231)) (node (lf 104464343318678) (lf 139101174472891) (lf 53332488618016) (lf 3277139))) (node (node (node (lf 11074183301) (lf 16912769148) (lf 11074183301) (lf 11074183301)) (lf 101716168335525) (lf 15503843527) (lf 7449927727)) (node (node (lf 2951623176328392572936) (lf 125358687682646) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16040452239) (lf 909391) (lf 68727664902204)) (node (lf 14429659287) (lf 1107989974287270038) (lf 119311441764505) (lf 3260711)) (node (lf 12953329809) (lf 4362592303) (lf 130307497435301) (lf 3309933))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 483375) (lf 14564335753) (lf 7382630448)) (node (node (lf 3422740499) (lf 138553766936676) (lf 3422740499) (lf 3422740499)) (lf 4362477585) (lf 114912791199888) (lf 8188182590)) (node (lf 17593863946260) (lf 101716973658265) (lf 1126020867820241050) (lf 3309875)) (node (lf 55528357437477) (lf 35738289045536) (lf 131407277777063) (lf 9664462864))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 7315267629) (lf 1794253) (lf 1859795)) (node (lf 46732801155093) (lf 11289668610479358230546) (lf 51132995510293) (lf 3211529)) (node (lf 10805797013) (lf 16845856923) (lf 14832804045) (lf 3211591)) (node (lf 99517413499013) (lf 9445602264933327044768) (lf 136904835899561) (lf 10201333784))))) (node (node (node (node (node (lf 548869) (lf 136349643374616) (lf 548869) (lf 548869)) (lf 8412526040113757855906) (lf 680003) (lf 893035)) (node (node (lf 84122371432581) (lf 14227767363) (lf 84122371432581) (lf 84122371432581)) (lf 11879686285) (lf 1794243) (lf 16712130775)) (node (lf 10268876947) (lf 1466515) (lf 119311307530437) (lf 3162383)) (node (lf 846764701211852940) (lf 68723570860085) (lf 794715) (lf 3195211))) (node (node (node (lf 2483101701) (lf 786467) (lf 2483101701) (lf 2483101701)) (lf 15503515783) (lf 15369543813) (lf 68726792429613)) (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (lf 7449600047) (lf 15906480325) (lf 8389615675)) (node (lf 7822230218758660702340) (lf 828761849185206420) (lf 119311441748119) (lf 3244321)) (node (lf 35736342700049) (lf 12953559221) (lf 8634112179769926238370) (lf 3211615))) (node (node (node (lf 1006706695) (lf 116559507521576) (lf 1006706695) (lf 1006706695)) (lf 101716705222793) (lf 118211393151111) (lf 131407143362735)) (node (node (lf 97316511015049) (lf 138552827412566) (lf 97316511015049) (lf 97316511015049)) (lf 3288719401) (lf 16040714383) (lf 141304224768237)) (node (lf 14429642899) (lf 12416622761) (lf 14564368537) (lf 3244331)) (node (lf 1335331) (lf 1581247) (lf 1062977070777794724) (lf 3219847))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 1417379) (lf 1044953874094915720) (lf 811091)) (node (node (lf 10403111059) (lf 16643981419) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 6107619411) (lf 3162371)) (node (lf 6789122479188201341064) (lf 4228358203) (lf 53332555767885) (lf 3326269)) (node (lf 55528894341157) (lf 141300197744801) (lf 9076870068535266394278) (lf 136349106503696)))) (node (node (node (node (lf 1106053) (lf 12080021539) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1728707) (lf 1941739)) (node (node (lf 10268778629) (lf 786499) (lf 10268778629) (lf 10268778629)) (lf 15906218149) (lf 5436448837) (lf 2023639)) (node (lf 14295408787) (lf 29140480991253) (lf 121510599237781) (lf 3277077)) (node (lf 990895282450497676) (lf 68723570810925) (lf 745559) (lf 3342667))) (node (node (node (lf 4630683653) (lf 15435874339) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 1630279) (lf 130307497500845)) (node (node (lf 113809185431687) (lf 125358553464916) (lf 113809185431687) (lf 113809185431687)) (lf 11879702671) (lf 8707854109071898083468) (lf 16980598971)) (node (lf 1252013892092182534) (lf 12819308711) (lf 972895731106496662) (lf 3227941)) (node (lf 1297089471455625232) (lf 16980123837) (lf 55531981545509) (lf 3342687))) (node (node (node (lf 1543626759) (lf 126455112319016) (lf 1543626759) (lf 1543626759)) (lf 8560081976655523119240) (lf 13356277897) (lf 7449976913)) (node (node (lf 7674638256168252850316) (lf 1925216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941055115281) (lf 5436465169) (lf 1153060609606910140)) (node (lf 1761431) (lf 12953526425) (lf 8255152219) (lf 3178801)) (node (lf 811043) (lf 1581121) (lf 56631493189671) (lf 92368640737296))) (node (node (node (lf 22541666164743) (lf 138550545711156) (lf 22541666164743) (lf 22541666164743)) (lf 1532079) (lf 630851) (lf 2056439)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 864788446912544936) (lf 14698586323) (lf 3252619)) (node (lf 7969822190145161576584) (lf 8254906427) (lf 12839366271999406669900) (lf 3350935)) (node (lf 88255274414894044026257412) (lf 141300197695665) (lf 136904835916005) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 10846892702916925472774) (lf 55531042021381) (lf 1941613)) (node (node (lf 11342651529) (lf 15435874371) (lf 11342651529) (lf 11342651529)) (lf 1433647) (lf 7315497029) (lf 1153058410315186392)) (node (lf 14295441557) (lf 29140413874196) (lf 972894631594852500) (lf 3227927)) (node (lf 12819062927) (lf 11658900736126696718380) (lf 6510321697) (lf 3293521))) (node (node (node (lf 13221568645) (lf 1925283) (lf 13221568645) (lf 13221568645)) (lf 26391030841352) (lf 12027664488512300269574) (lf 1957999)) (node (node (lf 927837190414786694) (lf 136353669906516) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 7449747535) (lf 68727731888189)) (node (lf 118207768879251) (lf 16577257623) (lf 1108003719927611542) (lf 3162407)) (node (lf 1581217) (lf 16980091053) (lf 55531914428452) (lf 3342691))) (node (node (node (lf 2582715319200744800263) (lf 138549740404776) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 385069) (lf 15638143173) (lf 7382859856)) (node (node (lf 1543675923) (lf 15301697636) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 12396644407632502292496) (lf 1007727)) (node (lf 13745439023113) (lf 16711622809) (lf 14832853147) (lf 3162419)) (node (lf 1859747) (lf 35738221944865) (lf 56631426072614) (lf 13087408144))) (node (node (node (lf 9739988966106397196292) (lf 117660629778496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1417261) (lf 12175328519692063703106) (lf 2056419)) (node (lf 46732801122323) (lf 3959857203) (lf 8043744303020015894674) (lf 3326211)) (node (lf 1532059) (lf 12819325083) (lf 14832853205) (lf 3293509)) (node (lf 99517145063557) (lf 9445602264933595545776) (lf 136904835915945) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 14227767331) (lf 1597587) (lf 1597587)) (lf 11342766215) (lf 15369609413) (lf 8389501005)) (node (node (lf 95117487743109) (lf 1597547) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 14027432133) (lf 1153058409375531192)) (node (lf 12147925125) (lf 101716973625493) (lf 5839151175) (lf 3277083)) (node (lf 104464343318670) (lf 12685107381) (lf 1859683) (lf 3178845))) (node (node (node (lf 13221666949) (lf 98967321215016) (lf 13221666949) (lf 13221666949)) (lf 128104984289447) (lf 13893165191) (lf 909391)) (node (node (lf 2951695233922430500872) (lf 126458199326806) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 8781505959783715618958) (lf 14027448519) (lf 68727664771132)) (node (lf 10268893319) (lf 1107986675349635222) (lf 16711885015) (lf 3309863)) (node (lf 10805780625) (lf 1432179870104240174) (lf 1062977070778040516) (lf 3342701))) (node (node (node (lf 11208351879) (lf 116560312827956) (lf 11208351879) (lf 11208351879)) (lf 876591) (lf 15638143113) (lf 7248412720)) (node (node (lf 5570224147) (lf 15435915366) (lf 5570224147) (lf 5570224147)) (lf 91880723694654925561987088) (lf 1728595) (lf 141304224751809)) (node (lf 13745371906056) (lf 106115288604825) (lf 1810525) (lf 3326259)) (node (lf 29139809902597) (lf 35738154827808) (lf 128108608413863) (lf 125353990062096))) (node (node (node (lf 9731907719) (lf 12885778496) (lf 9731907719) (lf 9731907719)) (lf 4094009381) (lf 1925325) (lf 1859763)) (node (lf 46732801122309) (lf 1482931) (lf 50583239802948) (lf 3227913)) (node (lf 12684894363) (lf 9224227824150620029082) (lf 16980353237) (lf 3227975)) (node (lf 125906229502117) (lf 9445602263833815416992) (lf 15638241449) (lf 125354526933016))))) (node (node (node (node (node (lf 155655) (lf 138548666662936) (lf 155655) (lf 155655)) (lf 8412490009117514285188) (lf 811075) (lf 909419)) (node (node (lf 92918464454789) (lf 14228676692) (lf 92918464454789) (lf 92918464454789)) (lf 15906250925) (lf 1925339) (lf 2040055)) (node (lf 99516071190675) (lf 1482805) (lf 119311307530389) (lf 3211535)) (node (lf 990879889287708812) (lf 35738221977645) (lf 6510272591) (lf 3244363))) (node (node (node (lf 4630585349) (lf 1335392) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 125908377247941) (lf 110016824868412175078228012)) (node (node (lf 1216014783430656015) (lf 16913031292) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 4058562945784431820814) (lf 13758931085) (lf 1007707)) (node (lf 1237015) (lf 846776247694688404) (lf 119311441649815) (lf 3326241)) (node (lf 53328528744465) (lf 139101174472885) (lf 1876069) (lf 3244383))) (node (node (node (lf 1543577607) (lf 117659019165736) (lf 1543577607) (lf 1543577607)) (lf 128105521225897) (lf 127008023044231) (lf 131407344877774)) (node (node (lf 6493974569610265067656) (lf 15301640288) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4362477615) (lf 1071971074416623758) (lf 141304224653533)) (node (lf 14429642899) (lf 12416622745) (lf 136903762026649) (lf 3260715)) (node (lf 303139) (lf 12953575599) (lf 1892455) (lf 83572547584016))) (node (node (node (lf 7305658333200028598407) (lf 12080472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532077) (lf 1044953874766020744) (lf 811059)) (node (node (lf 12013723795) (lf 16644923512) (lf 12013723795) (lf 12013723795)) (lf 97318390276241) (lf 5839151123) (lf 3187075)) (node (lf 7969714099905612644488) (lf 4094124083) (lf 68725987057749) (lf 3162431)) (node (lf 55528894275589) (lf 106115557171377) (lf 9076843046387410583718) (lf 138548129792016)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (lf 25841275035655) (lf 1859779) (lf 1958123)) (node (node (lf 11342520453) (lf 1597536) (lf 11342520453) (lf 11342520453)) (lf 15906349229) (lf 6241787981) (lf 2039929)) (node (lf 117110136283283) (lf 33538661720085) (lf 121510330671253) (lf 3293461)) (node (lf 990895282853150860) (lf 11658630518499585720364) (lf 712783) (lf 3178833))) (node (node (node (lf 4630814725) (lf 15436374118) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 56630687948871) (lf 139104127393965)) (node (node (lf 11745239183) (lf 126458065109076) (lf 11745239183) (lf 11745239183)) (lf 16040468655) (lf 1695823) (lf 1135045110511911098)) (node (lf 1252047976952643590) (lf 12416508055) (lf 1108004270019068054) (lf 3260709)) (node (lf 1297089473536073744) (lf 12685058221) (lf 59930162274341) (lf 3162467))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 8560118005452542083208) (lf 14564335815) (lf 7449976881)) (node (node (lf 7674638256168252850312) (lf 16643981408) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288703017) (lf 6510223437) (lf 1153060609606779068)) (node (lf 14429642887) (lf 16711688377) (lf 745555) (lf 3211569)) (node (lf 1351843) (lf 35738356260913) (lf 61029808136231) (lf 98965710602256))) (node (node (node (lf 13745036271621) (lf 12885450816) (lf 13745036271621) (lf 13745036271621)) (lf 1925295) (lf 745549) (lf 2023651)) (node (lf 1220629) (lf 797232803100295312) (lf 14295916691) (lf 3260675)) (node (lf 7969822190145161560200) (lf 4501284810151336230938) (lf 12839492374438441861196) (lf 3178821)) (node (lf 99517413531813) (lf 141300197695649) (lf 15638257893) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 1597475) (lf 1335431) (lf 1335431)) (lf 10847144907794660253730) (lf 11953868503918561476612) (lf 8389501029)) (node (node (lf 1155085) (lf 15436636262) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 7315628109) (lf 1153058410315186360)) (node (lf 99516071190661) (lf 32988905898004) (lf 990909030104334484) (lf 3277079)) (node (lf 855771900466610318) (lf 106115557187765) (lf 6510223393) (lf 3162451))) (node (node (node (lf 11074117765) (lf 16644333688) (lf 11074117765) (lf 11074117765)) (lf 26391030824968) (lf 12027736546106338197510) (lf 909415)) (node (node (lf 1187857) (lf 138552693194836) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 647239) (lf 68726792364093)) (node (lf 10268893319) (lf 855785096216887446) (lf 14564384981) (lf 3211559)) (node (lf 10805780625) (lf 1564735) (lf 59380406452260) (lf 3178861))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (lf 483373) (lf 14564237449) (lf 7382859824)) (node (node (lf 3422724115) (lf 15772450916) (lf 3422724115) (lf 3422724115)) (lf 4362477609) (lf 14027448465) (lf 1007679)) (node (lf 18143619768329) (lf 106115288703145) (lf 14698569883) (lf 3227955)) (node (lf 1351717) (lf 35738289143856) (lf 60480052314150) (lf 116557896908816))) (node (node (node (lf 9740061023700435124228) (lf 12885688384) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288703013) (lf 1695949) (lf 2056403)) (node (lf 29138736029701) (lf 3557187603) (lf 1744981) (lf 3350935)) (node (lf 1794203) (lf 16845889723) (lf 16980353243) (lf 3342661)) (node (lf 125906229469349) (lf 9445602264933595545760) (lf 15638257833) (lf 116558433779736)))) (node (node (node (node (lf 873787397950718084) (lf 14228414548) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503532199) (lf 13758931077) (lf 8389500973)) (node (node (lf 11611021453) (lf 1925315) (lf 11611021453) (lf 11611021453)) (lf 4228243495) (lf 14832771277) (lf 2056315)) (node (lf 14295408773) (lf 103915996881045) (lf 5839052823) (lf 3326235)) (node (lf 104464343285902) (lf 139100906021045) (lf 6913040483) (lf 3277149))) (node (node (node (lf 13221798021) (lf 105564391079976) (lf 13221798021) (lf 13221798021)) (lf 128105521160359) (lf 15503909063) (lf 909359)) (node (node (lf 2951695242168969052168) (lf 14362173526) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 1450033) (lf 16040730831) (lf 563017030879117372)) (node (lf 118207768879239) (lf 1107989974287171734) (lf 14564384921) (lf 3326247)) (node (lf 12953329817) (lf 12953575611) (lf 1062977070778040484) (lf 3285391))) (node (node (node (lf 13355835527) (lf 117659824472116) (lf 13355835527) (lf 13355835527)) (lf 876603) (lf 1044953874766020804) (lf 1007715)) (node (node (lf 10134659219) (lf 15772467302) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 5839167571) (lf 17249042680)) (node (lf 17593863946248) (lf 136902151184553) (lf 53332555817045) (lf 3178813)) (node (lf 55528894308389) (lf 141300197744825) (lf 127008828350631) (lf 126453501706256))) (node (node (node (lf 92919001325703) (lf 15772155968) (lf 92919001325703) (lf 92919001325703)) (lf 7315234853) (lf 1695939) (lf 1728691)) (node (lf 10182836929063844724740) (lf 12550840499) (lf 50583239802900) (lf 3293449)) (node (lf 14832328853) (lf 1548349) (lf 16980353229) (lf 3293511)) (node (lf 125905692565637) (lf 1597507) (lf 16712016041) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcfa477c57d0da1 0xca219bc3370ce6 0xcfe08e81fb075e 0xca2478c2fd0675) (w 0x13f2479c11d03ea 0x28a47ac6b90cc2 0x3ec18944a7894e 0xe941ac832291ef)) (q (w 0x1b4038800a91f3 0x19cc33e85e491f7 0x23fe31b86da91fb 0x144c01e810d003d) (w 0x19dc28949018a22 0x13fa482c6cb1207 0x42c0c2490789be 0x4dc00f490982e6))) (q (q (w 0x19c4299490b8262 0x108c28a452d8a5a 0x1cea486c1230a67 0x1b7443b473b8f7e) (w 0xd6441f490f91a2 0xf1c139491186b6 0x6e40b643c78782 0x24562cf85d09227)) (q (w 0x245e435854310b9 0x24662a485451169 0x246440285430fed 0x246e3e287849233) (w 0x244a3dcc7bf0f71 0x1514455491d86ba 0x212448e8876923f 0x1a762ff869c923b)))) (q (q (q (w 0x248641f85fd10f1 0x20fa491c5fd0b79 0x1fc2492c34d06a2 0x249649287ed0696) (w 0x10fc344821f0bcd 0x249e43a883f10f6 0xcea494c43f0bcd 0x17dc43d492b8d1a)) (q (w 0x14c2493c83f124e 0x106c288492d887e 0x24c626f8500925f 0x14b2499c6a10db5) (w 0x1ab41be49358882 0x24e6389812c926f 0x9ca49dc1b102c9 0xedc1ed493d85ca))) (q (q (w 0x157430a86d0927f 0x17fc343869a9283 0x1bce37987189287 0x244442b835d1079) (w 0x244621088628e33 0x1e2a4a2c6370cb5 0x98423a87490f56 0x252610e833c928f)) (q (w 0x43e08783010645 0x1d2a4a5c441003d 0x1a6a3a5c2610dee 0x87419b494d8d0a) (w 0xc1419d494f878a 0x254e33385b492a3 0x9ca4aac3b30d9d 0x6c40b349578d5a))))) (q (q (q (q (w 0x1c563e0871492b3 0x256e089811510b9 0x12224aec57d0a25 0xc8a4afc5750af6) (w 0x1bdc38d496185fa 0x258e14182728e37 0x228e41b88a3003d 0x230a4b2c351109d)) (q (w 0x14c24b3c53f0a92 0x1a2c2f449698882 0xc8a4b6c21f12d7 0x4844b7c2fd0766) (w 0x252e205894a92e3 0x1b4a4b9c67f0a61 0x19fc19e49758c2a 0x15dc24449778ce2))) (q (q (w 0x25ee334850092f3 0x9423a4c74904c1 0x242a4bec5f70442 0x242e09d88231116) (w 0x74c4bfc68d0679 0x257c480498183a2 0x257e0ef83169203 0x15ec20d811f0a31)) (q (w 0x13b42778489003e 0x2440b349019202 0x261635086bc9307 0x261e264806908d1) (w 0x18544c4c6a10d75 0xd541a487ee9317 0x263e0ef8310931b 0x17024c8c11102dd)))) (q (q (q (w 0x19a418949938842 0x265e3e086ea932b 0x18ca4ccc00b0e8a 0x266e2de85c1051a) (w 0x8c24cec3b104e5 0xe7c4ce499f83be 0x1e1a4d0c323133b 0x265e23a800b132e)) (q (w 0xc924d1c7c10f0d 0x15dc2ad49a585fa 0x18a42de49a782ee 0xe841da82729353) (w 0x25e62bf89788743 0x7c317803d0959 0x5d4070848904e6 0xe840c7818b02ee))) (q (q (w 0x77c2da49ab92f2 0x1bd637b86f4935b 0x16c237bc30101d9 0x9ca4d7c4fd0cca) (w 0xc9419183c90512 0x7a4d8c2fd11e2 0xc0c34049b38216 0x26de2c487f8936b)) (q (w 0x42c4b749b9887e 0x26f618182729377 0x1ae24dfc11d12dd 0x1aac34049c18d42) (w 0x122431782729387 0x1b4c36786ab0d5a 0xc524bcc9790742 0x77c2db49c583ae)))))) (q (q (q (q (q (w 0x272633484fc938f 0xf724e5c37f07f1 0x187c35d49cd8712 0x274616b89cc939f) (w 0xff41fd83a9078d 0x1a5a4eac1b513a7 0x185435c49d78d06 0x1bb4375800a93b3)) (q (w 0x277633484fe93b7 0x22ea4efc56709fd 0x1ae430a86170b7a 0x1a842b389df09be) (w 0x27764ee831493c3 0x217a4f1c1750335 0x1cc0af49e58b12 0x27a61c486bc93cf))) (q (q (w 0x1ae24f5c12702b5 0xec4d949ed892a 0x88c4de833a9367 0xbf419049bd83a2) (w 0x27c61db86da93df 0x9824f9c1750315 0x7f44f749999332 0x27de07d89dc93eb)) (q (w 0x140c0eb84110b81 0xc4a4fcc0fb13ee 0x27a41c480fb0cc6 0x27f641f883d13f7) (w 0x1ae23a2c74504c1 0x16c24ffc4ff0cc2 0x1e1c23a4a018cbe 0xe5e1cb82729407)))) (q (q (q (w 0xe761d7839d04e5 0x198435e4a0590fe 0xc9a504c4fd140f 0x28364aa8a0b8cf2) (w 0xc52507c2d7133d 0xec1914a1192f6 0x285614483229427 0x63a50bc0fb0629)) (q (w 0xd244f74a198136 0x28761a488f09437 0x2a50fc62b0b7d 0xfca372c6e70dca) (w 0x26cc19146e7878a 0xbf41a4839d1436 0x162446249b38446 0x220a511c43f1443))) (q (q (w 0x3ec4834a25869e 0x185c35c4a278ace 0x285a515c6a11453 0x2782516c1c70396) (w 0x1a0c1a7869b0896 0x21d407d85df0bba 0x10fc2c4856713f6 0x102c4d949e19372)) (q (w 0x217c460806503a2 0x10fc511858913c2 0x278620884fc9367 0x21d23b4c7690779) (w 0x26cc36e843f0b12 0x27740ef88ba9447 0x87c42380fb13f2 0x3ec48385df0bba))))) (q (q (q (q (w 0x13640bb84888bbf 0xe840d989ab0316 0x2304069801f0136 0x1e1c2c5847481a7) (w 0x34c47d86eb0dda 0x22fc20580730fb2 0xdf2069c8891042 0x34c0b046eb8606)) (q (w 0x87c11188470876 0x15742b2855f0b12 0x1940e880fb0bbe 0x26fc00f40d38352) (w 0x74420583491376 0x288c06989e500ca 0x34e4dc843f1366 0x25e42efc5891181))) (q (q (w 0x10ec0e8840b0446 0x34e21f89b301a6 0x1a52376c34f10e9 0x162445447878a86) (w 0x2402069c0d3087e 0x74420588c10876 0x150c06948fb80ca 0x10fc2c488fa9203)) (q (w 0x2682069c0d31202 0x1a6a47dc1d105fa 0x10a42e049018a86 0x5f60be81a092f3) (w 0x268607783a50645 0x3024d5c1c10fad 0x69c03984d305b2 0x26ce07b81608183)))) (q (q (q (w 0x3324dcc1730311 0x198c35e49f9813e 0x67a517c3131447 0x16244234a31878a) (w 0x28d60b980ec9467 0x87c41f4a37821a 0x1afe35086be9473 0x152434d4a3b8c2a)) (q (w 0x28fe04280c8947b 0x662520c5470d35 0xd5451e4a4381c2 0x34e06985dd0d06) (w 0x14ba2eec1b1033d 0xd545204a4589d6 0x291e1aa869a9483 0xde61bd83790d01))) (q (q (w 0xdee30f838d0d75 0x1e9623a891b0f49 0x2d248dc09b147d 0x49c2904a3f8566) (w 0x292e16a83dc9493 0x13d21cbc3a3072d 0xea413943a381d2 0x1cc3ed43a98732)) (q (w 0x293e1a48696949b 0x682528c4110a31 0x294e1e4814302f2 0xc5452ac6670b65) (w 0x296629c869a94af 0x184444f83a30d01 0x17421d1c613090e 0xc8252dc5210cca))))))) (q (q (q (q (q (q (w 0xa1c36686790506 0x297e05780ce94bb 0x1a0c2f685a30bcd 0xbf45098a1a94c3) (w 0x298e27985309427 0x1ae2532c68d028e 0x29a62d88a678cbe 0x174a535c6370bad)) (q (w 0x17e434d4a6d8b3e 0xbfc103832094df 0x19419e4a7184ce 0x1304325406380c6) (w 0x1904321894694e7 0x29de2d185e494eb 0x89a53cc5f30d35 0x25dc19d8a7b8562))) (q (q (w 0x18c53d4a7d8cfe 0x504298833d0676 0x29fe31b8a6c94f7 0xc92540c6370ba5) (w 0x2a0e08b816f0066 0x195a542c6370ba1 0x197c2e84a878c6e 0x2a2e0a089809513)) (q (w 0x2344c84a7b94f6 0x2a3e30b86ba951b 0x5a2548c1270679 0x1a6a549c16d0062) (w 0xca254ac6830bda 0xba41e34a978226 0xaf254cc3f707fa 0x88c19c42bd815e)))) (q (q (q (w 0x2a760ba837c9537 0x2a7e01880330651 0x22ba550c6cd11d5 0xaac4b14aa38c6e) (w 0x2a9602d85e692c7 0xc8c19482ff12c5 0x19f41924aa787fa 0x2aae34485ea9553)) (q (w 0xcf237ac6f50015 0x2bc0cf4aad844a 0x2ac605480ce955f 0xce2559c2010649) (w 0xac419e4ab5856a 0x2a6a55bc2fd11e2 0x1a2c4784ab98d16 0x2af622184669577))) (q (q (w 0x67a50aca150649 0x2afe1e583370566 0x63a560c2a9066d 0x167c2ea4ac3806e) (w 0x185434f86cc958b 0x2b2614182ec958f 0x1f1a4d8cab71361 0x2c42634acb85b2)) (q (w 0x2b3e16c87d6959b 0x2b4602c805d018d 0xce2569c0e30d01 0xe6c1394ad580c2) (w 0x10440204ad78756 0xf0c56083fa95b3 0x2b6e01a85149583 0x1f4256ec3c5066d))))) (q (q (q (q (w 0x4e40b44adf85b2 0x11d44d1877095c3 0x185c30e89a38832 0x1b2c33a85c295c7) (w 0x19e430686cc95cb 0xe9c1fb8323154e 0xdc1458206954f 0x129e01c84a695cf)) (q (w 0x2b9a51fc05d147d 0x184c3574ae7839e 0x191e30786468d5f 0x1922224c40b0891) (w 0x103c2d246498c1e 0x13d620684f48b4b 0x89a215c4090855 0x183c325422783a2))) (q (q (w 0x18c630686308c97 0x81a319c60d0c65 0x73c1014207839e 0x8260e782088407) (w 0x812105c1cf0415 0x1a1c50e4205839e 0x293e3438a4e943b 0x258a52cc68514b1)) (q (w 0x183c5394963839e 0x23e608988f894e7 0x852313c6050c4d 0x72410c42158392) (w 0x85e0e482168433 0x13a217dc1cb05f5 0x100420c44e9880a 0x10d620184348833)))) (q (q (q (w 0x10da219c4030865 0x71c0f444378806 0x105e200841683d3 0x7aa2d0c6090b41) (w 0x71c0f641eb838e 0x253e0a4894e83db 0x28124bec08312f9 0xd245094a059026)) (q (w 0x246e0de891a9427 0x25324a1c3531285 0xec452e494d8a7a 0x26f634589bc94bb) (w 0x2a62138c27114e1 0x19c453e4a718376 0x2a663028ae294fb 0x2a53ac60714e9))) (q (q (w 0x1ba400546f18de2 0x2e377800a8dd3 0x982377c74104c1 0x1d1c13047418e86) (w 0x1d0e3ab82fa84c3 0xbea3a3c75905f5 0x1d5417d47578eb6 0xbee3ae82fa8eab)) (q (w 0x11d23acc78308e9 0x1e2423a475b8f0a 0x1e0e3c584748ebb 0x13a223ac78d08e9) (w 0x1e6c27447858f32 0x13a63cb84e88f13 0x16823c5c7b10b41 0x1ecc2d0478d8f6a)))))) (q (q (q (q (q (w 0x16863d785a08f2f 0x1c123b3c7c30ecd 0x1f0c39a47058f86 0x1de63e187788e6b) (w 0x1d52377c7c30ddd 0x1f0c3ac47558f86 0x13a63e184e88eb3 0x1c0a2d0c7c30b41)) (q (w 0x1f1439547038f8a 0x1ba63e286e88e57 0x1d6a3a0c7c50e81 0x1f0437e475b8f8a) (w 0x1c2e3e0870a8dfb 0x1ce2396c7c10e59 0x1f043b847398f82 0x1df63e0877c8ee3))) (q (q (w 0x1e123a1c7c10e85 0x1f043c547858f82 0x1cbe3df872e8f17 0x1d423b9c7bf0ee5) (w 0x1efc00547518f7e 0x9863df82608017 0x1bfa3aec7bf0eb9 0x1eac38746ff8f56)) (q (w 0x1dd63d587748e1f 0x1e523bfc7ab0efd 0x1eac3d047958f56 0x1e6e3d587a88f33) (w 0x1e0a378c7ab0de1 0x1db439947838f56 0x1c7e3b6871e8e67 0x1c0239fc76d0e7d)))) (q (q (q (w 0x1db438847018eda 0x1d963b687648e23 0xbea393c76d0e4d 0x227c00f42fb8eda) (w 0x11fe23f801e8edb 0x7a206c40d003d 0x205c00f44098812 0x1ea644e801e8f43)) (q (w 0x7a1ffc3ff003d 0x103c00f440b8816 0x11e623c801e881f 0x7a242c485003d) (w 0x224c00f47ab9086 0x1ec6443801e8f5f 0x7a3d9c871003d 0x222c00f47b5914e))) (q (q (w 0x1f0644b801e8f7f 0x7a3e1c7f5003d 0x216c00f47c5911e 0x7e3ea801e8feb) (w 0x122200ec01d0911 0x4c24447d59036 0x6600c84888027 0x1db2244c8350fa9)) (q (w 0x7542d2476d906a 0x1e860e287a08b4b 0xffa3d4c8330f51 0x75420743ff9032) (w 0x1f561a5894e881f 0x1e5a3c6c1cd0f19 0x7342d04797839a 0x1e2e0e6878a8b43))))) (q (q (q (q (w 0x1eba3d5c80b0f55 0x207c3d847af9056 0x1ece40987b28f63 0x1efa3dac83b0f69) (w 0x20bc3e047bf9046 0x1f0e3f587c28f83 0x1fd23e2c8270f89 0x1f2c00f47f5901e)) (q (w 0x1f2e4de8336803f 0x29ea40bc4011531 0x77c52b481b8d1a 0x216e30a85c29087) (w 0x157433d88718d86 0xc42443c5190a2a 0x2662445c1df12a6 0xc4c0ee82f705ea))) (q (q (w 0xcc103488f862e 0x228a449c325142a 0x239c0098019003a 0x4f40998408912f) (w 0x227e52a8310913b 0x87c453c68b0bcd 0x18c414786ce929f 0x1464252867712a7)) (q (w 0x251a482c9050a26 0x16d4302827b092a 0x18dc43249bd8b66 0x295e16d83da94ab) (w 0x1b2a53dc1f50649 0x87c2f2495392a6 0x2b8e03982369533 0xf0c1fd4ae985b2)))) (q (q (q (w 0x2bb6208851695d7 0x2bbe5478663131d 0x1a340a78ad10679 0x2bce01d832095e3) (w 0x9cc138c27105fe 0xff41fb8a5d0556 0x1dbc20b4aa7954e 0x16c43ac81e115eb)) (q (w 0xb5c1ee4af78b66 0x2bee573818e95f3 0x265a533ca670b65 0x166a4cbc4e309c2) (w 0xa343184afd899e 0x2c060d48af895ff 0xdfc58083a510e9 0xc842548afe9607))) (q (q (w 0x19b433986cd0d9e 0x2c1e4cb84fe960b 0x255a584c97b0625 0x255e36986cf050e) (w 0x266610882131331 0x2c141db814d11e1 0xb5c1ed83dd06fe 0xe9c5534b058352)) (q (w 0x166c26989aa954f 0xa341034b0b8346 0x19e419083230076 0x2c2c2ae86d30d9e) (w 0x2c1443983a7154e 0x2a9e459881f0452 0x75c582c20d0461 0x2c2e17e89ef0672)))))))) (q (q (q (q (q (q (q (w 0xc8a586c3cd0dc5 0x9ca138c2ff04e2 0x1b9c587c2e905c6 0x207c2cd84d30fae) (w 0x3bc4b04b119166 0xadc04f827292c3 0x8a413880d1019e 0x19dc21f8534856f)) (q (w 0x185431b86d1115e 0xadc264865d0cb6 0x49c3eb8b0f07e6 0x5840ad806900e6) (w 0x207c588855d12c2 0x8a41d382711166 0xadc15f86e6856f 0x1f406342b7874e))) (q (q (w 0xcfc48487b10152 0x2c3c1f983c7013e 0x207c15b81a70fae 0x21cc1d382711166) (w 0x9c61148aa7161a 0x8dc15bc0731355 0x2426077832903ae 0x68c48482b702c1)) (q (w 0xadc0e08ace856f 0x2c3443983a704e2 0x17aa138c68d154e 0x133c23a42b7887e) (w 0x19e436849098996 0x27c05083270c62 0x19524b0c18f15ce 0x19dc29849ab8c32)))) (q (q (q (w 0x166c4a0865c954f 0x195456386da9283 0x9c61a18270958f 0x2c46377875f0725) (w 0xd04106823103b6 0x1ac418383bb029a 0xbf434688b1103a 0xf6c1ee8365076e)) (q (w 0x9c443982d70352 0x2c1a138c8a9115a 0x5642cc84cb099e 0x195a2ccc07100da) (w 0x8c2583c6050c0e 0x2582589c1c9038e 0x140427e80ef0aba 0x2c5620284010fa6))) (q (q (w 0x269e35584f1134d 0xc04279814501d9 0x1f9258bc10b02e6 0x2c6641b88e7161e) (w 0x2c6e04d8b170f5d 0x2c76097800b0e2d 0x8d407c80f3009e 0x2c7e589816102be)) (q (w 0x2c2a590c34307e5 0x189a585c68d0686 0x11d2591c7830f76 0x24242cd85650b16) (w 0x16544e4836e964b 0xe54354800702e2 0x1cfc3b2874b0432 0x18642d784750e3e))))) (q (q (q (q (w 0x2c2a1cac27f0b0a 0xe5411a471f878a 0xf1419d4395846e 0xbf41a1814d1393) (w 0x164c27f4b0b8d1a 0x132c2678997164f 0x19aa594c6f501e6 0x68c3734b2b8b52)) (q (w 0xcf433689408dcf 0x56c59281271652 0x1c4036820d0dce 0x3bc11b82310506) (w 0xc8c0eb803b040e 0x161417e834313de 0x2c4c583871f1112 0x13f2373c2710452))) (q (q (w 0x3cc593471f8abe 0x1c4036899713b6 0x133c2658a03163e 0x15744ba4b278b0a) (w 0x19aa594c59b0cba 0xd0c4f74b2d8b5a 0x3bc0eb8326965f 0x224428085b505fa)) (q (w 0x2cc62028401080e 0x16bc31e89970a01 0x166432e865b0c32 0x8d4012806d02b2) (w 0x1b410c45998462 0x186423a83950e7e 0x19742c586370c7e 0xedc2c28597158e)))) (q (q (q (w 0x5342cc820d0682 0x21d443c868d05fa 0x68c0d481a7162a 0xe563588229060e) (w 0xe545988b271651 0x9c45898b070dc6 0x1a411b42718dce 0x166605880cc872b)) (q (w 0x129a373c56515f9 0x63c28b89610522 0x19e42be81210da2 0x129e27581a30452) (w 0x4840c78ae7064d 0x68c11484a70afa 0x15f40908960894f 0x69c2538ac78fb2))) (q (q (w 0x1c32253c2290346 0x14dc2894b158016 0x15f4598c121164f 0xa0c1034b3389d6) (w 0x1d643ce8570966b 0x9c259cc54b166f 0x6cc3e84b339666 0x2cf60d987d89677)) (q (w 0x143c2344ac7958e 0x1b4430084c90a1a 0xcf4336868b1282 0x56c1068069024e) (w 0x3bc1188237051a 0xc8c0eb803b040e 0xbf4253822913de 0x134c563450d84e2)))))) (q (q (q (q (q (w 0xd0c11486e31652 0x9c42538b330a1a 0x129e21e846084e3 0x15f4286c1210a25) (w 0x24be2bc892e8a1f 0x1eca563c59f1509 0x2ca60098019003a 0x342138c3b304e1)) (q (w 0x2ac2599c09b0112 0x135c0684ab180fa 0x26c0448013167f 0x2d042bf89609683) (w 0x29fc43d4961823a 0x21fc4b087b3044a 0xcec10683430fa2 0x53434682fd0682))) (q (q (w 0x31a5a1cb17134e 0x1f45a2c0a9013e 0xf2c1e487b304e6 0x1f44409887f12c2) (w 0x269c58b8b43078a 0x2d0e1a1833a92c3 0x21e4590c3c51641 0xb6415f822912c2)) (q (w 0xb6459d496185ae 0x25864b08b0b05ae 0x71c0e685b31051 0x25864b08270968f) (w 0xb5c43a82bf1641 0x258443a87d90382 0xecc13882d705b2 0x13ac29b852e84e3)))) (q (q (q (w 0x2d260a5893492c3 0x16c25a5c5671381 0x22444528b4d8c2e 0x166a5a7c401080e) (w 0x1aec4744b518ace 0x2a3a5a9c6050c16 0x185c5a54b558d42 0x220c43c88731697)) (q (w 0x2d6616b8b0b16af 0x1bbc5adc75f071d 0x1d2c4844b5d86d2 0x1ae42cd86a306d2) (w 0x159c5334b5f8d86 0x12a41494b618c2e 0x4c08e818f03f6 0x5d43d78b1b04e6))) (q (q (w 0x2a405880af02ee 0x235c415819f0336 0x9c45ac4b1b962e 0xda43ac8b5a96b3) (w 0x1ae426584cf0d46 0x185c0ed865d0d86 0xda62b38b0716c2 0x11d45b1c4bb0cb5)) (q (w 0x2bda5b2cb071212 0x10257bc65f0d46 0x3bc208809b03f6 0x13fc27e87b504e6) (w 0x265c05480af02ea 0x1c4036819f0336 0x2c5c0a681b300d2 0x134c26587e7163e))))) (q (q (q (q (w 0x23ac41d8b130b36 0x16cc2cf821896cf 0x95430d81db0462 0x1d9458f839300da) (w 0x2d9c2af8b650e7e 0xd9458386e7060e 0x6a41ee83db076e 0xe4e5a788db1106)) (q (w 0x2d9e0d4836910f1 0x195c1ed82a516bd 0x2d8430b836903b6 0x2b625b4c567160e) (w 0x13f456487af01de 0x30c15680a909fe 0x1b458d819f132e 0x5340d9806900e2))) (q (q (w 0x1f741148b1f162e 0x133c58984cb09a6 0xedc1ee837f0b36 0x2d9c5b4887907b6) (w 0x2d3c18383930ace 0x2d921c9cb071626 0xa943a58b5f0ac2 0x195c1c1838b099e)) (q (w 0x6a41ee83db0cba 0x22dc45688730c2e 0x2c4c5838b0b0726 0xe4e1388b4f16b2) (w 0x2b6616b8b0b1105 0x1b0c35c860b16b9 0x2c7e2758b309637 0x2c7a598c3b707f1)))) (q (q (q (w 0x185c5a38b1b0aba 0xc1c16b82c5059e 0x182c35c4b5995b2 0x1eba5afcb5f16bb) (w 0x15ec5a08b659692 0xafc58f85370aea 0x1b6a5b3cb1711ae 0x2d9c3ee4b6b86ca)) (q (w 0x166a5b3c1a305b2 0x14325afcb5f0ca6 0x2d9c29b8b5f0aba 0xb3c56c8b591052) (w 0x13ac1388b4f058a 0x52c4b4450d8726 0x145421187b512d3 0x14dc2758121162e))) (q (q (w 0x164c35c4ad98d1a 0x197426584cf15ee 0x2d9257bcb070c2e 0x13ac29b85150846) (w 0x1af25acc121162e 0x2bdc5ac4b5f8d4a 0xe4c27b850d15b2 0x33a1c9c271169e)) (q (w 0x1efc22984570156 0xc04289851704e6 0x27c193867f05fe 0x7040c78ae70136) (w 0x159c4548121074a 0x1f6443a8b1b0aba 0xb6416b82c5059e 0x23041148307057e))))))) (q (q (q (q (q (q (w 0x22ec30b88211046 0x2da40d483688157 0x22ec46280ab15ee 0xc1c5a783931042) (w 0x2ac445140ab84e2 0x8442e942719666 0x52c45142ff8c76 0xa7436d4369828a)) (q (w 0x100427e43938532 0xd0c4b74453880a 0x2b6617e83268a1b 0x14aa3c7c7590f1d) (w 0x1dda57bc689087e 0x100401684170dea 0xbf41a1832296b3 0xaf61e582bc96cb))) (q (q (w 0x25825b3c6090b65 0x19aa5b4c68d029a 0x18145ae4b6d86ce 0x188c20989ae96bb) (w 0x2dc61c18b5e96df 0x188e311848d14d1 0x1752081cb150205 0xa5c5364a6980a2)) (q (w 0x3e40b04b15853a 0x167c2d94b7380e2 0x140c209899696eb 0x17425bbc45309fe) (w 0x2dee25b8b798976 0x29a25bec03b040d 0xe9c4f74a69809e 0x125c2db4b7f8686)))) (q (q (q (w 0x3cc2b84b818926 0x280c3ae89db0f3e 0xef61de86da8ae3 0x1a345c1c14d0681) (w 0x2c9e2758b26970b 0xca25c3c3b315b1 0x2e2e1a18b89874a 0x178a5c6c4970b61)) (q (w 0x167c5344b8f887e 0x2e4e27585169723 0x2d9a5cac6150d95 0xee41ec4b678c0a) (w 0x2e662d5866a972f 0x280435d4b9b8d66 0x2d0e17e8b429403 0xd025cec03f0811))) (q (q (w 0xac1194b9f8446 0x3cc06e84fe9743 0x7400c87ae9747 0x123427e4ba58026) (w 0x7840388236974f 0x13ac29b892c9753 0x3bc0eb8b889757 0x2eb63468b429713)) (q (w 0x2b625d7c1d7046d 0x73c5ce4afb95f6 0x2ca643f8b28973b 0x2ec62468491135d) (w 0x2e2e0eb80ef1715 0x21ba5d9c3a516c9 0x1aa436d4bb587b6 0x2ee600e840a976f))))) (q (q (q (q (w 0x23d6246849111e9 0x1d225cbc383172d 0x2e1a5ddc2c10596 0x15f44624bbd8242) (w 0x4c00c87be977f 0x2d925e0c8c1003a 0x22a45e1c3a50242 0xf141fa4bc58ace)) (q (w 0x29745be43f58686 0xd0c2868b7f07ea 0x6cc13843f5874e 0x2df6346896884e3) (w 0x225a5e3c4e109f9 0x14b25e4c57f0aee 0x6ec1fc4bcb86d2 0x14dc2758af6979b))) (q (q (w 0x2f463c08434979f 0x2f4e2c585850f05 0x2f562c585851405 0x144a38fc4e10e3d) (w 0x8d25ebc4eb0a72 0x6440644bd9841a 0x1346268859a8323 0x179a5edc42d0a69)) (q (w 0x26ba5eec5350cf6 0x2ee24d7c5670c2e 0x16c25dcc4390882 0x13ac4864bdf891a) (w 0x136420f8468921b 0x2f8e35186b897c3 0x102c0e989c30911 0xecc19349c3881e)))) (q (q (q (w 0x2f860448be097cb 0x117a2d2c6110b49 0x117a5f3c467006a 0xd24055442b8856) (w 0x89c032852c97d3 0xbf40a68ab7067a 0x2fa434d85f30452 0x2fa6055853d0d0a)) (q (w 0x1b42579caf30645 0x11825f5c4a1093e 0x107e044841f09b2 0x10d25f6c6a111fd) (w 0x162c5f7cbd50efa 0x29b4115865697e3 0x165435c422b8b66 0x2a6a5f9c6a10c2e))) (q (q (w 0xe741914a9b8796 0x24fc50e4bf58242 0x1efc5818a12927f 0xb5c49f81490286) (w 0x2fa405588750352 0x167c31b822a927f 0x2f1451588ba8457 0xfd2581cbe9127e)) (q (w 0x8a458188c50dba 0xfd65f480ab127e 0xc9a49fc4bf0c95 0x14c21a4b038242) (w 0x10643ba87ba978b 0x2fde259859a97d3 0x17425fcc0690499 0xf725fdc4b50962)))))) (q (q (q (q (q (w 0x3e428142d185a2 0xe2435d4bfd882a 0x300607484f497ff 0xc8a601c421040d) (w 0x185c32b4c058226 0x302621f8a64980f 0x5a2556c68b1559 0x1645524c0b8282)) (q (w 0x30365198848954b 0x19415a85e1044d 0x303e36e86988bc3 0x14c2608c111031d) (w 0x1972609c14112ee 0x2042064c1589a6 0x3066269859a982f 0x306e0b4805702dd))) (q (q (w 0x118a601c4231805 0x1dbc20c4c1d8992 0x18ac3684c1f8dca 0x308e14386d09843) (w 0x1792612c4ed0a2d 0x592069c5e301a6 0x16f2042c111010a 0x31a613c5ed0b46)) (q (w 0x2ad2614c0af0552 0x13ac2984ab58572 0x30b608587aa9857 0x300e2a18c030a31) (w 0x2872617c22514c1 0x2b5617e868715aa 0xcda618c061044d 0x2c3c4ea4c33841a)))) (q (q (q (w 0x168c06943998732 0x13fa61ac6830bda 0x17b434b4c3781f6 0x2c3c1fe4c398d06) (w 0x13ac2884c3b8382 0x30fe29e869a987b 0xe645384c418bf2 0x29c629e8a788733)) (q (w 0x29e60dd8b0f07e5 0x27d2621cb0b1465 0x47455949f5875e 0x30b608e8c2c988b) (w 0x311e2a5854f09fd 0x100c49881550a41 0x1402624c401080a 0x10042028c4b81f6))) (q (q (w 0x313e2d18680989b 0x19aa628c38915dd 0xf42894c538d42 0x159c2294c558a22) (w 0x101c2028c5298af 0x47c211851898b3 0x101c20085b098b7 0x317e04887d298bb)) (q (w 0x31861ad81f70651 0x168c631c689171d 0x1014201852098cb 0x7400983fe98cf) (w 0x31ae046816698d3 0x26b2636c6890a61 0x1452637c4070802 0xa341014c718842))))) (q (q (q (q (w 0x221e210888698e7 0x5ba63ac3ad0da5 0x2540b54c77837e 0x31ee290888898f3) (w 0x145a496c6891259 0x2b1444a4c7d8b76 0x32061d2832698ff 0x10aa641c43f08c9)) (q (w 0x168c4c9442b97ce 0x12f45f58012990b 0x14ba5f5c46908ca 0x260a643c6850a72) (w 0x1a0c34a4c89836e 0x1452646c5f31917 0xf6a647c5130946 0x31bc4204c9185aa))) (q (q (w 0x322e2f68c8a9927 0x14b264ac08102d9 0x25a264bc14b088a 0x25a634284eb0a72) (w 0x2a1264cc14b0a69 0x16f264dc4070806 0x14dc4974c9d8842 0x111429a4c9f89d6)) (q (w 0x328608a895c888b 0x1b3a651c4eb0a76 0x108428c4ca58cee 0x3b2654c11b194f) (w 0x4d4083830109e6 0x32b627785129957 0x31a644d801918d1 0x31c2657c2910c65)))) (q (q (q (w 0x168c2e04cb189de 0x32d603481669967 0x17a265bc08d08c1 0x273a2f4c689087e) (w 0xa0c50f49cf8716 0x32ee16b865a9973 0x24b265ec3890621 0x2544494cbf89e6)) (q (w 0x330e08a8bd69983 0x261e0b089870b35 0x119a662c42108bd 0x16244464cc78876) (w 0x1fc04583fe9993 0x886110824e9997 0x30f2654c5451951 0x13c42974c3d8842))) (q (q (w 0x504346852e999b 0x11041ff84f3199f 0x2f641a04cd188ca 0xb540d583db076e) (w 0x206c1a6886f111a 0xffc18284f3125a 0x24404088410fa6 0x5046688069012a)) (q (w 0x6ac52b4cd18d1a 0x33565f087d319a7 0x229266bc68d1999 0xdfc1c4867917d6) (w 0xedc0d583dd0682 0x2f8466a87d305ae 0x17541068cd718d2 0xd4443788591082))))))))) (q (q (q (q (q (q (q (q (w 0x226c201834d068e 0x10fc44a868d080e 0x11a423284bd111a 0x5aa5f0c141011a) (w 0x33440468be10222 0x31cc2de4be18282 0x22225f5c67b0b82 0x2f865f08c699992)) (q (w 0x3252639c1091961 0x326c44a4cb1827a 0x31ea5f0cbe10bde 0x222263dc1270282) (w 0x2f84668c5890a7e 0xedc5da4be1911a 0x59419b81a3037e 0x33563468340976b))) (q (q (w 0x216263fc21f18fd 0x324e1a383511926 0x504346853b1489 0x335e2c48889148b) (w 0x3bc452896f10b1 0x10142808c5718de 0x210266cc8850802 0x8342018cd918fe)) (q (w 0x92415f8bb498ff 0x14042da80ef03ae 0x210419e83051996 0x10042028cd918fe) (w 0x1a3466b8885080e 0x16244448c930282 0xcea5dacbe11122 0x2ed44464be18cfe)))) (q (q (q (w 0x31fe10f833c976b 0x304a665c11b0649 0x335e346805900b6 0x2ed2520c6871481) (w 0x1ac45a74cd98842 0xafc1eb4b4f99b2 0x328c4444cd9876e 0x2d3c452888d0b12)) (q (w 0x328e08d850c969f 0x152434385f9148d 0x5a422b816499b7 0x3bc63d81b1176a) (w 0x100420284030a02 0xc925dacb4f110a 0x5b263dc1f7020e 0x33040b54cdd812a))) (q (q (w 0x324e6498bb49983 0x1bbc335836d07ad 0x8c40ec830d061e 0x2444c88150432) (w 0x21041a6886f080e 0x2164200850106a2 0x2d3c4428bb5068e 0x195a1b6c735080a)) (q (w 0xdb412a863f0c4e 0xb5c649846d1936 0xd3443783511082 0x1e743cf87b9176a) (w 0x13f4239846d0ade 0x2d3c44284050802 0x11b639c821886db 0xc344e787450462))))) (q (q (q (q (w 0x1a841dd83b91936 0x205416b83d718b2 0xd4442080091132 0x2d3c44284010a02) (w 0x21641b68389080a 0x2ed41a6886f068e 0x6ac62f81668013 0x3bc1a6886f0346)) (q (w 0x22240a084010a02 0x245da84050b12 0x32d21b6cb4f110a 0xf7418782370362) (w 0x21041a6886f06da 0x100428080ef06a2 0xd1c42c8b4f110a 0x2ed42c488890282))) (q (q (w 0x80a1b6c009080a 0x14fc1b644738516 0xdb600485891112 0x6f44c18cd10011) (w 0x5041b682d50fa6 0x140407785891112 0x21bc20084050012 0x2ed41a88841069a)) (q (w 0xdf2004cb4f110a 0xd14191417982f2 0x1ee629b8c6886db 0x1f4e1a281f71349) (w 0x2e1c4528c571119 0x216420385b503ae 0x100428080ef189a 0x221400487f3080a)))) (q (q (q (w 0x1ab40bc48158f72 0x7f4100827307fe 0xe7447d8b87065a 0x315c1118225114a) (w 0x17bc21f888d0bce 0x225440a88910b46 0xbf428080ef1936 0x1ee44428c4d10b2)) (q (w 0x226c40c8c690d1a 0x243f98401080a 0xd0c17e89a082f3 0x17dc047824e87ff) (w 0x20561c483d88f73 0x192a47dc08908c1 0xb7c49e49a1855e 0x2d3e3458338927b))) (q (q (w 0x14825dac6831479 0x152c23a4c5989be 0x1a245d54c5f892e 0x26d634589b49757) (w 0x852634c03f0405 0x324e2e885d50542 0x253a34ec3530d39 0x135c5664cb58b46)) (q (w 0x3d407e86f4959b 0x6400e87c299a3 0x290a66fc8030026 0x4e419b4a4381be) (w 0x28fe51f834d19c3 0x5ba4acc13712b1 0x592671c0950a8a 0x17c465a4ce58122)))))) (q (q (q (q (q (w 0x339e16b83da996b 0x33a619180df0f41 0x16241fa4ceb9426 0x33be0a487a099db) (w 0xbf4678c32301be 0xf2c4ce8a130692 0x2b4a679c1c51062 0x9cc3d085a506ee)) (q (w 0x7140f7821d043e 0x169634382fd1062 0x44c3f48ced1049 0x33cc19e85a51012) (w 0xc841918a130d0e 0x71441883cb133a 0x9ca569c34905fa 0x267419081fd0792))) (q (q (w 0xbf40e288310796 0x1e824cec34915a6 0x287456a80df137e 0xd244b78349133a) (w 0x2b4e08e87a0933b 0x2082679c0df0292 0x2c044044cf58b12 0x14f467a4b018bfe)) (q (w 0xdfc4128b010d36 0x1a1c17e8cf30646 0xe944084b018692 0xbf40308ceb1602) (w 0x16244124ceb8692 0xe5c5098cf099e7 0x71467583390786 0xd2434382fd1062)))) (q (q (q (w 0xe72580cb011022 0x2adc675c831038a 0x33c658083490d0e 0x258c3d0828b15a1) (w 0x1f241e4810b04e6 0x20c40e281a3034a 0x16960fb85a499eb 0x20241db8cf519cd)) (q (w 0x284c190833d0b4a 0x2adc17e8cf10646 0x2c0450e83490d0e 0x33c61e288108b4b) (w 0x16965808a1d0b4a 0x2a02580c6170b65 0x2c4a67ac1cd0392 0x33d44164cf785ae))) (q (q (w 0x28f63438a3c99eb 0x152434c88f90dc1 0xd244ce85a50fd2 0x23e22d2c2fd0d0e) (w 0x504298499d85fa 0x20b6540882c8a63 0x2a060e681c90bde 0x252267cc12314f5)) (q (w 0x14dc4864949829e 0x33a65798ce8921b 0x7340e485f71059 0x33f60a6833c99f7) (w 0x202267fc34512e1 0x340667d8cf799ee 0xbf468088f91021 0x16240554d018fd2))))) (q (q (q (q (w 0x33ec4048d011502 0x2b4a055c8250b4a 0xbf419e821d0216 0xc412745a5868a) (w 0xccc018ccef03ea 0xcce06f83450156 0xccc19c806115a5 0xd1417e85a501be)) (q (w 0x37c19a80308667 0xc619983450156 0xd1417e8ceb0641 0xcdc155824a866b) (w 0xd1405583350436 0xf2c19b40ab8062 0x1e822d2c21b066b 0xcdc1be821d01c2))) (q (q (w 0x7bc2d282730792 0xc4055803b063e 0x20c40e283330cda 0x33ba018c34505fa) (w 0x86c1e583370286 0xc8c19281f519d6 0xc6018834505fa 0x2a6a055c22314ed)) (q (w 0x33d417e831f8d16 0x20440188cf68667 0x2762199c3330686 0xb5467845a58aba) (w 0x44c0b281bd0f92 0x8cc0348b1311e2 0xc440481c70392 0x1a2c41647a1868e)))) (q (q (q (w 0x4e40e481cd0f42 0x1e8616b8810839b 0x33a23e4c1c107e5 0x9cc1df8b43029e) (w 0xd0c1cb8b2f03fa 0xbf441881c50f42 0x1a3419980311012 0x7141fa8824838b)) (q (w 0x7343f48cf31042 0xc601888091626 0x5b20e2c07302c1 0x19fc19241cd99ae) (w 0x13ac29b8c708667 0x204633d89928f43 0x157430a837f0da1 0x6ac2cd865d07ba))) (q (q (w 0x2e3a412c2db09a6 0x1d743c4482d8b46 0x27661578a729063 0x145a404c2331011) (w 0x10b45244a778842 0x2a0625084689493 0x1a6a54dc3030671 0x2032569c68706a6)) (q (w 0x2782589c031145a 0xdfc4ba49e18aba 0x12ac148863092eb 0x33a609c8164971f) (w 0xc52675c09502c9 0xc440681c70396 0x33c62be86ce99df 0x294267ac6770a2d))))))) (q (q (q (q (q (q (w 0x1a1c5234a5181de 0x297e1708a5e948f 0x328633b85451941 0x1972055c68b0155) (w 0x2a7267bc497091e 0xa1c3184cfb8606 0x340e0d483dc9a03 0x303a682c5670d79)) (q (w 0xd846074d07869e 0x303e2b38a2e86c3 0x202265fc135197d 0x59c0b4806906a2) (w 0x71c67780ef0392 0x208429f81390362 0x28b440e41c999e6 0x28b629f892c9013))) (q (q (w 0x32d2677c57d164d 0x20243f44d09887e 0x33cc410853f0a6e 0x20e2404c031101a) (w 0x25744148b470c2e 0x2c4c40e84eb18e2 0xc5407781c90fd2 0x33cc41081c70396)) (q (w 0xc6018880d1012 0x1e5a004c0090fe5 0x101c3c541c7880e 0x72e203878c8393) (w 0x32ba2d0c4070b41 0xd2456a44ab8956 0x1e362758c868f17 0x30f23cbcc4d0011)))) (q (q (q (w 0x151463947e98a6e 0x202629f8cbe8fe7 0x29c2069c68301a5 0x3124004480d8d06) (w 0x20863418c4e903b 0x2ed2414c68d1291 0x181462f48398be6 0x29c61ad8c7a9293)) (q (w 0x304a56ac56b16dd 0x18145914b138d1a 0x29c61808a709647 0x188a5a3c48f1761) (w 0x15ac47a4623891e 0x298e06f8a6291eb 0x2dbe2af856508e9 0x31f24d6c59f1359))) (q (q (w 0x1b3c3698a0d0cee 0x2ec609083b30afa 0xa3428b84a50c61 0x255450686d30cee) (w 0x2ed62be81210766 0x1b4c609cb8f031d 0x31260f38314987b 0x3136109806d0465)) (q (w 0x1a5a60fc031183d 0x1482627c68706a6 0x2e9262fc4e70252 0x3545ac4ba591ae) (w 0x31ce018816102be 0x13f263dc6190b61 0x3fa63ec56b13da 0x321e01886e50e12))))) (q (q (q (q (w 0x7b2657c35b19d5 0x4c43e24cbf84ee 0x7400f4cf3826e 0x342e3f180190026) (w 0x34361e2834b066d 0x343e14b82a10cb5 0x2c8a688c0fb1085 0x344e32a865b04f6)) (q (w 0x1af21b6c2fd06d9 0x6941684d158716 0x125430d894685a3 0x345e01885b50b66) (w 0x10da47dc42311f5 0x163c4a34d198f02 0x23da68dc0310b1a 0x19ec28b48f785ea))) (q (q (w 0x29d60188a749a3b 0x2662447c031111d 0xc44de49998062 0x1b9601886e4937b) (w 0x1ba2005c0310015 0xc44cb46e98062 0x1bd601886f4932f 0x1bc24edc03113b5)) (q (w 0xc43a446f18062 0x1d2e018874a8e93 0x1bba3a2c0310e89 0xc43a046ef8062) (w 0x98601882608e83 0x2c6a5bbc03116ed 0xc458e4b1b8062 0x251e0188946963b)))) (q (q (q (w 0x2c425ddc0311775 0xc42b84b118062 0x40e01881028ae3 0x33425acc03116b1) (w 0x4343d540318062 0x347e1c4898499a3 0x230a690c5fb15a5 0x1fe2691c8050a76)) (q (w 0x348e69185390a8e 0x349645485410fed 0x349e08281111145 0x321645d8c851179) (w 0x3492416c5ef1059 0xcf2691c68f1a46 0x17c42f24d2591fa 0x211a694c5a3043e))) (q (q (w 0x1be2695c8bb03be 0x34b603b86f98dca 0x34be0f586f10e61 0x34c63a287390429) (w 0x34ce2ff853d15a5 0x7400980190f89 0x15dc66f4d35919a 0x51c2974d378afe)) (q (w 0xc5269cc4f30d1a 0xcc1254d3b83be 0x17dc2f24d3d84a2 0x2ada69fc67d0ce6) (w 0xd3419d4d41868e 0x350e33f86710282 0x35163ac879d0ad9 0xc44189802b1a5d)))))) (q (q (q (q (q (w 0x18f425986549a5f 0x24e637489389a8f 0x260a6a4c34513dd 0x35464349838a7e) (w 0x161c2c18a029a97 0x45c1a38ab29a9b 0x31fe3458c7e9a9f 0x4646a8c5450a31)) (q (w 0xd1467c4d538846 0x3556091851699f3 0x24407280a30309 0x306c0b781690eda) (w 0x3bc07d8803151a 0x1b32072c47d04d2 0x34a260dc60d0c26 0x1b4c4754d578d16))) (q (q (w 0x3566306855d0ace 0x184430685ef1939 0x8e4225896a993b 0x183430785bf0b7a) (w 0x38c3b64d5b8c22 0x184c57983230d02 0x1df421b4d5d8c22 0x19cc5794d5f9406)) (q (w 0x358e0ef8ba49ac3 0x35960b680df02dd 0x359e099813d0ed9 0xbcc18a85bf1ac5) (w 0x1834243848308fa 0x77c4ee4d638c22 0x35ae07d815c9ad3 0xce26b6c53f0a5d)))) (q (q (q (w 0x10442814d6f841a 0x5b409f876c9ae3 0x18e45e84d659aca 0x138c2e985d50dea) (w 0x337c03685010cca 0x11f44988bc11aca 0x1a444d84870906 0x394194886897a3)) (q (w 0x10944598bd101de 0x1044428842108aa 0x75c01285bf0b86 0x18443068231046a) (w 0x1e3c26a40e590a2 0x16242c784910f1f 0x18dc543865b0b1a 0x23045e8c89b0c06))) (q (q (w 0x83419b80b7029a 0xbbc1e282bf01ca 0xfac46b826f04d2 0x3102072c3f107da) (w 0x6ec1fb4c418d0a 0x306a6b2c98506fe 0x1b421a4d73875a 0xd3411a85d719be)) (q (w 0x2f544a3877d0422 0x187c1b284cb0b0a 0x26142c4865b0c3a 0x11f431b8bed150e) (w 0x226c30184870906 0x18dc32d85931aca 0xafc6b988eb1a6a 0xf14243848308fa))))) (q (q (q (q (w 0x2144137826905de 0x187c4a340e581ca 0xcdc66b822685df 0xf1448985c704de) (w 0x2d62489c53f0276 0xbcc6b18a1701e2 0x12543468d6f0c02 0x77c62685b30462)) (q (w 0xfd44348205135a 0x9a415f891319be 0x167c2d385c7078a 0x120c2438bc110a2) (w 0x816072868f08fa 0x244e34682fd1add 0x21a2102c2051199 0x10b460e4cd78686))) (q (q (w 0x180431b8ac70cb6 0x26b4208823700d2 0x34d41fa886903be 0x21442d385c7057e) (w 0x1a3c23e8483090e 0xd344014c1d81ca 0x306a102c205183a 0x53419b4c1d8dba)) (q (w 0x77c118820d1ac7 0x214407283c5057e 0x11f424184871782 0x359610288e7069e) (w 0x121c5e0891314fd 0x21a2489c47d0906 0x3941e289131aca 0x81610288e7069e)))) (q (q (q (w 0x244e072861716e9 0xce2190c3a50641 0x30c617e8b431862 0xc826b0c3a51ac1) (w 0xbf46188d61040e 0x171c1e2826f04d2 0x2f42103c0e50b4e 0x81442882bf00e6)) (q (w 0x81409c8802840b 0x8c411b820d066e 0x3940ef83c5057e 0x816103886910a2) (w 0x120c23e85891a69 0xeb460e4207890e 0x244c60d88ea8643 0xf9c1f6885103be))) (q (q (w 0x81466b80e5040a 0x816269865a81cb 0xbac68582bf1a6a 0x18dc23e84870906) (w 0x318c2ef40e581ca 0x39446f860f0c22 0x11f424184871a6a 0x244e039823487cf)) (q (w 0xada60ec6f51a31 0x237c308860f0d12 0x267c43442b781ca 0x21442f78ba507ea) (w 0x2f0415b820d047a 0x120c23e82bf0b12 0x233407288df090e 0x11f4241848719be)))))))) (q (q (q (q (q (q (q (w 0x23bc47542b787ce 0x2e9634585e487cf 0x2a6630786111531 0x18342de4c318d16) (w 0x356469a4cd78c22 0x3bc0b783f107d2 0x335c208850109fa 0x22cc1ae80951ab6)) (q (w 0x39446f82b7193a 0xfa623e8483090e 0xfc62df8c690b79 0x11f6308860d04d2) (w 0xfa446084df1165 0x18443078c63193a 0x22ca1f4c0e511be 0x594671812718b2))) (q (q (w 0x10b4105803b0372 0xc1c134896b049e 0x318c460809506ba 0xfa410f860f0c22) (w 0xfa607288df056e 0x267c0eb85bf11ad 0x2144306820d0462 0xafc1f48ba50c22)) (q (w 0x39446f86110c1e 0x121e273866a87d3 0xada5d2c5ef11ad 0x267c5d24cd7869a) (w 0xf1466b8ce0974b 0x4440b24cd7856e 0x1db46b3895099c7 0x335c1068ba492a3)))) (q (q (q (w 0x39446f82bf10a2 0x15742cd4ba587d2 0xfa42fb8ba499af 0x2d0a1f4c0e511be) (w 0x237c1e2868b0272 0xfa443482b701ca 0xade1a68c0a81cb 0x9bc13485f705d9)) (q (w 0x265c27e43e981ca 0x226c301858b0b26 0x39413482ec9687 0x3842054ba584de) (w 0xdfc1ee4c0b807a 0x444082840a9a17 0x148268cc1bd02ce 0x25dc2974d5b9272))) (q (q (w 0x2e941f48c309ac3 0x30c626f8c4a87d3 0x184c3718bed1541 0x237c34780e50c1a) (w 0xafc5e84c4b87d2 0x33825e8c3e911be 0x81c4604ce186a2 0xe241f34d658d1a)) (q (w 0xf9e306861306fe 0x137c2de89e10da1 0xe241f388eb1166 0x1844306861306fe) (w 0xc4417983389acf 0xedc2df81d70482 0x18346b38d6f87ae 0x21fc6b282bf0c22))))) (q (q (q (q (w 0x18346b74d6781ca 0x39443f82bf0c22 0x4fc09a876c9adf 0x3ec401853f02d6) (w 0x10442ae850301de 0x1b44120824303f2 0x23ac45985bf0b7a 0x35bc1bf838907ce)) (q (w 0x18343098d671182 0x39443f8d650c22 0x18ec2a88d168483 0x119421685d10c72) (w 0x19ac401853f012a 0xc2c18784f901f6 0x237c2cf889b0c06 0xf9c459838107d2))) (q (q (w 0x13e620880e510fe 0x18ee15f84c90cb9 0x25440181a9130d 0x2e444cb498788d2) (w 0x200c0d4815b16f6 0x16bc31d89870a7e 0x104c27c84ff13ba 0x226c3018411082a)) (q (w 0x22cc1f488df0b3e 0x2334368855d07ce 0xdfc306838911d6 0x13e6072887f0c26) (w 0x13e42da830f0a05 0x183430986d10aba 0xfa446f88d70b3e 0x22cc1c488eb06fe)))) (q (q (q (w 0x904072887f07ce 0x6a467088028483 0xf5c1ee88cd076e 0x39443f82bf0482) (w 0xbc405b8bd08483 0x2304072826f04d2 0x1db2120c241016f 0x336443f42f183ea)) (q (w 0xbf419c44f981ca 0x21a46b284f9068a 0x142c23244f98482 0x90c1d180630a0e) (w 0x27bc19e8d5d0d02 0x184c1a282fd06da 0x359427c837f0c22 0x16ca031c24110d2))) (q (q (w 0x93a121c27d0502 0xd1417e882905e2 0xd1417e833d028e 0x18c12088691aca) (w 0x91417e8cfc85e3 0x904434806305e2 0xe1c3a540639aca 0x24423342418702)) (q (w 0xbd417b8998848b 0xe8e0d489cc85e3 0x2f5227cc56713f5 0x18c176450793b6) (w 0x18e13780e504d2 0x9a61c1838b128d 0x1f4054814900cd 0x91629f824480cf)))))) (q (q (q (q (q (w 0xf6a31dc6f900e9 0x4143b646f98352 0x2f463968744930f 0x336635185630d71) (w 0x338603185ff1749 0x2a8267ec3b71ac5 0x1834309837f0712 0x338462588e69543)) (q (w 0x91c67e83d706fe 0x21fc03182bf174a 0xdfc602406381ca 0x18e03180b681cb) (w 0x183411e82390b7d 0x2c4205bc0630c22 0x29fc46b42398d6e 0x18c1068ba5016e))) (q (q (w 0x347a031c3e911be 0xc3c1ee40b78ace 0x91e68586d0847b 0x22cc1f4c0fb12bd) (w 0x21fc34a8aa10a86 0x200c5278869069e 0x1a1c1a9885106aa 0x239c23e88d691cf)) (q (w 0x1a5a473ca4f06a6 0x239e4738a4f8d0e 0x159c6208a2911ad 0x81c4608a591166) (w 0x233436e88eb0d42 0x28f252cc34f11ce 0x25344604a3d86aa 0xf9c57c494d840e)))) (q (q (q (w 0xd241a9886910a2 0x21fc51e88030352 0xf9e4a688cd14b2 0x15742c289090b35) (w 0xe1c10886d10e96 0x257c4cf837f0702 0x11f407d82d711ae 0xd241a9886910a2)) (q (w 0x6a44a683e71166 0x34c46f8a3d1006 0x180c3078613119a 0x21fc44d86110c1a) (w 0x1bc439e43e794b2 0x296437088e688fb 0x239e2f983e787ce 0x15742b38cc31165))) (q (q (w 0x1a8410388c10d72 0xedc5f6494d8c2e 0x21a40ef8b74947b 0x81c2ff885107ea) (w 0x237c30b894d1006 0x23ac2d383e711ce 0x17fc42843218642 0xc8619088cc91cf)) (q (w 0xc844a6c5f911ad 0x19453e432187ce 0x1966b0852f0a5a 0x3582473c8e707cd) (w 0x21a44cf820d029a 0x296628d88d707ea 0x2964401813b00c9 0x20d42ef86850a7a))))) (q (q (q (q (w 0x21fc47382d70452 0xf9c2f985f90642 0x186c30c89468bbf 0x177e2ef88cc91cf) (w 0x340c4014a5986a6 0x177c3488c1b06fe 0x296442882d707ce 0x1a46466832110fe)) (q (w 0x177c628834910d1 0x1a44475832110fe 0xf9c4a68a5910a2 0x2c02190c5df06aa) (w 0x170a1f3c59f03be 0xec10145df83ae 0x25365b488c08d23 0x105a52cc2f50621))) (q (q (w 0x29f650b831501ee 0x8da53fc563178d 0x28da550c1db0596 0x28de27783050286) (w 0x2c0609480f302b9 0x2e960f084150b69 0x2f1e10984311589 0x276a602c58f08e9)) (q (w 0x285c501815b01b6 0x180c5b9858501f6 0x3ec5844c1b9136 0x330e1dc8bb69897) (w 0x6ba670c6891059 0x24ca67ec4750e4e 0x8da685c94706ca 0x10440eb893102b2)))) (q (q (q (w 0x318c2de85bf1182 0x1844306860f0bde 0x200c308cc9d1166 0x327658588689263) (w 0x13523b4c7410ed1 0x12cc5b14d6180e6 0x166c3a5890896c7 0xa046ac83b90776)) (q (w 0x1b8c1ed858506fe 0x180c1e681a907ba 0x358e19088031136 0x18fc43488f7128d) (w 0x162c2c4865b07ea 0x186c30c85970b0a 0x200c44d86030b4e 0x359e31b88de9acb))) (q (q (w 0x165c32d86118c22 0x35964018d6511ae 0x21a26b7c29f0469 0x169c2c483f507d2) (w 0xeb436843e99006 0x25026bac55d1ae7 0x8c26bbc613075a 0x9fc5a182370092)) (q (w 0x35dc2678b231346 0x16145b983e90b16 0x200c44d86031aca 0xfa66b1887f11d6) (w 0x21a45a1c0fb1ad1 0x200c2ca858907ea 0x1b460d4d658b4e 0x21a407d81df02c2))))))) (q (q (q (q (q (q (w 0x35942c5858907ea 0x306e40185a70c32 0x133c32d86111281 0x235c2c2858b1646) (w 0xfa41bf82811836 0x23ac401889b0c26 0x21a41b288f687d3 0x16244a383f5176e)) (q (w 0x226c30185850b16 0x184640185a70c32 0x3bc07d850d10d1 0x166a60dc5950a06) (w 0x125460d8d65892e 0x16142c586111a26 0xb3c327865310fe 0x226c1f482d7058a))) (q (q (w 0x23ac4288803119a 0x21fc1d688ee87d3 0x184630686130352 0x105c5e789ad11bd) (w 0xfd45ea88690ee2 0x180c2d38ba90c32 0x230445988031136 0x15f43f44c1b8b12)) (q (w 0x23ac60d88d71aef 0x306e45985891182 0x194c43f8d750b35 0x22cc3088c1b05ae) (w 0x2334306861307d2 0xfa647588511006 0x18461fa8d1110d1 0x2304344882d11ae)))) (q (q (q (w 0x183c54388df0b12 0x169c308482d9006 0x18dc67088de8c23 0x3272307c60f0caa) (w 0x251c5db836511ee 0x235c30784cf0ca2 0x162c2c488c10c22 0xb14167887f0b0a)) (q (w 0x226c301882d05ae 0x2f3c46f460f9006 0x22cc2c4894c8c23 0x23341f4860f0ca3) (w 0x24c46b343e990a2 0x2cc2307c65b0b36 0x19343f189330376 0x358c43f860f09a6))) (q (q (w 0x235c35886df00c6 0x185c2b3898506fe 0x193c685460f8642 0x16142c5860f058a) (w 0x226c3018567130a 0x183e328861d0c3e 0x230432a86370c21 0x159c45985890b26)) (q (w 0xfa4350860f0d72 0xf5a1f4c851119a 0x152c35c460f85ae 0x4ac37a46118d46) (w 0xe1435d482d8252 0x235e4a388b38d4a 0x251a498c34511e1 0x17dc54c494d84f2))))) (q (q (q (q (w 0xf5a598c3e91533 0x195260dc38b05a6 0xb4c1234c9d84f6 0x2a62123c60d0c26) (w 0x183646f88c10d12 0x15ba309c1a91029 0x163c40ac75d0f3e 0x342e24988149533)) (q (w 0xd1417e88291ab9 0x23041f483b30d1a 0x23dc3a44d5d8b12 0x196c5e9837f058e) (w 0x164c2b28d59048e 0x6a444d86030aba 0xf3419086e31006 0x133c0178996848f))) (q (q (w 0x166c27f850313ba 0x180c2c58637048e 0x1a3459888df1136 0x58402385891182) (w 0x357443480fb02b6 0x175a123c8030352 0xcec106867f17b6 0x5341e28d0d0c6e)) (q (w 0x23043468b3111be 0x21fc1f485890696 0x194446688eb048e 0x187c0f54247919a) (w 0xc5c54786bb005e 0x1ae424786548ca3 0x28f446f48038c3a 0x1a340a68c7f1262)))) (q (q (q (w 0x91c1f4834505fa 0x237e46685891182 0x23ae1dd83b90e91 0x21fc1a581b507f5) (w 0xdec4018bd311d6 0x180c35086d90dbe 0x1ac41f480631136 0x23341db8321048e)) (q (w 0x1832190c8df10d2 0xc841f4858917da 0x23fa123c8cd048e 0x137c63e43219512) (w 0xfee345834087d3 0x63a301c20d0bad 0x6c4123460d8072 0x237e32f85d29137))) (q (q (w 0x89c345808512a1 0x67c19b8a3f00ba 0x9bc1a683c50272 0x24c612381b90906) (w 0x2546377875f0721 0x174a51fc561128d 0x31e2544c29f054a 0x14fc0b44b318a7e)) (q (w 0x6ac4c187e297b7 0x233646682470346 0x20a412482f31389 0x1fc0318351043a) (w 0x14fc66e4063848e 0x2d40888c889053 0x9bc29f8b490eda 0x81c46082470906)))))) (q (q (q (q (q (w 0x226c0cd819f02e6 0x32443f1426f876e 0x2340888d19119a 0x34e45a4852d0eda) (w 0x230412388350a7e 0x4444c34483840e 0xc1451a476d848e 0x20d60d58c908fc7)) (q (w 0x21fc428826f0905 0x44c598426f9262 0x81c460824706b6 0x18c3b6435b84de) (w 0x91c1a88b3101de 0x21a413782071182 0x81c460813b06b6 0x4ac0ae4063848e))) (q (q (w 0x14c11a420780da 0x9be21b804b048f 0x11d43bd882d0a42 0xd6e6238b630eb6) (w 0xc9a241c1a514ad 0x10041ad476d86fe 0x137c27f85010926 0x357c290435b960e)) (q (w 0xd9413e874890a3 0x8d411b86f1053e 0x55409583db07ba 0x9f41ee486982a6) (w 0x8d4118815903da 0x1bd4218852090ff 0x11c62c489b905a 0x23061098431046a)))) (q (q (q (w 0x1d5c1b5836707ad 0x13f44a485b0919b 0x12dc2a88a030826 0x3e426f88690a42) (w 0x2334335860b01e6 0x137c44d86f113b6 0x167c46080f301f2 0xf741b282389263)) (q (w 0x54c550821107b6 0x319c40e8c5d158a 0x24c4201889908a6 0x104c5c684fc8473) (w 0x97c3a3866a9263 0x153433547478c16 0x1bc43d188cd0ade 0x8b4536454d9136))) (q (q (w 0x1d644c1c60716ce 0x311c25b856f0f3a 0x15340948b010a42 0x13fc2498401060e) (w 0x167c26f8501082a 0x10bc5bc454d978e 0x19ac3058475130f 0x137c44d86f1119a)) (q (w 0x251c3128b74938b 0x29d252bc211045a 0x2cc6536823103b6 0x2cc41168b6714ad) (w 0x167c350866b05f2 0x4a45808521096e 0x167c26f8563138a 0x1004183854d178e))))) (q (q (q (q (w 0x140420a84ff0926 0x69403b422d89be 0x1d1c4c38a028a9b 0x261e26f800b13b6) (w 0x140420a822d06b5 0x15ba116c2d709be 0x14844168c470f46 0x13fc28084930802)) (q (w 0x161c5b7435b89be 0x56c41682d7160e 0x105420084ff0352 0x8b611684df0a02) (w 0x20524e2c70100ed 0x2a1c217858d0c2e 0x8b44244a57958e 0x4ac4ed8d4c9663))) (q (q (w 0x2cc40d4815b0252 0x124c20a822d109e 0x137c27f85010802 0xc1c16b8238845b) (w 0x1b41234239845a 0x91e41686f50a42 0x137c29084b704dd 0x86412e88689663)) (q (w 0x4ac11a86e90e6e 0x91c3c08b3102aa 0x2cc607980f909be 0x1af23a3c6090e8d) (w 0x2cc25bcc5630d46 0x8e6116823905ae 0xf7414f83651621 0x2d34550823507b6)))) (q (q (q (w 0x319c40e815305ae 0x8e444c8401080e 0x166a11cc22d060e 0x35345b7881d968e) (w 0x276c00587470b0e 0x6a426f812b105a 0x2cc631286ba9543 0x13f25a6c2391091)) (q (w 0x1bd45b784750826 0x148402585870b06 0x2d340d48aa102be 0x3cc11c8841109e) (w 0xc1c26f822d01f2 0x3e425b8c1c845b 0xafc5ec423981e6 0xe9459083c5066e))) (q (q (w 0x220c0da88830686 0x2d361b587569543 0x8cc11b82970431 0x16544c18cfc971b) (w 0x14840ad8073096e 0x311c4c381291602 0x2f1c116830709fe 0x137c2cf8931174a)) (q (w 0x3cc2c689869307 0x2f1c5d289311306 0x24c618384df0b3e 0xd6c3ce84b70eb1) (w 0x14042498c470ade 0x2dba1adc4df09fe 0x16542c3815b105a 0x5724c1c4df09fe)))))))))) (q (q (q (w 0x261e41686f500da 0x1dec2908007086d 0x11d43ad882d130e 0x311c43e8b018b1e) (w 0x137c27f85010926 0x2d9c0eb8b7e97b3 0x124c6238bd91602 0x137c280841509fe)) (q (w 0x2d3c1db893298b3 0x47408587a9044a 0xbf41a183a50652 0x2d9c47488dd03ae) (w 0x31645ec8b010c0e 0x14046238493082a 0x8ca580c4df09fe 0x1b42908bd980a6))) (q (q (w 0x5545c64c598256 0x8e437485210e6e 0x3cc07c84df18b2 0xd9c3aa8b5a8473) (w 0x16bc2d686c10cd6 0x1d562a5855109fa 0x57c62ec2d9035d 0x1c9c4168247045e)) (q (w 0x2b5443e80f908ea 0x3cc11c81db0eaa 0x163c26f83071602 0x3bc5c388830b12) (w 0x8b4580823903ae 0x7559262 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,548888),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(24,15089819494550180372486),(49,235),(50,609136020532996751356671049878),(51,108862792409223),(66,6789122479188201316485),(85,1071984270167023791),(91,563003285440045109),(96,436871705521168396),(105,9187550532977523703905),(114,828761849185116221),(129,25389877416323669033009156),(135,959370087072440467),(188,1777731),(190,855787843854975118),(200,62870046276205269243494536),(226,184665178586120209),(227,222108194734179),(228,218259904036963),(229,224307217989731),(230,65289927187891973176606855),(244,10773132750418941878276),(245,10773348923201055662084),(246,10773348927599370608644),(257,810742502202318980),(258,60479649480721),(259,391835709247488007),(260,1026919682362613892),(261,1026919682631049348),(266,1324083581899038726),(267,1324114368627277863),(268,1324114368627269638),(272,70126220762165797121491079),(275,1035923583082487942),(277,59380540940329),(278,54710091898482133389811737),(284,252566065287037946912405921813),(286,2398315446753254703125),(288,15089914069593136472110),(289,55531914371117),(290,8560257638483614703761),(291,8295720954245783348075209745907716),(304,1806001728584532012),(308,2535563670948496279326200072478766),(311,12027736546106338050089),(312,9150521906049252991096),(347,7969961819876021706900),(350,1071953480082833553),(360,292766964148019217),(375,2535571103424878000936832075251758),(376,2150190453584401461496005454520324),(381,1842004136921817106),(383,56631425884201),(399,127005942497455),(400,60480052314174),(409,950360688592978068),(410,101166815166614),(411,104465954029718),(415,101167217877125),(429,2515281263158565420249917316825092),(432,9335174032858675683481),(436,1117010915222388856),(438,103366241099924),(444,1108009767241474203),(445,68727664451629),(457,8187682863),(458,75319768064036),(459,8633945525140149616802),(460,9445786914167316562065),(462,1053946228801650850),(464,1139539361270186146),(465,4612122903328927907865),(468,1053948428361777314),(478,11732678730511248998446),(483,1053948428495978658),(499,563006585048571945),(500,563017029469773901),(504,71335183677961894102401192),(506,8412530502476195242009),(509,1040435979473961110),(511,12953493525),(516,887298196832829572),(517,896305396087570564),(518,950348591616016516),(519,124804368744580),(523,1459212463857246212),(524,1459221259950268420),(527,972890232742617221),(533,70126110225840185393381574),(537,1468229559387799623),(538,1468220762757849094),(539,1468229558850871302),(546,9076766473647597731975),(548,1035945575865442438),(553,6174711875),(566,1787985130246430726),(569,810740302977540228),(570,15053020595190753755202),(572,923326993851793540),(574,1328598175166021636),(575,932334193106534532),(577,35738288857105),(578,986377388634980484),(579,549493036447842323),(580,119860593524899),(595,7969930302377627287687),(597,16913375373),(616,436899746557460497),(628,14351972260597132320786),(634,981902380739747986),(636,4612122914324849532953),(643,32040113230447829554610180),(646,139101174407316),(647,1139529467276443829),(662,118761685827734),(664,9076770979996205891737),(665,972894631594459269),(678,653651987263137681299793297412),(696,168797668150216573936684183442075429158916),(716,7674777876553801015436),(720,213861857525859),(722,130306959974522),(750,104463873523854),(751,1062975421309026341),(752,131404995559591),(756,1071984270166909094),(769,91816603738182),(774,8117454704923626340485),(775,35738289143849),(776,8389492827),(777,4612122903329531928601),(785,68726255394893),(787,13429788191944442740780),(792,130307430383788),(793,138554371571884),(797,19948161548430509430849540),(803,16040902862),(804,16040902830),(805,16040706222),(808,722994766375841373051123204116),(840,810742502202318997),(846,140754200232105),(855,138555311210682),(863,68726725247036),(882,1751936540138848260),(883,53332018831392),(884,1769950938648330244),(885,1126004373065261210),(886,1121513967375269952),(887,1751958533056086060),(888,1823994134176776196),(889,3318039),(890,1842008532686258180),(891,7748447747163028619411),(892,436884902143983641),(894,3252489),(895,3318025),(896,3350793),(897,3219725),(898,3186959),(901,3252501),(903,3318037),(904,3350805),(906,3252503),(908,833250047998459944),(909,3350807),(911,53332421550148),(915,3350817),(917,3219749),(918,3252517),(919,3285285),(921,3350821),(922,3186983),(924,3252519),(925,3285287),(927,3350823),(928,1769972931565568044),(929,1787960941393371154),(930,1783483730447679532),(931,1801498680323637266),(932,1819512527466643500),(933,1842030525603495980),(936,3285297),(938,3894670828973953087034601651904537),(939,1819486138784964626),(940,14352044320389790793794),(941,14499618272979467206722),(942,14794766178158820032578),(946,3350845),(947,3187007),(948,3910998008641085620268),(950,815249400095998013),(952,3252549),(953,3285317),(954,3318085),(956,3187015),(958,3252551),(959,3318087),(961,14942340130748496445506),(962,14647120165776485146642),(963,1153058410315186389),(964,14757800630218742456338),(965,136901949825159),(966,136903627808918),(967,262472305868950137102397882384),(970,3318097),(971,5704802357),(972,3318109),(973,3318111),(976,125908511531156),(978,12950091770787864870978),(980,80273342496875),(981,756685010740740136),(983,1026900988382969956),(984,954843394345042004),(985,864771401797632064),(986,1134987379439861884),(988,8523224517305122979973),(991,963850593599782998),(992,1035908187637710950),(993,684627416702812184),(994,80273342496864),(996,7121298999747529801873),(997,8634116662475946819734),(1001,125906229469332),(1002,12953395335),(1009,115458788458643),(1012,125908847091925),(1017,125908376821907),(1018,810728206269186100),(1025,68727664918605),(1028,127008022667411),(1030,136904701567160),(1032,1044961021927252132),(1034,307041169819187842248950251586),(1035,4612176960270029594628),(1037,569517707998579925212902785177),(1038,3726679202636424126496),(1040,9224493560170953719986),(1042,1139548151188299793),(1044,7932928706946014584982),(1046,15089828501747556081668),(1048,2150158273189152981948456065581074),(1050,436884902143926289),(1052,136904701313177),(1057,486444288650321940),(1064,17614339972785212019921104479910543366),(1069,1031448572636463213),(1076,144294180267732050023328590861336498552836),(1080,69219341984054532276715580),(1087,48518850248057717441857877894756474884),(1091,69218973125734253294755900),(1093,454900949786730537),(1095,2150098844208105591415721020260358),(1097,68915560935102388437680265),(1099,1117012568181407864),(1101,1012666085185398941849200246788),(1102,887298197302730884),(1103,486444289120182308),(1105,1116972980930379896),(1107,1044962122311188646),(1113,68726724976693),(1120,3800421139084214607879),(1126,14905261974123822055442),(1131,20771378196846996932004104412875571244),(1135,67627347927078),(1139,269902968825080357342314709038),(1141,1819512527936544812),(1143,1139548160517644476),(1144,1107989974287294614),(1145,846777897163497605),(1146,68725181653069),(1147,382838957635182617),(1148,106115020243097),(1149,7969952820925654245509),(1150,1071984270166614182),(1151,8188125246),(1152,1121531562716471480),(1153,1130524467246309524),(1154,77380587534779240031101076),(1155,50583374045204),(1156,15053020599039849799746),(1157,84122774044758),(1158,118211795656837),(1159,1157562001754161216),(1160,959375034605666356),(1161,216195324652494865),(1162,60480052568134),(1163,977380083239649332),(1164,119305065365528),(1165,936832844864536709),(1166,65287639638491247896166440),(1167,119307280056404),(1168,1049444273005002792),(1169,1062975421309026473),(1170,101709120864280),(1171,8338793068526037368872),(1172,9076843046387410722982),(1173,968378385838784662),(1174,1040450275608510614),(1175,1139529467276443853),(1176,3671532117247718723746310421553177),(1177,8389509182),(1178,118761685434503),(1179,9334908288592877338778),(1180,2435078316766309433348),(1181,828746454143238280),(1182,8633945523490613698722),(1183,16040730798),(1184,76473782309392211704676384),(1185,16711876777),(1186,6912868400),(1187,262470492037476332793191841836),(1188,1837528577592639554),(1189,968383332164452484),(1190,2150158270771006118243477641109550),(1191,1044962122311188649),(1192,37480611406061045989883948),(1193,9445872513899271258316),(1194,1153060609606779061),(1195,633901773306272447823716139170),(1196,972861642084778119),(1197,84122639433780),(1198,1139529467276443796),(1199,454896551270359060),(1200,135254360367254),(1201,1053947328648847525),(1202,101715094102056),(1203,119307280253014),(1204,136903627808903),(1205,1071984270166769830),(1206,1071984270166769833),(1207,139100570427540),(1208,139102516609205),(1209,9076770979995400429718),(1210,1153060607592603709),(1211,116010826121366),(1212,8560320698775009263749),(1213,46733808001044),(1214,1040432680804884615),(1215,968375086901149846),(1216,118209849352342),(1217,262472607989742584115451035652),(1218,8389361724),(1219,1012661248707172562111654150148),(1220,8389492796),(1221,15905824828),(1222,136901613223960),(1223,454896551270432809),(1224,7969822190145161461893),(1225,1044961022799683748),(1226,45633759518740),(1227,262468981064678267941168398340),(1228,2150190453584585897409895756611588),(1229,76170960756909156876255428),(1230,12953493657),(1231,454892702644117542),(1232,16040706225),(1233,262473514794756239832709087236),(1234,101167217803412),(1235,16980336855),(1236,9335097462319832735940),(1237,60479918178381),(1238,463926291520200745),(1239,563005485268770884),(1240,74357571811288038425936020),(1241,238708374114467845),(1242,1126026915603955899),(1243,117657945514008),(1244,990895282853150867),(1245,139100570427539),(1246,2048766033420227578026672261546020),(1247,139100570427525),(1248,8389492828),(1249,5132058759699407531524040141357188),(1250,15089616805076205092868),(1251,486444289657053225),(1252,1107991623554711702),(1253,9445602264932790042685),(1254,562985691106377760),(1255,68727664549933),(1256,562985691106320416),(1257,77379886400858658216100000),(1258,9445786914167316676770),(1259,1153058409375654072),(1260,16040648881),(1261,1787965337157812228),(1262,414377898519330836),(1263,563003285440184340),(1264,121509256011858),(1265,104466155307158),(1266,117659824562228),(1267,184665178586136593),(1268,563017029805154357),(1269,83015275585556),(1270,563017029805252677),(1271,103366442524836),(1272,12818792558),(1273,990895284665188492),(1274,125906430894253),(1275,414377898519330841),(1276,7674638263316085088398),(1277,4612100396326712680473),(1278,475423382946137693177195593753),(1279,563009333223923732),(1280,563009333827764284),(1281,14610298737421724516418),(1282,864795044452089920),(1283,68725651431484),(1284,563000536661000252),(1285,1130506872711053460),(1286,77380587498732848476881044),(1287,454899300049428518),(1288,382843355278901268),(1289,136901815607429),(1290,828761849185280148),(1291,382835108740366361),(1292,8117414157133011886213),(1293,136901815607460),(1294,136901949825174),(1295,9335097462319832473764),(1296,138552827412577),(1297,68725651243059),(1298,1135044007711178816),(1299,4612122915425703338009),(1300,68727664844892),(1301,8389435484),(1302,1040449725516685462),(1303,563000534983155732),(1304,106113610727566),(1305,117659019255848),(1306,945853788350218387),(1307,1745043),(1308,1040437078246555688),(1309,130300517253180),(1310,12818817127),(1311,20771337609745775615891122542405337132),(1312,136904768659609),(1313,87970930647182),(1314,14430150809),(1315,136904768684185),(1316,109411541114962),(1317,292766963879641105),(1318,648571125651152905),(1319,140754200363192),(1320,990910679572062229),(1321,12550561934),(1322,126455917699124),(1323,2150190464164088992289175953227824),(1324,32989308690468),(1325,495452589698629654),(1326,9445872477612233072813),(1327,7674633757517434462344),(1328,1121523316177813670),(1329,9076770979995400183955),(1330,118761685827731),(1331,563009333827960868),(1332,56631425687559),(1333,6912786470),(1334,60480052568102),(1335,1121531562515169464),(1336,1031423831812808851),(1337,16040648878),(1338,33551491928950896100589612),(1339,1031445275242807444),(1340,579414276066963901516975718545),(1341,6789217068525546537093),(1342,97925795604661681705484313),(1343,68725584339012),(1344,8744801644812892143752),(1345,65288783476258500376731781),(1346,6913015878),(1347,7248601136),(1348,56631426015279),(1349,118209849352345),(1350,972878685320454277),(1351,68727664844860),(1352,1107986675349635095),(1353,7969822190145161576581),(1354,1121523316177961144),(1355,846777897163456665),(1356,307041169819187842249554231362),(1357,1107989974488645798),(1358,1126004373065261234),(1359,846777897163235461),(1360,76169005032684438985973768),(1361,126458065182804),(1362,9076843046387410083975),(1363,9261373529272213880982),(1364,1022418282630906004),(1365,8781690634858913120422),(1366,1040432680938946695),(1367,855780147206471825),(1368,936845490254913671),(1369,8449437547608159715461),(1370,1108016912322150575),(1371,1107986675551035542),(1372,1040435979876712623),(1373,1040435979876737174),(1374,8560329700476370092167),(1375,101166815117462),(1376,9445602261634188050582),(1377,8117414159882596286597),(1378,56631627399206),(1379,6913040454),(1380,864788446912512165),(1381,684626311486185496),(1382,130855776862353),(1383,954842291477291049),(1384,6494006103054195196039),(1385,136904768684201),(1386,68726255427661),(1387,9335106449725394895010),(1388,103366241058964),(1389,7969952822021810364549),(1390,106115221471382),(1391,864770297587703849),(1392,972878685320454292),(1393,216195324518277137),(1394,77380587570812985120686244),(1395,125355601207437),(1396,22542404493329),(1397,9445602261634255282336),(1398,990909030103941189),(1399,563005482785480745),(1400,532369834048249402894339637383),(1401,846777897163571333),(1402,1747442840008957956),(1403,127008090284242),(1404,35738154770464),(1405,68916889132202542184530068),(1406,53332488593440),(1407,130307430383781),(1408,30075852460503479303299076365800906772),(1409,959370086871089316),(1410,91812442480676),(1411,876592),(1412,382843355748802580),(1413,14429986997),(1414,17249009729),(1415,8633945523490613641361),(1416,37480611392548597437677612),(1417,7969961822626411495577),(1418,56631627227183),(1419,14429888659),(1420,9150454357554480742416),(1421,37782916774043436552929324),(1422,3173137230899041058820),(1423,120960709206197),(1424,869298094323663008),(1425,307042076661112988414421516332),(1426,123314344747334449827954720),(1427,120960709206164),(1428,981897982156210240),(1429,4501496501875354673202),(1430,4501460462632102674469),(1431,106115490029732),(1432,563017030409093165),(1433,936845490254913669),(1434,1026918033095172228),(1435,307041169708493863709275947074),(1436,37480611536678080909770818),(1437,105563921317904),(1438,117658549403664),(1439,7637744768020833730696),(1440,70730204146703035830247557),(1441,3726656680787848798233),(1442,6494033124651959386247),(1443,55531042119757),(1444,14497276039),(1445,68726255525973),(1446,1819488887564034066),(1447,1040435979876712614),(1448,563003285440167968),(1449,16912310332),(1450,8389435452),(1451,9298185950425772728384),(1452,3099395315889445421062),(1453,14314961665113761153068),(1454,8389484636),(1455,68725651243067),(1456,563005485268770852),(1457,647216),(1458,106115490029716),(1459,7181475876),(1460,1761493),(1461,67077591769147),(1462,549493036112388155),(1463,123314344747336099095494722),(1464,68725651284027),(1465,382828510462550021),(1466,59380540940324),(1467,262473817100029646078455365636),(1468,68725584339004),(1469,6913015887),(1470,118761685926023),(1471,139101174407332),(1472,55531578957860),(1473,1108003718585270438),(1474,118210252128422),(1476,869295895299268629),(1477,106115019087893),(1478,10847144905045612494854),(1479,15906668685),(1480,56631627014151),(1481,990910129817288852),(1482,1153060609606778989),(1483,68723839295520),(1484,4501496501875354517541),(1485,37782953708079925550268453),(1486,108312969494662),(1487,9076838520244573429910),(1488,184668476852469765),(1489,414377896640176147),(1490,454917444138770437),(1491,414377900465856589),(1492,454889953395154949),(1493,127008023158934),(1494,968380035508904086),(1495,90712930852872),(1496,1153060608197435573),(1497,12953493652),(1498,1153060608130326709),(1499,7382483003),(1500,70730204196258027511496836),(1501,14905446628855839596585),(1502,139102516584612),(1503,995413179688255574),(1504,981902380337037398),(1505,14295769269),(1506,1468220762757849127),(1507,463926292795170823),(1508,1139547059999326328),(1509,9150557956290238251128),(1510,9445602264933595480209),(1511,15503909077),(1512,1319612968828518444),(1513,1824016129711505474),(1514,1783483733065171010),(1515,1121517267924459668),(1516,319778115947659271),(1517,7932928701997742473364),(1518,74357498235999620187865238),(1519,486444291670548557),(1520,1108001519562064022),(1521,68726725247067),(1522,1139510223473770644),(1523,1044953874766020741),(1524,1643868844672458756),(1525,70126147096801536703266948),(1526,8389451838),(1527,262472607952817576271285862406),(1528,32040113275489326943715334),(1529,68726255525921),(1530,70730019589193056174588066),(1531,53332488609824),(1532,8560081976655523119113),(1533,56631426162767),(1534,454914145603756037),(1535,563017030878896181),(1536,981902380739747991),(1537,75263749797764388233715860),(1538,15053020595191357734978),(1539,68726859538480),(1540,127008090284179),(1541,7342691439533838475398),(1542,14362673192),(1543,4612122914324513988628),(1544,8117414157133347389573),(1545,8744783632612264771732),(1546,59380137852945),(1547,7785255666367503343748),(1548,53332488224785),(1549,68723839320109),(1550,30830486412040401280090116),(1551,30225949706249592599789572),(1552,9335178527112722612397),(1553,9335178522162772713645),(1554,990912328840544404),(1555,1121526065091354820),(1556,6457112614906776092808),(1557,9076770979996407218326),(1558,815243901531111464),(1559,1121523316177813639),(1560,391859901389250585),(1561,104465953898535),(1562,1121527164602982497),(1563,414377900465627161),(1564,1153058409308528824),(1565,633896029395852148003835232401),(1566,77380587534779238151618708),(1567,1121531562716487864),(1568,136904567349432),(1569,869294245159903272),(1570,1031425481885761669),(1571,6107602964),(1572,454892702778163205),(1573,382843355748802585),(1574,463893304023654407),(1575,140754200363177),(1576,563005483121025065),(1577,68726054076466),(1578,990910679573217413),(1579,68725986992195),(1580,3210102786537310855175),(1581,120960776315013),(1582,10625756967208590057505),(1583,47833453633555),(1584,8449455562006065258644),(1585,1071984270166999255),(1586,1071984270167023831),(1587,5839020054),(1588,887308094182588581),(1589,7969714099905612644485),(1590,8523368657784919343254),(1591,55529833930793),(1592,1031443076219551892),(1593,25390246427772384673071110),(1594,1153060608667254977),(1595,7969862735735947427976),(1597,55531914502212),(1599,1040432680939102358),(1600,869294245831540884),(1601,8560329700476840345736),(1602,70125593703468927250366550),(1603,19949194593122984313012228),(1605,1153058409308528856),(1606,140754200355032),(1607,972894631594926228),(1609,10847149439983603220486),(1610,7969822190145161576583),(1611,118761685901447),(1612,1108003719927611527),(1613,843843),(1614,60478508638253),(1615,139102651064525),(1616,139105066983577),(1617,1139527816666587289),(1618,1153060607593439420),(1619,1031445275444158612),(1620,1031445275242569881),(1621,968373436022988947),(1622,990910679572709523),(1623,6678482550991082406036),(1624,972878685320454279),(1625,1044962122512498852),(1626,127008962560169),(1627,7969930297429825101957),(1628,9335097462319832506541),(1629,60478508769321),(1630,562985691106394148),(1631,10773348927599706152964),(1632,564565946697609663853907591316),(1633,7382507579),(1634,8560320693277451485382),(1635,8560329700476370673800),(1636,712771),(1637,7859141737249454194841),(1638,1108005919353659542),(1639,118761685926041),(1640,7859069662060277170216),(1641,53330676531217),(1642,968378385436033174),(1643,121502545084448),(1644,68726725238869),(1645,16711983257),(1647,981897982155882520),(1648,130857387729111),(1649,6789122479188201242757),(1650,6789122479188201341073),(1651,35738288988192),(1652,828750302635262088),(1653,6789163015433339715732),(1654,1026920227352682521),(1655,139102651064468),(1656,1153060609606721724),(1657,84122774044768),(1658,1130524467044843668),(1659,6241755184),(1660,959366238378991749),(1661,137451705696443),(1663,139102516584617),(1664,130307430383793),(1665,436884902009765913),(1666,563017030140862524),(1667,1139547611432943809),(1668,127008962699433),(1669,307041169819187842248950194242),(1670,106114214838422),(1671,5369094183),(1672,3984951630216428855321),(1673,307042378892567893171361120322),(1674,563017029805154349),(1675,2150185511497016057562679470309412),(1677,32039744295566358048260140),(1678,1022438075987951764),(1679,68725651284021),(1680,136904567357609),(1681,1121515609998917656),(1682,74357719601440899483353238),(1683,1116976830227726456),(1684,1108016365720871081),(1685,8412679160296561352741),(1686,19948751844240868136501252),(1687,2028404386586195586886435954900998),(1688,32038674249289998237229062),(1689,16711868585),(1690,119860593524832),(1691,1139532215585275928),(1692,14497276051),(1693,454892702778335252),(1694,8560118009301034123397),(1695,1071983716921057446),(1696,1107985025880760470),(1697,968389931314954393),(1698,262472305979671137239970709570),(1699,884815),(1700,103366241099940),(1701,19949194593124084025966596),(1702,14610298741270619193410),(1703,1031423832416788613),(1704,990909029164458132),(1705,120960574496901),(1706,8117526774614708363397),(1707,130857387729065),(1709,215426352397799688820620312580),(1711,262474119257666047147430658054),(1712,831924723608170158328480210953),(1714,490945691066671136),(1716,3726656680787848798228),(1717,382835107062530056),(1718,1108003719927242902),(1719,283753167957860360),(1720,108308070047764),(1721,1139548160517701825),(1723,139103590605013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652720,get4 s2652720 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652720 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d545808b8b0471 0x16d211cc22d1262 0x21bc1a185011712 0x137c11c8401080e) (w 0x146c606422d845a 0x1d5a116c22d0473 0x307a12bc1ed04ae 0x1a9435d44078252)) (q (w 0xbc16b82368eab 0x12544e04931804e 0x862580c56b09fa 0x32fc0f6823504aa) (w 0xe9c5904b87971a 0x8341a18adc9713 0x100460f4b8b8466 0x172c3354c0d8252))) (q (q (w 0x31722e5c367176e 0x163c62ec4750e4e 0x100416b859510fa 0x2dcc013802f046e) (w 0x311c1038493181a 0x137c27f822d0a02 0x8dc2ca8c5c98f3 0xbc5c58c7898bb)) (q (w 0x8b40938c0d004e 0x13fc2808493040e 0x135432a4b8b89be 0x181430387710f26) (w 0x1cc2ca89a30832 0x5740ad84b700e2 0x10042498b8b0a42 0x137c27f8501188e)))) (q (q (q (w 0x172c1ec4793845a 0x2eec11983b90d52 0x54c43b8869197e 0x1cc45c3800b0e8e) (w 0x55437487370de2 0x137c2c483070256 0x1e4c07980f9045a 0x21a62a58c048b97)) (q (w 0x137c4348c0d09f9 0x143455048698256 0x21a426f8b01079a 0x2c37a87470b96) (w 0x3bc116830709be 0x4ac09380f301f2 0x556664879302aa 0x91c37a8cbf18b1))) (q (q (w 0x7b462c42478e66 0x9643a3872f0016 0x1aa42e786da84b3 0x2eec1e985cb8466) (w 0xf5a2e7c731197e 0x7b4335827d0dae 0x8d411b88cd0b9a 0x1bc460e87310b9e)) (q (w 0xb5c13745cf896e 0x12dc0af85cf0862 0x96412387810a42 0xf642e48b6c848f) (w 0x2eec47586a9176e 0x1734335426f8596 0xf6c43f88cd0dae 0x1bc460e873104de))))) (q (q (q (q (w 0x21dc123806d02b2 0x3e40798c6704b2 0x148425b8307045a 0x16243c984df02aa) (w 0x8cc65f823482ab 0x1e4c1ff8154845b 0x91e2498c1e82ab 0x307a12cc1551091)) (q (w 0x9c4d1426f804e 0x1736290815d096e 0x260c2ca802702c1 0x173e26f850109fe) (w 0x55442788411092 0x1e4e0ba81968e8f 0x14042498c470b99 0x166a434c4df09fe))) (q (q (w 0x353443fcb6f174e 0x20b44ed88490b0e 0x210426f812b02a6 0x1d1c07980f9109e) (w 0x16344d148cd82aa 0x1bd443f84749307 0x6a42c1815f0096 0x213c420883f04b2)) (q (w 0x12dc3a380f301f2 0x55446684df0a42 0x5541ff874682ab 0x96635b831682ab) (w 0x18143058bff10f9 0x21fe07d88608e8f 0x181417b89871809 0x233668881df142e)))) (q (q (q (w 0x81c4338c0d0b99 0xbdc33549878802 0x21a4137860b0c12 0x81c203426f82ba) (w 0x81c4c3826f0802 0x14042498401188e 0x2182137c4df09fe 0x124c2008c47119a)) (q (w 0x9bc26f84ff0a02 0x1bc43ab426f82aa 0x1a841f48474880f 0x9ba466c58d0b1e) (w 0x215a137c15510fe 0x163c62e498785ae 0x144338987079a 0x13fc2498b73188e))) (q (q (w 0x3e4280802f046e 0x9bc038815509be 0x2a8643e8d1a930f 0x12ec39b85d11719) (w 0x8dc14b89470e82 0xfec46e4b018466 0x2c0430385d1078a 0xbd41ea82791542)) (q (w 0x285c18b82f30cce 0x8dc1068297130e 0xbc093851f0466 0x1404623815d0926) (w 0x3e40388b7309fe 0x137c13780050002 0x79418b40058b12 0x12c2a6426f870e)))))) (q (q (q (q (q (w 0x20b4290815d02b6 0x314c1ad454d8e02 0x1bd421b82f70b3e 0x1df4290815d0096) (w 0x163c23a8a03105a 0x105462384ff0926 0xd6e26f80fb0a02 0x3ec2e780051091)) (q (w 0x1441e8841109e 0xe2c598415582aa 0x44c1a3896e8b9f 0x2a861c18754930f) (w 0x251a583c2d7160d 0x1d12598c42f0422 0x261c474446d88da 0x179a5b6c80110ce))) (q (q (w 0x7441394b87844a 0xcec19e83bf0786 0x8c5d04b8b80c6 0x8c01582369743) (w 0x30161a38806974f 0x303630586090cd5 0x12c625884b90ca9 0xc5a161c2c30e89)) (q (w 0x8da25cc1d9070e 0x1dd420c4c5384f6 0x31761e283f698b3 0x1d1459887391719) (w 0x1dcc20c4c678466 0x1dce249856f0f3e 0x16823cfc783038d 0x10644d1876f085e)))) (q (q (q (w 0x124c3b986b50cd6 0x31e61a681688ee7 0x31f616782c50e89 0x32262b585631405) (w 0x8ca161c2cd0585 0x1d1416182970c76 0x2962161c00913b6 0xb0c11842cd870a)) (q (w 0x1402161c0091332 0xca2123c4ff048e 0x12c5ec4a5986b2 0x13c023823297b3) (w 0x6b25eccbd90a42 0x23ac1eb83d905aa 0x20520d6c1d9061e 0x124c591865d0b26))) (q (q (w 0x13fc2808c470972 0x324616b8b63160e 0x123466ec4950cb9 0x33dc40a4cfd9346) (w 0x11ce01b847299ef 0x33de5b1854b19ed 0x33764848cdd08e9 0x165c32e84951645)) (q (w 0x2f640ec830f07ba 0x2d8c5838cdd0062 0x160c26f8c9105ae 0xf741878bd88b07) (w 0x13f45b785950062 0xb5c5b18b070b06 0xf5a2c1c4df1922 0x1b6424a8b23070e))))) (q (q (q (q (w 0xb5c5b18cbb0cba 0xc40d68bd899bb 0x123423a87830e4e 0x33dc27e858d19ba) (w 0x2c1c5b18c910b06 0x55400484df05ae 0x74c0e88338835b 0x181c3b383bc8b07)) (q (w 0x1e74305825f04ba 0x1404249856f102a 0x16342c784df09fe 0x6b40aa80090b12) (w 0x3f42c7898284bb 0x1d9e2c488768e4f 0xd343ed813919c9 0x19743cec2d90372))) (q (q (w 0x1624393848d092a 0x1e7467b472781de 0x232c3fd872709fa 0x137c12e80ef0ece) (w 0x16240d681550012 0x252417b86f4835b 0x14044218315082a 0x356a12ec1df09fe)) (q (w 0x105417b8727896e 0x137c280831504ba 0xb0a12ec1df0012 0x19ac30d879d85ea) (w 0x11d42cf8b750aa2 0x24e429084b7183a 0x3d407e8b670826 0x2f64004825d0062)))) (q (q (q (w 0x15ba4c1c4df03be 0x13f45c0854b1a9a 0xc44ed87a31306 0x2f6412e80fd01ea) (w 0x137c0d681df16ce 0x307a0d6c1550012 0x175a4c1c00905ee 0x251c0e4821114ea)) (q (w 0x1dcc335858f1406 0xc4c0ec83850d6a 0x159c4c18c0d062a 0x140462384ff0ad6) (w 0x2d4a4c1c4df0012 0x163c4d14c918d62 0x241848c9119bb 0x1dd40e3430997b2))) (q (q (w 0x12ec02785d70832 0x1dcc4d1866b0a42 0xc2460683130d6a 0x13fc2b585671306) (w 0x137c0048501188e 0x232c6338b00838f 0x199c17a838d052e 0xc5418b8233046e)) (q (w 0x71c00081dd004e 0x140462385670ad6 0x71e26f800909fe 0x13ec3608495183d) (w 0xc345ec830b0cc6 0x2407a80fd09be 0x276c3938c888613 0x3d407e84df17b2))))))) (q (q (q (q (q (q (w 0xc2427e8b530012 0x137c358830d0616 0xc44664309838e 0x137c1848c0d0012) (w 0xc3c4c2430b838e 0x137c27d830b17b2 0xc2e0aa81ad038e 0x12dc360c12d0a41)) (q (w 0x2c23a87170e4f 0x3f400484df0062 0x10c4535400b81ea 0x1a8433581c90426) (w 0x137c60680091912 0x152c2b5800b0b1e 0xc24606830b09fa 0x137c0d68155038e))) (q (q (w 0x19ac312879c8063 0x148460e859f16ea 0x2c49c84710aa2 0x2f6412e80fd01ea) (w 0xc40ef8ad516ce 0x6b40aa800909be 0x1cf42e58b8c8017 0x1c4c36080090f06)) (q (w 0x1d5c5a680090eb6 0x1064001802f004e 0x243c187590ede 0x13fc2808493188e) (w 0x1cec5c6403189be 0x24e438b802f004e 0x14842e880db025a 0x2401884b70976)))) (q (q (q (w 0xc626f85010cce 0x2f6462c873104ad 0x124c01880070002 0xc626f84ff0a02) (w 0x234443b8b7f10c1 0x2c0aa8030825b 0x2c0aa8b6c8063 0x2454c40318062)) (q (w 0x311c0188c0d02aa 0x137c27f85010926 0x6b63ba87308063 0x33f2018c5890061) (w 0x13f20e3cba70012 0x71e16b81c719ee 0x101c4d281d717b1 0x2004606834701ae))) (q (q (w 0x726077800904be 0x2426f8b07038d 0x21da0e3c58f0b1a 0x71c07788610a1a) (w 0xc4005815511a2 0x18ac10140318b12 0x95e0318272838f 0x1f2a12ec063078d)) (q (w 0x18c4d8425f80c6 0xc2603189d484e7 0xe72185c0630741 0x18c4cd439d80c6) (w 0xe5e03183968743 0x274a1d4c0630751 0x18c4b143c780c6 0x172e0318ad6880f))))) (q (q (q (q (w 0x255a009c0630025 0x18c58746c180c6 0x6603180188e2f 0x2d0200ec0630039) (w 0x18c5fa473b80c6 0x1dce0318bb88eaf 0xe623cec06314f1 0x18c61d439980c6)) (q (w 0x18e031893c8f97 0x24f611486b10061 0x24e600480d51271 0x8b20e4c1c910cd) (w 0x12dc290804f008e 0x1c2438687590e5e 0x1c00080ff0392 0x12dc6af422d8012))) (q (q (w 0x24e600489390a42 0x1cf43ad86f30e4d 0x8c0158b8d0e6e 0x8b400489390006) (w 0x1cf609887b48e4f 0x2f64460872f197d 0x137c07f8c870e1a 0x8a400280090016)) (q (w 0x1cbe0dc87fa8e1b 0x2c4308bb310ed 0x23062c480ef0452 0xcda49cc0130fe9) (w 0x1f0c10689578292 0xafc08581d70462 0x2c846228b65165e 0x1ff417e83a5078a)))) (q (q (q (w 0x258e3978343133a 0x1fd41f982851821 0x5cc02e83a904ae 0x67c0e882b302ea) (w 0x4e41e283370336 0x1cbc4b187ef069a 0x2c00289070aba 0x8a42c487671182)) (q (w 0x1cbe16b865c8567 0x172449989cf11d5 0x352c06b85210cd6 0x163c3c1822d0e1a) (w 0x163435083e90e4e 0x1400484df0016 0x2e9a116c2290566 0x8b6159822d05ae))) (q (q (w 0x2d4c49983cf174d 0x137c11686070392 0x8a449e800b000a 0x24c428041c98566) (w 0x337426f82b30392 0x311c28080050012 0x137c0e484ff0ad6 0xd1c07241c98452)) (q (w 0x219c6068b5305e6 0x1426f81c91002 0xc4114893d0016 0x11c29040318452) (w 0x90c1c740e5846a 0x2cc458a82308393 0x12dc6af8947045b 0x18945ec8d4b0a42)))))) (q (q (q (q (q (w 0x1af436186a50b5e 0x14004800b16f2 0x13f420a8ad50452 0x321a159c03109be) (w 0x16a45ec866b01ae 0x242a886110b5e 0x1b0e06b866a8b93 0x270438885a901fe)) (q (w 0x13f420a86a1119a 0x14004800b09be 0x16a648380310452 0x1c36150829f1265) (w 0x1c9e35083930462 0x1484335859f1abd 0x1a8400380d501ae 0x2e942cf8b8c9183))) (q (q (w 0x3fc00080230056 0x1cfc38888c10047 0x2426f858f119a 0x2c018856b0a96) (w 0x1c462d48229000a 0x19ac17c822d0e91 0x167c2d986b30c4a 0x1ace3598b2a845b)) (q (w 0x8b2460c6ef16b5 0x72429086bb0b5e 0x167c33582f901b6 0x1d416c82308393) (w 0x16b43938b8d0432 0x357c29080db0cd6 0x1e0c35080070392 0xd9c17d40758012)))) (q (q (q (w 0x16b42d7866b0d76 0x1d9403a86f517b2 0x1a84466873f0e02 0x1c4428084150b1e) (w 0x137c2d4854b0ad6 0x8a400280090016 0x75c5b340758062 0xd3408983a50652)) (q (w 0x1d4400886710fa 0xc4114800b000a 0x12dc10780e480eb 0x1c3c3ac86ef1776) (w 0x2407f8c870e12 0x1a8459589c081cb 0xe2c2e480e501ae 0x13f45b882b3082a))) (q (q (w 0x2c00284df120e 0x396114803115aa 0x167c1168b9b0b61 0x1c2c39c802281ff) (w 0x1e0c1168d5e8047 0x9a435d41c9800e 0x72429080db0d66 0x21420e4c6a10e4e)) (q (w 0x1b6c17c80db14ea 0x76c2d688eb0cd6 0x1e0c35084df0392 0x152c0188ad50b1e) (w 0x1c11480050012 0x148407f8d5e8393 0x72428080d501ae 0x163c3c184df000e))))) (q (q (q (q (w 0x3942a5803115aa 0x8a403a80050012 0x1aec1c1874281ab 0x2f642d685af0cd6) (w 0x8c280841513b6 0x163c3508a0301aa 0x2c26f80e50a96 0xc456a80050012)) (q (w 0x2a5a011c22900ea 0x2d4c1a381d706fe 0x8c400886716ce 0xc4114800b000a) (w 0x16243fd40238d62 0x1611480050063 0x8c2c4898711a1 0x8a40058861000a))) (q (q (w 0x743da40058b12 0x8e583887c8017 0x1fb203ac5891195 0x11d206ac00502aa) (w 0x114c07984131136 0x137c5fe84ff09fa 0x3960da8b3a81af 0x24e207fc42d0a41)) (q (w 0xc920aac01d0032 0x21c20e4c1d3039e 0x18c1f9420f8822 0x1eaa134c25d045b) (w 0x18a159c013003a 0xbe61fe83f7077e 0xe6c2e5806315d5 0x26c02042fb85f2)))) (q (q (q (w 0xe6e331831086cf 0x3561a3834501a9 0x114e40389e90fdd 0x2a2d4c5f11965) (w 0x1d22005c0130032 0x1fea2e4c381070e 0xe6c35e46b390fe 0x27c05086308e03)) (q (w 0x33aa318c18f0da2 0x32bc42447098362 0x1c4630b85b68e17 0x57a393c0af018d) (w 0x4443e2485180d6 0x5d412b4871820a 0xc2c0c78189013e 0x9fc39481ea90ff))) (q (q (w 0xbc35d86e50b5e 0x312c18983170cc6 0x1407d812b0252 0x24e60fb8d489263) (w 0x24f61e583c904ad 0x215a116c1750459 0x2ca24b1c0d50696 0xa2436949838aee)) (q (w 0x21843e988c69337 0x42c08e87c28fa7 0x1aec2d78246933b 0x140433182f7005e) (w 0x26c626f8313062e 0x274e1c381e50621 0x31fa159c0190565 0x19f44a749d585fa)))))))) (q (q (q (q (q (q (q (w 0x8e24f4c5f718fe 0x87c5a74a6b800a 0x2a5e41688cc94f3 0x50c50288f30f65) (w 0x21ec02189d5063e 0x3e417e889b0dea 0x21bc3f888cd01e6 0xffe53584df07fe)) (q (w 0xe940ba80631641 0xe941948189039e 0x137c27f855d14d6 0x29e43e048f3836a) (w 0x2c843d782bf14ae 0x24e417e87d5078a 0x29ac1d2810b023a 0x6d435083e90802))) (q (q (w 0x137c28084ff11e6 0x9a21ffc3ff0b12 0xffc43b426982ea 0x9a40c443ff8b12) (w 0x2182134c3f305ca 0x29ac4b1858907fe 0x23ce28688d087ff 0x1f1403180e1126d)) (q (w 0xbf45c483a703ea 0x234409687d5078a 0xffc47981b5104e 0xdb2096ca6b0b12) (w 0x8744ab43a78766 0x1624096887687ff 0x67a096c58910c2 0x33cc38548f3876e)))) (q (q (q (w 0x6e4002832903ea 0x29ac0898589074a 0x1d9c002812d0e32 0x29ea096c58910c2) (w 0x5243e2470b85fa 0x10542a647198286 0x153600284df09f6 0x16d407c862503d1)) (q (w 0x167c2a685010b62 0x1c644ea88c901ae 0x137c46687330e16 0x163c2c6812d000a) (w 0x29ac3e980d5111a 0x29ac1d388d10b12 0x3562c487fb0b12 0x1634483854d0b99))) (q (q (w 0x137c2908403119a 0x137c28086a107d2 0x7a620a88c681af 0x1aec30a85fd0b89) (w 0x7a40fb893906fe 0x1a843fd80d7105a 0x124c23a84110b12 0x10042c7858d120e)) (q (w 0x205426f80ef0a02 0x163448384930b12 0x3bc28084010b1e 0x29ac09680d509be) (w 0x35e31f86da81ab 0x29ac0d88139195d 0x35606a811301aa 0x2182096c1a902c1))))) (q (q (q (q (w 0x35606a81e98b12 0x1a2c65a8a731a51 0x1404077893a874f 0xd4426f80950272) (w 0x173613f83108a9b 0x1c2e36d864f07ad 0xe2435d837b11d6 0x1acc28047d38d42)) (q (w 0x35426f854d060e 0x162400288490b12 0x24f44f182568a9b 0xea4116819a902b) (w 0xf5e1c983d6845b 0x1f5443b83891361 0x33ac07788710086 0x153420080d50362))) (q (q (w 0x1f562c4813906a2 0x10042c7858d1a15 0x3bc38449378b12 0x4e43ea8937120e) (w 0x8b2384c54d06a2 0xe24328422d957e 0x1f5631f86568ca3 0x49c11649638726)) (q (w 0xf140da835b10d2 0x194443b87fb104e 0x1c242c4800509f6 0x233439980d50d42) (w 0x205a116c54d0802 0x8b448389c101fa 0x3542a6858f0b1a 0x324c1d3887a845b)))) (q (q (q (w 0x29f468d8667052a 0x4ac017838d070a 0x21e428f8a971262 0x1944492835b10d2) (w 0x1ccc2c480d5000a 0x1d643b788cd0e7e 0x16342c786a107d2 0x8b41a5854d0802)) (q (w 0x13ec22987f086b7 0x8b41a5835b01f6 0x35418386b10d42 0x1532116c7090a9a) (w 0x1fea116c22d126e 0x1c2411684df186e 0x162442480d50b12 0x7446864005800a))) (q (q (w 0x8b60f5831481ab 0x7aa1adc3c9080d 0x121f4c31304fa 0x174c46e400580ea) (w 0x1824303820d043e 0xf1c16f83a888a7 0x4e413942f985f2 0x5240a188a289f7)) (q (w 0x194653985e48a9b 0x29ca384c41108c5 0x34fc19b87338572 0x1dbe10f89e918fe) (w 0x253a40bc589119d 0xcdc2fa88fd0e66 0x1cce343833d0cfa 0x2d120f9c1f3143d)))))) (q (q (q (q (q (w 0x18ac12b486980f6 0x8862fb8220919b 0xca2483c1371239 0x195a48ec113073a) (w 0x20c110492584ee 0x21a617388688443 0x215a177c61d05dd 0x12d432b4931875a)) (q (w 0xc342da49378cba 0xf5e1dd83d6861b 0x1cf24d8c2c70fa9 0x87c399473d826e) (w 0x7e421285c48e67 0xbc58449e38bfa 0x281633785c093d3 0x64e13481930311))) (q (q (w 0x118252bc2bf0cb5 0x158c4a34a6b8986 0x16b42804a7b8ad6 0x28f651e833694fb) (w 0x2a6a54bc1a71831 0xd021f1c06307c6 0x5dc0c34a998796 0x253c2288250830f)) (q (w 0x6d417c4a9b843e 0xe9c15c833685f3 0x33a56bc21f1aae 0xe1c0f54aeb8162) (w 0x7aa580c313062a 0xb6c60a4b0f97a2 0x2ca613e89509643 0x3b2399c3530e65)))) (q (q (q (w 0x10c452d4b2b8ce6 0xb4c6984b3b8256 0x260e2bf89829683 0xaae1fb82ab0d81) (w 0x2d164648c39118d 0x279a155c2ab078d 0x69c0e243c7834e 0x8dc39c8c7c838b)) (q (w 0x25d442149e7971a 0x135c2314975862e 0x2d4e54e8256969b 0x67a5adc2890405) (w 0x6e462e4b6d8576 0x2dfe0468ce296f3 0x17025c4c08102c9 0x17020e3c5bd038e))) (q (q (w 0x16a25cdc4250402 0x2b025d3c42503f2 0x2aa560c1b90272 0x19442f34bb3855e) (w 0xd041118b528ca3 0x2db412b4b538d16 0x2db6181832b11fa 0x91a5dcc03b0411)) (q (w 0x160a123c79705ee 0x10744d44583878a 0x2d4e49e8b529353 0x95a5e8c68b1a49) (w 0xbdc18a4bf599f6 0x8c449e8c329823 0x307e26b80c89833 0xbb25cfc93d173d))))) (q (q (q (q (w 0xab606880c9055a 0x2db2619c93d04bd 0x1f025b6cc33127a 0x5a45498cb1020a) (w 0x5b261dc3550a92 0x58262cc3550272 0x2b8262ec073034a 0x231a570c1b106aa)) (q (w 0x1ab44664c678b12 0x18ac49e8bf4919b 0x12445914bf58da2 0x3226036815e990f) (w 0x195a648c6150fa9 0x11f410c4caf8502 0x1b3c46686d29967 0x88c54c48cd8616))) (q (q (w 0x18ac4cd8a1e9533 0x32fe36c865a9337 0x12b266ec2c70b91 0x10742bf84d90142) (w 0x7641884ce38c52 0x23345b68b9e99d7 0x2db634585a31336 0x2a6250cc1111431)) (q (w 0x155c27a4a998d16 0x26d41be855781d6 0xbf467c437d8606 0x2e7e17e8d4e936b) (w 0x265a4eac34513a9 0x1a245ee4997880a 0x18ee004863a97bb 0xbea60ec4031839)))) (q (q (q (w 0x72413942fb8696 0x9ce20089a28393 0xf8a4d1c4031abd 0x17dc54d43e387da) (w 0xbbe30282ee9537 0x2cc2473c60511cd 0x6d413444038806 0x64e0da819284d3)) (q (w 0x2ed2598cb671a2d 0x6cc4344bb19762 0x2ed61858bf490d3 0x19d435681f304ad) (w 0x21c40b441f3976a 0x21c60d881391962 0xff63668d0107f9 0x2fd633686790681))) (q (q (w 0x2abe49e8aaf1029 0x33ce21285f908c9 0x33de0af806908c5 0x23fa60fc0b1183d) (w 0x19f419d4cf991be 0x110c2054cfb8cde 0x25be4ce896e99fb 0x3072680c6750d9d)) (q (w 0xae41d34d0b8b1e 0x345e18586d09a23 0x28d24bac1df12e9 0x23ac1ed4a3589de) (w 0x232c44686f11a33 0x1c44af838705ae 0x77c608816100da 0x1b4434f86da9a4b))))))) (q (q (q (q (q (q (w 0x210a694c8430c2a 0xf44694863f11ce 0x163c18b837f0702 0x22ac446857d0b1a) (w 0x231c69281df000a 0x34962c4884910c2 0x8dc694c0490431 0x1d0439b8d289a7f)) (q (w 0xf6c1c08387053e 0xc24afc2d712be 0xec6014d259a4a 0x16f40e3828d0d8e) (w 0x300e21089930f0e 0x17b434185a31156 0x349669280050b12 0x205a18fc67f063d))) (q (q (w 0x13bc4ae4d259a4a 0x110c0334d49821a 0x1e1c4554067844a 0x162448786830be6) (w 0x349669280050d62 0x2b0a63ac57d18e9 0x10844c981c70076 0x352e2d1857d0bde)) (q (w 0x205a6a7c03b0a31 0xb8c3604d259a4a 0x8bc18b4d5987f2 0x17bc4cd4d5b87ba) (w 0x25d443c8c330b46 0x204c1b1815b024e 0x1b8a4cdc68f10ae 0x74419e4d5d8d1e)))) (q (q (q (w 0xb0468c4d5f83a6 0x12e43788d5b0b92 0xc2c18f85169ac7 0x26c08f818f0846) (w 0x279c17a8314863f 0x88c179834093cf 0xeac2e5831304ba 0x21ca1d5c68b06fe)) (q (w 0x358e44288b11ac6 0x19e419d83b719cd 0x356c1bf868b0d9e 0x1c46b1857d1336) (w 0x4a40938363000a 0x212434781610256 0x33741ed499b9aba 0x266a66ec8eb07b2))) (q (q (w 0x339a4cdcd250b12 0x58403886f111d6 0x216442b8c3304ea 0x357c4cd883d10ce) (w 0xd8c09381290256 0x56c3458d250d1e 0x25d446688c69337 0x357c619857d04c6)) (q (w 0x13243974d5b8d16 0xd8c6ad88aa9ac7 0x7745c64d5b8d1e 0x1c843748735171b) (w 0x35746ad47238e46 0x349409380050b12 0x22aa6b3c58910c2 0x35e60028d758b12))))) (q (q (q (q (w 0x1f6c38c857d063d 0x342c290431f904e 0x356a685c66905ee 0xd8c2c48d79063e) (w 0x574039899b0346 0x349434780051ace 0x1a2c6af8c32863f 0x30ce00288aa9337)) (q (w 0x356e04d811f031d 0x21846928d5d063d 0xc7e2c488490b12 0x3562692c0b1033d) (w 0x359e1e288270afa 0x186433384170b69 0x35ee0ef8843062a 0x13b406380b10025))) (q (q (w 0xdc4cd8a7707da 0x264c4d4862b0076 0x10842f781c70b7a 0x15f46bd88c70b46) (w 0x1f6c41687771ace 0x584034807300e2 0x49c1d5888d1092 0xde4308827000a)) (q (w 0x359e2d185ef1325 0xf342e38723035d 0x1c8e430888d1092 0x2fd410c82951769) (w 0x1ba4463820d0e6e 0xb640ee81df046a 0x55c391857d13ce 0x49c09483c5006e)))) (q (q (q (w 0x2234465831f1866 0x171c4248207104e 0x231a01bc58910c2 0x55e0eb81df1ace) (w 0x5740388d0b062a 0x58210cc2070b8e 0xdc0d181bb149a 0x30cc42488610432)) (q (w 0xde0188589063e 0xd4c0d489eb0edd 0x1445a88ab10e6 0xc7e2fa8c4e8433) (w 0x1c8e2fa83531201 0x297a3b7c9a10499 0x1c8c46749a18366 0xdc34582190b12))) (q (q (w 0x253c54c8a728433 0x1b3c68086790bca 0xc7a391c21f0d16 0x17dc69e49e78dba) (w 0xce42a6830300c6 0x1a2c1a583c51a1a 0x92a2a6c837043e 0xf8412e86cd051a)) (q (w 0xd2c63f83370cf2 0x15321f0c2fb043e 0x86601b821913ce 0xf740b082bf17f1) (w 0x56c1e886da8a9b 0x29cc15c8bf5024e 0x1a7c2f2894f0c6a 0x1a2c2be86cf1a02)))))) (q (q (q (q (q (w 0x1c8a4f3cd79043e 0x15f4680894f1492 0x35e44f383130cd2 0x934043871893cf) (w 0x1f6c18582e11532 0x15340d481a5104e 0xc4c18b82f303ae 0x153610f89e706fe)) (q (w 0x7a24f3c2d311d5 0x25e22a6c7670a9a 0x15324bcc5a303f2 0x86601b82191aba) (w 0x253c0eb84c10edd 0xbcc33e88fd062a 0x23c205454d843e 0xc142a6894f154a))) (q (q (w 0x153634581d30cfa 0xf723b7cd111aad 0x86247ec3d913ce 0xf8210cc0370bee) (w 0x68c0ad81270756 0x2a440ae42fb85f6 0xf8c12880690a9a 0xd2c10f868b05f6)) (q (w 0xd2c2c185f703d2 0xde01b868b0432 0x172210cc0270b69 0xbee66e88fd04aa) (w 0xbd418943ab8de2 0xc601b803087c3 0x26e201bc10d0fe9 0x43445143e3821a)))) (q (q (q (w 0xc5c13b83dc8a9b 0x17cc48049b9870e 0x1a0c2f987869203 0x24124f3c6dd0f0f) (w 0x112c28b49058afa 0x17dc33a8677129e 0x137407f894e93d7 0x11d428b8d1d105a)) (q (w 0x27ac4a9848b0836 0x3fe2be89050bee 0xaec391817d16d9 0x355c1d3876f0e32) (w 0x15f407f85f112f2 0x163c44688cb104e 0xc407b80ef0b1a 0x5f60ef889e81ff))) (q (q (w 0x3dc0ac806d0755 0x55c11b43a781e2 0x223442482d7074e 0xc407f88771196) (w 0x3fe2c480051156 0xeaa0abc1a907b1 0x3c407b812b02a6 0x3fe37180fe874f)) (q (w 0x87c1a581931a19 0x2e1c23f4193904e 0xe422a844b1a6a 0x19dc28b895d0836) (w 0x352c60986d10cea 0xf8c0c4818f02ee 0xeb43458827036a 0xeb42be81930afa))))) (q (q (q (q (w 0xc407780051156 0x5cc3d8403981fe 0x3fe0c4818f0136 0xe60f485890071) (w 0x8da095c12b1911 0x10c60e4193847a 0x137421185210f8a 0x150c4ae8d490a32)) (q (w 0x3c42be85c70b1e 0xc211ec0ef01ee 0x8f4465888d074e 0x8f601c803110ee) (w 0x13bc27684890815 0x10ec22184230836 0x150c23384690a26 0x74420643a78be6))) (q (q (w 0x19ec27785e7154a 0x144c28c8035089a 0x1a0c2f98543074e 0x279c2c4823c806b) (w 0x55211ecd790072 0x13b420d80d3097e 0x14642f980350cf6 0x2184347891712ba)) (q (w 0x3bc002885d0afa 0xc611e80390062 0xf741ec83b91775 0x15cc2bc8154806b) (w 0x162401887fa8073 0xe9e0d9887e847b 0x24121d5c1150479 0x247c371857d194e)))) (q (q (q (w 0x8f400283cd0756 0x106e1a6816c8757 0x113608481190f89 0x1a411a82d90fb5) (w 0x247c63c816b0386 0x87c1128849089a 0x4e41a68add041a 0x8f400283ab10ee)) (q (w 0xeae05480c88387 0x127624e84bf0031 0x222c391c0ef15d9 0x294418b487f92ea) (w 0x97a44fc1df1116 0xe540b6490584ba 0x231c16b81df0272 0xd542fa85ed1092))) (q (q (w 0x151c1b088771482 0x70c43081b10d06 0x1445581c3847a 0xc5c17b8b5886c3) (w 0x15cc2768510872b 0xa601481ea92a7 0x32a391c723138d 0xeb467849e780d2)) (q (w 0x271e20889c693d7 0x1a462e186910a2d 0x1a62526c545125d 0x103234cc687069e) (w 0x17c0cf4a518912 0xb0616083da80bf 0x144c0b384ef182d 0x146252fc5451aa6))))))))) (q (q (q (q (q (q (q (q (w 0x354c2a28a5f113a 0xb0244ec1150afa 0x34a411842c18776 0x1c8c4ba4a5f846e) (w 0x2a461a68ac08e47 0x2b72498c3b31261 0x15142884ac18272 0x15146384add8842)) (q (w 0x19dc210869095db 0x2a1c30a86cb0cea 0x5f433b8b948d23 0x1a44464417d90fe) (w 0x21840be88c70386 0xb5c1bf8bb1076a 0x162442483ad10ee 0xed60e188c882fb))) (q (q (w 0x1f6a0bec57d02f9 0xafc16c83b7179a 0x232431b86910db6 0x1b3c315869f0386) (w 0x5f42c488490da6 0x218433b8723118e 0x31d45d889eb0c2a 0x162442488770afa)) (q (w 0x46c1a384fa8387 0x185454383b489f7 0x1b4c42481c305ae 0x5f42c4857d1762) (w 0x304c65088ee82fb 0xeb42be8115037e 0x2b9c50588ee8387 0x4841f7818f1826)))) (q (q (q (w 0x2ac43d543b592e2 0x1cea1f7c1b31666 0xe54445469189b2 0x1e721cac1df131e) (w 0x1e40b2472384ce 0x20b6038882c90ff 0x2452445c0711365 0xed2217c639085e)) (q (w 0x2b8a1dac3ad0afa 0xecc57d463985aa 0x14624f5c57d0242 0x1084505c545022a) (w 0xabe1578acc9563 0xd341e2872304bd 0x136426b82b28e47 0x2ac62be8ab095c7))) (q (q (w 0x33da44ec1b11139 0x3542573c42d0a3e 0xd1c0e44afb8842 0x2542fe846896db) (w 0x19aa5cac4210a8a 0x135c6634bb58a3a 0x2f3633d89a89777 0x2fd607b80f10de9)) (q (w 0x118a575c4d715d5 0x8625fcc5fd0842 0x25c210cc9b303ce 0x17f44c9435786ae) (w 0x9401385b69367 0x108467e84649827 0x25e42a280950fe6 0x29324bccd67039e))))) (q (q (q (q (w 0x12f42248019179a 0x2545ca895308ca 0xd02224c4210a8a 0x19f43378cfb0476) (w 0x25e40fb823c8477 0x120c26a49799ace 0x1e0c3ad88eb0f22 0x195c32d861b0c32)) (q (w 0x2edc1b283948907 0x1864651840310c2 0x2b1c536858d0c36 0x1443b86370456) (w 0x8e42c48bc71196 0x1a3c2c488c7161a 0x2ac42c487fb02fa 0x2ed2526c5890ff6))) (q (q (w 0x100c3548bb706d6 0x29b42c6861b0c32 0x167c31b822b158e 0x162411c88cb118e) (w 0x1e446b0823686d7 0x12cc591875b04fe 0x1634543865b0922 0x2a40cf44038c6e)) (q (w 0xf8c6ad87190f8a 0x21dc0dd83c5075a 0x100c16c87db0b12 0x1624465888d0d62) (w 0x5f43478b0d0b4e 0x8e4526836b0afa 0x11a402d845e86d7 0x1e460a483408807)))) (q (q (q (w 0xdae2c4836b1191 0x8a463b89070899 0x2542c4887706ba 0x241e2c487fb0a8a) (w 0x19ac39b82f70dd1 0x85654486d7042a 0x209c07783ad04d1 0x34c415f8c9084d3)) (q (w 0xdfc12183f30da2 0x232c11482690626 0x1a7c2be83c50696 0x8545db86db0cc6) (w 0x844da8861036a 0x10c41068d0d0e32 0x18dc5638a6d0a3a 0x162444688c70b3e))) (q (q (w 0x162443b836b0452 0x2936413889c84d3 0x29343fd4ab18b12 0xb4c5434a4d8b12) (w 0x10c469888e7161b 0x2b1c2178a6d0b1a 0x2ed61dd83b90c6e 0x10c40f3851d0429)) (q (w 0x2ed45638a6d16ce 0x34c20f3c59f0c6e 0x182c4e98483162a 0x29b45db84310cc6) (w 0x163431b8ac711fe 0x8a42c481e70b1e 0x50c3d441e79936 0xd144da833707fe)))))) (q (q (q (q (q (w 0xedc5da886708a6 0x2d0210acc9b0452 0x10c43058483162a 0x23fc2c68a6d176e) (w 0x85431b842f158e 0x326c114858903ce 0x2934134836b18ce 0x1fec2fe844883cf)) (q (w 0x79c1b585890a36 0x147c3018d0c842b 0x1c6411d4269824e 0x17f44f185bd0b8a) (w 0x24c05c87da8477 0x19542648bf915ce 0x10b411d8615150e 0x10842fe826914b6))) (q (q (w 0x162443b8637078a 0x1f6c04989a08173 0x2a1c32a82db0992 0xf2c11d86150c6e) (w 0x15f421085fd03e6 0x85405c8589104e 0x2a1a05cc36b03ce 0x79e16983870b9a)) (q (w 0x2e62c480b91191 0x70e2c481c30ff5 0x70c0a883b50061 0x162443b80b902fa) (w 0x7ce1df86ea8387 0xc210ac9070385 0x70c10a815106ae 0x70e2c480b910ee)))) (q (q (q (w 0x8562c483610171 0x6cc0eb86390fb5 0x1fec11e89eb177a 0x162405c88491562) (w 0x33fc10a41c38386 0x2bfc19341c38386 0x8943c8423b8da2 0xd5e2dd832684d3)) (q (w 0xd8610084290b85 0x2a9469a84431699 0x19c427784ed081a 0xdac0908a7686d7) (w 0x1fec3638ae90fb6 0x73c2c4817d1092 0x16f44d4897903ae 0x8042d185ef0842))) (q (q (w 0x70c05c8d67042a 0x1bbc3a640b99562 0x23bc252823a82fb 0x143c28c86770cfe) (w 0x4844b883b30d26 0x50451641c38afa 0x8ee5f0852e842b 0x1a3419d867f1ad9)) (q (w 0x181c30589f10282 0xed60d58a4a86d7 0xdac1a6802312c9 0x182430385d286d7) (w 0xffe0a6852c877f 0xcea218c43f11b9 0x182c36d83b7029a 0x213a224c68d0c0e))))) (q (q (q (q (w 0x11241a283430046 0x10c2011c2fd117e 0x19fc1068535077e 0xedc3468449066e) (w 0x534303860b0db6 0x113c04e80d0877f 0x1ea438b825708a2 0xc1418185350a5e)) (q (w 0x27634688330cfe 0xd04113864b19c1 0x2c405480af013a 0xefc1b181bb033e) (w 0x71442187e111aa 0xedc3478605109e 0x3ec303860b0db6 0x53434689611162))) (q (q (w 0x2c7204ec80110ce 0xc54335802509c6 0x11c2298cd505e6 0x21f40d4815b02c2) (w 0xedc44c86090696 0x3ec303860b0db6 0x53434689611162 0x8c04e880110ce)) (q (w 0xefe45f836b1196 0x14d446e842d0bb1 0xcdc33f820d043e 0x182404e83bf0892) (w 0x182c36d83b70d1a 0xdac011814d0c0e 0x2722011c8bf1196 0x265427f409d869e)))) (q (q (q (w 0x2354303891486d7 0x10fc46e842d1882 0x21f416b8656877f 0xefc1a9834f109e) (w 0x56a1dfc6070c0a 0xefc1ff443181f6 0x22fc01188e50a7a 0xefe2f985e28047)) (q (w 0xd02224c6870139 0x6c462c44538282 0x19bc1d04483812a 0x74c0ea86808a1f) (w 0x16ee002885e8a3b 0x143d845cd90ba 0xa2c1f845d98172 0x2f9c206428b8b7e))) (q (q (w 0x14c634685308c0f 0x1704502867b0a55 0x182e3368aa68c13 0x51c20446398d96) (w 0x11c5bb4409829e 0x19be5fe815b02c2 0x1f3a349c6e30da5 0xf1449546c78122)) (q (w 0x1bae1c68cea8d97 0x13fc0238027132d 0x1e460ad81610a06 0x57c024804b0ba9) (w 0x1443a47a99722 0x1d2c3de86268fc3 0x21f626789aa8f7b 0x348a44cc5ed0b81))))))) (q (q (q (q (q (q (w 0x1a1c2f9869b1aea 0x2f4246ac35502a2 0x98c111825f0572 0x162403288a891ff) (w 0xd54343881f1156 0x1a3c48c848311aa 0x22aa032c13902a2 0xc5a241c0050172)) (q (w 0x2b74077867b0bbe 0x1aec2ae861515f6 0x179a2efc4210d7a 0x1a2421f81d103aa) (w 0x2e42e648d59046 0x744555490790be 0x4e46af491583aa 0x1fac41b868706aa))) (q (q (w 0x24661a38a8a906f 0x1472495c3511515 0x256c193451d89d6 0x74c1bf8389101e) (w 0x4e41fd495b839e 0x1e942c843fb876e 0x7440e983fa8f4b 0x14b21fdc82f1266)) (q (w 0x14fc21f89618282 0xfec41d85d90f7e 0x5c008801b0c6a 0x10fc48a43fb905e) (w 0x259654787ae922b 0x143d8895b1ace 0x20ec350882f039e 0x4400d80170bb2)))) (q (q (q (w 0x245641789151046 0x25e628c855d0d7d 0x6c3d983fb1229 0x25921fdc0170022) (w 0x1fd418986630bbe 0x4400d80ef0236 0x221c4b245df802e 0x1ec44ad85450bbe)) (q (w 0x20ec35081cf000a 0x4400d80170bb2 0x4400d80170f66 0x25e22efc8370fd6) (w 0x270a443c4110b5e 0x5c008801b0872 0x1fac48c880e922b 0x6c00885df0f7e))) (q (q (w 0xe243074919802e 0x1a3422983b712b7 0x24ac3d581d303a2 0x114e00d80170022) (w 0x73c20e86290b85 0x13c4244492b83aa 0x14b44958439122a 0x50429f852c922b)) (q (w 0x5c00887bf12cb 0x10b454249798036 0x24543d7859f12f2 0xfec3d984531076) (w 0x1efc34681410a7e 0x246400b801b0022 0xfee3f588370bbe 0xe42229c4e309fd))))) (q (q (q (q (w 0x2b022efcb6f0eca 0xfec3f581d1069a 0x20de485852c8ecb 0x2e0a48acbd311d5) (w 0x24661db81d103a6 0x203a0bec17d05b9 0x15a44a388b31606 0x74c35d86b906fe)) (q (w 0x1aee4198819039e 0x14dc21c868d0a55 0x442ec87bf09d6 0x14724bcc0170036) (w 0x25e424486ab0d1a 0x228c2ec87bf193e 0x147600b801b0022 0x442ec89a70f7d))) (q (q (w 0x2fc24bcc0170036 0x344a4cac8331032 0x7c26981a70dce 0x24ac2448439159a) (w 0x5c008801b1056 0x2652244c6b11032 0x2b1c43e8a6d00a6 0x25e42c2858b0912)) (q (w 0x1efc13586490c6e 0x5c00d80110bb2 0x203a135c7650b8e 0x74c07780fb17ca) (w 0x2f142e84489839e 0x2f4c3b146498ba6 0x1ac441988190722 0x283c4af81609257)))) (q (q (q (w 0x186c17a892b0352 0x27745c08a17062e 0xfd43fa81df1086 0x17dc3d588330912) (w 0x176446a85ef0f5e 0x4400d826b105e 0x14fc41b4489802e 0x20bc21f84890fd6)) (q (w 0x1efc28e881f04d6 0x6c00888a30bb2 0x74c640426b802e 0x105a244c0ef039e) (w 0x159c2b4874b0eee 0xb4c01686bf0eaa 0x55c1ee8a010532 0x20cc24487b30352))) (q (q (w 0x5c00d80110eca 0x1db4135883b0c2e 0x3bc0e781d3101e 0x1dc46a6882282af) (w 0x1464169c4170a6e 0x16dc2ae85690822 0x1ec4419881914ce 0x122600b801b0022)) (q (w 0x1afc443856905a5 0x1ec4244830f1402 0x185c0ab80fb01ee 0x9ac41d88331032) (w 0x3bc00b801b0022 0x15845f141578eca 0x161c44d847505a7 0x122c2548a7709ba)))))) (q (q (q (q (q (w 0x1f042e186150c66 0x1e846b384211046 0x3ec07b80f10f62 0x5c008801b04ca) (w 0x20cc40c81d5039e 0x170a244c0ef1076 0x20ec0ea84211316 0x73c0e9832706fe)) (q (w 0x159c1078a088a3b 0xc9c1bf851d103e 0x55c4158489101e 0x73c0e980ef0eca) (w 0x55e135883b03aa 0x1984208885b0d71 0x73c2b384ff0a06 0x48428e420f83aa))) (q (q (w 0x9ac41d820f0f62 0x55c00b801b0022 0x198c35a8312841f 0x132c16286ba8913) (w 0xdec53a86550cae 0x22cc4e085610912 0x170c30a86330916 0x26cc21087c10f56)) (q (w 0x7540e782651ace 0x55c135883b1032 0x6c008820f0fea 0x31f45b141d5802e) (w 0x10642fe87710f56 0x104401785c504e6 0x277427f850309c2 0x28bc1c28833039e)))) (q (q (q (w 0x159c4ff861d0c2a 0x83c3fa81d5103e 0x6c00881571056 0x756135883b002e) (w 0x203a107c56713fd 0x169c3d5884319da 0x55c0ea86170eca 0x6c008826b1076)) (q (w 0x28f43e04265802e 0x4400d89d5068a 0x184a244c1d1002e 0x122466a87f5076e) (w 0x2c8469681290f7e 0x58409380471826 0x7440e981a902b6 0x75430b87651032))) (q (q (w 0x44135883b02ae 0x99411480170036 0xbac1a5824883a7 0x440e881cf003e) (w 0x204c13280170036 0x3520eac06903a6 0x69c0ad40d5824e 0x74c40980d503aa)) (q (w 0x5740ab876504ca 0x9940ab876501aa 0x160a06ac1d31026 0x55e06a8687069e) (w 0xb6c1268093003d 0x5c008801b057e 0x202c2ff81d1039e 0x1ecc37c80d505ae))))) (q (q (q (q (w 0x55c00b80110036 0x24642c488228023 0x1d9406a86870022 0x16342b64011904e) (w 0x57200bc79901f6 0xf141a040d58092 0x2aba0abc68d029a 0x53429a41cf829a)) (q (w 0x746008840d0816 0x1254324866509f9 0x3cc07c86f083a7 0x178c15a864a83ab) (w 0x1df4324424d8bce 0x1a340e842659406 0x9ae2fc83a083a3 0x2f02244c6171085))) (q (q (w 0x11fc69a81d10b12 0x746008848508f2 0xdec1c681e50735 0x12162a185108737) (w 0x80c24ac03308c5 0xe842de828d0942 0x160e08d83228a3b 0x161e03f808b0f7d)) (q (w 0xeaa2ecc0f10dd1 0x10ec21543ab80fa 0x288c4c7442b8be6 0x1ad634189008c27) (w 0x16e601f85b90411 0x144462a84210411 0x17e45dc85188d77 0xfc6a745b98b72)))) (q (q (q (w 0x16e42108bea807f 0xfe01f82090d76 0x8c2104c1c1167d 0xc0c12b45b985ae) (w 0x1a2429546bb9716 0x1d56260852c8dd3 0x15ec2ba82090025 0x15ec2ba80128413)) (q (w 0x1db62d188a68ecb 0x22620e6c34d0399 0x9dc18b47af8b46 0x23d42cd47b184f2) (w 0x2f4c3a447b38ace 0x33123f5c2c10f83 0x1b1c3f748138bf2 0x4a363c1ab0352))) (q (q (w 0x181a3b9c7730872 0x1ba425f806101d2 0x168c530824d0eaa 0x10fc29e8685186a) (w 0x11dc25f842a80c3 0x31aa1dfc3bf049a 0x18f453d442b8222 0x4fc09a87f48c0f)) (q (w 0x135c535891a8dd3 0x15dc0aa4819811a 0x20ae3be8bd4903f 0x14b466689a90ee5) (w 0x16742cf88630bf2 0x21b429e8685101e 0x10b44b983408b3b 0x16742e985d1041a)))))))) (q (q (q (q (q (q (w 0x14f41ed83b70d0a 0x219452a85cd05ae 0x167627b85cd029a 0x24b4030867b077d) (w 0x5342ce85f3087e 0x173429e8685101e 0x2dec132406189ee 0x34cc41e42658dce)) (q (w 0x18627b85cd00c2 0x6a43638c590fdd 0x173429e80610346 0x341c42b406189ee) (w 0x173429e868500c2 0x186430886d09ee 0x18442e878d13c9 0x16760a689e480c3))) (q (q (w 0x1a62030c86100c2 0x29cc5e846c78dba 0x2c72293c52711fe 0x185c11540f381e6) (w 0x20be16c87ce8457 0x186c543827716e9 0x10fc56388649067 0xb644894837885a)) (q (w 0x216e1a7886a9077 0x8ee1e2814d0475 0x276343814d0139 0x21ac343885b0475) (w 0x20ac324485b93ca 0x22665148862910f 0x21ac42d853d13c9 0x1564357485b90c2)))) (q (q (q (w 0x6122acc3790d02 0x43428b489b82ea 0x534346853491ab 0x69c4b287ee9203) (w 0x21843e78cd71227 0x12f448384c909ae 0x66a40fc49f103e 0x333a48cc14d036a)) (q (w 0x7a442f491b8a7e 0x2262496cbcf1257 0x157412686a10b46 0x154c295845910da) (w 0x16042408689087e 0x2174002885f103e 0x166a44cc49f125a 0x246a496c8570352))) (q (q (w 0x127c40787730aa6 0x24622a9c53f12c2 0x5542aa8bed076e 0x24b454b87cf09ae) (w 0x1fbc24f855d0992 0x219440f886d0aa6 0x154e49588611132 0x207e2a9853d10d5)) (q (w 0x1a1440f814d1999 0x21844f2855310d6 0x14ae275852a903f 0x151c0f4885f0d0a) (w 0x18435885810fde 0x55425e855310d6 0x14aa2a3c49f103e 0x335a295c6850a72))))) (q (q (q (q (w 0x21842a381a90992 0x151e2a9885b10ae 0x31c4210867b04d5 0x14ac2c0481f8a86) (w 0x226624f8481097a 0x1fd2190c6370641 0x269c0aa492d828a 0x25ce26e890092bf)) (q (w 0x1b424bcc02d04e5 0x151c355898b9262 0x157c52a8d12932b 0x2184489859b0aca) (w 0x12fc26b8ce10f9e 0x21640aa8773095e 0x217426485a7101e 0x21ac48385470fd2))) (q (q (w 0x262a4d0c6b100c2 0x26544d089a90cea 0x338452a498b8a8e 0x269c48349958c6a) (w 0x26ae358806110d6 0x262e4c584a11342 0x244c37385851a25 0x26542d3885909a6)) (q (w 0x1ac4030886b120e 0x5140a58b9c9343 0x19dc29a85bd0b7e 0x26ce368866d0cea) (w 0x33c093806902bd 0x195c12e82bf033e 0xeb44d986150c56 0x241c40781bb0162)))) (q (q (q (w 0x2654358806110d6 0x26843e782450fde 0x217442b8861095e 0x18443589070fd2) (w 0x1952122c98b0d62 0xeb44d986150b2e 0x5543b98995048a 0x21ac4838861101e)) (q (w 0x91642b86b100c2 0x18a44d486751ae5 0x26cc4d582449367 0x26ae2bb824590ae) (w 0x327c210877308bd 0x5140e849b38a6e 0x2f9c296807d1387 0x184435890708ce))) (q (q (w 0x19f407644678d62 0x71c0a281731486 0x24c03e81d117d6 0x67222bc4570112) (w 0x3240c0809f04ba 0x119c0e080b108ae 0x1dcc25789a10f9e 0x26cc42e857f02aa)) (q (w 0x184435880f120e 0x25e427f40c98d62 0x26ac064418189fa 0x2184122898b10ae) (w 0x241c21c83fe8193 0x916358806110d6 0x21ac48380390fd1 0x60201cc6b100c2)))))) (q (q (q (q (q (w 0x99468986650b26 0x122c4af41818dce 0x162c0c085971a26 0x91401c885d0b0a) (w 0x169c28d886710b2 0x218406485ef10ca 0x1844358907132a 0x19f40ab42458d62)) (q (w 0x11cc11385c308cf 0x33c06880af0152 0xb6430a87cf0376 0x20f432d8655057e) (w 0x16142cb818092bf 0x117442e895f0996 0x91429b845908aa 0x17f44328861132a))) (q (q (w 0x216442b80c90bde 0x21ac483851b10ce 0x3262d386b100c2 0x6062c2858b0301) (w 0x157422b870909f9 0x25cc3e788cd0366 0x12bc25f84c51342 0x17bc2f3824d056a)) (q (w 0x1a2421f8ce10b46 0x2164371818110ca 0x169c28d880f10ce 0x14fc3f781a9079a) (w 0x218429b885d0192 0x1ac4030886b120e 0x19fc1988534848b 0x241c4ca82448663)))) (q (q (q (w 0x916358806110d6 0x1844358995120d 0xad42f344558d62 0x1a2421f85a30bde) (w 0x118222bc6470c96 0x165c32d46478102 0x2174190818107a6 0x10e421f803910ca)) (q (w 0x146c4338859085a 0x115406485a7120e 0xe6358806110d6 0x18443583ff120d) (w 0x218401c80c98d62 0xa1c2cc4039848a 0x6cc0e781550522 0x1b3c3e784a90aa6))) (q (q (w 0x240433b88250d9a 0x21ac48389a7101e 0x23f41bf86b100c2 0x1fbc0d486e717a6) (w 0x14fc43086e310ba 0x219c42c80c90a6e 0x18443583cd120e 0x218c48388370d62)) (q (w 0x1ac4030886b0072 0x2360468c168193 0xe443188370a59 0x1ac4030886b120e) (w 0x49438b8b328303 0x13640c5863102ea 0x27e2122c0a10afe 0x67c0ba825d0e2e))))) (q (q (q (q (w 0x55426b80b10332 0x244c3e78931048a 0x203c0c0853f0a46 0x19dc06488570072) (w 0x241c27584f109e6 0x68c358806110d6 0x22404d8c1e87a7 0x52c12281d102aa)) (q (w 0x215c01c880f1262 0x13c427986770192 0x244c3e781a309d6 0x21ac48383d30a52) (w 0x286222ac6b100c2 0x554498881913c2 0x1f3c22a86e9083e 0xf4c29285291226))) (q (q (w 0x13c426e80c90346 0x21ac48384eb10ba 0x28c21e9c6b100c2 0x241c1ff85250162) (w 0x215c358806110d6 0x18c42bf81550ee6 0x1f3c27f81c101de 0x19dc407859b09a6)) (q (w 0x215c1d684f109ba 0x217401c80c907a6 0x184435890709d6 0x344417441f8d62) (w 0x116422e8291107a 0x1b2c6318b53047e 0x29540da83c51706 0x195429282bf0c6a)))) (q (q (w 0x203c2c983ff1282 0x185433d867f0ce2 0x20dc1d686770da2 0xf4c42b841f0aba) (w 0x18443589070192 0x218401c88630d62 0x9962c28264847f 0x6021e9c7551599)) (q (w 0x1844358907029a 0x162c44341818d62 0x216452a83ff90fa 0x167c483851b10ce) (w 0xe4431886110ca 0x107e358806110d6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,712789),(4,548888),(5,1135026966690889852),(8,163),(9,119860593524869),(11,1002760449472315026431040233493),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,876630),(20,10773348923201055662093),(24,9335092931777203462169),(26,14905446628855973748768),(27,7859123705255805616180),(28,139103590318132),(31,75263749811297727909527717),(47,896320790190014599),(48,136901278269492),(49,869296994543542434),(50,136903425990740),(51,15503335559),(58,876631),(66,6789122479188201316485),(70,950348592085876873),(78,136903627645106),(85,1071984270167023791),(91,563003285440045109),(92,139102516093015),(96,436871705521168396),(100,139100301041716),(105,9187550532977523703905),(106,175654130839355399),(107,8187789359),(114,10805051408),(121,212951378865835038518750003204),(127,544757697290703325330637111380),(129,25389877416323669033009156),(135,959370087072440467),(149,391835709717291015),(150,436884899660726280),(170,981897982156111924),(171,118210453455014),(188,1777731),(190,262462633281657466569179332624),(192,139102717902900),(195,990912325283381388),(200,62870046276205269243494536),(201,19647000139804861551255560),(214,2662693),(225,9482766001496934490293),(226,436871705521192977),(227,626467786025566774630070681732),(228,1107986675550830740),(229,224307217989731),(230,65289927228424369822941319),(231,968368488757592209),(232,9798992004),(233,6612337910546116370023561327919181),(234,14942245541958624911366),(243,463906499304243245),(244,12080308276),(245,10773348923201055662084),(246,10773348927599370608644),(249,1126006022332702874),(257,810742502202318980),(258,60479649480721),(259,391835709247488007),(260,547233879785268486219259510917),(261,1026919682631049348),(263,563009333559468052),(266,127008023134361),(267,1324114368627277863),(268,3726683684792017559557),(272,1040432680335081607),(275,1035923583082487942),(277,68726389776425),(278,722987208043732522256977526788),(284,11275001896),(285,1108004270018928824),(286,1139537711398584407),(287,139102382358580),(288,15089914069593136472110),(289,55531914371117),(290,23112782543817466054144507761251572278882710208657),(291,247613700556247612757293187076),(294,9076843046387410649286),(299,102266259734690),(300,4612176961917619044372),(302,106115691282594),(303,1040435979876663446),(304,1806001728584532012),(306,2231327530823468101064073136324640),(308,1108012514678292615),(309,9298280535366078922948),(311,454899300049461268),(312,9150521906049252991096),(313,32040223973969267557703684),(325,71335183677961894102368397),(341,633901772789642016570379354272),(342,515041091128496350622567727240),(343,932353986396545169),(345,981897982156013608),(347,7969961819876021706900),(350,1071953480082833553),(352,35737282355232),(353,17614360175953655691944139750933315588),(358,68723436593188),(360,292766964148019217),(361,68726725288027),(375,37782953658532082238308398),(376,2150190453584401461496005454520324),(380,1153027619828342946),(381,1819512527936462880),(383,56631425884201),(388,1153027619828400290),(389,139100905914530),(390,3726683693039764267029),(399,140754200354985),(400,6912786494),(408,1108003719122149543),(409,950360688592978068),(410,101166815166614),(411,104465954029718),(415,101167217877125),(427,71637304308265030409142420),(429,12819243173),(432,8707894651364685815941),(435,7231862348606625349765),(436,1117010915222388856),(437,414377898989232148),(438,103366241099924),(444,1108009767241474203),(445,68727664451629),(446,619039843447665090482360778939),(457,8187682863),(458,30528476340580330452099078),(459,869298644079460514),(460,1153027619828285585),(461,68726255165485),(462,103915996954786),(464,9298203974172413624516),(465,4612122903328927907865),(467,9335043388883439091857),(468,106115557081250),(469,936836693155217543),(474,436884902009708561),(478,11732678730511248998446),(479,5050929127934815303013636236804294),(483,436871705521209361),(489,7969961827575153213585),(491,67074571862063),(496,32989308690452),(497,990909028627644563),(499,563006585048571945),(500,722987208043732520057752944644),(503,7674638260566366494760),(504,71335183677961894102401192),(506,8412530502476195242009),(509,12886237208),(510,5192923331760982391001969734385824),(511,272378848977487644780049121346),(513,1044953874766004359),(515,105015844151461),(516,968382232652865668),(517,896305396087570564),(518,950348591616016516),(519,124804368744580),(523,1459212463857246212),(524,1459221259950268420),(525,7969862722541807911048),(527,139103657426996),(533,972865490711134341),(535,56631627538511),(536,382835107532316694),(537,1468229559387799623),(538,1468220762757849094),(539,1468229558850871302),(546,9076766473647597731975),(548,136902151127190),(550,959350843269759072),(553,50583239294995),(555,131407009210574),(563,124808999739558),(566,32040297616812779986280454),(569,98967322140813),(570,15053020595190753755202),(572,923326993851793540),(574,1328598175166021636),(575,932334193106534532),(577,139096341872727),(578,1121517267790217412),(579,549493036447842323),(580,563005482315620372),(586,8560226107788530851973),(590,1076480171736342663),(595,7969930302377627287687),(597,16913375373),(600,7248404551),(604,292763115857453076),(616,436899746557460497),(628,14351972260597132320786),(634,981902380739747986),(636,4612122914324849532953),(637,1108002618469531801),(643,32040113230447829554610180),(646,139101174407316),(647,9298271529816292950212),(654,5111741693517791356361587926827173),(659,70126220910809875941359782),(661,136903627808966),(662,118761685827734),(664,972895731106496665),(665,972894631594459269),(675,121510062096436),(678,9150544409203177455736),(681,995410428694569012),(683,117661972979867),(684,9298267022916855414939),(696,168797668150216573936684183442075429158916),(705,7859159753297432559769),(707,7895967656007152246870),(718,98966180732980),(720,213861857525859),(722,130306959974522),(724,1040457421158686884),(732,35736879677476),(733,117659824463924),(740,14905446628856040955950),(741,1139516821281816738),(742,117661972725812),(743,563017030409134125),(748,118779396986059571631013892),(750,104463873523854),(751,168797668231353642107220548742852884512812),(752,131404995559591),(756,1071984270166909094),(769,91816603738182),(771,2535576055185145854442073225543724),(772,70126147119329981408772260),(773,1130522268155822230),(774,8117454704923626340485),(775,35738289143849),(776,8389492827),(777,4612140932571314167849),(785,68726255394893),(787,13429788191944442740780),(793,138554371571884),(796,633901773380059439514267467926),(797,885524789128048197636),(803,7969930297429825101959),(804,12027772588649064611918),(805,16040706222),(808,9076843046387410387110),(823,262473817100029646079260827668),(840,8043721765227246788741),(841,9335169523761758601404),(844,140754200232129),(846,140754200232105),(855,138555311210682),(857,810731502253547541),(858,136904701550776),(861,74356059178270146623193238),(863,68726725247036),(864,77380587498732848208527522),(865,549493036112060435),(867,139104932790465),(869,968380035106226326),(882,1751936540138848260),(883,53332018831392),(885,562979093835259945),(886,1121513967375269952),(887,1751958533056086060),(888,1823994134176776196),(889,3318039),(890,1842008532686258180),(891,7748447747163028619411),(892,436884902143983641),(894,3252489),(895,3318025),(896,563000534983155748),(897,3219725),(898,3186959),(901,549499082285498428),(902,8388993063),(903,3318037),(904,68726255288356),(906,3252503),(907,869296994543485073),(908,10134519904),(909,3350807),(911,53332421550148),(913,69822587372723087382593681),(915,6494042131851214160008),(917,3219749),(918,3252517),(919,59378997141545),(921,136904701190294),(922,3186983),(924,3252519),(925,8043699247229109936261),(926,1134991228871409788),(927,3350823),(928,1769972931565568044),(929,1787960941393371154),(930,1783483730447679532),(931,105561505751093),(932,1819512527466643500),(933,1842030525603495980),(936,3285297),(938,1076479072627450006),(939,7859141737249454276770),(940,14352044320389790793794),(941,14499618272979467206722),(942,14794766178158820032578),(946,121510330744965),(947,12885614656),(948,3910998008641085620268),(950,1044962122512515238),(951,127008962502825),(952,3252549),(953,981902929958592674),(954,3318085),(956,3187015),(958,3252551),(959,3318087),(961,14942340130748496445506),(962,14647120165776485146642),(963,140754200355029),(964,14757800630218742456338),(965,136901949825159),(966,136903627808918),(967,262472305868950137102397882384),(968,262471096758649569834780794900),(969,855786744276238478),(970,3318097),(971,5704802357),(972,3318109),(973,3318111),(974,58337681405932864185581713),(975,262474119626695511910847709250),(976,125908511531156),(978,32040076400021076062076994),(980,3800484196624749502471),(981,756685010740740136),(983,1121523316177797284),(984,29140346839060),(985,563003285440143392),(986,1134987379439861884),(988,8523224517305122979973),(990,307042076882518952194490089516),(991,963850593599782998),(992,32040113230447832239292460),(993,684627416702812184),(994,80273342496864),(996,7121298999747529801873),(997,77378373745327715944513681),(1001,1819522976048488501),(1002,7248150575),(1008,117660629770304),(1009,115458788458643),(1012,125908847091925),(1013,2150175601326724264373287616061472),(1017,125908376821907),(1018,810728206269186100),(1025,68727664918605),(1028,127008022667411),(1030,136904701567160),(1032,1044961021927252132),(1033,9187509991783576240326),(1034,783720904035401878),(1035,16643981399),(1036,7969925792727800356997),(1037,569517707998579925212902785177),(1038,3726679202636424126496),(1039,9298280535365206507668),(1040,9224493560170953719986),(1042,1139548151188299793),(1044,7932928706946014584982),(1045,1472735358776606786),(1046,123615875086324775648419849),(1048,2150158273189152981948456065581074),(1049,6913040429),(1050,436884902143926289),(1052,136904701313177),(1053,22542538711057),(1057,486444288650321940),(1064,144128933447737351),(1069,106114952658996),(1076,95119098388615),(1080,118759605084256),(1086,60479918317645),(1087,55616491349509745386070151),(1091,2231327530823468101064072666644546),(1093,238713322386694149),(1095,2150098844208105591415721020260358),(1097,68915560935102388437680265),(1099,1117012568181407864),(1100,9298280530967294255311),(1101,846779545021481100),(1102,139102516428953),(1103,66498890031566697129222185),(1105,1116972980930379896),(1107,1044962122311188646),(1113,68726724976693),(1120,32038895677780574549164076),(1126,9445872502353861918882),(1130,990909030104334483),(1131,20771378196846996932004104412875571244),(1135,67627347927078),(1139,32946955232168386186657838),(1141,1819512527936544812),(1143,1139548160517644476),(1144,1107989974287294614),(1145,87970997715007),(1146,68725181653069),(1147,382838957635182617),(1148,106115020243097),(1149,7969952820925654245509),(1151,1044962119492427926),(1152,14430126278),(1153,1130524467246309524),(1154,8523265057948509159574),(1155,1139528365549494324),(1156,15053020599039849799746),(1157,84122774044758),(1158,118211795656837),(1159,1157562001754161216),(1160,959375034605666356),(1162,32040113230447832709193772),(1163,977380083239649332),(1164,118210453553306),(1165,14430126233),(1166,6789217066326187851929),(1167,119307280056404),(1168,1049444273005002792),(1169,1062975421309026473),(1170,60480387653669),(1171,8338793068526037368872),(1172,9076843046387410722982),(1173,14362771508),(1174,7932910682650155450420),(1175,1139529467276443853),(1176,139100905013300),(1177,8389509182),(1178,118761685434503),(1179,7248404528),(1180,125906699329705),(1181,828746454143238280),(1182,12819202210),(1183,16040730798),(1184,76473782309392211704676384),(1185,16711876777),(1186,6912868400),(1187,262470492037476332793191841836),(1188,1837528577592639554),(1189,968383332164452484),(1190,2150158270771006118243477641109550),(1191,1044962122311188649),(1192,37480611406061045989883948),(1193,1139531116745236676),(1194,1153060609606779061),(1195,104465954029703),(1196,972861642084778119),(1197,562985691710398505),(1198,1139529467276443796),(1200,118761685827737),(1201,8188166191),(1202,14430027929),(1203,119307280253014),(1204,136903627808903),(1205,1071984270166769830),(1206,1071984270166769833),(1207,9334881263144473247768),(1208,139102516609205),(1210,77380587498685011130130452),(1211,116010826121366),(1212,32040223973969267557703701),(1213,46733808001044),(1214,1040432680804884615),(1215,968375086901149846),(1216,118209849352342),(1217,1139532215585603648),(1218,8389361724),(1219,16980025497),(1220,8389492796),(1222,136901613223960),(1223,454896551270432809),(1224,7969822190145161461893),(1225,1044961022799683748),(1227,32039670540121858879045636),(1228,2150190453584585897409895756611588),(1229,127005942448278),(1230,815235105438089240),(1231,454892702644117542),(1233,32040297760945562395926534),(1234,101167217803412),(1235,16980336855),(1236,1139538264443338957),(1238,463926291520200745),(1239,563005485268770884),(1240,7248289839),(1242,117110136447109),(1243,117657945514008),(1244,292763115857379348),(1245,139100570427539),(1246,2048766033420227578026672261546020),(1247,139100570427525),(1248,8389492828),(1249,118207634522244),(1250,15089616805076205092868),(1251,887268506998317097),(1253,9445602264932790042685),(1254,562985691106377760),(1255,68727664549933),(1256,562985691106320416),(1259,1153058409375654072),(1260,16040648881),(1261,1787965337157812228),(1263,563003285440184340),(1266,117659824562228),(1267,7674638247921714298889),(1268,3136216737647807332357),(1270,563017029805252677),(1271,103366442524836),(1273,990895284665188492),(1274,125906430894253),(1275,414377898519330841),(1276,7674638263316085088398),(1277,4612100396326712680473),(1278,475423382946137693177195593753),(1281,14610298737421724516418),(1283,68725651431484),(1285,120960574849177),(1286,77380587498732848476881044),(1287,454899300049428518),(1288,382843355278901268),(1289,136901815607429),(1290,828761849185280148),(1291,382835108740366361),(1293,136901815607460),(1294,136901949825174),(1295,9335097462319832473764),(1296,138552827412577),(1298,1135044007711178816),(1299,4612122915425703338009),(1300,68727664844892),(1301,8389435484),(1302,1040449725516685462),(1303,563000534983155732),(1305,117659019255848),(1306,959364587232329875),(1307,1745043),(1308,1040437078246555688),(1309,130300517253180),(1311,20771337609745775615891122542405337132),(1312,136904768659609),(1314,14430150809),(1315,136904768684185),(1316,109411541114962),(1319,140754200363192),(1320,65894242622850078675615876),(1321,12550561934),(1322,126455917699124),(1323,11879170128),(1324,7121289988698641997972),(1326,9445872477612233072813),(1327,10847144908894574551076),(1328,1121523316177813670),(1329,9076770979995400183955),(1330,118761685827731),(1331,563009333827960868),(1332,56631425687559),(1334,60480052568102),(1335,1121531562515169464),(1336,1031423831812808851),(1337,16040648878),(1338,33551491928950896100589612),(1339,1031445275242807444),(1340,1040435979876712617),(1341,2535563671855448907461402672087084),(1342,3726688205987186515988),(1343,68725584339012),(1344,8744801644812892143752),(1345,65288783476258500376731781),(1346,6913015878),(1347,7248601136),(1348,56631426015279),(1350,972878685320454277),(1352,140750441799833),(1353,7969822190145161576581),(1354,1121523316177961144),(1355,53332488167441),(1356,127005539819670),(1357,8523413694878959665321),(1358,1126004373065261234),(1359,846777897163235461),(1360,68726725025851),(1361,126458065182804),(1362,9076843046387410083975),(1364,1022418282630906004),(1366,1040432680938946695),(1367,774708207088222353),(1369,8449437547608159715461),(1370,1108016912322150575),(1371,1107986675551035542),(1372,1040435979876712623),(1373,1040435979876737174),(1374,8560329700476370092167),(1375,101166815117462),(1376,106115221471385),(1377,8117414159882596286597),(1378,56631627399206),(1379,6913040454),(1380,864788446912512165),(1381,684626311486185496),(1382,130855776862353),(1383,954842291477291049),(1384,6494006103054195196039),(1385,136904768684201),(1386,68726255427661),(1387,1040457420353380502),(1388,103366241058964),(1389,7969952822021810364549),(1391,864770297587703849),(1392,136903694426260),(1393,981899629007347752),(1394,77380587570812985120686244),(1396,22542404493329),(1397,932341890627543176),(1398,1031441426750316692),(1399,563005482785480745),(1400,532369834048249402894339637383),(1401,846777897163571333),(1402,1747442840008957956),(1403,127008090284242),(1404,35738154770464),(1405,1031445275242340500),(1406,53332488593440),(1408,722987208486467894123423760388),(1410,91812442480676),(1411,7181180969),(1412,382843355748802580),(1413,14429986997),(1414,59380540645421),(1415,262473513614020486333089488900),(1416,37480611392548597437677612),(1417,7969961822626411495577),(1419,14429888659),(1420,9150454357554480742416),(1421,37782916774043436552929324),(1422,3173137230899041058820),(1423,120960709206197),(1424,59380137992209),(1425,307042076661112988414421516332),(1426,123314344747334449827954720),(1427,120960709206164),(1428,37480611406061045989883941),(1429,9113637413006729183379),(1430,4501460462632102674469),(1431,106115490029732),(1432,250093509938992624270833991716),(1433,936845490254913669),(1434,1026918033095172228),(1435,307041169708493863709275947074),(1436,37480611536678080909770818),(1437,495452589698260999),(1438,117658549403664),(1441,3726656680787848798233),(1442,9445854463208421359712),(1443,55531042119757),(1444,14497276039),(1445,68726255525973),(1447,1040435979876712614),(1448,563003285440167968),(1449,75566386968450975256559766),(1450,8389435452),(1451,9298185950425772728384),(1452,3099395315889445421062),(1453,851279296895164548),(1454,8389484636),(1455,68725651243067),(1456,563005485268770852),(1457,647216),(1458,106115490029716),(1460,1761493),(1461,67077591769147),(1462,1107985024404340884),(1463,123314344747336099095494722),(1464,68725651284027),(1465,382828510462550021),(1466,59380540940324),(1468,1153027620096901273),(1469,6913015887),(1470,118761685926023),(1471,828750302635278469),(1472,55531578957860),(1473,1108003718585270438),(1474,118210252128422),(1475,9076843046387410583687),(1476,6789122479188201341063),(1478,88859811116179601865359365),(1479,15906668685),(1480,56631627014151),(1481,990910129817288852),(1482,1031441426616230041),(1483,68723839295520),(1484,4501496501875354517541),(1485,1044961022799421573),(1486,108312969494662),(1487,125906229338245),(1488,22542538678277),(1489,414377896640176147),(1490,454917444138770437),(1491,127008962322565),(1492,454889953395154949),(1493,127008023158934),(1494,968380035508904086),(1495,90712930852872),(1496,140754468642997),(1497,1044962122512343215),(1499,7382483003),(1501,8560329700476303057032),(1503,995413179688255574),(1505,14295769269),(1506,1468220762757849127),(1507,463926292795170823),(1508,1139547059999326328),(1509,9150557956290238251128),(1510,1139538264443216077),(1511,15503909077),(1513,1824016129711505474),(1514,1783483733065171010),(1515,1121517267924459668),(1516,391858250309730311),(1517,7932928701997742473364),(1518,8560329699925943435414),(1519,486444291670548557),(1523,1044953874766020741),(1524,1643868844672458756),(1525,70126147096801536703266948),(1526,8389451838),(1527,262472607952817576271285862406),(1529,68726255525921),(1530,15089733919008555704326),(1531,53332488609824),(1533,56631426162767),(1535,563017030878896181),(1536,981902380739747991),(1537,5132066198220934963634023593050280),(1538,1135008823070654488),(1539,68726859538480),(1540,127008090284179),(1541,7342691439533838475398),(1542,7181320242),(1543,4612122914324513988628),(1544,29139474219027),(1545,59380405968901),(1546,59380137852945),(1548,55616934111899904349904932),(1549,68723839320109),(1550,3763487110841554223108),(1551,932333093527847048),(1552,9335178527112722612397),(1553,9335178522162772713645),(1554,990912328840544404),(1555,1121526065091354820),(1556,6457112614906776092808),(1557,9076770979996407218326),(1558,815243901531111464),(1559,1121523316177813639),(1560,391859901389250585),(1561,14227865687),(1563,414377900465627161),(1564,1153058409308528824),(1565,9187514464592851026022),(1566,77380587534779238151618708),(1567,1121531562716487864),(1568,136904567349432),(1569,869294245159903272),(1570,1031425481885761669),(1571,6107602964),(1572,454892702778163205),(1573,382843355748802585),(1574,463893304023654407),(1576,563005483121025065),(1577,490917101146767368),(1578,990910679573217413),(1579,68725986992195),(1581,120960776315013),(1582,292756517445337105),(1583,47833453633555),(1584,8449455562006065258644),(1586,1071984270167023831),(1588,887308094182588581),(1590,8523368657784919343254),(1591,55529833930793),(1593,25390246427772384673071110),(1595,7969862735735947427976),(1596,7969862722541807911060),(1597,55531914502212),(1601,8560329700476840345736),(1602,70125593703468927250366550),(1603,307042076661112990063823175724),(1605,1153058409308528856),(1606,140754200355032),(1607,972894631594926228),(1609,10847149439983603220486),(1610,7969822190145161576583),(1611,118761685901447),(1612,1108003719927611527),(1613,843843),(1614,60478508638253),(1615,139102651064525),(1618,1153060607593439420),(1620,1031445275242569881),(1621,968373436022988947),(1622,990910679572709523),(1623,60477233561645),(1624,972878685320454279),(1625,30830043577577798159613956),(1626,127008962560169),(1627,7969930297429825101957),(1628,9335097462319832506541),(1629,60478508769321),(1630,562985691106394148),(1631,5369225264),(1632,564565946697609663853907591316),(1633,7382507579),(1636,712771),(1637,7859141737249454194841),(1638,1108005919353659542),(1640,7859069662060277170216),(1641,53330676531217),(1642,968378385436033174),(1644,68726725238869),(1645,16711983257),(1647,981897982155882520),(1648,130857387729111),(1649,139103590523025),(1650,6789122479188201341073),(1651,35738288988192),(1652,828750302635262088),(1655,139102651064468),(1657,9187509991782569017477),(1658,1130524467044843668),(1660,60480052248614),(1661,124807321944214),(1665,436884902009765913),(1666,563017030140862524),(1668,127008962699433),(1671,5369094183),(1673,307042378892567893171361120322),(1674,563017029805154349),(1675,9335178530961013194914),(1676,14905446628855168466976),(1677,32039744295566358048260140),(1678,1022438075987951764),(1679,68725651284021),(1680,136904567357609),(1682,932349587208978577),(1683,1116976830227726456),(1685,8412679160296561352741),(1686,19948751844240868136501252),(1687,2028404386586195586886435954900998),(1688,32038674249289998237229062),(1690,119860593524832),(1691,1139532215585275928),(1692,14497276051),(1693,454892702778335252),(1694,8560118009301034123397),(1695,88859811093664354722439204),(1696,1107985025880760470),(1697,968389931314954393),(1698,262472305979671137239970709570),(1699,884815),(1700,139102718173331),(1706,8117526774614708363397),(1708,5192923322692747408753945948192913),(1709,8117526762517664243845),(1711,135252279582870),(1713,114906213392425),(1714,490945691066671136),(1715,127008962683044),(1716,3726656680787848798228),(1717,382835107062530056),(1719,283753167957860360),(1720,108308070047764),(1721,1139548160517701825),(1722,14227791956),(1723,139103590605013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652720 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67412280b102a9 0x1c5c12e86ad02ea 0x215c01c880f05d2 0x1a2429a81450a6e) (w 0x24c40d1823f083e 0x269c0d387cf0192 0x60429f87ef10c2 0x1ac4030886b120e)) (q (w 0x5563488b328073 0x69c3e789a70072 0x14fc3f788610346 0x52c0a281d10302) (w 0x8fc20f86890a6a 0x1ac4030886b120e 0x6142a981908073 0x15c20c2c09b031e))) (q (q (w 0x1f3c54b806b0b16 0x3bc49881b5030a 0x16140af815b00d2 0x74401080390dce) (w 0x14d4093814b028a 0x32442b886710b2 0x14dc42e8861047e 0x1a240c0853f0fde)) (q (w 0x1844358907083e 0x241c20f843f0d62 0xe6358806110d6 0x3262968b491259) (w 0x73a0c0c4f31201 0x36441841858366 0x111c63640d98a9e 0xc140a3833c8323)))) (q (q (q (w 0x13bc46a41cf8d1a 0x14dc49a423f8842 0x46456d42458296 0xde08f8036883f) (w 0x37c2054455848a 0x117629589690f1a 0x2caa291c14b1259 0x148c3b9852f0aaa)) (q (w 0x91421187f50192 0x13ac28984eb101e 0x9160a6852e8193 0x323c27580c90a29) (w 0x156a064c45509d6 0x61a22ac5111816 0x2a406641878aea 0x6261d481888a47))) (q (q (w 0xb8c38b83a913e5 0x32629b80c88a4b 0x14e462a845d17ad 0xae4325445d89d6) (w 0x108c2048baa8a53 0x155607b85d88aa7 0x156e4e786630dd5 0x1e4a2b8c4d90755)) (q (w 0xf060d987170782 0x19fc21686031705 0x16660a6852f0a5a 0x221220bc027082d) (w 0x2e1a2ecc8a50172 0x1792301c68b0886 0xdf4191832d0a52 0x1bda318c2fd0d16))))) (q (q (q (q (w 0x1a4617e8323065e 0x88c05582b90681 0xdc431846e98d16 0x1a2c45383410982) (w 0x13bc33b82fd0b46 0x18c607480e309e6 0xbf41b8832d0645 0x16fc2528632865b)) (q (w 0xe7c18d83718b82 0x99c2d1837d1576 0x3a427984ef0cee 0xcb431885e48637) (w 0x168c34580e30636 0x1a2c2d186508637 0xc741b8432d84da 0xcb434880df1576))) (q (q (w 0xde4356837306ee 0x1a2c133831b0d02 0xc9a18dc2fd0b46 0x7f42df828f0216) (w 0xbf42d1822304ae 0xd0218ec31b0036 0x130417e80df0a52 0x168c18e85e5114e)) (q (w 0xa3c19340df8d16 0x1ba218ec1fd0b7e 0x37c18e82570286 0xbf42d1801b0636) (w 0x37e2d186028037 0x37c205847f0499 0x2e6c00d85a30d16 0x2e1a00dc0110b46)))) (q (q (q (w 0x10206fc68b088e 0x17bc00d431b823a 0x1abc240864a8037 0xcb62bc86d0863b) (w 0x2cba134c68b04d1 0xdc612e839703fa 0x2ab21b9c11d03a1 0x42c1b94377829e)) (q (w 0x1fdc00287f886e7 0xe5e002884686fb 0xb5c56f439f908a 0x130665d8848888f) (w 0x14a645a80051185 0x18c6539826d0d5d 0xe24350870b17fd 0x42408c847e8d23))) (q (q (w 0x1bde18184068dd3 0x742384c13710fd 0xca410083230602 0x1e360ba819c8e17) (w 0x34220dc1390835 0xd345bc47938a4a 0x1b2e0a686ca905f 0xdc2409c5431025)) (q (w 0x6e420d43718786 0x181630287bc8837 0x73201fc543007d 0xf1448c413d827a) (w 0x1ef60d98aae839b 0x1492391c1390e45 0x3c460845258382 0x3fe0d980fe9063)))))) (q (q (q (q (q (w 0x1d221dfc683077d 0x39c5a7483781ae 0x87c3b786030816 0x442d18cb515ae) (w 0xc145d381d081cf 0x13fc5ae897890d7 0x1094231487f89fa 0x235600981d0914f)) (q (w 0x1e7e606879f0cd5 0x14c6205840d0a61 0x152e351854b0d79 0x10ec322893f08bd) (w 0x16ca351c5f301a6 0x150c569427784ee 0x1f8443948fd8bfe 0x241e21285c08fc3))) (q (q (w 0x17bc49449138bde 0x15c248cc6890b46 0x43465645718142 0x1405c88ae9253) (w 0x24d63028654925b 0x21124afcc470f49 0x175a4b4c8550172 0x13d24b9c29f054a)) (q (w 0x2fac135800f08f6 0x1f9a007c5f90cf6 0x18c54d426b834e 0xd4c33e830315a6) (w 0x45c08387b480c7 0x25e62c488d08f6b 0x120432285810311 0x19fc541418988ee)))) (q (q (q (w 0x13c4480441f883e 0x359c210851c8c8b 0x107c39e498b8b46 0x301408d816902de) (w 0x107e2a281b102a2 0x1cf609f853f1929 0x23124bfc2fd12fd 0x107c45b80050e7a)) (q (w 0x2f6a4cac151180a 0x26543da8c050282 0x22dc00288c502a2 0x58220fc1b1083e) (w 0x215a3dac15b105a 0xf72416c85b16e2 0x21724cac2cb0716 0x90c4c449a18192))) (q (q (w 0x1a844e746258c4a 0x26ce01c886c9357 0x21824e4c75915e9 0x1f5431189470ac2) (w 0x2a846a38a2b0e5e 0x185c42c88671356 0x1e1a4d5c2d71366 0x6a45a847878dc2)) (q (w 0x27562b3886093a7 0x1d6460384b50cb9 0xe3c460875f058a 0x28a435f81db0d4a) (w 0x2b5466c89d514ce 0x26ac30b885910ce 0x40c0b044b59366 0x105a352c1e1045e))))) (q (q (q (q (w 0x2d6463987b50eee 0x1a945b144178256 0x4ac62f84170e22 0x11ac25880c910be) (w 0x26cc42e861710b2 0x188c352865c8963 0x317c30886f508ea 0x12d430b885910ce)) (q (w 0x1a964d9812b03c2 0x8bc3ad86230cb9 0x1dec094815f0c22 0x4ac3528437183a) (w 0x26cc30b885910ce 0x1a960f084b50962 0x105c62f86111345 0x1a9453387111702))) (q (q (w 0x216443384b10256 0x32442f89b30c2e 0x2c6a20bc4b510ba 0x185c16282cf0b2a) (w 0x12c64d584171366 0x185c25885970cb9 0x1fbc43089b3082e 0x217452289e4882f)) (q (w 0x105e4308417096a 0x8ae20b822b1365 0xb4e30b82d31211 0x218a20bc5671341) (w 0x12d62fc84b18456 0x1822e2c4a10b89 0x310220bc861082e 0x20f42588151131a)))) (q (q (q (w 0x34e43fa46a59286 0x11041158863084a 0x12c235fc943107a 0x1afc2968409084a) (w 0x10264a1883d101e 0x102423484c913a5 0x216c42b80611342 0x1a943f788610d1e)) (q (w 0x215c0d4815e8813 0x12c6347886110b6 0x33343b9848b0fd5 0x1a425881270a5a) (w 0x203c41689950812 0x1a14030885910ce 0x6a44a1883d082e 0x215c43086a50fde))) (q (q (w 0x20f425a868f10b6 0x12042c044099286 0xfc408441788ee 0xcc4c9403f890a) (w 0x1452258c67b17d6 0x11a402d84b1006e 0x218c01f85471026 0x16ec42e82290456)) (q (w 0x1a7201bc4b50812 0x244442e403f8dc2 0x10242dd822b006e 0x1a3c42d803e806f) (w 0xdc41e80610d62 0xfe3708c8a806f 0x217c3478005122d 0x1ee201bc0370a7a))))))) (q (q (q (q (q (q (w 0x159c3d2405b83e2 0x200c6a38a2b19b2 0x218c35086350c2e 0x34242fb886d12da) (w 0x21644338039087e 0x7a442f80c910ba 0xa0c4f387ce80c3 0x11cc6348ae90466)) (q (w 0x29ea204c83d03ae 0x195c13a8365058a 0x185431989890d72 0x1a8435884af08ee) (w 0xe8420485be8963 0x219c35889330962 0x32442e883d10b2 0x24fc26289b308ee))) (q (q (w 0x83411185db0c96 0x217c03086350b46 0x7a442f891903d2 0x217c4318ce110c6) (w 0x18441e822b03d2 0x2f4c475883680c3 0x2dc442c88670c3a 0x21742b389c11a2a)) (q (w 0x7a64d988610d42 0x1734115c53f0475 0x7a442b834d0d16 0x24aa0f4c0610fde) (w 0x1843f781e9148a 0x23ac5e9886080c3 0x1a845f689cf1006 0x216443389b314aa)))) (q (q (q (w 0x215a0f4c06110ca 0x246a11dc1e9036a 0x199413244099a86 0x1614515863710fe) (w 0x159c5a886e70966 0x219c42f80c910ba 0x219401c886d10b2 0x295a064c58900c2)) (q (w 0x1b7c31b83f90b2e 0x8ec0f48857078a 0x18443280370072 0x215c40780af0752) (w 0x3240d387cf03d2 0x215c1e2859d033e 0x8aa01bc23b03d2 0xd342c4885f0d1a))) (q (q (w 0x7a442b80370fde 0xb420c403790c2 0x1862f7898a8073 0x195432d827b02f9) (w 0x5f624989ec8193 0x2722081cba10205 0x1445641e9805a 0x2db211dc0b90457)) (q (w 0x149439344b18ce2 0x6cc2b844b58752 0xba412e878c8a2b 0x1dbc5a742e98e2e) (w 0x154c2324547843e 0x6460c881d08aa7 0x167617e83471995 0x7421d2c3a5006d))))) (q (q (q (q (w 0x1445b45bb820a 0x17e434a45cd918a 0x47c08681d08bb7 0x14ce08f8532821b) (w 0x74234ac0fb181d 0x271c28c469d8a66 0x742352c55d0d6e 0x14fc404843f0c8e)) (q (w 0x59c04081d08c8f 0x2fdc33746bf8856 0x27c12e819e8e23 0x1f405483c1018e) (w 0x2241b3475f8296 0x1d7c0e884250402 0x7421b3cb170022 0x13cc40d476f860a))) (q (q (w 0x2a4c0e883051012 0x14fc39ec73d1052 0xd0c01b47778282 0x121e17b84868687) (w 0x7423c6c14f1385 0x15c19b47b58286 0x2f0c01b405780b2 0x262413f831680b3)) (q (w 0x107c40347b9871a 0x1f3e47c8036883f 0x22f229ac7730a69 0x120c45c47eb925a) (w 0x1fd6097815c8fdf 0xfc211dc23b1175 0x203e01b83891476 0xd2408c38111ed)))) (q (q (q (w 0x302201ac2c10b92 0x6cc06348138a7a 0xc4c0788d2e9037 0xfe1e6803e9053) (w 0xfc2416c6e11871 0xa3c0c648378c66 0xa240c6483d8956 0x20dc41e85bf0516)) (q (w 0x3c071841d0b02 0x150c2f685a301d6 0xf34370831f007e 0x11dc41b42898036) (w 0x1abc3188267049a 0x6c34182890d02 0xc142f685a301a6 0xa261e686e1063e))) (q (q (w 0x11ec126844b0741 0x180c0e882890902 0xfc2f685a30d06 0x203a144c03f0a7a) (w 0xb5c1d1428b8ace 0xa2c3fb8845063f 0x14f448985cd03fe 0xa242a48543174e)) (q (w 0xdc2f685a3007e 0x14f4641403f8036 0x2ecc15d881a8513 0x119453986a309b6) (w 0xfc4d480d308d2 0x2cf2145c5ed0b46 0x113c15680fb18ba 0x3ec62e87d9079a)))))) (q (q (q (q (q (w 0x135c32543a39152 0xe8c2f384630446 0x3ec1458c5d0fb2 0xa241cf837d1152) (w 0x244c23981ff0066 0x8f40698683084a 0xdc2d1803f0bda 0x6cc066428b8036)) (q (w 0x33462e87d8819b 0x95c50f84730506 0x192c49f84c514a6 0x22a407d81431532) (w 0x442d1839f06fa 0xc1400d8037047a 0x34c14581d11026 0x168c2f68603007e))) (q (q (w 0xd4c5d380e6819b 0x149a066c5ed019a 0xcbc3aa40e78bc2 0xa2e620891908ae) (w 0x300a066ccdb0199 0x1a0c06685431a42 0xfc2f685a30036 0xc142798820807f)) (q (w 0x17b42d180df173a 0x54411e8786819b 0x289c43943a38036 0x54411e88830746) (w 0x1921d1c01b006e 0xe8c3f88a41000a 0x14f443a43a38bda 0x168c069828b0746)))) (q (q (q (w 0xfc2f683a310ea 0xa2e1a786b4807f 0x285c42283c70fad 0x1ebc22881d70196) (w 0x49c25284a10956 0xfc441b8a6105e6 0x88c15d8ab511fe 0x2a5434182631766)) (q (w 0xdc1a78c390dba 0x168c069828b0036 0xf940c440cb8bda 0x3ac071c0e30676) (w 0x11fc182868101d2 0x30e436e8683084a 0x17b42d180d3069e 0x20dc1d08267063a))) (q (q (w 0x192c5398477185e 0x34c00d828b0196 0x1b7400885ed0b46 0x32e01f834f1872) (w 0x442f680630a8d 0x155c0714063869e 0x1a0404e84f51802 0x120441b8267063a)) (q (w 0x1a0c55a864b08ee 0x18c14580110036 0x30e436e85a301a6 0x26da071c5ed069e) (w 0xcc42f340e999b6 0x32c07180e901ce 0xfc1a78a9500c6 0x17b42d1868301a6))))) (q (q (q (q (w 0xde401d818c807f 0x12ac31682570406 0x1ebc1d0800f0952 0x178c1d4844b184e) (w 0x17b42d186830156 0x1b7454a80110036 0x2412007c34f1872 0xe84316851d1492)) (q (w 0x17b42d18c270f5e 0xd3c61c86dd0022 0x3004224403b8036 0x1204182831d0d02) (w 0x9340e8826304ce 0x10742258425106e 0x137c301800f0076 0x17b42d186831156))) (q (q (w 0x22e400d86dd152a 0xd3c35a834f1872 0xa22007c34f1882 0x309c14682030066) (w 0xee2f687af0036 0x182a031c5ed18c9 0xfc4066826314e6 0x6c2f685a30b7e)) (q (w 0x12946668d348197 0x18c29e87550196 0xfc341803b029a 0x22e411e86e08077) (w 0x3c2f68a471916 0x198c5ff40638036 0x33611e88b88197 0xa344e881a31029)))) (q (q (q (w 0xcbc2258c270f5e 0x212443b86e1168a 0x18c00885a70b8e 0x2ac00d8037001e) (w 0x1a0c2f685e50bc6 0xab43ed40ab8b46 0x27340d181a508a2 0xfc441b84ab0942)) (q (w 0x17b42d18a7304c6 0x21dc42482d7006e 0x141434040d391a2 0x99c618831d1156) (w 0x11dc1d088370822 0x179c12682230656 0x1fec3708b4501a6 0x169c34185c70156))) (q (q (w 0x234403185ed0b46 0xec00d8037001e 0xfc01d88b9007e 0x18c1aa882c80c7) (w 0x22e2007c03f001e 0x29040328063800a 0x17b401d800f019a 0x21aa007c03f0036)) (q (w 0x3c1a985470c06 0x2a6a007c5a30bda 0x1a0c4a785e513b2 0xee10f83530bea) (w 0x88401fc143081d 0x24f410f805b0506 0x16e33e8a790022 0x16c69e897d007d)))))))) (q (q (q (q (q (q (q (w 0x2b4c01d8733043e 0x74201dc3530bea 0xbea01fcd5b07c6 0x3bc352405b97a6) (w 0x1960ef8a671086 0x2ae62d892903a1 0x3361aa834f0fe1 0x41c4858aad03a1)) (q (w 0x1d2a069c2fd022e 0x32c18940e38716 0x185c0328aee8197 0x227c2ae861280cb) (w 0x3a609c81c881cf 0x352462a878d0321 0x14e427580eb8afa 0x63633d86028313))) (q (q (w 0x1fe4628823d100d 0x2112066c7fd019a 0xc442a84f90f0e 0xec3f6883f108e) (w 0xd2401b834f06aa 0xc43c385cc8323 0x144a110c03718a2 0x15f42a180ab031a)) (q (w 0x314411088c51152 0x3bc2f9834f06aa 0x6361a4803701f6 0x22ec01889d111b5) (w 0xdc0d48355031a 0xc4452418d8692 0xdc448888918a2 0x15ec5dd800a8443)))) (q (q (q (w 0x1a403380ab0aea 0x150c62e812d0fce 0xd5401885f30b9a 0x6a401b89d10692) (w 0x304458e400b8692 0x1b403881a902b6 0x2c69580ab825a 0xec0078221031a)) (q (w 0x6441a4803706aa 0xc424488828017 0x3c43c83550dda 0xd3c0c88349006e) (w 0x1e1c439418d8016 0x1bb4018818d01f6 0xdc1a783550016 0x3c0c880cd0692))) (q (q (w 0x2e1a4803706aa 0xefa018c57d17ad 0x3362f9853d087e 0x33433d853d15ed) (w 0x624005800f019b 0x14f4646418d8016 0xd3c0c686e10016 0x6364b780368017)) (q (w 0x20320c8c3f5006d 0xe044c742218016 0xf144ab422385ea 0x1ad411588ba8513) (w 0xa2e41c823c8457 0x1b7407d80ab10e9 0x17cc41c89d70ff2 0x2224007822b03be))))) (q (q (q (q (w 0x88400586b51152 0x2ac5b085cc8157 0x77c35a85891152 0x3c00582210456) (w 0x8ae14588468157 0x1fb2145c00b0d69 0xa2c4228a271072 0x2ac423822b10aa)) (q (w 0x884005803b060e 0x1fe406980e88157 0x28cc2c4868307ea 0x2c11080ab006e) (w 0x22e2005c03b001e 0x22aa055c005101a 0x2ae00580ab0d6a 0x8f445c81890199))) (q (q (w 0x314446883550692 0xd241a7803710ee 0x2c46388490156 0x251a005c00f0076) (w 0x47c0e8400f91ea 0x235a018c0311a92 0x2a9455e403b86f6 0x33608980368157)) (q (w 0x34e30b82d30e5d 0x3a62218aa508c9 0xd5a089c01314a1 0x23520c4c67f0a16) (w 0x1e9200ec01d0032 0xe7401b42218d4e 0x6600c81128457 0x211a089c63d05dd)))) (q (q (q (w 0x14f4454428b8a7a 0x15fc00e42ad8a86 0x15e400e42bb8aee 0x13e445442d38ae6) (w 0x19742478a74863b 0x29ec515432b8cae 0x28ac2b48886865f 0xcc631b859f0b16)) (q (w 0xd5e30d81e516e9 0x316a1bcc77307a5 0x1154289439d8afa 0xe421d1c6ab0ae6) (w 0x310c01b43bf8ec6 0xf96579803687a7 0x25921f8c4c907dd 0x10e44b043f58872))) (q (q (w 0x14b40a287aa881f 0x110e29b890d1692 0x1662227c5af0a05 0x2f3c4268637078a) (w 0x28ca22aca330d1a 0x28aa22ac4550a6e 0x115442444739a8a 0x14d427987aa88ab)) (q (w 0xda23dc80b0f1a 0x69c0b08c4301f6 0x211403480890f9a 0x2dac1c8447f88aa) (w 0x1404508827d0cc2 0x1d8401b80fb1896 0x21f442a875d0a1a 0x109438f884b135e)))))) (q (q (q (q (q (w 0x11fc2318411007a 0x21245f3853f0fda 0x12bc31a84bf08f6 0x178c06f84770902) (w 0xf344278841049a 0x10fc3468455108a 0xf433d8900807b 0x29f450b403d887e)) (q (w 0x37e07d86670cca 0x93630d89250b65 0x5141f7817715c5 0x202c0cf82e9033a) (w 0x338c15942e9836a 0x200c43f447b934e 0x134c689447f8ace 0x11ec15987cd0916))) (q (q (w 0x211423f8855134e 0x197c33284550872 0x17442c2858b1466 0x213456386371096) (w 0xe7a21cc42d1082 0x10e621c8455087e 0x25a223dc0fb0f21 0x134c4e24481800a)) (q (w 0x2c7c01b448b9212 0x4860908036891f 0xda255c389145d 0x5ec0cf44f5943a) (w 0x1dcc296417b8342 0xda0d0c80b199a 0x284c01b43018602 0x142e40184748a0b)))) (q (q (q (w 0x143631f83930cb5 0xe1417a8b551051 0xf6a28ec6a106f6 0x2e44584527997e) (w 0xd6401b453591d2 0x9fe13f8a8686b3 0xda1d7c3af006d 0x7bc01b41fb83f6)) (q (w 0xc96192803683df 0xda19fc33f006d 0xc8c01b454791e2 0xd261a480368647) (w 0xda08dc11b006d 0xca401b4327864e 0x49618381248653 0xda08ec11d006d))) (q (q (w 0x41c01b410b8216 0x45e08b8036820f 0xda091c123006d 0xd1401b41f583ea) (w 0xd1e1a38036868b 0xda17ec2fd006d 0x7dc01b43198632 0x7f60fe803683ef)) (q (w 0xd8a100c201006d 0xc1c1014363860e 0x82e183820a8407 0xda1d9c3b3006d) (w 0x255401b43b18762 0x15ce4f780368aaf 0x27f22bbca1b006d 0x72401b4579860e))))) (q (q (q (q (w 0x16064df80368393 0xda2d9ca9f006d 0x285401b45e194ba 0x17b655b80368bc7) (w 0xda2f9cab3006d 0x2c2c01b45f59552 0x18b658b80368c27 0xda318c893006d)) (q (w 0x2b6401b4681975a 0x1a8e5b280368d07 0xda352ca0d006d 0x1e2c01b46ab8eae) (w 0x1ad665480368d5f 0xda397cc2d006d 0x318401b473393ea 0x1d5e65580368eab))) (q (q (w 0xda3b0cc45006d 0xc1c5f547879982 0x1e364d280368f17 0xda3d7ca71006d) (w 0x2ec401b436d86da 0x203e4da8036901b 0xda409cd55006d 0x2e7c01b48159a82)) (q (w 0x20864c380369037 0xda359c3070d65 0x24e401b4829933a 0x20de48e8036905b) (w 0x71a41cc971006d 0x26ec01b41c7860e 0xd861b08036907b 0xda11ec3070479)))) (q (q (q (w 0x296401b41c38386 0x160e2c1803690af 0xda42cc30716b5 0xdc401b410f821e) (w 0x13ee27d803686e3 0xda18dc31b006d 0x1c2c01b437386e6 0x6e00d80368e17)) (q (w 0x18242dc97f006d 0xccc01b4061860e 0xcce2ce8036860f 0xda20fc41f006d) (w 0x12c401b436786ce 0x6260c480368963 0x312201bc443006d 0x285a221c41512f6))) (q (q (w 0x942cec5010cd2 0x2c4574027804e 0x2043df485d916a 0x2a340b4816d020a) (w 0x21862d1891290bf 0x16a42d185ef038e 0x167c31b8648838f 0x33644b1803a8b53)) (q (w 0x2b5435086171a8e 0x3f44f4831690c7 0x5240a187be90cb 0x15d42bd801c90cf) (w 0x1bb61e686ec90d7 0x11ca17cc82305f1 0x11ce30b8d470c22 0x18441b283931299))))))) (q (q (q (q (q (q (w 0x24cc4c48d470cae 0x1942436c6a11006 0x22f243fc5f7043e 0x170a448c85d000a) (w 0x19fc18c85170952 0xe0c0714319884e 0x10fc65b864681c7 0x153662d854c884f)) (q (w 0x170a323c3470a8d 0x146433d811910b2 0x14c43e141198a22 0x5cc0e8453187f6) (w 0x9de13d827690b3 0x22e4449cb691155 0x196c2598c86913f 0x1644cf858d0cae))) (q (q (w 0x220c45b85d912d2 0x21fa460c89f0906 0x238c3458a790cfa 0x12cc2488b2314da) (w 0xd2c2c686570cb6 0x120c44185d91182 0x14fc20d487f913e 0x140427186e48837)) (q (w 0x106c3fd86b300da 0x1edc3dd87750832 0x1a40ee84910c4e 0x8d411886570cb6) (w 0x21240a68681133e 0x106e002888d1172 0x1aec17281b507e5 0x172c346814d0696)))) (q (q (q (w 0x1420d88271172 0xa9443b887f11a2 0x9541dd8299053e 0x3382152c3b7052a) (w 0x19cc192441b88ae 0x1a060ec8c528ce7 0x20429f813f02cd 0x44408284788d77)) (q (w 0x1ede1c48bbe88f3 0x251a073c38901cd 0x1b411b47bb8b16 0xc8c33f8aec90ff) (w 0x21d41ac88c18236 0xbf246ac875074a 0x29b4106833d17fe 0x235e30b86370d42))) (q (q (w 0x217a40dc81b1215 0xd540d889670272 0xc0451a485f9186 0x1c2408d87bf1216) (w 0x22e41da87d9036e 0xdfc46a811b0402 0xc1c57647099182 0x18ca384c11b0e12)) (q (w 0x204c14786c98d92 0xc64183842906c2 0xa3e0fb85f5064a 0x161c147890b1275) (w 0x1c2442387550f5e 0xc04191428f8236 0x33417e8322860f 0x3343c6431986fe))))) (q (q (q (q (w 0xed445c458783ee 0x3340de8ce48beb 0x211c40d85f50fb2 0x59218cc3190b0e) (w 0x1efc04085879216 0xe9418088570402 0xc6443a80cd0f9e 0xc0618c8875037e)) (q (w 0x10218cc11515d9 0xa460ff85c30522 0x211c41f8d1f0901 0x238c3338a848903) (w 0x170c0eb87010622 0x18122fac0b90c66 0x2a1c1dd849103ce 0x261465d8cc30cce))) (q (q (w 0x18dc2e882d70c1e 0x169c2fa88bd10ea 0x17d63db887483cf 0x162443b838911a1) (w 0x15740f385f50172 0x17720f3c55d0902 0x23b45f683b70272 0x10b40f388e10afa)) (q (w 0xa4457d84c308ee 0x10f4374840b0cf6 0x118423485f90bde 0x1fcc0468b950842) (w 0x79e008854509d6 0x79c234c34d18ed 0x1514230843d0dd2 0x10843f98011011a)))) (q (q (q (w 0xd84364832683cf 0x2bec14881e70402 0x11dc21e86e90816 0x1514230867b0cfe) (w 0x10843f98011011a 0x79c2bd801883cf 0x108450587f309da 0x4e25e801283cf)) (q (w 0x21ec1b0c4471289 0x1c041c484691242 0x2312205c1d70a8a 0x18cc2e1840b12f2) (w 0x132404685a70522 0x135c00885090aba 0x184210867b0742 0x13b424f8019097a))) (q (q (w 0x18627581e70fe6 0x142403089590819 0x1fcc008808d0a8a 0x62030c4211416) (w 0x248c23284a1097a 0x19ec2a284210bfa 0x1fcc008808d09da 0x26a4009429183ce)) (q (w 0x4e33d84650f16 0xb4c25081190659 0xb4e27686770032 0x19dc2be81190da1) (w 0xcb616c865c8233 0xe8605c88470fb2 0xe84429832d0fc9 0xb4c26b81190c2a)))))) (q (q (q (q (q (w 0x108403080130bf2 0x132404684eb0a8a 0x1fcc276801103ce 0xd8446440138522) (w 0x13243e785891092 0x1841a3828e80c3 0x135c25e84650bde 0x4c35a849f0032)) (q (w 0x13ac04681e70522 0x1084008867f09da 0x129a009c5450fe6 0x4c18c401989ae) (w 0x18613588068027 0x2e43fc81a70fb1 0xe24065408d80c2 0x6603e80188197))) (q (q (w 0x305208cca3703a1 0xed43f241e785b2 0xa3e09087a084d7 0x230a148c8171186) (w 0xb4e467858916d2 0x58218cc6e31199 0x115441f432d80e2 0xe865cb87ba86c3)) (q (w 0xf742b4856104f6 0x26145ff81a907ae 0xd84205c6a10712 0x10f642788411092) (w 0x144a186c6670619 0x14ec08a84eb0aba 0x8e4423843d0fda 0x1af41c48360887b)))) (q (q (q (w 0x123a1b0c6a1087a 0x10f611c88470af6 0x202c21e8773006d 0xde1b08239108e) (w 0x211c01b8575091d 0x215201bc3610472 0x334201bc0370afa 0xdc5938c551692)) (q (w 0x8e442384eb0a6e 0x14e0298d30806f 0x68211cc38107c1 0x63a1b0c53f0276) (w 0x136a1c0c09b023a 0x2b8c25f80330b8a 0x10f62128be708ca 0x1eac074849d0155))) (q (q (w 0x17bc2d18a65087a 0x2ae21f8ce10d12 0xc62074c43f0c89 0x20fa18cc80b079a) (w 0x17bc0058319007a 0xad648c8ce1056a 0x159c01e85790035 0x14fc3f682b510aa)) (q (w 0x17bc42480e90156 0x27da01ec037108a 0x1672055c0fb04b2 0x16f42df841103ae) (w 0x4fc0b240e981f6 0x343c46f407980f2 0x212212cc6370a1a 0xad601b88450ace))))) (q (q (q (q (w 0x184c2048c370fd9 0xeec544883f0cca 0xc661db8037108a 0x212221ec68d0b31) (w 0xd9418c874917a6 0x213c31b880317da 0x1a8435e82811082 0xf442682b51382)) (q (w 0x11563b98900856b 0x237a232c3cd0d25 0x1b6c190877b178a 0xf3c25983218e82) (w 0x2a1c32a89b1161a 0x213c66184650c2a 0x18dc1bf868f0a36 0xc865db8320879f))) (q (q (w 0xa5e1c9829711bd 0xa5c190836512a1 0x2a1c32a82790966 0x119631b851b109e) (w 0x2c8c2b2831912a1 0x21241b285850b16 0xa04368869f0db6 0x18dc1e784650c2a)) (q (w 0x169c420884f06fe 0xf44268037108a 0x74a18cc2b510aa 0x1d2c302877b1292) (w 0x23dc3f641d38e82 0xdc42286130812 0xb742698848879f 0x74c3a78a870caa)))) (q (q (q (w 0x210441f83cf0e82 0x211431b8321076e 0x1026427851b006e 0x195442484cf17a5) (w 0x102466188eb03a6 0x146c420884f0642 0x74e31b8037108a 0x74e0e9858b1091)) (q (w 0x10262598c9d16c5 0x199427e803909fd 0x164c5ea88870ee2 0x196c42480398c6e) (w 0x2104427862104f6 0x211431b84090a36 0x133c01c427b806e 0x102413d86551092))) (q (q (w 0x211428d8841109e 0x1b6a13dc637006e 0x2c8c01c8551054a 0xa5c2598a870922) (w 0x18dc13d81d304b2 0x211428d8841109e 0x21342d38319006e 0x91201cc2b5007a)) (q (w 0x1a1428d828b0cf6 0x91201ec03910a6 0x214c342851b0516 0xcc30441d38072) (w 0x91621285f919e6 0x17043b980331501 0x103421285bd048a 0x74c27984f11692))))))))) (q (q (q (q (q (q (q (q (w 0x214c14585f9007a 0xe5c28d880b0072 0x9ca01cc037108a 0x13f427f848d01f2) (w 0x1040c18326807b 0x1f8c17e87ab0402 0xdc42280ef01f6 0x12343c840418072)) (q (w 0x114402041838a06 0x2404297844b0882 0x13740c1868d029a 0x1614423858b007a) (w 0x169c42785890b36 0x21140d480390aba 0xd1c0e4403d806e 0x21544c28389019a))) (q (q (w 0x14fc34681a10afe 0xe7c09c80390aba 0xf601e87ed006e 0x202c3af872f06cd) (w 0x157454b87cd0376 0xf601e883f0072 0x18dc2c587790c91 0x71c0f5884d0e52)) (q (w 0x9f401786650822 0x13fc281836b03ae 0x169c01e80fb13ee 0xdc42280390aba) (w 0x103c15d403d908e 0xf43f6853f0083 0x11fa01ec8470072 0x162c44385850cca)))) (q (q (q (w 0x1874670884d0c6e 0x105c35089c108ae 0x213c423803d10aa 0xe42ae85a71082) (w 0x21140028037108a 0x35ca01cc849006e 0x2094213883f0942 0x15c428087cd0822)) (q (w 0x1afc3d584dd01de 0xd842158a2d0c16 0x10fc344853f0276 0xdc42288491012) (w 0x60e5a58854807b 0x212401c884b007a 0xffa01ec037108a 0x146c420884f0c6e))) (q (q (w 0xf4426884b0b3e 0xf60d888490072 0x212c515804110a9 0xf42ae853f0072) (w 0x195425d875a807b 0x157c03b848b0df6 0x58438880471826 0xaba020c6e702b6)) (q (w 0x15fc15d8ac90ee6 0xecc61e83ef0d06 0x3ec57181b30c5a 0x2c8402087cd01de) (w 0x1b8c01c884b1016 0xf43f683cd0d1e 0x210401b8845134e 0x19dc22a4041909e))))) (q (q (q (q (w 0xecc36986cd0afe 0xf3434786e31016 0x213c02d41a1934e 0xdc42286e71082) (w 0x10430a81a083a7 0xdc422818303a6 0x992020c0391096 0x213c13241838c6e)) (q (w 0x167c01b88451082 0x213431b80391096 0x146c02088530016 0x2b8c0c083ee8083) (w 0x68615f82c90f9a 0x2edc1db8365079d 0x213c23d861283a7 0x682122c037108a))) (q (q (w 0x164c42a865b134e 0x74c4a382450ace 0x2104427824d0b16 0x161421c80391096) (w 0x2114020883f0dce 0x74e01e87ed006e 0xbd402389970cd5 0x3ec218821902c2)) (q (w 0xe4425884f0c26 0x1492122c037108a 0xfc417482bb0186 0x197431687cd159a) (w 0x79412e8855182a 0x239c13a862504ee 0x1b5412289471662 0xe442584391016)))) (q (q (q (w 0x74c31e863f0c6a 0x161442086e7109e 0xdc4228041107e 0xf4a0e9c03d0fda) (w 0xe442581d301be 0xf43f68037108a 0xb72020c041107e 0x196c32a81a10c36)) (q (w 0x213c5e985970ea6 0x21f421c81a71082 0x20fc5f98855134e 0x10401c884b0352) (w 0xfba0d0c03d0fda 0x63c0c5852501c2 0xaec57182b30142 0x28a442a83ad134e))) (q (q (w 0x18d436a8595159a 0x20fc3e684390342 0x1040d181a9034e 0x1fb401c884b1016) (w 0xcba01cc849007a 0x273c55089b11a8e 0x110a01ec6170d42 0xe41cf404181fa)) (q (w 0xe61ae8037806e 0x46c17e83470f0d 0x3f65c7818a81c3 0x46e44586f10069) (w 0x1e0c4e788eb17d9 0x1a84401858d0b1e 0x34c3fd41a18c6e 0x38c090836d006e)))))) (q (q (q (q (q (w 0x185c5aa89b106fe 0x6843ff801b0ffa 0x200400480050fee 0xdf2069c8070fe2) (w 0x34e28d80d30172 0x1fea0e9c63719f1 0x2a8430889470ad2 0x306c3fe86171456)) (q (w 0x18fc34887ff0036 0x2449984bb0c6e 0xf143f883b71002 0x916416803683cb) (w 0x9363e38acb0409 0x9963eb80050fb1 0x22a40c880fb0389 0x219c49e833a84ef))) (q (q (w 0xbf42b9850503fa 0xecc1a486871046 0x9ee626811a83fb 0x1bb436e85f9149d) (w 0x1f2c35683fc8517 0xa2c13b87d90382 0x217c3fc857d0afe 0xeb436e80370d1e)) (q (w 0x9de37688231172 0xeb413b81b50555 0x9de37686dd1046 0x2dd410886190f81) (w 0x22fc1118357133e 0x64469582d71112 0xdc00588bd1176 0x21d4347885f0ff2)))) (q (q (q (w 0x164c65d428b84ee 0x133c02d42ab8c6e 0x18dc0fe82af8cb6 0x22f444488bf0516) (w 0x6a401b82d70016 0x21d4347885f0ff2 0x10d456341fd84ee 0x7f60fe88b884ef)) (q (w 0x24f435787b509e9 0x208c2bb850503de 0x5ee02e817a8517 0xa2e1d9828b03f9) (w 0x1bb436e82f903f9 0x4bc00180768567 0xba6373805a856b 0x22e44a182ad0352))) (q (q (w 0x7f414582b310ea 0x2224347885f0ff2 0xd1c18041fd917e 0x94e12980368517) (w 0xab625284a108c1 0xc1a0fbc1f7006d 0x50440a42b3820e 0x74409b8b8885f3)) (q (w 0xd6415983590372 0x4dc2d98ce8826f 0x3341d283590372 0x1fe03f8036826f) (w 0xda159c54910e1 0xd945db424f849e 0xc5433382428603 0xef2183cb2912a2))))) (q (q (q (q (w 0xe8c3b943198cc6 0xcbe22084eb193e 0xf741dc82cb0e95 0x906160824107b2) (w 0x882152c2a501ad 0x124430242218922 0x77c69f899e86b3 0x15c2f1893c86bb)) (q (w 0x205441b405785fa 0x45c0b280330ce6 0x5441fd83470346 0x1f121b0c139079a) (w 0x59425880570fc6 0x5441fd8347019a 0x72634381c886cf 0x4e41e681a306cd))) (q (q (w 0xd1c672436786c2 0x15c3f1801e86db 0x3340b284b106da 0xd1c0d183670356) (w 0x4e41e6815107f6 0x34c3fc401f86c2 0x1f1c0d487da80af 0x6940d587fa81a7)) (q (w 0x107c37185e086c3 0xbf43e181e515e2 0x74c46443678d1e 0xd9c0d487c506ee) (w 0xedc49e833f013e 0x357c42d8547041a 0xbf4346814d0c5a 0xd8406981a3079a)))) (q (q (q (w 0x1aac6194367803e 0xdb641382fd0bda 0x2bc1548631018d 0x1445586ab101e) (w 0xcfc04d893d0672 0xdb438c811d0be6 0x682057c82705fa 0x1a2c46488cb111a)) (q (w 0x22e405787ef11a2 0xd9c1e680570352 0x68c00f836101a6 0x15dc2038ad0815f) (w 0x42c115809f0f8a 0x17b449e83c9023a 0x1a1c27a81c9067a 0xaa617e8827119e))) (q (q (w 0x21a45688b350aed 0x20a41158733013e 0xcf42f6893d023a 0x201434384f50392) (w 0xbf415481a907f6 0x34c05781a3079a 0xce20e4c01f06c2 0x24f411580331852)) (q (w 0x178c19183250136 0x20a43e186870067 0xaa617e83fb100a 0x1c64343811d0065) (w 0xaa40d48827119e 0x34c0e481490286 0x68c1e682fd06c2 0xc6a019c0af003e))))))) (q (q (q (q (q (q (w 0x12a42518293018a 0x1f0c66f818f03f6 0x5dc1d7809f1052 0x66c0c2805d0162) (w 0xbf466a862d033e 0xd8406980af829a 0x15c1fd81a303ca 0x7c0198349100a)) (q (w 0x358c4fc40c5879a 0x6543498615050e 0xecc1e680370316 0x116c64b4195813e) (w 0xa0c3e189f9018e 0x6640bf868303f6 0x27c0ca8d370162 0xd840698185015e))) (q (q (w 0x5341fd83450346 0x107c1d980570c5a 0x7c40283cd018a 0xeaa02bc0330692) (w 0x10ec48040af813e 0x1b3434986770576 0x185c46883b30fde 0x18dc464801b118e)) (q (w 0x31630a8349119e 0xaec36d80b111e5 0x1b34349814d0d3e 0x31e46783b30fde) (w 0xf442a58d1b0f49 0x187c4998b630776 0x130424880c711a2 0x68c30a80c51986)))) (q (q (q (w 0x223400f81a501a6 0xb5c1e686e31196 0xdc02b81a90692 0x11ca00fc033068a) (w 0x1a0a01ec03d0c46 0xdc0778159175e 0x20344558b4712be 0xf446883b30906)) (q (w 0x2a1c464801b118e 0xb5c00f89370cba 0xd1401b83cd0dc6 0xd2446788cb111a) (w 0x7e02b81a90066 0x3352019cc470b21 0x23f401b403d841a 0x31600285d880af))) (q (q (w 0x219a063c0050a69 0x1fac4484195829a 0x34e1b080d28333 0x1f8a042c1bd0109) (w 0x70c406419b8286 0xc629c80308387 0x3620e4c00b1875 0x10044e440d9880a)) (q (w 0x7a620081e883f7 0x82201fc1b3007d 0xa7414b42098136 0x44e31f81128507) (w 0xf5a143c1bb0f25 0x6ec25a42938d42 0x9e07c8026852f 0xda07cc59f0f51))))) (q (q (q (q (w 0xb9c01b429d85ca 0x7c60f880368553 0xda0f7c1ef006d 0xbac01b42df85be) (w 0xb9e2fd803685cb 0xda175c5ff006d 0x17f401b431b8be2 0xd862fb80368647)) (q (w 0xda1a9c353006d 0xd2c01b435f86be 0xb8617080368697 0xda049c093006d) (w 0x22c01b4095812a 0x21e04380368117 0xda03dc07b006d 0x7d401b40838106))) (q (q (w 0xd461a8803683eb 0xda1a2c345006d 0x87c01b421b8436 0x7e60fc8036843f) (w 0xda047c08f006d 0x92c01b421d843a 0x92612480368497 0x89a01bc251006d)) (q (w 0x8a410142278452 0x94611482ec8407 0xd8a176c2290c01 0x1a044c442298452) (w 0xa341014363871a 0x179a146c5bd0b82 0x4c4394367843e 0xd1c2c1436d90f2)))) (q (q (q (w 0x1a2c1b3437785fa 0x77c055884286cf 0x87c1a5833686fb 0xe5e10d83a8871b) (w 0xf144c0833707e6 0x2f621cfc34b029a 0xe5618883950cd2 0xc521d1c7b90ed1)) (q (w 0xeae07b815d004a 0x1062123c669048d 0x9721d7c5010926 0xd2c1278b4f03e2) (w 0x2e440248d6a83e3 0x92610f8248877b 0xf260ea84530de1 0x251a012c0251639))) (q (q (w 0x15a42c585930a1a 0x87458943cf8d42 0x5ac693844107a3 0xd4404a853f0282) (w 0x25745be854c87a7 0xf5e275857d0a6e 0x31e21ecc34b0671 0x170a084c1330212)) (q (w 0x1fc0e841339a3a 0x2a4c09e85ba87df 0x5041a681bf056e 0x21fc3278318827b) (w 0x1b8c378876b079a 0xa94369874904c2 0x90c30a88d106fe 0x198c17b82f50aba)))))) (q (q (q (q (q (w 0x1044218489062e 0x3ec50b89f701be 0x77c34788cb111a 0x5c3a442439126) (w 0xe1424489631702 0x185c1cd8a2b16aa 0x22e43f788d10d42 0x90e0ef88cb0486)) (q (w 0x986025805102b9 0x22aa15bc76518b5 0xc6607780fb0f42 0x30aa199c1f50665) (w 0x10fc2a9439b9296 0xd7c34d43f186c2 0xc0c0f843fb85d6 0xa7416f820b04ae))) (q (q (w 0xd8410f8037049e 0x85410f897683e3 0xca2105c3510282 0x1a6a08bc11703ea) (w 0xa3210ac35305d6 0xac4113428d8cf6 0xc140a381cf0676 0x73e37085da828f)) (q (w 0x5a40b6807f0899 0xcf437b80368563 0xd5415943fd866e 0x7641658c188567) (w 0x39c07043ff84ea 0x4e448f8013118e 0x1fbc46880051156 0x38628d82b3119e)))) (q (q (q (w 0x22ac48f81b10561 0x39e002813906a2 0x4240e840e181c2 0xb0c0df80211962) (w 0x77c3128487059a 0x4c463859f178e 0x1a840a888cb123e 0x1fbc46880051156)) (q (w 0xacc46780e70a36 0x38443b834d026e 0x860fb878c8027 0x38634883c510ed) (w 0xcdc19e83b705fa 0x1a2c28d87ef11a2 0x13ec45541099192 0x23243458827000a))) (q (q (w 0x1a449d41f78026 0x8341128233089a 0x4c46481390212 0x1445581f703be) (w 0x8ce15988cf01ce 0x10a42e185a50a2d 0x7fc00288ab089a 0x1a8433f83050f8a)) (q (w 0x168c28d87ef11a2 0x8944cd8233118e 0xacc46781390212 0x382084c0131192) (w 0x4e4084833b076e 0x234400988c90d16 0xacc467851b0fde 0x75c2dc40e183ee))))) (q (q (q (q (w 0x30cc2d184290b86 0x8343508bff0c2a 0xedc34581390682 0x3841a688770d22) (w 0x1fbc46880e703ee 0x232415988cf0a36 0x156407641098026 0x14455844d09de)) (q (w 0x1a2c2d1810903a2 0x4e434883b704d2 0x7dc070834d10ee 0x1fbc46880131192) (w 0x3b615988cf0a36 0x125c0ef80050729 0x1a841c486bd17fe 0x1424381008213))) (q (q (w 0x1d2c0ee870f0396 0x1bac65e831311d6 0x42446380ed05e6 0xe2434883b90526) (w 0x7dc070834d10ee 0x1a840a888cb01ce 0xacc46787ef11a2 0x267a009c0130a36)) (q (w 0x3861628c070542 0x1482073c38507c1 0xc6c3b640ed896e 0xff41274101843e) (w 0x108414684848213 0xa7412b41f78bf2 0x8ce2ae8d1683ff 0x1fe03f808b03a1)))) (q (q (q (w 0x216a045c1ef0ae5 0x53e1a2821d029e 0x22e1a283b10115 0x29fa009c0131171) (w 0x13cc0cd428d8832 0x284056801c8337 0x2642056c523019e 0xb6c10242a1837e)) (q (w 0x10640d681ea8563 0x3e421a8c92835b 0x104c63d40f98b3e 0x24dc007865c8567) (w 0x281c4ef400f99b2 0xb943e442c38ace 0xd041cb80368683 0xd061a582e50126))) (q (q (w 0x1fa1cac0130ff5 0x83a098c16f0262 0xaa4068416f81f6 0x34e2068c1b3013e) (w 0x1f40e8818108a2 0x17bc4d442a98112 0x24dc26a43978b46 0x189c5f4871e8763)) (q (w 0x195c26582811646 0x252c64c43e18cb6 0x2b0c19343fd83a2 0x441fe4405823a) (w 0xe941b9870a87fb 0x101e2b48afc86e7 0x156c1c5801f15f1 0x256c00f83da8717)))))))) (q (q (q (q (q (q (q (w 0x34ec2b284188813 0x1064280440d8a02 0x17602e8226881f 0x83a20bc1410c8d) (w 0x1ae2107c567089e 0x2d7a140c6bd0502 0x52c2224427870a 0x1ec04381d08297)) (q (w 0xc8c0fc825280f7 0x2ce42cd4253811e 0x10a6172839e8647 0x10e6008862b0309) (w 0xac2180c30112a1 0x308a21dc8350db2 0x241436583f30cf2 0x2dba220c011078a))) (q (q (w 0x110e2c585950482 0x1a341758353187d 0x1114450805a888b 0x6a428d80230aca) (w 0x11141e988048897 0xbc139444b8896 0x1136584831704de 0x22d2227c56500b5)) (q (w 0x112e222844b07ae 0x462228c7731795 0x157429b8c5b16fa 0x23b42b388b509d6) (w 0xb9c34b41198896 0x95c181833a8897 0x462229c011127a 0x28dc1cd4119888a)))) (q (q (q (w 0x14dc62d83690d1a 0x11721cdc011116a 0x176c45644558022 0x1ac41e686e118a2) (w 0xe6c342853d08aa 0xe6e2ae81190ace 0xf5e1cd83d711d9 0x6a445088e5089d)) (q (w 0x7421ebc3d7116a 0x1afa227c6bb0856 0x116e0d8813b0336 0xf5c402853f01de) (w 0x98c1018ae488c3 0x2364466841d0c52 0x1b8c215801d12ea 0x269c0d8813b07ea))) (q (q (w 0xf342ae853f08c2 0x20141cd88ed0232 0x1cf2101c01107ae 0xc21aac54106aa) (w 0xc6275853d16fa 0x3bc07d8ae10ffd 0x2c921ebc00b0a7a 0x4b403688310dea)) (q (w 0x4b60d481df16e6 0x14b42978bcd0ee5 0x53409688d30bf2 0x14f444a88dd0d0a) (w 0x4400589a70abe 0x6c409d81c8825b 0x21741eb812d0ffe 0xe6c47181190062))))) (q (q (q (q (w 0x267a096c2030016 0xb5c11183571332 0x338c1bc801c8393 0xd52101c011134e) (w 0x32ea1aac1b10282 0x10042da43799212 0x267c108874b06f2 0x77c2cf822306ae)) (q (w 0x80a1bcc2d70c6e 0xaac08c42038a7a 0x25ec69d4119825a 0x157422a88aa825b) (w 0x14f42ed42ab8232 0x80c62e87da8737 0x231c1ebc7fb029a 0xbc469d44018d66))) (q (q (w 0x4b41ab899f082a 0x232c00588c90802 0x111416b86b3111a 0x4b608c82ab06aa) (w 0x1a140058015028d 0xf34370839a802b 0x234462888c70d0a 0x235c22588c68557)) (q (w 0xf343708353029a 0x2c46488d10d0a 0x4b608c812d0556 0x7e617381f9120d) (w 0x233a092c1730249 0x7208cc12d0232 0x159c441412d8142 0x1f42155c87310ee)))) (q (q (q (w 0x18bc11942e7838a 0x14bc13187730cee 0x269c0a681850a5a 0x85407d82e70022) (w 0x21cc43b87f10d0a 0x8ce1708726842b 0x1b1a10ac53d0429 0x46401882150a7a)) (q (w 0x157422e82aa842b 0x67a1cdc0110232 0x6d419b8abf00ba 0xc5202ec3c5029a) (w 0x77c0a6844905e6 0xbce45b88db01f6 0x176005834f00b9 0x1860d1842900c1))) (q (q (w 0x174342853d07f5 0xfee164865a80bb 0x17610a805d0735 0x4340e8860d1725) (w 0x14dc64f8450842b 0x269c1f18215001a 0x441d6855d036a 0x3082006c1191102)) (q (w 0xc0c10d82570b96 0x53436583370cf2 0x856008834b078a 0x852006c05d0019) (w 0x17408c88810aba 0x5d407e86d0842b 0x2afc0ff40fd8d5a 0x6d40a6839f01fa)))))) (q (q (q (q (q (w 0x1574008834b075a 0x17410a81191102 0x85631b8d1283ff 0x238467084c508ad) (w 0x85645085a7042a 0x7440f3873b0fc9 0x2d4c30a862f07da 0x19fc36886cf04d2)) (q (w 0x10fc22089010cee 0x85446c85a911c2 0x5340e6819f02e6 0x1df40da89a7078a) (w 0x146c2c9858b17aa 0x1ac445088e50aba 0x22d41d685650abe 0x233c00681ff1102))) (q (q (w 0x36008805d0232 0xf140a68d25112d 0x9c20f3c1c1134e 0x28458c818b02e6) (w 0x7041d681e701fa 0x21c14b41ff8fca 0x440da8d5b0136 0x8560da839e810f)) (q (w 0x316a02fc05f1201 0xf1402f42698a6e 0x13ac134836903a2 0x22042b388b5036a) (w 0x34476855d0232 0x22d451b805d119e 0x233c00688ed0ace 0xa7412f400d80ba)))) (q (q (q (w 0xd2c10a83c5029a 0x17e31f860680bb 0x3428d89670279 0x341aa81191102) (w 0xa7416f8452801b 0xd2c3468215029a 0x1bcc5d1812e8233 0x58421882fb008e)) (q (w 0xb4c45a80fb0352 0x2204472800d0a36 0x85646788050232 0x30c058886b0a49) (w 0x7fa061c0110782 0x79c2bf84d919c6 0x22d407d81c50fca 0x85444082d3119e))) (q (q (w 0x35a446c41e7900a 0x55c670822683ff 0xc0c05880a90c96 0xfe438b83c105c6) (w 0x440e0814d078a 0x1b7c34a837f03fe 0x7143f281e711da 0x233c00688b501f6)) (q (w 0x201410a888105a6 0x27c15c825082af 0x131c60f819f019e 0x225c3b980b109ae) (w 0x7fa058c0110366 0x269c05840cf99c6 0x5840938069019e 0x13e447683cd0862))))) (q (q (q (q (w 0x6a407d81c50fca 0x22d410a800d119e 0x2c60ab880505a6 0x95a067cccd0039) (w 0x4412e41578022 0x7fe008830883cf 0x8aa10ac0110615 0x441d4422b8022)) (q (w 0x97600886c084af 0x1aaa12fc0110e2d 0x443b942698022 0xa5e008879c84e3) (w 0x24f215cc0110731 0x4446642e38022 0xc2e00887bc8613 0xe9a1b4c01116a5))) (q (q (w 0x446ac43998022 0xe7e008889c8737 0x6121d3c0110e45 0x441b841858022) (w 0xea6008852486e3 0x11e2143c011050d 0x444a543c18022 0xcbe008832e87c7)) (q (w 0xfc21a0c0110681 0x440f843f18022 0x4600883fe83e3 0xfda1fcc13b0161) (w 0x41403f43f783ce 0x22020b4c16d02d2 0x4f6058853f027a 0x4141f182ad0c71)))) (q (q (q (w 0x59c2158bc9112e 0x6c409d83f5134e 0xf4c058416d8a7e 0x58c0cd88a2855b) (w 0x145413540818102 0x59c4768d270712 0x1ddc44b808102da 0x6c41fa8ccd0856)) (q (w 0x1b8c15683f90d1a 0x14fc467813d079a 0x226c0ab40818162 0xfda058c233042a) (w 0x4f60ff81b5053a 0xa5a0b1c5851645 0xb5c157416d8606 0xa0c11a419b8352))) (q (q (w 0x5b404e42338422 0xcc4456409d878a 0xcc43fe416d9162 0x5b6442816c84d7) (w 0x10844a982710a55 0xab629e84eb125e 0x23421e9c4450101 0x226420143f79a3e)) (q (w 0x234a1fcc86b021a 0xd3c4718c411456 0x14f4005887b0d8e 0x236c363887887ff) (w 0x5600a869c8803 0xc4441834f16fa 0x80a201c53d09d6 0x176c36e82e7029a))))))) (q (q (q (q (w 0x21ca173c6850a7a 0x289436e82e701f6 0x14f43428c410bb6 0x10566b4887285cf) (w 0x100420a86c705e5 0x1b1c43942f38a7a 0xb9c17980fb116e 0xfe2173c53d0806)) (q (w 0x10843d085f90a7a 0x52179c6b10fd2 0x1a845148879069e 0xbcc275853d16fa) (w 0x176c1a786e0802b 0x1ac429e86851882 0xdfc04e87dc85e7 0x3ec34a8a29038a))) (q (q (w 0xbcc5ab816d069e 0x1ac41ff851b0d42 0x9aa00ac2e7002a 0x1b1c1a788071882) (w 0x8c29e80090fe2 0x561ff80150a36 0x14f4487869910ed 0xd3c43b409d802a)) (q (w 0x28a4463416d9882 0x5404e816d0d42 0x561e98081001a 0x1f7c21881270405) (w 0x22bc0d480fb038a 0x10f204ec00b0ffe 0x1e5c0cd416d8c6e 0x80c069419b8c6e)))) (w 0xf6c1db816c81a7 0xab404e814d01a6 0x14f434285db0dc2 0x4ec2d7079a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,712789),(4,548888),(5,2040039),(6,118205553811509),(7,2535568627544614908682452840333356),(8,6789077394806905610281),(9,14362550368),(10,968357490821955637),(11,1002760449472315026431040233493),(12,972891332120027271),(13,15504023604),(14,14631420108),(15,4362502177),(16,1031425479670136872),(17,876630),(18,25994340258578088721457158),(19,382835107062423557),(20,10773348923201055662093),(24,139104932782293),(25,12913153244445618585620),(26,14905446628855503986720),(27,8560118009300832550952),(28,106115288473640),(29,20771662155538044358540889757403488302),(30,968378385435901991),(31,990909028627521670),(32,55531041890309),(41,32039153918680209994088487),(43,16711852072),(44,14295769140),(45,32040113230447832709111840),(46,127008022994984),(47,309518561423967999809823391788),(48,623986766683763772638777114657),(49,14362083413),(50,7969952775289411379241),(51,15503335559),(58,876631),(60,64986551926765506207555719),(61,80274080735272),(63,84122438541352),(64,136353871233077),(65,9195020328),(66,828746454143213701),(67,8117526765265436581928),(69,139099831173160),(70,529902717722496021592265203745),(71,9195003944),(73,9731907624),(74,10268778536),(78,616563358500076866589159759913),(85,4612176957519572533273),(86,65894131807253458274287751),(87,936843840987472007),(88,626449649592270564209365942312),(91,563003285440045109),(92,139102516093015),(96,436871705521168396),(97,959372835381493905),(98,68177841807427),(99,68177841971287),(100,272378848128770762209541554192),(101,563009331411722260),(102,10268876852),(103,9076770979995937505430),(104,936843839980765224),(106,175654130839355399),(107,8187789359),(108,32039707438116354839379989),(111,454917993894682649),(112,563005482315669545),(113,15089999660526313381934),(114,10805051408),(115,68723436593172),(116,71335183677961887726084121),(117,9335092951572641652946),(118,47834259382294),(121,212951378865835038518750003204),(124,6612793470667110846540486774358041),(126,9335079442970970644640),(127,66498742345049960996716628),(128,127008962560040),(129,207993875794613579707081441286),(131,84122639949876),(132,74357498024303496445100072),(133,10000425012),(134,14295408774),(135,959370087072161844),(137,4612185977915450081338),(139,6936804518167793008680),(140,14429986856),(141,2150098845719262843409411208265734),(142,10000310324),(144,14295408692),(145,117107988668468),(146,7822117628767976325173),(149,391835709717291015),(150,119860593041549),(152,65288783381669163702583336),(153,71335072956957909446852756),(155,12953264180),(158,1153027620096901160),(163,74357424376948685458685993),(165,1108003719927685255),(167,118206560108584),(170,981881486528618629),(171,12483674284),(177,307042076661144513611813109804),(180,7969822190145161576488),(183,4612172460519162552345),(188,1777731),(189,855775748488863879),(190,68727664648261),(192,14430027923),(193,262474421784354429875494862880),(194,14429814929),(195,986405427121127564),(196,71637304380335269904613428),(198,9334881247200346013720),(200,8412152194057900466201),(201,19647000139804861551255560),(202,10134519894),(204,1139537163924963430),(205,262474421747406886985527533593),(208,4612163456618577018945),(214,30225949706237499448532996),(225,1139547610224959540),(226,436871705521192977),(227,9335092958718191763509),(228,2150190464162982061525269766881284),(229,224307217989731),(230,14429986970),(231,9298280544712129183936),(232,9798992004),(233,6912720934),(234,14942245541958624911366),(242,105013562023960),(243,12953575596),(244,32039855012066195602448405),(245,10773348923201055662084),(246,10773348927599370608644),(247,95118829191208),(248,69823878667338338674319400),(249,1126006022332702874),(250,90718635196456),(251,75264081870705449968771113),(252,1121522216464326696),(253,32039855012066195602448388),(254,139104932773974),(255,140750441873584),(256,125905155432500),(258,60479649480721),(259,391835709247488007),(260,66801010715975157009154181),(261,127008022667304),(263,4612140935321770827796),(266,16980091054),(267,1324114368627277863),(268,3726683684792017559557),(269,11745419304),(270,11208286248),(271,15503515688),(272,304566196803930182745284264002),(273,454899300452180009),(275,1035923583015108649),(276,9150449853403419287593),(277,12685000756),(278,722987208043732522256977526788),(281,56628003282952),(284,35738087759892),(285,1139536064412590180),(286,1139537709519003701),(287,125908847075475),(288,15089914069592599502880),(289,4464566982180191150105),(290,125906698272808),(291,30226281675577079130800132),(292,8523224521153279229992),(293,8560118009300832780328),(294,5608458777233694466072),(295,8560118003803140194344),(296,864788446912544809),(297,1031425481549848616),(299,12953559214),(300,6912868399),(302,9445872497403912134830),(303,106115355779217),(304,39034340671495),(306,117661972430864),(308,959367887646474292),(311,454899300049461268),(312,119861197504711),(313,32040223973969267557703684),(315,12027741062351356018694),(317,17614360195767043623807583317662048274),(319,56628070424613),(320,68727664771117),(321,6912614447),(323,8117504247267299786888),(324,106115221471367),(325,1031441972680376372),(326,97927603525213386760093700),(327,125908511531060),(328,1117018615964434484),(329,68723839303727),(331,7121298999747664085137),(334,106114751766568),(336,7969862735735947329669),(338,558513432124194863),(340,14429593737),(341,1135023667215573056),(343,272378848755969071763681574944),(344,60479649619985),(345,55531914567757),(346,688374454119786135678038908934),(347,118761551675525),(348,140750441873553),(349,16980353230),(350,1071953480082833553),(352,35737282355232),(353,563003285440004116),(358,68723436593188),(360,292766964148019217),(361,16644743288),(367,106114751782952),(368,97318524297256),(369,1564844),(370,106114751537192),(372,32040113270980229355446304),(373,16712015912),(374,1117020816129425449),(375,37782953658532082238308398),(376,2150190453584401461496005454520324),(380,1108003717578432564),(381,1819512527936462880),(382,1466420),(383,56631425884201),(384,37480759169166469484625964),(387,2515281264668874036450025921691668),(388,1153060608197492910),(389,11543953553),(390,454900949316952085),(396,8449577112458974404629),(397,128108608659496),(398,529902414494705247877689942041),(399,4612122903328927850521),(400,272378848977420079788173148204),(401,2515281263460686172177734709035040),(402,828760198978109492),(403,846774597487591476),(404,846777896022474804),(405,267426181756996974043675885612),(406,184665178586120197),(407,1139529467410686151),(408,37782843036627081601138754),(409,959350842195345448),(410,101166815166614),(411,104465954029718),(415,101166680678452),(416,1044941229173907496),(417,12953526324),(418,12415565864),(419,12416393268),(420,16711622708),(421,12953526312),(424,12416393256),(425,16711622696),(426,16711868569),(427,56631627259949),(428,37480722248666069948809260),(429,12819243173),(430,88859811332358983733592105),(431,136902151184424),(432,15638257704),(433,562979093499682824),(435,1044962122311188520),(436,9224412471734738190486),(437,414377898989232148),(438,864775247806234688),(440,125907034955828),(441,1031430429889052724),(443,117110606078004),(444,262474421895034896515433144361),(445,68727664451629),(446,37782658488095159175290900),(448,8117414157132810461236),(453,68723839180841),(454,1040437629546577960),(457,8187682863),(458,14362083352),(459,139103724937421),(460,1139531663681945745),(461,633901772789642017670159401105),(462,139102718173317),(463,16980287641),(464,20771337609744868847694398728851259424),(465,309517048717031856498652069908),(466,12953559092),(467,1040437629412384913),(468,990898032773046412),(469,238718269719232517),(471,97926681156481205154250756),(472,101553753776738871487627280),(473,16980090932),(474,436884902009708561),(478,31133566480214698580189191),(479,14905527693099577851948),(480,112710210723974),(483,436871705521209361),(484,122407133819733020384477188),(487,309517049934652090945362149420),(488,65289927250955562099204136),(489,118205553483816),(491,5132066193082372694124693979209748),(492,9076667383458733277224),(496,20605265247339925158246155759579955204),(497,118210855846020),(498,846777896961876020),(499,563006585048571945),(500,722987208043732520057752944644),(503,689131016531509288),(504,8523368657785120161832),(506,14430101657),(507,1134959888830046261),(509,60478508621841),(510,1108003719927185540),(514,8117414167029421744180),(515,68725986926624),(516,562985691710357545),(517,37782843009586240235675673),(518,53835701453303187070887597185087733764),(519,97926681120450758465191940),(523,1108003718585065524),(524,1459221259950268420),(525,127008962699470),(527,138546787024920),(531,68725651234869),(535,56631627538511),(536,382835107532316694),(537,1468229559387799623),(538,1468220762757849094),(539,1468229558850871302),(540,1139541013222318225),(541,53330676359185),(545,262472608211103513002650279977),(547,105562780344361),(550,17614096571487847502508596971625095188),(551,65289927079801733627674770),(553,1107986675081248918),(557,118761685459092),(563,124808999739558),(566,32040297616812779986280454),(570,15053020595190753755202),(574,1328598175166021636),(577,139096341872727),(579,549493036447866899),(580,563005482315620372),(586,8560226107788530851973),(597,563000535318700052),(600,950343644082241588),(604,292763115857453076),(616,436899746557460497),(628,14351972260597132320786),(634,136901949571124),(636,4612122914324849532953),(642,136901815214132),(643,32040113230447829554610180),(645,1010196855490234269703692992578),(646,8187936815),(647,9298271529816292950212),(650,13758505095),(654,37781367098916409127936006),(659,43984827580448),(660,136353804877944),(662,118761685827734),(664,65289927223913072338960408),(665,118761551708293),(682,14499438108649850052614),(683,1153060609606778932),(699,136901815468084),(704,139100570034228),(707,55616491349508645069029462),(720,213861857525859),(740,14905446628856040955950),(742,138552828133500),(743,563017030409134125),(749,1153058410315161816),(751,168797668231353642107220548742852884512812),(756,1071984270166909094),(769,127558852821127),(770,37480722248663321169739820),(777,14429986868),(790,14429610036),(797,885524789128048197636),(804,12027772588649064611918),(805,16040706222),(808,9076843046387410387110),(823,262473817100029646079260827668),(840,68723839320117),(842,4612122914324513988633),(849,106115489759284),(850,77380587498732847335899188),(857,684599925623136277),(865,549493036112060435),(867,139104932790465),(882,1751936540138848260),(883,53332018831392),(886,1121513967912951894),(887,1751958533056086060),(888,1823994134176776196),(889,3318039),(892,436884902143983641),(894,3252489),(895,3318025),(897,3219725),(898,3186959),(902,8388993063),(906,3252503),(908,10134519904),(909,3350807),(917,3219749),(918,3252517),(921,125906430828596),(922,3186983),(924,3252519),(927,3350823),(928,1769972931565568044),(929,1787960941393371154),(930,1783483730447679532),(931,105561505751093),(932,1819512527466643500),(933,1842030525603495980),(936,3285297),(939,968358592548855860),(940,14352044320389790793794),(941,14499618272979467206722),(942,14794766178158820032578),(944,1031425481684066356),(947,12885614656),(948,3910998008641085620268),(951,12013584516),(952,3252549),(954,3318085),(955,118209849327769),(956,3187015),(958,3252551),(959,3318087),(961,14942340130748496445506),(962,14647120165776485146642),(964,14757800630218742456338),(967,262472305868950137102397882384),(970,3318097),(971,5704802357),(972,3318109),(973,3318111),(975,2474706541639984282934696663859250),(976,125908511531156),(978,32040076400021076062076994),(984,29140346839060),(985,563003285440143392),(988,68723033874452),(992,32040113230447832239292460),(1001,1819522976048488501),(1002,7248150575),(1008,117661972824128),(1009,115458788458643),(1013,1139537163924217958),(1015,139102583201888),(1018,84023517415798392693522438),(1025,68727664918605),(1030,140754468642868),(1032,382841706414252057),(1034,1107981725869457460),(1036,7969925792727800356997),(1038,3726679202636424126496),(1039,9298280535365206507668),(1040,16979796020),(1045,1472735358776606786),(1047,140750441906329),(1048,29139474259987),(1049,6913040429),(1050,436884902143926289),(1052,139102516609076),(1053,22542538711057),(1054,139100570148916),(1064,144128933447737351),(1068,10402971780),(1071,117658012811350),(1072,127008962281605),(1073,4612163455518931173429),(1074,46733271146501),(1077,14832804046),(1078,563010433809465410),(1086,60479918317645),(1087,216195324518277127),(1093,238713322386694149),(1095,2150098844208105591415721020260358),(1103,6443155540),(1107,8560320688878397751429),(1113,68726724976693),(1135,67627347927078),(1139,32946955232168386186657838),(1141,1819512527936544812),(1143,1139548160517644476),(1147,382838957635182617),(1149,7969952820925654245509),(1153,1130524467246309524),(1156,15053020599039849799746),(1157,84122774044758),(1162,32040113230447832709193772),(1164,127008962699430),(1165,14430126233),(1171,8338793068526037368872),(1176,139100905013300),(1177,8389509182),(1178,307042378892522854974721736748),(1183,16040730798),(1184,76473782309392211704676384),(1187,262470492037476332793191841836),(1188,1837528577592639554),(1192,37480611406061045989883948),(1193,1139531116745236676),(1198,1139529467276443796),(1199,262472305721394198911230951444),(1201,8188166191),(1205,1071984270166769830),(1209,56629546967087),(1212,16912449623),(1217,1139532215585603648),(1218,8389361724),(1220,8389492796),(1223,454896551270432809),(1226,562985690569449504),(1229,127005942448278),(1231,454892702644117542),(1235,16980336855),(1238,463926291520200745),(1240,7248289839),(1244,292763115857379348),(1246,2048766033420227578026672261546020),(1248,8389492828),(1253,9445602264932790042685),(1255,68727664549933),(1261,1787965337157812228),(1263,563003285440184340),(1275,414377898519330841),(1277,4612100396326712680473),(1281,14610298737421724516418),(1287,454899300049428518),(1288,382843355278901268),(1291,382835108740366361),(1295,9335097462319832473764),(1296,138552827412577),(1301,8389435484),(1307,1745043),(1308,1040437078246555688),(1311,20771337609745775615891122542405337132),(1327,10847144908894574551076),(1329,9076770979995400183955),(1330,118761685827731),(1332,56631425687559),(1335,1121531562515169464),(1337,16040648878),(1339,1031445275242807444),(1341,2535563671855448907461402672087084),(1347,7248601136),(1348,56631426015279),(1352,140750441799833),(1355,53332488167441),(1358,1126004373065261234),(1360,68726725025851),(1361,126458065182804),(1372,1040435979876712623),(1375,101166815117462),(1376,106115221471385),(1378,56631627399206),(1379,6913040454),(1381,684626311486185496),(1383,954842291477291049),(1396,22542404493329),(1397,932341890627543176),(1399,563005482785480745),(1404,35738154770464),(1408,722987208486467894123423760388),(1410,91812442480676),(1411,7181180969),(1412,382843355748802580),(1415,262473513614020486333089488900),(1416,37480611392548597437677612),(1422,3173137230899041058820),(1430,4501460462632102674469),(1433,936845490254913669),(1435,307041169708493863709275947074),(1437,495452589698260999),(1441,3726656680787848798233),(1443,55531042119757),(1444,14497276039),(1445,68726255525973),(1450,8389435452),(1457,647216),(1460,1761493),(1463,123314344747336099095494722),(1465,382828510462550021),(1466,59380540940324),(1469,6913015887),(1470,118761685926023),(1471,828750302635278469),(1472,55531578957860),(1474,118210252128422),(1478,88859811116179601865359365),(1483,68723839295520),(1484,4501496501875354517541),(1490,454917444138770437),(1492,454889953395154949),(1493,127008023158934),(1511,15503909077),(1513,1824016129711505474),(1514,1783483733065171010),(1518,8560329699925943435414),(1519,486444291670548557),(1526,8389451838),(1527,262472607952817576271285862406),(1530,15089733919008555704326),(1533,56631426162767),(1549,68723839320109),(1551,932333093527847048),(1554,990912328840544404),(1561,14227865687),(1571,6107602964),(1572,454892702778163205),(1573,382843355748802585),(1574,463893304023654407),(1576,563005483121025065),(1579,68725986992195),(1581,120960776315013),(1582,292756517445337105),(1583,47833453633555),(1591,55529833930793),(1602,70125593703468927250366550),(1609,10847149439983603220486),(1613,843843),(1615,139102651064525),(1618,1153060607593439420),(1623,60477233561645),(1625,30830043577577798159613956),(1628,9335097462319832506541),(1629,60478508769321),(1633,7382507579),(1636,712771),(1641,53330676531217),(1642,968378385436033174),(1648,130857387729111),(1651,35738288988192),(1655,139102651064468),(1658,1130524467044843668),(1661,124807321944214),(1665,436884902009765913),(1666,563017030140862524),(1671,5369094183),(1676,14905446628855168466976),(1679,68725651284021),(1682,932349587208978577),(1686,19948751844240868136501252),(1693,454892702778335252),(1699,884815),(1714,490945691066671136),(1716,3726656680787848798228),(1719,283753167957860360),(1720,108308070047764),(1722,14227791956),(1723,139103590605013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2652720 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c0188b43115d 0x2c3ff88d31a3e 0x22b401888da81a7 0x2da44428bd28063) (w 0x267c30c82110e92 0x77c1118b7506ae 0xb5c68f819b0062 0xde423882768063)) (q (w 0x84410987410ef6 0x1ff41118357133e 0xb5c04e80d30062 0xf4c006851b0046) (w 0xf5a018c0150102 0x1fd204ec3f70632 0x26b40e4802d00e2 0x1d04389883118de))) (q (q (w 0xd5c4cf82110426 0x232446381df0446 0xb5c28d80230016 0xf4c00a8031013a) (w 0xc43fd800d0102 0x1f442238204801b 0xb60d88776802b 0x3604083550019)) (q (w 0xc645784f911c5 0x20600682d30a51 0x96c12a82c90655 0x158c2b586a10076) (w 0xee350803a813b 0xb7c55c82530edd 0x168c30186510786 0x34e345821f06c2)))) (q (q (q (w 0x96c12a82c50655 0x7744ed403b8076 0x1adc189831705ee 0x280c07d82070076) (w 0x23aa01dc56b0ac6 0x3ec1c48bed089a 0x19c01f416d8f06 0x87c18d85e48337)) (q (w 0x95c1f941c98b46 0x69c4284203836a 0x4f416f825684d7 0x7fe36f813d83fe) (w 0x95e4178a9104ad 0x59213bca9d02ad 0x18ac05142ad80fe 0x1b7c12b40a38c52))) (q (q (w 0x6c451b82ac84af 0xab608a83510272 0xcda164c57d0731 0x217c3fc42d3843a) (w 0x7f60fe88c485cf 0x664a980190039 0x25e404085430d8d 0xbce006808103fa)) (q (w 0x21dc18dc58903f9 0x35d41798081001a 0x3404081fd000a 0xb8410a825c85e7) (w 0x9763538782842b 0x202170c4d70039 0x4c40b4405780ae 0x3418d41318362))))) (q (q (q (q (w 0x316c0fb431b8102 0x8442c688e683ef 0x88c217899f16ea 0x150c0fb88c703be) (w 0x23240fe888d05ae 0x23442be800d0016 0xbcc02b831b0102 0x2040fe80051aea)) (q (w 0x20c413d41fd801a 0x80c14e84528447 0x80e1e281b5157e 0x222421083311175) (w 0x143c45d427b917e 0x1ac4288857b0662 0xbce33888bf1112 0x28dc0e8821d0511))) (q (q (w 0x21c03d82088637 0x21c18d407b85ca 0x28dc03d831a810f 0x23c04181d080f7) (w 0x17e41798a6e8413 0x150c376800b117a 0xbcc03288ba85e7 0x2c45e81fd04f6)) (q (w 0x19600680810a86 0x34032831f10e9 0x524113406583fa 0x1624032427b8672) (w 0xf7c0ce406580ae 0x5fc53785db0166 0x15ec40f850f021a 0x10840fb85f910d6)))) (q (q (q (w 0xf9c46340b38a86 0x232435881b50166 0x143c0e740b38016 0x10840fb85f90af6) (w 0x1ac443b8c51118e 0x7f402b80650a86 0x7f403280b30102 0x28fa02bc0570102)) (q (w 0x162417340658ad2 0x5fe00683950167 0xc7445c405780ae 0xc601888c8833b) (w 0xf141a08a970fb1 0x22a40fe82eb0ace 0x73e040800d00ae 0x9b4181827b08a5))) (q (q (w 0x1a1c1e2829704ce 0x71434a87d906fe 0x21d407d86ed039e 0x2c00688b91152) (w 0x73e02b81fd0102 0xa7413b41f78b12 0x19d433e82df07d6 0xd7c09e81f904a6)) (q (w 0x231c30b809c83f3 0x163c101871903f2 0x1a1c1af88cb111a 0x23241e283410fb6) (w 0x1acc27f82eb0016 0x13fa04ec4df02a2 0x27426f858f0076 0x232c45588770d66)))))) (q (q (q (q (q (w 0x73c0fb88c9111a 0x7f4040800b02a2 0x34059403b80ae 0xee006803b072a) (w 0x15c00685890339 0x5b204ec1fd0076 0x27ec2b1856b0b1e 0x27444688cb1156)) (q (w 0x2c006819d0062 0xec02b86b10102 0x223a005c17f03fa 0xbc44c7400d8526) (w 0x15846a387828063 0x28ac30b87490ad2 0x9e4657403b870a 0x19ac2a784e880af))) (q (q (w 0x2060f587290b42 0x35a04ec68b0391 0x1ea059c2c51ade 0x1fac471407b8696) (w 0x5fe3cb888482db 0x6763d8827f062d 0x73e47b8b0f062d 0x198c17a87690db5)) (q (w 0x174a0fbc3010626 0xbd4029c5d100a6 0x7e618083130cce 0x6720fec783077d) (w 0xc04447419d80ae 0x67631b819c8407 0x94e39c8b8d13b5 0x2fb43dc89730ed1)))) (q (q (q (w 0x125c00b426d81ce 0x26141b1898911d6 0x21ea00bc3890d22 0x9e645e82778232) (w 0x1a841c9870d0469 0x1e6c320803284f7 0xce3b487491266 0x9fe14183bb0df1)) (q (w 0x2a5a14ec48311a1 0x32606486551292 0x72402ec05d1175 0xb7e31a81c98d16) (w 0x11ac26782790192 0x202064c74b0f82 0xc44189802b01e2 0xae35482f511ee))) (q (q (w 0xac18082df04f1 0xec432e402b8192 0x34c46440818c0a 0xae015834b118e) (w 0xc4c18b82f70049 0x40402e4025808e 0xa5413c81c914e6 0x4bc1d5402b8056)) (q (w 0x239c484865c80bb 0xb742498a968193 0x251c47380c90b62 0x16143a0874f0e96) (w 0x4064a883130cce 0x37419180df0cd5 0x11c03b812f09a6 0x726624815b02c2))))) (q (q (q (q (w 0x1c06e807702b9 0x140c003c66b0f12 0xb7432e85af0b56 0x7240d385950b2e) (w 0x1d7437e87150e9a 0xc546248a030eb2 0x1a41a582488393 0x16b4003424982c2)) (q (w 0x1bfc04c849b0826 0x1d3c3a987510e06 0x9240d3859505ba 0x133c30c865d057e) (w 0x9e40eb85850392 0xbd43548c49062a 0x1e31e802b0202 0x9ac24c804d0175))) (q (q (w 0xb740d38a9700d6 0x1d2c4a389090192 0x1bc42c287410e9e 0xc3c1b7406b8e92) (w 0x1c7432681710b6e 0xbd43ae81fb0646 0x87c1b0824a8133 0x2e0415f81d70696)) (q (w 0x133c30c859b0cba 0x29c02a40998132 0x1c1c053c2170866 0x1d6c39c877d13b6) (w 0x1de405340bb9406 0x1d342aa87050e6a 0x186432e82dd0e9e 0x54c0d385970176)))) (q (q (q (w 0x1aa407d809902b2 0x3dc078806b04f2 0x1b64015863d000e 0x162c08040078b0a) (w 0x195a04cc31305ea 0x19ac54b82dd0b56 0x2f4c06c8b370ea6 0xbd435483110b0a)) (q (w 0x3dc07d887d00d6 0x162c180809901e2 0x582003c02b000e 0x2e6418a406b808e) (w 0x1ae035815a814f 0x22e405dc3610bd1 0xc42064c635043e 0x32446440d99732))) (q (q (w 0x2342080c0070193 0x22ac275853712ba 0x4040fb80ef01f6 0xfea003c0071172) (w 0xc097410189a6 0x1d8c1c8831282e3 0x35c2c287830cc6 0x8620e4c25b0b16)) (q (w 0x7de62486670b2e 0x1bf40b0806b00ed 0x7dc03bcbd50b2e 0x21f40e482990cb6) (w 0xa9a0fbc63f0202 0xa9a026c04f009a 0x1340af8049008a 0x152022c3230ca6))))))) (q (q (q (q (q (q (w 0x165c687865b0536 0x10cc022815902a6 0x280c2d88bf50efa 0x16140f4865f08ea) (w 0x18fc43e858b01ae 0x1b5c06c404581f6 0x1d8c3c2830d0722 0x3ec3c18a0303d2)) (q (w 0x196c265858501e2 0x7dc02282990cae 0x11631f825b10fa 0x1364558bcf1191) (w 0x12cc32a85af0a02 0x2f7c32a40559172 0x1540fe40d98c32 0x1560158313062a))) (q (q (w 0x36402a80fb0099 0x198c32f86610d4e 0x18fc02282a51172 0x2c015800704b6) (w 0xae2d18926800f 0x18d4180404d90f6 0x21e451c809912d6 0x21ec21f8361009a)) (q (w 0x33bc439404d90ea 0x21d402680ef01f6 0xac43c404d9106 0x21ec43b804d008a) (w 0x134c2934007800e 0x1ac15a402b85b6 0x2a8a022c15b02c2 0x1360b688d30f42)))) (q (q (q (w 0x27445d8b691159 0x1952026c635009a 0x13402d84cf1aca 0x2da4551404d8016) (w 0x85415e405582da 0x23143ec857d0592 0x15410f80bb1152 0x21f402d40558c6a)) (q (w 0x3bc07d804d00aa 0x1bfc379802b008a 0x1a3c0d486e305f6 0x231a026c00b079a) (w 0x133412e4055813a 0x196c5808619014e 0x1bc17b80dd0cae 0x1bfc022812f05b6))) (q (q (w 0x1ac0b0815b0de6 0x2f3c45c405b8e5a 0x12cc49a40999156 0x264623859108d6) (w 0x2d8c1ea836a813b 0xacc62387830ade 0x16c04e809901be 0x1d143d187ad0192)) (q (w 0x232411c874b0e92 0x3ec04c405b809a 0x13602688c900b6 0x88202dc00300b9) (w 0x196c5b180d70df2 0xb1c4d8863f0776 0x1e003804d00bb 0x10fc10f814d17b9))))) (q (q (q (q (w 0x2f4c2e4404d86c2 0x1e0118006813b 0x1e5c10483f11109 0x5e4444843f14ca) (w 0x1e00380a7912a 0x2ee00585890539 0x33bc4574007800e 0x2322064c0ef01f6)) (q (w 0x1ec413b83871a06 0x2e1206cc8e30192 0x79c1ec40df85c6 0xd9c33e80de82a7) (w 0x10fc1b08275043e 0x321206cc00701b2 0x8240f8417983ae 0xd2c0a980d3060a))) (q (q (w 0x54e345821f10ea 0x74404d811f0161 0x71a08fc1b3146e 0xc5c20888bb03ae) (w 0x22a407d8b0904de 0x1f640498067023e 0x54c1c3827505a2 0x5b4003823d04ea)) (q (w 0x2312003c00b01b2 0x1e06c80070176 0x136405082a9050d 0x269c69282bb003a) (w 0x1f7c0da814d078a 0x1c43d88c9038a 0x37420640bb8192 0x11c09783c905ee)))) (q (q (q (w 0x58445786f30eea 0x2da401a888b02b6 0x32405d88c90352 0x146c0118007112a) (w 0x13ac29b80ea8177 0x36626c82e08193 0xc5c17a858b0bbd 0x77c69d8d6901d7)) (q (w 0x106c262819e82a7 0x54c3ee41e799c2 0x21620f4c17f0fae 0x28412f818b1666) (w 0x36415d801d01fa 0x79c0f480671a4a 0x5341e289a7036a 0xaea07ec1c5075a))) (q (q (w 0x1f5c03380ff1a4a 0x79c45681df15d2 0xeb40a683c5036a 0x3f607e80ef01f6) (w 0x3fe00e82a9183d 0x12b40ef84111421 0xe5c2bf862f10f2 0x266c06c809f01fe)) (q (w 0x1f440a689a701ca 0x8a443980fb038a 0x146c011868f01fa 0x1254430409f8016) (w 0x12fc0c081d1084a 0x33842f7841b0c06 0x2c12188c70b46 0x27e064809f087e)))))) (q (q (q (q (q (w 0x72c37c86d70cd5 0x20c406e8d3b045e 0x584023811b05ee 0x3960d4824102b6) (w 0x46c03682d70325 0x3f60d480e501e2 0x3240bf851b0046 0x3fe05d8007013e)) (q (w 0x204235846f0b21 0x1e543cd873906ba 0xb5c02e87490e8a 0x46e11c8c5d0046) (w 0x64e064817f0a36 0x3fc0c980fb1155 0x1c05d809f0192 0x21fc038847c813f))) (q (q (w 0x954167823714be 0x20c4064817f03b2 0x27c00380bb03b2 0x1c40368cb2813f) (w 0xb3c11b82311062 0x236a05dc1d904aa 0x5341e281e702a6 0x220c45281c111d2)) (q (w 0x22dc07d81c50fce 0x1c47188d1179e 0x1c45280bb013e 0x12e408d40c9813e) (w 0x22dc07d80c901ca 0x229447488e3179e 0x27e003851b013e 0x1f641d6857d0335)))) (q (q (q (w 0x302064c8a9038a 0x6d43ec818f012e 0x3bc1d6857d0336 0x22e443a88a90192) (w 0x27c005816d047a 0xc141b44097800e 0xe6c0ca81d10d8a 0x17bc43080e9143e)) (q (w 0x75c0ef88bb0b46 0x19c1d681b5078a 0xc5407589f68183 0x35c40e340c981f6) (w 0x77c06088bb0aba 0x7143ec80c903ae 0x22e405d809701f6 0x22fc444800710ea))) (q (q (w 0x2c04f816d047a 0x222445f80fc812f 0x8f400380971172 0x1e005809f02da) (w 0x307c06c886b050d 0x74404d8089030e 0x19c0dd8a37021a 0x1c04f8a2080cf)) (q (w 0x2c04f88c5053a 0x6740fc4007800e 0x98421a40898c6e 0x132c0e4882b12e6) (w 0x6740448259099e 0x46443940978046 0x1c0bf809701f6 0x1cfc3bd80f88137))))) (q (q (q (q (w 0x19bc2b28b6f0eb6 0x167c011858516f6 0x26e5b4809a813f 0x134c15f8cf51281) (w 0x1f6404683f30846 0x21c1e281b50636 0x25c077857d075a 0x1c1a588890016)) (q (w 0x25a043c09b10ea 0x222404388a901f6 0x21e2c480070136 0x2bac0cb81770039) (w 0x52403e80a90186 0x6d41e2803f0a2a 0x1f6416c8204807f 0x18dc2be83ad007e))) (q (q (w 0x1c05c8b6910ea 0x49201fc0870016 0x63c1d4818b1666 0x349415d801d0142) (w 0x6d44d383ad01b2 0x1f5c5678204803b 0x21cc0a683c5003a 0x1c043803f0c6e)) (q (w 0x8bc1f08312811b 0x60c37381610cce 0x7740ef80fb0c6e 0x96426783e0812f) (w 0x26e31b8301058a 0x25c04d859506d5 0x67406481df03ba 0x5fc046809781f6)))) (q (q (q (w 0x21c01f851b0046 0x25c454408d800e 0x8a04dc58902fe 0x23404d40a1818e) (w 0x2c043803f0142 0x2dec07c403f800e 0x1bc17b8b010b3e 0x1cb439c8045025e)) (q (w 0x1d1437f86f30efe 0x56c0b0806b0e92 0x1160d482391372 0x9fc02280ef19dd) (w 0x1c01f80a10a36 0x349409640878016 0x36406882e30162 0x5344d380930366))) (q (q (w 0xac02287d701de 0x146c0d4805d05d2 0x2c050808702fe 0x47a02ec007007e) (w 0x1f6402182c904c6 0x222417d802b0de2 0x3dc078800b0172 0x6a413f804501de)) (q (w 0x2c05c8a370412 0x22a407d80448057 0xfc015827f0b12 0x2c050805d000e) (w 0xb5c31b82ae8057 0x1c02ec0a10352 0x21e005802b007e 0x21e0438b6902fd)))))))) (q (q (q (q (q (q (q (w 0x222202ec05d0015 0x2c043805d018a 0xae015803f000e 0x14b40a2839d03a1) (w 0xfe29b832f1692 0x3ec12383e9142d 0xf2406e83ae80bb 0x1ca439886e50eea)) (q (w 0x257a02ec0fb00ba 0x1f5432f8bfb0922 0x22414182a504b2 0x2b12043c51b0016) (w 0x22607d8261077a 0xfc45580fb010d 0x22aa043c51b0046 0x1fbc01f80870f2e))) (q (q (w 0x35dc46340878016 0x1062046c00b0486 0x1da43ba832108d6 0x237c152409b8e92) (w 0x8cc10140b18422 0x67431b800100e2 0xc0404d8c4a8173 0x2c204dc00b0142)) (q (w 0x23dc04d40b18c6e 0x67405c80b10602 0x22ac05080fb0c6e 0x1fbc28d8087011a) (w 0xbd4183409b8016 0x26c0ef8d3b062e 0x23445580fb0142 0x2c04380b10fde)))) (q (q (q (w 0x190421a40879936 0x199c029c0531926 0xc000812f0756 0x1cdc3a4877f0de6) (w 0x23601182390e82 0x98453480d50ba9 0x199c17b86f10137 0x1bbc394808d1602)) (q (w 0x23611c80230e92 0x26c58e8d2d02b9 0xc5c33382f703c6 0x26e41c381a50626) (w 0x1dfc029408d811a 0x14e3a087370e92 0x22aa04dc319118d 0x1e9a01fc02b007e))) (q (q (w 0x12dc32485910efa 0x1b6c32f86a70ba2 0x14a05cc6430776 0x2342cf808904de) (w 0x2e401f80fb1022 0xac043851b0046 0x1fbc005403f800e 0x17201fc02b007e)) (q (w 0x56c0b08027008e 0x51c0e8405381f6 0x13ac3468b7d0a66 0x1762e388ab0a6e) (w 0x2a1c32d84910101 0x1d243ca82d70c6e 0x3ec62e88110972 0x21c05880a100ba))))) (q (q (q (q (w 0x20c437840818016 0x77c2cf8ba50112 0x204425c87490102 0x2c4446805d01f6) (w 0x1fbc00580870142 0x1a3c01f82290016 0xac4468087079a 0x22da015c00b000e)) (q (w 0xac510802b16d2 0x18404f8052807f 0x13dc2e680fb1106 0x229401f8007000a) (w 0x9fc022405d8056 0x3ec01588e900ba 0x116003803f000a 0x22944748005012d))) (q (q (w 0x159406e840e80bb 0x1dd41e486f103be 0x2dcc01a822300d6 0x11402e81a90862) (w 0x2294003803f01f6 0xac468802b11d2 0xb6426980be800f 0x2b2015c073034e)) (q (w 0xd659981d100fa 0x2f3c43a834b0279 0x1ac401fc68f0dbe 0x116003800b04f2) (w 0x161408983cf1381 0x1c540b8405d9266 0x2f5403b806b02b6 0x143440181010b2e)))) (q (q (q (w 0x1a8402e87690c7e 0x18601187b901ce 0x1ae43981191151 0x5f4017858b04e5) (w 0x2ac2708503041e 0x1ac4ef856702de 0x1c3508023008a 0x9e401f800a805f)) (q (w 0x1ac401780fb00d6 0x39c1d1402f800e 0xbe2c4802e807f 0x1d1c2058589014d) (w 0xbe003802f079a 0x1c0178c9b00c1 0x144025815e80c3 0x1da412c89730b2e))) (q (q (w 0x1cc44ed81eb059a 0x21b45e98bd50c2e 0x2fb41bd8c9b1006 0x3dc07886a10c6e) (w 0x1c017802300c2 0x5fc5b48888805f 0x12e1e687470816 0xbe2c48007005e)) (q (w 0x258c0228a7b00d5 0x1a8401286b71a8e 0x29c023851d0f72 0x960b0815b000e) (w 0x1ac1b08bab02f1 0x29c58e82791062 0x1ec3ec4051824e 0x9e40358bab10ea)))))) (q (q (q (q (q (w 0x28ac029805100de 0x5840938047004a 0x96053800702b6 0x196405e80290155) (w 0xa8c62385910966 0xe4c31f80d7035e 0x1cac3a087ad0e4a 0x4bc389871b0e2a)) (q (w 0x4020802702ba 0x39c3dc86a10006 0x10442b585028003 0x24fc257846312be) (w 0xfc14a8a730c96 0x29c02a86351266 0x2d40cf400386c2 0xedc01f84af052a))) (q (q (w 0x17c2b589330f4a 0x24c07387b90ac6 0x29c43180030106 0x18740d6402784f2) (w 0x9c4e089f70a06 0xc034815d024e 0x9e4035800110c6 0x1c3dc80a7008a)) (q (w 0x601281a3005e 0x3ec01780991191 0x16c0f540018002 0x1e0418a872b0e36) (w 0x2a2421a86670ef6 0x9b401f84b704c2 0x21b430b8bed0f72 0x22e2001cc9b0c6e)))) (q (q (q (w 0x326c43686170136 0x1c01780030c6e 0x23c38c40018002 0xd2c1c680d303e2) (w 0xbc4648877078a 0x199c1d5822c8007 0x1d2c1368a890a3e 0x11d428e872d17ea)) (q (w 0x200c59d86171406 0x18dc1bd8c9b10da 0x163c3508bed0b1a 0x232c00380010006) (w 0x2fd42854001805e 0x3ec43281ce8007 0x18743cc858d0ada 0x2d544c487d306f6))) (q (q (w 0xe243508293130a 0x682012c3cd0e8e 0x9400040279936 0x227a012c007005e) (w 0xa6012802f01f6 0xc5c2d78293039d 0x1ee401180cb1612 0xbc44f838910ca)) (q (w 0xa401280070002 0x29ec16b8b628003 0x1ee401182390526 0xe2407d87970956) (w 0x257c1628b62804b 0x1a8431b80331006 0x8c07387b90f2e 0x12c5b488b88053))))) (q (q (q (q (w 0x200c5f785d6805f 0x18fc14f88bd00da 0x1f643b4806704f6 0x21d40e2858b00ba) (w 0xbc35088891172 0xce07387b90046 0xbdc06e826d0f3d 0x1df44ed815b086a)) (q (w 0x200c2c28bd50b2e 0x18fc286807100da 0x8c02e876904f6 0x162c24480e70f72) (w 0x2da401940458d42 0x2bbc070803a8067 0x17201dc6a106f6 0x185409940478ed2))) (q (q (w 0xb34459855d03ae 0x200c283404b884e 0x11c13d863f00da 0xec45d84210096) (w 0xdec01188891172 0x3dc0788b690d42 0xbe017803301de 0x2322019c0fb06f9)) (q (w 0xcc463802903ce 0x9443b81b5078a 0x22e4455814d01f6 0xafc0aa4025805e) (w 0x74401582350fae 0x294021806d0426 0x67c4ed817302ee 0x200c2c28a03039a)))) (q (q (q (w 0xf140f388af1546 0x21cc45681b5029a 0x3ec07b80f11152 0x102c2c5803b008a) (w 0x5fc3508023004a 0x960038001005e 0x94a006c3890019 0x72c24386f100e2)) (q (w 0x1d243a5874517da 0x81c00680e7007e 0x1e3a006c6a106f6 0x14342c780731006) (w 0x163400680b30c7e 0x5a006c4890d42 0x5e1c48af902b2 0x4ac1878ae9035d))) (q (q (w 0xbbc39089db1312 0x1a841bd86ef0e8a 0x5c07880f70b1e 0x18fc0368002802f) (w 0x12c2c680170166 0x1a8412188c70842 0x3bc00288ab0b1e 0x340058cc900ea)) (q (w 0x942c48cc900ea 0xd2000c001000e 0x3440c2400381b2 0xac43e3809301b2) (w 0x269c02687ff0c6e 0x1fdc3f880b7100e 0x1fec3fc8b690232 0x43fd40078002))))))) (q (q (q (q (q (q (w 0x342c48006801b 0x5e2c4800c800f 0x200400484431ad1 0x96003800d0002) (w 0x60415488a703a1 0x18d425f8225049a 0x17bc67089190836 0x1c000800d087e)) (q (w 0x1fc412f89ca8053 0x1fdc3e982671a0a 0x2da43c181b3030a 0x18dc2c2824d1006) (w 0x1b7c0f280290ffe 0x1a842c5868f0d62 0x2004004803b0ffa 0x4005800d000e))) (q (q (w 0x9407a863a8057 0x283c21d82370092 0x1fdc02081df05ae 0x960038001001a) (w 0x18d410684670bd5 0x74565824d133e 0x1c21f868d029a 0x2da401287f1078a)) (q (w 0x4006802b100e 0x254c06c845e805f 0xc0401840338a6e 0xcc3fb80250082) (w 0x174c208842d049a 0x26b4563863705fe 0x1ffc176859f1066 0x2434787fd005e)))) (q (q (q (w 0x1c005800d1002 0x96000802b100e 0x298c06c88fb03a1 0x10844a9801904e2) (w 0x6629b8c9f0f42 0x133c265801102c5 0xb5c65d8229150e 0x34004868f079a)) (q (w 0x18dc2d3802b000e 0x2c01280290ffe 0x72008c001029a 0x53400887f1078a) (w 0x1ffc31b824d0032 0x94003800d0052 0x401588070d1a 0x600b80010ff2))) (q (q (w 0x4fc03f82a103a1 0x401c8169026a 0x87c09c8108800f 0xd8404a83510d16) (w 0xab4000400d8002 0x1e0df80068023 0x5a409881111215 0xfd406740178002)) (q (w 0x4a00cc53f0276 0xda00ec0010b12 0x9619b824f06b6 0x22a41c48d051171) (w 0xa600e80110d42 0x4358868f04ad 0xa4015c8750016 0x334c1324029803a))))) (q (q (q (q (w 0xedc171845901a2 0x74410e8337004a 0x2545bf8165020a 0x7409c81b1002e) (w 0x22e400083510022 0x134c1324017803a 0xfcc15f82e50cb6 0xf140dc83ad0c6e)) (q (w 0x1f8401c88b9117a 0x3401480010b9a 0x36008801d002e 0x1e00680070001) (w 0x44429883e307a1 0x2540b58151020a 0x40a083510a7e 0x3429f8007001a))) (q (q (w 0x116c00040078002 0x645a483c0801b 0x3600680010d1a 0x32008c3b70079) (w 0x2312006c0010a7e 0x22a40068001073e 0xe9c1134017801a 0x2afc0cf83ad0152)) (q (w 0x4e41e281b7000e 0x66000834d1582 0xb0404e856509a1 0x54400481ab076a) (w 0x340008013000e 0x4e4131830a804b 0xa1412840298002 0xc2415d8aeb183e)))) (q (q (q (w 0x1c00080910052 0xf34005868f0dc6 0x22fc01281b104ca 0x34462801709ee) (w 0x3d418a40298002 0x8dc024863b05ee 0x8ec0ef8041141e 0x54416b80250052)) (q (w 0x1c46288bf0002 0x96006800b002e 0x33ec4cd85ef1971 0xf1409c819907e6) (w 0x134c16c865b0c6e 0x6fc1a68013000e 0x943f083ad0002 0x34462801709ee))) (q (q (w 0xa400c82648053 0x5c27b80250fc2 0x2b0200cc00d118a 0x1c16c899f041a) (w 0x7ca014c001069a 0xbe14b86ad02ea 0x8ec0148265078a 0x1f841a683ad0032)) (q (w 0x13dc462800b004a 0x2e000800d002e 0x2c1c483b5000d 0x108c40c82b6800f) (w 0x151404881671216 0x1c3ec81bd022a 0x22a2003c00d0002 0x2c0068007016e)))))) (q (q (q (q (q (w 0x34009800b0056 0x3400e40018002 0x1b8c40640018002 0xecc47740078002) (w 0x1a3c003400b8002 0x414788c4800f 0x28a006c8d10b12 0x2c001867f080a)) (q (w 0x33d41f68a77031e 0x203411f81b5184a 0x10842be88390242 0x340038001075a) (w 0x1462001c0010522 0xecc4ae800b0312 0x240c000857d0242 0x150c000857d0242))) (q (q (w 0x40a001c00d0006 0xa2c3fc40078002 0x484010400b8002 0x2452006c001068a) (w 0x7c5f6838b080e 0x22e444488bd10ea 0x8c00d80030f42 0x34000812100b2)) (q (w 0x232200bc5890027 0x6c00b8b07004e 0x40018013001a 0x400980590ece) (w 0x1fe409b88748007 0x4741fe400d8002 0x155c65286a50cda 0x1b8c000862d0766)))) (q (q (q (w 0xff2009c0030fc2 0x3294100862d0cda 0x1f8437180130d9e 0x4e00089310006) (w 0xf1c5b9804f01e5 0x5e0d3883b038a 0xc9200cc0010749 0x419f401d8002)) (q (w 0x9e0008342804b 0xca2014c001064d 0x4083402b8002 0xce00081228063) (w 0xbf201ac001071d 0x40f640378002 0xee00082008073 0x15da01ec0010765))) (q (q (w 0x427a403f8002 0x10e00085808083 0x1412022c0010455 0x430940478002) (w 0x12e000862c8093 0x1a8a026c0010e85 0x4588404f8002 0x14e000819080a3)) (q (w 0xf9202ac00104d1 0x4399405b8002 0x186000875680bf 0x2052033c0010ec1) (w 0x441040698002 0x1be000883c80d7 0x70a038c0010319 0x408740738002))))) (q (q (q (q (w 0x1de000837080eb 0x107a00dc0010035 0x4258407b8002 0x166000805880fb) (w 0xd1a03fc0010215 0x41a440818002 0x21e00080cc8107 0xe02044c0010239)) (q (w 0x409b408d8002 0x24600081f4811f 0xd1200fc001003d 0x40f740938002) (w 0x26600082f8812f 0x8204dc0010489 0x41bb40218002 0x27e0008116813b))) (q (q (w 0x53a045c0010115 0x419940a18002 0x29600083728147 0xdb2000c001082d) (w 0xc2d387f7011e 0xd63b18034811f 0xdc033807f03a1 0x1fe05080930042)) (q (w 0x682053c03d0135 0x1fc45488851162 0x29c45b801b115e 0xf42e640a78006) (w 0x2a603f809b0006 0x26c1bf82c300c5 0x1fc049802101de 0x1f82010c0a70152)))) (q (q (q (w 0x8404d80030032 0x15c1ac402180fe 0xb04661865b150e 0xb5c00f85a715f2) (w 0x22bc02bc6370042 0x22aa031c01b0006 0xe2c40188eb17a6 0x84350863717da)) (q (w 0x22bc442851b0046 0x18e031801b0006 0xee428d802300a1 0x2e14106823104fa) (w 0xf7416083db076e 0x8416b801f006e 0x42c287fa80ff 0x2d8c00783b705de))) (q (q (w 0x1a3400482d70812 0x2e5c4ca851b0046 0x8400f80630582 0x138c2b5840e801f) (w 0x31340ea86f10792 0x6c2d3888d1192 0x1ecc5e9409b8042 0x2dcc01c809b18ae)) (q (w 0x1d243968771001e 0x26545cb82c10e8a 0x146c011801f0b4e 0x3e03f802100c6) (w 0xa601d80890051 0x20c020805f05c5 0xa601b80288073 0x5240a1806703a1))))))))) (q (q (q (q (q (q (w 0xe604180370072 0x18741778b730519 0x23ac4368b630eea 0x15c1c583830776) (w 0x22f41ee83db0c6e 0x2c45480231112 0x7c00d80030b4e 0x3e01082d7001e)) (q (w 0x221445781a100ad 0x3c00d80031162 0x23c007c00f000a 0x17c2294005800a) (w 0x5343f880690102 0x14005868d0092 0x1244544005801e 0x2e007800310e6))) (q (q (w 0x260c0e886770295 0x10e400980290d9a 0x1a34007804b007a 0x2f4c01a40138dc6) (w 0x2614140880306ca 0x220c15586a117da 0x21dc31b80150026 0x21d443780230006)) (q (w 0x8400d800f10f6 0x1b7c1d6802e8027 0x22e400b87d90572 0x1dc01380491112) (w 0x2c00280210026 0x3c00187e0800b 0x5ea001c0050a36 0x29402782890292)))) (q (q (q (w 0xc01380770032 0xfbc0b240038072 0x1d402d81d0800b 0x3e04f81d08017) (w 0x4e01980910039 0xcdc10e803d0015 0x24c01b808b05c6 0x306c550805c8017)) (q (w 0xb5c10540158c2e 0x7c0e983db115e 0xcf41068001076e 0x1a3401b80810282) (w 0x87c0e988ae802f 0xcec19e83b7041a 0x1fdc0298093029a 0x2da443988ab002e))) (q (q (w 0x5e00180370d1a 0x28c03d890b0015 0x2741bf8af916aa 0xc45d801f0ff2) (w 0x162c1dd80648033 0x5451589cf172e 0x65400588c50d42 0x6402980930026)) (q (w 0x222445d88b9003e 0x8c00b88751152 0x113a005c003006e 0x14fc09d804b010e) (w 0x159440e40158362 0x5340f2833a802f 0x1a3401b807100f6 0x3a00cc0a10126))))) (q (q (q (q (w 0x21c03e87e3008a 0x1a3400c81410132 0x55a007c0a10126 0x1840158375012e) (w 0x6604f81d10062 0x14466a81db1609 0xb5441a83b5076e 0x2bc0e8401b806e)) (q (w 0x20d41dc801a803b 0x7200dc01f0582 0x6cc046830b01b2 0x12c4d3801b0f8e) (w 0x1ec035803d0ffa 0xc0a6855d0ace 0xc00a87fc803b 0x21c03e891a802b))) (q (q (w 0x1a8407186bc8043 0xb5c13a8d18804f 0x9c00d87c70616 0x2d1c5e984750042) (w 0x162c00e859b002a 0x16141608009029a 0xb8a004c00f003e 0x12c19d81d1004a)) (q (w 0x24c3468037029a 0x56029800f8142 0xc00580230012 0x28402280188013) (w 0x1fec04c80010102 0x1f8c0e840198d1a 0x6f4042807d00f2 0x1f6c0a08081010e)))) (q (q (q (w 0xedc00c83db05aa 0x7c34687fb0002 0x1bc02181d08003 0x76c58280de8033) (w 0x6e01b82750596 0x7600f805115f1 0x138c06d8b2d0a01 0x1b40ea89db02b6)) (q (w 0x339a010c2350462 0x7c160801d0772 0xf6c0088020803b 0x2e5c3a4874505ae) (w 0x53400d801d0d42 0x22344638023006e 0x7c00782c116e6 0xc00580090002))) (q (q (w 0x20401687f08003 0x443b80150fe2 0x242c00240018006 0xd4401e806f013e) (w 0x27c2c34005810e 0x1a84682837f012a 0x21c0d880050b9a 0x163fc835109ee)) (q (w 0x1a842b382810741 0x1ac03d40098b0a 0x1416080170012 0x22fc45d88890ff2) (w 0x1600188b9003e 0x64171819505a5 0x26049808b0086 0x14c0048b4b0b99)))))) (q (q (q (q (w 0x21d445d88b9000a 0xc00584f70002 0x161a581fe8003 0x12005c0490001) (w 0x22e41e6800d00a6 0x24001800b0002 0x2c00688b900a6 0x60018001079a)) (q (w 0x25c0ca82e30081 0xce2002c03f008e 0x14022821b0796 0x41a980370d0e) (w 0x217c02987f8800b 0x2c45c80050d1e 0xcd2000c0030002 0x1602a80930436))) (q (q (w 0x2342004c5890001 0x414e88cf00e6 0x12005c0030012 0xdc04980130e32) (w 0x13944de40058012 0x1340f08ba90cd6 0x1b0c0ad400d8de2 0x163c006812909ce)) (q (w 0xe54095888d0b3e 0xb043a287490a36 0x232c46386a10b9e 0x2443b801f172e) (w 0x10da006c0030002 0x4a42738c5f01da 0x1c196400f8256 0x34236800f0de2)))) (q (q (w 0xb0409587490efe 0x173c00f8b97000a 0x223428d8395118e 0x2c35084f71196) (w 0xc000800910ee 0x240008c3300b2 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h14 h15 h28 h44 h47 h52 h56 h58 h59 h63 h64 h78 h79 h91 h100 h112 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2652720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3934,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,(R u37 (R u1 Z1666 1) 37),(R Z2695 u120 120)⟩,⟨⟨(R u100 Z176 100),Z4076,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1085 21),(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z481 u14 14),(R u121 Z1271 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3359⟩,⟨(R u78 Z706 78),Z1501,(R Z2376 u112 112),Z3651⟩⟩,⟨⟨⟨Z35,Z3997,Z35,Z35⟩,Z972,(R u100 Z1752 100),(R u56 Z2769 56)⟩,⟨⟨(R u78 Z288 78),Z4097,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1142 21),(R u101 Z1934 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u78 Z504 78),(R Z1336 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3469⟩,⟨(R (R u79 Z776 79) u111 111),(R u78 Z1536 78),Z2511,Z3747⟩⟩,⟨⟨⟨Z87,Z4020,Z87,Z87⟩,Z1026,(R u100 Z1800 100),(R u63 Z2823 63)⟩,⟨⟨(R Z379 u136 136),Z4128,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1187,(R u101 Z1996 101),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u91 Z548 91),(R u91 Z1393 91),Z2259,Z3517⟩,⟨(R u78 Z817 78),(R u79 Z1582 79),(R Z2591 u122 122),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4041 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1866 100),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z437 65),Z4151,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,(R u57 Z2070 57),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1439,Z2332,Z3602⟩,⟨Z899,Z1640,Z2639,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3981,(R u1 Z11 1),(R u1 Z11 1)⟩,Z933,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u100 Z180 100),Z4083,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1107 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z3039 121)⟩,⟨Z489,Z1293,Z2150,Z3412⟩,⟨(R u78 Z720 78),Z1513,(R u63 (R u47 Z2388 47) 63),Z3666⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4001,(R u1 Z41 1),(R u1 Z41 1)⟩,Z989,Z1758,Z2796⟩,⟨⟨(R u79 Z331 79),Z4114,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1156 85),(R u101 Z1939 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z516,(R Z1340 u122 122),Z2211,Z3488⟩,⟨Z796,(R u78 Z1540 78),Z2547,Z3755⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4025 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1036,Z1817,(R (R Z2854 u120 120) u127 127)⟩,⟨⟨Z401,(R Z4134 u112 112),Z401,Z401⟩,(R u56 Z1192 56),Z2011,Z3204⟩,⟨(R u91 (R u79 Z555 79) 91),(R u91 Z1424 91),(R u100 Z2269 100),Z3524⟩,⟨(R u21 (R u1 Z842 1) 21),(R u91 (R u79 Z1591 79) 91),Z2606,Z3898⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,(R u85 Z1064 85),(R u100 Z1870 100),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1222,Z2086,Z3319⟩,⟨Z614,(R u21 Z1456 21),Z2343,Z3608⟩,⟨Z904,Z1646,Z2645,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,Z943,Z1712,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u100 Z185 100),Z4087,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1112 85),(R u37 Z1908 37),Z3096⟩,⟨(R u78 Z496 78),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2164 u122 122),Z3420⟩,⟨(R u79 Z761 79),(R Z1524 u14 14),(R u47 (R Z2404 u15 15) 47),Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1785,(R Z2802 u120 120)⟩,⟨⟨(R u79 Z335 79),Z4118,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1166 85),(R u37 Z1959 37),Z3158⟩,⟨(R u79 Z539 79),(R u91 Z1381 91),Z2220,Z3495⟩,⟨(R u79 (R u78 Z804 78) 79),Z1544,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3769⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1040,(R u100 Z1853 100),(R u56 Z2869 56)⟩,⟨⟨Z405,(R Z4139 u112 112),Z405,Z405⟩,Z1196,Z2026,(R Z3209 u122 122)⟩,⟨Z565,(R u91 Z1428 91),(R u47 (R u37 Z2290 37) 47),Z3548⟩,⟨(R u85 (R u65 Z868 65) 85),Z1609,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3903⟩⟩,⟨⟨⟨Z155,Z4066,Z155,Z155⟩,(R u85 Z1069 85),(R u37 Z1879 37),(R u121 Z2937 121)⟩,⟨Z462,(R Z1232 u120 120),(R u121 Z2102 121),Z3325⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1475 85),(R Z2354 u14 14),Z3635⟩,⟨Z921,Z1652,Z2677,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3991,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z962 u27 27),(R Z1735 u36 36),(R u56 Z2765 56)⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4091,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u21 Z1131 21),(R u37 Z1914 37),(R Z3101 u122 122)⟩,⟨Z500,Z1319,(R Z2169 u122 122),Z3428⟩,⟨(R (R u79 Z772 79) u111 111),(R u78 Z1529 78),Z2450,Z3701⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4013,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1016,(R u100 Z1796 100),(R u56 Z2812 56)⟩,⟨⟨Z373,(R Z4124 u112 112),Z373,Z373⟩,(R u85 Z1170 85),(R u37 Z1970 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u91 Z1389 91),Z2252,Z3501⟩,⟨(R u79 Z809 79),(R u63 Z1557 63),Z2583,Z3814⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1048 21),(R u100 Z1861 100),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u1 Z415 1),Z4145,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u56 Z1201 56),(R u100 Z2050 100),(R u63 (R u47 Z3231 47) 63)⟩,⟨Z576,Z1432,(R u101 Z2322 101),Z3559⟩,⟨Z894,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2620 u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨Z172,Z4071,Z172,Z172⟩,(R u21 Z1078 21),(R u101 Z1890 101),(R u121 Z2941 121)⟩,⟨Z474,(R u57 Z1254 57),Z2126,Z3351⟩,⟨(R u79 Z656 79),(R u85 Z1490 85),Z2372,Z3642⟩,⟨Z925,Z1656,(R u100 Z2687 100),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3935,(R u1 Z5 1),(R u1 Z5 1)⟩,Z930,(R u37 (R u1 Z1672 1) 37),Z2700⟩,⟨⟨(R u100 Z177 100),Z4077,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1103 85),(R u101 Z1896 101),(R u121 Z3027 121)⟩,⟨(R Z484 u14 14),(R u121 (R u91 Z1274 91) 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3373⟩,⟨(R u78 Z717 78),Z1504,(R u47 Z2383 47),Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z980 91),(R u100 Z1753 100),Z2770⟩,⟨⟨(R Z296 u69 69),Z4098,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1143 21),(R u101 Z1936 101),(R u57 Z3111 57)⟩,⟨Z505,(R Z1337 u122 122),Z2198,Z3470⟩,⟨Z777,Z1537,(R u121 Z2516 121),Z3749⟩⟩,⟨⟨⟨Z88,Z4021,Z88,Z88⟩,Z1027,(R u100 Z1801 100),(R u63 Z2824 63)⟩,⟨⟨Z382,Z4130,Z382,Z382⟩,Z1188,(R u101 Z1997 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u91 Z1421 91),(R u100 Z2263 100),Z3519⟩,⟨Z820,(R u91 Z1584 91),(R Z2592 u122 122),Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),(R u100 Z1867 100),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,(R u57 Z2074 57),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩,⟨Z605,Z1446,Z2335,Z3603⟩,⟨Z900,Z1641,Z2641,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z934,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z181,Z4084,Z181,Z181⟩,(R u85 Z1108 85),Z1905,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u78 Z491 78),Z1294,Z2152,Z3415⟩,⟨(R u78 Z721 78),Z1515,(R u63 (R u47 Z2390 47) 63),Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,Z1763,Z2797⟩,⟨⟨Z332,(R Z4115 u112 112),Z332,Z332⟩,(R u85 Z1157 85),(R u101 Z1941 101),(R u121 Z3137 121)⟩,⟨Z521,(R u91 Z1369 91),(R Z2217 u111 111),Z3489⟩,⟨Z797,Z1541,Z2548,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4026,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1037,(R u100 Z1846 100),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z402,(R Z4135 u112 112),Z402,Z402⟩,Z1193,(R u56 Z2019 56),(R Z3205 u122 122)⟩,⟨(R u79 Z556 79),(R u91 Z1425 91),(R u47 (R u37 Z2278 37) 47),Z3525⟩,⟨(R u21 (R u1 Z847 1) 21),(R u91 (R u79 Z1596 79) 91),Z2607,Z3899⟩⟩,⟨⟨⟨Z146,Z4047,Z146,Z146⟩,(R u85 Z1065 85),(R u37 Z1873 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1225,(R u121 Z2093 121),Z3321⟩,⟨Z615,(R u21 Z1458 21),Z2346,Z3610⟩,⟨Z906,Z1647,Z2646,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R u65 Z23 65),(R u65 Z23 65)⟩,Z946,Z1729,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u100 Z186 100),Z4088,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1128,(R u37 Z1910 37),Z3097⟩,⟨(R u78 Z497 78),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2166 u122 122),Z3424⟩,⟨(R u79 Z762 79),(R Z1525 u14 14),(R u47 Z2437 47),Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1786 u36 36),(R Z2803 u120 120)⟩,⟨⟨(R u79 Z344 79),Z4119,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1167 85),(R u47 (R u37 Z1960 37) 47),Z3166⟩,⟨(R u91 Z541 91),(R u91 Z1384 91),(R Z2221 u111 111),Z3496⟩,⟨(R u79 (R u78 Z805 78) 79),(R u78 Z1545 78),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1041,(R u100 Z1855 100),(R u56 Z2875 56)⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,(R u56 Z1197 56),(R u56 Z2031 56),(R Z3210 u122 122)⟩,⟨Z566,(R u91 Z1429 91),(R u101 Z2307 101),Z3550⟩,⟨(R u85 (R u65 Z873 65) 85),Z1614,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3904⟩⟩,⟨⟨⟨Z158,Z4068,Z158,Z158⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1882 37),(R u121 Z2938 121)⟩,⟨Z463,Z1235,(R u121 Z2106 121),Z3326⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1482 85),Z2361,Z3637⟩,⟨Z922,Z1653,(R u100 Z2681 100),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z967 91),(R u100 Z1749 100),(R u56 Z2766 56)⟩,⟨⟨(R u78 Z284 78),Z4092,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1132 21),(R Z1931 u166 166),(R Z3102 u122 122)⟩,⟨Z501,Z1325,Z2170,Z3430⟩,⟨(R (R u79 Z773 79) u111 111),Z1530,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3703⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4014,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1017,(R u100 Z1797 100),(R u56 Z2813 56)⟩,⟨⟨(R Z375 u136 136),Z4125,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1171 85),(R u47 (R u37 Z1972 37) 47),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z545 79),(R u91 Z1390 91),Z2253,Z3503⟩,⟨(R u79 Z811 79),(R u63 Z1562 63),Z2586,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1050 21),(R u100 Z1862 100),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u56 Z1202 56),(R (R Z2061 u112 112) u120 120),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1434,(R Z2325 u111 111),Z3560⟩,⟨Z896,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2627,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z173,Z4072,Z173,Z173⟩,(R u21 Z1080 21),(R u101 Z1891 101),(R u121 Z2942 121)⟩,⟨Z475,(R Z1256 u27 27),Z2135,Z3352⟩,⟨(R u78 Z698 78),(R u85 Z1493 85),(R u78 Z2373 78),Z3644⟩,⟨Z926,Z1657,Z2688,(R Z3931 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3937,(R u1 Z7 1),(R u1 Z7 1)⟩,Z931,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z178,Z4081,Z178,Z178⟩,(R u85 Z1105 85),(R u101 Z1898 101),(R u121 Z3028 121)⟩,⟨(R u78 Z486 78),(R u121 (R u91 Z1277 91) 121),Z2145,Z3382⟩,⟨(R u78 Z718 78),Z1507,(R u63 (R u47 Z2385 47) 63),Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3999 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z982 91),(R u100 Z1754 100),Z2771⟩,⟨⟨Z300,Z4099,Z300,Z300⟩,(R u21 Z1144 21),(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨Z509,(R Z1338 u122 122),Z2200,Z3471⟩,⟨Z794,(R u78 Z1538 78),Z2537,Z3752⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4023,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1032,Z1809,Z2851⟩,⟨⟨Z385,Z4131,Z385,Z385⟩,(R u56 Z1189 56),(R u101 Z2000 101),Z3186⟩,⟨(R u79 Z551 79),(R u91 Z1422 91),(R u100 Z2264 100),Z3521⟩,⟨Z830,(R u91 (R u79 Z1585 79) 91),(R Z2593 u122 122),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1061 85),(R u100 Z1868 100),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,(R u57 Z2076 57),Z3317⟩,⟨Z612,(R u21 Z1449 21),Z2340,Z3604⟩,⟨Z901,Z1642,Z2642,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u100 Z182 100),(R Z4085 u112 112),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1109 85),(R u37 Z1906 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u78 Z492 78),Z1296,Z2156,Z3417⟩,⟨(R u78 Z722 78),Z1518,(R u63 (R u47 Z2394 47) 63),Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4003,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,Z1765,Z2798⟩,⟨⟨Z333,Z4116,Z333,Z333⟩,(R u85 Z1158 85),Z1957,(R u121 Z3138 121)⟩,⟨(R (R Z533 u15 15) u27 27),(R u91 Z1372 91),(R Z2218 u111 111),Z3491⟩,⟨(R (R Z799 u14 14) u15 15),(R u78 Z1542 78),Z2551,Z3757⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4027,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,(R u100 Z1848 100),(R u56 Z2862 56)⟩,⟨⟨Z403,(R Z4136 u112 112),Z403,Z403⟩,Z1194,(R u56 Z2021 56),(R Z3206 u122 122)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u91 Z1426 91),(R u37 Z2284 37),Z3545⟩,⟨(R u21 (R u1 Z849 1) 21),Z1606,Z2610,Z3900⟩⟩,⟨⟨⟨Z149,Z4048,Z149,Z149⟩,(R u85 Z1066 85),(R u37 Z1874 37),(R u121 Z2935 121)⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,(R Z1230 u120 120),(R u121 Z2096 121),Z3322⟩,⟨Z616,(R u21 Z1462 21),(R Z2351 u14 14),Z3613⟩,⟨Z908,Z1650,Z2675,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z957 u27 27),Z1732,Z2753⟩,⟨⟨(R u100 Z187 100),Z4089,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1129,(R u37 Z1911 37),(R Z3099 u122 122)⟩,⟨(R u78 Z498 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2167 u122 122),Z3425⟩,⟨(R u79 Z764 79),(R Z1526 u14 14),(R u47 Z2439 47),Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1787 u36 36),Z2806⟩,⟨⟨(R Z349 u69 69),Z4121,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),(R u37 Z1961 37),Z3168⟩,⟨Z542,(R u91 Z1387 91),(R Z2222 u111 111),Z3498⟩,⟨(R u79 (R u78 Z806 78) 79),(R u78 Z1546 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3774⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4032,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1044 21),(R u100 Z1858 100),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1199,(R Z2033 u36 36),(R u63 (R u47 Z3225 47) 63)⟩,⟨Z567,(R u91 Z1430 91),(R u101 Z2311 101),Z3553⟩,⟨(R u85 (R u65 Z875 65) 85),Z1620,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3905⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4069,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1076,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121)⟩,⟨Z469,(R u57 Z1242 57),Z2112,Z3327⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1487 85),(R u78 Z2362 78),Z3639⟩,⟨Z923,Z1654,Z2682,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z970 91),(R u100 Z1750 100),(R u56 Z2767 56)⟩,⟨⟨Z285,Z4093,Z285,Z285⟩,(R u21 Z1133 21),(R u101 Z1932 101),(R Z3104 u122 122)⟩,⟨(R u78 Z502 78),Z1328,(R u47 Z2181 47),Z3446⟩,⟨(R (R u79 Z774 79) u111 111),(R u78 Z1532 78),Z2488,Z3742⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4017,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1022,(R u100 Z1798 100),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨(R Z376 u136 136),Z4126,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1180,(R u101 Z1985 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z546 91),(R u91 Z1391 91),(R u100 Z2257 100),Z3505⟩,⟨(R u78 Z814 78),(R (R Z1574 u15 15) u27 27),(R Z2588 u122 122),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1052 21),(R u100 Z1864 100),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u1 Z421 1),Z4148,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1203,Z2064,Z3303⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1437,Z2329,Z3561⟩,⟨Z897,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2630,Z3910⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4073,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1081 21),(R u101 Z1892 101),(R u121 Z2943 121)⟩,⟨Z479,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3353⟩,⟨(R u78 Z700 78),Z1496,(R u78 Z2374 78),Z3645⟩,⟨Z927,Z1658,(R u100 Z2689 100),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3938,(R u1 Z9 1),(R u1 Z9 1)⟩,Z932,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z179,Z4082,Z179,Z179⟩,(R u85 Z1106 85),(R u101 Z1901 101),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z488,Z1288,Z2147,Z3384⟩,⟨(R u78 Z719 78),Z1511,(R u47 Z2387 47),Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4000 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,Z985,Z1755,Z2778⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4100,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R Z1154 u151 151),(R u101 Z1938 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z512,(R Z1339 u122 122),Z2205,Z3475⟩,⟨Z795,Z1539,Z2541,Z3753⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4024,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1033,Z1811,(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z400,(R Z4133 u112 112),Z400,Z400⟩,(R u56 Z1191 56),(R Z2009 u111 111),Z3198⟩,⟨(R u91 Z554 91),(R u91 Z1423 91),Z2265,Z3522⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1587 79),Z2594,Z3895⟩⟩,⟨⟨⟨Z139,Z4044,Z139,Z139⟩,(R u85 Z1062 85),(R u100 Z1869 100),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z446 65),Z4157,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1220,(R u57 Z2080 57),Z3318⟩,⟨Z613,(R u21 Z1452 21),Z2341,Z3606⟩,⟨Z903,Z1643,Z2644,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,Z942,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u100 Z183 100),(R Z4086 u112 112),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1111 85),(R u37 Z1907 37),Z3052⟩,⟨Z495,Z1305,Z2161,Z3418⟩,⟨(R u78 Z723 78),(R Z1521 u14 14),(R u63 (R u47 Z2399 47) 63),Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,Z1782,Z2799⟩,⟨⟨(R u79 Z334 79),Z4117,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1159 85),Z1958,(R Z3155 u127 127)⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 Z1375 91),(R Z2219 u111 111),Z3493⟩,⟨(R (R Z801 u14 14) u15 15),(R u78 Z1543 78),Z2560,Z3765⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,(R u100 Z1849 100),(R u56 Z2863 56)⟩,⟨⟨Z404,(R Z4138 u112 112),Z404,Z404⟩,(R u56 Z1195 56),(R u56 Z2025 56),(R Z3207 u122 122)⟩,⟨(R u91 Z558 91),(R u91 Z1427 91),(R u47 (R u37 Z2287 37) 47),Z3546⟩,⟨(R u85 (R u65 Z862 65) 85),Z1608,Z2613,Z3901⟩⟩,⟨⟨⟨Z152,Z4065,Z152,Z152⟩,(R u85 Z1068 85),(R u37 Z1875 37),(R u121 Z2936 121)⟩,⟨Z459,(R Z1231 u120 120),(R u121 Z2100 121),Z3323⟩,⟨Z617,(R Z1470 u157 157),(R Z2353 u14 14),Z3632⟩,⟨Z920,Z1651,(R u100 Z2676 100),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z958 u27 27),(R Z1734 u36 36),(R u56 Z2764 56)⟩,⟨⟨Z247,Z4090,Z247,Z247⟩,(R u21 Z1130 21),(R u37 Z1913 37),(R Z3100 u122 122)⟩,⟨Z499,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2168 u122 122),Z3427⟩,⟨(R u79 Z771 79),Z1527,(R u47 Z2444 47),Z3697⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4012,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1788 u36 36),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z353,Z4122,Z353,Z353⟩,(R u85 Z1169 85),(R u47 (R u37 Z1969 37) 47),Z3178⟩,⟨(R u79 Z543 79),(R u91 Z1388 91),(R u100 Z2251 100),Z3500⟩,⟨(R u79 Z808 79),Z1553,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1046 21),(R u100 Z1859 100),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u1 Z414 1),Z4143,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u56 Z1200 56),(R u100 Z2044 100),(R u63 (R u47 Z3227 47) 63)⟩,⟨Z570,Z1431,(R u101 Z2320 101),Z3557⟩,⟨Z883,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3907⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4070 u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1077 21),(R u101 Z1889 101),(R u121 Z2940 121)⟩,⟨Z473,(R u57 Z1245 57),Z2117,Z3328⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1488 85),(R u78 Z2365 78),Z3641⟩,⟨Z924,Z1655,(R u100 Z2683 100),Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3996,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z971 91),(R u100 Z1751 100),(R u56 Z2768 56)⟩,⟨⟨(R u78 Z287 78),Z4094,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1140 21),(R u101 Z1933 101),Z3105⟩,⟨(R u78 Z503 78),Z1331,(R u47 Z2188 47),Z3449⟩,⟨(R (R u79 Z775 79) u111 111),Z1533,(R u57 Z2490 57),Z3746⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4019,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1024,(R u100 Z1799 100),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R Z378 u136 136),Z4127,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1182,(R u101 Z1987 101),(R (R Z3182 u64 64) u190 190)⟩,⟨Z547,(R u91 Z1392 91),(R u100 Z2258 100),Z3506⟩,⟨(R u78 Z815 78),(R u91 Z1580 91),(R Z2589 u122 122),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1057 21),(R u100 Z1865 100),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,(R u57 Z2067 57),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1438,Z2330,Z3598⟩,⟨Z898,Z1639,Z2636,Z3911⟩⟩,⟨⟨⟨Z175,Z4074,Z175,Z175⟩,(R u21 Z1083 21),(R u101 Z1894 101),(R u121 Z2944 121)⟩,⟨(R Z480 u14 14),(R u121 Z1268 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3357⟩,⟨(R u78 Z704 78),Z1500,(R u78 Z2375 78),Z3649⟩,⟨Z928,Z1659,(R u100 Z2693 100),Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
