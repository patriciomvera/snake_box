import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2742598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (lf 1333088032240467976) (lf 98531217821735768159698950) (lf 62129722662957)) (node (node (lf 92919001391241) (lf 10939990040) (lf 92919001391241) (lf 92919001391241)) (lf 16040583343) (lf 13893165199) (lf 2056371)) (node (node (lf 153933305774088) (lf 15033720928) (lf 153933305774088) (lf 153933305774088)) (lf 1499191) (lf 14832853147) (lf 141303956119745)) (node (node (lf 303139) (lf 15033172035) (lf 303139) (lf 303139)) (lf 35738356244535) (lf 6913040483) (lf 3178801))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (lf 876591) (lf 180325276237832) (lf 130307497500845)) (node (node (lf 25840603766799) (lf 10469228572) (lf 25840603766799) (lf 25840603766799)) (lf 91880723694654925561987088) (lf 132506252353743) (lf 2056411)) (node (node (lf 50029859676187) (lf 11274838056) (lf 50029859676187) (lf 50029859676187)) (lf 94905178124558541550665754) (lf 14832853149) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 14362173526) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 864796144299327662) (lf 1062977070778040484) (lf 3178813))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (lf 7315234853) (lf 5436448837) (lf 16040911023)) (node (node (lf 7674638256168252850316) (lf 16644276252) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751733905) (lf 14698602707) (lf 1139548160517701820)) (node (node (lf 10478164998020038606860) (lf 123157382692916) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 35738221977645) (lf 53332690001999) (lf 3424537)) (node (node (lf 1368103) (lf 16644866148) (lf 1368103) (lf 1368103)) (lf 869299194305052832) (lf 131407143297191) (lf 3408201))) (node (node (node (lf 1677795335) (lf 92368640737296) (lf 1677795335) (lf 1677795335)) (lf 3288719375) (lf 15906480269) (lf 132507192074417)) (node (node (lf 29139004465157) (lf 2031646) (lf 29139004465157) (lf 29139004465157)) (lf 12550856883) (lf 122609976533143) (lf 17249050849)) (node (node (lf 1288081174635470862) (lf 131953610063926) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 139100906021021) (lf 53332690051153) (lf 3227943)) (node (lf 100616656707719) (lf 6778626117) (lf 1117024664621465828) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (lf 128104984289447) (lf 127008023044231) (lf 68726792429613)) (node (node (lf 42333143965709) (lf 105563317338136) (lf 42333143965709) (lf 42333143965709)) (lf 35737416622121) (lf 1712209) (lf 137454121795762)) (node (node (lf 18790686728) (lf 15436374118) (lf 18790686728) (lf 18790686728)) (lf 170428463505446) (lf 1810525) (lf 3187075)) (node (node (lf 1351843) (lf 15435874371) (lf 1351843) (lf 1351843)) (lf 35738356146207) (lf 1876069) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 745551) (lf 1957999)) (node (node (lf 96216999387271) (lf 98966515908636) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783081) (lf 123709085556881) (lf 68726792364093)) (node (node (lf 10404369013426366930962) (lf 125355600674856) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819325083) (lf 15101304989) (lf 3326221)) (node (node (lf 99517413531813) (lf 138552827412566) (lf 99517413531813) (lf 99517413531813)) (lf 1441187619047702576) (lf 1892455) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 7315497029) (lf 62129856946257)) (node (node (lf 1812111379) (lf 11274616862) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320616) (lf 1802450) (lf 17249034431)) (node (node (lf 121508719763613) (lf 15772057652) (lf 121508719763613) (lf 121508719763613)) (lf 68723839311917) (lf 52232641437727) (lf 3244315)) (node (node (lf 30239321546759) (lf 131956831289446) (lf 30239321546759) (lf 30239321546759)) (lf 1153027620231053472) (lf 1071984270166769830) (lf 3539273))) (node (node (node (lf 2751537157) (lf 13087408144) (lf 2751537157) (lf 2751537157)) (lf 7449468967) (lf 6376005711) (lf 9445818464107209818288)) (node (node (lf 118207768879251) (lf 12080021539) (lf 118207768879251) (lf 118207768879251)) (lf 29140480991253) (lf 122060220711062) (lf 17249018049)) (node (node (lf 106113677893777) (lf 13087801408) (lf 106113677893777) (lf 106113677893777)) (lf 106115557073053) (lf 1585320401457348688) (lf 3408169)) (node (lf 127005875364007) (lf 13758931077) (lf 1925227) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (lf 128104447385737) (lf 5436399685) (lf 139104396091621)) (node (node (lf 112709673787525) (lf 123155503644696) (lf 112709673787525) (lf 112709673787525)) (lf 35737416605737) (lf 6510223437) (lf 2040040)) (node (node (lf 87971199107208) (lf 16107462768) (lf 87971199107208) (lf 87971199107208)) (lf 104465887019158) (lf 68725987057741) (lf 3260675)) (node (node (lf 1351717) (lf 16107724912) (lf 1351717) (lf 1351717)) (lf 11732412989545260630046) (lf 1603336999258325028) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3441009) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 1794253) (lf 13503516619794991923246)) (node (node (lf 113261375774854) (lf 13087506460) (lf 113261375774854) (lf 113261375774854)) (lf 132504104607919) (lf 1008921229322190992) (lf 14020088513050138345532)) (node (node (lf 119859250946194) (lf 131952670539816) (lf 119859250946194) (lf 119859250946194)) (lf 9224227824150620029082) (lf 16980353229) (lf 3522833)) (node (node (lf 125906229469349) (lf 15772418144) (lf 125906229469349) (lf 125906229469349)) (lf 175926223011888) (lf 1612349146651181094) (lf 3506497))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 14027432133) (lf 1657386792662171728)) (node (node (lf 14161207443) (lf 548894) (lf 14161207443) (lf 14161207443)) (lf 3691421747) (lf 1761367) (lf 16040845503)) (node (node (lf 990895282853224602) (lf 105565330604086) (lf 990895282853224602) (lf 990895282853224602)) (lf 68723570810909) (lf 15101321435) (lf 3522845)) (node (node (lf 56628540203047) (lf 16108052592) (lf 56628540203047) (lf 56628540203047)) (lf 581699) (lf 128108608659625) (lf 3260747))) (node (node (node (lf 2751668233) (lf 126453501706256) (lf 2751668233) (lf 2751668233)) (lf 11879702695) (lf 5302181903) (lf 1007699)) (node (node (lf 118209782145171) (lf 12885426211) (lf 118209782145171) (lf 118209782145171)) (lf 1387137825643986964) (lf 8255152219) (lf 141304224751857)) (node (node (lf 123705863905425) (lf 126456722931776) (lf 123705863905425) (lf 123705863905425)) (lf 139100905971885) (lf 141302345474257) (lf 3522857)) (node (lf 8486322021408760414342) (lf 1630279) (lf 1007723) (lf 3342685)))) (node (node (node (node (lf 873787397950718084) (lf 3457383) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044928033423917192) (lf 180325276237892) (lf 139104396091565)) (node (node (lf 95118293049477) (lf 15771828248) (lf 95118293049477) (lf 95118293049477)) (lf 35737416572945) (lf 7584096337) (lf 8389615675)) (node (node (lf 10738671752) (lf 16912769148) (lf 10738671752) (lf 10738671752)) (lf 1531963) (lf 12839366271999406604316) (lf 3416479)) (node (node (lf 55528894308389) (lf 16913031292) (lf 55528894308389) (lf 55528894308389)) (lf 12953575607) (lf 130307766132901) (lf 3473719))) (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 1794243) (lf 16175194319)) (node (node (lf 10035389090457605734408) (lf 126454307012636) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 132503030833321) (lf 5839151123) (lf 139104127525053)) (node (node (lf 51129237020685) (lf 105565196386356) (lf 51129237020685) (lf 51129237020685)) (lf 68723839311931) (lf 9298167940976811278492) (lf 3227925)) (node (node (lf 125906229436549) (lf 126459138850916) (lf 125906229436549) (lf 125906229436549)) (lf 141300197744801) (lf 128108608643271) (lf 3227973))) (node (node (node (lf 13356032135) (lf 83572547584016) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 14832738501) (lf 1657386792661942320)) (node (node (lf 29139004465171) (lf 15301640222) (lf 29139004465171) (lf 29139004465171)) (lf 3691405331) (lf 188022327492678) (lf 140753462083774)) (node (node (lf 52231030431759) (lf 123157516910646) (lf 52231030431759) (lf 52231030431759)) (lf 106115557187741) (lf 14967070935) (lf 3178789)) (node (node (lf 88859811120685952352403462) (lf 16913358972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630403) (lf 136905372803301) (lf 3457357))) (node (node (node (lf 92919001325703) (lf 138548129792016) (lf 92919001325703) (lf 92919001325703)) (lf 12819226791) (lf 16040730831) (lf 679987)) (node (node (lf 963870386017198226) (lf 1597603) (lf 963870386017198226) (lf 963870386017198226)) (lf 12617949362) (lf 104576584825608357357961242) (lf 141304224686273)) (node (node (lf 1008894837687255184) (lf 16644571200) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 9298023808194401697964) (lf 1153045214564941984) (lf 3260715)) (node (lf 22542605918217) (lf 5839052807) (lf 2056427) (lf 3408225))))) (node (node (node (node (node (lf 155655) (lf 3539297) (lf 155655) (lf 155655)) (lf 1333091880732508168) (lf 127008023109831) (lf 68727060930637)) (node (node (lf 684626317392527492) (lf 92369177608216) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040452239) (lf 16040845519) (lf 1859795)) (node (node (lf 153933305774088) (lf 15301640227) (lf 153933305774088) (lf 153933305774088)) (lf 1396149973036711974) (lf 14967070931) (lf 141303419248833)) (node (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (lf 35738356244511) (lf 106993846205060452603936802) (lf 3211569))) (node (node (node (lf 2483134469) (lf 3342701) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318609442) (lf 180325276221448) (lf 8855504637150434525356)) (node (node (lf 43432789811215) (lf 10469269532) (lf 43432789811215) (lf 43432789811215)) (lf 91882494649641645491191848) (lf 123709085573265) (lf 2056379)) (node (node (lf 50029859659795) (lf 13087604776) (lf 50029859659795) (lf 50029859659795)) (lf 12819341499) (lf 139103053766813) (lf 3490055)) (node (node (lf 88255274378863047984037892) (lf 15772336214) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1581121) (lf 1044961022799544484) (lf 3211583))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 6241787981) (lf 16040714415)) (node (node (lf 7674638256168252850312) (lf 138548935098396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607913) (lf 14430134419) (lf 1153060608667254972)) (node (node (lf 10478164998020038557708) (lf 125356405981236) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 35738221977629) (lf 53332690001951) (lf 3473689)) (node (node (lf 30239724216359) (lf 138553766936676) (lf 30239724216359) (lf 30239724216359)) (lf 1153027620231151792) (lf 1071984270166999238) (lf 3424585))) (node (node (node (lf 2751537159) (lf 98965710602256) (lf 2751537159) (lf 2751537159)) (lf 7449485359) (lf 8707854109071898083468) (lf 9445818464107210014928)) (node (node (lf 10182728842672787832836) (lf 16912449566) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282388627) (lf 122060220809414) (lf 17249050817)) (node (node (lf 88521223381137) (lf 16644489270) (lf 88521223381137) (lf 88521223381137)) (lf 106115557138605) (lf 1585320401457348688) (lf 3309863)) (node (lf 127005875314855) (lf 6778560517) (lf 1080992019110461608) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (lf 128104447402121) (lf 963883583311200390) (lf 110016382146554406048989228)) (node (node (lf 9887797121270329483268) (lf 10201096216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695688745) (lf 6510223439) (lf 17181909224)) (node (node (lf 153933305774088) (lf 1925155) (lf 153933305774088) (lf 153933305774088)) (lf 1396149973036711974) (lf 68725987057755) (lf 3195139)) (node (node (lf 1368227) (lf 15436636262) (lf 1368227) (lf 1368227)) (lf 34638576148511) (lf 59930162274341) (lf 3424565))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 12175328519692063703106) (lf 62129856897103)) (node (node (lf 113809185431687) (lf 100066027552796) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 132505178579089) (lf 1711436586065690716)) (node (node (lf 10404369013426501148690) (lf 126455112319016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16845889723) (lf 139103322218701) (lf 3211535)) (node (node (lf 95119098552453) (lf 125359358771296) (lf 95119098552453) (lf 95119098552453)) (lf 175926223028284) (lf 61029808365607) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 7315628109) (lf 62129856946225)) (node (node (lf 10109185075051814354963) (lf 12080021534) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 8855234388183685070992) (lf 1720516) (lf 17248936159)) (node (node (lf 121508719730829) (lf 131953475846196) (lf 121508719730829) (lf 121508719730829)) (lf 68723839311901) (lf 12913153249393756454942) (lf 3293467)) (node (node (lf 56628540153895) (lf 16644882534) (lf 56628540153895) (lf 56628540153895)) (lf 1153027620096835744) (lf 1071983720075411622) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 117657408552976) (lf 22541666230281) (lf 22541666230281)) (lf 4228243471) (lf 7449747535) (lf 9445818464106941382832)) (node (node (lf 100615582834823) (lf 12080930868) (lf 100615582834823) (lf 100615582834823)) (lf 33538661720085) (lf 999917328870719638) (lf 17248952545)) (node (node (lf 123705863938193) (lf 117660629778496) (lf 123705863938193) (lf 123705863938193)) (lf 139101174472877) (lf 193520556818512) (lf 3424553)) (node (lf 127005875298439) (lf 125907840311429) (lf 893035) (lf 3178845)))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 4765294601) (lf 132507057823949)) (node (node (lf 95118293082253) (lf 125354526933016) (lf 95118293082253) (lf 95118293082253)) (lf 62125695672361) (lf 7583965261) (lf 17181909224)) (node (node (lf 10738671766) (lf 2031651) (lf 10738671766) (lf 10738671766)) (lf 100617260679318) (lf 53332555702301) (lf 3293443)) (node (node (lf 29140078370853) (lf 2031683) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405495) (lf 1603340847750348836) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 1695939) (lf 16175194343)) (node (node (lf 1187857) (lf 117658213859356) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 1080978823360118928) (lf 1711436585126035516)) (node (node (lf 1286173) (lf 16644374568) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 14832738461) (lf 3358995)) (node (node (lf 125905424130181) (lf 131956428636256) (lf 125905424130181) (lf 125905424130181)) (lf 106115691421857) (lf 1612345298024710182) (lf 3522881))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 14832771277) (lf 1657386792662171696)) (node (node (lf 945853788618670227) (lf 1597470) (lf 945853788618670227) (lf 945853788618670227)) (lf 3959857203) (lf 52232641470535) (lf 140754267521246)) (node (node (lf 990895282651873420) (lf 12214362166) (lf 990895282651873420) (lf 990895282651873420)) (lf 68723570745373) (lf 123710025162959) (lf 3359007)) (node (node (lf 56628540137479) (lf 2031723) (lf 56628540137479) (lf 56628540137479)) (lf 680003) (lf 136905372803303) (lf 3293515))) (node (node (node (lf 79790579942186610048679940) (lf 15771762704) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819243183) (lf 7449862223) (lf 1007667)) (node (node (lf 118209782145159) (lf 12886237248) (lf 118209782145159) (lf 118209782145159)) (lf 1387141674136010772) (lf 6241869851) (lf 141304224751841)) (node (node (lf 123708011454617) (lf 12885778496) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971869) (lf 141302345474209) (lf 3162411)) (node (lf 8486322024707295297670) (lf 5839118407) (lf 1941739) (lf 3211615)))) (node (node (node (node (lf 1409359877) (lf 3506535) (lf 1409359877) (lf 1409359877)) (lf 1044931881915957384) (lf 1477224662940811272) (lf 132507057627309)) (node (node (lf 918828891648401540) (lf 131951596797976) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446953) (lf 6510223377) (lf 2072827)) (node (node (lf 1269787) (lf 98967321215016) (lf 1269787) (lf 1269787)) (lf 4228358203) (lf 12839492372788972978204) (lf 3482023)) (node (node (lf 55528088969221) (lf 123159664394326) (lf 55528088969221) (lf 55528088969221)) (lf 12953575599) (lf 128108474179749) (lf 3506487))) (node (node (node (lf 1006706695) (lf 3359091) (lf 1006706695) (lf 1006706695)) (lf 3288702989) (lf 1925339) (lf 16175194287)) (node (node (lf 6493974569610265067656) (lf 10469859356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 1761491) (lf 1153060609606910172)) (node (node (lf 51131384569877) (lf 12080144436) (lf 51131384569877) (lf 51131384569877)) (lf 33539064504349) (lf 1826911) (lf 3277077)) (node (node (lf 6641602578041397330052) (lf 15301697636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557105825) (lf 131407277777095) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 85771570872336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 15906480325) (lf 1657386792527724592)) (node (node (lf 15944596496389) (lf 15435874334) (lf 15944596496389) (lf 15944596496389)) (lf 12282405043) (lf 188022797295686) (lf 137454927200446)) (node (node (lf 1288063580369010702) (lf 125356540198966) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 139101174472891) (lf 14967038159) (lf 3227941)) (node (node (lf 100617059377319) (lf 16644964464) (lf 100617059377319) (lf 100617059377319)) (lf 1728707) (lf 132506789388457) (lf 3490125))) (node (node (node (lf 84122371432581) (lf 85772107743256) (lf 84122371432581) (lf 84122371432581)) (lf 11745419407) (lf 14027448463) (lf 1666398938913718322)) (node (node (lf 963870386017198214) (lf 14362001443) (lf 963870386017198214) (lf 963870386017198214)) (lf 12148162724) (lf 14967087323) (lf 141304224555201)) (node (node (lf 1008911880453062808) (lf 138551351017536) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 9298023808194401632412) (lf 9445746397716005126304) (lf 3309867)) (node (lf 26940786647049) (lf 6912794631) (lf 1941613) (lf 3440993))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162467) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732491784) (lf 118211393151111) (lf 68727060930605)) (node (node (lf 756683911430455428) (lf 98966247473176) (lf 756683911430455428) (lf 756683911430455428)) (lf 8781505959783715618958) (lf 14966972559) (lf 1859763)) (node (node (lf 18790686740) (lf 15302156388) (lf 18790686740) (lf 18790686740)) (lf 170428463505458) (lf 14967070875) (lf 9482761497348356702400)) (node (node (lf 417827) (lf 15301640259) (lf 417827) (lf 417827)) (lf 35738356211759) (lf 15504023779) (lf 3326257))) (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 647245) (lf 9298240007368015970476)) (node (node (lf 25840603750407) (lf 10940022812) (lf 25840603750407) (lf 25840603750407)) (lf 91882494582086001678942224) (lf 132505178595473) (lf 16846119099)) (node (node (lf 50031738740763) (lf 117659019165736) (lf 50031738740763) (lf 50031738740763)) (lf 12685107355) (lf 15101305037) (lf 3211529)) (node (node (lf 88255274414891845003001860) (lf 131955757547606) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 35738356260913) (lf 1062975421309026468) (lf 3277119))) (node (node (node (lf 9666409167489381498887) (lf 3187075) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 7315234829) (lf 7315529805) (lf 8855513644349823500462)) (node (node (lf 7674638256168252833928) (lf 286750) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 14832787653) (lf 17249034479)) (node (node (lf 103914654638235) (lf 126455917625396) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311925) (lf 53332689936415) (lf 3490073)) (node (node (lf 25841275035655) (lf 15435915366) (lf 25841275035655) (lf 25841275035655)) (lf 1153027620231151776) (lf 1071984270166999206) (lf 3457353))) (node (node (node (lf 22541666164741) (lf 105562780467216) (lf 22541666164741) (lf 22541666164741)) (lf 4228243495) (lf 1695823) (lf 9445818464107210014896)) (node (node (lf 10182836931262867980292) (lf 11274616867) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 6863008549520194945170) (lf 122060220809366) (lf 17249018097)) (node (node (lf 106113677893785) (lf 138550679928886) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138589) (lf 1585320401457348688) (lf 3326247)) (node (lf 127004935774343) (lf 11953940561512599404548) (lf 1117020816129425576) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (lf 97318121808009) (lf 1035941177349128326) (lf 110016824881924623630434348)) (node (node (lf 86321394720901) (lf 13087473688) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622097) (lf 7583965263) (lf 17181909224)) (node (node (lf 88520954929289) (lf 1925283) (lf 88520954929289) (lf 88520954929289)) (lf 105015642742935) (lf 53332555816989) (lf 3227907)) (node (node (lf 1466531) (lf 1925187) (lf 1466531) (lf 1466531)) (lf 34638307647519) (lf 1603340847750594628) (lf 3473717))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 1695949) (lf 62129856897071)) (node (node (lf 113811198713999) (lf 105563585773596) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 132506252353681) (lf 1711436586065690684)) (node (node (lf 120409073885339) (lf 11275165736) (lf 120409073885339) (lf 120409073885339)) (lf 12550824091) (lf 123709890863261) (lf 3293455)) (node (node (lf 125905692598437) (lf 126458870415456) (lf 125905692598437) (lf 125905692598437)) (lf 1441187619047702576) (lf 61029808136231) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 7315496973) (lf 62129856716849)) (node (node (lf 10403111059) (lf 12214255646) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320592) (lf 14765670596) (lf 17248805055)) (node (node (lf 846764701413228684) (lf 16644472884) (lf 846764701413228684) (lf 846764701413228684)) (lf 33538661785629) (lf 12913148743045081579550) (lf 3391773)) (node (node (lf 56627600613383) (lf 138553901154406) (lf 56627600613383) (lf 56627600613383)) (lf 1597507) (lf 132506789404901) (lf 3195211))) (node (node (node (lf 1677860873) (lf 123154966773776) (lf 1677860873) (lf 1677860873)) (lf 7449600047) (lf 6375989319) (lf 9445818463007429755056)) (node (node (lf 118207768879239) (lf 12214255651) (lf 118207768879239) (lf 118207768879239)) (lf 1387141674136125476) (lf 6376104027) (lf 17248952513)) (node (node (lf 123708011454621) (lf 123158187999296) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472861) (lf 193520556802128) (lf 3457321)) (node (lf 6715398561535624495238) (lf 15369543813) (lf 909419) (lf 3244381)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 1044931881915957412) (lf 5436399625) (lf 132507057823917)) (node (node (lf 112710479126669) (lf 126454038577176) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605713) (lf 5436448785) (lf 2056315)) (node (node (lf 10268885128) (lf 2031779) (lf 10268885128) (lf 10268885128)) (lf 104465886920854) (lf 68725987057693) (lf 3326211)) (node (node (lf 55528357437477) (lf 2031811) (lf 55528357437477) (lf 55528357437477)) (lf 12953575611) (lf 128108474425541) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 1794255) (lf 132507192058063)) (node (node (lf 26939175837705) (lf 123155772080156) (lf 26939175837705) (lf 26939175837705)) (lf 106114751766697) (lf 1728595) (lf 139105067180221)) (node (node (lf 33537051025429) (lf 138549740404776) (lf 33537051025429) (lf 33537051025429)) (lf 35738222026805) (lf 16980353181) (lf 3522835)) (node (node (lf 125906229502117) (lf 16644833376) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744829) (lf 1612349146650951718) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 15906513101) (lf 13577312605488510795824)) (node (node (lf 15944596496403) (lf 14362001438) (lf 15944596496403) (lf 15944596496403)) (lf 3557187603) (lf 1540282755446358086) (lf 140754267521214)) (node (node (lf 990895282853224588) (lf 13087719478) (lf 990895282853224588) (lf 990895282853224588)) (lf 95507501207548606221221916) (lf 15101321431) (lf 3490079)) (node (node (lf 88858040197222780681601030) (lf 2031851) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 811075) (lf 132506789404841) (lf 3342667))) (node (node (node (lf 84122371432583) (lf 131951059927056) (lf 84122371432583) (lf 84122371432583)) (lf 11879702671) (lf 14027448519) (lf 811091)) (node (node (lf 819738705199775878) (lf 1597475) (lf 819738705199775878) (lf 819738705199775878)) (lf 103915996995749) (lf 6376087635) (lf 141304224751809)) (node (node (lf 123708011454609) (lf 15772155968) (lf 123708011454609) (lf 123708011454609)) (lf 139100905906333) (lf 1153045214564942032) (lf 3195179)) (node (lf 1384489) (lf 6912860231) (lf 1958123) (lf 3318163)))) (node (node (node (node (lf 2483101701) (lf 3539303) (lf 2483101701) (lf 2483101701)) (lf 1044931881915941000) (lf 1477224662940811272) (lf 139104127590605)) (node (node (lf 918828892453707908) (lf 16644243480) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695639569) (lf 7583965201) (lf 16980599003)) (node (node (lf 17044376608787) (lf 100066832859176) (lf 17044376608787) (lf 17044376608787)) (lf 8254890043) (lf 15101305051) (lf 3514795)) (node (node (lf 55528894341157) (lf 125358687682646) (lf 55528894341157) (lf 55528894341157)) (lf 12819325111) (lf 130307497435301) (lf 3522871))) (node (node (node (lf 2617319431) (lf 3391859) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 1053962173398220994) (lf 132507191861423)) (node (node (lf 7674566190327676371080) (lf 15771861020) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607917) (lf 1794259) (lf 1153060609606910140)) (node (node (lf 10478020865789331144716) (lf 13087703092) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 68723570860085) (lf 53332690034775) (lf 3375385)) (node (node (lf 8412490009117514285188) (lf 15772450916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197728433) (lf 131407277777063) (lf 3227975))) (node (node (node (lf 1122313) (lf 9663922192) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 13758931085) (lf 141303419363565)) (node (node (lf 29139004497941) (lf 1925150) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 1540282755446358086) (lf 17249050873)) (node (node (lf 1288081172555055118) (lf 126456051843126) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 103916399665309) (lf 1008928926708973774) (lf 3309861)) (node (node (lf 96218610196615) (lf 138554572243056) (lf 96218610196615) (lf 96218610196615)) (lf 1859779) (lf 136904835899561) (lf 3359063))) (node (node (node (lf 92918464454789) (lf 10200793112) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 14966972615) (lf 2056419)) (node (node (lf 963870385950048390) (lf 14362632278) (lf 963870385950048390) (lf 963870385950048390)) (lf 103366241173668) (lf 14832853203) (lf 141303956250849)) (node (node (lf 1008911880453062800) (lf 14362001475) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 9298010295745849426076) (lf 1153045214564843680) (lf 3326251)) (node (lf 1333091880732508196) (lf 56630687948871) (lf 68727060930661) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (lf 92919941079177) (lf 127007486173319) (lf 68726792429645)) (node (node (lf 756688309476966532) (lf 100065759117336) (lf 756688309476966532) (lf 756688309476966532)) (lf 1450033) (lf 16040714383) (lf 1728691)) (node (node (lf 153933305774088) (lf 15435874339) (lf 153933305774088) (lf 153933305774088)) (lf 170427993702438) (lf 16846119067) (lf 3162371)) (node (node (lf 811043) (lf 15302418532) (lf 811043) (lf 811043)) (lf 35738356211743) (lf 8634112179769926238370) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 745549) (lf 9298226494919463764140)) (node (node (lf 9961593105863934074886) (lf 92369446043676) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 91882494649641645491191824) (lf 132506252353741) (lf 2072701)) (node (node (lf 10404369013426501156891) (lf 123156577386536) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16845873339) (lf 16980386013) (lf 3293453)) (node (node (lf 88255274414894044026257412) (lf 16644751446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1441187619047702576) (lf 1062977070777794724) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (lf 90673421238059478307602444) (lf 6241755205) (lf 1974385)) (node (node (lf 1204243) (lf 1335326) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 14765670596) (lf 17249034463)) (node (node (lf 103914386186381) (lf 12080472116) (lf 103914386186381) (lf 103914386186381)) (lf 35738221912093) (lf 52232909938719) (lf 3522841)) (node (node (lf 56628003282983) (lf 15772467302) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595480224) (lf 1044962122311188646) (lf 3490121))) (node (node (node (lf 1677795333) (lf 9664225296) (lf 1677795333) (lf 1677795333)) (lf 3154436111) (lf 5436465223) (lf 8892402629997261095088)) (node (node (lf 100615582834835) (lf 11275624488) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 118211594469526) (lf 17249018081)) (node (node (lf 123705863938201) (lf 12885450816) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472885) (lf 193520556818524) (lf 3375401)) (node (lf 100617059360903) (lf 15369609413) (lf 1117024664621465768) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 1035945575395639430) (lf 110016824868412175078228012)) (node (node (lf 95117487743109) (lf 117657945423896) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446959) (lf 62128917192783) (lf 2097401)) (node (node (lf 87971199107208) (lf 16107044899) (lf 87971199107208) (lf 87971199107208)) (lf 104465887019174) (lf 68725718605853) (lf 3252619)) (node (node (lf 1859747) (lf 16107044931) (lf 1859747) (lf 1859747)) (lf 11732417495893935505438) (lf 1603340847750594596) (lf 3506485))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 1679555) (lf 13503521126143666798638)) (node (node (lf 113259362508934) (lf 10469531676) (lf 113259362508934) (lf 113259362508934)) (lf 106114751783057) (lf 1080987069898670284) (lf 1711436586065559612)) (node (node (lf 119859250954395) (lf 15771959336) (lf 119859250954395) (lf 119859250954395)) (lf 16845856923) (lf 139103322218653) (lf 3457297)) (node (node (lf 99517145063557) (lf 15033262176) (lf 99517145063557) (lf 99517145063557)) (lf 175926223028272) (lf 1612349146651181126) (lf 3473729))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (lf 12684992677) (lf 100344827939109294114897932) (lf 62129722499121)) (node (node (lf 12013723795) (lf 12885426206) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 1802436) (lf 16846282975)) (node (node (lf 990879889489084556) (lf 138550545711156) (lf 990879889489084556) (lf 990879889489084556)) (lf 68723570810925) (lf 123710025195735) (lf 3490077)) (node (node (lf 30239724199943) (lf 16107044971) (lf 30239724199943) (lf 30239724199943)) (lf 565315) (lf 136904835916005) (lf 3244363))) (node (node (node (lf 2751602697) (lf 125353990062096) (lf 2751602697) (lf 2751602697)) (lf 7449468943) (lf 7449731143) (lf 1007715)) (node (node (lf 118209782161559) (lf 12215148598) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674136125460) (lf 6241869907) (lf 17248821441)) (node (node (lf 106113677861009) (lf 125357211287616) (lf 106113677861009) (lf 106113677861009)) (lf 103915996946589) (lf 123710025212065) (lf 3506473)) (node (lf 8486285992611741450374) (lf 1026932878448541828) (lf 876643) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 5436383241) (lf 139104396091597)) (node (node (lf 112711552868493) (lf 10201423896) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446957) (lf 62128917192781) (lf 8389615707)) (node (node (lf 87971199107208) (lf 16912449571) (lf 87971199107208) (lf 87971199107208)) (lf 855784546461073558) (lf 68725718491165) (lf 3350935)) (node (node (lf 29139809902597) (lf 16912449603) (lf 29139809902597) (lf 29139809902597)) (lf 106115691372719) (lf 130307766132933) (lf 3424567))) (node (node (node (lf 882795696314450053) (lf 3506545) (lf 882795696314450053) (lf 882795696314450053)) (lf 3288703013) (lf 1925327) (lf 132507192058031)) (node (node (lf 10035389090457605750792) (lf 125354795368476) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 97318390276241) (lf 6107619411) (lf 141304224522429)) (node (node (lf 51131384569883) (lf 100067638165556) (lf 51131384569883) (lf 51131384569883)) (lf 35738222026781) (lf 139103053652125) (lf 3178773)) (node (node (lf 125905692565637) (lf 138553498501216) (lf 125905692565637) (lf 125905692565637)) (lf 106115691323553) (lf 13208364209366475784230) (lf 3178821))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 14027432077) (lf 13577312605488510795824)) (node (node (lf 29138736029715) (lf 15033171998) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 188022797295698) (lf 140754267390142)) (node (node (lf 52231030431771) (lf 117659958689846) (lf 52231030431771) (lf 52231030431771)) (lf 106115557187765) (lf 15101321423) (lf 3522847)) (node (node (lf 88859811084653856798556166) (lf 16912449643) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1614019) (lf 136904835915945) (lf 3391821))) (node (node (node (lf 92918464454791) (lf 16644177936) (lf 92918464454791) (lf 92918464454791)) (lf 16040468655) (lf 14966989007) (lf 811059)) (node (node (lf 963853893275631750) (lf 1335363) (lf 963853893275631750) (lf 963853893275631750)) (lf 103366241173668) (lf 6376087579) (lf 141304224686305)) (node (node (lf 864779649611399312) (lf 131954281152576) (lf 864779649611399312) (lf 864779649611399312)) (lf 7084401006900703232156) (lf 1013431976714698912) (lf 3244331)) (node (lf 26940786663461) (lf 6912925767) (lf 1925347) (lf 3375457)))) (node (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 180324605132808) (lf 139104127590573)) (node (node (lf 17043571204103) (lf 138548666662936) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446929) (lf 62128917192721) (lf 16980598971)) (node (node (lf 32437673631771) (lf 105564391079976) (lf 32437673631771) (lf 32437673631771)) (lf 4228341787) (lf 16980353243) (lf 3547567)) (node (node (lf 55528894275589) (lf 126458199326806) (lf 55528894275589) (lf 55528894275589)) (lf 12819292335) (lf 1062977070778040516) (lf 3391803))) (node (node (node (lf 4764803079) (lf 3506547) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 1679437) (lf 16040911055)) (node (node (lf 7674638247921714299016) (lf 131951865233436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 1728659) (lf 1153060609606779068)) (node (node (lf 10478164998020038606868) (lf 117659824472116) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 68723570860061) (lf 53332690034719) (lf 3408153)) (node (node (lf 8412526040113556504708) (lf 131956697071716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197728417) (lf 128108608413863) (lf 3375433))) (node (node (node (lf 22541666164743) (lf 10939924496) (lf 22541666164743) (lf 22541666164743)) (lf 4228259887) (lf 15906611405) (lf 132507192107185)) (node (node (lf 29138736029701) (lf 16107044894) (lf 29138736029701) (lf 29138736029701)) (lf 12148170899) (lf 122609976631447) (lf 17249050865)) (node (node (lf 1288081174635470874) (lf 12214689846) (lf 1288081174635470874) (lf 1288081174635470874)) (lf 139100906021045) (lf 1843297) (lf 3211559)) (node (node (lf 127005338443943) (lf 16913465468) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 136905372803241) (lf 3408215))) (node (node (node (lf 92919001325701) (lf 10200834072) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 16040714439) (lf 2056403)) (node (node (lf 1253401) (lf 15033172003) (lf 1253401) (lf 1253401)) (lf 12617949348) (lf 16846135515) (lf 141303956250817)) (node (node (lf 1335331) (lf 14362894422) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 1153045214430625952) (lf 3391789)) (node (lf 10920688686960707141640) (lf 56630687883271) (lf 62129722662989) (lf 3490145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13524f0c3870755 0x150426a49e387ee 0x14d446049e587fa 0xccc1a186c113cf) (w 0x27ae42187fa93d3 0x27be2b389ed8e82 0x8ca4f8c2db0621 0x15fa4f9c3950736)) (q (w 0x213440549f58dde 0x136a4fbc82f1017 0x1cf44fcc7210fba 0x150c4fec10913f7) (w 0x26e22e809a93ff 0x138a500c54309b5 0x215c3ee4a038ab6 0x136c503c7bf140b))) (q (q (w 0xc1a504c3f7083e 0x20643cd85b30cee 0x1f8c3f2871b0e3a 0x1c6e1fb81cb09b6) (w 0x1cf4505c8570f25 0xb440828305141b 0x2846426884a941f 0x28563558a138ff2)) (q (w 0x1b4a50bc6850b89 0x12f42644a198cfe 0x55419281309437 0x281439e4a1d829e) (w 0x424510c4d7143f 0x19e426b4a2380da 0x289e33f84c8944b 0xb441824a298d76)))) (q (q (q (w 0x28b6508882e9457 0xbba517c6510d56 0x19e41a18a3181ba 0x28d636e8a289467) (w 0x28de37a86f312d9 0x28dc4db870112f5 0x28e62c085ae946f 0x1afa3a6c84d0e99)) (q (w 0x1eaa51dc69b0dc6 0x1b744bd4a3d909a 0x211c3e64a3f8dd2 0x290e34d86be9483) (w 0x1fda522c3671475 0x20ec33d4a4790ae 0x1bbc2bc483b8e42 0x292e36e868a9493))) (q (q (w 0x25e23c5c8430f15 0x293651f89df0dc6 0x293e40c88350fc5 0x1b52528ca0b0f0d) (w 0x1fdc2b24a538c66 0x295e52387dc94ab 0x20043ff4a5989aa 0x15ac52dc7b10fff)) (q (w 0x1e2252fc3ad14bb 0x1a6c35e4a61947a 0x29963708a4294c7 0x1ea2533c8571091) (w 0x6a41194a699416 0x29b615a823294d7 0x29be28485fb0d81 0x29c640a88571059))))) (q (q (q (q (w 0xeba539c6110d85 0x1c743a74a7594d2 0x1d3e3fb856a8e3b 0x10ac3bd87f50fa5) (w 0xb7c17c4a778446 0x88c38b877c94f3 0x29ee25d84c88efb 0x164253ec2e30621)) (q (w 0xdcc35f4a7f8cee 0x2a0e34f82329503 0x1322542c37f075d 0xb6c17c4a878a6a) (w 0x15ac52d83ae9513 0x2a3612482329517 0x62547c84d0f11 0x1b0a4cac915132a))) (q (q (w 0x1e3a29bc5370c2e 0x76c18a4a919002 0x2a561ce82329527 0x86254bca610761) (w 0x1b0a54cc1890316 0x215c40a4a9b8bf6 0x198a54fc809153b 0x1a1c1894aa18c22)) (q (w 0x14ae29585749547 0x29923bdc77b0445 0x14bc5404aa58a4e 0x231c4698018954f) (w 0x235407680e911a7 0x2aae28a81429553 0x62c0c6831311dd 0x2abe1298664955b)))) (q (q (q (w 0x2ac60b2836d0795 0xc1a559ca690755 0x213a390c7210f26 0x210c427478b8f16) (w 0x2ade3c586ae956b 0x66414d8a9705e5 0x2ae61f684ca952f 0xeaa55dc4bb09c9)) (q (w 0x28f44254abd8f52 0x1da255fc3ab147b 0x1eb2560c789109a 0xec4561c76b1086) (w 0x1a963528688958b 0x2b1e357871f10a9 0x21f2564c54310f9 0x4c40a84acb870e))) (q (q (w 0x2b3e1ef8418959b 0x1f82568c509098d 0x210c3e147e19086 0x108456ac7fb15a7) (w 0x1b4a56cc56b15af 0x210c3cb4adb8d36 0x2b7603788588f2f 0x143bb88410e19)) (q (w 0x168c129862495bf 0xdc41194ae18b3e 0x2b96421876a95c7 0xd7c5714ae79062) (w 0x285650a856295c7 0x2ba638c884b0d5d 0x15b4575ca130d5d 0x291e523879295db)))))) (q (q (q (q (q (w 0xe1c2a1830b0ad6 0x29ae53582fa95df 0xbb2578c3ed15c1 0x21043e74af385a2) (w 0x2bde337858e95eb 0xc0a57cc2db05f5 0xdd41194afb85a2 0x6642c84afd86c2)) (q (w 0x1c5638b871495ff 0x1a2238bc2df01a5 0x28144244b0185c2 0x2c1640087e49607) (w 0x6640fe4b078f36 0x2c2e17082329613 0x15b2586c4990ad5 0xe4c1e24b0f9426))) (q (q (w 0x2c4e52d83aa9623 0x29642b34b158ace 0x2afe55f86ae94b3 0xbbc58bca610755) (w 0x2c6e24c856c9633 0x199423a861b0879 0x159a58ec3d90cd6 0x9343314b1f95d6)) (q (w 0x198c3138b218cd6 0x2c9635182329647 0xec4593ca3d0d59 0x2c1c1834b29868a) (w 0x2cb616884db1657 0x1f1a597c6050d59 0x2cce3b78b319002 0x42c3a3c71f0e8d)))) (q (q (q (w 0x2cde2fd8664966b 0x2ce614d85fd1651 0x1259dc49f0ad5 0x42a386c70f0e1a) (w 0x9c41e1470f8e7e 0x27bc0854b3d84f2 0x19ac22a862693df 0x1ac0844b3f8cca)) (q (w 0x1a9626086a49683 0x1aaa5a1c071083d 0xb6c17b4b458892 0x1dae4f5876a968f) (w 0x1e723b8c71f0ee1 0x1264210479d8e3e 0x1e425a4c07113d7 0x2b7c11147918e3e))) (q (q (w 0x2d2e0da8b4695bf 0x10625a6cad50ad9 0x1ddc1114b4f8932 0x2d46337858c8eef) (w 0x8ca3e7c7cf0855 0xd741194b5386ae 0x28f43594b5586de 0x1a041938a6a96af)) (q (w 0x20d44194a6b8bf2 0x196c5acc7fd1067 0x2d344f54b5b8ada 0x2b5420c4b5d8932) (w 0x1b7437289dc96bf 0x1e24426873e96c3 0x2d9640587c096c7 0x1da25b3c29b1611))))) (q (q (q (q (w 0x1c7c41c4b699016 0xbe238fc7b30cb6 0x20d43e24b6b849e 0x42c5b6c7430f8b) (w 0x1c4036886096df 0x1c45b789ea96e3 0x42c4f6856c96e7 0x2dde30f85a096eb)) (q (w 0x125bcca0d0211 0x1a22383c7090e0e 0x20d43b6470981a2 0x13625bdc7430edb) (w 0x17e45924b7d9656 0x1d064218740964b 0x2e060828b7f8f5a 0xe1c1844b83875e))) (q (q (w 0x2e1e34d86d4970b 0x42c5c4cb6305e1 0x2e36033810a9717 0x13225c7c2d1060d) (w 0xf7c20d4b918a12 0x1a425cac4cd1727 0xfb42d14b978b7e 0x2e6e33c84d89733)) (q (w 0xec45cecb7f0211 0x4225d0c071173f 0x2b1c3d94ba380e2 0x2e9606f810a958f) (w 0x2bea5d3c1990401 0x1740614ba99566 0x2eb604980c09757 0x1aba5d7c5431199)))) (q (q (q (w 0x2ece1778bb18ce6 0x1c6638c87891096 0xbba3c4c3451751 0x238a425c7451522) (w 0x295c2b54a918a86 0x2db40844ba989b6 0x2ede2a18ba8976b 0x2e9a5dcc3ed099d)) (q (w 0xb8c3444bbb80e2 0x150c4654bbd897e 0x2cd659a8802977f 0x2ece429878f1765) (w 0x27aa5e0ca5b0ad9 0x1ec05e4bc3940e 0x2ec22b84ae978b 0x215c3b34bc78186))) (q (q (w 0x21aa3c9c7931793 0xe1c57d4bcb82c6 0x2c5e58b82ec979b 0x1a225e7c5fd0d55) (w 0x1ab2196c32f065a 0x158a5e8c605069e 0x29043f94bd394ae 0x2f122a6c54d0856)) (q (w 0xc941bc4a41811a 0x2f1614f83ac86f3 0x22b25eac2990761 0x2c1c26c4bd786a2) (w 0x126446f4bd98616 0x2d4e1b18b5297b7 0xbba5eec24f06f5 0x29a41844bdf94a2))))))) (q (q (q (q (q (q (w 0xf7c2674be1875e 0x19bc284858d17c7 0x2e065c083b097cb 0x132a5f3c38711ad) (w 0xd2c1d84be98976 0x2fb642b880897d7 0xbc45f7c6770b1d 0x19ac22a866497e3)) (q (w 0x2de65bc830897e7 0x1c41018b7b0215 0x2fde038820297eb 0x13645fcc6750b5d) (w 0xf141578b5297f7 0xaec4f94bfd8792 0xbda5ffc3c50796 0x93435e86810492))) (q (q (w 0x300e24e84209803 0x301608f812114ed 0x1a32603c7010d1d 0x171a604c5d30dfa) (w 0x30362e78c0b8b0a 0x303e004800701ed 0x8ca608c09302a9 0x92c1654c138c82)) (q (w 0x30561e483c504ee 0x138a55acab51019 0x12ec2734c178aa6 0x306e07889949833) (w 0x30761e5824905fd 0x307e1cc85550dad 0x30861ac83690465 0x16c43568a671029)))) (q (q (q (w 0x1362533c5810bfa 0xf2a611c5b5149e 0x2dbc2104c2582da 0x15c02c831296df) (w 0x30a65b2841e984f 0x16ca615c25102a9 0x16142e24c2d8cea 0x30c64218830985f)) (q (w 0x45a619c27903dd 0x309c6194c358096 0x3bc27383130622 0x46401682fa9867) (w 0x30e615883c8986f 0x19dc400881b0b65 0xe5c61047e58fca 0x2c4261dc3c90796))) (q (q (w 0xaf415882331842 0x19bc2d74b119876 0x13643f28bd8987b 0x2036421880c8fcb) (w 0x2062421c5fb0d79 0x12842be4819906a 0x2ab60778aac97b3 0x154c2be4c339866)) (q (w 0x2f2440a4c3f8942 0x2f260508c04902b 0x172a620c5fd0d59 0x105c2c94c4387e2) (w 0x139c2df8312988b 0x203a624c0ef188f 0xbc265480f906a 0x313601784ce9897))))) (q (q (q (q (w 0x1a4a627c5cf0d21 0xc8c5ee4c518ba6 0x1f0a5eec2fb05f2 0x108c32d87c39862) (w 0xf22618c06f093a 0xaf41194c5384e2 0xf141e58393072e 0x315e0f4830e98ab)) (q (w 0x8ca62ccc2d09b1 0x149c3614c5b8726 0x317e1cc830e98bb 0x307a630c02d05fd) (w 0x15461a4c1f8dde 0x318e30886bc986b 0x1f72632c3f71349 0x9cc54647dd97da))) (q (q (w 0x2fb602685c6951b 0xbe417f82dd1519 0x1f1c2104c678796 0xbc2d147c79002) (w 0x172c33e86d498d3 0x31b634282f698d7 0xbea637c49d0845 0x9dc36a4c718d0a)) (q (w 0x1c5638a800498e7 0x108a63ac24d0b49 0xac45a94c7780de 0xe5c629830e98f3) (w 0xf241cb8b5298a7 0xfdc3f24c7b8796 0x31f61fb85b48fcb 0xc3c31d863303dd)))) (q (q (q (w 0xe7c54a4c7f8daa 0x3206117837a952b 0xc3a641c1b905f5 0xe7c36a8c8584fa) (w 0x9e41894c878d36 0x16c2644c2db13e2 0x2dac17d4c8b8b02 0x2400380fc96d7)) (q (w 0xa6c14c8874991b 0x32462b98118991f 0x196a3d9c7b50f65 0x2a544f84c93893a) (w 0x325e0188154992b 0x32661fb85810b65 0x2b8a64dc39913e1 0x1b5264ec2db190e))) (q (q (w 0x3c07c4c9f964a 0x15418740f981f6 0x2ab61808aac81f7 0x32860c4818d05f5) (w 0x2c92651c5270991 0xd6c1194ca584ee 0x8bc1be4ca786d6 0x1a0436a437d844a)) (q (w 0x32ae2c285c29953 0x1682656ca070841 0xa744bb4caf849a 0x1ed43ab4cb190ca) (w 0x1b5c31d8b248eaf 0xdfc36b4cb38db2 0x32d63398695060a 0x2bd62158af50f71)))))) (q (q (q (q (q (w 0x31e663d8c7918a9 0x31ee1b182bd0795 0x1af265bc67d0b49 0xbe463386810be6) (w 0x3f2633c367078a 0x6f265cc2db05be 0x26a65dc03104a2 0x62465d409b8066)) (q (w 0x7c60c581f09977 0x1912172c18d05c9 0xf6420646458bea 0x161e1ee8586881b) (w 0xfba205c3d90815 0x62c0f643ef87ae 0x7ce0c581f283db 0x103a0f7c18b03dd))) (q (q (w 0x17cc311440f87b2 0x18962f986248c47 0x6f2313c5f30c4d 0x6240dd41bd8312) (w 0x6fe0c481be8377 0x183a546c1891519 0x17ac306460f8bd6 0x182e2f5860a8c1b)) (q (w 0x7620eac18303a9 0x60c0eb41d98306 0xf961e783e483af 0x682200c3d10801) (w 0x17b431741a18302 0x18c62f686308c5f 0x68a2c1c5ef0b05 0x6040d341a38302)))) (q (q (q (w 0x6960c081a4834f 0x3002520c1631481 0x8ac58e4c0186e2 0x30c614e8c30963b) (w 0x12619c3011865 0x1c2c00247138e26 0x1638880048e17 0x32a022c7230089)) (q (w 0x1cd406547118e66 0x1c8e3b982228197 0x88a399c7750445 0x1dfc12342238ef2) (w 0xc863cf8320848f 0x10aa39ac7cb0855 0x1f4421547738f9a 0x1de63e9842a8eeb))) (q (q (w 0x113a215c7d50855 0x1f6c227477f8fae 0x113e3ec844e8f3f 0x160a27cc7e909f1) (w 0x20142c147cb900e 0x1f3641e867a8b07 0x1d4a33dc83f0cf5 0x215c388475390ae)) (q (w 0x91e42682468e23 0x1dfa190c84d0641 0x213427c477f909a 0x1f3642687cc89f3) (w 0x113a397c8350e5d 0x20043a2444f906a 0x1d5640087548e8b 0x1e7a022c8010089))))) (q (q (q (q (w 0x1ed43a8479f9002 0x1cc63da87308ea3 0x1c8a065c7b50195 0x211439a4723908a) (w 0x160e42285828e6b 0x1cca385c8470e15 0x211c3b94733908e 0x1ce642087388ee7)) (q (w 0x1d823adc8410eb5 0x21043dc47619082 0x1ee642087bc8f6b 0x88a002c8270009) (w 0x209c3ba4223904e 0x1c9e3fa87268eeb 0x1d2a396c7f50e59 0x1fd4389474b8fea))) (q (q (w 0x1de63fa87788e27 0x1ca23b2c7a70ec9 0x1e9c3c247298f4e 0x10ce21980188f0b) (w 0x621edc3db0031 0x23d400c43d787ae 0xf361e680188f4f 0x621ecc3d90031)) (q (w 0x10bc00c43dd87ba 0x10e621c8018885f 0x623dec9230031 0x25a400c47d1930e) (w 0x1f564cc80188fa7 0x623ebc9910031 0x255400c47d992fe 0x1fa64c580188fb7)))) (q (q (q (w 0x623fac88d0031 0x24f400c48019306 0x201e4348018900b 0x10f200cc8b10031) (w 0x23e421e4017802e 0x36006843c904f 0x209a009c0130879 0x63c2c3443d921a)) (q (w 0x1e9e0bf87a68b0f 0xf721e6c8f70799 0x61c3e543dd831e 0x160e0c385828f97) (w 0x1f423dec8e70f79 0x23cc3e947d1920a 0x1f5648c87d48fa7 0x1f623ebc9110fad))) (q (q (w 0x23bc3ed47d991fa 0x1fa648487e88fb7 0x20023fac8810fe9 0x23ac40248019202) (w 0x201e42f8806900b 0x2fc200cc8a50031 0x341ed48278332 0x286431c88358026)) (q (w 0x39c3e9483d897e 0x17ec2d2483f81d6 0x132c28486830d66 0x6642c94841899e) (w 0x66453f82ec908b 0x20f42ab8834908f 0x12fc25e85f30c2e 0x20d629384c91452)))))))) (q (q (q (q (q (q (q (w 0x20f61a183451185 0x213616a82d315bd 0x215e17982ef032e 0xbec5b5802d0379) (w 0x2a3c405884690bf 0x4c00b8994908f 0x163a434c9d5001a 0xec433787ab1016)) (q (w 0x22360cc85fd1672 0x22c607580e707ad 0x23be07580e71329 0x1e444068bef05d9) (w 0x17f43568855109e 0xe1c18248f58332 0x24360f185c691f3 0x248e30984a70cc5))) (q (q (w 0x188c49ec2570d7d 0x133c22d867f12ab 0x149c4b4ca290992 0x2dac1bd82f892ff) (w 0xbea4c1c6810d46 0x262e0d8898785be 0x132a4c8ca950621 0x17f4649499987be)) (q (w 0xfdc4a24a7f853e 0x1b5c14083a09673 0x1c325f8c69b15b6 0x135c26d84b907f2) (w 0x22424a877e9927 0x1dfe303851707c2 0x32f62a485470ef1 0xbea65fc2d111f1)))) (q (q (q (w 0x330e16d8cc1835e 0x33161a2834b1151 0x15d24aac9550d75 0xf5a663c5570942) (w 0x133c2648cc9897e 0x131c22d89549997 0x149c514869b199b 0x47608e8710999f)) (q (w 0x28443598be51881 0x29fc2fe882f1016 0x57c5e4816097cb 0x17125e4c1610146) (w 0x3292668c63303c6 0x203c2c74ca58496 0x23d4176866f0f1a 0xf22669c5fd0332))) (q (q (w 0x17ec4f44cd58736 0xabc15d8c5a99af 0xf2262dc3cb078a 0x329c1578cd9872e) (w 0x14d435f4cdb98b6 0x337e1ef84cc99bb 0x223614d83451119 0x23d647a867319a5)) (q (w 0xec2669c4890189 0x126432d4ce18666 0xec4671c7af1066 0x552672c29b0bfa) (w 0x1aaa673c2ff1976 0x202c508858f0cde 0x33ae24c842299d3 0x188a5a6cb4d0845))))) (q (q (q (q (w 0x33be22f8ced84a6 0x1b0c35f824d1505 0x71c0e68ade9507 0x33c634d86d695bf) (w 0x33ce35f868105f1 0x8ca67ac2dd05f1 0x10aa67bc2bb055e 0x1b0267cc48f092e)) (q (w 0x72c6454cfb8d02 0x15b4537865a99fb 0x33fe29f856694df 0x3406314853b0da5) (w 0x194a681c29b0761 0x7f2682c5eb0bda 0x422683c1830302 0x20843074d098e8e))) (q (q (w 0xb641824d0b8ef2 0x343e22f86229a1b 0x120c688c55910d1 0xbf2689cb8719e2) (w 0x1a7c35f4d158322 0x2b9468a82049a2f 0x16002873a9a2b 0x342239dc1cb0b65)) (q (w 0x117c35f4d1980e2 0x1a6c5318d131a37 0x117c28f88689a27 0x347634d8a630d7e) (w 0x3424401883914dd 0x347e34d80710932 0x1f4a690c0d50e25 0x348e0068013002e)))) (q (q (q (w 0x108c102858b0cb5 0x20cc4e080710932 0x1eb43d78ae515a6 0xccc1b389790762) (w 0x7241834d1f9a3e 0x349e3718cf09a4b 0x34a62f585ed0ca1 0x6040c3858f1205)) (q (w 0x15b41ef8ad09a57 0x34b603884990846 0x57a697c16910b9 0x31840434d318eae) (w 0x121c27580bf0092 0x96456d847908fe 0x347429886230ab6 0x12ec5268a3b14c6))) (q (q (w 0x269c4bc887706ce 0x347c143829d0536 0x191c0fa80ff0d4e 0x347e2fe858c98c3) (w 0xf3c1ea8985132e 0x17c435689d69a67 0x1e841aa4d358bd6 0x33e21aac31d0e46)) (q (w 0x15b434b831d0efa 0x1e9218ec6b30d56 0x88e18d838f0446 0x1acc35585f106a9) (w 0x117401983ee86ab 0x1aaa1c7c155099a 0xc7618e87a18be2 0xc7618e864f0ad9)))))) (q (q (q (q (q (w 0xcfc3d2c6990d5d 0x2b4c3ff8d2c9a6f 0xb9c1aa884f10a6 0xa2c4e085fd1226) (w 0xd5625d829b0526 0x50409f80210115 0x33e4394877d067e 0x1d44470853f180a)) (q (w 0x15b442a848f092e 0x274c489831d0ace 0xa4c145829d1326 0x33a40fd81088043) (w 0x8440187f90e8e 0x27042fe89a706aa 0x29ea010cc6113be 0x269c01081418a12))) (q (q (w 0x7ee24c8b5a8043 0x7ea18ec0f31835 0x31844ef89c10bfa 0x864d381410042) (w 0x1e0219fc6e314c5 0x18321aac2a70e46 0x1b7c56d4497847a 0x1ca62f7858e8c1b)) (q (w 0xe641e183631965 0x1e142154c1b8dda 0x9741844785854e 0x97c1814c6184be) (w 0x1e862f587a09a5b 0x34e60c181810401 0x182469dc2390d65 0x34fe19c87a49a7b)))) (q (q (q (w 0x1aaa6a0c6330cd1 0x350e303844116a2 0x322a002c00501c9 0x16ba645c26304ba) (w 0x19aa6a2c46d08e6 0x16042c64d478c66 0x352e1b38b469a93 0x1c343f780d50a35)) (q (w 0x208a6a6c7cf0eea 0x125e2f584970efa 0x353e12f826102c1 0x13326a8c6330db1) (w 0x1c42104d538976 0x1ca62f587289aab 0x355e30482390d59 0x10826accb510d59))) (q (q (w 0xd41eb4d5b8916 0x357e038810a9abb 0x358619c83830755 0x98612f826102b5) (w 0x355e3048af71aad 0x34ea6b1c05f0211 0x18cc3824d3b847a 0x8126b2c6d70db6)) (q (w 0x17226b3c10b16f6 0x6246ae4d698c66 0x348e4ba8d229abb 0x14e26b5c389075d) (w 0x2b6a6b6c4cb08b2 0x18645314d6f8c72 0x8ca6b9c3711ae3 0x14d443c4d7599ea))))) (q (q (q (q (w 0x1b7c521485b90b6 0x1de4410860a9aef 0x10043dc87ce9043 0x1ee64f681088803) (w 0xa443bd4d798ace 0x7a42e24d7b8512 0x1b7c6b94d7d8c6e 0x306c15e8cb29aff)) (q (w 0x108a60dc6ed0732 0x269a56ac56b15aa 0x34644014d818282 0x35826c1c56d1a33) (w 0x29dc2a68d3f147a 0x361429f88e09b0b 0x274c48984911b0f 0x11a414882891326))) (q (q (w 0x1eb46b54d899b06 0xce41a48d1514ee 0x264c4e98913173e 0x11a416d88e10a7e) (w 0x1c424889631b06 0x2e8268acd891b06 0x345668a83331b12 0x34546c5cd190acd)) (q (w 0xebc56182029a2b 0x25e46c08d149b1b 0x36065da84229a2b 0x15846a983df00e2) (w 0x25e46c48d8f8a12 0x70c1834d89934e 0x19cc34b86091b0a 0x28446a186af0d66)))) (q (q (q (w 0x1ea43d58a0b1016 0x36326a1c4690762 0x361c6c2c1c3070a 0x11a42488d430692) (w 0x363c6c480711b06 0x269c4c989d31226 0x350e68a89791382 0xce41c08b9d0755)) (q (w 0x2e7c1a4877a9b0f 0x1de46c38d7b1b0a 0xf7c0388ad50916 0x1424288850b1aa6) (w 0x362c4c989d31226 0x34544bc89a71a86 0x34561a588c0973f 0x200c1c3879d0611))) (q (q (w 0x2b5e56b856c9a87 0x361656a83df1aa5 0x1aea6bacae31ae9 0x21a430b866908a6) (w 0x1b542ac855b04e6 0x35cc6ba863b15b6 0x275448a869b0dbe 0x1eb41d54d7593be)) (q (w 0x2dfc0854d878e82 0x276c5cf8d749b13 0x2fca5cfc9a70042 0x2d4c1dd81e90bca) (w 0x31fc43486cf1512 0x317c07985590ab6 0xe6464d8c1b18f2 0x1bb44ea891505b6))))))) (q (q (q (q (q (q (w 0x354c1ef8d8098ff 0x1e126bac5090ac2 0x31842b6849b0922 0x284450587fb1a76) (w 0x42439f873d0e82 0x274c470853f0a8a 0x35d403883a31326 0x276c63f896300e2)) (q (w 0x27cc659478583ea 0x35044e54d758dda 0x1aac0e584890bf6 0x1fec65a82030ada) (w 0x1d045088a0b0eda 0x42439f873d0e86 0x7241f084009a83 0x80c21184210396))) (q (q (w 0x4243a1876d0f8a 0x1006038853f0a8a 0x33f46c5c8150405 0x18a431989cb0396) (w 0x10042b08d409b1f 0x264c4e9878511c2 0x258c37680711382 0x35d415e81f518fe)) (q (w 0x24544ea89a70a76 0x100601089db173e 0x35d42008d7313bd 0x1bb44ea89150a76) (w 0x100601089db173e 0x126c3a187c50845 0x5a443b87858212 0xd946a9838f07be)))) (q (q (q (w 0x142428a88c10976 0x163c33786b09a83 0x202c11e82370472 0x4943b94d919422) (w 0xa9c1c5878302be 0x122c2488d9106aa 0x1fec6a785650936 0x1cfc39e87410ea6)) (q (w 0x244c6a088e10212 0x27041d1899313a6 0x276c63f896300e2 0x27cc64f412583ea) (w 0xa9e37682bd0562 0x1a8443484030b95 0x35d4369861b0cfa 0xd5637689d5122a))) (q (q (w 0x1b543a9c67f098d 0x186c22d845f13e6 0xd542ac855b10d2 0x72c24489cb0cd2) (w 0x1fec10185650382 0x1bb43a187410eda 0x24544ea8d8f054e 0x27040928d410212)) (q (w 0x276c63f896300e2 0x27cc689412583ea 0x4944ef83671ae6 0x275448a86ed0802) (w 0x2e7c01089db134e 0x4961b28a888043 0x8021aac53110d1 0x2ad42c644018396))))) (q (q (q (q (w 0x31fe3b68204973f 0x1a3a64fc63510d1 0x11641f74d138dca 0x246a0c4c90996) (w 0x138c02b80f51b1f 0x1a2a6c9c4bb09ca 0x344c0104d958dca 0x36662e986909b2f)) (q (w 0xfba6cdc3df083d 0x1bc43474d9d801a 0x132c22c8d9c9b3f 0x19f42e24da18992) (w 0x1b9431986d31b47 0x19f42e14da58ba6 0x36943198b970da6 0x20726d2c6e50ba6))) (q (q (w 0xd2c55f4da78f3a 0x2c9c1d54abf8a2a 0x36a65068308964f 0x2de26d5cac3074d) (w 0x296c2b34dad870e 0x72c6c585b29b5f 0x1b745314d8b8b02 0x1a24364830e9b63)) (q (w 0x1a442f185b90b7e 0x364c27182db0d1e 0x16e60fa80ff0976 0x80c5bdcb7b0211) (w 0x846cb85b89b67 0x36d61ef8ad48b73 0x18c43294db797d2 0x36ee2fe865a9b73)))) (q (q (q (w 0x27442ac855b1b41 0x365e2dc8d970976 0x36da6dec7b90ad5 0x16e46cb84990a76) (w 0x11fc36d45b980e2 0x36de23a84ae9b2f 0x8ca6dfc5150acd 0x27ca6e0c2bd0562)) (q (w 0x1a0417d4d739ae6 0x371637f868e9b87 0x15aa6e3c6e90d1d 0xbfa6e4c10b13da) (w 0x202c2c64dcb86ca 0x1ea450583049b9b 0xeac6e8c6731b9f 0x196c5ac85689ba7))) (q (q (w 0x375e34b86aa9bab 0x18145abcb570761 0x9f40f64dd98692 0x161a6edc5c70b86) (w 0x72c5f045878bee 0x377e0e58d8c9bbb 0x2b6c6f0c2810c89 0x346c6d84de399e2)) (q (w 0x210e19988429bcb 0x2c8a6f3c4c307b5 0x2540aa4de98c72 0x37b631d86d49bd7) (w 0x37be30b85311451 0x17f432d8d091071 0x26944d484990536 0x1a3c03886e50dba)))))) (q (q (q (q (q (w 0x842dc899d12d6 0x37c664e8a888b73 0xbe26f9cb5505f1 0x1b746f84df58666) (w 0x37de37a868e9be3 0x1a3c01086e90b71 0x18408440218042 0x35ae1468d6a8b73)) (q (w 0x16326fcc38711c1 0x138a303c3e10c0e 0x116c1f74dfb87e2 0x37fe6a2856a9bfb) (w 0xe1c4f08dd1157d 0x38061c381609ba3 0x1dec38981d3060d 0x11ac23385ae9c07))) (q (q (w 0x209431744679bfe 0xf441e7841888d7 0x30c01580c09bff 0xa5614a83b09c0b) (w 0x138a703c5450ad5 0x17546684e098ab2 0x170c5cb85c499a3 0x38361a286ac9c17)) (q (w 0x16ec707c47f0819 0x11f4270840a9c23 0x33409844e180ae 0x38562a18b1e9c27) (w 0x27270bc49b0ad5 0xae06080c30056 0x1a3a04ec6f30d1d 0x13c0584e198dce)))) (q (q (q (w 0xd8c60e404f890a 0x1aea60ec6ef13e6 0x149c2674e1b8dee 0x387e30886ba9c3b) (w 0xd6c6538dc119b1 0x165c4aa4c5598aa 0x388e34384ca9c43 0x1962712cc37005e)) (q (w 0x3bc0894e279066 0x38ae23a840a9c53 0x1032716c633054d 0x12c5f64e2f809a) (w 0x38c624d886097db 0x452719c3f715b1 0x135a71ac3130096 0x2e7c3594e378ce2))) (q (q (w 0x135a5cfc3450bfa 0x38ee2b38e3994ae 0x139271ec6cd0629 0x197c19f4e3f81de) (w 0x2e1c31d8ca70786 0x39063388b1e8cbf 0x3152721c6e3170d 0x1ec08c4c558df2)) (q (w 0x391e50289e29c8b 0x38ea724c49f0cb5 0x11f42064e4b8a86 0x393e27384e51c9b) (w 0xfd42d74e518986 0x2d642b64e538c56 0x27cc1e24e558cb2 0x166c0de4e5798f6))))) (q (q (q (q (w 0x2ad43594e59806a 0x44c02481189cb7 0x4641df82fe9cbb 0x38ea72fc02f006a) (w 0x398e58f8e618ce2 0x6f2587cb0f0d65 0x1b02732c2fb16d6 0x30b44f14e678c3e)) (q (w 0x18540da85a0985b 0x39ae2a1856a9cd3 0x1a32736c5850b41 0x39c63728e6f8bb2) (w 0x167a739c07b021d 0x17ec73ac5cf0b0a 0x32161408c849cef 0x385671d86711c29))) (q (q (w 0x3ee16d80fb13e1 0x197a73cc6f11cdd 0x12243344e7b9ae6 0x39fe1fb84da9cfb) (w 0x7a43208ca918bd 0x3a0e02a81ee9d03 0x3a161b685351475 0x382a743c2870ca5)) (q (w 0x1a32744c5cf0b0a 0x324c3e74e8b8b9e 0x136c52785ae9d1b 0x347e2c08d1e9d1f) (w 0x2c92748ca4f0b65 0x2a5436c86d7190a 0x3a5637486d69d27 0x2fea74bc06d18dd)))) (q (q (q (w 0x300a5fdca05153a 0x5d466d4e9980da 0x3a6e1b78b4a99b7 0x163a74ec0f31831) (w 0x12dc71d4e9f8b02 0x3a8e285853d1d43 0x180c58d8a130d65 0x34ec1d84a138a22)) (q (w 0xc0a752c3491a77 0x1a22753c183030a 0xb7c6ae4ea98b0a 0x412755c2ff05f2) (w 0x18ec36c4ead81ba 0x3ac6256857a9d5f 0x1b62759c6330da5 0x3ade31c8eb58aae))) (q (q (w 0x3ae61ea83cf15fd 0x172a75dc36d0d85 0xf4439d4ebd8c7e 0xdb435f4ebf87aa) (w 0x3b0e0d882fe9d83 0x1af2762c5350d81 0x3b1e30f869b06d6 0x412764c4a30af9)) (q (w 0x11f42734a1f943e 0x287c26c4ecb89ca 0x3b3629a8a7a943f 0x812767c6dd19e1) (w 0x11642654ed18ed2 0x35b42644ed38992 0x262475f89209adb 0x3b562018a029d7f))))))))) (q (q (q (q (q (q (q (q (w 0xeba76bcdcf0755 0x18a42d74ed98532 0x3b7629485789db7 0x15ea33dcb050cf5) (w 0x14942674edf82da 0x3b8e373868a9dc3 0x1392772c4bb09c5 0x188a773c4e300ae)) (q (w 0xe1c1d74ee988b6 0x3bb625d8ee69dd7 0x57c777c7550f35 0x1682778c8f9070e) (w 0x1542734ef38c22 0x3bde0388ad89deb 0x3be63ef880b1a65 0x34ca77dc6210375))) (q (q (w 0xf3c1e8841916ca 0x3bfe70c89809dfb 0x28a470e85970d15 0x3c0e03681089e03) (w 0x37863698de10dad 0x86a782c2d105dd 0x17ec7624f0780f2 0x3c2e3ce88f89e13)) (q (w 0x3c360af8eef0609 0x3c3e4f08a6911f1 0x34a788c5290af5 0x3c4e07482df0986) (w 0x132278ac5550ae9 0x9cc3344f17897e 0x3c6e12c86249e33 0x3c7623b84790db1)))) (q (q (q (w 0x131c78fc67f0d75 0x15f2790c45108aa 0xd245974f2382e6 0x3c963478992965f) (w 0x1962793ce191325 0x1892794c29f093a 0x13047734f2b84ae 0x3cbe2eb86909e5b)) (q (w 0x1eb2790c4531e41 0xa6c32c4f3195a6 0x3cd641986569e67 0x37fa79bc34505d9) (w 0xf4c24c89e3140e 0x17742e78ebe9e73 0x1efc4058a9d1a66 0x234275fcdff0f82))) (q (q (w 0x3afc3484f3b8a86 0x260424c89530d4e 0x1b744cb49539e4e 0x3c924a9cf2512a6) (w 0x254c4c78ebf8dca 0x3c9604a80c492a7 0x11e43324f278956 0x254c4c94f3d8cda)) (q (w 0x3cfe0fa85e492a7 0x2ae407680e90799 0x159a55cc4bb09ca 0x10342714f418a86) (w 0x14e421a84fb1e87 0xdfc18b4f459da6 0x3d2626084e49e8f 0xc4a7a5c0ef1575))))) (q (q (q (q (w 0x3cec4c04f4d85c6 0x29927a7c1671e77 0x1a444c94f518a52 0x38d60758e349ea7) (w 0x38644c085431e71 0x132c25d897d11a2 0xa6c1d64f399312 0x3d5e3d983b09eab)) (q (w 0x3ce44c74f598536 0x264c7a985d9189e 0x3cee0b88f3a9e73 0x1aea7a9c6f714e5) (w 0x3d6e34d86110dbe 0x13727aec6dd0d1d 0xf444688f5f8a86 0x34cc4048a0507a6))) (q (q (w 0x3ce64c98f391eba 0x264a7b0c6f10d19 0x3afe79c898f1d7e 0x25f279cc3990629) (w 0x3afe77f8ebf17d2 0x28a277fc527098d 0x3d962938f638dc2 0x45275fcebf1325)) (q (w 0x3d3c4be4f67805e 0x14ec28a8ab9115e 0x1ff4089856b0ada 0x260424c8dff0f8a) (w 0x3b4a55cc9931c32 0x7ac1f783cd097e 0xf440e085b31312 0xf3675f895307aa)))) (q (q (q (w 0x37fe1e983d11ebd 0x37fc36684e512f9 0xc5470c898111a2 0x281454e83cd1546) (w 0x264c3478d331012 0x1a9c75f89531ece 0x17408a43cd9572 0xf4442387c1083e)) (q (w 0x177c3484ab9879e 0x24846ffc9931a67 0x2ae61e6898f1572 0x2dac01a8dff0379) (w 0x2ae449d82db05f6 0xf344c78ebf12a6 0x37144c94ab98b12 0xd14544893a9bff))) (q (q (w 0x259a7a7c33312a6 0x263c55c8f4f1bfe 0x39c44c94ab9879a 0xf344c78ab9130a) (w 0x265c7ae8992879b 0x3be426c43cd879a 0xf44699898f0dba 0xfb4077897d07a6)) (q (w 0x3afc47b83cd1162 0x2ae64c989530d1e 0x107c79d806f10cd 0x20445028b3109b6) (w 0x2ae44908eb91012 0x261457c81191276 0x25f46ae83ed005e 0x3bc07580e71162)))))) (q (q (q (q (q (w 0xf3c47b83d1079a 0x3d821e6cebf12a6 0x155c6b743cf8ba6 0x23de3b081d890cf) (w 0x2be22dbc1c10b6d 0xd141d549858362 0x10b42508de89573 0x28941834d6f8dd6)) (q (w 0x13942048de69bd3 0xaa45364de789d2 0x37fe01a81ba94db 0x75275cc59f049e) (w 0x3afe2d785b304d2 0x3be61b686f90d85 0x3400980170fe9 0x12fc38b47f59132))) (q (q (w 0x3d3e54a8b869e77 0x28145058a250609 0x95c19182329ebf 0xbba7b0c6bf0d76) (w 0x1304704484d909a 0x3da631085a49c13 0x1c4c3ad8d250345 0x1aca7b5c77b0eee)) (q (w 0x121c32242418482 0x9041764f6d8506 0x9065088a8f069e 0x163a629c68118a5) (w 0x61479b4f6f8bfa 0x1ea41d44f378302 0x29d61c38a749ee3 0x136a47fce1911fd)))) (q (q (q (w 0x3dce1fb8c99149e 0x3dd628a834b163d 0x3dde0bf890b1be1 0xc3a6c3cd870209) (w 0x2dec69c4f79952a 0x5fc7bc4d3980e2 0x1c227bcc2db1216 0x78c3d38a6b0b0e)) (q (w 0x6bc7bc805503b6 0x5fc69c88e5130a 0xb6c57c8b6b05f2 0x1c41fb89fe8e13) (w 0x2d4c5aa8bdc8f4f 0x32247bb890b02fe 0xbe438489f105b6 0xfdc2d9470985b6))) (q (q (w 0x240a4c2c1870306 0x261448385cf1ede 0x1fe43fb880b153a 0x12640c381811cd6) (w 0x3bc5b58c9494d7 0x21fc16d890b02fe 0x29ac47d417f8e12 0x1b94487869102fe)) (q (w 0x23147bb89170d1e 0x3124619417f91fe 0x5fe0bf89128e13 0xcc40f080cd01ed) (w 0x14ec26b4331861e 0x23fe0f48c2e90ff 0x341a485c5fb0b1d 0x1a1c17d4a6b8536))))) (q (q (q (q (w 0x30ce284856c985f 0x31262e98985120d 0x2312644c633170d 0x244a462cea7070e) (w 0x1e744624d398d1e 0x34e436e89129d4f 0x29ae53588e49a73 0x17f42c78ea71025)) (q (w 0x61c0c085dd1206 0x34e448b817f11da 0x282c4624d398d22 0x239414d8d070ece) (w 0x5fe0bf88ed1a72 0x5fe0bf8d13121d 0x5fc462cdc711e1 0x23b637488f082ff))) (q (q (w 0x244a683c5150ad9 0x126c2b6417f82fe 0x1bb43198b3e9a73 0x2d4c4f98c389d4f) (w 0x102a61cce5718f6 0x395e2e28c7b88fe 0x3cdc4788dc71225 0x3dbe0bf88e9151e)) (q (w 0x240c69585fd121d 0x23a2695c5dd0bbe 0x24327bbc17f1e6e 0x2a3c7bb490d9cae) (w 0x31266248d949ef3 0x23944818b6711d9 0x261448385cf0bae 0x23a40c1868f0d22)))) (q (q (q (w 0x3dbc40b876902fe 0x312448748ed9226 0x244c7b7881711da 0x26163198e0a91db) (w 0x2a6a624c2e1061d 0x9643114a9b8666 0x1bd43494f6f88c2 0x23b47ae89169ef7)) (q (w 0x3df60b783c891db 0x15fa7bfc63b194d 0x23b44894f8188ee 0x3e0e1cc8e4291db) (w 0x26127c2c24d0c45 0x104c2d949858ba6 0x1db440782010b22 0x60c3c3878d153a))) (q (q (w 0x228a0c1c1870302 0xbb448b8343150e 0x240c48381831e6e 0x1b9434585d90ba6) (w 0x5fc4748181030a 0x5fe47688fb0976 0x5fe0bf8d3311c9 0x5fe0bf8dc511e1)) (q (w 0x6067ae8f77122d 0x1e344078d2b14d5 0x243c7bc87690302 0x23147ae891702fe) (w 0x1864361417f8d22 0x5c4256857c8303 0x61625d8ca28307 0x1b5a0c3c36d0a6d))))))) (q (q (q (q (q (q (w 0x5fc48948a38d2a 0xf361e6888a82ff 0x160a3e5c3d50f95 0x118478d43d587aa) (w 0x160e3718ec688c3 0x61a445c6df1911 0x1bac66341878df2 0x239625d8eca918b)) (q (w 0x260a474c51f1435 0x3c72848ed8d36 0x23ee34d8de491e3 0x20d2481c4371add) (w 0x1b8466748358dd6 0x243e2f58d0a920f 0x35ca489c6ed1871 0x1bec66d49178dda))) (q (q (w 0x29ae11b8d569307 0x39ea61cc2971bb1 0x1b8c32f4c898dda 0x331e25f8d8e8cbf) (w 0x3a0247dc6dd11f5 0x6a46a54ccf873e 0x5fc06d8d2099b7 0x14d45138a809a17)) (q (w 0x2a060388adc944f 0xb4456ec79d060d 0x1c843b34d218396 0x1642695c1cb05a2) (w 0x80469088130826 0x16040e585b31a56 0x67c1784d218332 0x355e3708ada9a57)))) (q (q (q (w 0x37a26b7c6eb1d61 0x13626b9ca0b140a 0x37161fb8d8f8972 0x3b4c01a859b07dd) (w 0x17f45874dd98996 0x1e41ed4de58932 0x624343802d10be 0x16be1fb85ae9bd3)) (q (w 0xdc43614e518b02 0x15540c14e7b8c32 0x75601e81d49d03 0x2c6c758cce90ff1) (w 0x1fcc2a54ec78bfa 0xfdc26c454b8ee6 0xf842ff858c8fe7 0x13042754f1b8cea))) (q (q (w 0x3cde16c83068983 0x69a7bbc2690c61 0x5cc08c41a7846e 0x2d4c0ef8f449ef3) (w 0xeec21d8c8d0426 0x46426481151ada 0xb6c03f80070016 0x6bc17f836506ce)) (q (w 0x13327a2ccc10d0e 0x10bc21c83d70a72 0x37a60c48de90873 0x2372362c6c50d11) (w 0x295c26d48dd8a86 0x12f4321855c94af 0x3e1e34486d50dae 0x31027c4c1dd0425))))) (q (q (q (q (w 0x262c6634af795ee 0x3e2e1df868e9317 0xbe47c6c6871a81 0x396c74f4ec39d86) (w 0x1a0c25d8f869cb7 0x27541198dd90cfe 0x4641d983bf1f16 0x6241ab83630422)) (q (w 0xece7a28ec305ea 0x3d1410d8f071bd1 0x37a60d8836506ce 0x3c1e1dd820d0231) (w 0x3c1c0d88cc71bd1 0x1a4c66389949bd3 0x46408a83bf00aa 0x6c41d98de9040e))) (q (q (w 0x8ca1d9cf451d86 0x10ec03c8a6d1f12 0x1a1c16f8d6d0872 0xd941d982fb031a) (w 0x3b0c1b1836706ae 0x17d460943b39e8a 0x15e2609c5cb0873 0x1b7456d4de99f02)) (q (w 0x3c1e2aa84ea9d87 0x14b6253852d0af5 0x3d1612e82690cb1 0x13a27c0c80b104d) (w 0x13a27c3c05500b2 0x29da7c4c049009a 0x16442c784490c02 0x151c26b4f8b82fe)))) (q (q (q (w 0x3e4634184cc9f1f 0x3e4e2b584430acd 0x215a602c17f1809 0x5fc56f485782fe) (w 0x1c1e0bf870695bf 0x1c52385c17f0e15 0x5fc386471582fe 0x1c4e0bf87128e1b)) (q (w 0x2f223bdc17f0ef5 0x5fc3be4bc982fe 0x1dde0bf87768efb 0x1cca391c17f0e45) (w 0x5fc649473382fe 0x29de0bf8a769927 0x35326bdc17f1af5 0x5fc0024d4d82fe))) (q (q (w 0x125e0bf8496800b 0x380a111c17f0445 0x5fc7464e0382fe 0x21360bf884c9d1b) (w 0x15720bfc17f1ed5 0x122c53b4f6b89f6 0x3e5e2ee86909f2b 0x3e6653b83e10b19)) (q (w 0x3e6e389876303ad 0x1dea3bac7750fdd 0xfec2d947ef8e26 0x3e7e50b83129f3b) (w 0x3e864ce81991249 0x84a7d1c0810425 0x4c40a94fa58382 0x3ea600480311f4f)))))) (q (q (q (q (q (w 0x3eae0d187130eb9 0x19627d6cec312c9 0x4c4004faf8932 0x3ec64d88017001a) (w 0x35ea7d9c7150855 0x3ed61d583b10702 0x3ede24583f30831 0xf1a612cc211849)) (q (w 0x1a3c44e4fb982d2 0x28ac4434fbb8dc6 0xbc27dec37f0732 0x3f061688fbf8332) (w 0x8527bfcf7f1c85 0x5527e1c21b005a 0x16327e2c25904ae 0x3bc1884c299852))) (q (q (w 0x1fac28c4fc78d0e 0x947d54fc98e6a 0x2ea7d5c2ed05de 0x3f2e03d8cf7011e) (w 0x3f36112822f06ed 0x3f3e2a0853d0f9d 0xc544c881db1615 0x3f4654a86da9617)) (q (w 0x310a7e9ca6913c1 0x35545fb8c438382 0x29da7eac5f70bea 0x17342e24fd7867a) (w 0x3f6e0cc82049fb3 0x3f762e280590b85 0x2bea7efc0ef0625 0x12ec7a14fe18396)))) (q (q (q (w 0x181453b4fe39dda 0x3f9e33b85ae9fcb 0xc427f4c6e90da9 0x1062741c30f1d06) (w 0x14245f14feb87ee 0x1dc45698fd49fdb 0x20c632d88391062 0xb441028ac105d9)) (q (w 0xfc426d4ac18332 0x17f43294fd58b96 0x3fc65cd83069fdf 0x37fe2d08dff0b3d) (w 0xda3e6c4b90f99 0x16927f9c08d07da 0xb6c7324ff587da 0x3fe616d830e9fef))) (q (q (w 0x8fe11f82430b1d 0x90e16982d515bd 0xbb27fdc0711b19 0xd2453b4ffd832e) (w 0x30b61fb8c2c9fff 0x276262cc3ff18b1 0x177436e89bd0bfa 0x375628a8dd4a003)) (q (w 0x6860d0875b0eed 0x812801c0ef0629 0x38bc088500580e2 0x16477a4e2f89ce) (w 0x281454e8c2c9deb 0x40263be882aa00f 0x29da805c0590819 0xbac1d8500d8c5a))))) (q (q (q (q (w 0x282c14d8f70a01f 0x3a7c54f8d209ee3 0x34862fe8a9f8332 0x1fca559cab31455) (w 0x1c4c3b15011940a 0x6441794ebf9d7e 0x405634384c8a027 0x1f1c40d501785f2)) (q (w 0x278c33a85ae8f8f 0x406e53885aea033 0x28543fb86711c8d 0x237624c88dd0ac6) (w 0x2d962c68b650831 0x2374723c509099d 0x16041fb8b6507be 0x23764de89d10932))) (q (q (w 0x34fc80ec69714ed 0xa5c2638509142a 0x196c1ef862b0c5a 0x20cc303858d0ca2) (w 0x1fe43fe880b1422 0x12ec7f1853b0ad6 0x16044c685e9086e 0x23744d18499138e)) (q (w 0x3d7480089b113b2 0x271c6e389750dce 0x27442ee89bd0bae 0x1a44497868f0bbe) (w 0x17a668989d0886f 0x2a2a46ecdaf0761 0x2e1c761837f0a76 0x17f4418492f8dba)))) (q (q (q (w 0x191c0fa85890bc6 0x1dc40c882049063 0x15ac1ef88030b4a 0x17de2fb85f315aa) (w 0x20cc6aa85ad1f5d 0xebc3d687af15a6 0x14ec36d837f1ff6 0x26f42e789c70bee)) (q (w 0x17e449789d91062 0x126414d86910bea 0x25d421b80710bd2 0x3ea40de48319b8e) (w 0xd2c28488bd05fe 0x33945ad89490666 0x24bc4ec85fd111a 0x10ec11885f50456))) (q (q (w 0x25d421b829b03ea 0x16242f484991b8e 0x14ec1998a5e8457 0x2e1c7618a6306fe) (w 0xa6c2f985f50dba 0x12646e38975086e 0x58c08c42318bd2 0xd2c43988bd0877)) (q (w 0x17dc1d8805d00de 0x20c444c84370536 0x8c44ec822b137a 0x12642b588030f66) (w 0x8c62f48dc712ea 0x268c1fb8acf099d 0x1ffc2b685090282 0xebc3d687b115a6)))))))) (q (q (q (q (q (q (q (w 0x8c429d86db06fe 0x10dc14d85f50bf2 0x17a424c8dc712ea 0x8ac4de85cf138e) (w 0x17fc53b422b8d22 0x38644d842318c02 0x2e741d7422b8456 0x17a66c483b0886f)) (q (w 0xbb22f9c4930cb5 0x66417645f594a2 0xec456182048bef 0x180659a8b1a8bf3) (w 0xbb2029c0530819 0x1c8c40f483185a6 0x21ce3898d7a903f 0x22660ca82910409))) (q (q (w 0x124421184470ad9 0x1843858782917b 0x108a497c2a500ce 0x724386494980e2) (w 0x13b435541c98eee 0x142c67c49758d2e 0x1c324c6c5670ad6 0x1a6480e49a380ca)) (q (w 0x1a6419e86ac9363 0x2d924e3ca77137b 0xa5c1d449d187c2 0xf47f849d98692) (w 0x1ccc3af4a51807e 0x2b0e37786d89517 0x2752545ca8b03ad 0x12b4334422b8456)))) (q (q (q (w 0x2b5633785b093ab 0x2cd62a18a2511f1 0x38a6aac26d0cb1 0x3162071c7070e6e) (w 0x7dc176473783a6 0x1e743c883a915f6 0x12642b141f78f66 0x81412e81d898b3)) (q (w 0x10c1004d898402 0xd9c37d8cf29b5f 0x3fc60e085c69f53 0x273a7fdc6990d59) (w 0xa6c10150018ca2 0x8040d38202a03b 0x407e14f865a834f 0x40861a0819d05e5))) (q (q (w 0xb6c189818b1929 0x408e16d8b6b0456 0x339a812c2d70ef5 0xce47fd4ce786ca) (w 0x409e47b87769ff7 0x339a7ddcfbb113d 0xe641884ce782ca 0x40ae0f585c6a053)) (q (w 0xe4c1cb818b0465 0x40b611583110626 0x40be00d80250409 0x40c62f885ef1075) (w 0x40ce0c9834105e5 0xa2c10182690ca9 0x17343198caa8cab 0xa4c1458776a06b))))) (q (q (q (q (w 0x20c619e8830a06f 0x40e61c183890eed 0xfdc215876503b1 0xfc6d741d987e6) (w 0xe64693403f89b2 0x6340c5830e8ecb 0x64c1a682f29b5f 0x16143198fd8a077)) (q (w 0x40f61cc86d69fb3 0x1f5281fc33314dd 0x19046ab504181d6 0x41162e6859ea087) (w 0x8ac0b98c1d0789 0x4ee09d83aa983b 0x27ca822c5852089 0x8ac11949f38456))) (q (q (w 0x2bc61158af08467 0x2bf259fc22b167d 0x8ac5aa4afd8456 0x2b861158ae096ab) (w 0x30825a9c22b16a5 0x8ac5914c218456 0x30ee1158c3a9647 0x2a3263cc22b18f1)) (q (w 0x8ac54a4a8d8456 0x329e1158ca6952b 0x3272571c22b15c5 0x8ac64a4c9d8456) (w 0x2ff61158bfc992b 0x324c8c22b1321 0x8ac62d400d8456 0x2ffe1158bfe98b7)))) (q (q (q (w 0x33da541c22b1505 0x8ac0094cf78456 0x5e11580168027 0x3682153c22b054d) (w 0x8ac6ba4da18456 0x36761158d9c9aeb 0x32226f9c22b1be5 0x8ac32f4c898456)) (q (w 0x37061158dc08cbf 0x244a6f8c22b1be1 0x8ac48b49138456 0x38b61158e2c922f) (w 0x2c4262ac22b18a9 0x8ac7494b118456 0x260e11589829d27 0x3d3a7b0c22b1ec1))) (q (q (w 0x8ac5364f4f8456 0x3a9e1158ea694db 0x3f42612c22b1849 0x8ac7e54fd18456) (w 0x3dfe1158f7e9f97 0x20ea115c22b1615 0xa2c32d483b85ae 0x20ea585c6510c62)) (q (w 0x5cc45a483b8d32 0x1c0c63c504782ca 0x412614383c098f3 0x196a825c00d1009) (w 0xe143bd504d8536 0x29dc1c5854aa09f 0x5c00987e8a0a3 0x19f43695053801a)))))) (q (q (q (q (q (w 0x1bbc37689b2a0ab 0x41661b189f2a0af 0x412e00b80132095 0xf141e582b513e5) (w 0x226044844ea0b7 0x113e00680170f79 0x41764f98a6d0791 0x29b2224c4490ca1)) (q (w 0x417e1e583c50726 0xd6c6538a6d19b1 0xb745f84cd9a0be 0x8cc1708330a0bf) (w 0xd14359422b8456 0x418633982ec8663 0x418e19a83410ef5 0x2b8a832d0610d5d))) (q (q (w 0xfe426c50678c76 0x41ae31486d8a0d3 0x4172836c5fd0b25 0x1bbc82d835906d2) (w 0x1b8457e8a4286b3 0x1d663ac81a2a0bb 0x2222837c1b1168d 0xad41154fbb9f76)) (q (w 0x8ae1cc83c30552 0x1572838c47f0da5 0x41ce6788b870906 0x13e283ac24f0d85) (w 0x41044b244f98d2e 0xd040ce82eca083 0x3ddc1c28afaa0ef 0xae43324afb8c62)))) (q (q (q (w 0x113a7bbc5d50c66 0xe4c119444f8026 0x41e613281d68727 0xe4a83dcf371a1a) (w 0x176c0df4393872e 0x15ea83ec2130436 0x1c0c588507f8942 0x3f0c0df8214a103)) (q (w 0x420e12982329f87 0x1062824c37f2091 0x293c64c50858886 0x395c2e350878fe6) (w 0x3d82844c5d71caf 0x2d6432c508b873e 0x423e2a188e0a11b 0x2f72848c8ef1929))) (q (q (w 0x290a849c2f915c6 0x175c3454a438dba 0x18de31b85c4a12b 0x425e25184a910d1) (w 0x136284ccbfb1059 0x12b42bf4e919d22 0x38ae715866aa137 0x265284ec63d0cd1)) (q (w 0x1bdc70f509f8096 0x428e30f8232a143 0x2f3a852c1690781 0x1e43ea4b5196a2) (w 0x116c31250a780fe 0x42ae2d190a98b42 0x20e2856cb5505fd 0x293c72850af8f66))))) (q (q (q (q (w 0x42ce2fe8b64a163 0x1ba44b850b58932 0x18b40e885b0a16f 0x3f963018fe4a173) (w 0xeba637cad318dd 0xa7c21b50bba15e 0xa3c1d750bd80da 0x43060308caca17f)) (q (w 0x355a861cc8d1ecd 0x155c4344d578c7e 0x32bc10b50c58aa2 0xfe47d94caf835a) (w 0x15b452d83b0a18f 0x432e5b18104a193 0xf62858d0b113c5 0x9c40f950cd984e))) (q (q (w 0x434610e8219219f 0x88a869c1c1060d 0x28ac18390d584ca 0x182e40f860aa1af) (w 0x207e24c8bd313c5 0x2f4e32883df1ced 0x15fa73bc49f0ad9 0x39c18950d9894e)) (q (w 0x43561a790d4a1b7 0xf2a1acc16d06b1 0x3f3a86ec1651842 0xff47d950df8ec2) (w 0x1c7c1d44fb387fe 0x438e3e18650a1c3 0x2932872c8330cb5 0xa5c1d850e78d4e)))) (q (q (q (w 0x43ae23c8868a1d3 0x413a724c29f1c91 0x14bc82e504f8702 0x43b61998154a0bb) (w 0x1d92877cf571071 0x1a6c11550f18a76 0x291e52385628457 0x1afa879c73d0209)) (q (w 0x2d642b550f595fa 0x2cac26b4b598ca2 0x2a0e1398a829657 0x27ca3b5c76b0409) (w 0x43de36b85838b06 0x27aa330c661054d 0x120c67849eb80de 0x376a87cc69b0daa))) (q (q (w 0x20cc7d74c7b98f6 0xfc40e08c0ca1f7 0x8143b09036a1fb 0x2cf474150ff9b12) (w 0x40ec42b4b3d861e 0x40ee27d904a90af 0x2a6e1798a9b104d 0x41a880c61913e5)) (q (w 0x4404531510396c6 0x13ec43451059116 0x298c51d845f220f 0x390c87c8641194e) (w 0x44043324cf199e2 0x440671686331116 0x442654c8a6d0435 0xdac4f986411c85))))))) (q (q (q (q (q (q (w 0x6644e04e43994e 0x336e66d8392a217 0x3f0a886c0490105 0x2d8c1794fc383b6) (w 0x3dde30c8f76a21f 0x1992888c6190465 0x3d3a889c6190496 0x2bf41ba91158c76)) (q (w 0x445e4078e9e86eb 0x2a5431c91070dad 0x1afc30c86171e9e 0x1b7c34d891514c6) (w 0x37fc12485a0a20f 0x39b62e68e6c9bff 0x2e1a88cc6411e9d 0x150c46f46458c8a))) (q (q (w 0x428e34f90a2a237 0x43e447d903b0d7d 0xec41bf83331d9e 0x372247dc69b075e) (w 0xb4c53b503b80e2 0x1afc85186c2a23b 0x43e432250a395fa 0x447e24c903a8c8b)) (q (w 0x17a2890c5fb2099 0x41d45bb512380e2 0x406c4e2461f8c3e 0x17be2f685ef1a0a) (w 0x4132093c4f7024d 0xa3c83144f793ee 0x406e7af873c9a0b 0x40bc599cb3319d5)))) (q (q (q (w 0x190447f502f8036 0xe2447b903891ff 0x4036315900c91ef 0x8141a0803d11ed) (w 0x1dc41d883af16ce 0x23de0cc829b0f66 0xbb252eca5d0761 0xa6c5c050758326)) (q (w 0x449e31f8a18a24b 0x320a260c5590981 0x1b84433512985b6 0x3a063758e8090cf) (w 0x3e3a24bc23d092d 0x5b48404f8f896e 0x44063769100a103 0x3f2a1bac6df06e9))) (q (q (w 0x1bbc60e4fcb8016 0x417e16d905e983b 0x8c27f2c5eb1fc9 0xf447d942318bd6) (w 0x40362f6900c9f67 0x41ea849cca12125 0x1b8c115507b8006 0x7661fc81d88457)) (q (w 0x405a7c5c7291f15 0x3f2a80bc3730a6a 0xf440ec4fcb82de 0x44ae23a85c283b3) (w 0x1afc361869f2221 0x44461e7894a8d3f 0x445c3c6512d928a 0x1af47c283caa22f))))) (q (q (q (q (w 0x44be6af89329f0b 0x3d3a898cda70b65 0x1b7c48a910720ce 0x346c53150679afe) (w 0x298c67a90829a37 0x298e6438c9d05ee 0x18c2643c7210e79 0xb6c5314cf5a012)) (q (w 0x3e961438fa494c7 0x3a46748867716f9 0x812841c1cb1129 0x9e47ec4b339666) (w 0x2dac84851339116 0x424648a82db2252 0x16142e7863f1c15 0x1f960e587e4a26b))) (q (q (w 0x44de1d78f5f0f51 0x28143a08a510211 0xa3c3be51399416 0x1af289ec2972277) (w 0x18cc54a86192226 0x444e34d86df1116 0x3ae62c28eb91cd9 0x1b7c4458f771529)) (q (w 0x3ddc0c78cd09eef 0x2b8c68b823299a3 0x63c31985c49a2f 0x2d843454f778316) (w 0x28865108104a27f 0x209c45e8335092d 0x202c3e2880305e6 0x1d0c3a38289151e)))) (q (q (q (w 0x6640858d670e7e 0x6645c5433580e2 0x25045c5c071104f 0x2a6a8a0c9271356) (w 0x2a6e0cc8a8f1016 0x2a6c8a1c73f0209 0x1bdc8a3c527228b 0x24cc4e08335136a)) (q (w 0x1a9c88985d3129a 0xf3c48a51498c8e 0xf3c44e5149a292 0xf3c4b15149a292) (w 0x432c1785149a292 0x12e4510514b85aa 0x27ee4fd8104a29b 0x26fa7c0ca8f1f01))) (q (q (w 0x1c46b34335866a 0x23628a7c29b0332 0x453c24c903b0a86 0x200c3a38104a2a3) (w 0x454c73588c8a2a7 0x3d4446051558932 0x1a2a8abc3330686 0x276c4d991598de6)) (q (w 0x24cc8ac8926a2b7 0x1a9c8a88334a2bb 0x457c8aa8930a2bf 0x200c34d8a6ea2bf) (w 0xccc3a187471066 0x1c424c91250216 0x457c4a5891b0536 0x26cc379914694df)))))) (q (q (q (q (q (w 0x453e8a79147937e 0x1d143d88ce114c9 0x338629380710216 0x451c14d914f1356) (w 0x26d48ab8a96a28f 0x29bc8a389c113b6 0x249c379897ea28f 0x451e53791471266)) (q (w 0x246c4a0829b19c1 0x452453791471296 0x21ec29a8a4294df 0x226c54b83330686) (w 0x227444288831126 0x29da521d14914de 0x143489183190512 0x187c45f83330466))) (q (q (w 0x122c28490a30d7e 0x446c81d85671f26 0x40cc5b0869b11fe 0x1cfc3a38a8f1006) (w 0x24444b080710216 0x1614353898f139e 0x43f45fa4a6f8b9e 0x29bc54bc29b16e6)) (q (w 0xfc46cd4a6f879e 0x6443e28c0d0b46 0x2fd46b387430382 0x1c42e785850216) (w 0x29bc1e7915b0536 0x2c02537ca430b9e 0x17348894ce1897a 0x13b40ec4d9b922a)))) (q (q (q (w 0x2c6c45e903b1e8a 0xa6c5b9849917ea 0x20cc4018d9b13b6 0x42c3a187470f8a) (w 0x366e4b189d300e2 0x17343088eb91ea5 0x1ec48ab83b09d73 0x276c14d912f0e8a)) (q (w 0x366c4da85271d72 0x113a537ca4314de 0x113a6cdc51f0a62 0x187c30e823319c2) (w 0x44d436e8d9b0d76 0x24742e7869b11fe 0x1614537893311ce 0x2a5c4a5461f9486))) (q (q (w 0x173c8ac83cf1282 0x290c30f894d1236 0x1ffc735887c8c3f 0x12643148659106e) (w 0x224444d8e890536 0x220c2e79159079e 0x187e521861f113a 0x28fa521d08d0ad5)) (q (w 0x254251fc68b0d4e 0x3dec4bb88f32226 0x15ac29e81d894df 0x200c2ff8ba71692) (w 0xa2c7c0876d0f8a 0x359c39f87430e8e 0x1c424c81990216 0x2c6a54bc97312de))))) (q (q (q (q (w 0x1d1c54d88030a12 0x33867bd8a969537 0x29ba6cdc0710e1d 0x3dec49c4a6f99c2) (w 0x97424b4a6f94de 0xbc45d388bd05a6 0x3e043b687c51006 0x1cfc3a18747151e)) (q (w 0x664038810b1ace 0x338635389bf092f 0x15aa75cc39921f1 0x42c3a3880321e2) (w 0x42a819c0710932 0x256c0388d9b1536 0x338454b86f52066 0x12645df8dc8952f))) (q (q (w 0x174c54b894b00e2 0x1a2a537c61f14de 0x26ca51bc6a7146e 0xfc87f4a97813a) (w 0x1cf43a18a050eda 0x4504085867905a6 0x26ac4d7819900e2 0x250201fca97013a)) (q (w 0x174c01f8a97813a 0x187c2d48a6f146e 0x150c8a9856a807f 0x24c48aa892694df) (w 0x233a54dc3cf013a 0x28dc4bb849914de 0x173c1e78f7b0b9e 0xfe30f8a9b007e)))) (q (q (q (w 0xbcc2fd8333067d 0x200c3fc87911f02 0x3aea51bc1990ad6 0x390c51d4a6f8a6a) (w 0x224c8788a369537 0x226c44884990b9e 0x1bd41e7809d0d1a 0x221444188871112)) (q (w 0x125a01fc61f007e 0xf9c64f44978d4e 0x167c6ff866511d2 0x28de2c285cd0c22) (w 0x276c51b84971381 0x125e499889d129a 0x423c44e911f1265 0xfc30f90e7092e))) (q (q (w 0x25e448a8a9a892f 0xfc24b89b50a4e 0x24f4514403f8c3e 0x337443d44978d36) (w 0x24f60f482328c3f 0x28de28f85310fe9 0x34141d74c9f9d72 0x65c6c44cdd8756)) (q (w 0xf1454183ca99c3 0x238424c8e6a9507 0x1d1c4018cd113b6 0x334601f8f2f020a) (w 0x28821aac51f06a9 0x8ca682c2ef0cf2 0x3cbc4da4d8984e6 0x4252668c03f19a2)))))))))) (q (q (q (q (q (q (q (w 0x33444b18d9b8dba 0x1bcc84a4cd1807e 0x1cfc5478d049b93 0x78c4864d05820a) (w 0x1b5c29d8d04921b 0xccc6c3837f0d36 0x37244a68979154a 0x334601f8cd10dc2)) (q (w 0x8aa6ffc6f52129 0x8ae6ff891509a2 0x3f0c03b85851219 0x329c1dd81792212) (w 0x8ac1b6836b06b6 0x37fc48a81e319b2 0xe8c3538a4d09a2 0x17fc7c78e8c8457))) (q (q (w 0xb0410981910b26 0x1b4033841310ee 0x202c502810300ba 0x1fe43fb83f30e8e) (w 0x12642b58ba91006 0x17542e889db1382 0x26d447085430456 0x37fc4c989d303c6)) (q (w 0x104e2938a9a8457 0x8ae6ff89150456 0x33441158dff12c5 0x6cc5cc422b807e) (w 0x125c88c490d8b0a 0x334629386e120ba 0x1dea0a3c1470175 0x1e7a75dc337068e)))) (q (q (q (w 0x1e7e2ff83e10926 0x3dee19d834d0ef5 0x324c25b8f1b0f9d 0x11441f74fc389ae) (w 0xa3614683aea067 0xfc1158f2f1139 0x8ae2eb88e0807f 0x8ae115915911c1)) (q (w 0x8aa6e4cdc912f1 0x41439e8a0b11f2 0x2702115c2d11b92 0x37262e886510462) (w 0xa1c1d290130429 0xec466b8656a027 0x1b6c3148dc92026 0x15ac276853b0a82))) (q (q (w 0x222c4ed84991636 0xc044a989b50d36 0x1d0c419873f151e 0x1d1c40187450f62) (w 0x28ac1c2838106fe 0x1cf450583070382 0xfc168822b020a 0xfe4223841a8caf)) (q (w 0x1d8424881d70ada 0x14f42a0877714ee 0xbcc11b83b09b93 0x372464943418682) (w 0x1d840eb800114a2 0x75e18089530eee 0x3b3c4e7853b1619 0x16a41a081d71116))))) (q (q (q (q (w 0xe041bf82d1060e 0x23e446b8a2b070a 0x200c32b81d785a2 0x282c50287c50f62) (w 0x1d0c3a28747151e 0x7d4082873f0e7a 0x25da32bc03f0456 0x1b5c445853b161a)) (q (w 0x282c4018a2b06fe 0x1a6c082873d0e8e 0x8ac32b8a4d12da 0x2382115c03f0d4e) (w 0x283a32bc2d111f2 0x2a6c1aa90f906fe 0xe8c6ff8915149a 0x8ae01f86a70456))) (q (q (w 0x2532528c3871565 0x357a115c22b1b36 0x195c499879b0e8a 0x23e446b465792f2) (w 0xb4439e8a0b161b 0x40fa6cdc9271abe 0xa6c89284990d36 0x292c35385cf066a)) (q (w 0x1cfc54783cf03ae 0x1d0c41987c5140a 0x1d1c40187450f62 0x366c082873d1416) (w 0x8ac01f8657013a 0x30347df896e83af 0xc1c5a481c107e2 0x1d0c5478a0b0f8a)))) (q (q (q (w 0xb446af873f0e7a 0x75c48f896d12ee 0xfc32b83cf013a 0x293467841d78456) (w 0x1cf45058a2b06fe 0x41448a83a30d4e 0x104a19ac1d7007e 0x241454d465791ce)) (q (w 0x3efc37a85271d16 0x8ac39f8a8f0cae 0x75c19a803f05a2 0x27b458d4657820a) (w 0x44144988cf1820a 0x249c54d8e430a12 0x1dda6cdc6f511ce 0x65c4dd8dc99926))) (q (q (w 0xbc4606831b0326 0x14ec26d83f105de 0xdfc0e082651d9e 0x28147df8a2b060e) (w 0x1cfc39e8a8f1416 0xc044a98d9b1abe 0x75c01f82d10456 0x23ea0ebc657066a)) (q (w 0x4143a286dd0f62 0x16a449c912d0536 0x8ac0eb891b129a 0x75e0eb894d1bee) (w 0x28da115c8f910f9 0xc6e7de8a9b21f2 0x187a19ac1d71139 0x43d230fc3330686)))))) (q (q (q (q (q (w 0x282c11546578a6a 0x222430f82ef0f0e 0x1b7434d888505a2 0xfe0eb8335007e) (w 0x158c4498f810ff1 0x1fd42fd8499226a 0x147c29886bd1136 0x390c88288830a12)) (q (w 0x2b2401f8dff1536 0x274448869b0dba 0x75c4428881066a 0x75e06e88c0807f) (w 0xf5a19ac2990409 0xf9c21e8013002e 0xf6c26648fb87da 0x10841f090c6946f))) (q (q (w 0xf4c26a4d9b8846 0xfe44fe43d187a2 0x5b454143d380c2 0x3b3e3db83e49507) (w 0x5fe0cc819302fd 0x2a0e1b686fb1505 0x3e063798e8b12fd 0x1ec47ded00f0409)) (q (w 0x4243a187450eda 0xf3c7c0500f8536 0x404e1ef8b429f03 0x23ea668c91519a1) (w 0xa5c81c503b897a 0x230466889b4a07f 0x33464b1803f01ba 0x104e45284131169)))) (q (q (q (w 0xc044a982d102fd 0x42361bf8a2a82ff 0x2e1c463864120b9 0x25e4559837f070e) (w 0x26d47a886e10666 0x3d4601f80dd1182 0x33447a88e850825 0x195a209c03f01ba)) (q (w 0x1a6c29a84972232 0x14de1ba853699a3 0x23842a18e391cd5 0x2a1c25a89db0932) (w 0x104e01f841303ae 0x278271cc071201d 0x23847af83330f52 0x14ec35f897912c6))) (q (q (w 0x14d47428cd106fe 0x1a6c36f888b1d66 0xfc06e89151182 0x1dc47de44138826) (w 0x38e44884f518f66 0x3a1466888e711e6 0x22d44808cd09f7b 0x1c424c8dbc99a3)) (q (w 0x2284453900f8a86 0x3747de905d917e 0x174c7bb91129f7b 0x37484a8cd11f7a) (w 0x200a668c6dd1f02 0x37fc2b588ad1e16 0x150c45f905d0932 0x1d546a74dff9142))))) (q (q (q (q (w 0x44dc559879b20c6 0x44041bf88ad1456 0x1c4c6ff85d31116 0x22ac2a182d107a6) (w 0x229445d88b51142 0x10c42ae48a592a6 0x1b747454ab3885a 0x353c1e789549a9f)) (q (w 0x1afc1b08bf11566 0x334445285351d0a 0x13447c0869b0dba 0xfc06b80df01ba) (w 0x104e4a683618826 0x229629d862916b1 0x1b7484a8ba31235 0x12642b588030e8e))) (q (q (w 0x3e044a088cb0a86 0x104c88883610826 0x12dc26b441386c2 0x38e1e680e299a3) (w 0x22726ffc4b909ad 0x9c8174f0b8826 0x1b8c64f8a9a9f7b 0x144c53b4c9f9102)) (q (w 0x2204371831aa05f 0x126414d8a5c8637 0x226c2e9911294bb 0x220c444861f14ba) (w 0x1a6c4409095193e 0x2acc5f84c9f8dba 0x195c6a7822f12aa 0x195e36e869b0a6a)))) (q (q (q (w 0xe041c282971b91 0x1ecc50283ab0762 0x3842b588030fee 0xe8c30f865710f6) (w 0x225c44083cd09a2 0x2b2464f88870d36 0x224444d8499110a 0x3c2c36e803f1f02)) (q (w 0x1424523403f8826 0xfc4448a9b0636 0x2204442889b0932 0x3c2c7c088911592) (w 0xfe78583cf0826 0xc6e14d829f10c1 0x101c2e5848700b5 0xf3e3898f7a80b7))) (q (q (w 0x10f41ed83d71dfd 0x129c009800d002e 0x149c2bf8de911d2 0x2fbc2fb44138dee) (w 0x291e66f88468caf 0x1c4a423cbe3108d 0x2f8e7bd80d901c2 0x3efa5f8c2d10bed)) (q (w 0x3c343ca8135151e 0x1afa09ac2d11456 0x279e199834313ce 0x17ec0cc91170bed) (w 0x327e7ad8a291382 0x2acc839851f12a9 0x255634d87650732 0x238451581350be9))))))) (q (q (w 0x2b6c1bf82d10a76 0x3ae431f90f912c6 0x230448a8e431a3a 0x131a09ac1991d0a) (w 0xf7c839851f097a 0x157c3f187c50832 0x1cdc85c83ce8beb 0x281454e8d2b05de)) (q (w 0x453439f873d151e 0x16044b182d11d5a 0x264c26889c112aa 0x230406e89db13a6) (w 0x1e7c9cb1d0a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,8412530502476195242009),(21,515044718053547161499015979150),(31,1139537711398584407),(34,15827621688108371738631),(39,122607224676495),(41,126457663250575),(45,69823804943402543954854023),(68,1052281677784264068520481103889),(77,108313439240333),(78,16980582625),(101,15975249690491451768851),(113,1033125766064871882756),(124,117659959230615),(125,104465887043719),(142,124824616366435576399953939),(146,106115154485405),(147,10404391531424638009371),(154,633901773822830824227162464297),(157,11806335077677747380245),(160,1761373),(163,467994533489602041545992814728),(191,51509734915701146394773334972493348868),(192,9445872508950931800237),(193,9445818456959444263057),(194,16980386007),(195,1139543210634780829),(208,262460819671553603842240454660),(209,10773348923201055662084),(210,10773348927599102173188),(211,732948758531360015135107252228),(221,810742502202318980),(222,1026915284316102788),(223,1026919682631049348),(228,17613609726801645310645872814238875652),(234,10846928735012546469897),(235,1116978473051824149),(236,262470492369517728868474404903),(246,819750800968704134),(247,1035923583082487942),(248,1035927981128999046),(249,1035927981531652230),(251,1072075721353374567144484126761),(253,508966138031079472),(273,32038895686789422668677150),(277,11437665908581101617176),(280,279807395833728110513388732462),(281,102266259734690),(287,1603336999258267693),(288,15385147558008279416877),(289,2150190453584401461496005454520324),(291,126034501461787381667758092),(304,1288056434617212954),(326,1441187619047596049),(330,1441187618913361937),(339,1085498365033455778),(370,837769598330101906),(397,756683909819277361),(398,1117010917370028164),(400,126035017979635242799349786),(406,124258908332187),(408,14020088505352482988085),(410,10920765248154238066696),(415,139104060186812),(416,11807303351597028188180),(426,139104865722574),(428,1013416030373167261),(432,76473081297118850762317849),(442,9335137972723360481437),(444,9298023808193998979227),(446,1135011022027219100),(455,8412706204990915739805),(457,869299743725289634),(473,1008912431551160473),(486,548888),(487,2854839792378179969000200442925029180597248025),(488,188022797295683),(489,51682885181447),(490,213861857525859),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(498,1459221259950268420),(503,125358017388676),(512,10920936392636995239944),(517,117661570228358),(518,126457663250566),(519,126458200121478),(521,139104395993248),(533,15053020595190753755202),(535,923326993851793540),(537,932334193106534532),(539,292768063860973576),(540,1076487317018214562),(541,86321931624584),(542,119860593524899),(548,13577312605486631723077),(551,981897982156013608),(560,138554573168781),(563,13209454080476299665487),(565,1765472634030112814),(587,140754468700333),(608,120410953269398),(624,14966907031),(635,13171484234765509861417),(636,126035128804232467466305562),(661,9445872500154973159629),(662,77380144799411770892746909),(667,77380587593317786634698909),(677,262472306053458110236139733022),(678,262472003637517751443241058334),(705,1139536612759691426),(707,15436906723),(727,1612349146651181143),(731,13208620918393862373446),(732,18790686727),(756,2398346971949840891912),(759,1035890043883544624),(761,1657386792527700016),(762,849304247537242580925385670726),(763,11363649245956354228265),(764,2398346971950914764808),(768,4169401060401426366472),(771,1603350193599430733),(773,277331515939669825596911108140),(774,139104396099806),(775,13429788191944442740780),(783,633901773896261945780009869336),(785,1080994217999302828),(786,1135039063399170220),(787,1135037413527748780),(791,1648379043718479918),(792,1648378493358686254),(795,8892375605650314879142),(802,9445872508401847091374),(810,911213333594141958286417928200),(811,881506399244252698647162331172),(815,1139543209829449890),(816,1085495616254386338),(829,1544801748974714930),(847,77380587593326033307549858),(850,1017933926738911410),(866,1157556511042060466),(899,1751936540138848260),(900,70427862038360383542329497),(901,1769950938648330244),(902,1787965337157812228),(903,228700096462856),(904,15237379927543069704211),(905,1823994134176776196),(906,1842008532686258180),(907,945855437886111891),(908,15385147558008749203476),(909,463922444504588329),(910,3514653),(911,1445717610041311280),(912,227052842532902),(913,1751958533056086060),(915,3318029),(916,195720251220004),(918,3318031),(919,3481873),(920,3547409),(921,1769972931565568044),(922,14352044320389790793794),(923,13209409044479287418887),(924,3252501),(925,13208332681418425950249),(928,3449113),(930,3514649),(931,3547417),(933,3318043),(934,3416349),(935,226505905651792),(936,3547421),(937,16846127300),(938,3514655),(939,3547423),(940,14315123785353289572356),(941,3252517),(944,3252519),(946,139103120662711),(949,1589797059492610056),(950,3481897),(952,3547433),(953,14499618272979467206722),(954,12876304794493026664514),(955,1783483730447679532),(956,14942340130748496445506),(957,1819512527466643500),(958,1842030525603495980),(959,15385147562957692182545),(962,436886548928143368),(964,4611978786491718869030),(965,3121461),(968,3547445),(969,2548009),(971,3449143),(974,3547447),(975,15827815377532200001548),(976,208915598762076),(978,1711436584052031547),(979,3800466176179530096665),(985,3547457),(986,3252549),(988,23689633800),(990,756685010740740136),(993,3023177),(994,3481929),(995,197367706468360),(997,222108194734179),(998,15385134050510213890067),(999,14610298737421724516418),(1000,1026900988382969956),(1001,864771401797632064),(1002,1134987379439861884),(1003,1080944183911415920),(1004,963850593599782998),(1005,819735405523927094),(1006,2924887),(1008,3449175),(1010,3800421137435886805033),(1012,1035908187637710950),(1015,262463237744553761983627837444),(1017,188023401275474),(1018,981897982155882520),(1023,3514721),(1024,1008886589873487968),(1026,810728206269186100),(1027,657604719426961424),(1029,3416421),(1030,3449189),(1031,3481957),(1034,2941225),(1036,3481959),(1039,34155954870293305429254226),(1040,2271899778577775274351287710793772),(1043,30527332525343722908581896),(1048,1387177408666705956),(1049,3481969),(1050,139104395993250),(1053,15237573608719084118071),(1054,1134992872366907445),(1055,7084373967159050666048),(1056,14020556928097073471548),(1057,1153060609605869629),(1058,13134568224770857803817),(1059,15385575404921151725609),(1061,1265544484197122068),(1062,51177427936563469212387987540404125700),(1067,51177427936563469212387985891740778502),(1069,995374690807808016),(1071,1026920232789541001),(1075,139104395993295),(1076,136354073264332),(1081,2150098845719447346883892655210500),(1087,188031454339154),(1093,139104396042430),(1094,4612194980714980483113),(1100,10920927390935567114248),(1105,140752388079739),(1106,8818548032079724814416),(1112,7268841412844082880644),(1118,1585447395251560456),(1122,132506252443855),(1129,80273342496798),(1134,3579091739246523285552),(1138,14430101654),(1140,2072795),(1142,138001595670684),(1143,1116993323170717828),(1144,126458266828947),(1146,4612194980714644938793),(1147,71946757446617903923112321055117877279),(1148,1396151622304153631),(1149,125908712800453),(1151,1044962122512392367),(1153,9298244508218461790415),(1155,1139542662422733010),(1157,1603411766250586148),(1158,1044962122512277637),(1159,307042076661112988414421516332),(1161,1085473625216401568),(1163,9335137974922920763554),(1169,77380144857964065217847501),(1175,18610530701354691351287750754771795977),(1182,8523233532201361793186),(1188,1477224662806372377),(1193,1491011),(1204,1153060608935755996),(1210,1711436585126060123),(1215,1153060608935756001),(1217,9335065917328345809041),(1218,136905372786914),(1219,12148048019),(1221,12148088979),(1222,1010265462141191375150966882370),(1224,824256599887724694),(1226,136349240836228),(1228,1720389),(1233,119988322751631005075972102),(1240,309522188201359284755134529580),(1246,1711436585125765173),(1251,517249969098023311461261407400700556984364),(1256,3984951637365066670150),(1258,77380144857966263972266129),(1260,11806479219254303899693),(1264,1441187618913443871),(1265,1540287703718486098),(1266,12618036870511105556559),(1267,77380587633873814861357109),(1268,76473782579684604398510133),(1269,12101573072442370629649),(1270,2892057),(1271,3579091739243838603272),(1272,104465887043734),(1273,106115691282594),(1274,1013430876397641888),(1275,3023205),(1276,227055460081734),(1277,423386198426460180),(1278,423386198426460168),(1279,3579060201952221798408),(1280,1540284404713701407),(1281,118211594543302),(1282,3383639),(1283,2810185),(1284,463922444504694792),(1285,3383607),(1286,2547993),(1287,279253417023709204),(1288,3416445),(1289,563012082338471996),(1290,37783433354953239219109968),(1291,1071984270166614182),(1292,140753462083795),(1293,1802459),(1294,8117549265122436989068),(1295,391858252255797268),(1296,423386199231766548),(1297,423386199231766545),(1298,188022797295667),(1299,140754468380829),(1300,140754468831452),(1301,170428463505461),(1302,3121521),(1303,37783433377478385121067088),(1304,11363464594523139842073),(1305,11363568183911840456729),(1306,139104932954332),(1307,8117450187029408170116),(1308,1612349146651205702),(1309,139102986444988),(1310,3121473),(1311,139104932921408),(1312,7674552683927042113669),(1313,4169459609949992255536),(1314,139102986444981),(1315,126038634208028974777802793),(1316,1013431976714576032),(1317,16980582632),(1318,17247993920),(1319,2941271),(1320,292766964819337247),(1321,1153058959735447742),(1322,1855536379099578448),(1323,194070111248454),(1324,3579091739247999860806),(1325,2892097),(1326,4169401061503622676521),(1327,29319919473864323361112112),(1328,2629941),(1329,1153060605110165666),(1330,139103322210492),(1331,309521886228302928163606331430),(1332,2629943),(1333,14021128846212858257453),(1334,869296994543542434),(1335,1153060608667033757),(1336,3023207),(1337,9445872508951536042172),(1338,1400655221931507743),(1339,262470492037476332793191841836),(1340,12617949331),(1341,1802455),(1342,104465886789779),(1343,13577366650332836798481),(1344,83572547723273),(1345,9335065932172423872669),(1346,175934678769712),(1347,16980263069),(1348,12617965749),(1349,262474118076930293647676858374),(1350,105015844151461),(1351,3416373),(1352,1134975282328625239),(1353,855784546259771542),(1354,105015642783906),(1355,1139547607002775604),(1356,127554691555464),(1357,1139537714083274914),(1358,3383655),(1359,3984960646211910934569),(1360,77380587593335931865440464),(1361,116010759012502),(1362,16980385980),(1363,9445872513899069612189),(1364,689133764974657566),(1365,85838345315539249942134796),(1366,118209782243481),(1367,77380144857964061660651685),(1368,9445872482559699689625),(1369,123160269340877),(1370,3121509),(1371,1391681012522254396),(1372,1441220604597878837),(1373,14899929238),(1374,226503757905980),(1375,4612235510912603635741),(1376,30527590802285351592599560),(1377,1071980421272051902),(1378,163281839292464),(1379,1445724208050700348),(1380,684600476050317336),(1381,684582881716527128),(1382,66498963705999737239085202),(1383,180333128056902),(1384,14094467165),(1385,3449161),(1386,1612356293946564646),(1387,436899746759098376),(1388,436900846270726152),(1389,140754468847838),(1390,238047958810662),(1391,2150190453584585897409895756611588),(1392,76171182117838041390874820),(1393,1139514621721690274),(1394,3449129),(1395,3023145),(1396,1878069772278267964),(1397,1589839396126556220),(1398,4612235510914415722556),(1399,240186664709712207524212817951),(1400,76171182117838041390874757),(1401,1387141674270367780),(1402,11990861078954968186946),(1403,940942028867029695485570416676),(1404,12282405028),(1405,906265804603555089398026919989),(1406,1139514621251829917),(1407,13134536697924198768681),(1408,1126024165750956215),(1409,3121495),(1410,3514711),(1411,2810167),(1412,10920927384338698674214),(1413,911234489795985226393818087465),(1414,11437990184797373653042),(1415,4612172460519632535612),(1416,77380144655275139454468253),(1417,194068164886588),(1418,3579091739246523301948),(1419,2398355985748044693540),(1420,2398355985748044693524),(1421,193521630584924),(1422,633898146676441616215547707565),(1423,4612235510914550038588),(1424,9445818464106941382829),(1425,633901471333153050184327495884),(1426,138000387637410),(1427,4612235516959917588540),(1428,4612235516959917514800),(1429,3468379744108645072934),(1430,3468379737511575330854),(1431,14020088513050473668653),(1432,3514697),(1433,34155733378734739530481672),(1434,103374594995273491332653087),(1435,9445818464106941120621),(1436,1035926876180766772),(1437,1585329197751713809),(1438,633894820470041541673359917224),(1439,633901471333153050184327233708),(1440,153934379556881),(1441,1477219165248233497),(1442,14020088513049064480837),(1443,103366375415972),(1444,12101573072442370629657),(1445,1031427681043259565),(1446,436899746759081992),(1447,1477242806694625348),(1448,940942028867029695485570678852),(1449,869298644079460514),(1450,851279847053607069),(1451,4612172457769041362992),(1452,4169459615997507649616),(1453,4169450602750603296816),(1454,508960090381402120),(1455,194069171585092),(1456,141303955292272),(1457,2531609),(1458,3984951637365066612804),(1459,89464680070542517336350758),(1460,2924841),(1461,12148162733),(1462,2695449),(1463,360326454774497288),(1464,92368640614409),(1465,4169401048307872243732),(1466,3579082725447514095624),(1467,9335097462319832473764),(1468,279253416017076232),(1469,19931537416),(1470,3210102802481504731174),(1471,2629913),(1472,292766964349345812),(1473,292768063860973588),(1474,1396151622304055327),(1475,140754468847806),(1476,1265540635704983572),(1477,3726481021160122425364),(1478,153933305774085),(1479,170427993727014),(1480,1720413),(1481,1477288985042141192),(1482,12102055019725577568264),(1483,136904701436071),(1484,1044961022799282309),(1485,188022327394355),(1486,21542150152),(1487,309519165702432888233877053493),(1488,292766964349476889),(1489,18790817817),(1490,1261037034399662085),(1491,10920927384338228887560),(1492,436900846740570182),(1493,7674638256168252850185),(1494,62870636653085369849487502),(1495,819708464871432246),(1496,1711436584052031539),(1497,15790975927630359339028),(1498,22079021064),(1499,436896997980028959),(1500,15369732229),(1501,10920927384338228887577),(1502,137454121574547),(1503,810701265616691252),(1504,176478126571600),(1505,1544796801105182728),(1506,11806425149670295044113),(1507,594278926303732231058777817224),(1508,47522051017484428944849675546907615249),(1509,7895931629409625882640),(1510,11437274089915827929119),(1511,14020088513050473963612),(1512,14020088513050473570349),(1513,911199133069738041490151178309),(1514,1441187618913329169),(1515,7084252354570109820981),(1516,9445818456959444705440),(1517,131947905556510),(1518,9298023809293577765020),(1519,1400652473018236948),(1520,292768064330924070),(1521,262463237855265752723526688774),(1522,4612194980714980540433),(1523,1008859097451716663),(1524,1761476),(1525,1441220604597764125),(1526,1044962122310688903),(1527,1603340847750209572),(1528,11363649245956488470569),(1529,9445818464106941358256),(1530,216195324652494868),(1531,1333091880732508185),(1532,1612349146651058246),(1533,1860047126156468294),(1534,77378373754332164943773841),(1535,9445602263832338890897),(1536,1153060604975915181),(1537,1477242804882251784),(1538,2150128559605231334346751075393563),(1539,16711950529),(1540,136905372786913),(1541,1044962122512515238),(1542,1121523316177813670),(1543,117657945956485),(1544,8117414164280642871441),(1545,69823804902881143901438114),(1546,633897844481704544924962390160),(1547,1013428127752904902),(1548,14430027926),(1549,8892330548760434614434),(1550,8301904131263621775513),(1551,1126023616330735799),(1552,869298643609600157),(1553,4058747614811979825190),(1554,77379554359460933263442077),(1555,109413689344135),(1556,3984951637364395507720),(1557,8117414164280978440349),(1558,13209409044479757443110),(1559,14161453220),(1560,508966136084504593),(1561,193528878342224),(1562,91819959591047),(1563,815249399827603589),(1564,563012082002829357),(1565,77378373722804218773110941),(1566,1612356293946564678),(1567,9445818456958974943392),(1568,14020088513050473963580),(1569,1071983720074371111),(1570,13134568224771730079753),(1571,70428452356703584127434902),(1572,104466155495590),(1573,14093983877),(1574,14765072517),(1575,16711999717),(1576,140754200436967),(1577,9445863475360914858144),(1578,9335137974922383736992),(1579,1040435979809603759),(1580,1585329197751713884),(1581,77378373745326065200660625),(1582,1153060608667295932),(1583,106115154460838),(1584,170427993694255),(1585,9445872513900143747260),(1586,1080981565830127687),(1587,9445872482560035274912),(1588,8560320698771720708229),(1589,9445804949457486725286),(1590,124807187701924),(1591,1896077570093490184),(1592,15235195044),(1593,1153058956312453295),(1594,8449626707038779580580),(1595,1477224662806372369),(1596,72846082535909922618753184),(1597,591805464999363113123472277638),(1598,1612349146651090982),(1599,1914056232663285768),(1600,9298023808193663434908),(1601,125906229543045),(1602,131403921899695),(1603,154485075099686),(1604,1139543209829376162),(1605,1612345298225864751),(1606,117659959222405),(1607,1080943079768596521),(1608,1157548814124654728),(1609,14648255077280830210052),(1610,824258249155166358),(1611,8117414159882596360325),(1612,1612345298226176038),(1613,106115154485398),(1614,9445872480361146392738),(1615,42540427928838137188750778524015935529),(1616,1482915),(1617,16980386002),(1618,1130534910794539170),(1619,1139516821281816738),(1620,140753461821619),(1621,1071984270167023814),(1622,188571613446152),(1623,70126147164342885991891080),(1624,8855301925678172479529),(1625,9445818455308029493410),(1626,1396256636872384567),(1627,1130533264211607716),(1628,963869838073323654),(1629,125355601207437),(1630,122407650373614628820762655),(1631,1396151622304178207),(1632,99517749076101),(1633,100617462030469),(1634,810733703222796349),(1635,1867923),(1636,950367834143244420),(1637,120957151789188),(1638,633901773896658357116427010258),(1639,1153048511153365167),(1640,188022797328471),(1641,6493974569610130817105),(1642,1153027619291521184),(1643,76473782579614785410146357),(1644,77380587377132908953485472),(1645,76471679394125893476884642),(1646,122113314206249757130080309),(1648,6004321182253595136336352428212229),(1649,1445717610041450544),(1650,37783101282034713109168169),(1651,68916889154720540321357977),(1652,15385147566807594008612),(1653,1477242806694608904),(1654,1080994217999302821),(1655,1080994217999442085),(1656,508960090381033492),(1657,1153060607593250997),(1658,33551602663459632861003820),(1659,869296994543485073),(1660,123314603042287727034376258),(1661,1139540462862303411),(1662,13208364209366676987945),(1663,1585320401323122719),(1664,140754266480735),(1665,1441214007528095785),(1666,3468379732013882744852),(1667,1585335794821365789),(1668,29058342920),(1669,14942159953224739758086),(1670,170428463505427),(1671,1080994217999442092),(1672,1117015317564473548),(1673,2040049),(1674,1116978477883990077),(1675,77380587498728999716487330),(1676,23689764889),(1677,1153060609606656188),(1678,1153060609472446652),(1679,13134644792563942072388),(1680,37783101291044110716018729),(1681,981897982156210240),(1682,1396146124410396679),(1683,139103120662718),(1684,202317723689040),(1685,11363649242107861958661),(1686,11437229051170506792998),(1687,869283249304879120),(1688,1950110319858933786),(1689,16712081577),(1690,208924121587772),(1691,1711436584052023325),(1692,193520556802065),(1693,114859759342597481028878381),(1694,14020088501504192159789),(1695,1711436584052072507),(1696,15302541444),(1697,1589806406280986655),(1698,1612345298024915023),(1699,9445818460808339390640),(1700,1603340847884836932),(1701,1139516820879220900),(1702,168797668150216573936684183442075429158916),(1703,139104932913381),(1704,1153054011261960382),(1705,14765711556),(1706,13577312588992816218159),(1707,1139537714419056847),(1708,114861087508179586625601596),(1709,1477234009393643528),(1710,108312969494662),(1711,153934379556884),(1712,1441220604597854239),(1713,153934379556871),(1714,623997346814183088106639982782),(1715,1771072098453726330888),(1716,1085495069048881318),(1717,1441187618040832017),(1718,1135030266031128732),(1719,8892344075504718184593),(1720,1153060609002537133),(1721,1860038328989442086),(1722,1085489568940392610),(1723,139104395952316),(1724,436900847075663880),(1725,14905446628855839596585),(1726,8892375605650314944687),(1727,139104395632813),(1728,43985028718600),(1729,436899746758860825),(1730,8117535719684710203400),(1731,292768064666279956),(1732,860289795288826018),(1733,31133566412661804285370376),(1734,2398355979150169522184),(1735,188022327394323),(1736,15385147562958698979373),(1737,1026942775261053080),(1738,16712081640),(1739,1126021966526472382),(1740,16712081639),(1741,446468079719961639672241948649216935002116),(1742,1026940575633998021),(1743,16980582641),(1744,125358957019342),(1745,1130534363924848806),(1746,136905372786910),(1747,2941239),(1748,154485544902694),(1749,1337604827618181168),(1750,2398324448454548594696),(1751,12752183459),(1752,139104932954300),(1753,216195324652494856),(1754,887262459214823432),(1755,1080987069898653895),(1756,911234489795985226393683623982),(1757,13577366650332836921392),(1758,436900846270357512),(1759,1585335794821480477),(1760,1085473625552068770),(1761,16845807780),(1762,188023401275411),(1763,2040001),(1765,106115020128413),(1766,1878060425020194884),(1767,176475777458226),(1768,37782510824074426181738525),(1769,553978492455714871),(1770,309519165960682802766500200477),(1771,1711436585126035547),(1772,15638085797),(1773,70126220951332925597876358),(1774,3800322047248498556969),(1775,31132238211059700178690056),(1776,9445858997602965242062),(1777,9445872508401847353550),(1778,4612194980717128286268),(1779,8523395679379461947524),(1780,1153045214430617760),(1781,8117490733720645378193),(1782,1153058959735111855),(1783,140754468872397),(1784,1139547607204798626),(1785,815249400767201437),(1786,12148162621),(1787,16980582593),(1788,136343804436535),(1789,122060220809287),(1790,130307430326404),(1791,188022797295635),(1792,10551960984264655495182),(1793,421967749342159459622661963987299036446724),(1794,7674638256168252850309),(1795,1585320400517718047),(1796,14698602694),(1797,1121527164670107874),(1798,14020088513050138124341),(1799,131407076188294),(1800,131407277514886),(1801,119859250946199),(1802,37782510954696409709248543),(1803,193520556818449),(1804,2040033),(1805,9335178533710866424028),(1806,16980385988),(1807,9445872513900143747292),(1808,5192923331761425261500518847054021),(1809,1605811),(1810,815239503753060485),(1811,1914091971422060592),(1812,118209782218905),(1813,633898146676441614016524451974),(1814,1085494516742758562),(1815,69521167673662054836936854),(1816,756683908745666600),(1817,3800466180030908203016),(1818,100617260572807),(1819,188024743510103),(1820,4169256923773947551765),(1821,436900847076171858),(1822,1157547712062996630),(1823,999917328870596761),(1824,4612122919274464043068),(1825,1139537712271302818),(1826,87971199066245),(1827,1605725),(1828,13577312604388260847633),(1829,436899747228958751),(1830,126458804101254),(1831,1035946125889290374),(1832,1612349146651205719),(1833,1612350795918622799),(1834,4169459609949858037808),(1835,8560329705974331129990),(1836,1049447026616762533),(1837,37782916823603376103587876),(1838,10738671751),(1839,9482513769128321556613),(1840,553996086789505111),(1841,4612122919274464075836),(1842,1026920232789540996),(1843,9335178527112722612397),(1844,8892375604550803300525),(1845,1585320400987488287),(1846,1085497268072390820),(1847,140754200436965),(1848,16712081637),(1849,720660063086321797),(1850,1121526065091354820),(1851,1585329197751697425),(1852,139104932995301),(1853,9445872508950931742893),(1854,9445818464107209556049),(1855,188023401332823),(1856,1085491219684073617),(1857,8486358058452854882472),(1858,16980123805),(1859,1657421977235603564),(1860,136905171460325),(1861,140754200355045),(1862,6936846556150277352341345514569732),(1863,4058747620860099223622),(1864,3800421137436423675942),(1865,9445732865473827405986),(1866,1126036810940031166),(1867,1477242804748099601),(1868,1477242804882317329),(1869,1031424932129906845),(1870,118210789040263),(1871,1603340847884836900),(1872,436900847076204631),(1873,68725987041367),(1874,14020966716625669070893),(1875,623994626140793147029368209580),(1876,1126026915805282482),(1877,108314513285254),(1878,153935184896025),(1879,1153054010657718447),(1880,13023964325372771401764),(1881,1153058959735447774),(1882,1153052361591742654),(1883,1153054010859184318),(1884,1153060606720876727),(1885,14905446628856040898589),(1886,1040455772629680294),(1887,59485042142221567771490256506192969732),(1888,9445872513898734166173),(1889,139104932970718),(1890,1139548160517439645),(1891,4612194980717128286244),(1892,9445746397715132317841),(1893,118211594543254),(1894,16980304029),(1895,1747451636101980164),(1896,1873523836016951304),(1897,1720525),(1898,127008023134415),(1899,292768064666525746),(1900,1441187619047546897),(1901,1612420065151172678),(1902,1153045214564450461),(1903,77379554490089513994952861),(1904,15101173956),(1905,16712007905),(1906,14899929286),(1907,122060220809351),(1908,1080994217999245484),(1909,1441187618577842207),(1910,14899929223),(1911,2547999),(1912,3468280650073100247066),(1913,9335137996365948010660),(1914,118211594215559),(1915,3579091732649788907545),(1916,9335137998564367016093),(1917,71637304344289428509073540),(1918,1135032458006888515),(1919,139103322128580),(1920,9445872513349582594268),(1921,18790686737),(1922,1387141674270367764),(1923,1013428127752831126),(1924,1139548157295960173),(1926,3468267139274218135578),(1927,292766964819312671),(1928,9445746397715199426717),(1929,968373436022988947),(1930,1153045214430683344),(1931,1802387),(1932,77380144857966262831538351),(1933,1603343596529541197),(1934,140751515803838),(1935,1153060608667254995),(1936,140754468610253),(1937,9445746397715199697049),(1938,62871706577752443885592712),(1939,72845344589573134576918664),(1940,1657386792661819409),(1941,1135039063399170237),(1942,122060489285767),(1943,16711999657),(1944,2695489),(1945,13577312605486631624745),(1946,15680241429891399680048),(1947,170427993604115),(1948,106115154362518),(1949,99516138307731),(1950,9445818463007429746864),(1951,1117020816129425449),(1952,1585320401323089951),(1953,8486502191235264528518),(1954,1657386790648406055),(1955,824256599484973119),(1956,122060489285782),(1957,122060220588185),(1958,100616455241875),(1959,9445872507299181199522),(1960,130868618288730361684992008),(1961,9335137994716412084412),(1962,11806425149670295044137),(1963,238048629981232),(1964,1950120765420961833),(1965,139104396026076),(1966,2072825),(1967,1860038328989499447),(1968,77380587633858430155210914),(1969,139104060448988),(1970,16980476129),(1971,108312164221061),(1972,8449626711987856973988),(1973,1008928926910300366),(1974,131957436235919),(1975,131957302001805),(1976,11474383756343523115049),(1977,463926293265309734),(1978,4612235510914549817373),(1979,132506722295971),(1980,123708011389064),(1982,9445602264932789985425),(1983,9335137974922853720226),(1985,139104194404535),(1986,5192923331761425220952177470046368),(1987,122060220457095),(1988,122060220211335),(1989,59152937974807478921969944492704645156),(1990,15302287492),(1991,188022595969055),(1992,15235514564),(1993,193520556818509),(1994,2150175605558518084890695901233196),(1995,16711983273),(1996,484580037223544979833145699940831188074540),(1997,252559716987521837668862312452),(1998,1612345298024448007),(1999,8781695141205171814550),(2000,8412679160296561352741),(2001,6494015113553259995281),(2002,761198506106298407),(2003,66498963705999737037668492),(2004,1139534415548391605),(2005,51177306242105847302383458256748167174),(2006,9187550527476676395062),(2007,1657386792662081584),(2008,1008926177124515936),(2009,262474421489161483201370275844),(2010,122113314174702019414515753),(2011,1477234009930588228),(2012,77378373754336014173970577),(2013,83571205734424),(2014,4169401036213244305413),(2015,11363649242107862130708),(2016,11363649243207575085076),(2017,59157582676319694354885823031040032772),(2018,1067474069577007261),(2019,968389931113570457),(2020,262472305979671133941301526556),(2021,58337533764408135539343493),(2022,864795044384989340),(2023,119687567288493311217205314),(2024,9224444015624163000482),(2025,1400655222267109407),(2026,103371939267685650061312087),(2027,20771337592410081520240228794185924652),(2028,132506655170726),(2029,10920927384338698674184),(2030,1071984270166999175),(2031,968374537145335961),(2032,11437445230550093045801),(2033,126458737123534),(2034,309519165997544756919495245870),(2035,1612349146651090995),(2036,1126036812013772990),(2037,1477237308465479748),(2038,761925),(2039,13577366650333441073200),(2040,1044962122311188519),(2041,8449347462419258081413),(2042,1062975421308764293),(2043,1026921332502495364),(2044,104465887043750),(2045,1711436585125814331),(2046,11363464594523139940357),(2047,20771337592410081520240230993746149422),(2048,13577884562641187070032),(2049,968378385771577497),(2050,1333091880732491801),(2051,1860043277261791270),(2052,1652879341253935148),(2053,126457663250599),(2054,279808000370424893023302664236),(2055,4169401057653721128985),(2056,227056064061522),(2057,1477288984370815001),(2058,1802419),(2059,16980025501),(2060,13209409048328652177495),(2061,1265563178176593975),(2062,10920981434130827100168),(2063,13577312604387119996945),(2064,11363649248705133256724),(2065,12282405014),(2066,14905446623357811671084),(2067,262474118076966323544475885574),(2068,106115154460822),(2069,8560329705973257527431),(2070,869295345343234198),(2071,17614238568165740544017971682778382365),(2072,227056332455986),(2073,125358352932996),(2074,132506655170758),(2075,14610330271413866733609),(2076,14610298723676822274079),(2077,125908243038405),(2078,1153058958460068023),(2079,119687825583426245512011807),(2080,76167972019532010070442038),(2081,1139537714419056815),(2082,1085497268072390852),(2083,869283249036984348),(2084,869298092913451057),(2085,981897982156111924),(2086,13577312604387119996969),(2087,14905446628856175190060),(2088,144295676237479092629783422816950273032236),(2089,1035947774888738918),(2090,140753462124766),(2091,141300197097568),(2092,869299744128016546),(2093,9445602263832808669344),(2095,9445872498503692230835),(2096,1387176309222187044),(2097,14905446628856040955950),(2098,114859316620739711664037924),(2099,1139547061341315253),(2100,188022327492615),(2101,140752388079727),(2102,13134644792563807584292),(2103,1031427681043259561),(2104,1153058958460182727),(2105,9445872499604948959422),(2106,11363464594523139973161),(2107,11363649248705133297709),(2108,10847144917140509089798),(2109,11438305440069153259539),(2110,596741507091464576815783280772),(2111,77380144799411771899764896),(2112,8892344059559316570269),(2113,8486186851289075605528),(2114,1477231810236170308),(2115,463926292795506726),(2116,75264155684703894810968198),(2117,77380587633858430155284642),(2118,170437120548917),(2119,136345952182359),(2120,1117018613951668377),(2121,7084410011351044702364),(2122,140754200354985),(2123,1117016417277452433),(2124,1661888742552166470),(2125,9445818456959310102673),(2126,77380144848943670346776751),(2127,1116984526607818884),(2128,9335178533710396661980),(2130,7121298999746992775313),(2131,9297920205609078169724),(2132,623994323909329235073576566948),(2133,76171182117838041390612644),(2134,815247201072857245),(2135,3023169),(2136,4058747622509366665298),(2137,37783101282035263871696964),(2138,37783101282035265012547652),(2139,1157562008867749952),(2140,13208377720165357772847),(2141,202864257908784),(2142,508942496181723153),(2143,1441214007528112175),(2144,1544778657351016455),(2145,963878634367688837),(2146,136354543165644),(2148,3579082725450198777904),(2149,20736843796),(2150,7342628397935618048132),(2151,1035927981732978822),(2152,70126183859670450447646854),(2153,170435509936178),(2154,309517048717031858147919454238),(2155,6287809439765410196380105792913438),(2156,9445818456959310471328),(2157,824256599484997779),(2158,77378373691277921869865113),(2159,89162190343223924555874370),(2160,34156139261156903927382064),(2161,1481746407194722384),(2162,1914091971287842864),(2163,17249050688),(2164,1441214007528095789),(2165,1117024113858846924),(2166,990879889488969789),(2167,202864257892400),(2168,139101174423647),(2169,27649056788),(2171,77380587633863380038066338),(2172,140754468593854),(2173,1914091971422199856),(2175,49183728018801218013165088064927760390),(2177,169876224376840),(2178,77380587593332080957161634),(2179,1139547061341356215),(2181,1117018055470555173),(2182,684630166153011332),(2183,1265544484197007380),(2186,77380587593305691470004386),(2189,1080925489730412631),(2190,2150158270771006118239079124811820),(2192,13577871053489693007913),(2195,1153048513099751631),(2196,125906363785349),(2197,8781695141208057848015),(2200,1400676115538296870),(2201,1139543212379906223),(2202,136904701681871),(2204,15534018544541993476103),(2205,123616834497173789994262572),(2206,15089945617330784911409),(2207,136904767930480),(2209,27917492244),(2210,633901772789227611178028703764),(2213,238710573137821715),(2214,423386195406520339),(2216,4624669193401120504488799032778772),(2217,23689633812),(2222,1139538260348633128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742598,get4 s2742598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ac85c834d0445 0x2a3c5058a9d05de 0xb44082873f0e7a 0x17d2111c58101ba) (w 0x150c50083cf0b06 0x24542af84d111c2 0x272c1fb89db0932 0x17d60e58d72879f)) (q (w 0x245488383991efd 0x337e01181a292ab 0x288439f8a8f1465 0x4412510c0dd1d5a) (w 0x11dc3344dc99c86 0x92c1aa863915b6 0x1a6c54a8f610c32 0x24ca721d107122a))) (q (q (w 0x270433581990baa 0x21a481a82ed08ee 0xe9c47483f1050e 0x2a3c58287a909b6) (w 0x28ac3ca879b1416 0xdfc31989e705a2 0x1a6c759853b1116 0xe7c7214f0b9bde)) (q (w 0x4145b18f049ef7 0x1ae473e85649f03 0x11f42054e7d8a12 0x440c5818f0b96) (w 0x428e16183c2a0bb 0x374863c84b0209 0x289417750f585a2 0x1cfc39e8a8f140a)))) (q (q (q (w 0x43f644e80dd1d5a 0xc3a656ccad09b5 0x1c6c4b151018d0e 0x18cc82e8eb2a20b) (w 0x42c2884c69b1b92 0x3d6c64f89c10cf2 0x41cc5c3851f0c52 0x44141ba8fcd1c86)) (q (w 0xb9c2af84d11266 0x1a6c4bc89e7122a 0x327e4e588e10a86 0x104053872d1af5) (w 0x58426d811f08e2 0x1d54582829902be 0x2e143d4879b074e 0x1061c381cb0bea))) (q (q (w 0x11c65058a051669 0x11f460986830991 0x1cb650d88688beb 0x35fc6f789150bea) (w 0x222c13c869b1d66 0x272c44582731cfa 0x2b8c12d863b0082 0x24544e9833306be)) (q (w 0x1fdc51388c10a86 0x258c4bc893308e2 0x4022139c8e120ce 0x9bc020862f068e) (w 0x33f40af8161023e 0x1e643cd88190eaa 0x1061c381cb170a 0xb742e582790741))))) (q (q (q (q (w 0x3acc23e82f90d0a 0x270402089cb1116 0x347463184650c72 0x150c4e9893304e6) (w 0x1a6c51388c111c2 0x253483389630c8e 0x1b443b404192f2 0xdac4f98f7e84e7)) (q (w 0x18be25e86888beb 0x35fe0c6818f087a 0x17d44f986191b61 0x390e0048dfc9b63) (w 0x39f630c824b0cd1 0x39f27bfc3f713f9 0x3247784e7d88ee 0x8a41d04ef185b2))) (q (q (w 0x281450043a1844a 0x4c51b50098e7a 0x23ec21e8017001a 0x2d8c7df4a378c3a) (w 0x3dca833c0dd1d5a 0x22e2839c30f0382 0x17da833c9b920ce 0x210c2fb50b18f22)) (q (w 0x2e9a421c2d1153e 0x42a40acc99102a 0xd0c06e9105a21e 0x3b0629a8ec0a21f) (w 0x1082879cd7321e5 0x19d48985111976a 0x88a5becb7d060e 0x88e06e81052012)))) (q (q (q (w 0x40260c789851211 0x3a46748867916f9 0x1af2889c45b099d 0x445e17f868119da) (w 0x211288cc1730825 0x17ec266884587be 0x242c70d511f8cfe 0x291c2fb867f0cee)) (q (w 0x242e0cc880b0a4e 0xccc62e911f0d7d 0x242e40585271216 0x4272241c4830cd1) (w 0xd6e1ad8ca71b82 0x18e47a78e7d15b5 0x386e2a88eb2948f 0x3262485ca8f1215))) (q (q (w 0xfdc8884e7d8396 0x35fc88a8d16a13b 0x1a6c2938e7b10ce 0x245441a4d7f9bde) (w 0x66c1f18590a22b 0x1a7e653869e8b23 0x2c3288fc3f713f1 0xe6c75a4b0d85a2)) (q (w 0x303c886907ca247 0x260c1c981db1526 0x1fba4c1c2250586 0x5cc4fa47ef85ae) (w 0x72c1fb8e9093eb 0x41f60b98de89527 0x1fca321c6432245 0xdfc835510d896a)))))) (q (q (q (q (q (w 0x2f7c515512397f6 0x15fc790872c97bf 0x1cb6293817320fa 0x44967af873d0211) (w 0x357a896c1cb1359 0x6648874b899712 0x44c633884dca25f 0x2a066478a810409)) (q (w 0x3bfa780c5271e01 0x149c47d8a371e3e 0x10f621e83da9dff 0x3c7e1c3901b0209) (w 0x355a80dd0b11039 0x39ec68b4d578aae 0x39ee29d84da9a2f 0x35ea858c3331aed))) (q (q (w 0x3aec7da51378ef2 0x1244289856c9f6b 0xe1414483aea283 0x1bc19a4fb59f6a) (w 0x195a8a3c191066b 0x1afc51483330bf6 0x3d0232bc69b0332 0x453e23891498fee)) (q (w 0x455606082550055 0x8ca8abc4710fed 0xc6453b42b38566 0x456e12582c8a2b3) (w 0x43e23a9c7530d7d 0x445c17c508da11a 0xeac14b904ea22f 0x1dd428d515f8762)))) (q (q (q (w 0x1dd616985f68a37 0x28e631583fd1471 0x3d1411890630ee9 0x237a3bad04d16ce) (w 0xa441d851619402 0x1c1c3db5163868e 0x459e34185a4a2cb 0x42fa8b4c4910855)) (q (w 0x1de48af8ebb070a 0x133c4588114a17f 0x3f0e1f98fc2a2d7 0x6240c58fa3100d) (w 0x201e00a800b0022 0x3e8e2f68e511389 0x40062f585ed2001 0x32643b9826908d5))) (q (q (w 0x457a728cfa31ca2 0x7c1f24fa39d76 0x3f3a8b6c4210832 0x1c2a8b7d16d0f6a) (w 0x7c03987251b1e 0xfdc39b84190842 0x35c38a401f879a 0x1be4851407381be)) (q (w 0x167a392c36719b6 0x236a22ac45508a2 0xfdc5a147379526 0x336e1fb90129687) (w 0x25a26c7cd0b1d75 0x7a4b4c5270dc2 0x342c7d1401f8c9a 0x371475f464d820a))))) (q (q (q (q (w 0x124c65e4ebb87ee 0x3e8e7e184da9d7f 0x33b63608ced05f9 0x25327e1c1b91fe9) (w 0x2a7e4e089cb153e 0x1bc637886f912f1 0x28fe51f8a9f1265 0x3efc2fb825f17c5)) (q (w 0x1e440318fe11612 0x2054460879d0ee2 0x72c1688a6f103a 0x272c4a689791cfa) (w 0xf3434989c11266 0x28fc2f585fb01fe 0x27e44044815a1ce 0x6641fb8e9f211e))) (q (q (w 0x270449989cb129a 0xd524fcc5fb136a 0x258c4fc8a291d72 0x439c40a869312f2) (w 0x1e4434d88428d27 0x272c4a68e7d103a 0x292c40ac9c11266 0x1dc45b389da9087)) (q (w 0x39f40e5881d0dbe 0x270449989cb129a 0x1a4c42189f98dba 0x28fe64f91069087) (w 0x279c51f8a5d13b5 0x423c49983a30d36 0x13dc74f49e792c6 0x2b94419877489ef)))) (q (q (q (w 0x1eb43d78779151e 0xec42a0853d0f56 0x1dd614d849914ba 0x13dc2fd85ff13d2) (w 0x1a6c36f89db0932 0x6644e980ff079a 0x25344e089331396 0x292c4da894d13ce)) (q (w 0x1792349c6931086 0x3a522f2c6931eba 0x24c44fd8db10a76 0x3a14453822301ba) (w 0x239c49689330d36 0x24a444183f7123e 0x88e2f289271256 0x25c444a8e8520cd))) (q (q (w 0x179411182d11526 0x2514549891a8447 0x36c432f42238446 0x247c32fc68d0bc6) (w 0x1a4e873893311ce 0x258c44e8955079d 0x233a1e7d0e712f2 0x37dc44488438f4e)) (q (w 0x88c34985e5079e 0x26d432f896c8447 0x37dc4b843cf9202 0x439c1e782231396) (w 0x246c3d388ca8447 0xf3e4a288851282 0x2052111c5e50446 0x197e11189f90d1e))))))) (q (q (q (q (q (q (w 0x1a4e5028a9d1d75 0x15ac03080670fee 0x24ca40ac3f715b2 0x28fc4b149558d1e) (w 0x1dd24f3c3a30d1e 0x66424c84f70bfe 0x224c44b861f1136 0x2b6227bc69b079a)) (q (w 0x1e9c03883f717b6 0x1dd671c8b728c3f 0x255427b861f2236 0x38e48a844f787ee) (w 0x13dc4e4892b112a 0x197c2f2822313ce 0x187e34789b489ef 0x1c8c3c044f789ee))) (q (q (w 0x1b7444e42a5854a 0x24cc3ba89da8cbf 0xfdc32f86df0dba 0x88e27b85e50446) (w 0x13dc11186dd1395 0x88c36e89b48447 0x88e2f283cf09ee 0x25e21e7c09d1265)) (q (w 0x1bc76844f7813a 0x21dc0cc890b0532 0x13dc04e86f71382 0x44642098171079e) (w 0x179604e889c89ef 0x13de111896909ee 0x2704485873f1745 0x88c37b83cf013a)))) (q (q (q (w 0x157c8ae43cf89ee 0x230429d90fc8cbf 0x2994742903d0666 0x258c07f85270d36) (w 0x202c32b490b9526 0xa6c1028769151e 0x276c0cc890b12f2 0x1a2c03885271382)) (q (w 0xf3c2f186e10cbe 0x272a1e7c22309ee 0xf3e11183cf013a 0x88c1e7809d1299) (w 0xf3e48a8c888447 0x2af2020c2e70081 0x13de839911f06fe 0x88c4da83cf0081))) (q (q (w 0x14c467943cf9eba 0x1c4a32bc367222e 0x1ecc3ce8fb51e6e 0x362c40e806900c6) (w 0x298c4b181cb1cfa 0xfdc32b89790536 0x270448a89d31326 0x289c46089db1266)) (q (w 0xf3e11183cf0d1e 0x270417c833309ed 0x1b7c1e744f785b6 0x10642c5904c8cbf) (w 0x1dc4598882d03fa 0x39f440e881b153a 0x242e14d83f70396 0x258a27bd08f09ed))))) (q (q (q (q (w 0x276c24c84f71216 0x88c4da89c11266 0x1b7432f83cf21ce 0x367c4e54223879e) (w 0xf3c2f1868c879f 0x272c36e82231396 0x1cf432642238446 0x445411143cf8f52)) (q (w 0x88c04e822312fe 0x2532111c2230dc2 0x258a27bc933026a 0x25e44458f7b1e16) (w 0x27044a6822309ee 0x104268910889ef 0x1b52020c22309ee 0x200c31487b3150a))) (q (q (w 0x23842a18e6b1486 0x276c24c829b0d36 0x4d432b894c89ef 0x88c02084f712f2) (w 0x10649989c1136a 0x20ac1aa84650c61 0x17ec136877d0d82 0x3ccc1998347066e)) (q (w 0x20cc1d783b1209a 0x274c40187fd0f66 0x238209ac69b0536 0x16a409a84f79cd6) (w 0x1ffc27b41358932 0x3b142fd904d106e 0x1a6c4da849906e6 0x13dc09a88c089ef)))) (q (q (q (w 0x24cc4da86a7149a 0x455c735413593b6 0x195e4b188e109ef 0x238473588f71005) (w 0x253452686570602 0x1a9c4ed8499026a 0x274c4da82230b52 0x1b7c02089331382)) (q (w 0x162c10240418082 0x126414d8ceb209a 0x4d641987c50eda 0xd0c1d88a610bed) (w 0x1b7434780408caf 0x116c67640418082 0x133c33f86871d8a 0x197e29a8373150e))) (q (q (w 0x10247bc09d0081 0x23dc88a490b92fe 0x3d1a485c90b0082 0x1b8448549558382) (w 0x2c7411940418082 0x1a843518d7d0b86 0x18cc71686d50cfa 0x2aea485c3990dda)) (q (w 0x126480049e78aaa 0x313c4dd49e9939e 0x27e62aa8f4a9377 0x20dc3ff81411635) (w 0x1b944e784991a52 0x38644d789a10d1e 0x38344b94a3f93a6 0x18d46554a61928e)))))) (q (q (q (q (q (w 0x2a16405872894c7 0x15a254fcb030d59 0x70c0e44b678a8a 0x1f3c28780e28393) (w 0x195a5edc3cd0e1a 0x284435946578536 0x22e226808a97c7 0x10da64fc5151bc9)) (q (w 0x7241834437870e 0x32ae16880d701be 0x1ac2676c3571b81 0x12f46514b37966e) (w 0x6340c7868899e7 0x362e02c83169a53 0xdae30c836b0d85 0x269a361c5512079))) (q (q (w 0x2a5c4a64db1813a 0x1bec34e86c2952f 0x1bec396889c9bef 0x319c01f82228e5b) (w 0x28da111c6fb19b2 0x88c29386bb1bd2 0x88e34d86fb1bee 0x1a7a51bc09d1229)) (q (w 0x149c37d87251306 0x31742ce87528e4b 0x149c37d8d4b06ce 0x272c0368f7e8ea7) (w 0x27444e8753007e 0x1bec392897e8ea7 0x1c948a289328e4b 0x134437d8a9701ba)))) (q (q (q (w 0x27040b688c10a4e 0x22742af90f10ea6 0x28dc111817510ee 0x88e2938fa9013a) (w 0x1c45d3825d0409 0x6144d347258332 0x3522111c223013a 0x11fc33447539016)) (q (w 0x172c0c5893c92ff 0x3fc396493d8b0a 0x1032111c223013a 0x3b22396c4750026) (w 0x1c07a49838aa6 0x2a5e1a890f4946f 0x317631f84030b85 0x319e30285fd1f55))) (q (q (w 0x3366084801b0209 0x35260e983ff1d21 0x17e614883490bf1 0x1d046868cd90e29) (w 0x352e3d487ad1416 0xf47008eef1709 0x1a6c360403b8076 0x132c27e85388d83)) (q (w 0x1647ec44fd899e 0x14942634df7a06a 0xd3c83a4e0191f6 0x3aee3438ed29c73) (w 0x3b260dc8c711731 0x34a768c50b0855 0x3bbe26182e301e2 0xcc2785c68709c5))))) (q (q (q (q (w 0x122450885750a12 0x3cde1d490e10f56 0x19fc3458e1109c5 0x3cdc1bf86d70db2) (w 0x38462fe85550dce 0x183e3be88230c1d 0x2c52411c5cf0b45 0x81279bc5430a2a)) (q (w 0x36ae14c806f1b56 0x3f927a3c2e11b81 0x34dc3578f7b8d2e 0x1a647bd4f7f8a2a) (w 0x3ea680686509ef7 0x28145fd8d0109b5 0x1fcc27a8e509a03 0x202c5028a9d0c0e))) (q (q (w 0x444439f873d08d2 0x16042d489fd0212 0x30841e244f587ee 0xd3c7eb4fb582da) (w 0x2f7e1688bde9faf 0x2a3c5028a330fe5 0x374082873f0e7a 0x3fd601089249467)) (q (w 0x404e2ad85592095 0xb440cc8345162d 0x1f4480d8cfc962f 0x434404082cca037) (w 0x6240088227042a 0x3ca2116c22d0316 0xb361a2829f21de 0x201c14390ef0ca5)))) (q (q (q (w 0xb361a285fd059a 0xb361668f971209 0x3ebc0e58add1071 0x386462789010fd2) (w 0x1ef4446829b120a 0x2ab43ed82d1059a 0x246400a80110016 0x406c3de42cd9eba)) (q (w 0x1f5c6998e712012 0x2ab43ed82d1059a 0xd1400a80110016 0x2aa2166cf5d1232) (w 0x2c02e81151e1e 0x194c56282028ca7 0x241462787e90396 0x2c00a888d0536))) (q (q (w 0x194e1a282d10022 0x4384562c387118d 0x4470889010932 0x201a56ec5fd068a) (w 0x2412403c287053e 0x16a456e822d0bba 0x134432988e7100e 0x1f6c48c8d131222)) (q (w 0x3d746508805155a 0x4400580150fa6 0x24242eb85c4845b 0x244432988e7045a) (w 0x201416686291a26 0x3d7465087db1232 0x1f4c0c7818b155a 0x54008800b09a2)))))))) (q (q (q (q (q (q (q (w 0x24142e790aa845b 0x62411386a7111a 0x34a2113c911031e 0x2452166c69b0976) (w 0xd141d446539a26 0x241629d8c2c900f 0x2ab60e582d116f9 0x241436c4add87ee)) (q (w 0x281454e85b50c52 0xa6c3de490587ee 0xfdc24c8ba896fb 0x2404708c543185b) (w 0x23f4469868f0dce 0x2c0088915045a 0x22043298911002a 0x62c008908891a7))) (q (q (w 0x353c47b5009831e 0x40243de82271232 0x201432988d31212 0x245411688fd1942) (w 0x2c00a87d31102 0x2b143ed42278022 0x62c0088e56845b 0x111c8424653831e)) (q (w 0x17f4327916c8fa7 0x133c28486b28c9f 0x63c0c485a08fb7 0x3d2c72684e6900b) (w 0x1f6a440c4bb01de 0x318a2c5c3df0b16 0x89a3edc69b0dbe 0x126468348d39b8e)))) (q (q (q (w 0x2b1629d8dfa91ef 0x5400588d31329 0x103427548d38022 0x1b6433f863918c7) (w 0x11d42064dfb8dae 0x328665088ea9c9b 0x402637785550af9 0x439280dd0bb1f5d)) (q (w 0xebc3e887af0bfa 0x84c54c82870bba 0x62c0c4911100ba 0x4400583a3044e) (w 0x3cc41d747d1802a 0x1f6254cc29b1692 0x2df480d42cd859a 0xb342a188c696fb))) (q (q (w 0x412e008800b002a 0x175c1f88a990f79 0x2c00a85c50b96 0x89c0c7818b0022) (w 0x175c5be4a998746 0x2df6008800b002a 0x419e54c86291496 0x34a425a89e30599)) (q (w 0x281483387e90d36 0x54825856b0fee 0x245424c80110016 0x2ae417d88ea859b) (w 0x6240c688030f66 0x239a3f4c2cd1232 0x12641fb87750fa2 0x24641d18227122a))))) (q (q (q (q (w 0x29ec3ec42cd859a 0x1fa458d8509059a 0x328400880150016 0x1a2c25d86c4859b) (w 0x2a643148b7d0ca6 0x63448a82cd1212 0x36bc116418d831e 0xdfc00880150016)) (q (w 0xfcc26d418d831a 0x6346e388f2831f 0x440058015132a 0x8b61318650831b) (w 0x34aa166c50b1bad 0x67c547880b17de 0x1f4614d8d66833f 0x6360c68e191201))) (q (q (w 0x13923f4c529099d 0x173c77148eb81ea 0x153c28e857891e7 0x2a662948a7a9213) (w 0x23ac23f83990db1 0x23ae3778555081a 0x1ab201ec03d020d 0x2df62fd846121da)) (q (w 0x54005818d1329 0xd24827418d8022 0xd1476b4befa2be 0xf5c2654d2985a2) (w 0x36be0c68d6787b6 0x343418280610fdd 0x1d043cb810919b2 0x40dc02f89a28fdf)))) (q (q (q (w 0x2c2410082d505a6 0xbe24d1c1991f7e 0xf2a6ebc2db16a6 0xf127dfc3c5151a) (w 0x329636c83c9194a 0x2f441a7819d20c1 0x1fbe1d287eea06f 0x3f142d2824f1855)) (q (w 0x412e2c090b29857 0x2922124c24918e9 0x19c426c4a4982e6 0x1a24283801698eb) (w 0xcb2830c5850806 0x31fa196cf3b097e 0x276c03887430536 0x18ba63fc5cd1746))) (q (q (w 0xe6c1bd462f8d42 0x2272833c323044a 0xec43d687411746 0x20ea83ac9db0536) (w 0x15462f483b896e 0x1f62842c2db1936 0x1f62855c0e701d6 0x1c2a3ecc07900fe)) (q (w 0x28ac002470b81ae 0x42ce18089531a1a 0x28f63598a3d1a05 0x376417f50bb8696) (w 0x28445d885f6a1a3 0x28448324bb1951e 0x437c6ff5065951e 0x6648a5507ba0f6)))))) (q (q (q (q (q (w 0x388434550df81ae 0x133c514867f08b6 0x17fc4e84e218992 0x19c030869293a3) (w 0x43865bd82048d27 0x43962a083f313f9 0x1244873c5110ad9 0x36f60388dbca1db)) (q (w 0x4342531c40314c5 0x43c617c86910d0e 0x3ac628a8eb11e81 0x2e225c7c1cb171d) (w 0xd42674b8985a2 0x31423d80baa1fb 0x2c6c83287f8a20f 0x445e309859ea213))) (q (q (w 0x7f288cc2af1841 0xa6c80d511f8536 0x126c5e08bd4a28b 0x452e14d88069783) (w 0x2ea28a8cc750d55 0x4228abc5410916 0x321e03081d3190e 0x31028aec79115e5)) (q (w 0x1e4442882ed0ce6 0x17f474f8813101e 0x45ce06b8f9aa2e3 0x45d625d80350995) (w 0x1cb28bbc38d1f35 0x15e42be851d0a4a 0x13ec23e88fa8e5b 0x45e625d8de709ce)))) (q (q (q (w 0x2e9a200c0710801 0x325bdc07116f6 0x305a8bdc5330a42 0x149486c4c178806) (w 0x336066814ca2fb 0x45fe06e835105e5 0x554098c5010261 0x460e25f84caa303)) (q (w 0x1aca8c2c33d0391 0x35ea1a9c3530c0a 0xde40aa4d7b9a16 0x7e4183414f829e) (w 0xde622083e483f3 0x3c3c4f08673158d 0x1bf637e8e6e8883 0x208a563c54f1e91))) (q (q (w 0x148426448238b0a 0x8e411b82f29cdf 0x3d7470c89b68473 0x13240178cc8a30f) (w 0x14a43f48e5d0232 0x157c8c34cc982ce 0x462e3758d46a313 0x14e251eccc51479)) (q (w 0x3b82662c42d086a 0x5c408c4ee187ce 0xa0e14180b0a31b 0x42be53f90af1db1) (w 0x2c9a893c6e7224d 0x305436a518f9ba6 0x426e0b8909a982b 0x28bc417866f1b99))))) (q (q (q (q (w 0x172a517c5fd0ca2 0x3d744a74dcda0aa 0x41567af9148929f 0x20428a4c2810465) (w 0x2e8c44251918ffe 0x464e41c87471236 0x45228cac49d1b01 0xc8c336866b04ae)) (q (w 0x465e29d8b1ea293 0x158a8ccc49f0ad1 0x30841e34aeb95d6 0x467616b81c8a337) (w 0xf0a8cfcf1d0af9 0x335486e4f479e8e 0x371c4a64cd582ca 0x468637f8c50a1bb))) (q (q (w 0x316a8d1c2930cb5 0x130261dcc3b2232 0x33c344511987e2 0x132426584ff22f2) (w 0x41128bcc5850976 0x15b2822c8fb0c26 0x248bc5153a2a6 0x3824796840ca2f3)) (q (w 0xa0e2438282a34b 0x121e03380610e19 0x469e81a8df70815 0x280a8d4c6ed1d65) (w 0x38644a051ab9432 0x11e423a91aaa35b 0x46c64f28a76a35f 0x3b928d9c5fd2099)))) (q (q (q (w 0x1ed48b651b588ea 0x10d42a78fe2a36f 0x46ee73588caa373 0x43e28dec94f1299) (w 0x1b8c87b51bf8b06 0x46fe37191bea1ef 0x18327dcc2c71f71 0x298a306c6390ab6)) (q (w 0x1b7c6f74a638b9a 0x4706376866c9bdf 0xc4a8e1c40909cd 0x1a7a8e2c2e301e2) (w 0x1c0c4ea469f8df2 0x1d4c41749d5858e 0x29da3a9ca7f0bfa 0xb1c06251c78a7e))) (q (q (w 0x26c45e751c982de 0x162c267823f0a12 0x26c61ef8a111016 0x45f212cc2590c4d) (w 0x1b488851cb8e06 0x473e1f68d52a39b 0x3ffa6a8c6ed1aa1 0x35841d783b10712)) (q (w 0x3d841408adaa3a3 0x15da140c69b0dae 0x122c7034f6182d6 0x475636f8280a3a7) (w 0x2fa28ebc0cf0d89 0x12643fd8ad3159e 0x1a3c372894b1636 0x3b941f88e191282))))))) (q (q (q (q (q (q (w 0x3562567c141129a 0x20bc8ecc80b1422 0x1c2a8edc5fd0ca2 0x92c6c4470b81be) (w 0x3744594d898646 0x477e49f91dd911e 0x365a728c5a91ca1 0x2a2223ec40b08fa)) (q (w 0x161425f8689064e 0x95c17e4d9785b6 0x8ca8f0c1b50b42 0x546cb91e111fe) (w 0x4a47fc2db0b0a 0x1a2425e88fb222e 0x102c02b83170656 0x39a411982db0b82))) (q (q (w 0x18d432985851afa 0x7ac0dc89948b83 0x168c5cc83d69afb 0x19743468d7c9b2f) (w 0x17042e381eb1b2e 0x167c329858511fe 0x171c0f58d971aba 0x194c47f85850b82)) (q (w 0xf640dc8d968b83 0x16142e285c303d6 0x1f5a6bec65311fe 0x365c0dc87d79b5e) (w 0xc5c8f08a94a22f 0x445c0f585c700ae 0x194c47f82db0b0a 0x19743468994a3c3)))) (q (q (q (w 0x35f42e091e0a3c7 0x167c8f185c28b83 0x445c0dc8d5d07b2 0x23fe2c288ff1b2e) (w 0x171432e868d1229 0x62c0c68911100a 0x40aa0c5c58511fe 0x16142e0818b0812)) (q (w 0x6360c689108317 0xc4a2e0cb9d1a05 0x3de16d8c2701ee 0xb6c89490db2199) (w 0x24cc63f897891ff 0x24462e885cf113a 0x62c2e685cf13b5 0xc3c1cb8b52973b))) (q (q (w 0x3de16d80f714f2 0xb6c18782251529 0x62c2e6818d0b7e 0x62c2df8ff898ff) (w 0xea4798841e9afb 0xea644e893300e2 0xf7c1d4829b1265 0x8cc0da82570b4a)) (q (w 0x31fc6be837f0646 0x17442e785850666 0x6342df88ff07e2 0xc8e5ce818b0b9a) (w 0x23fc07b81911221 0x62c2e6818d0b7e 0x3dc4bc8323168e 0x6342df88ff0b9e))))) (q (q (q (q (w 0x3207bc18b0b9a 0x473c7e184ff08be 0x1334299812e8647 0xcb4830850707ce) (w 0xc8c1ec80f11e76 0x102420184bb0d12 0x63416d858501ee 0x24f207bc18b0b9a)) (q (w 0xd5c5a98323990a 0x63416d8a8916d6 0xcb607b818b0b9a 0xc8e19383230465) (w 0x63416d8a7916d6 0x2ef407b818b0b9a 0x376417e43a98b0a 0x2dac19182f889ff))) (q (q (w 0x63416d85850d12 0xc8e07b818b0b9a 0x64417e833320e9 0xb6c49989791222) (w 0x62c2e885cf0b9a 0x249480e89a48b7f 0x24460da8f6891ff 0x2a5418b80eb0b7d)) (q (w 0x17340c682db03d6 0x16141f389110316 0x44a41ed432d865a 0x17340c68323065a) (w 0x2d2a191c3a90316 0x4a196c39316a6 0x5ac78845bf8c5e 0x16fe31f85be8c5f)))) (q (q (q (w 0x7ac2e5832305b6 0x1f5a07bc0f70b0a 0x62c2e680f72252 0x2dac4c840f78752) (w 0x40fc1d5418b85b6 0x32c2191c4870762 0xe641e043a9991e 0x167e47d859e9223)) (q (w 0x3af249ec0bf02f9 0x208a0f5c1eb080e 0x161447d859f1df6 0xb8454644078b9e) (w 0x97c2228a768b3f 0x34fc1d883ab0d66 0x5d44c144459d4a 0xbe416f8dae9307))) (q (q (w 0x35ba5a5c2ff0372 0xf41844b9d82d6 0xf639c870d01ca 0x159c2b5850b1f29) (w 0x43b453b40e59f26 0xc1483c83068e73 0x323e20684e698ff 0x1a543378edb0db5)) (q (w 0x147429288689963 0x35f67bb818c9adf 0x24326cbc6e31d71 0x1bbc321490d8ba2) (w 0x22e122808a8c87 0x3f2a122c0ef2155 0x1bcc7804eb98452 0x35c636f8d708de7)))))) (q (q (q (q (q (w 0x1b0a76dc1732011 0x155c89346c38d42 0x3c062ad91ae9df7 0x3722196c3970659) (w 0x1b7c6bf4dc98dc6 0x291e36f8a469aff 0x183a297c52f1505 0x36248a4460f8bd6)) (q (w 0x3cee2ad91aa9507 0xd6a7b4c4772369 0xfcc8ab435b8df2 0x324e1e88c929eef) (w 0x415279bc34b1e6d 0x3b2c7174f958a86 0x3f0e03691949c5f 0x103a349c0710d25))) (q (q (w 0xf447d1440f91d6 0x11163d0844487a3 0x31405e82750161 0x11847e2814e84eb) (w 0x23ae04d814e8f43 0x386a530c5eb14c1 0x32ca70dc6eb0d42 0x2a546244cb3952a)) (q (w 0xa561a482949f47 0x19f459282710b89 0x3b7e3778ede84e3 0x32027e2c00d0fad) (w 0x13b43574c81844a 0x8dc2c74fcb8d2e 0x3c0788c629ff3 0x40261c9830e98c7)))) (q (q (q (w 0x28c20fecd2d03f9 0x15547734a3186a2 0x11b413290509a5b 0x1364515830709ae) (w 0x40761688a0b140a 0x3b12307c60f0ca1 0x346458d4afd95fa 0x8a411782c89a33)) (q (w 0x99413685b48593 0x10841bc841e84db 0x40ae780857c86f3 0xbf482ac3a106f5) (w 0xe1c0389124a0c3 0x2fdc3c98308a0eb 0x41e60c890e08f27 0x429a1bcd16506f1))) (q (q (w 0x102c6ed50ab9316 0x363614c8d8c8817 0x92c60a8c530595 0xb2e1cc83c9078a) (w 0x281454e89e51ca1 0x314e073904093cb 0x384447150419986 0x273469989dd21b7)) (q (w 0x44968c489b71e5e 0x277a820d04112c9 0x32041195125a24a 0x1c5c53c8b6b064a) (w 0x43c2192c4bf05be 0x277c3478113077e 0x449e526868e8e2f 0x3028a4c3a313be))))) (q (q (q (q (w 0x314c4b25157815a 0x1ec03a87d498a7 0x351e3768d46a2cb 0x465607680e90fa9) (w 0x278419990f113bd 0xe1c1848a0b0f52 0x35043438e64a1e3 0x277c8d7cc4f2357)) (q (w 0x43c40e591b5939a 0x26a4892893511c6 0x1322878cc53232a 0x277a892c4bd0a3a) (w 0x4628f0c9b72312 0x28248da50aba156 0x460c471854307be 0x38948ca87d51352))) (q (q (w 0x44c72e811900ba 0x3af23ead0ab23c2 0x29e48b24a0987e2 0x3b641d588790666) (w 0x29e40a483249d7b 0x52486843259e2e 0x26a453d86910976 0xc948b2817d08e2)) (q (w 0xe1c4ef8ebd0f52 0x47842af89190746 0x45449a88e30faa 0x452192c71712f6) (w 0x259238bc98b214e 0x246438b83250316 0xb246cc89de8317 0x3a0c0588453017e)))) (q (q (q (w 0x2f74640837b09fa 0x524662914902fa 0x2dac6ae8cbb21fa 0x3ac89482f905f6) (w 0x410462982db01ce 0x4348f0855f12ca 0x36da164c7d50316 0x3f8c78580bf1b32)) (q (w 0xdec05884fb0496 0x5f46408cc51ada 0x3aac17d814905ba 0x465422c80350066) (w 0x29ec5f484bb01da 0x62c08691e10abe 0x323487843258faa 0x62c4bd89df064a))) (q (q (w 0x62e8a482c90602 0xb26625802d185d 0x354a192c2db0625 0x64472d44fd8a6a) (w 0x17f417c82fb0666 0x1f5603889ee8e2f 0xa441a4860916ad 0x10ac67c90e69233)) (q (w 0x26364c685410a7a 0x46ea4f7c29f17d5 0x126432d88370ffe 0x24fc14d91bd0bfa) (w 0x2d5e4a691ad0282 0x2502629ce191299 0x17f45ab8c5303f6 0x24e20fdc29b237a))))))))) (q (q (q (q (q (q (q (q (w 0x41b20fdc1fb21ba 0x71c2d84b5787be 0x19d42c84c538c5a 0x356e1f98d5a99f3) (w 0x36de19c82d71dad 0x352e3ff8d4b1319 0xebc5f087b1039e 0x352c3d841cf851e)) (q (w 0x343466c803c9a97 0x2634401879d0e8e 0xeac3bb877d0696 0x24dc0e78db713b2) (w 0x24ec4a790dd1272 0x44e46a5403d928e 0x251c01e87a90f5a 0xf649b894f1276))) (q (q (w 0x282c5028b9b0609 0x2e6e1f484ce839f 0x23ac11482551599 0x4442566c4cf143a) (w 0xafc1594d4b893a 0x36642068e088567 0x12ec6a04e09886a 0x3af625d8ed29cb7)) (q (w 0x252a567cacf2026 0x38644a08d9516ba 0x10446c14d9580e2 0x3654208ce191282) (w 0x371456f8c989b2b 0x28445028a9d1a7e 0xf8c5d1873f0e7a 0x174c4a189451232)))) (q (q (q (w 0x2b5c24c894b0bb2 0x24ec4a38d950822 0x2b3c86e8939127e 0x1c470c8941129e) (w 0x2d6a208c3df1c8e 0x1fe450886b3074a 0x3f9472384991636 0x252c01e8381070a)) (q (w 0x24dc7bb8ea31a66 0x437449c894f1276 0x2b3c49f8e191282 0xf6208891b07be) (w 0x160424c8bbf1029 0x34cc4a289431296 0xf479783011f2e 0x24fc49d84111236))) (q (q (w 0xf670c8941159e 0x250c4a28b392095 0x24fc4a78f971e5e 0x250424c803d159e) (w 0x1aa47ab43a59c32 0xa6c4a4904d0f92 0x253c1d2891b2326 0xf486e893901fe)) (q (w 0xe9670c89410932 0x25144a48f2f1235 0x2c6c3fd8ad31fd6 0xf4567893f074a) (w 0x252c70c89410932 0x2c6c2888778807b 0xe963d687fb17de 0x13d2208cd330079))))) (q (q (q (q (w 0x24ec6cc894500e2 0x246c49f803d0c8e 0x10464a78acf0822 0xf42088e711285) (w 0x10461a58c9e807b 0x12d42848e4b1195 0x2d941ef84cb099e 0x17744a185fd0b02)) (q (w 0x3cbc4a28b390d22 0x2b3c49f894f1236 0x2504689894b0932 0x10ec45448cb9c32) (w 0x15b47ac88028877 0x10ec454c34b0a2a 0x250424c805d129e 0x218c86e89391c32))) (q (q (w 0x344c4a588cb00de 0x432201ec03d110a 0x26c221dc34b0a2a 0x163c64c8a391e8a) (w 0xf844058a9d106e 0x30a43e087bf1662 0x251459c85810842 0x12642fe891b1e5e)) (q (w 0x1a3c372894b03f6 0x24fc01e893b128e 0x253c70c8941159e 0x1ff48dd41fb9286) (w 0xf424c84210f8a 0x313c59c8e191282 0xf6567893f03f6 0x7ec01e8e711295)))) (q (q (q (w 0x150c52b8f40807b 0x1fe43388ae883f7 0x150c7a08a5910c7 0x232e89a91a6910b) (w 0x246624583f315b1 0x246e29e84b714b1 0x4442349c6930fed 0x173448549378ac2)) (q (w 0x1b0e37786c29217 0x24e61198b251601 0x15aa49dc69b0e09 0x11142b6493f8916) (w 0xb2a4a0c5150696 0xb2e37783591876 0x468a1acc3850e45 0xe147f249438c0a))) (q (q (w 0x251e02581f2928b 0x25324a5c5291ec1 0x1204029403d807a 0xf1467683c880a7) (w 0x1bdc55046ff8dfe 0x1e743b881fc929b 0x155c5ec41fd8386 0x244e489803c929f)) (q (w 0x29224d8c55720fd 0x2d4c01e4a578aa2 0x2b3e1b3803c9543 0x39a2574c4471689) (w 0x1b5a59cc5850b9a 0x150c6de4b458d42 0x14ae37b852a96a7 0x2082193c3270465)))))) (q (q (q (q (q (w 0x2c6a5dfca77051e 0x156c6884b139626 0x2fbe8e187d697b3 0x470a614c5251735) (w 0x23b401e4c9f81da 0x34460868e2499db 0xbe269fc2d92339 0x365634782db077e)) (q (w 0x28c20f9c27903e5 0x301c4d94e25a196 0x3b760b68edc9c8f 0x133a7abcdc713b5) (w 0x211628486a9108a 0x29227a4c5591e91 0x3aac5f44f618a3a 0x291467782fea027))) (q (q (w 0x35b21b3c367067e 0xb543e64cef9e92 0x3cc07887d68f9b 0x41062948f169e93) (w 0x2cf2825c5551965 0x117c3134b3d9e8e 0x12c02483149e8f 0x306e60d803ca0ff)) (q (w 0x532207c40f09c5 0x264271c3692302 0x49401e40998452 0x13347218fa6824b) (w 0x54c33f8507065e 0x79c054828482a7 0x79e0c5889e8153 0x1614197d0a91045)))) (q (q (q (w 0x33aa283c1bb0b9e 0x382c314849917a6 0x39d2411c5cf0b0a 0x2ee457883ed08be) (w 0x3eaa578c5cf0b0a 0x208a5e9c2ef01ae 0x3832411c7c51066 0x15445a24e0b8ce6)) (q (w 0x39d61a28de49c87 0x33aa853c6e92129 0xf8c06f819f0f82 0x1d0c5d1419f80ce) (w 0x42ae03890a9826a 0x664405884519d1 0x18fc2018f3a908b 0x12ec76a917a9e77))) (q (q (w 0x25948d98950a193 0x20cc865cf5d1b8e 0x132428485690ffa 0x3cbc48e8c4f12b6) (w 0x12ec4b089590932 0x396c7b38be8a1bb 0xd2c5f14f67989e 0x22ac4a8882f0bfa)) (q (w 0x43246e390cb1f5a 0x132477285090b76 0x12ec86e8e5b0a76 0x3cbc48e8c4f12b6) (w 0x1a444b089590932 0x132c8618d408b77 0x30dc0a490fc97c7 0x22ac8d782fb05f2))))) (q (q (q (q (w 0x25444468411007a 0x25945f186871b8e 0x256c2dd89570082 0x2564797891d189e) (w 0x42ac4a845bb92c2 0x221c6e3891d12b6 0x3cbc4b089590b76 0x1df22ddce19189e)) (q (w 0x382c1774be38692 0xb2e0b682ca9c17 0x3eb642385091761 0x398628a8e611ee9) (w 0x25dc62b8b55117e 0x37c40c58dc7152a 0x3bc4d288df0a86 0x226c5448b6b192a))) (q (q (w 0x432616d89b3031a 0x333e3748ccf1bad 0x4143388f750009 0x200c3a38e3b19b2) (w 0x159c3fb8a051bfe 0x27744c78d7900be 0xe7c62b405f92ee 0x1ec440189409af3)) (q (w 0x1cfc3a287471422 0x145402f85411746 0x27744bb8ea3131e 0x37cc45f405f9366) (w 0x333c6bc82e700be 0x37c401082db031a 0x432449889b3031a 0xe5e1cb8c56999f)))) (q (q (q (w 0x39262bc1c116f5 0x35841d882910512 0x3eb43d587f91baf 0x25dc1a288df0a86) (w 0x263c4d989bf1b8e 0x333c01e8931139e 0x1044ee85bb1c32 0x375a71dcc4f1e5e)) (q (w 0xf7c5f44dd78a86 0x1abc3378aff2193 0x203c1a28e3b134a 0xf43c888550f1a) (w 0x3cbc49885bb199e 0x2bfe62789bf1c32 0x3d9a5f7cf4917dd 0x142457f4f6781de))) (q (q (w 0xb3c34385f70992 0x3864667803d068a 0x26fc79789310b76 0x2e8c44d4aff989e) (w 0x12ec7d687090e7e 0x25dc4ee83450d22 0x26944df8aff1262 0x333c01e89dd1c76)) (q (w 0x313c79785bb1c32 0x3d9c2dd470992ee 0x44bc54388be95ff 0x12ec57f889b00e2) (w 0x24c44df89770e12 0x16ec70c8ccf007a 0x38ec4d28c4f1e5e 0x2fbc1718c468e13))))))) (q (q (q (q (q (q (w 0x371c3844a879e92 0x2bfe03885c08e13 0x1c48704bef868a 0x2fbc14d89c30332) (w 0xccc33f8f08988f 0x14d468184cd0cb6 0x477c3d783df1072 0x1f4409a8b331ea2)) (q (w 0x3e844ce849900e2 0xf414d8c47007e 0x2cce6ad8d9a8fa3 0xb5406b884b0201) (w 0xd1424c8bb51666 0x39d428585fd033e 0x196c89d898c9097 0x28444198803137a))) (q (q (w 0x2cce39f87430e8e 0x35c2438f770f9d 0xec44de913c976b 0x1ffc3d58855131a) (w 0xd143c78a8f0f22 0x214c3ff8b1a988f 0x17f453d85090662 0x24a448f89350663)) (q (w 0x36f45629110999f 0x38ee24c8ac580e2 0xb6c0c68d791be5 0x333c01e8411114e) (w 0x371c49a8929123e 0x16ec7978c4f1eba 0x2e5c71e4ccf8e12 0x12ec3478abb09ce)))) (q (q (q (w 0x371c4444e3d8b76 0x2be401e888d1e13 0x227a7b3c89322ea 0x3d247b38fa19eba) (w 0x16ec6278e3d01de 0xf271ecccf0e12 0x12ec5624f678042 0x45d457c4fad8932)) (q (w 0x38f47d68708a197 0x10c8134ccf999e 0x44445bd90e104ba 0x38f60cc849900e2) (w 0x267424c8b5311b1 0x43766278709199e 0x23d419e834f1c79 0x40044fb87289c7b))) (q (q (w 0x12640cc85a91c7a 0x2d4c47147298e12 0x126407f82e706c2 0xb4c02190fe86c3) (w 0x1f1417889a31692 0x1cfc3a18a8f0eda 0x268e0388199020e 0x3b045378f6f02a5)) (q (w 0x268c8ef836d0a6a 0x25ac4be89a90dea 0x1ca42d48361147e 0x333c07f87d121ba) (w 0x313c797870905ce 0x25ac44689a886c3 0x4640b188788deb 0x238a394c05d00de))))) (q (q (q (q (w 0x1ca409a87fd1cd6 0x2a4452e41358932 0x223444f8135107a 0x133c4058b56826b) (w 0x37942b585090ff2 0x1ca624c88cf0a86 0x44c08c807b107d 0x196c14e886502c6)) (q (w 0xd444568845105e 0x22244bd85fd0e52 0x6647ae86f5026a 0xd843848ccf0932) (w 0x1ff473541358b76 0xf7c21187c511b2 0x1ec6d74423899e 0x44c08c8e5d01ce))) (q (q (w 0x108a3e8c1630e53 0x21bc0378bc10a12 0xd1421d88b70fa2 0x267414d80411386) (w 0x126409a889312de 0x3cbc2dd8ccf06c2 0x4d66e38709189e 0x29fa1b0c0411249)) (q (w 0x1f44430831b21de 0x247c2088345114e 0x4084599431b9b8e 0x284c2858bb5020a) (w 0x311c73a83451096 0x247a211c4990bfa 0xc6c44184231b8e 0x2494490892d0b76)))) (q (q (q (w 0x1c246678361126a 0x3cbc62781351252 0xa6c24c843a826b 0x3dac2de86da8637) (w 0x23b487e830f198a 0x2be47fb86912126 0x371c16d8d791be6 0x4d401e818d1be2)) (q (w 0x16ec7978c4f199e 0x284457b41359c32 0x1b6a1b0c5fd1016 0x413431484151cf6) (w 0x1f7c41781ff1fde 0x6440e083610ed2 0x2a545928af9061e 0x6345448b6b0666))) (q (q (w 0xb6c6bc89ab0bfa 0x371c4b689270536 0x1044db41ff9336 0x2a1a0ffc99b03fe) (w 0x7fc25d86912196 0x2234374896c83ff 0xf4493868f230e 0x16ec38489ab03fe)) (q (w 0x4d470c8c4f1e5e 0x7fe6e3896c826b 0x2cfa09acd990269 0x45ec2644415955e) (w 0x18d420185c88847 0x16ee38090948807 0x16f608087451765 0xbf2384c2570c4d)))))) (q (q (q (q (q (w 0xb4432b483d85be 0x212e18f8a76907f 0x444739807507b5 0x21be61784c887b7) (w 0x2c2a43cc53d19a1 0x7f47db877d1056 0xcf440987c1105e 0x23d48368845069e)) (q (w 0xb4424c81990bfa 0x202c5088b5083fb 0x397c01e48138bfa 0x268e3fc8b1a91db) (w 0x372c01e49f79026 0x1f1483d8d9a947f 0x1d0c1f08a0b140a 0x3a8c0848d810e7a))) (q (q (w 0x29be18089531eee 0x31fa0c7c18f1d19 0x2ed43b18105141a 0xb4418089530ef2) (w 0xbba3b1c0611eee 0x1e3c515830721aa 0x3502506c2d10f36 0x45ec5cd4a878846)) (q (w 0xd147824aaf801a 0x28443d88d3a95ef 0x2c2e1a4873f0e8a 0x4442599c3811b6d) (w 0xfe426d4b3f87f2 0x126427b887c96a3 0x142c34b8aea96af 0x2e6e1a28a5095d7)))) (q (q (q (w 0x1f5a4e3cbd1138d 0x41247ed4c4781da 0x1da408c805d060a 0xd4442290470f2a) (w 0x249c16888f50666 0x2fa46464ccf8bfa 0x46bc1648e5f022a 0x26ac3478ccf007a)) (q (w 0x173c7238c071122 0x4d418086910ba6 0x8aa667d1871e5e 0x282c50886ad0ce6) (w 0x17f468187a90f56 0x11443fa422b9136 0x41b23facde90afe 0x6440b58a8116d2))) (q (q (w 0xccc1a582fd10f6 0x12f41ef87f50456 0x4d426484cf0d0e 0x226c449888d007a) (w 0x8ae79788831812 0x142429490bb10f5 0x17f479788830456 0x1b9c604889b1126)) (q (w 0x222404e889f189e 0xc1469f83088457 0x224217ec30112a6 0x3ad2115cccf0456) (w 0x2f9c4b647f58c7e 0x2a0666781351c32 0x21b45b4ce45235d 0x26ac446803d215e))))) (q (q (q (q (w 0x36644d99187189e 0x162c1b04be7924e 0x22d41a5858ba3b2 0x1eac4368a1102c6) (w 0x17f45f383af215e 0xa6c62789ab230e 0x25b44938d991366 0x3cbc6678a810456)) (q (w 0x7de16881f68457 0x373211fc23f1f31 0x379a540c63f08ea 0x1e741824be7988e) (w 0x38641154c4785a2 0x333e809803c8457 0xc044a9834f2309 0x162486183ee99a3))) (q (q (w 0x25ba69dc1350602 0xf269dcd3b189e 0xfa44b781fd235e 0x4d42d48d3b07ce) (w 0x449c4b98f2f123e 0xf7c4b5822b12ee 0x33d42328d2283fb 0x133c14584bd0a66)) (q (w 0x20bc32d86510996 0xd4419e8845115a 0x25cc2d488f5069e 0x4521f4c5fd123e) (w 0x1a1c42f800701fa 0xc042658cc7235e 0x25bc1f4803d026a 0x3cbc24c81fd189e)))) (q (q (q (w 0x7f61158977224e 0x3b546d043e997d2 0x29ec25d88ad0a42 0x25bc48f88f506a2) (w 0x12bc49e8118908b 0x456c00380330162 0x3b545438c4b1902 0x12ec86891af08b2)) (q (w 0x8ac2af8f2f14f6 0xf422cc691189e 0x1a9c7978c4f108a 0xfa40fe8977224e) (w 0x2f9c0748de683fb 0x21163658af107d3 0x2ff20fecd9903f9 0x7f242fcbff20b2))) (q (q (w 0x101a0fecf091b8e 0xb94203c5bf0862 0x50444745bf8452 0x2f9e25e8e6e927b) (w 0x162e50885fd0b15 0x4d40fe8b570455 0x12245914d23911e 0x369443e8ab309ee)) (q (w 0x1a9c2af86e50c66 0x223c09a81fd0456 0x1624691889b0ba6 0x224c2c289849647) (w 0x2616691889b1646 0x26fa591c2f90079 0x236427b84991b32 0x7f41158135189e)))))))) (q (q (q (q (q (q (q (w 0x34ee627899c9a47 0x338c1d74d239a46 0x2494691829b0bfa 0x7f409a83871e5e) (w 0x36644d24ce38456 0x2e42671c8d519c6 0x2e6c46f4da58d0e 0x223478788c89b6f)) (q (w 0x36de16883451b6e 0x338c6e5c49909ed 0x373609a822b03fa 0x12646fa8da516b5) (w 0x3734464829b19ca 0x8ac0fe8db7007a 0x348c2fe81351e5e 0x58c5b44ce58c8e))) (q (q (w 0x3cdc24d88bf10ea 0x237c01e838709ee 0x7f41158f2f1b6e 0x4d46718d23130a) (w 0x204a27bcd9919ca 0x12ec265882f07be 0x3eba49ed04d127a 0x1ebc74488330c52)) (q (w 0xd144468d0311b2 0x3cbc464829b0456 0x11645f4498583fa 0x237c4c2803d08b3) (w 0x13dc35381fd0746 0x13442fe893c930b 0x261443e493d8932 0xe1c694803c930b)))) (q (q (q (w 0x2da60fe8985026a 0x7f41d1845909ed 0x338e5b484598d4e 0x7f422c893d1105) (w 0x3cbc27b8b690456 0x3a243149144927b 0x24f467188831126 0x261409a83871e5e)) (q (w 0x3a2a49ec22b03fa 0xe8c1138e89108a 0x24f444d81fd0d4e 0x116401e44f789ee) (w 0x24c427b89bf162e 0x26141c3893d1136 0x36640fe81351e5e 0x11647ae89c288b3))) (q (q (w 0x3a2c525884489ef 0x366427b85cf1d12 0x89e0fe83a3044e 0x313c4e180411339) (w 0x10622c8f2f044e 0x1044498d4f113d 0x372c471404188b2 0x36644ee89a9044f)) (q (w 0x8ac09a81fd08b2 0x13de76a8a868457 0x230c2c488458976 0xb446cc89dd0cae) (w 0x10449a818b007a 0x4d479781fd08b2 0x1b7414040418456 0x1067ae804083fb))))) (q (q (q (q (w 0x3e82115c0f51d95 0x3d52020c4590082 0x3421e44598696 0x24f66be83d8887b) (w 0x3d024c2c5fd2175 0x25dc46788130ff2 0x8258bc96f149a 0x1714268865d100a)) (q (w 0x2e5c2e98c510ca6 0x1ef41ee87d707b2 0x194e79780411002 0x197626490fd185d) (w 0x376a329cf170ca6 0x19741ee87d70ba6 0x3cbc09a83010ca6 0x10dc46b43dd9e2e))) (q (q (w 0x24d2329c0710536 0x24a449888a70822 0x3cbc7324805923e 0xf746278687000e) (w 0xa6c5f543dd8992 0xf470c83dc96d3 0x2e5e0e7873c87bb 0x3764195868120c1)) (q (w 0xc0477d87f50da6 0x155c31f868b026a 0xcae37385270a52 0xcac628c0131f89) (w 0x30243738e8b198e 0xcae60385250a3a 0x461a671cff51335 0x26ac45a896d130a)))) (q (q (q (w 0x261662780411a32 0x26cc45f805f0041 0xcac2848041130a 0x174c62783dd1b8e) (w 0x867ae803d0d22 0x3d740108805124d 0xf746e3832b1e5e 0xf434885d3189e)) (q (w 0x2b8489a88fa8043 0x236202fc5850b9e 0x2324402c8df2156 0x2b8658b914f130b) (w 0x249c4d9865312d9 0x3b546718ae10ca7 0x10409a83df098a 0x17c2848cc718a2))) (q (q (w 0x14cc6cc8dc71e5e 0x131619585350a42 0x194c7258985119d 0x2fa42658ce3096a) (w 0x4d47978041098a 0x14842998d9900be 0x14241958dc70a6a 0x20168a78804898b)) (q (w 0x20144bb900f119d 0x247c8a788c8900b 0x3cec6718509100a 0x17c6638c51098a) (w 0x14d429085331b32 0x4d4797832b1b8e 0x1a0427f405f8082 0x194a262c6d31432)))))) (q (q (q (q (q (w 0x3cbc020813500be 0x841958dc71b32 0x3142010c03d07ba 0x16e4326405f802e) (w 0xc044a987ab0e7e 0xbf650582fc8657 0xf7614981952009 0x468a27fc49b10e9)) (q (w 0x28521eec3dd15ce 0x193629e850b0d2e 0x10f2329c5411231 0x1434750443d8026) (w 0xc6421c48058a7a 0x974134901a8873 0x1c486840a84d3 0x2d8c69549198b0a))) (q (q (w 0x261606f8067174a 0x285628f853100bd 0x209a570cf3b1536 0x3892032c0df00ca) (w 0x8406e813505a2 0x23ec6ce48278082 0x29ec265851d0a4a 0x354a573c4bb182e)) (q (w 0x1acc6ac83df0a12 0x1e3440783510bfa 0x461c518879110aa 0x10409a802105a2) (w 0x235c4f0896c962f 0x2c5c4d58e8b0dd2 0x1eac1a88d991366 0xb448c38a31151e)))) (q (q (q (w 0x266c02081350042 0x209c4d44b179c32 0x33c6d74b639eba 0x1b143658eed1576) (w 0x16145788e891d16 0x1b1632384bb1eba 0x24d2578cf2f1269 0x10424c8f2f158a)) (q (w 0x2b167ae88270976 0x2b14628cd9913b9 0x3d7458b8b63104e 0x1c1158422904f) (w 0x3fc09a83010012 0x396c115c4bb0082 0x366436289dc8847 0x3d744618f5d0846))) (q (q (w 0x22b462784228d8b 0x42406b8486958b 0x2d8e6cc88de962f 0x2d8c46c83310041) (w 0xcc63628135070e 0x35b42fe8e09117d 0x1c11586b3116e 0x284453d8d410a12)) (q (w 0x12ec1988ab90f56 0x3d745628345189e 0x8441386c50abe 0x1b168d08f568663) (w 0x22de72d86e91d15 0x22dc1158e3b114d 0x10425d8f2f0d8a 0x2dec06b8cd08457))))) (q (q (q (q (w 0x2fc2362c2d11716 0x1b1639f86c5151e 0x2e8a45bc6e920b5 0x1b1616880650d8a) (w 0x8ae413822b0661 0x313c57384231169 0x133a115c8270456 0x2aba198c5292066)) (q (w 0x37a419884c9097a 0x5b42948e8b0afe 0x1c04413822b1166 0x108e2eb8ee28663) (w 0x269401086f5124a 0x8ac1988f5d1812 0x2352198c22b1a76 0x26a409a80211736))) (q (q (w 0x1d0a380c22b1eba 0x24940388ba31046 0x266c46590a7134a 0x1c044b580410662) (w 0x1e2c78247018456 0x10c390478b8d5a 0x18408491110e7a 0x2ae423983a48e43)) (q (w 0x25ac16686510ad6 0x284441987ff0f52 0x1e6c5058797214e 0xc1c49287950f32) (w 0xb44180895316f6 0x12644d081350042 0x266c6cc89a50bfa 0x26747ae89a90662)))) (q (q (q (w 0xe9611580410e02 0x194432d82630ef5 0x28444199037137a 0x17f43ca8799151e) (w 0x4d41328c468f2f 0x209e0108839074a 0x26f44138ba31515 0x1d1c3c88a11206e)) (q (w 0x26842d48839105e 0x1c847ae89a90bfa 0x269424c8701133a 0x8ac198899b1b32) (w 0x4d4020802105a2 0xf746554827874a 0xb4418089531716 0x3e6c06b82389197))) (q (q (w 0xc044a988cb1516 0x3c1211cc2d10e42 0x8e419e8bf122e6 0x1c842fe830112a6) (w 0x232c545423985a2 0x203c42a89bd14d6 0x17f411c878d0f22 0x33d211cc2d10e42)) (q (w 0x26f4535856b08e6 0x1e6c4058a110ffe 0x196c7a282390f2a 0x16a41d288270ca2) (w 0x17f40cf84991342 0x1c044ce8f5d1352 0x846cc89a5026a 0x8ac02083311336))))))) (q (q (q (q (q (w 0x8ae2438108833f 0xb444c2876314dd 0x3cbc49642399d46 0x14441f089f68663) (w 0x16a41988238874b 0x12640cf8021026a 0x40c211cc041074a 0xcf439e81c909a6)) (q (w 0x2e8c6de90df2222 0x1c447a83dd16f6 0xc044a984990472 0xb440cf89850bfa) (w 0x8e60208021026a 0xcf40e48a850e7d 0x2dec86f8109069e 0x254c038819911ea))) (q (q (w 0xcc616889850602 0x25cc45d816d116d 0x84199834506a2 0xc1c2dc8f9a874b) (w 0x215406b879d0e8e 0x24b41d28d350f16 0x16a42f88221135e 0x3d74168830112a6)) (q (w 0x8860208021026a 0x1e543cb841723b1 0x1c2c389875f18fe 0x254c084810500c2) (w 0xb444c285fd0602 0x19c434b901c87bb 0x476481b8c4107c2 0x1cfc39e8a8f1422)))) (q (q (q (w 0x105e2fe830112a6 0x105c08280d707b9 0x99454543dd8662 0x41439e8a0b060e) (w 0xb4400180d7141e 0x3c6c24689c68007 0xfe4834872118ea 0xf4413289751f36)) (q (w 0x282c5028a2b060e 0x1cfc39e880b1422 0x26142fe830112a6 0x311220bc33105a2) (w 0x31fc3ca87971016 0xbac38587130ebe 0x105c084810500c2 0xf741a7833d0006))) (q (q (w 0x261411c83310442 0xb4418089530b52 0x63409a8041033e 0x8e62fe80210c8e) (w 0xb94606847f080d 0x3d7400385070452 0x31ec007802105ce 0x16140cf84d10b9e)) (q (w 0x2ed2198c1350602 0x4240828b1b0a22 0xc1c3cd87450ffe 0x24b474483310382) (w 0x254c7518f2f1252 0x4d401082d10602 0x1040cf82390c8e 0x101e627892887bb))))) (q (q (w 0x3c1421c834f0e65 0x1c2c082873f151e 0x2fb463f8caf0ebe 0x99484485c50072) (w 0x16a451583070382 0x84168830112a6 0x4d4020819f09a2 0x25b220bc5850bae)) (q (w 0x2f4c1a290a711e6 0x30341f88c7517a2 0x1e545088a8f05a2 0x254c0848061160a) (w 0x105c3cd87450602 0x63411c83dd080e 0x67c09a80210c8e 0x4398082)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150187975286545047489691332583443),(2,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,3992298951315569400473496666271710353914265616),(16,16711999540),(21,515044718053547161499015979150),(29,3468280650071824998407),(30,1474612),(31,1139537711398584407),(32,16711999512),(34,15827621688108371738631),(39,122607224676495),(41,15436669071),(45,69823804943402543954854023),(47,131956026753228),(50,3726481021160122425349),(57,15089733919008555704326),(68,1052281677784264068520481103889),(69,1207024624592855044),(76,7121222423158889529477),(77,108313439240333),(78,16980582625),(84,71938096854073946101915783),(101,15975249690491451768851),(102,6936696433976968110220),(113,1033125766064871882756),(114,7139717697535322645810782765695020),(123,127008962437301),(124,117659959230615),(125,104465887043719),(142,124824616366435576399953939),(146,106115154288692),(147,10404391531424638009371),(152,121508518387858),(154,16711999542),(157,11806335077677747380245),(160,1761373),(163,467994533489602041545992814728),(167,623988277804270929959900651660),(169,75868839964450592977559692),(191,51509734915701146394773334972493348868),(192,9445872508950931800237),(193,9445818456959444263057),(194,16980386007),(195,1139543210634780829),(197,138550613057660),(198,1966243),(199,846783026873813153361846353924),(207,16711999574),(208,262460819671553603842240454660),(209,10773348923201055662084),(210,10773348927599102173188),(211,732948758531360015135107252228),(221,810742502202318980),(222,1026915284316102788),(223,1026919682631049348),(228,2150098843603716459575852614696964),(231,1860034479557951543),(234,10846928735012546469897),(235,1116978473051824149),(236,262470492369517728868474404903),(243,138550612819992),(245,1040455772629557383),(246,819750800968704134),(247,1035923583082487942),(248,1035927981128999046),(249,1035932929870848134),(251,130868618329269356340879401),(252,11437229051169969840137),(253,436899747228860447),(254,1139547609822363810),(255,136904230830144),(272,5050891968573523648108367999991812),(273,139103321989303),(275,76166901937212008021106743),(277,1788082988123365394),(278,13577312604387119865903),(280,279807395833728110513388732462),(281,102266259734690),(284,1121523309197795429),(287,484580037223544979833145699940831389499438),(288,15385147558008279416877),(289,2150190453584401461496005454520324),(290,824242854582845526),(291,126034501461787381667758092),(292,1031448572636569773),(300,1135037413527748749),(304,1288056434617212954),(308,4169401045560502640679),(310,1612345296145604655),(312,75868876875959185482023074),(313,136349105725449),(314,62871743399174749788635270),(320,1153060607727730850),(321,16040190086),(326,1441187619047596049),(330,1441220604597739537),(338,277330607474187983474303238160),(339,1085498365033455778),(345,1085469776657268881),(356,12147826821),(357,8855450571411897467037),(358,1711436585126076507),(370,837769598330101906),(382,124825501864207505133215748),(397,4612194978515957129245),(398,1117010917370028164),(400,126035017979635242799349786),(401,53171412006145085557781410714598129673),(402,100617462005910),(403,1130507421997170850),(405,1030000268750843009832117837849),(406,8449478085502700003490),(407,5111783786803894572796981974237348),(408,75264487784653366614098086),(410,1333101226581327889),(415,139104060186812),(416,11807303351597028188180),(425,14020088508101261893661),(426,139104865722574),(428,117571946960034927953240108),(429,626470506366834265832541364386),(432,15385147569556372815908),(435,1139542662422470837),(437,9445872508950931841197),(442,9335137972723360481437),(444,812118891499541243854078394372),(446,1135011022027219100),(455,8412706204990915739805),(457,869299743725289634),(459,1040437629077045423),(464,105565935550637),(466,616563963331998152309758320701),(468,1080969473349263401),(473,1008912431551160473),(486,548888),(487,68457533957671618096152682156290940934),(488,881516675298209404273119911940),(489,51682885181447),(490,213861857525859),(491,887298196832829572),(492,896305396087570564),(493,63776814450411633946804369),(494,9187518948948340121640),(498,1459221259950268420),(500,72544072572557129944342660),(503,125358017388676),(512,10920936392636995239961),(513,8892375605649576943782),(515,1121523312083370024),(517,574474002033391397286920388742),(518,126457663250566),(519,4665511348960878653057221526700166),(520,4612194980717128065053),(521,139104395993248),(522,633901471333153050184327233701),(523,6288163541095497403528547333390376),(529,136904701649065),(533,15053020595190753755202),(535,923326993851793540),(537,932334193106534532),(539,2398324453952106733576),(540,616563963479558573758782193704),(541,4612122911576070422557),(542,981900731069595794),(544,4612100385331260874783),(546,63144820480369490933441471402446692412),(548,13577312605486631723077),(551,981897982156013608),(554,1044961022799651021),(556,96718677764131257546252317),(560,138554573168781),(563,13209454080476299665487),(565,1765472634030112814),(568,15237447501881062907935),(574,1126017567943016582),(577,77380144848951916751347888),(579,1787965337627672585),(587,140754468700333),(608,120410953269398),(610,9445804950558608949429),(624,14966907031),(625,58337533764411984635379852),(634,309518863544778468921390080008),(635,1040456872678277277),(636,126035128804232467466305562),(638,139102650925213),(639,1080943082923106385),(643,5111783786803857670274693641601156),(653,307041169708493860410606764060),(661,9335137992517187403981),(662,77380144799411770892746909),(663,1139534413736198301),(667,77380587593317786634698909),(677,262472306053458110236139733022),(678,262472003637517751443241058334),(705,1139536612759691426),(707,15436906723),(709,1878069771674361916),(712,1603336999258103813),(719,860288146155643045),(727,1612349146651181143),(731,13208620918393862373446),(732,18790686727),(733,1121523315909337257),(734,37782326334111840645316616),(735,22747284484472361844671398918730236749254195470468),(736,4169256927622238248968),(754,139103321653272),(756,2398346971949840891912),(759,1035890043883544624),(761,1657386792527700016),(762,1139543209829441698),(763,11363649245956354228265),(764,4611978777144930369544),(768,4169401060401426366472),(771,1603350193599430733),(773,277331515939669825596911108140),(774,139104395911375),(775,61147003104704680988952183158996320300),(783,17181704288),(785,1080994217999302828),(786,1135039063399170220),(787,1135037413527748780),(791,9445746397715199402129),(792,1648378493358686254),(795,8892375605650314879142),(801,123708951240879),(802,9445872508401847091374),(806,4612172460519565484112),(807,812186593374793230410742022193),(809,53332153065480),(810,911213333594141958286417928200),(811,34155880939179279707873309),(814,14765432965),(815,1139542662422372509),(816,1085495616254386338),(829,1544801748974714930),(841,874016801191287238682191536137),(847,9335137989766461898914),(850,1017933926738911410),(864,139104060407996),(865,123709756547255),(866,37782843027594590625800217),(888,141304224686144),(889,139104932896993),(890,623986464415239727803475075113),(894,136905372770529),(895,75264524470953387964514464),(899,1751936540138848260),(900,1135037413527748797),(901,14499438108649850052614),(902,1787965337157812228),(903,228700096462856),(904,15237379927543069704211),(905,1823994134176776196),(906,1842008532686258180),(907,54710460941464293497151580),(908,15385147558008749203476),(909,463922444504588329),(910,3514653),(911,1445717610041311280),(913,1751958533056086060),(914,10920927384338631565337),(915,3318029),(916,824246703007866993),(918,9445768917363543564448),(919,3481873),(920,3547409),(921,1769972931565568044),(922,14352044320389790793794),(923,1035875746742345758),(924,58488567378209362966962027421277470764),(925,13208332681418425950249),(928,3449113),(930,3514649),(931,3547417),(933,3318043),(934,3416349),(935,226505905651792),(936,3547421),(937,37783101291044111588532241),(938,3514655),(939,3547423),(940,14315123785353289572356),(941,3252517),(944,3252519),(946,139103120662711),(949,1589797059492610056),(950,3481897),(952,3547433),(953,14499618272979467206722),(954,34155733387751285439406105),(955,1783483730447679532),(956,14942340130748496445506),(957,1819512527466643500),(958,1842030525603495980),(959,15385147562957692182545),(962,436886548928143368),(964,4611978786491718869030),(965,37783433354932895636430868),(968,3547445),(969,2287643989510520619033),(974,3547447),(975,15827815377532200001548),(976,623994324093756124721187127453),(978,1711436584052031547),(979,3800466176179530096665),(985,3547457),(986,3252549),(988,23689633800),(990,756685010740740136),(993,3023177),(994,3481929),(995,197367706468360),(997,222108194734179),(998,15385134050510213914643),(999,14610298737421724516418),(1000,824245053740425329),(1001,180326148710470),(1002,3579091739244912386068),(1003,131951194325124),(1004,7895967656007152246870),(1005,139104396026044),(1006,2924887),(1008,3449175),(1010,3800421137435886805033),(1012,15101100189),(1015,69952773377026917369617220879855747097),(1017,188023401275474),(1018,1153048513301045438),(1023,3514721),(1024,1008886589873487968),(1026,53332421566493),(1027,11806479192865823432752),(1029,3416421),(1030,3449189),(1031,3481957),(1033,15385147569556373078084),(1034,17115798362060730315556572930930704409),(1036,3481959),(1039,34155954870293305429254226),(1040,2271899778577775274351287710793772),(1041,128457555853060472757297160),(1048,1387177408666705956),(1049,3481969),(1050,139104395993250),(1053,124826203002631686776643639),(1054,103366241058963),(1055,34155880939180379420827677),(1056,14020556928097073471548),(1057,58032239807678381459578905),(1058,127008895590557),(1059,15385575404921151725609),(1061,2150158270771006118244576347389979),(1062,51177427936563469212387987540404125700),(1067,51177427936563469212387985891740778502),(1069,995374690807808016),(1071,9445602259984048193681),(1073,1589839394113216572),(1075,139104395993295),(1076,136354073264332),(1079,14765432996),(1081,2150098845719447346883892655210500),(1084,188022998655063),(1087,188031454339154),(1088,1035946124077375622),(1090,37782510945686460534587423),(1093,139104396042430),(1094,4612194980714980483113),(1100,10920927390935567114248),(1105,140752388079739),(1106,8818548032079724814416),(1108,37783101264010968750694429),(1112,7268841412844082880644),(1118,1585447395251560456),(1122,132506252443855),(1129,1335320),(1134,3579091739246523285552),(1138,14430101654),(1140,2072795),(1141,5111711973284187490642955926216848),(1142,9482513769126442344500),(1143,1116993323170717828),(1144,126458266828947),(1146,4612194980714644938793),(1147,1585335795895246877),(1148,1396151622304153631),(1149,125908712800453),(1151,732933046702085116059212627976),(1153,9298244508218461790415),(1154,15238163630849214046246),(1155,1139542662422733010),(1156,1153045214363574432),(1157,8892371100948961353890),(1158,127008962322565),(1159,307042076661112988414421516332),(1160,869298094457880736),(1161,1085473623941316660),(1163,9335137974922920763554),(1164,70126220964852522183737477),(1165,436899747497435206),(1169,77380144857964065217847501),(1175,18610530701354691351287750754771795977),(1179,3579096243396241727496),(1180,8338874177855457427618),(1181,9482756993748729331904),(1182,8560329691126360490116),(1183,193520556818511),(1184,63145470000283397004500115044417675293),(1185,13577366650331427348521),(1186,20771479616322655426023469253168414775),(1187,1035927981531652233),(1188,1477224662806372377),(1189,1013431975908974737),(1190,76473450493253093336817872),(1191,1153054010859184288),(1193,1491011),(1194,824256598410518567),(1204,139104328909025),(1215,77380144848943670346965168),(1217,9445746393866841890961),(1218,454892702778204165),(1219,12148048019),(1221,12148088979),(1222,1010265462141191375150966825026),(1224,824256599887724694),(1226,136349240836228),(1228,1720389),(1233,228706002673756),(1240,9445818456959310487712),(1245,136904700682340),(1246,1711436585125765173),(1251,4237311749177297981555786200275051154778791982),(1256,4169419078102162186310),(1258,8892402629996791210129),(1260,11806479219254303899693),(1264,1441187618913443871),(1265,1540287703718486098),(1266,68623667167318067974553849695373459522),(1267,15101255830),(1268,202326246514785),(1269,12101573072442370629649),(1270,2892057),(1271,11806479219254303629329),(1272,104465887043734),(1273,106115691282594),(1274,1013430876397641881),(1276,123709488029849),(1277,423386198426460180),(1278,423386198426460168),(1279,3579060201952221798408),(1280,1540284404713701407),(1281,118211594543302),(1282,3383639),(1283,2810185),(1284,1040455772629418055),(1285,3383607),(1286,1059714456471146476718063337492),(1287,279253417023709204),(1288,3416445),(1289,563012082338471996),(1290,139104328851662),(1291,1071984270166614182),(1292,140753462083795),(1293,1802459),(1294,8117549265122436989068),(1295,391858252255797268),(1296,3468379734762661847065),(1297,423386199231766545),(1298,188022797295667),(1299,140754468380829),(1300,140754468831452),(1301,170428463505461),(1302,3121521),(1303,37783101322569310590861380),(1304,11363757328498918924313),(1305,3800421128089433776153),(1306,139104932954332),(1307,819738705199775877),(1308,13208377720165559361615),(1309,139102986444988),(1310,445705566861896854066581479465),(1311,106113879220276),(1312,7674552683927042113669),(1313,4169459609949992255536),(1314,139102986444981),(1315,9335137982619367956642),(1316,1013431976714576025),(1317,16980582632),(1318,17247993920),(1319,2941271),(1320,292766964819337247),(1321,1153058959735447742),(1322,1855536379099578448),(1323,1013430877135839385),(1324,3579091739247999860806),(1325,2892097),(1326,4169401061503622676521),(1327,29319919473864323361112112),(1328,14020390286112150470763),(1329,1085494519158989007),(1330,139103322210492),(1331,309521886228302928163606331430),(1332,2629943),(1333,14021128846212858257453),(1334,869296994543542434),(1336,3023207),(1337,9445872508951536042172),(1338,1400655221931507743),(1339,262470492037476332793191841836),(1340,12617949331),(1341,1802455),(1342,104465886789779),(1343,13577366650332836798481),(1344,9445773419313031143590),(1345,77380144830929270763659426),(1347,125358420115613),(1348,12617965749),(1349,262474118076930293647676858374),(1350,105015844151461),(1351,3416373),(1352,1134975282328625239),(1353,56630687752233),(1354,105015642783906),(1355,562980193548083225),(1356,15101255837),(1357,1139537714083274914),(1358,3383655),(1359,1544803399852982332),(1360,869298643609600052),(1361,116010759012502),(1362,16980385980),(1363,9445872513899069612189),(1364,689133764974657566),(1365,85838345315539249942134796),(1366,3800421130838347259945),(1368,9445872482559699689625),(1369,123160269340877),(1370,3121509),(1371,1391681012522254396),(1372,1441220604597878837),(1373,14899929238),(1374,226503757905980),(1375,4612235510912603635741),(1376,30527590802285351592599560),(1377,1071980421272051902),(1379,123709756727446),(1380,684600476050317336),(1381,684582881716527128),(1382,5111711979631048043613161822240912),(1383,139101174472756),(1384,14094467165),(1385,3449161),(1386,1612356293946564646),(1387,436899746759098376),(1388,436900846270726152),(1389,140754468847838),(1390,463918594066391081),(1391,2150190453584585897409895756611588),(1392,77380587588828482806227106),(1393,1139514621721690274),(1394,3449129),(1395,15503990999),(1396,1711436586065436741),(1397,4612122919274396909628),(1398,4612235510914415722556),(1399,240186664709712207524212817951),(1400,1135044010798186536),(1401,1387141674270367780),(1402,11990861078954968186946),(1403,11363757335096324431892),(1404,12282405028),(1405,906265804603555089398026919989),(1406,9335178530957926088861),(1407,508942496047636505),(1408,1126024165750956215),(1409,3121495),(1410,3514711),(1411,2810167),(1412,10920927384338698674214),(1413,1265580220942393389),(1414,11437990184797373653045),(1415,4612172460519632535612),(1416,77380144655275139454468253),(1417,4169401060404111065148),(1418,3579091739246523301948),(1419,14647975838708488413205),(1420,2398355985748044693524),(1421,193521630584924),(1422,633898146676441616215547707565),(1423,4612235510914550038588),(1424,9445818464106941382829),(1425,12617924660),(1426,138000387637410),(1427,4612235516959917588540),(1428,4612235516959917514800),(1429,3468379744108645072934),(1430,3468379737511575330854),(1431,14020088513050473668653),(1432,3514697),(1433,68723839295543),(1434,103374594995273491332653087),(1435,63143522693401077372461681260232409148),(1436,1085494519158710445),(1437,1585329197751713809),(1438,5192893615154119108663922715328674),(1439,391857149724131335),(1440,153934379556881),(1441,12101528030948404568089),(1442,140752388317374),(1443,103366375415972),(1444,12101573072442370629657),(1445,1031427680908656753),(1446,436899746759081992),(1447,1477242806694625348),(1448,188022797295623),(1449,3579060207450451075097),(1450,851279847053607069),(1451,45943350546413563970773016),(1452,4169459615997507649616),(1453,4169450602750603296816),(1454,508960090381402120),(1455,194069171585092),(1456,141303955292272),(1458,3984951637365066612804),(1459,12986944727638283509791),(1460,11806479219254303727645),(1461,12148162733),(1462,2695449),(1463,360326454774497288),(1464,92368640614409),(1465,4169401048307872243732),(1466,3579082725447514095624),(1467,9335097462319832473764),(1468,279253416017076232),(1470,7707939643711728517207082945978490),(1471,2629913),(1472,292766964349345812),(1473,292768063860973588),(1474,1396151622304055327),(1475,140754468847806),(1476,2029380561430705807380),(1477,3726481021160122425364),(1478,153933305774085),(1479,1396172513025105961),(1480,1720413),(1481,1477288985042141192),(1482,12102055019725577568264),(1483,1265559328745046071),(1484,1044961022799282309),(1485,562985691240636447),(1486,8892344075504718160017),(1487,309519165702432888233877053493),(1488,292766964349476889),(1489,18790817817),(1490,1261037034399662085),(1491,10920927384338228887560),(1492,436900846740570182),(1493,7674638256168252850185),(1494,62870636653085369849487502),(1495,819708464871432246),(1496,126035128835757662777286697),(1497,15790975927630359339028),(1498,17614238560737193540154000016475856905),(1499,436896997980028959),(1500,15369732229),(1501,10920927384338228887577),(1502,137454121574547),(1503,148380726276937133354443399985792811409452),(1504,3579082717203525869585),(1505,1544796801105182728),(1506,11806425149670295044113),(1507,594278926303732231058777817224),(1508,47522051017484428944849675546907615249),(1509,7895931629409625882640),(1510,11437274089915827929119),(1511,14020088513050473963612),(1512,14020088513050473570349),(1513,51177306242105847302383458256748224518),(1514,1441187618913329169),(1515,7084252354570109820981),(1516,136354408882380),(1517,20771337599837721755763337266649415684),(1518,9298023809293577765020),(1519,279256165937225748),(1520,292768064330924070),(1521,123617277219031559224901678),(1522,4612194980714980540433),(1523,1794205),(1524,1761476),(1525,1441220604597764125),(1526,1044962122310688903),(1527,4612194960922965778457),(1529,9445818464106941358256),(1530,216195324652494868),(1531,1333091880732508185),(1532,1612349146651058246),(1533,1860047126156468294),(1534,77378373754332164943773841),(1535,9445602263832338890897),(1536,1153060604975915181),(1537,1477242804882251784),(1538,2150128559605231334346751075393563),(1539,16711950529),(1541,1044962122512515238),(1543,117657945956485),(1544,8117414164280642871441),(1545,69823804902881143901438114),(1546,633900866833147069645318258832),(1547,1040455223410835663),(1548,14430027926),(1549,8892330548760434458676),(1550,8301904131263621775513),(1551,1126023616330735799),(1552,869298643609600157),(1553,4058747614811979825190),(1554,77379554359460933263442077),(1555,109413689344135),(1556,15101173893),(1557,69219342092158518741434525),(1558,508963389252026455),(1559,14161453220),(1560,508966136084504593),(1561,193528878342224),(1562,91819959591047),(1563,815249399827603589),(1564,563012082002829357),(1565,77378373722796522057474193),(1566,1612356293946564678),(1567,9445818456958974943392),(1568,14020088513050473963580),(1569,1071983720074371111),(1572,104466155495590),(1573,14093983877),(1574,14765072517),(1576,1135044010798186608),(1577,13208377720165357707305),(1578,9335137974922383736992),(1579,752156666665181209),(1580,1585329197751713884),(1581,77378373745326065200660625),(1582,1044962122311327951),(1583,106115154460838),(1584,170427993694255),(1585,69521425950599287018021011),(1586,1080981565830127687),(1587,419248647526212502388084480795719975976966),(1588,8560320698771720708229),(1589,9445804949457486725286),(1590,124807187701924),(1591,1896077570093490184),(1592,15235195044),(1593,1153058956312453295),(1594,188024743452742),(1595,1477224662806372369),(1596,72846082535909922618753184),(1598,1612349146651090982),(1599,93702598165046504173404166),(1600,1135012671898640540),(1601,125906229543045),(1602,131403921899695),(1603,463901001544572935),(1604,1139543209829376162),(1605,1612345298225864751),(1606,117659959222405),(1607,8486470663288824971398),(1608,1157548814124654728),(1609,1788117074863382532),(1610,824258249155166358),(1611,8117414159882596360325),(1612,1612345298226176038),(1613,106115154485398),(1614,9445872480361146392738),(1615,1040449725516685447),(1616,1335348),(1617,16980386002),(1618,77380513720766502276448416),(1619,1139516821281816738),(1620,140753461821619),(1621,51509734935509093791522633484526100501),(1622,423386199097917448),(1624,13208868660355175080006),(1625,9445818455307559731362),(1626,1396256636872384567),(1627,1130533264211607716),(1628,963869838073323654),(1629,125355601207437),(1630,122407650373614628820762655),(1631,1396151622304178207),(1632,99517749076101),(1633,100617462030469),(1634,1135030266232430748),(1635,1867923),(1636,123705931047065),(1637,120957151789188),(1638,633901773896658357116427010258),(1639,118210117550132),(1641,6493974569610130817105),(1642,9445602257235269099673),(1643,76473782579614785410146357),(1644,18790686725),(1645,12101951378110745485337),(1646,122113314206249757130080309),(1647,10773348923201055662093),(1648,6004321182253595136336352428212229),(1651,68916889154720540321357977),(1652,15385147566807594008612),(1653,1477242806694608904),(1654,138001595465780),(1655,9298167937677739131030),(1656,508960090381033492),(1657,16980386011),(1658,33551602663459632861003820),(1659,869296994543485073),(1660,1603336998251470853),(1661,1139540462862303411),(1662,13208364209366676987945),(1663,1585320401323122719),(1664,15238163663834562879558),(1665,1441214007528095785),(1666,3468379732013882744852),(1667,1585335794821365789),(1668,29058342920),(1669,14942159953224739758086),(1670,170428463505427),(1671,1080994217999442092),(1672,815235655328145541),(1673,2040049),(1674,1116978477883990077),(1675,77380587593326032837787810),(1676,508960090381164569),(1677,1153060609606656188),(1678,1153060609472446652),(1679,13134644792563942072388),(1680,37783101291044110716018729),(1682,1396146124410396679),(1683,139103120662718),(1685,11363649242107861958661),(1686,123709488251015),(1687,869283249304879120),(1688,1950110319858933786),(1689,16712081577),(1691,1711436584052023325),(1692,193520556802065),(1694,14020088501504192159789),(1695,262463237633895815541051154436),(1696,15302541444),(1697,1589806406280986655),(1698,1612345298024915023),(1699,8892375605649107067056),(1700,56630687752199),(1701,508945242477699080),(1702,168797668150216573936684183442075429158916),(1704,1085494518689046718),(1705,14765711556),(1706,13577312588992816218159),(1707,139103724904655),(1709,1477234009930588168),(1710,108312969494662),(1711,153934379556884),(1712,1441220604597854239),(1713,153934379556871),(1714,623997346814183088106639982782),(1715,89070240841860),(1716,1085495069048881318),(1717,1441187618040832017),(1718,1135030266031128732),(1719,136354543149262),(1720,139104395690157),(1721,1860038328989442086),(1722,1085489568940392610),(1723,139104395952316),(1724,127005875388591),(1725,17613609744133712665672854680073576454),(1727,1139543211976876213),(1728,43985028718600),(1729,436899746758860825),(1730,8117535719684710203400),(1731,292768064666279956),(1732,105016045478050),(1733,7342659925882862485639),(1734,2398355975301677326344),(1735,2150098845719558013830939430526982),(1736,15385147562958698979373),(1737,1026942775261053080),(1738,1121502422369738913),(1739,139102114029751),(1740,16712081639),(1741,446468079719961639672241948649216935002116),(1743,16980582641),(1744,125358957019342),(1745,1130534363924848806),(1747,2941239),(1748,154485544902694),(1749,2398355985747239272465),(1750,2398324448454548594696),(1752,139103322161238),(1753,216195324652494856),(1754,887262459214823432),(1756,911234489795985226393683623982),(1757,13577366650332836921392),(1759,1585335794821480477),(1760,1085473625552068770),(1761,16845807780),(1762,188023401275411),(1763,2040001),(1764,1139543212379611298),(1765,4169401057655331938335),(1767,176475777458226),(1768,37782510824074426181738525),(1769,553978492455714871),(1770,309519165960682802766500200477),(1771,479170744280076426255796059554922390429727),(1772,15638085797),(1774,3800322047248498556969),(1775,31132238211059700178690056),(1776,9445858997602965242062),(1777,9445872508401847353550),(1778,4612194980717128286268),(1780,1153045214430617760),(1781,8117490733720645378193),(1782,1153058959735111855),(1783,16980517069),(1784,1139547607204798626),(1785,815249400767201437),(1786,12148162621),(1787,132506655170695),(1788,136343804436535),(1789,633898146381248673390049542278),(1790,130307430326404),(1791,188022797295635),(1792,8449622215535994978509),(1793,421967749342159459622661963987299036446724),(1794,7674638256168252850309),(1795,1585320400517718047),(1797,940927521757171778295085572116),(1798,14020088513050138124341),(1799,131407076188294),(1800,508963389251969055),(1801,119859250946199),(1802,37782510954696409709248543),(1803,193520556818449),(1804,2040033),(1805,132506655138011),(1806,16980385988),(1807,9445872513900143747292),(1808,1153060609539834076),(1809,1605811),(1810,4611924736697375596564),(1811,1914091971422060592),(1812,118209782218905),(1813,633898146676441614016524451974),(1814,1085494516742758562),(1815,8486470663285737988246),(1816,756683908745666600),(1817,3800466180030908203016),(1818,100617260572807),(1819,188024743510103),(1820,11363757328498919055401),(1821,7933045769745771864089),(1823,999917328870596761),(1824,4612122919274464043068),(1825,140752589643966),(1826,87971199066245),(1828,13577312604388260847633),(1829,436899747228958751),(1830,126457864577158),(1831,1035946125889290374),(1832,7261379967809664439706084396597314),(1833,1612350795918622799),(1834,4169459609949858037808),(1835,8560329705974331129990),(1836,1049447026616762533),(1837,15302582404),(1838,10738671751),(1840,4612122919274128351261),(1841,4612122919274464075836),(1842,1026920232789540996),(1843,9335178527112722612397),(1844,8892375604550803300525),(1845,1585320400987488287),(1846,1085497268072390820),(1848,16712081637),(1849,720660063086321797),(1850,37783101282034714921148469),(1851,1585329197751697425),(1852,139104932995301),(1854,13208332683068834242601),(1855,188023401332823),(1856,1085491219684073617),(1857,8486358058452854882472),(1858,16980123805),(1859,1657421977235603564),(1860,136905171460325),(1862,6936846556150277352341345514569732),(1863,4058747620860099223622),(1864,463918595073040422),(1865,9445732865473827405986),(1866,1126036810940031166),(1867,1477242804748099601),(1868,1477242804882317329),(1869,1031424932129906845),(1870,118210789040263),(1871,1603340847884836900),(1873,68725987041367),(1874,14020966716625669070893),(1875,623994626140793147029368209580),(1876,1126026915805282482),(1877,108314513285254),(1878,153935184896025),(1879,1153054010657718447),(1880,309517654545153863596854468637),(1881,1153058959735447774),(1883,1153054010859184318),(1884,7121222419309793493125),(1885,1679539),(1886,1761485),(1887,1002765587886699769367693377567),(1888,1153060609606557853),(1889,139104932970718),(1890,1139548160517439645),(1891,4612194980717128286244),(1892,127558718234757),(1893,118211594543254),(1894,16980304029),(1895,1747451636101980164),(1896,1010196854899879905402200621122),(1897,1720525),(1898,127008023134415),(1899,292768064666525746),(1900,1441187619047546897),(1901,1013428127618572441),(1902,1153045214564720797),(1903,8302034753246813757597),(1904,15369773261),(1906,14899929286),(1907,122060220809351),(1908,1080994217999245484),(1909,1441187618577842207),(1910,14899929223),(1911,118209782169747),(1912,3468280650071825096723),(1913,9335137996365948010660),(1914,118211594215559),(1915,3579091732649788907545),(1916,9335137998564367016093),(1918,1135032458006888515),(1919,9445872502354197823694),(1920,140751918473423),(1921,18790686737),(1922,1387141674270367764),(1923,1013428127752831126),(1924,136899398729752),(1925,122060220711091),(1926,3468267139274218135578),(1927,292766964819312671),(1928,9445746397715199426717),(1929,968373436022988947),(1930,1153045214430683344),(1931,1802387),(1932,77380144857966262831538351),(1933,1603343596529541197),(1934,140751515803838),(1935,28412966787176825497002004),(1936,140754468610253),(1937,9445746397715199697049),(1938,62871706577752443885592712),(1939,72845344589573134576918664),(1940,1657386792661819409),(1941,1135039063399170237),(1942,122060489285767),(1943,16711999657),(1944,2695489),(1945,13577312605486631624745),(1946,15680241429891399680048),(1947,37782510923156367232720925),(1948,106115154362518),(1949,140752992264399),(1950,9445818463007429746864),(1951,1117020816129425449),(1953,8486502191235264528518),(1954,1657386790648406055),(1955,1135037413527888044),(1956,1080982120351064196),(1957,122060220588185),(1958,100616455241875),(1959,9445872507299181199522),(1960,130868618288730361684992008),(1961,9335137994716412084412),(1964,1950120765420961833),(1965,139104396026076),(1966,2072825),(1967,1860038328989499447),(1968,1013431976647467161),(1969,139104060448988),(1970,16980476129),(1971,8412152194057900466201),(1972,14430118095),(1973,1008928926910300366),(1974,131957436235919),(1976,11474383756343523115049),(1977,463926293265309734),(1978,4612235510914549817373),(1979,6510272591),(1980,123708011389064),(1981,37783470270965980770877486),(1982,9445602264932789985425),(1983,63140865380791356107833936900438474781),(1984,270246217768968212),(1985,139104194404535),(1986,5192923331761425220952177470046368),(1987,122060220457095),(1988,122060220211335),(1989,59152937974807478921969944492704645156),(1990,15302287492),(1991,188022595969055),(1992,15235514564),(1993,193520556818509),(1994,3579082729298288107551),(1995,16711983273),(1997,252559716987521837668862312452),(1998,1612345298024448007),(1999,8781695141205171814550),(2001,842273747176308898),(2002,761198506106298407),(2003,66498963705999737037668492),(2004,61146779985817524438604509915531132972),(2005,51177306242105847302383458256748167174),(2006,968336048801521689),(2007,1657386792662081584),(2008,1008926177124515936),(2009,262474421489161483201370275844),(2010,77379554359468629844836509),(2012,77380144655278989489971345),(2013,83571205734424),(2014,4169401036213244305413),(2015,9445602263833949544608),(2016,11363649243207575085076),(2017,62126970576913),(2019,968389931113570457),(2020,262472305979671133941301526556),(2021,1711436584253612092),(2022,864795044384989340),(2023,119687567288493311217205314),(2024,9224444015624163000482),(2025,1400655222267109407),(2026,103371939267685650061312087),(2027,2535563670948496279326199803977774),(2028,132506655170726),(2029,10920927384338698674184),(2030,1071984270166999175),(2031,968374537145335961),(2032,11437445230550093045801),(2033,126458737123534),(2034,309519165997544756919495245870),(2035,1612349146651090995),(2036,1126036812013772990),(2037,1477237308465479748),(2038,761925),(2040,1044962122311188519),(2041,8449347462419258081413),(2044,13134568224772871036973),(2045,1711436585125814331),(2046,11363464594523139940357),(2047,20771337592410081520240230993746149422),(2049,968378385771577497),(2051,1860043277261791270),(2052,7121267469051774681250),(2053,126457663250599),(2054,279808000370424893023302664236),(2056,227056064061522),(2058,1802419),(2059,16980025501),(2060,13209409048328652177495),(2061,4169459609948045951024),(2063,13577312604387119996945),(2065,12282405014),(2066,14905446623357811671084),(2067,262474118076966323544475885574),(2068,106115154460822),(2069,9445746397715669573792),(2070,869295345343234198),(2071,17614238568165740544017971682778382365),(2074,132506655170758),(2075,114859316620751259287593005),(2076,14610298723676822274079),(2077,125908243038405),(2078,1153058958460068023),(2079,119687825583426245512011807),(2080,15100780691),(2081,1139537714419056815),(2082,8892371100950639263949),(2085,77380144799407921125752994),(2086,13577312604387119996969),(2087,14905446628856175190060),(2088,144295676237479092629783422816950273032236),(2089,1035947774888738918),(2090,76169411045737387634639004),(2091,141300197097568),(2094,1071983719874216099),(2095,9445872498503692230835),(2097,14905446628856040955950),(2098,15385147558008749203492),(2099,1135012122142826652),(2100,188022327492615),(2101,140752388079727),(2103,1031427681043259561),(2104,1153058958460182727),(2105,57430728741723228793978967),(2106,28412966787176826168139801),(2107,11363649248705133297709),(2108,743120329546866696),(2110,9445746396615620960409),(2111,104465886683271),(2112,8892344059559316570269),(2113,8486186851289075605528),(2114,106115154485383),(2115,463926292795506726),(2117,77380587633858430155284642),(2118,11438134386306641748021),(2119,136345952182359),(2120,1117018613951668377),(2123,1117016417277452433),(2124,1661888742552166470),(2125,9445818456959310045329),(2126,463918595743883272),(2127,1116984526607818884),(2128,9335178533710396661980),(2129,9445818439365111021737),(2130,7121298999746992775313),(2131,136904701386921),(2132,34155881083301064249384968),(2134,815247201072857245),(2136,139104395952189),(2137,93694038664112275101630468),(2138,37783101282035265012547652),(2139,1157562008867749952),(2140,13208377720165357772847),(2141,37783101313557161721536541),(2142,508942496181723153),(2143,53171412006152339592386521244270780445),(2144,1544778657351016455),(2146,136354543165644),(2147,270245118056013844),(2148,1761349),(2150,7342628397935618048132),(2151,1035927981732978822),(2152,128107199037621),(2153,170435509936178),(2155,6287809439765410196380105792913438),(2156,9445818456959310471328),(2157,9297717521632727933015),(2160,216195324518277128),(2161,1481746407194722384),(2162,436896997912551432),(2164,1441214007528095789),(2165,1117024113858846924),(2166,193522435891277),(2169,3468379729264097042452),(2170,270246217769000985),(2171,9335178527112856871074),(2172,140754468593854),(2173,1914091971422199856),(2174,14765301893),(2176,116011228913830),(2177,169876224376840),(2178,2213847999418284015624),(2179,7637744768020833730696),(2180,37783101264017565485015076),(2181,1117018055470555173),(2182,188030649163863),(2183,2398315440155648008200),(2184,43985162936328),(2185,15906603213),(2186,139104865886433),(2187,594281345004146879235148103814),(2188,120410952876103),(2189,1080925489730412631),(2190,2150158270771006118239079124811820),(2191,10920981434130827100196),(2192,13577871053489693007913),(2193,124831036608031949542965311),(2194,1843419),(2195,16711123008),(2196,125906363785349),(2197,8781695141208057848015),(2198,8486511133003174191143),(2199,30527775260712291088408584),(2200,1540298698834763846),(2201,1139543212379906223),(2202,136904701681871),(2203,2150158270771006118245676664365097),(2206,15089945617330784911409),(2207,136904767930480),(2208,193520556679197),(2209,27917492244),(2211,1333156203773370385),(2213,96718677764131257546350633),(2214,423386195406520339),(2215,3579082729298489434143),(2216,114860570999345522154332230),(2217,436899746758729748),(2218,515044718533180521813973803150),(2219,62871780364736985262334092),(2220,463021614547717266309927780396),(2222,1950091627691679780),(2223,122113314206249757130063927),(2224,12618653871907063652422),(2225,1441187617906696221),(2227,1062975420302393508),(2228,123314344747334449559617602),(2229,8117391640234722132100),(2230,12102523333613684621382),(2231,54500498010216865679595968775403913282),(2232,37783101291044111051563044),(2234,14429757573),(2235,16948995741288587545664319651470950404),(2236,8523427206779433664659),(2238,1153054010859167904),(2239,11363757328497979400217),(2241,1605779),(2243,16711123040),(2244,16711950460),(2245,8892375605650248040624),(2246,123705326968968),(2247,4612172442925433061431),(2248,2924897),(2251,8227810873904600940604),(2252,12987016787982040137745),(2253,633883637795466583818462560413),(2255,9445746397715132563616),(2258,1035949974784499918),(2259,1085494519158980814),(2260,1126032413497737409),(2261,125356473647236),(2264,3813571725788089097428966604677465285943738412),(2267,14648192030184112226374),(2268,126458938482903),(2271,1139536613699231906),(2272,8892393620597372362928),(2273,1040449725516660871),(2274,118209782268051),(2275,17614238573113873849913672600012554271),(2276,72845455346594921403482248),(2277,1085491219013312672),(2278,43985162936337),(2279,125908847091845),(2280,53171655395067583412431608611286155295),(2281,193520556695583),(2282,1139543211775852706),(2283,9482702938456559116435),(2284,15385147566807593812028),(2285,37783101322569309785456700),(2286,7895909108658213396501),(2288,16912449632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ec26485291159 0xd14853896c88e7 0x12fc3eb44d38042 0xd14269890d08e6) (w 0x64419744738042 0x11cc7d58af3046a 0x18406b843903ca 0x1d145188109020a)) (q (w 0x105c3ca879b151e 0x3d74168830112a6 0x104323818d026a 0x8e41ee84070bae) (w 0x1e2a197c5850042 0x26bc11083a501be 0x8409a85eb0be2 0x108c4d542218082))) (q (q (w 0xf742038221065e 0x88611c8647031a 0x12e43888157024d 0x2e240cb817f1926) (w 0x1ddc3bd8cab0e96 0x28ac502830112a6 0xb4450583070386 0x263441d8518824f)) (q (w 0x1c4c38a87ed0f96 0x1abc30180d70e1a 0x1a644de8f81032e 0x26ec093833d1062) (w 0x200c5188e391a4a 0x1d1c5478a111416 0x1c4084873f0e7a 0x254c2d482390442)))) (q (q (q (w 0x1040cf82d10602 0x3b3a0abc021026a 0x440c51842218e6a 0xd443c5423981ba) (w 0x3c2df432f81ba 0x44d448c840b0a0e 0xc1c4118798874b 0x7d403883310382)) (q (w 0x191c09a802105a2 0x55c8c38e890082 0xcc67ae815715e2 0xf843e0880b0b25) (w 0x1c343e78d9b0bfe 0x282c5028d2510f2 0x194c24c830112a6 0xf7439e8ba287bb))) (q (q (w 0x2e2c032819901ae 0x270c797893500e2 0x55c8c389d70662 0x67c7ae802105a2) (w 0x3144032c1350082 0x175c49841579eba 0x49a198c0650ba6 0x49e1688a311c72)) (q (w 0xcc44e786c5137d 0x4d401085d30b9e 0xcc6020815700ca 0x3cbc49889cf0d89) (w 0x55c02081350042 0xe94744404180ca 0xc0402089bf0b0a 0x1942688f5d05ce))))) (q (q (q (q (w 0x3cbc09a80210662 0x3782010cd99033e 0x16045cf4041a0e2 0x4d60e5911e80cb) (w 0x38120abc38106b1 0x2dc43c2419f8566 0xd9401e433190c2 0xd9642f803c86b3)) (q (w 0x28da1adc4a506b5 0x1cb477243a58012 0x180c8b643dd8042 0xd8c17b44078bfa) (w 0x1ba45ff440b836a 0x42e46d38306882f 0x23ec6a9442383a2 0x2b6a239ca150873))) (q (q (w 0x134e2ad8a0308fe 0x19fc283c6a11ad9 0x5a41638f248b27 0x16fe6308d548b77) (w 0x39322e7c0671749 0x24c5d680bb009a 0x3f2c22240bb80a6 0x2fc2ec8258888b)) (q (w 0x966159866b0cd2 0x24ca2e9c6990f99 0x2cd449245d79c32 0x19cc357850914f6) (w 0x17fe5028a0b11f2 0x1b52295c4a70a55 0xf2362c63b1e32 0x278446447018e2e)))) (q (q (q (w 0x2f746408e83123a 0x1a4472c84cf0a66 0xbe417d8b6b1bea 0x371c48f80211d76) (w 0x17fc4644711807a 0x2f746408e83123a 0x1a4472c84cf0a66 0xbe417d8b6b1bea)) (q (w 0x371c48f80211d76 0x28443d48935007a 0x24da17cc7110f56 0x31d43e786af090e) (w 0x24b44908f7709b6 0xd146e283f7087e 0x844958dc7123e 0x1c46285891a8bff))) (q (q (w 0x1f3a38bc541127d 0x1ffc38b87218456 0x17fc42a88530e8e 0x10fc49689211b8a) (w 0x8449583f70e22 0x4145da81088bff 0x1c442ff87e70e8e 0x10fc496892107ee)) (q (w 0x46c22ffc0211256 0xec433c82d304be 0xbbc1a0850b1572 0x2a3c38c8a050f62) (w 0xd1439f873d0e8a 0x150411d884a8e6b 0x2aac09f825f0a7a 0x1c741d583b11b7e)))))) (q (q (q (q (q (w 0x1c645d987ab0ff2 0x24c211dc3450a2a 0x160485a87639a26 0xf7c1f383f71252) (w 0x8ec4538533099e 0x24ac21f892d1242 0x8ee6e3891f0042 0x150c0b18e311751)) (q (w 0x11741fb88c9143a 0x844958533099e 0x220c76984bf0862 0x3f3c1fb8a5888bb) (w 0x1fdc4a047858e1a 0x1f7c50287b31422 0x296426c85410fce 0x3643c283ff0e22))) (q (q (w 0x12d422e88a70a2a 0x248411d801b1da6 0x10fc6e3891f125a 0x6e2ff80211256) (w 0x247c1a288851191 0x14f47ba43ff9b8e 0x3841ff8fb30d2e 0x24ac496851501b2)) (q (w 0xffe6e3891f0042 0x42d420f89e50f7d 0xfdc49487110b02 0x14cc26783df07ce) (w 0x3b4c25a83ff114e 0x84495843f1242 0xbe4492823b0036 0xf200dcebd126a)))) (q (q (q (w 0x144438c423b93e2 0x469217cc73f0e6a 0x2d7a1ffc4350ab2 0x11764988b1b0932) (w 0x1b4a2ffce5b1ce2 0xcc437282590d46 0x11fc7b488e708ba 0xfc42ff802f0902)) (q (w 0x113c2ad84bb1406 0xf7c53d850907fe 0x966010801b17d2 0x290443087530ec5) (w 0xfb449482591106 0x3da41f884810bfe 0xffc2278d6d1406 0x247c010892b126a))) (q (q (w 0x12ec00d855f1b8e 0x29ec2848be907be 0x96686886908037 0x296216fc2df0079) (w 0xccc12c43319c82 0xfdc52c84b50662 0x96601e80211256 0x1a1c348859b1cc9)) (q (w 0x21bc32e84c9099e 0x2ed44fe444f807a 0x11762888fb31a0a 0x97c1a0911d05dd) (w 0x2c7a12fc3ab0762 0x9621a0c6970a16 0x9662a1844f0a12 0x24ac496892108b9))))) (q (q (q (q (w 0x37c06b83410042 0x371c48f83451a0a 0x247c2a183451c2a 0xfdc442445d9b8e) (w 0x9641a280211256 0x12066e3891f1192 0x1ef43728bb90bc5 0x247471a868f0d22)) (q (w 0x13245288687097e 0x117444184810a12 0x247c4648259068a 0x6c49280211b8e) (w 0x2a2401e401b926a 0x2afc3398b1884b3 0x1be41b5445d8686 0x3b6c3778f0086d7))) (q (q (w 0xdbe1b7803c8903 0xb920d4c1a90079 0xbdc01e42e585ce 0xbee17d803c85ef) (w 0xf21abc3570079 0xbfc01e436386c6 0x6be0d7803c85ff 0xdda16dc2db0079)) (q (w 0xbd401e437785ce 0xb7616e803c85eb 0xf21aec35d0079 0x6c401e435f86be) (w 0x6d60da803c8363 0x6ea0dcc1b90079 0xb9c0df41bb85ce 0xdce1b9803c837f)))) (q (q (q (w 0xf21b8c3710079 0x2d5401e459b968e 0x197657c803c8bff 0xf239acc9b0079) (w 0x2dac01e47539802 0x1e16571803c8ec7 0xf23c5cc9d0079 0x30dc01e4797992a)) (q (w 0x1f2e641803c8f7b 0xf23f6cbfd0079 0x31c401e482398da 0xdf6173837c904f) (w 0xf241dccc30079 0x291401e484b9972 0x21866f9803c90bf 0xf2437caa70079))) (q (q (w 0x3ec01e48839912 0x221648b803c81f7 0xf2453ce9b0079 0x3c4c01e48b79d56) (w 0x232e660803c9193 0xf21d9c3b30079 0x262c01e48e7944e 0x2436894803c91e7)) (q (w 0xf248bc2e71f99 0x339c01e4919983a 0x247e82f803c923b 0xf2490d06f0079) (w 0x42b401e492998f2 0x24b680b803c9257 0xf2498d0910079 0x345c01e49359afe))))))) (q (q (q (q (q (q (w 0x24fe6fa803c926f 0xf24a0cec90079 0xb9c01f49759be2 0x197e32f803c807f) (w 0xf20a7c2e7029d 0x29e401e498ba1a2 0x2796842803c9377 0xf24f8c2e71479)) (q (w 0xcb401e40f781ee 0x27de1738a60865b 0xf2513d0230079 0xb9c4754a37a22e) (w 0x28f6734803c91d7 0x1e82520cb4b0079 0xc9401e47a185ce 0x62e0c5803c864b))) (q (q (w 0xf2522cdc30079 0xb9c5664a61985e 0xb26164803c85cf 0xf2537cd950079) (w 0x1bfc01e41e783ce 0x20f641e803c8dff 0xf253ccd110079 0xd9c01e4a859672)) (q (w 0x2a268d5803c86cf 0xf2262c4c50079 0x102c01e4987930e 0x102e0c882f6807b) (w 0x2a9e1018c430841 0x2aae290853300bd 0x467a300c0710c01 0x2abe2ab83990dde)))) (q (q (q (w 0x24ee36d893b0db1 0x1a22562c58b0f55 0x1eaa566c6a305ba 0x2da571cd030e32) (w 0xd7417b47318e62 0x1404097435d85ba 0x132c23091668a03 0xeec1424461806e)) (q (w 0x2bc6117837b20ce 0x29962a18a651369 0x45c257cc33917c5 0x21a258cc34f033a) (w 0x238259ac4fb08a6 0x19c47ba4b399402 0x2a3c5088e0a968f 0xd0c06e91431697))) (q (q (w 0x2d7e11e8ff896ab 0x204c69b80290341 0x6862fe8a1119d2 0xee636983b90db5) (w 0x1b4a5b1c16f1225 0x3dca5b5c6a10ab2 0x5c47224b718a86 0x2e262aa902a96f7)) (q (w 0x2922271c22909c5 0x2e2e2aa8edb08a6 0x2e9616883431dad 0xf025d6cdc7134d) (w 0xf0a157c2af02de 0x25aa158c6ed0562 0x2f944354bb59b8e 0x2f8e0c8884097bb))))) (q (q (q (q (w 0x35025f8ce19134d 0x2f145e54bfd991a 0x14541c387ab1166 0x24fc3808aa90b16) (w 0x4545fe86871196 0x17743ec899d0232 0x34cc4d2869111e6 0xc044d38021133e)) (q (w 0xc1a465cbf11336 0x1eac3ca83b11f4a 0x12fc6a04bcb8b16 0x6445e5807f0fb2) (w 0x17744d2899d22e2 0x844cf86911a66 0x232c1a282d1134e 0x55e0ab87588fb3))) (q (q (w 0x26a23acc7d912d5 0x269c3ac87d99eba 0x232e69989a68eb3 0x15a429f8d612019) (w 0x163c328819d11aa 0x1ecc40688330ffe 0x2154427885110a6 0x25f45cf86b307c2)) (q (w 0x12642fe83450b02 0x26744b588cb134a 0x267c5f8899b1f2e 0x2f725e5c9a70042) (w 0x2f2c28a88b30fa2 0x266c1a288cb134a 0x3e5c4ce896b17e2 0x1f644d3875912ae)))) (q (q (q (w 0x12bc13a48cb934e 0x23450e84350862 0x9d60b18009000e 0x20ec257c245144d) (w 0x1ba43ac89571196 0x1d664d3868f134e 0xa6c0e5838717c1 0x232e3ec89a69077)) (q (w 0x45ac3438e350109 0x58c28484c91772 0x3dfc7bd88b30d5e 0x41344ab862d0c56) (w 0x20cc24c883b1f5e 0x26743d587af1422 0x23f437a83451a06 0x267c5f8899b12fa))) (q (q (w 0x2eb44b5829b0042 0x1d6449288cb0d4e 0x243412248fd934e 0x267c41d8957144e) (w 0x1d6449289a70042 0x1e54181424592d6 0xf7c0e583871026 0xb6c26582cf12ae)) (q (w 0x9144ce87010d0e 0x267c4b5844f0a12 0x269c3ac89250042 0x9164658bad11fa) (w 0x2692181cd13134d 0x23544d382451a26 0x20ee7ae89a6848b 0x1bd4181c3031349)))))) (q (q (q (q (q (w 0x20ec1d18925133a 0x269c73886f58eb2 0x23fc0fc81349197 0x24940e587950ed2) (w 0x269c010899f0eb2 0x72c18341f9934a 0xe1c554811091fb 0x1ea447f914b00ba)) (q (w 0x23f43cc8a0b0eda 0x2bcc0c8884107da 0x9140fc8a8f1422 0x1bd441d89a9068a) (w 0x269c010899f0396 0x249446589a505a2 0x3c5c17341f98eb2 0x91428487d117ce))) (q (q (w 0x2f043e8886a85cf 0xa6c21d88b305ce 0x255c73889a50932 0x26a41a286f503f2) (w 0x2fc44cd89a71076 0x7e63ac83a3124a 0x72c181829b17c1 0x269c010899f124a)) (q (w 0x2f52173c75912ae 0x21ac183833314d2 0x1ef472282cf1482 0xc0c0fc8245000e) (w 0x844cf89250396 0x44a37ac759134e 0x1a442f186f51552 0x191c12282e7070e)))) (q (q (q (w 0x255c4d380210606 0x9143de42e78eb2 0x12bc0fc82e705b6 0x269a0fcc1f905ce) (w 0x7e45da42458d1e 0x428c59e41f9934e 0x25ac376824485cf 0xd444b24245934a)) (q (w 0x59408c43039156 0x19dc629884c895f 0xbcc1778193032e 0xd4428a87188deb) (w 0x20ee286902e8eb3 0x10f625f84bd0879 0x37b225ec0571b15 0x392c470484d8dda))) (q (q (w 0x23f684789a69197 0x15f247fc34515c5 0x3852492d0c50dde 0x423c4da4aa98a2a) (w 0x2eb61998d02967b 0x1acc35786491879 0x4146b180728c93 0x232e33888ca9797)) (q (w 0x13524c6cbcb1319 0xff45028a9d17f2 0xbca1fec5410c56 0x1d34547813d0046) (w 0x1a6c366908a8047 0x1d363758eb6827b 0x37aa5eec1b505ed 0x134c2394bf18a66))))) (q (q (q (q (w 0x2fe61c38ba488e7 0x175c4938f5d0035 0x1234328401b9266 0x249e7a28ad48baf) (w 0x1112499c0212371 0x3e02222c469068a 0x1afc199809d03ae 0x37a40b684c90cfe)) (q (w 0x269a234c6fb0a4e 0x11a42f24ad59cfe 0x11a637d852720fa 0x1796434802120a5) (w 0x27ec863833314c9 0x245429788e103ae 0x37bc8628eae83af 0x1a7c48a86fb13e6))) (q (q (w 0x149c1b5809d122a 0x29962a788688a5f 0x22744e583f703ad 0x149c6d8803f05a2) (w 0x3bfc48341d7813a 0x1bec0eb84bb19e6 0x328a0ebc52f08d2 0x149c2bf8f21087a)) (q (w 0x1bec23481d702e6 0x11a623c912a83af 0x75e0eb8acf1549 0x10b401580ad0465) (w 0x14be30e805e8057 0x25a237dc9e111c1 0x29444704907a22a 0x241a528caa50666)))) (q (q (q (w 0x22c45134907813a 0x2ff632e90fd099e 0x1a6c32289170d7d 0x245e1c58a2a8c8b) (w 0x1af635e8d0f0d7d 0x6c03e80771329 0x2486490801a8d7f 0x39607291d3238d)) (q (w 0x3e72600c06f1b19 0xb540cb86f515be 0xbbc179867705a6 0x1abc3018bda8deb) (w 0x28441a287cd1c1a 0x16b487d87428f9b 0x1c45b98bf50216 0x127480f45ad8536))) (q (q (w 0x23b47bc861e95bf 0x2fa425d8d411896 0x1404464461f83f2 0x22dc1eb835906ae) (w 0xf5e5f48a7b1942 0x3b408a804d1831 0xf5c1f6861e916f 0x187e0fc8be9116e)) (q (w 0x6a1b3c88306cd 0x117c19f421d843a 0x1b5222fcacf10be 0x6c400d485f948a) (w 0x220e16483d68363 0x13fa476c0ef0e69 0x22dc66744ff8932 0xf5e45b83d696e7)))))))) (q (q (q (q (q (q (q (w 0x265245bcda70615 0x1b6a5fac0e901da 0x1f2c3408f0b1c1e 0x432468f4c09800e) (w 0x17f4359884f101a 0x62c1998c091382 0x276c4e589f3159e 0x371c1b189151aea)) (q (w 0x3e241df81169813 0x19fc26183d90dae 0x30245fa84e509d2 0x145448a836313e6) (w 0x62c6e383591182 0x11c14243d9959e 0xefc3658117186a 0x29846474117877a))) (q (q (w 0x30260038115005a 0x30541de86cb0509 0x7c452280af1226 0x1fc016807b021a) (w 0x1c1b189f31542 0x1ff414e8e26821b 0x84c24f91990036 0x18a431d827d13b6)) (q (w 0x9f628a8a450daa 0x161c34486cf15e1 0x6bc0dc82f503e2 0xeec43b80af04fa) (w 0x43408c816f077e 0xf5c0038c0909be 0x23b41ec853b0ab6 0x2304567818b1542)))) (q (q (q (w 0x24541b189f306b2 0x164c36a40af9b8e 0x27cc2af8119077e 0x1904567835906c6) (w 0x371c48a8aa1015e 0x1b52086c0071106 0x10bc8e181170cfe 0x4bc464810d17ea)) (q (w 0xd5c1ac855917b2 0x2bc320836313e6 0x4366e389151542 0x1b6434083bf0f79) (w 0x4346ba83e90db6 0x27cc55080af0c82 0x187c6e3891506c6 0x2be0fc8b7303f2))) (q (q (w 0x1daa086c1651cb9 0x21dc14e8e7700de 0x1bb44f989db055e 0x2c8a08bc515122a) (w 0x31cc1e1412f8d02 0x375213ec9f30466 0x127c14e818b0bfa 0x230443b83671382)) (q (w 0x9f40b2816f036a 0x23842a182dd1f7e 0xecc00d89b5015e 0x62448c812f1b8e) (w 0x3ac4057428585fe 0xabe4e085fd136a 0x5940a681311239 0x64465d82af1182))))) (q (q (q (q (w 0x4c61d988e105fe 0x8cc08681171181 0x293409881b51482 0x26d41d9801b050a) (w 0xe8c16e82df1b8e 0xbfc0c489190322 0x22dc67e410d9646 0x18a431989cb0396)) (q (w 0x11dc7b584c8822f 0x6c08b83b90cd2 0x94c0d4837f1382 0x370413e83c3036a) (w 0x276c4b189130dda 0x246409780af09a2 0xb3c08682ff0312 0x2c8c16d82dd0d0e))) (q (q (w 0x3e5c00d410d9b8e 0x46401687d6822f 0x128c8aa402d9cba 0x6f42658ed311f6) (w 0x9fc5bd912505f6 0x3445508cf70fda 0x134407e884b002a 0xd5c1b18359015e)) (q (w 0x5cc0898e5d021a 0xb2472e808481a3 0x344042c1731ef2 0x15c4015805e81a3) (w 0x1d45448ccb1dc2 0x2147bc912500f6 0x3441de8703031a 0x4341ab836306b2)))) (q (q (q (w 0x23cc07e402b82e6 0x397408980af09a2 0x12c2015c02b02e6 0x18ec5f9866b1e3a) (w 0xd8c55089f316c6 0x234c6e0802b021a 0x216086835701fe 0x3dac2ae85030991)) (q (w 0x166442f40d19e3a 0x2acc06886690c4e 0x2a844f9863b1d5e 0x2b3c1b180af09a2) (w 0x3704042802b021a 0x216650810d06ae 0x395456a8f770c61 0x2f241c5877d1056))) (q (q (w 0x281435983530c06 0x1fe43fb87571422 0x127c14e91991006 0x21dc4ed85150a86) (w 0x274c4b188c111c2 0xecc347801b136a 0x3fc1e683c902de 0xd6419980af09a2)) (q (w 0x27cc0158acf0316 0x2a8412d808506c6 0x3dfa068c10d1942 0x1acc72a89eb08de) (w 0x1fe43fd8a1115a6 0x276c28a849f2332 0x1a3c4da88c110ee 0xd6419980ff079a)))))) (q (q (q (q (q (w 0x96c0158acf0316 0x33dc042801b050e 0x1b6429d835714da 0x27cc55080d104ee) (w 0x21608683631942 0xac04286e91369 0x23042a18aa88057 0xccc05786e911c2)) (q (w 0x214567818b06b2 0x113a015c02b021a 0x29bc37f40858a12 0x2bc6e38b3881a3) (w 0x145404288c081fb 0x70484389c0810b 0x2bc3388c5f1262 0x3f2098c02b05b6))) (q (q (w 0x4c43578849140a 0x62c1d980850666 0xfdc0868359159e 0x39c0164085815e) (w 0x1a3c11d80d1077e 0xd8c65083930cba 0x272a016c02b021a 0x2a841cb802d010a)) (q (w 0xac16d810d1942 0x3de2016c02d136a 0x39c07587d714f2 0xac0b98ca11252) (w 0xb40b98113005a 0xb603c801a8057 0x1e63748ca51d29 0x3ae4062847b0161)))) (q (q (q (w 0x1ec0b782250576 0x8407488f0810b 0x3466038958815f 0x2fa207ecccd0d75) (w 0x8446d410d87da 0x53670085e48263 0x8ee1a885150d65 0x19a213bc7590ff1)) (q (w 0x86400d42858c2a 0x38b423a866a8433 0x1bb481a8633234e 0x19f48d442af8b9a) (w 0x1e5a15dc55b18ba 0x145457642f581de 0xd9e010899e86af 0x3ac00c88b10fd1))) (q (q (w 0x25d4470401981ce 0x346a1cbc8e3118e 0x156c02f43b38d36 0x147452b43bb8ab2) (w 0xefe3758f14877b 0x42da1ebcfcb0681 0x11dc59a43d98042 0x113e0108fe2885f)) (q (w 0x39ca237c5f113ed 0x1bac4d8447b82c6 0x12c62169044893f 0xac226fc4ab0b75) (w 0xe6c42642b18736 0x15c60b48c3a8a07 0x40222c9c69b21ed 0x130c631459985b6))))) (q (q (q (q (w 0x16ee375904a8987 0xfa223bc4771501 0x17b467a43e9831a 0x67e005819e8bcb) (w 0x212305c5eb0c15 0x846b24007800e 0x187e1a2893e810b 0x2082313c18d146d)) (q (w 0xd145a545eb8bd6 0x8e07080228d97 0xf6a367c9f31689 0x99413443db82c6) (w 0x1bfe1128af084d3 0x193a0bfc19702fd 0x8f45df464f8c06 0x1dae3538b7c847b))) (q (q (w 0x1a043b18327025d 0x177e2ef801a864f 0x6a15ac2b50035 0xae400d42b7856e) (w 0x6ae0d5801a8573 0x6a0d4c1a90035 0xb0400d42a98552 0xb0e161801a8583)) (q (w 0x6a2eec5dd0035 0x174400d45db8bb6 0x17562ea801a8ba3 0x6a162c2c50035) (w 0xaac00d42ad855a 0x83e107801a8557 0x6a104c2090035 0x20400d420d841a)))) (q (q (q (w 0x1fe03f801a8103 0x6a03ec07d0035 0x6bc00d407780ee 0x82e105801a835f) (w 0x6a0edc1db0035 0x77c00d41dd83ba 0x7960f2801a83bf 0x6a0f1c1e30035)) (q (w 0x6cc00d41ad835a 0x846108801a8367 0x6a103c2070035 0x85400d41e183c2) (w 0x84e109801a842b 0x6a10dc21b0035 0x7d40f8401b842e 0x7b60fa81ec83e3))) (q (q (w 0x6f20f7c1f503dd 0x7d40dd41bd83ea 0x85e0fa85e68377 0x21a2f1c1f50bc5) (w 0xd1417c408783ea 0xbe62858cfe83eb 0x171a2f3c1b10b45 0x6246b3479783c6)) (q (w 0xb9e1cc82e68313 0x41923decca9061d 0x2b4435947ed95a2 0x1fb40c885a50bf6) (w 0x9e40f647ed9422 0x9e6031887283db 0x1f5a410c5db0bcd 0x1a42415c9951a26))))))) (q (q (q (q (q (q (w 0x1554207484b8bbe 0x173c7cd440f8976 0xbc2021c04307ee 0x41e06f8107003a) (w 0x2712178c6151cd9 0x25c2426c9d30042 0x21ce010885f9b8e 0x220e15c82ad0465)) (q (w 0x9e65d382791611 0x276c36084992241 0x1bc453946c1936a 0xa6c53a8fe0916f) (w 0x3d3441548c7870e 0x82e03f802d0416 0x14da464c55314c9 0x78c62f45378dbe))) (q (q (w 0x4c006882a91a7 0xf9c2d3400d802e 0x9cc60140138c26 0x27cc561401790ee) (w 0x136c5fd853b0c52 0x23b650283f7122a 0x8140e6802906f1 0x1f845728dc517ee)) (q (w 0x2b4c5a1807107ee 0xde62fd8ade8053 0x175a3f0c53b13f9 0x37e48c745d78c56) (w 0x1eec246916c91e3 0x18424387150f9e 0x11c06047bb80ce 0xc40dd4047818a)))) (q (q (q (w 0x6ee2d2846304a2 0x6ea231ca610999 0x17ca0ddc4a70c26 0x1e0428c82a10c06) (w 0x17ce3be87230fe2 0x44a309c07f1ef1 0x41fc41548f381ce 0xb441549158232)) (q (w 0x1a467049198232 0x63b08c930002 0x38a248ec0250345 0x3bd4727492982ca) (w 0x24fe07783151f8e 0x4524d8c1ab0425 0x147402f49eb80fe 0x784079831493ef))) (q (q (w 0x29061cc83c8946f 0x291607580e71055 0x4714188839f03dd 0xc54366868e94af) (w 0x3bc71f84e72016 0x7ba273cecb0042 0x17741cf86cd1f0e 0x1a3c34883130622)) (q (w 0x452a366c02101de 0x29961c38bcd14d2 0x3ec2534c3610f55 0x841ff88e51da6) (w 0x344c4d94a6d8976 0x16046e3896d173e 0x7fa537c021135a 0xfb47a489591736))))) (q (q (q (q (w 0x235c53789ab1ce2 0x2fa41ef8a7b0a12 0xe946a04a6f94da 0x12ec536858914e7) (w 0x1c414d8dde94eb 0x235c1c3811714f3 0x29d44d58e711366 0x8444889ad0602)) (q (w 0x357432e4a75936a 0x29d40ff4a8181e2 0x280c2028a8112b2 0x13242998be91f62) (w 0x12ec01083ff14de 0x340a536c9b514da 0x371c4b683450f56 0xcd41ef8be294df))) (q (q (w 0x1bc5698ae5083a 0x29d43d68bd494eb 0x25643e8886d093a 0x28446e3896d068a) (w 0x299446b4a6f94de 0xfdc53781cb14cb 0x371c4b68021135a 0x3dc45c24a6f936a)) (q (w 0x262a53ac1cb070e 0x262e199861f0d0e 0xf9c2674a7594ea 0x1a0c2d04a818a66) (w 0x2f6a341c4c90f42 0x2b460708a8981b2 0x145c37a848d039a 0x1abc5e886590b6a)))) (q (q (q (w 0x2a7436d8cb10c52 0x1eac5088a8f0f52 0x1bd61fb87af1066 0x19240e68ad105dd) (w 0x16d433b8493091a 0x1ea454e85af0cb2 0x20cc3d58a11151e 0x1f322dac3f70f5e)) (q (w 0x16ac42b80e12262 0x1ea45028343039a 0x18ac31687ab151e 0x36428b8bda839b) (w 0x18c03482ef0d5e 0x16cc10186770cde 0x14ec2da862b039a 0xa6c1a183f70dea))) (q (q (w 0x284454787a9153a 0x1a63d68ae50f56 0x1fb418883ed1161 0x1a433e867f0d02) (w 0x24fc4cd8d030f56 0x3fc4d789011302 0x26ac1a18021135a 0x1a3c37289b3111a)) (q (w 0x371c4b68959230e 0xfb40db884080d3 0x12fc71a882a839b 0x1d441542ef8d0e) (w 0x4545de817d0b57 0x132c45885950226 0x1eac50881cd05de 0xdfc3648a95100e)))))) (q (q (q (q (q (w 0xa6c44689ab00d2 0x1a3c8c386e51366 0x22d41a1890112b2 0x1a64da8dc712da) (w 0x25b42ec8a651365 0x26b403481cb1b8e 0x11ca034c9b50042 0x20bc56f41cd8976)) (q (w 0x1972239c58b10da 0xffc6b64595835e 0x16d601085b38976 0x2040be45d99eba) (w 0x19261d181150226 0x143c28b829722b1 0xeb451c90b906f6 0x205c59187630e02))) (q (q (w 0x35042c586870f56 0xc041c38bf9191a 0x1b261a585810746 0x37640d58a952201) (w 0x2a5462482328deb 0x1bd410982b70556 0x46464c817d0382 0x20ac2c5807f102e)) (q (w 0x1b244ac80eb01ce 0xd2c2ec899b0c92 0x177c4d591871366 0x1a442ee8f5d135a) (w 0x24044c089b50042 0x17661d188b5135e 0x3ce2324c4ab017d 0x2e62364c0eb03c2)))) (q (q (q (w 0x1bd62e885850366 0x3f7c10d82e11105 0x1fb60d782fe8f9b 0x1a4432e82ef1bb1) (w 0x3a744154841921a 0x45d432e48b1a19a 0x243614d8ddc9203 0x331c16f81b105f5)) (q (w 0xb8c0788a56927f 0x39c105869094af 0x454016807f1002 0x17f41a284728417) (w 0x16542ec91870fa2 0x3ac073882b11ae 0x1a442ef89b30416 0x371c4b681171356))) (q (q (w 0x162c3ca8b0c81d7 0x44346a0420b868a 0x262c2c58c8d0fbe 0x13448c386910416) (w 0x3ac4ac8dc712da 0x3ae01089ad0b12 0x3ae075884b1365 0x350401684bf1055)) (q (w 0x26ac07589eb022a 0x1fc08c40eb822e 0x87486782188417 0xc4c2cf821a88e7) (w 0x76c1194595862a 0x264454a82e1062a 0x176615c821c8b3f 0x177e3488d130bc5))))) (q (q (q (q (w 0x200607580210b12 0x1a448c38a7511ad 0x371c4b68021135a 0x26ac73889b301d6) (w 0x29bc034498b9002 0x26cc0758691230e 0x1a640089ab1ce2 0x844d68add1315)) (q (w 0x1a442040eb81d6 0x20044d580eb12b2 0x3ae0d8865c80d3 0x86a400c0691369) (w 0x1a4c5c1e30baa 0xb8c8144007811e 0xad403f89b09323 0x1a1c17189391056))) (q (q (w 0x234c36481e30d0a 0x136423684d694cb 0x250c2f2865088db 0x1a1423e8c1289b3) (w 0x78c112822f0d02 0xe6453288d30d92 0x264607389908d93 0x1fc10889871055)) (q (w 0x187c6814211805a 0x165410c4a6585b6 0x29be6e284868b2b 0x163e304819d0b1d) (w 0x13aa23ac47512fd 0x120e23a84a50906 0x1662304c2c31561 0x16661b18aa103b6)))) (q (q (q (w 0x1aec3c284530d89 0xece34d86170766 0x28da206c40d09d1 0x6a410e44538732) (w 0x185e0ee804b0466 0x35b235dc5431ae5 0x3c0433546c58ab2 0x76c3de497f8c72)) (q (w 0xdf415847bd8c76 0x54e019815286fb 0x18de2ea81df0c6d 0x28542ac852f1451) (w 0x3f2297d1bf0b26 0x12ec34d8d97142a 0x116c26645938a5e 0x6060c08cb2946f))) (q (q (w 0x198c3348f3f1105 0x185415c866c94eb 0x34b47a14ab18bb6 0x17344914ad18aaa) (w 0x462c59082709247 0x16447464af18c66 0x190415a82329613 0x1b5c36c83c70d46)) (q (w 0xd960ba8364961b 0x17c25980070d9d 0x120476d8b8b07d2 0x32da003c555031a) (w 0x6de31081b707d6 0x20e04181ad0425 0x1cb432183270771 0x12ec7728ad108fe))))))))) (q (q (q (q (q (q (q (q (w 0x2a4c4b243278aaa 0x11fc56843eb939a 0x155425d8ee50db2 0x2454614805e8c43) (w 0xe640b98991155e 0x10c26d46438d86 0x5cc1e540439bfe 0x132476989f68d9f)) (q (w 0x245625d8f3b0e5b 0x27de3fa8e4300bd 0xe644fb8ebb11a5 0x2cd60b6852c955f) (w 0x2e2c24083ff0019 0x19ac1428f3e8903 0x32142c4a10c72 0x5cc8be83bd129e))) (q (q (w 0x2d2e0b6919a877b 0x49a30bc6170429 0x15442bd4b63922e 0x128400645518a3a) (w 0xb0c6a38bf316f7 0x2df63198e1b0baa 0x2e2e253861b0cd1 0x14942538a370cd1)) (q (w 0x1a8c006905d1b82 0x294c3fa85550cfe 0x28de3198e1b1aa2 0x2e00580111055) (w 0x20ac07984bd1e0d 0x186c8e08f3f036e 0x19fc340800b0b76 0x129c2aa8c1f0986)))) (q (q (q (w 0x1b0c1cc874d001a 0x14941f381ba8023 0x2fcc79f81b78cfa 0xf9e8be800c8377) (w 0x15e4250851d0019 0x130e0b98f2322fa 0x5cc47986131231 0x30fc48483e68c27)) (q (w 0x23ce03f882a87cf 0x6a42cd4919805a 0x78403b8212973f 0x7840798324977f) (w 0x2e7e1b88b9e864b 0x1af2400c8011335 0x1a6c3c58b9f1242 0x44f4215418d831a))) (q (q (w 0x9601281569243 0xab430b88f30439 0x261c2ed892b06ba 0x122c5b341578362) (w 0x254055805e91e7 0x17a055c0470186 0x17e05584a90946 0x32055ce531fc9)) (q (w 0x23466940c38a56 0xb9c3de8c208a57 0x1aa47d447bd8732 0x381a495c50b0a22) (w 0x148c0c04b67891e 0x14dc1ba800d0ab2 0x4a20c0c6df0c1a 0x4a60b0815b0a7e))))) (q (q (q (q (w 0x1aca0adc1a90bb1 0x462291c7cf0c06 0x1a6c437453782ce 0xc346c482128bb3) (w 0x2e7e16090a490df 0x5b41e482a91f69 0x2f6e4008890979b 0xe7448c88831315)) (q (w 0x285c7cf830f01ce 0x262e31985d503c6 0x2bc462e84a70019 0x1bac2aa8eb30cfa) (w 0x1a143cb4a179c36 0x15c72b479791a6 0x78c1cc83150f2e 0x323cbc8d30d0a))) (q (q (w 0x18cc3768b6b0576 0x234c3408c1e8577 0x300e3208fdc97c7 0x1b7c1d98b6b0019) (w 0xb7417b43b38c1a 0xab40ef821a9813 0x2fcc15d42ad8baa 0x1bb431985d50577)) (q (w 0x400c3644bf38586 0x3e6a606c39903c6 0x30561c68b511bfe 0x165260cc5431675) (w 0x302c72b804d00ae 0x15e0f185850ba2 0x183a605c45b1e55 0x58c6f5460fa01a)))) (q (q (q (w 0x1e3778006983b 0x8ca30ec61d1ec5 0x325c17b4c1f959a 0x2f761b78bdc985f) (w 0x1762352c2dd0d49 0x43b407245d98dc2 0xcf429e8aea986b 0x12647a2902703b2)) (q (w 0x1c1a0ecc3f907ee 0x1edc39183d50ba6 0x804145819707ca 0x1c40ec8bbb17ee) (w 0xfe41fb84991286 0x26f432a84d883b3 0x356c1fb81d90c06 0x12640388b491292))) (q (q (w 0xe647be41d99422 0x2544015888687ab 0x3f646fb81ec87cb 0x174e1688e3883db) (w 0x15544338cf30185 0x1b5c350800c8187 0x19562aa86eb0e9a 0x1e12383c33d0f49)) (q (w 0x1e963ed83b30c76 0x320fbc34503ed 0x18cc3758e1b1246 0x16ec15e80108f6f) (w 0x29ec35b8b728023 0x219e036892e8d6f 0x248e03b807d0fad 0x32497c8331255)))))) (q (q (q (q (q (w 0x18348ea851f8a3e 0x1542754b739bde 0x176c00d4bbba016 0x1540248c378362) (w 0x2a202c40509d6 0x1b8c6f1400b802a 0x2c3778326802b 0x32e09180ca864f)) (q (w 0xb92091c169178d 0x11fc34484eb019e 0x349c56d8587072a 0x12ec34d91bf0dc6) (w 0x6cc7f940cf8016 0x2c3718ae085cb 0x12ec60b872c872b 0x2a140ef8c1e8e5b))) (q (q (w 0x2b6e0058fd90b0a 0x29ca520c6ed1481 0x3d1c12b83a10d9e 0x220c4bf84750bb6) (w 0x18e446286d30d46 0x2dcc25d8ad10c42 0x2c3758ee513ce 0x2c2ea8a1688eb)) (q (w 0x25fe03e80be8d9f 0x2ac40bb8d41011e 0x2a541cc8f4b1106 0x18841f38475073a) (w 0x34b472680530dd6 0x2b4446285291dca 0x11d600584bb0d9e 0x3b7200ac0cf0029)))) (q (q (q (w 0x1b8c2c940cf8dde 0x29f441545938016 0xd145eb4a739e92 0x2b860f18d6894fb) (w 0x78c3e691c51231 0x1be430447cd8baa 0x2f1e0ed8ca68c13 0x1f325ebc5db1381)) (q (w 0x36a408247cd8016 0x18f422a800c983f 0x115633686650cfa 0x2c8ea8def17b1) (w 0x9cc24d8d849877 0x24842f44c3d90ee 0x1f3c16a82d3090e 0x2e041c1892085ab))) (q (q (w 0x309c74e45e99b0e 0x22745cd89631102 0x1f3c58b8d869703 0x1ec43a087ff23a6) (w 0x2c5e1a28ab90f5a 0xfd42eb87b50c9d 0xec414b89212072 0x1ff43d98ad31066)) (q (w 0x193e1c188030ff6 0x15aa613c5d10b41 0x12641a28b170c9e 0x3f9438f91d08c9f) (w 0x15141c483831242 0xe0e24c864f162e 0x21a2327c5dd0d19 0xeea258ca630962))))) (q (q (q (q (w 0x3d444014c3f9ce2 0x1ff441986c0988b 0x157c52e856b0666 0x139a360c9db0932) (w 0x1b3607786cd0d0e 0x3e010800f14ad 0x128e25184a90019 0x441c02f808d1055)) (q (w 0x3202fc92302d6 0x425c02f80c5012a 0xffa02fc92302d6 0x2314253800d1c36) (w 0x2b144e0408d877e 0x387c3088454812b 0x14c72680bc818b 0xcf44978742817b))) (q (q (w 0x20aa1dfcf81020a 0x1a740624455a39e 0x1a7c1618e1f0bb6 0x2a2a062c00b0de2) (w 0xe64539469f84ce 0x98c072492f88a6 0x40dc4de8dbb0ca2 0x2a3c50888331006)) (q (w 0x126439f87430e8e 0xe3453b40e58bfa 0x1cc7c08a0f067a 0xd3c7c04a578856) (w 0x295e2158a5700e6 0x137e02e84df04e5 0x75e0eb822312c5 0x88e2a785530871)))) (q (q (q (w 0x2702165c00b0595 0x2a9a21cc35111ea 0x42022a7c76d0f8a 0x155423a4a738016) (w 0x2a9e03f8bf488eb 0x2462562cbf51d95 0x1c0c1f34c4781d2 0x164e2c989629893)) (q (w 0x394c806892714ed 0x1a643028a9d1066 0x1fdc3fe866f0d2e 0x2c6c5098aed161e) (w 0x2bb64c989d30932 0x164c180855b0029 0x561ca8a7b142a 0xd4406e87191345))) (q (q (w 0x504460801513be 0x564ed89b5113a 0xfc427443959d0a 0x268e1668fa88b27) (w 0xe3418482670251 0x1c1c24387490eee 0x1d5c50882410212 0x1fe406b879d0e8e)) (q (w 0x126458d91531006 0x504470812985a2 0x4cc4ed899313a6 0xe544ef8015113a) (w 0x3c0c43b4267936a 0x200c5cf87470e93 0xe645768b1b0666 0x313e0a089db1396))))))) (q (q (q (q (q (q (w 0x379476382eb22a5 0xbae0a089c10932 0x17440d98c690431 0x24bc469868505d6) (w 0x258c62781e313b6 0x541ca89df04ce 0xd5200ac9b5113a 0x3142ed86111e7a)) (q (w 0x3161d186f10586 0x1bc42fa860d1a39 0x277a133c00b0746 0x230406e82671c4a) (w 0x2f1c1e1426785a2 0xd52175c00b062a 0xe4c1b586190906 0xe8c37882c305d6))) (q (q (w 0xd6a175c00b0976 0xd46a983550d72 0xb0c65381db0426 0x2c175831d00fa) (w 0xe4c18689b0806b 0xc7403e80350786 0xe8c37882c305d6 0x2c62a81790016)) (q (w 0x12ac058897e806b 0x9545ec855b1056 0xc442cf8dfb05c6 0x24405f40b18016) (w 0x13e5ec804f0956 0x18e4141864910d1 0x35d436c86a104aa 0xc7403e804f207a)))) (q (q (q (w 0xe641be81790162 0x1bb452082e708a6 0x99c4b180350586 0x2fcc0058015113a) (w 0x13e7668035802a 0x3203ecab71e09 0x2dd2048c5330a42 0x2c643b82730936)) (q (w 0x99e19e834f0eed 0x126c05b81590ac9 0xa8c0acc87704e6 0x200c7dc87230f02) (w 0x1d1c1bf838d0e5e 0xccc19e834f0e86 0x5047c08105141e 0x1bb432383a313a6))) (q (q (w 0x8dc1338af285d7 0x28ac0ac838d0546 0x2a3c505872f1006 0x1cfc39e87430e8e) (w 0x5664e988771e06 0x5a437682c30791 0x2f6406684e884cf 0x24c05d8bf109c6)) (q (w 0x5a413389f306d2 0x1c2c386878302b2 0xbac06f80d7190e 0x191c1d189930282) (w 0x2fcc4e582d10586 0x26d444e800b11c2 0x13c4ef8035002a 0x1bb45f987bc809f))))) (q (q (q (q (w 0xd402789630016 0x33c44ed4015802a 0x43a201ac141136a 0x23841c4903920c6) (w 0x16e4389870d19ba 0x1d1c01a80df01ae 0x276c58d88030f66 0x274c4c989b512f2)) (q (w 0xd644e80150282 0x13e30683551875 0x277c2b3853b16e5 0x1cfc3a387591006) (w 0x41405dc00b0282 0x26d444e88c101ba 0x14d461d40cd806a 0x159c222856c82b3))) (q (q (w 0x1d1c50887b11006 0x2c5a133c73f0e8a 0x43b447083870a7e 0x264c4e981410ace) (w 0x1bea151c15913be 0xd1415188030f66 0x26d44bc815913be 0x264c13381048547)) (q (w 0xbe439042eb8282 0xc4613390ed11e6 0x3a941c488670211 0x1ecc5088ab90762) (w 0x238418888030ff2 0xd1413382eb01ae 0x274c0a0818113be 0x191c4da89791326)))) (q (q (q (w 0x33400582a312c6 0x5644e8015006a 0x544da8fad1139 0x311458d403593b6) (w 0x33614d860100e2 0x5403880bb0215 0x227406e89b5006a 0xda41e540bb9182)) (q (w 0x5a429d8d750dda 0x50405887d5058e 0xd400a89b5113a 0x2c64bc800b0176) (w 0x42c133815913bd 0x2c44c9814100e2 0xd400a89b5113a 0x54c1f740b18176))) (q (q (w 0x22dc77c8d531d82 0x61c29a86f106da 0x7241c68b788217 0x9044018707186a) (w 0x2e8c39f87471422 0x1c406b80df05a2 0x60624d8d8282a7 0x140c7578695232d)) (q (w 0x21dc7dc83331842 0x54c4b183990302 0x238408589df0dda 0x25e44c989d30282) (w 0x2e8a085c9b50016 0x5040ac89df04ce 0x2ec058810b1326 0xd400a89b5113a)))))) (q (q (q (q (q (w 0xd60358100802b 0x27cc0f980090105 0x188420783b70732 0x35bc79d8b891306) (w 0x12ec3778d2d0992 0x15fa004c00b002a 0x260c4848d6f212e 0xe64310406b82ea)) (q (w 0x3c144b186ef17c6 0x17f435988550f22 0x276c0a080091382 0x23041a8889d01ba) (w 0x2600a81d713be 0xd4406e91031e09 0x542aa80ce8107 0x16f2004c9790012))) (q (q (w 0x3b7446080dd06a2 0x277c0a085550dde 0x5444e807103ae 0x27ca004c9790012) (w 0x2c11940b18016 0x4060058b248177 0x2a82085c00b0bfd 0x2c61041538016)) (q (w 0x6060058a9482b3 0x1e2a0c3c00b0f09 0x2c41a41c98016 0x8ce0058c5a83e7) (w 0x33da120c00b17fd 0x2c21942a38016 0xa9e00582a685d7 0x35d2188c00b1835)))) (q (q (q (w 0x2c430435b8016 0xdb6005891286d7 0x38b21bec00b1109 0x2c58843958016) (w 0x10ce0058e92876f 0x304a222c00b1e9d 0x2c61244538016 0x138e0058fd08907)) (q (w 0x37221c9c00b0725 0x2c1ba45218016 0x14ce005858286eb 0x17d22adc00b1535) (w 0x2c52345678016 0x16f600589368b07 0x33522fac00b12e9 0x2c2b845ff8016))) (q (q (w 0x18060058a828ae3 0x45e2306c00b0cc1 0x2c19646198016 0x192600591d4865b) (w 0x3622140c00b0501 0x2c65946618016 0x9c600582708d73 0xaca37dc00b1271)) (q (w 0x2c57e42b38016 0xf6e00583da8e43 0x105a2ddc00b0b75 0x2c66444178016) (w 0x4f6005813c8f03 0xaba0fec00b03f9 0x2c00c42af8016 0x1e600580788033))))) (q (q (q (q (w 0x2ff213ec00b04f9 0x2c17a47858016 0x1e2e005890a85eb 0xb9a364c00b0d91) (w 0x2c0ab42e78016 0x1ef6005898a82af 0x2f32297c00b0a5d 0x2c58648358016)) (q (w 0x219e00588b090c3 0x21ba442c00b1695 0x2c441486f8016 0x185e00586169107) (w 0x29d2458c00b15e1 0x2c50b48b78016 0xd96005836491e7 0x167a2ccc00b0b31))) (q (q (w 0x2c7d1459f8016 0xece00583b29213 0x1e92485c00b1819 0x2c00847a58016) (w 0x30414189d48017 0xe4c12a8257008e 0x12b40ba82330792 0x11d400a40118e06)) (q (w 0x2302119c0090183 0x22741f3816d0106 0x2438181d713be 0x1c44b1801512f2) (w 0xd2141c89d0466 0x6648bf878f0e8a 0x1e2c005403581ba 0x21dc46080351382)))) (q (q (q (w 0x22741f3806b02da 0x2438181d713be 0xa0c119801512f2 0x2e0c280148013) (w 0x1c9c5aa8b8d0115 0xeac147831f0ef6 0x4fc0a189ef17d6 0x30e43a2871d0f56)) (q (w 0x2c4ef8bb30e32 0x3744ed89d30282 0x244608343113a 0x1ae54c8014806b) (w 0xa1201ac0c1006a 0x258c0c08177057e 0x35bc04186551e76 0x1bac04683e70a4a))) (q (q (w 0x2c4ef8ae313b6 0x50446080dd0686 0x1c400483a3002a 0x26035889d006a) (w 0x2852005c6191055 0x14bc00ac0fd09a6 0x1a9c526869b0976 0x2fd4677403592f2)) (q (w 0x12ec2d986f500d7 0x46428383b88107 0x14ec27280e91232 0x1ffc32885690c52) (w 0x8ec42888531066 0x12ec04189c10bfa 0x126446080090282 0x25e44ed89b513be)))))))) (q (q (q (q (q (q (q (w 0x434035408b806a 0x230421c80090976 0x276c01a808b13be 0x1ae78788e0806b) (w 0x2304045c2d10686 0xadc0d68bbe8183 0x4642ca817d0bc2 0x3bc440802d03c2)) (q (w 0x3044b180ef0b3e 0x3f601a83a30012 0x3d2c47088c712c5 0x1ec43ff85690a76) (w 0x272c07e829b0762 0x23041a180090282 0x26d44ed8499006a 0x29ec76a8a1481fb))) (q (q (w 0x2544f0417d8976 0x5f44ef88e10106 0xd446083430012 0x20aa041c0fd13b6) (w 0x172a04ac40913d6 0x1a1404a84eb0da2 0x471418a83131546 0x20c4b180ef03c6)) (q (w 0x2702041c0fd0012 0x3d2c0868963107e 0x1ffc2b4853b07d2 0x20c14d83b10f62) (w 0x240a0849901fa 0xd4460834313b6 0x12040044035936a 0x25616082128107)))) (q (q (q (w 0x244bc80070105 0x1e46080350116 0x20e4b189f90011 0x16ca003c035000e) (w 0x1a01ac007009e 0x43400540fd809e 0x2e25d8c9f0962 0x1bb43198b6b1ad9)) (q (w 0xd407e80070976 0x5cc624417d92f2 0x1c004897902fa 0x3012119c0c102fb) (w 0x4fc2b491630916 0x1c743ff87ab0712 0xd0c5d9875908ba 0xd41198082827f))) (q (q (w 0x8cc3e689628107 0x8ee01a80070012 0x358475d895504f1 0x1da406c80e10756) (w 0x10fc5d8813f0f56 0x238429d8bd91382 0x264c0a08f4b0016 0x23041a1800713a6)) (q (w 0x258c077823b006a 0x3f44ef80090466 0x20a01ac9b502fa 0x3f600380350d9e) (w 0xa644e08ac112c5 0x21dc2e68e3f00de 0x155474088f31432 0x3f404186330dd6))))) (q (q (q (q (w 0x240be8343006a 0x462003c0071182 0x1c0b28113188e 0x270201ac9790012) (w 0x38bc6908bf5021a 0x272c74284bb13be 0x1c494896302ca 0x276c4bc80350012)) (q (w 0x3aec5ec8f4a806b 0x277c5cd8b8112c6 0x1c00480ff1d9a 0xd601a808391c2) (w 0xd6a07ec6ed0bfd 0x2f640748bf50132 0x59425d8ed31c5e 0x20c003800912f2))) (q (q (w 0xe1c3c44035806a 0x79402d40838396 0x3a632080ba8133 0x12ec76a8aab14f5) (w 0x153a09fc035000e 0xaea0bec7fd0c52 0x8ce1ca86ed0c66 0x2425d800b09ed)) (q (w 0x1e09f8035000e 0xd5a004c3df1699 0x1ba4327400b86a2 0x1a6c25d8014806b) (w 0x5600386dd0c9e 0x4fe5a783f11405 0x268a11dc117000d 0x202c50888330c0e)))) (q (q (q (w 0x1fe43fe833d069e 0x160424c8b1b1bca 0xf7c09f42798bfa 0x1fec56984cb1b42) (w 0x841ff84bb1636 0x4fe00381410476 0xaac1d2810109c5 0x3c0c43a80bf056e)) (q (w 0x3b2c7b4805308fe 0xbc01983bb1406 0x132c7698d411b42 0x371c4bb84bb04ce) (w 0x4fc4c789dd022e 0x841ff8141002a 0x941d5402f800e 0x1fe43d9871920ca))) (q (q (w 0xd1461c856d1006 0x227c5cd887c804b 0xa0e4cc8064827f 0x224c25d8dc71112) (w 0x226c00a889f0476 0x840a0802f112a 0x1b740e64015800e 0x44fa017c02107fe)) (q (w 0x1a9c7d6802f0bc6 0x371c4bb41cd8042 0xaee5b68ba28477 0x23ec50183f1083e) (w 0x841ff84cb07be 0x42218fc4bb00e2 0x1a2c374897704ce 0x1c4010831f0bc6)))))) (q (q (q (q (q (w 0x7347d689dd131e 0x99e2f18690839b 0x3218fc021005e 0xffc25d88e51da6) (w 0x4fc78443578042 0x4347a4413f910e 0x73418f8357027e 0x50400a802104ce)) (q (w 0x1c648a14015800e 0x29b41a288b501ba 0x1c8c3814112da 0x88c292800c827f) (w 0x371c09f41cd8aa6 0x386400380151122 0x1e7c53b4015800e 0x1c1c1668d3d016a))) (q (q (w 0x20bc428841d1b76 0x2044407862d0f82 0x28bc409886507e2 0x58c2328a031a3e) (w 0x35b408c8a8707be 0x25cc4bd85fd0996 0xf346e3896f12e2 0x2bc48c811701fe)) (q (w 0x12ec7ae802107fe 0xe1c55c40b58932 0x215407787b312ba 0xd142fe86b3022a) (w 0x844e689b911b6 0x270c5cd88d8827f 0xe1c6e78eea8447 0x19442d88e3053e)))) (q (q (q (w 0x4641ef813302c6 0x88c26484cb1ada 0x246409f84bb05a2 0xa0c4ad431f822e) (w 0xa0e25d811712ca 0x3be25d80ef09cd 0x2d409f831f0505 0xffc0578919022e)) (q (w 0x2d60778f5d0042 0x25dc46f8b9b12c1 0x371c07780b513ba 0x432403240b59eba) (w 0x26cc4b689ab230e 0x840a080b5135a 0x5400381171b8e 0x1a3c6488a7a80cb))) (q (q (w 0x1c03280af1232 0x3b47654065802a 0x3b4c1dd40b585d6 0x12ec086882b1dda) (w 0x25ec690896f027f 0x844b880af1eba 0x3bc4a841419b8e 0x3bb20a0cdc70282)) (q (w 0x4344158ed3187e 0x273444689b90507 0x88a175c4bb0042 0x231c471888d027e) (w 0x5040578f5d05d6 0x2234141895a827f 0x2bc25d80ef12ca 0x3be0a0813f1eba))))) (q (q (q (q (w 0x2724041c08311bd 0x843668266827f 0x3d7409f89dc8283 0x25846e389770042) (w 0x1c00a80ef0282 0x251c10e401580ca 0xe944724065842a 0xffc25d8d411b42)) (q (w 0x344c00a40ef8042 0x9cc0814007800e 0x110c87187d2802b 0x2d4c470413f8896) (w 0x49a111c4990283 0x1efc3c88a11137a 0x110c4a487c90f82 0x28c2133c44b088e))) (q (q (w 0xa0e1a280dd05aa 0x16946158031029d 0xc63eb87a107da 0x2cc441684491fd5) (w 0x53e249881b153a 0x258c3b288a51f05 0x28ec2fd833321ea 0x3a1446085091452)) (q (w 0xb560eb89b50932 0x2c6c3fb8a051671 0x272c4da83f705aa 0x277c526803f03ae) (w 0x1c4bc89db134e 0x121c59f42d5913a 0x3e0421580d700e6 0xbae24c8f771f9e)))) (q (q (q (w 0x218436c864102b1 0xbaa18fc6ef02da 0x269c4ed89d31326 0xc7c4604357800e) (w 0x27042fe88f5065e 0x1b5c65a867f029a 0x26d437787f51c86 0x276c515837f06ae)) (q (w 0xcbe29d89631396 0xd5e7e4854911c1 0x3f3a1c4c9d31326 0x35c1c483938456) (w 0x2a3c3a28f051462 0x264c19787950f36 0x269c4b182d113a6 0x24c3a4432f800e))) (q (q (w 0xda43cd81550e8a 0xee61bf80b11456 0x26d4460831f02da 0xcbc288851704ce) (w 0x14244e589d30a76 0xc7e00389a712c6 0x20cc3a285bf0085 0x1e3c5058a051ae6)) (q (w 0x3c145ef87870f1a 0x2d445038b4e8087 0x3ddc215432f87f2 0x133c1ef832f00e6) (w 0x274c4c984990086 0x22744b1850913b6 0x258a1f4c007134e 0x4304039441fa1ea))))))) (q (q (q (q (w 0x12343f884db0086 0x107c7e4851907e6 0x269c4b189d31326 0x276c1f48043800e) (w 0x1d1450643e9913a 0x1f5c01c80731abe 0x194c2158f171772 0x107e038849916a6)) (q (w 0x3f241f9848d1959 0x23d411c89c1083e 0x274c4c983e900e2 0xb4428482d513b6) (w 0x1c4d3889d12c6 0x1ab45828e3687d3 0x3d7c51588490f36 0x26d437789f706fe))) (q (q (w 0xfa421f844b0a22 0x272c16a8979063e 0x1c4d3889d12c6 0xfa616890d6863f) (w 0x1d141c98bcb0005 0x150c21583e90f36 0xd3c19e85110a82 0x196c13185f28007)) (q (w 0x20cc1c9cfc30ca2 0x111c1bf8a2b0f32 0x276c4e9838910c2 0x3c442448007134e) (w 0x25e44da86ef02da 0xd5a1c4c53b1182 0x264c001838904ce 0x272c44e89a713a6)))) (q (q (q (w 0xcf4199800712c6 0xc7c1a886a9069e 0x41c0c7400385aa 0x1e6c5478745160a) (w 0x2d4c545418f8f2a 0x28ac1f4838d07a6 0x1264288818f060e 0xd5e1a7833d05a2)) (q (w 0x28ac1f4838d0e45 0xb4428c818f0fd6 0x3d7c4168392831f 0x110c13389f706fe) (w 0x1bbc0c7843f088e 0x1aa40018357136a 0xc7c1a8833d069e 0x269c4e9899312c6))) (w 0x2274003897913b6 0x1c9cb05aa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8052963453100858569074882791252009),(1,5030631847936204309753200374186037),(2,19949194611137382822494212),(3,1761333),(4,887262459080605704),(5,4612235510913610194973),(6,14631420108),(7,1121514516997365801),(8,8892344059559316684945),(9,1085495068914720932),(10,1261144244769464340),(11,12102181084233474818073),(12,8301859076023881072668),(13,8560081975006121230376),(15,3992298951315569400473496666271710353914265616),(16,2040039),(17,15384854802590412783621),(18,170159960956092728983171897872027079843880),(20,1042376646607885932362908114969),(21,12953264180),(22,84121834545192),(23,1139547611030397143),(24,343044507341410933279262586662376633843765),(26,136904567169064),(29,3468280650071824998407),(30,1031430429486719028),(31,1139537709519003701),(32,9445858997602965242055),(33,2765540148958208497296555899363352454235488281),(34,15827621688108371738631),(35,7674638256168252833927),(39,139104865886423),(41,15436669071),(43,1040457422366761000),(45,69823804943402543954854023),(47,5030631860934592174129754219356200),(50,70126183859674299409661992),(52,1121519462786007127),(53,1116928445742768178),(57,15089733919008555704326),(59,79723788034088),(60,1121518365959504032),(62,37783433282875301598502932),(63,84121834528808),(64,84122371432488),(65,594249001921380068123667243049),(66,76171551048213166906933438),(67,684622468900487209),(68,1052281677784264068520481103889),(69,1116928445407207453),(70,132506252443863),(72,14832746653),(74,7121190900159715803176),(76,69823804943393746922299432),(77,108313439240333),(78,16980582625),(84,71938096854073946101915783),(85,59485488392382837678799481556271841326),(87,136903627317395),(88,12953575596),(90,7933045821426577326212),(93,12483674284),(94,69520577152638178315796614),(96,1116978473857376309),(97,139104395993303),(98,9335169526511141658664),(101,130869577650027682615951379),(102,34155733486830477241557017),(103,123709957873821),(104,1121502422301933622),(113,1033125766064871882756),(114,46691668932952115633944140038145482783),(116,131407143190700),(117,125906362728488),(119,1121521665970716824),(123,127008962437172),(124,117659959230615),(125,104465886666804),(126,1085473624880816281),(128,16845750444),(131,11364455386441161318405),(133,103915527053364),(134,15369691269),(139,16711983144),(142,124824616366435576399953939),(145,4868332964280801698196205312524424),(146,106115154288692),(147,68627642574071256218709179482255990809),(148,170159960956085299830819567783668955185177),(151,16845865012),(152,16710942750),(154,89464680079549716725309476),(157,11806335077677747380245),(158,1139533316036747447),(159,508967237274148934),(160,9150021957557917392921),(163,467994533489602041545992814728),(166,8449622215535994978406),(167,13245271212161403379789),(169,106115557081140),(171,8892362054164602585128),(172,106115557081245),(173,8892375573758436868136),(190,874055491539989483772663111688),(191,6287809437951800097018229366759442),(192,12819292332),(193,9445818456959444263057),(194,16980386007),(195,139100905914420),(196,90719508283524),(197,138548733771828),(198,9445872508398691844136),(207,72845455315073572302602373),(208,567611759503734255397161606097245829398557),(209,10773348923201055662084),(210,10773348927599102173188),(211,732948758531360015135107252228),(212,95118829191208),(213,95118829854760),(214,125905692565544),(215,90718635196456),(216,125905154768936),(217,125905155432488),(218,125905692565556),(219,75868987542909532200411177),(220,125905155432500),(221,348490853286043079066130556155036841713705),(222,1026915284114505769),(223,1026915284114505781),(228,1153060605512835124),(230,1031448024693031127),(231,1860034479557951543),(234,10846928735012546469897),(235,139104865755329),(236,312070063772080835068214406525139339124503292263342105),(237,100617059360808),(238,96218475716648),(239,127005338427432),(240,100616522227752),(241,127005875298344),(242,127004801294376),(243,138546787024920),(245,1040455772629557383),(246,8892371100948827127849),(247,1035923583015108649),(248,1035927981061619753),(249,16980517089),(250,46691668915620048241965111134101348372),(251,130870831952070099880812585),(252,14362550358),(253,436899747228860447),(254,139104932839644),(255,136904230830144),(259,91820295004200),(260,128104984272936),(261,87971198967848),(262,97317853143080),(263,128104984256552),(264,1049422835011190824),(265,792724804889280552),(266,1044931881714614312),(267,1117024664621465641),(268,1044926384022028328),(269,1044931881714384936),(270,1044931881580167208),(272,262473514794756239832709087236),(273,9150094020649983221785),(275,76166901937212008021106743),(277,1788082988123365394),(278,13577312604387119865903),(280,279807395833728110513388732462),(281,1085495069049020609),(284,4611924736697375596552),(285,136905304703040),(286,18112881625602677411431079099828224049),(287,484580037223544979833145699940831389499438),(288,1153027620096704657),(289,2150190453584401461496005454520324),(290,117655261069376),(291,126034501461787381667758092),(292,1031448572636569773),(300,12617965620),(303,435612607086797223265232412330160902545428),(304,1288056434617212954),(308,508960088569274407),(310,1612345296145604655),(312,9261337509272361509036),(313,136349105725449),(314,594278926820155492881434476677),(315,13023964319322235707412),(316,309519165776233378077987061813),(318,9445858971761623122092),(320,140754468716764),(321,3434484920534672031760940012176083958815236121),(322,5192910949640580324625887889039401),(326,1441187619047596049),(330,1441220604597739537),(337,106115355779217),(338,277330607474187983474303238160),(339,132507124637873),(340,106114751782952),(341,97318524297256),(342,1085494515534463016),(343,1085494519158980801),(344,132504104698031),(345,132503634845841),(346,106114751766568),(347,97318390079528),(348,132503030833192),(349,22079152153),(352,106114751537192),(353,132504104607784),(354,132503030603816),(356,9195003956),(357,1080987618580553885),(358,1711436585126076507),(362,9150666008041712255029),(365,12282388532),(366,12550823988),(367,12013690932),(370,8449315930624192716840),(371,9445818459706277462199),(373,1260136399559371186065232433034556524271673369),(375,116010758905988),(376,1085494519158644900),(378,968374536742576180),(379,103366039732276),(380,1585335794821455903),(381,11946721332),(382,124825501864207505133215748),(383,12617809972),(385,9297978754047796494389),(392,1085489568940482612),(397,4612194978515957129245),(398,1117010917370028164),(400,126035017979635242799349786),(401,53171412006145085557781410714598129673),(402,968374534258720808),(403,1035951623783325748),(405,1030000268750843009832117837849),(406,1031430430359216180),(407,4169401061505099137031),(408,37782510954696409709330492),(410,1333101226581327889),(415,139104060186812),(416,563003286044237884),(425,14020088508101261893661),(426,139104865722574),(428,106115556941876),(429,132506050896044),(430,102815344336948),(431,139100906020916),(432,15385147569556372815908),(433,106115557072948),(434,1153045212618170420),(435,136903559790678),(437,97868213100596),(438,132504104468532),(439,103915459944500),(440,139100905906228),(441,139100905775156),(442,1139543209560957085),(443,7084401006900166230069),(444,1657454962584068113),(446,1139543209829457972),(449,1393950400152372483058350531899666872756592665),(455,8412706204990915739805),(457,18480553841315326160700625470848942464150312276955892323418137),(458,132506654875825),(459,100613635866654),(464,105565935550637),(466,100065759912069),(468,1080969473349263401),(473,1139543212849553460),(475,9445818439364641030301),(476,5030582333660618005764144395362329),(477,131956362371276),(478,1153054010859069593),(479,1393950399653790280274842171721689101748084756),(486,548888),(487,68457533957671618096152682156290940934),(488,881516675298209404273119911940),(489,51682885181447),(490,9445602261084499288209),(491,1711436584387829820),(492,141303955112000),(493,7785233148369635000465),(494,9445854485756463734944),(498,819690320177823768),(499,1153054010859249824),(500,767554863252613549362805833758),(501,9298194941127789568041),(503,125358017388676),(510,15237519568273341603919),(511,15436832983),(512,10920936392636995239961),(513,8892375605649576943782),(514,40047638594530191857832252831802228776),(515,99143871261571439259156550),(517,103366038814757),(518,8486502191234995634310),(519,69521536631054379802312838),(520,4612194980717128065053),(521,139104395993248),(522,633901471333153050184327233701),(523,1121502422705111185),(529,4169428085299738984495),(533,15053020595190753755202),(535,136354408931537),(537,1153043562679910572),(539,2398324453952106733576),(541,4612122911576070422557),(542,14161658060),(544,4612100385331260874783),(546,1153060608801169580),(551,136904097587406),(553,8523413684433733386406),(554,1031445275376500870),(556,96718677764131257546252317),(559,139101979811892),(560,76171182104309096405598341),(561,120959433736244),(563,13209454080476299665487),(564,1044962122311278799),(565,1765472634030112814),(566,188022327492687),(567,1711473419906539573),(568,15237447501881062907935),(569,70126183859667699789512744),(571,1153048512227303590),(573,707149264204210309),(574,1126017567943016582),(577,9445746381770133455005),(579,1787965337627672585),(587,140754468700333),(591,1085491220020060320),(593,123709689569425),(599,106113409425544),(600,9150670555079096615127),(606,896320791733747847),(608,120410953269398),(609,9445818456959444590745),(610,9445804950558608949300),(617,1153060607257886927),(620,61147023387113680251499777186010087465),(623,74962293070094573854990345),(624,14966907031),(634,309518863544778468921390080008),(636,126035128804232467466305562),(638,139102650925213),(639,131951059804241),(640,121508518396059),(641,137455128289455),(653,307041169708493860410606764060),(655,139103053660364),(656,139104396042433),(657,65804493416521889230372855713733558332),(661,53198639728292135961665617),(662,77380144799411770892746909),(663,9445872508401780187329),(665,139103590424767),(667,123705595469960),(677,262472306053458110236139733022),(678,262472003637517751443241058334),(680,1153045214363517088),(685,139103724863681),(691,139104395731133),(696,1153027619761135761),(705,1139543210768965815),(707,15436906723),(709,1878069771674361916),(711,13134644785966536368173),(712,1603336999258103813),(713,122060220317767),(716,869298644212678696),(717,103366375276596),(719,100616857894952),(725,689131017068421252),(726,34155954870277359087591444),(727,1612349146651181143),(730,1135044010329170076),(731,13208620918393862373446),(732,18790686727),(733,1085491219684319404),(734,9445872508950931685428),(736,4169256927622238248968),(743,153935184863237),(744,128108608659496),(745,11363757329598632009769),(746,132506789404712),(747,1657386792527913039),(748,139103321694260),(749,132506789388328),(750,136904835899432),(751,136904634564649),(753,1080992019110461481),(754,4095636594410358423596),(755,8560320698773867495464),(756,153825243944818341567565991143492013989908),(757,277331515718263861816842534956),(759,1035890043883544624),(762,139104932519988),(763,11363649245956354228265),(764,4611978777144930369544),(767,1153027619291373721),(768,9445818460806795747517),(771,1603350193599430733),(772,9335137974920638832680),(773,33853944789819433645621292),(774,132506789093553),(775,4103505915361062219786774462631271756716163116),(777,1013416031312617512),(779,70124560519167615516966952),(782,1139536614907412685),(783,97864924012605),(784,1153047963545297086),(785,1080994217999302828),(786,1135039063399170220),(787,72544109497576520995094580),(791,9445746397715199402129),(792,1648378493358686254),(795,1085494518957334568),(801,1080987618580553881),(802,5192923328738741700998736051929141),(804,139104395968732),(806,4612172460519565484112),(807,140754200338472),(809,53332153065480),(810,1085491219684491454),(811,34155880939179279707873309),(814,12282265652),(815,1139542662422175796),(816,12819341489),(829,1544801748974714930),(833,41875550220003123746393228543935094837),(841,874016801191287238682191536137),(847,262474118076921284249331556358),(850,1017933926738911284),(859,1157564206884790324),(860,1153054010657661100),(861,15237447501880391680031),(862,77380587633869427754631340),(863,1116972981668618280),(864,626472622134646526739017637929),(865,123709756547255),(866,9298167942076121628828),(868,8523359638489224388648),(869,15385147566805177770004),(871,1085494518890553384),(888,141304224686144),(889,139104932896993),(890,127008962027560),(893,1017928976788996268),(894,136905372770529),(895,623993717859756210052324884622),(896,53801811167832815182774324),(899,1711436584052023349),(900,1135037413527748797),(901,14499438108649850052614),(902,1787965337157812228),(903,228700096462856),(904,563003285842878534),(905,1823994134176776196),(906,1842008532686258180),(907,193520556761167),(908,15385147558008749203476),(909,463922444504588329),(911,1445717610041311280),(912,1139548160517324957),(914,10920927384338631565337),(916,824246703007866993),(918,131956899324119),(919,3481873),(920,15975240682192081371144),(921,1769972931565568044),(922,106115154231348),(923,1035875746742345758),(924,58488567378209362966962027421277470764),(925,13208332681418425950249),(928,3449113),(930,3514649),(931,3547417),(933,3318043),(934,132506252337342),(935,226505905651792),(936,3547421),(937,1153060604707446836),(938,3514655),(939,3547423),(940,15385147560757058314260),(941,3252517),(944,3252519),(945,11946795060),(949,940906974150813457501633093754),(950,3481897),(952,3547433),(953,14499618272979467206722),(954,34155733387751285439406105),(955,1783483730447679532),(956,14942340130748496445506),(957,1819512527466643500),(958,1842030525603495980),(959,15385147562957692182545),(960,15100780697),(962,120958561230900),(968,3547445),(969,2287643989510520619033),(971,8560329699375852216360),(974,3547447),(978,1139543212245573684),(979,3800466176179530096665),(985,3547457),(986,3252549),(987,1085494519159070926),(988,23689633800),(989,446469242895894759199221553935214574714889),(990,1085494516071473192),(993,3023177),(994,3481929),(995,197367706468360),(997,125906027847732),(999,14610298737421724516418),(1000,824245053740425329),(1001,180326148710470),(1002,3579091739244912386068),(1003,131951194325124),(1004,136903559970902),(1005,139104396026044),(1006,2924887),(1008,1004350550357254152),(1010,3800421137435886805033),(1012,15101100189),(1014,103363018915880),(1015,69952773377026917369617220879855747097),(1017,188023401275474),(1018,1153048513301045438),(1023,3514721),(1024,123159664861280),(1026,53332421566493),(1027,11806479192865823432752),(1029,3416421),(1030,3449189),(1034,17115798362060730315556572930930704409),(1036,3481959),(1039,34155954870293305429254226),(1040,8892362092100639424552),(1041,124807187562548),(1043,15235055668),(1045,9798992004),(1048,1387177408666705956),(1049,3481969),(1050,9445746381771072839720),(1053,2150175606465101724096830399414301),(1054,103365100068916),(1056,1121522213578809396),(1057,58032239807678381459578905),(1058,127008895590557),(1059,15385575404921151725609),(1061,16712081448),(1062,876646),(1067,51177427936563469212387985891740778502),(1071,136904633532480),(1073,1589839394113216572),(1075,968374537145172100),(1076,136354073264332),(1079,57733181580107307199561768),(1081,16710942784),(1084,188022998655063),(1087,188031454339154),(1089,132503634845736),(1090,77379554359468629979152541),(1093,139104396042430),(1094,4612194980714980483113),(1100,10920927390935567114248),(1105,140752388079739),(1107,1031424931592904756),(1108,37783101264010968750694429),(1112,77380513806356338425209040),(1115,5192910949640875522083311016607930),(1118,1585447395251560456),(1122,132506252443855),(1124,1117016417613045964),(1125,1116960334063304791),(1129,1040437629077045288),(1134,3579091739246523285552),(1139,140754468184116),(1140,2072795),(1141,5111711973284187454607561636053045),(1142,124830741473687052800024663),(1143,1116993323170717828),(1144,9150148069891349381175),(1146,4612194980714644938793),(1147,1585335795895246877),(1148,1396151622304153631),(1149,125908712800453),(1150,136353803935839),(1151,37783101241484723471327252),(1152,118209781997620),(1153,9298244508218461790415),(1154,15238163630849214046246),(1155,16980410593),(1156,102816619528358),(1157,1040437629076840488),(1158,4169428067158266929193),(1159,307042076661112988414421516332),(1160,869298094457880736),(1162,1153053461506171095),(1163,1396148323769294879),(1164,84122438541352),(1165,436899747497435206),(1166,10773348923201055662101),(1167,9445872498503692214324),(1168,2292174755704676234238833057022001),(1169,1080944184649654312),(1170,9150598484838997041312),(1171,911232072313303401007386591279),(1173,500916415587222887709215670744273933254700),(1174,16979828788),(1176,1117018613951438900),(1177,136904298946775),(1178,1139543211976876084),(1181,74962256325242260932788414),(1182,8560329691126360490116),(1183,9865429032),(1184,127558717841460),(1185,13577366650331427348521),(1186,20771479616322655426023469253168414775),(1189,1013431975908974737),(1190,76473450493253093336817872),(1191,1153054010859184288),(1193,1491011),(1204,139104328909025),(1218,454892702778204165),(1219,11007057972),(1222,479164098140114835557433659434000871399449),(1224,106115154256019),(1226,136349240836228),(1245,12617670708),(1246,1711436585125765173),(1251,4237311749177297981555786200275051154778791982),(1256,4169419078102162186310),(1260,11806479219254303899693),(1264,1441187618913443871),(1265,1540287703718486098),(1266,106115154108468),(1267,15101255830),(1268,202326246514785),(1270,2892057),(1272,386275075358352202930248392745),(1274,1013430876397641881),(1275,9445813956658553520318),(1277,423386198426460180),(1278,423386198426460168),(1279,3579060201952221798408),(1280,1540284404713701407),(1281,118211594543302),(1282,3383639),(1283,2810185),(1284,1040455772629418055),(1285,3383607),(1287,279253417023709204),(1288,3416445),(1289,563012082338471996),(1290,139104328851662),(1292,140753462083795),(1293,1802459),(1294,8117549265122436989068),(1295,391858252255797268),(1296,3468379734762661847065),(1297,423386199231766545),(1298,188022797295667),(1299,12282150964),(1301,170428463505461),(1302,3121521),(1304,11363757328498918924313),(1305,3800421128089433776153),(1306,139104932954332),(1307,9445818460258180800702),(1308,13208377720165559361615),(1309,139102986444988),(1310,8892375604550803234868),(1311,106113879220276),(1312,1085473625350733984),(1313,4169459609949992255536),(1314,100615582834820),(1316,1013431976714576025),(1317,16980582632),(1318,17247993920),(1319,2941271),(1320,9335169517704041652277),(1321,1153058959735447742),(1322,1855536379099578448),(1323,170158797557023387813807927260372323737606),(1324,3579091739247999860806),(1325,2892097),(1326,4169401061503622676521),(1327,29319919473864323361112112),(1328,14161313844),(1329,1085494519158989007),(1330,96720817640513391863169065),(1331,309521886228302928163606331430),(1332,11843372707404138905636),(1333,14021128846212858257453),(1334,8265109705263628132448),(1335,119998505633616957727252489),(1336,3023207),(1337,1085491218207924381),(1339,262470492037476332793191841836),(1340,34155954726160522683949081),(1341,1802455),(1342,864776898751209525),(1343,13577366650332836798481),(1344,15369609373),(1346,1085494519158644788),(1347,125358420115613),(1348,170158797617870616624283206076763727773700),(1349,262474118076930293647676858374),(1350,105015844151461),(1351,3416373),(1352,1134975282328625239),(1353,56630687752233),(1355,562980193548083225),(1356,15101255837),(1358,3383655),(1359,1544803399852982332),(1362,16980385980),(1363,9150553418602596343848),(1364,37782510954693659118002205),(1365,131956228079773),(1366,3800421130838347259945),(1367,77380107932946869700190248),(1368,9445818459157528158248),(1369,123160269340877),(1370,3121509),(1373,14899929238),(1374,226503757905980),(1375,4612235510912603635741),(1376,30527590802285351592599560),(1377,1071980421272051902),(1378,9150553449942435963012),(1379,123709756727446),(1380,684600476050317336),(1381,684582881716527128),(1382,124258908332084),(1383,139101174472756),(1384,1035951623783465166),(1385,3449161),(1386,1540367426364694622),(1387,436899746759098376),(1388,436900846270726152),(1389,8892371100950101131304),(1390,463918594066391081),(1391,1657386792527601681),(1392,8892375605648435896360),(1394,3449129),(1395,15503990999),(1396,1711436586065436741),(1397,4612122919274396909628),(1398,74958013011088825471696956),(1399,240186664709712207524212817951),(1401,1387141674270367780),(1402,11990861078954968186946),(1403,11363757335096324431892),(1404,15089999660526313381934),(1405,906265804603555089398026919989),(1407,508942496047636505),(1408,1126024165750956215),(1409,3121495),(1410,3514711),(1411,2810167),(1412,3969998169230718473196140661183904215261003817),(1413,1265580220942393389),(1415,4612172460519632535612),(1417,4169401060404111065148),(1418,3579091739246523301948),(1420,4612194981816908029997),(1421,193521630584924),(1422,633898146676441616215547707565),(1423,4612235510914550038588),(1424,9445818464106941382829),(1425,12617924660),(1427,4612235516959917588540),(1428,4612235516959917514800),(1429,3468379744108645072934),(1430,3468379737511575330854),(1431,14020088513050473668653),(1432,3514697),(1433,68723839295543),(1434,77380144799411770893017245),(1435,63143522693401077372461681260232409148),(1437,1585329197751713809),(1438,136354475008087),(1440,153934379556881),(1441,12101528030948404568089),(1442,140752388317374),(1443,4612122919273859915805),(1444,12101573072442370629657),(1446,436899746759081992),(1448,188022797295623),(1449,3579060207450451075097),(1451,45943350546413563970773016),(1452,4169459615997507649616),(1453,4169450602750603296816),(1454,508960090381402120),(1455,1603336999258169389),(1456,141303955292272),(1457,562197983985518682105849910628963032752153),(1458,3984951637365066612804),(1459,1585329197751590943),(1460,11806479219254303727645),(1463,360326454774497288),(1464,3800484196078684782623),(1466,3579082725447514095624),(1467,9335097462319832473764),(1468,279253416017076232),(1469,1085491219885859020),(1470,9445818460258180800552),(1471,2629913),(1473,292768063860973588),(1474,1396151622304055327),(1475,140754468847806),(1477,77380144857960215316136109),(1479,1396172513025105961),(1480,1720413),(1481,1477288985042141192),(1482,12102055019725577568264),(1483,1265559328745046071),(1484,1044961022799282309),(1485,562985691240636447),(1486,8892344075504718160017),(1487,7121298999745717608488),(1488,292766964349476889),(1489,18790817817),(1490,292768064330965021),(1491,10920927384338228887560),(1492,436900846740570182),(1493,7674638256168252850185),(1494,1441255792191217705),(1495,819708464871432246),(1498,136903559659584),(1499,436896997980028959),(1500,15369732229),(1501,69521425950599287017889927),(1502,137454121574547),(1504,3579082717203525869585),(1505,1544796801105182728),(1506,11806425149670295044113),(1508,47522051017484428944849675546907615249),(1511,14020088513050473963612),(1512,14020088513050473570349),(1513,51177306242105847302383458256748224518),(1514,1441187618913329169),(1515,1117025214376214568),(1516,136354408882380),(1517,123159664394264),(1518,1031422182813835316),(1520,292768064330924070),(1522,4612194980714980540433),(1523,1794205),(1524,1761476),(1525,1441220604597764125),(1526,1044962122310688903),(1527,4612194960922965778457),(1529,1085494518219284520),(1530,1117010915356762244),(1531,1333091880732508185),(1532,292764215905869853),(1533,1860047126156468294),(1536,292768063391318033),(1537,1044962122311000199),(1538,2150128559605231334346751075393563),(1539,16711950529),(1540,103366643712052),(1541,1135039063399112893),(1543,117657945956485),(1544,8117414164280642871441),(1546,465523227511551999954969223640192697753604),(1547,1040455223410835663),(1548,12987016787981569875985),(1550,8117490733720444018833),(1551,279253416017076244),(1553,4058747614811979825190),(1555,8707903660214080274472),(1556,15101173893),(1558,508963389252026455),(1559,66497856856305024539598900),(1560,508966136084504593),(1561,193528878342224),(1562,7139717697535322519705594347487263),(1563,72846230033291969760231464),(1564,563012082002829357),(1566,74961518351852532266680345),(1568,14020088513050473963580),(1569,1071983720074371111),(1573,14093983877),(1574,14765072517),(1577,13208377720165357707305),(1579,752156666665181209),(1580,1585329197751713884),(1582,1044962122311327951),(1583,106115154460838),(1584,170427993694255),(1586,1080981565830127687),(1587,419248647526212502388084480795719975976966),(1589,9445804949457486725286),(1591,1896077570093490184),(1594,188024743452742),(1595,1477224662806372369),(1598,1612349146651090982),(1599,93702598165046504173404166),(1600,1135012671898640540),(1602,131403921899695),(1603,463901001544572935),(1605,1612345298225864751),(1606,117659959222405),(1609,1788117074863382532),(1617,16980386002),(1627,1130533264211607716),(1630,122407650373614628820762655),(1631,1396151622304178207),(1634,1135030266232430748),(1635,1867923),(1643,76473782579614785410146357),(1644,18790686725),(1645,12101951378110745485337),(1647,10773348923201055662093),(1653,1477242806694608904),(1654,138001595465780),(1657,16980386011),(1660,1603336998251470853),(1661,1139540462862303411),(1664,15238163663834562879558),(1665,1441214007528095785),(1666,3468379732013882744852),(1667,1585335794821365789),(1668,29058342920),(1669,14942159953224739758086),(1670,170428463505427),(1673,2040049),(1674,1116978477883990077),(1676,508960090381164569),(1678,1153060609472446652),(1682,1396146124410396679),(1685,11363649242107861958661),(1686,123709488251015),(1687,869283249304879120),(1688,1950110319858933786),(1691,1711436584052023325),(1692,193520556802065),(1694,14020088501504192159789),(1695,262463237633895815541051154436),(1696,15302541444),(1697,1589806406280986655),(1698,1612345298024915023),(1699,8892375605649107067056),(1700,56630687752199),(1701,508945242477699080),(1702,168797668150216573936684183442075429158916),(1705,14765711556),(1707,139103724904655),(1710,108312969494662),(1712,1441220604597854239),(1716,1085495069048881318),(1717,1441187618040832017),(1718,1135030266031128732),(1719,136354543149262),(1720,139104395690157),(1721,1860038328989442086),(1723,139104395952316),(1724,127005875388591),(1725,17613609744133712665672854680073576454),(1728,43985028718600),(1735,2150098845719558013830939430526982),(1736,15385147562958698979373),(1737,1026942775261053080),(1739,139102114029751),(1741,446468079719961639672241948649216935002116),(1743,16980582641),(1744,125358957019342),(1745,1130534363924848806),(1747,2941239),(1749,2398355985747239272465),(1750,2398324448454548594696),(1753,216195324652494856),(1754,887262459214823432),(1756,911234489795985226393683623982),(1757,13577366650332836921392),(1759,1585335794821480477),(1763,2040001),(1765,4169401057655331938335),(1767,176475777458226),(1768,37782510824074426181738525),(1769,553978492455714871),(1771,479170744280076426255796059554922390429727),(1772,15638085797),(1778,4612194980717128286268),(1780,1153045214430617760),(1783,16980517069),(1787,132506655170695),(1788,136343804436535),(1790,130307430326404),(1791,188022797295635),(1793,421967749342159459622661963987299036446724),(1798,14020088513050138124341),(1800,508963389251969055),(1801,119859250946199),(1803,193520556818449),(1804,2040033),(1805,132506655138011),(1806,16980385988),(1808,1153060609539834076),(1809,1605811),(1813,633898146676441614016524451974),(1817,3800466180030908203016),(1819,188024743510103),(1820,11363757328498919055401),(1821,7933045769745771864089),(1828,13577312604388260847633),(1830,126457864577158),(1832,7261379967809664439706084396597314),(1833,1612350795918622799),(1835,8560329705974331129990),(1840,4612122919274128351261),(1841,4612122919274464075836),(1843,9335178527112722612397),(1845,1585320400987488287),(1848,16712081637),(1850,37783101282034714921148469),(1852,139104932995301),(1854,13208332683068834242601),(1858,16980123805),(1859,1657421977235603564),(1863,4058747620860099223622),(1864,463918595073040422),(1867,1477242804748099601),(1868,1477242804882317329),(1871,1603340847884836900),(1873,68725987041367),(1875,623994626140793147029368209580),(1876,1126026915805282482),(1878,153935184896025),(1881,1153058959735447774),(1886,1761485),(1887,1002765587886699769367693377567),(1889,139104932970718),(1890,1139548160517439645),(1891,4612194980717128286244),(1896,1010196854899879905402200621122),(1898,127008023134415),(1900,1441187619047546897),(1902,1153045214564720797),(1903,8302034753246813757597),(1904,15369773261),(1906,14899929286),(1907,122060220809351),(1908,1080994217999245484),(1909,1441187618577842207),(1910,14899929223),(1911,118209782169747),(1912,3468280650071825096723),(1913,9335137996365948010660),(1915,3579091732649788907545),(1918,1135032458006888515),(1921,18790686737),(1922,1387141674270367764),(1924,136899398729752),(1926,3468267139274218135578),(1927,292766964819312671),(1928,9445746397715199426717),(1931,1802387),(1933,1603343596529541197),(1934,140751515803838),(1935,28412966787176825497002004),(1936,140754468610253),(1937,9445746397715199697049),(1939,72845344589573134576918664),(1940,1657386792661819409),(1941,1135039063399170237),(1942,122060489285767),(1944,2695489),(1945,13577312605486631624745),(1946,15680241429891399680048),(1947,37782510923156367232720925),(1949,140752992264399),(1951,1117020816129425449),(1954,1657386790648406055),(1955,1135037413527888044),(1961,9335137994716412084412),(1964,1950120765420961833),(1965,139104396026076),(1966,2072825),(1967,1860038328989499447),(1968,1013431976647467161),(1970,16980476129),(1971,8412152194057900466201),(1972,14430118095),(1974,131957436235919),(1977,463926293265309734),(1978,4612235510914549817373),(1979,6510272591),(1980,123708011389064),(1981,37783470270965980770877486),(1984,270246217768968212),(1986,5192923331761425220952177470046368),(1989,59152937974807478921969944492704645156),(1990,15302287492),(1991,188022595969055),(1992,15235514564),(1993,193520556818509),(1994,3579082729298288107551),(1997,252559716987521837668862312452),(2003,66498963705999737037668492),(2007,1657386792662081584),(2013,83571205734424),(2014,4169401036213244305413),(2016,11363649243207575085076),(2017,62126970576913),(2020,262472305979671133941301526556),(2021,1711436584253612092),(2023,119687567288493311217205314),(2025,1400655222267109407),(2026,103371939267685650061312087),(2027,2535563670948496279326199803977774),(2029,10920927384338698674184),(2034,309519165997544756919495245870),(2035,1612349146651090995),(2036,1126036812013772990),(2038,761925),(2040,1044962122311188519),(2045,1711436585125814331),(2046,11363464594523139940357),(2047,20771337592410081520240230993746149422),(2051,1860043277261791270),(2054,279808000370424893023302664236),(2056,227056064061522),(2058,1802419),(2060,13209409048328652177495),(2061,4169459609948045951024),(2066,14905446623357811671084),(2067,262474118076966323544475885574),(2070,869295345343234198),(2074,132506655170758),(2076,14610298723676822274079),(2077,125908243038405),(2078,1153058958460068023),(2079,119687825583426245512011807),(2080,15100780691),(2081,1139537714419056815),(2086,13577312604387119996969),(2087,14905446628856175190060),(2088,144295676237479092629783422816950273032236),(2090,76169411045737387634639004),(2091,141300197097568),(2098,15385147558008749203492),(2100,188022327492615),(2101,140752388079727),(2104,1153058958460182727),(2105,57430728741723228793978967),(2106,28412966787176826168139801),(2107,11363649248705133297709),(2108,743120329546866696),(2111,104465886683271),(2113,8486186851289075605528),(2118,11438134386306641748021),(2119,136345952182359),(2123,1117016417277452433),(2124,1661888742552166470),(2125,9445818456959310045329),(2126,463918595743883272),(2127,1116984526607818884),(2128,9335178533710396661980),(2132,34155881083301064249384968),(2136,139104395952189),(2137,93694038664112275101630468),(2138,37783101282035265012547652),(2141,37783101313557161721536541),(2142,508942496181723153),(2143,53171412006152339592386521244270780445),(2146,136354543165644),(2147,270245118056013844),(2153,170435509936178),(2156,9445818456959310471328),(2157,9297717521632727933015),(2160,216195324518277128),(2162,436896997912551432),(2165,1117024113858846924),(2166,193522435891277),(2169,3468379729264097042452),(2170,270246217769000985),(2172,140754468593854),(2176,116011228913830),(2178,2213847999418284015624),(2180,37783101264017565485015076),(2181,1117018055470555173),(2183,2398315440155648008200),(2184,43985162936328),(2185,15906603213),(2188,120410952876103),(2189,1080925489730412631),(2193,124831036608031949542965311),(2194,1843419),(2195,16711123008),(2198,8486511133003174191143),(2199,30527775260712291088408584),(2201,1139543212379906223),(2203,2150158270771006118245676664365097),(2208,193520556679197),(2209,27917492244),(2211,1333156203773370385),(2213,96718677764131257546350633),(2214,423386195406520339),(2215,3579082729298489434143),(2216,114860570999345522154332230),(2217,436899746758729748),(2218,515044718533180521813973803150),(2219,62871780364736985262334092),(2222,1950091627691679780),(2223,122113314206249757130063927),(2224,12618653871907063652422),(2228,123314344747334449559617602),(2230,12102523333613684621382),(2231,54500498010216865679595968775403913282),(2232,37783101291044111051563044),(2235,16948995741288587545664319651470950404),(2238,1153054010859167904),(2241,1605779),(2243,16711123040),(2244,16711950460),(2246,123705326968968),(2247,4612172442925433061431),(2248,2924897),(2259,1085494519158980814),(2267,14648192030184112226374),(2276,72845455346594921403482248),(2277,1085491219013312672),(2278,43985162936337),(2279,125908847091845),(2280,53171655395067583412431608611286155295),(2281,193520556695583),(2283,9482702938456559116435),(2284,15385147566807593812028),(2285,37783101322569309785456700),(2286,7895909108658213396501),(2288,16912449632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742598 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234a0c7c00711f9 0x269c24c8141202a 0x14244ed889d000e 0x23d477089c084cf) (w 0x26d437789f7155e 0xb544ed8267063f 0x36d2133c9790732 0x1a1c5cf84c704e6)) (q (w 0x5041abc39911a6 0x276c4d38499031e 0xccc284889d000e 0x26d20a0c3511182) (w 0xd4446081410596 0xb544bc800304ce 0x2a044e040039396 0x179474341419882))) (q (q (w 0xccc19e86a9078e 0xdfc13289f70282 0x28444198a2b17a2 0x1f9c3ef87e30f3a) (w 0x258c1688b2b09ae 0x272c4ed8007134e 0x2304165816d0dde 0x1a5c27684ef136a)) (q (w 0xc214850b0a1e 0x2302001c2d512f2 0x398a0a0d0f51dba 0xc16a89b5031e) (w 0x38da132c007134e 0x1f638c807d0fbe 0x213c502880d07a1 0x27042fe86b31092)))) (q (q (q (w 0x431403e80df1dc2 0x99437781410a76 0xb544bc89db13a6 0x269c44e89630006) (w 0x2cf44d3407d800e 0x1d140844141800e 0x28ac049879b04e6 0x115c4fb837f0162)) (q (w 0x14a40b68edf02aa 0x25e429d81410dde 0x2304199889d12c6 0x3052132c2d506a2) (w 0x35cc1f485cf024e 0x1d1c3c88a051ebe 0xcf440187f70f3a 0xfcc52b4127869e))) (q (q (w 0x288c1e987e1096e 0x274c4c9887704e6 0x238400389a712c6 0x227412090c5087e) (w 0x2382133c16d0dde 0x115c4fb837f1e1a 0x3b7c0a881550236 0x1bbc294816d04ce)) (q (w 0x9940938c59136a 0x25e44ed89d31326 0x258c16880031396 0xccc00389a7113a) (w 0xb5403e83511182 0x19fc0a689c080fb 0x1fd4557903d11ea 0x276c0a086ef0d86))))) (q (q (q (q (w 0x49e29d83991396 0xd4446080cf0281 0x1aba067c53b024e 0x158c3fc8a111196) (w 0x276c00389a70932 0x49e1cc89db063e 0x2e7c5558a09002d 0x78c46983570d0a)) (q (w 0x7644ed84990732 0x1ff43b88ad31066 0x158c40187f90ff6 0x274c4c989b50932) (w 0x227400389db134e 0xd4446083330602 0xd4446082cb024e 0x1f44e580cf024e))) (q (q (w 0xe00182d512f2 0x14f42888fd705d5 0x2c148a8407d8a82 0x1e543cd8a11019f) (w 0xcf41a783e91fca 0x15042a1807d15da 0x7444e989930a7a 0x1c4d383f71d22)) (q (w 0xee4835813e80fb 0x43d44608fc902da 0x26d437789d31326 0x1f0c1c941278a12) (w 0x3f2422384430fa6 0xd4419e834f0d52 0x13b44708549024e 0xfdc4bc89d31326)))) (q (q (q (w 0x14ec00389a71526 0xb54001896300fa 0x1aca093c89d13b6 0x2fec42487071fca) (w 0x5b41dc86d90c52 0x152487a88c10a52 0x7444c988e10a8e 0x1c4d383f71d22)) (q (w 0x1f44da86ef0a76 0x276c16a800312c6 0x4fe0938979113a 0x3c741e382c10965) (w 0x1e6c42480ce8283 0x5041bf8a2b039e 0x152465e8fe5087e 0x5b478888e10a8e))) (q (q (w 0xcf41a788c10ef6 0x49c09f833306a2 0x14ec03e89b50dde 0xb544bc89d31326) (w 0xfdc74881d11526 0x276c44e8007134e 0x10a03ec9630006 0x1acc35687d309e2)) (q (w 0xccc78280d718ce 0x30b44da86ef078e 0xdfc46082c102d2 0x1f145158a31002e) (w 0x1f8c3ce87911422 0x1f456a87e70fbe 0xfdc16a89791326 0x269c6a48a9305a2)))))) (q (q (q (q (q (w 0xc44e8963000e 0x1454576404393b6 0x33e70888e080fb 0x1c4d38127936a) (w 0xa8c5d5413f93b6 0x5408181750946 0x230406e8bfb0e7a 0x1b0c00389a707ee)) (q (w 0x1b6431486d70d46 0x3b744bc83990dde 0x16a444e86d91eda 0xc09f86ef0732) (w 0x15fa0a0c04312f2 0x1f1400b81750946 0x155c6b78ad50fc6 0x1bbc36181410a76))) (q (q (w 0x269c1fb889d027e 0x10c4ed8003000e 0x152452b400392f2 0x4fe1a88d048087) (w 0x34120a0cb9b11c1 0xf4c7bb842b00e6 0x264c285908f029b 0x284c00389a713a6)) (q (w 0x309a0bac34513b6 0x6442fd81d98b0a 0x39d48848b0f1382 0x276c24c8175019a) (w 0x269c01f89df068a 0x272c44e8003000e 0x1c06789a6819b 0x7d4082417593b6)))) (q (q (q (w 0x4444215806100e6 0x7d61fb87111eee 0x9961fe848f0e9d 0x277a066c1750199) (w 0x2c0c3f941758282 0x5d2133c4b71f96 0x26d4001896314a2 0xfdc7474175819a)) (q (w 0x27042c08007134e 0x18a429d90c50c3a 0x272c24b84450502 0x269c01f86e10a4e) (w 0x5d406689b5000e 0xc40f588688547 0xc629485851dc2 0xa1c14f805f10ed))) (q (q (w 0x112c141405f93b6 0x1b2c38c85470a92 0x3748a18d05151e 0x180c36541eb868a) (w 0xa0e1a291430bd2 0x170439f81a320c9 0x1d7461c84870212 0xd143bc8fc90f9e)) (q (w 0xa0c06b80df03d6 0x21520d1c5470a92 0x1f3c35984871a12 0x1eac19142cb9f92) (w 0x124c1f091d91b02 0x15c4e085fd0596 0x151c2a4828301ae 0x274c0f58175019a))))) (q (q (q (q (w 0xd144708aff1326 0x276c00182a313be 0xb5600389a7113a 0xfcc3598b0309b5) (w 0xbae3f8842b0a32 0x1eac318828f0761 0x124c1f091d923b6 0x2c9a18fc5fd084a)) (q (w 0xbac34b8b29207e 0x20a44e085fd063e 0x1c4c039870d00ae 0x34141e980df01ae) (w 0x23840f58aff05aa 0x276c4d389d31326 0x5d40668007113a 0xc15189df068a))) (q (q (w 0x19e480841759396 0x41486382d58e7a 0xbae00389a7068a 0x2c9a18fc71f0761) (w 0xa3c81c87770d32 0x4444243831f052e 0x2b5434b8a9e8647 0xc8c24981a30596)) (q (w 0x269c0f583f7068a 0x35c4c989d3000e 0x40e41d5435785d6 0xf4c3f3870d0f66) (w 0x180c30281a315aa 0x269c1a289d31326 0xbac06b80df000e 0xc8c246835681bf)))) (q (q (q (w 0xd144e9899301be 0x35c00389a707ee 0x19ec7c740df85d6 0x12341658697096e) (w 0x45c419182e90926 0x35c06f85810bfa 0x264c1fb81eb05d6 0x1c4d3834513a6)) (q (w 0x22744ed817511c2 0xa8c4ef80cd0006 0x5416a82388007 0x37400389a704e6) (w 0x3341638010819b 0x385a066c89d0006 0x270206fcf0313da 0x3ab444e4175855e))) (q (q (w 0x6745eb801a83d7 0x277c1a78af30322 0x17406b8e851c06 0x4142e781c103a2) (w 0xb4448b8b2d13fe 0x150c44e89d31326 0x1c4d383f711c2 0x67600189790586)) (q (w 0x126c2b28fed0835 0x290211cc87704e6 0x23040ce896302d2 0x25e400182c303d6) (w 0x1f143fb82390f4e 0x28143ce87470f22 0xfdc56a87e70fc6 0x23842a1889d1396))))))) (q (q (q (q (q (q (w 0x45da0b4c007134e 0x150c50790f3229a 0xfcc2888a56833b 0x1ffc5008f8f0aca) (w 0x1d7c63f879b160a 0x12244c2819d0e16 0xf4c1578d471382 0x274c4c9896305a2)) (q (w 0x16a44708543113a 0x1c4d3803f13be 0xc2ea89790586 0xc2ea879702d2) (w 0x676003816912f2 0x27020f5ca0b16c5 0x18cc1cc8c6b18ae 0x7ac4b186ed055e))) (q (q (w 0x1cfc39e83f1151e 0x6740388ba313fe 0x274c0b4803f13be 0x238444e89790006) (w 0x2e520b4c007134e 0x9cc08487430f8a 0x3c445ce843d0912 0x14a424f8703166a)) (q (w 0x23040b683f70006 0x277c00389a7152e 0x26d44bc889d03ae 0x137c3f0419d82d2) (w 0xfdc001819d218a 0x1c4d38a971182 0x5a44da81d713be 0x317a0cec89d12f2)))) (q (q (q (w 0x1b6434086290b6e 0x19d429d8399207a 0x281454e87f315aa 0x230406e80150e7a) (w 0x6744b18a730022 0x1c4d389cb07ee 0x5a44da8703113a 0x2df400189790586)) (q (w 0x5a44da80030e06 0xe6c241401192f2 0x272c4608a37072a 0x269c4b18a93152e) (w 0xc381889d000e 0x5a44da81d713be 0x140a0cec01112f2 0x2214434863b0376))) (q (q (w 0x1c0c1cc86c3093e 0x23040b685290006 0x277c0ce89cb019a 0x26d44bc801103ae) (w 0x1cf45a040cd82d2 0xb1c15e887711da 0x25e400189cb019a 0x26d444e8007134e)) (q (w 0x5d2066c01102d2 0x3741a891050332 0x75c4ef80070006 0x1c44bc8169136a) (w 0x46066889d0022 0x5a44da8a730005 0x44460819d12f2 0xfe471c90268023))))) (q (q (q (q (w 0x136c5128ba70e4a 0x2a3c502876d1062 0x1c439f873d0e86 0x138422940cd8332) (w 0x4fe06e813e82d3 0x19943368f2121d5 0x9ac053417591d2 0x146c279815d02be)) (q (w 0x264c7bb81fb1f26 0x532053c54313a6 0x29c1a28ea31f26 0x1c2c3ab87f70e56) (w 0x27ec3f38a0500da 0x288450089ff07a6 0x272c1fb88e10a86 0x1c4d389d31326))) (q (q (w 0x29e44e8011136a 0x398c0cec5110299 0xd044d389d31326 0x22740038011068a) (w 0xfc4ef88e10a86 0x26d400389a7014e 0x29e1ba8d76807f 0x149c0018f5b120d)) (q (w 0x368a0ddc9df007e 0x1bac75985d503c6 0x258c17589cb0c66 0xc46080dd1f02) (w 0x6ec1a2803f113a 0x2e4a11cc53b0022 0x18540d685a70912 0x13d44e085db1562)))) (q (q (q (w 0x6b6323899307ee 0x18cc70d8b1d1ad1 0x6b44e585d503c6 0x32fc4b186b90572) (w 0x1cf43a18a0b0f8a 0x4444e86eb0212 0xc0dd8007134e 0x12b431741ad807e)) (q (w 0x238437581ad04e6 0xfc44e80030472 0x336c65b41ad8a76 0x64417889ca8473) (w 0x44bc8878a331382 0x7ac4b186b900e2 0x2e8c39e873f151e 0xc37589d3035a))) (q (q (w 0x2274470853b007e 0x6ec00389a70022 0x9ae350886883d7 0x27043a686d7036e) (w 0xa641d38fdb06fe 0x23042948b9d10ee 0x1bac3b687b103d6 0x1c45d187430e8a)) (q (w 0x2274001853b035a 0x440dd8345007e 0x17545708962835b 0xfdc50589cb197e) (w 0x4244fe873d07e2 0x1c00189a711c2 0x6de0d68011113a 0x272c06690351381)))))) (q (q (q (q (q (w 0x41d44fe83f107ee 0x274c0db88e11746 0x1c0088003134e 0x460d681bb113a) (w 0x1c4d3813f1181 0x33644e81ad0376 0x5ac79390c51e21 0x12b416286eb019a)) (q (w 0x4402e827300e2 0xe001889d007e 0x465ea8b7f1681 0x1e741aa908d12c5) (w 0x272c401855b1216 0x23842a18e110ad6 0x277c4bc80030dc6 0xfe24c8007134e))) (q (q (w 0x43e42fb85331381 0x1e445028355144a 0x272c40187f70ab6 0x1b8c0c78c2d0ad6) (w 0x269c4ef8979007e 0xfe4ed8499000e 0x1322066c8ef021d 0x39420d6c2290a02)) (q (w 0x1f8c5d488190922 0x2b547bb83f7100a 0x272c0dbc9a71326 0x423c4e088c10a42) (w 0x25e400180c50c12 0x3163238007134e 0x2b520ddc56705cd 0x2e3c3cd8b05031e)))) (q (q (q (w 0x14844e581bb12c6 0x277c01f86f1018a 0x56201fc979000e 0x18ac57a41bb8552) (w 0x7ae32d8659080e 0xa8e1da8c110161 0x276c154cc2d1395 0x1aba15ec007134e)) (q (w 0x1fdc5088a051c6e 0x62216acc590ff2 0x16842e181e523ae 0x27042e885850b8e) (w 0x19c425a8c410ed6 0x284450283f109ae 0x385c3fc87f71752 0x145446085090932))) (q (q (w 0x6fa0c4c9db05aa 0x77c109821b0ba2 0xb045cf815906d2 0xf240dd83c4837f) (w 0x43c0df88770312 0xb5428a88c102ca 0xc00389a713b6 0x24c0c488768377)) (q (w 0x56415a81550bfe 0x32340dd839b0162 0x23040b28509021e 0x276c48582d50a2a) (w 0x6260018007134e 0x161472b82070b41 0x31043b589c10ba2 0x284450284d70ce2))))) (q (q (q (q (w 0x21dc70b87f90fee 0x5940c4802d0102 0xb5428485151182 0x269c4ed8003057a) (w 0xfc4bc818f000e 0xabc20a821c8313 0x1bb416185d50c66 0xf2412a80b08377)) (q (w 0x21dc0b782412392 0x1fdc2b284890936 0x6ec4e58ad5140a 0x2cda0b7c6ed0586) (w 0x272c33885d50c66 0x28445028ad509ae 0x126c2b287f90fee 0x1bb40b7808110ee))) (q (q (w 0xb0c35380030a2a 0x1c4d388e10a86 0x3f616180fc82df 0x5be001816f1182) (w 0x6220ddc0550229 0x5be01f897902de 0xa7459d817d1485 0x2b520bec49900de)) (q (w 0x6264d383f71786 0xb5428a84af1181 0x269c4ed88e10a86 0x45720dfc003000e) (w 0x33ac38687c9032e 0x12fc26683df065e 0x1d403d87d7018e 0x27042c2817d10ee)))) (q (q (q (w 0x276c001899311ea 0x17400389a70a86 0x41fc62687d680eb 0x1d44b189910732) (w 0x194c0c487cf1396 0x142428881bf00ba 0x23842a18aeb05aa 0xc4e989930932)) (q (w 0x276c0b7803f12f2 0xf5203ac007134e 0x1fdc70b8877058e 0x2b545568a0512c6) (w 0x150c03dc00307ee 0x5f63768007134e 0xe542ff8aa91181 0xc376817d1396))) (q (q (w 0x1c4d388e10a86 0x1c03d89a68313 0x5bc0c4807480f7 0x207a01fc979007e) (w 0x1d624c856310c6 0x384c13f84350245 0x24c08783290176 0x59404082c1173e)) (q (w 0x2d6414585e48247 0x23842a1871b16b6 0xc2c34f816082df 0x1e743ab90f906fe) (w 0x30b42b483f91006 0x274c84788e11752 0x12644ef8d9712c6 0x14244ed849902de)))))))) (q (q (q (q (q (q (q (w 0x269c19f85fb1476 0x23041a6833b08ca 0x365c4b182d11d0a 0xfc1998a4d1a3a) (w 0x5864bc89df000e 0x314470817d1395 0x25e44ef81610a42 0x1d5c050815c818b)) (q (w 0x30647bb880314ee 0x55408d812310ee 0x1424285851102a2 0x5942af89d31326) (w 0x46e470854313b6 0x17442c28ff10615 0x2f3c7f289c1071a 0x19c41f883f30d56))) (q (q (w 0x21e426b84db1396 0x1e745088a0515aa 0x316440187f90fee 0x264c4b182d10236) (w 0xd3c19e833312f2 0xfc06283511182 0x276c47085430006 0xaa208dc007134e)) (q (w 0x23842a1811b0d92 0x269c4ed89790006 0x70c0bf411b800e 0x1bc14e82050406) (w 0x1b6c12d81008247 0x576232863f14ee 0x1a8409680e90db5 0x274c4c9815d10d2)))) (q (q (q (w 0xfcc7f284d881d3 0x20cc43c84db0386 0x1fdc3fe8a051ae6 0x37fc091412d98b2) (w 0x1fdc3ce8771140a 0x35ca091cc191006 0x11944168a770386 0xa1c282855d0cb6)) (q (w 0xa8c04983c101d2 0x1aa460e815102aa 0x264c284850b0a22 0x9044d3855f13a6) (w 0x21dc096833302ca 0x238438d89cb0246 0x25e400189d31326 0xd44460834f067a))) (q (q (w 0x1c4d3803f018a 0x63c4ed811b0932 0x179413787308127 0x194c7198a431006) (w 0x269c03788e11832 0x21da074c9db0932 0x244414380e90e52 0x46c0c7809312c6)) (q (w 0xcf4199800713b6 0xd444608165069e 0xc4bc803f018a 0x135c67c80e28127) (w 0x2c147e08dff16a2 0x1e543cd8a8f1016 0xf1c4e0837f060a 0x1ec4e58395055e))))) (q (q (q (q (w 0xedc4b182d1211e 0x59404986ed01fa 0x269c06283511182 0x25e400180ff000e) (w 0x238201fc03f0666 0x126c719407b9b96 0x296c5ea409380de 0x41dc82740c59c2e)) (q (w 0x1de43d58a8f174a 0x150429e82d1217e 0x1264208802481c7 0x14340a140258a2a) (w 0x1d6c1798cdf0256 0x1ddc0708d2b0046 0xe141c082970e26 0xec46ff8b510e96))) (q (q (w 0x1d44502915f0756 0x1fe43fb87b30f22 0xd0c24c856b1006 0x4d457d402385a2) (w 0x1dcc48788250326 0x20cc3ff8faf2282 0x10ec18f8a0b15ca 0x1ea43d687af0f62)) (q (w 0x126468186570536 0x24ea074c2d10686 0x3ca45e2862906fe 0x6ac37d40fd8746) (w 0x4404109868511de 0x78c320830f062a 0x406452189cb050e 0x126434d86db0c52)))) (q (q (q (w 0x1c144518f748237 0x150c1d1811b13be 0x2043fb8a9d140a 0x1ff441980fd10ee) (w 0x126473588030f66 0x23845fc896313b6 0xfc00389a70686 0x178208dc0030abe)) (q (w 0x87401b81e307da 0x2040d5808f0426 0x150c56a4037856e 0x33ea047ca05134e) (w 0x93c4ca805b06aa 0x84c34282e304a6 0xadc01b88ef0626 0x21dc040811b0302))) (q (q (w 0x200c3d9834301fa 0x277c0f187fd1066 0x272c02b89c10822 0x126473587f7011e) (w 0xc4708bf912c6 0x157c00389a7007e 0xa1c521403793b6 0x6ac2e582130c52)) (q (w 0x23bc27084531232 0xc5434282e105c6 0x272c0f18543061e 0x39ac3fb8003011e) (w 0x2fe44b189db0932 0x1c4d3803f11c2 0x944109405b806e 0x21dc2428081017e)))))) (q (q (q (q (q (w 0x2f141aa842f050e 0xdfc0c0813d14be 0x10444ef803700b6 0x272c0f180571382) (w 0x200c3fb87b3011e 0xd0c4ed84991cd6 0x23845fc89630a86 0xc00389a7007e)) (q (w 0x14545a38a58806f 0x1b4c31c835480b7 0x46e36f869b0c92 0x191c7ad81b71381) (w 0x18e46b884448247 0x1b7c09183550b06 0x272c1fb805b13be 0x150c00180370f7a))) (q (q (w 0xfc4708bf912c6 0x398a01bc007134e 0x48e2a183430a2a 0x125c2c38b010175) (w 0xd5421e863b1eb6 0x1a6c44590f9170e 0x2c52095cdef0dbe 0x46c1bf813d0a12)) (q (w 0x276c09189df0256 0x2fe44b1803714ba 0xfc1a188e10a86 0x258a01bc007134e) (w 0x269c4ed812380f6 0x3922096c03f000e 0xfc2af80fd19ae 0x33207ec69b13b6)))) (q (q (q (w 0x3360b1808104ea 0x894117868502d1 0x4f4390830f062a 0x21dc72480fd0bf6) (w 0x23c4e581e3019a 0x1fdc3fe87b31066 0x1a6c4708e6b1006 0x157c4d3803f0a6a)) (q (w 0x276c24c80371182 0x3f6003812d0006 0x379443b85090199 0x272c02b89c114fe) (w 0x1fdc3fe8833011e 0x277c1a288e11cd6 0xfc001812d01fa 0x23042af8007134e))) (q (q (w 0x15e4ed8499006e 0x269c29a908f0d81 0x15c01b88c1000e 0x3ef4389408f807e) (w 0x174c57b904f1bfe 0x1e440fb8a051a4a 0xa6c41c882d0f3a 0x373c8a540cd85a2)) (q (w 0x423c52e40fd85a2 0x15c04789df068a 0x1c4d3803f13b6 0x35dc199806a80af) (w 0x50401f406b8a6a 0x15c168806b13be 0xfc4b180371182 0x23e29a80a680d7))))) (q (q (q (q (w 0x272c1fb849b1751 0x23842a180570f7a 0x1c4d3800300d6 0x23bc2958ba8814f) (w 0x58c04082c5021e 0xfdc2a180a710ee 0x269c3de89cb11c2 0x23040358057000e)) (q (w 0x324a053c003006e 0xbb471c9039032e 0x1ecc3c88a050756 0x43e1a288030fee) (w 0x28145478ffd1925 0x1c5c3d487ab0f9e 0xd040878dd721da 0x2087c3450a86))) (q (q (w 0x1f3c5028ae513c6 0x375c38b87a90f5a 0x61a285430682 0xa2414883f314ed) (w 0x1ecc50283b109aa 0x144400088030fee 0x19cc33c82d3163e 0x23842a18341021e)) (q (w 0x23c4ef8345014e 0x269c01f89d31326 0x15c01b88c1000e 0xd52000c06b0602) (w 0x60409e8d710b06 0x1b4a01bc11b0256 0x213a01fc6af0d2a 0x1741ef803f18de)))) (q (q (q (w 0x286443b8f790996 0x14746b78479212e 0x14ec5248f230a12 0x277c1a880030dde) (w 0x25e400089b503ae 0x431422884ce80af 0x25e40b9857f0af2 0x1ae0018001136a)) (q (w 0x1d5c5e486030111 0xf7c01f885510a2 0xdfc05882350996 0x425c78e8a1910ee) (w 0x155c492848908f2 0x142428e8d6f0a4a 0x264c377805700d6 0xd444ed817313a6))) (q (q (w 0x26d44bc81d713be 0x2304001800111c2 0x15e3c089b4807f 0xfa035c2b50161) (w 0xfe001800100ae 0x15e2a3812109f1 0xc01f87030779 0xfe4bc8001136a)) (q (w 0x37a479090970965 0xfa044c5270afe 0x4312047c9630182 0x29e2bc857f08a2) (w 0x201c8208be700bd 0x1ea405386e113be 0x238465f83871416 0xfc4b185290fd2))))))) (q (q (q (q (q (q (w 0x44da808f02ce 0x22c01f405f8006 0x1bac053403f92c6 0x23040b385290fd2) (w 0x44da8003007e 0x3d9202fc05f007f 0x276c3d7883306f2 0x26d402f861312f2)) (q (w 0x2422047c0030002 0x191424b837703c6 0x2f141bf86e1154a 0xd0c4ed8527011e) (w 0xc30989791182 0x23e00089b500be 0x23bc1f681b308c1 0x306001805f022a))) (q (q (w 0x277c0608be51381 0x4640b88877011e 0x25e4460834313b6 0x26d402f80030c26) (w 0x6b42cf408f8002 0x39c17180d30183 0x17c0478919097e 0x39c48c408f8006)) (q (w 0x23c0b381130232 0xc02f8001136a 0x43e08a8002811f 0xc343a6826b0dad) (w 0x1ae415c81ab0426 0x23bc61486eb218a 0x26d402f808f021e 0x302047c0030002)))) (q (q (q (w 0xb8c069811302ce 0x23c48c84bf01ce 0xc02f8001136a 0x23e25489f480bf) (w 0x15f436c84791add 0x30637781731492 0x1fa2047c525011d 0x29e4608529014e)) (q (w 0xf7c3cc87c518ed 0x28641bf84cb1456 0x431425984790182 0x2b044e08ee1124a) (w 0x21dc037829d093a 0xd44377817300be 0x26d400181d713be 0x128a060c9db0002))) (q (q (w 0x23c49290c51ec2 0x304053408f82e6 0x1bbc0018173011e 0x23e4b18001136a) (w 0x23c4bc808b12c5 0x22c3c088c08117 0x22e00089b50006 0x5cc8e590c50985)) (q (w 0xfc045408f8dd6 0x215c54486ae807f 0x11347b289df1ef6 0x28405181970bf6) (w 0xcd456f80b9013e 0x264c037849d016e 0xa6c00180ff13a6 0x2b943d58a11151e))))) (q (q (q (q (w 0x1ebc419872f0f5a 0x17c00089b51a06 0x33cc044408b8686 0x286c25140898dc2) (w 0x28677090c4813f 0x22344e0809f0aee 0x21dc0b8808913be 0x276c46088e10116)) (q (w 0x26d4001864312f2 0x27e02f803f0002 0x71403180a50089 0x3dec3e7870d07f2) (w 0x36407086030d2e 0x23fc4f886af08ca 0x277c04f85091ade 0x22c43b81710112))) (q (q (w 0x340c3d587b11422 0x264c460834311c2 0x276c02f89a713a6 0x26d4001864312f2) (w 0x116003803f0002 0x23ac50e82510d05 0x6401883db042e 0x2ee482084c917ce)) (q (w 0x2244ef888d1382 0x4cc0b385290fd2 0xc3218979008a 0xfc02f8001136a) (w 0x23c001401993b6 0xc600089b50032 0x1167ed88470ed1 0x15d4253843d0991)))) (q (q (q (w 0x1bac02289c10142 0xa6403788c10686 0x2314018897900be 0x11600c8001136a) (w 0x90c3058c050641 0x10741018495038e 0x28445698ae50d62 0x1eb40cc819707be)) (q (w 0x1a5479f82490f56 0xa141d38dab0cfa 0xdfc3698b21046a 0x12843a686390d72) (w 0x35bc47084650aae 0x1bac32389d31326 0xfdc1a1803f0032 0x17c14c806f134e))) (q (q (w 0x1424460803112f2 0x272c022852713be 0x18e0038001136a 0x1bac8be90c50305) (w 0x22e43b808982e2 0x44da800300c6 0x442c6d540638032 0x3acc1bf88b10b9a)) (q (w 0x17c2ab84a10e9a 0x6403183430dd6 0xc44bc8001136a 0x35bc02240319182) (w 0x22c00089b50062 0x6400089b50006 0x108479883a68063 0x272c36b83f706fe)))))) (q (q (q (q (q (w 0x12244348e1b0d42 0x127c375857b0a5a 0x11486c90c4808b 0x17c4d3806f0532) (w 0x1c20989df068a 0xfc3758a7312f2 0x26d401881670032 0x21da01fc0030002)) (q (w 0x1bac001803f2136 0x14a400089b50032 0x600089b50062 0xe4ef81d712f1) (w 0x8742d082b50c49 0x2d7433786928033 0xfe7ae80008063 0x2282022cbf911bd))) (q (q (w 0x9dc683405f9b96 0x47744d480638932 0x22e00389a503f2 0x273443988a90049) (w 0x23e24c8021138a 0x3f9408b8a9d18a5 0x1a644b785410fee 0x379403a856d0cde)) (q (w 0x14540058b0f0e22 0x12646e3897b06a2 0x16044e8409f87ee 0x12644eb89c301c6) (w 0x17c401240a187ee 0x282012c4990016 0x944eb8023022e 0x4047809f17f2)))) (q (q (q (w 0x14f42a080e88047 0x8c14d8a5d0bde 0x84047809f0686 0xfc04589530002) (w 0x371c02289768047 0x2a011c0010046 0xfdc24c8d070062 0x403432c40258a2a)) (q (w 0x1814301823d1066 0x2c58787fd0d32 0x371c4a884110ada 0x145403a853d0a82) (w 0x25744b283030932 0x22c011895f12c2 0xfc000802112a6 0x3f9480689268047))) (q (q (w 0x181454e88331ca6 0x1ff433786970d32 0x2c5878a130fee 0x12641a885150ada) (w 0x26944be899f1352 0xc60008021000e 0x22544e680dd00c5 0x2a4440a40458042)) (q (w 0xc044cb89c30b02 0x3bf40124063806a 0x1264180803500c6 0x22e0388b6e80c7) (w 0x1a047f486291d1d 0x22c031408fa0e6 0x18e24c83f701ba 0x28cc4bd89670049))))) (q (q (q (q (w 0x16c2012c30100c6 0x403454e88331e8a 0x1fdc3fe85411fca 0x19bc34c86050c06) (w 0x1c44587856d00ea 0x227c1a885150016 0x1141fb8025079a 0x1a4c68340258932)) (q (w 0x4582022c51515ae 0x122c728881b160a 0x26fc2c080450922 0x272448d898f006a) (w 0x1c3a022c5150042 0x18e06e80710eb2 0x272463283010089 0x25da022c89b0042))) (q (q (w 0x1c03180451466 0x226c00080211392 0x8c000802513ba 0x1772011c03f0062) (w 0x26e440186911eb2 0xd4428a84110ada 0x126401089cd10e6 0xfc01890db004b)) (q (w 0x20cc0f540458002 0x1ff4301823d15a6 0x17c434c85410ff6 0x1c4402d856d161e) (w 0x11428a8de50016 0x3fc1e6809f0686 0x8c01283f70932 0x2e000803f0062)))) (q (q (q (w 0x31944bb911b00b5 0x371c00589c913ba 0x401080070062 0x150c450400b807e) (w 0x371c02f88ac8047 0x1d8414d81d4804b 0x20cc3e781eb1e8a 0x1fec3fe900715a6)) (q (w 0x99456c856b0fee 0x14441fb84990e22 0x29f4012802300ea 0x22bc45d8dc7115a) (w 0x22cc45f88b91186 0x401080070016 0x53c3dd400b807e 0x299c63e81030972))) (q (q (w 0x70439e87bf1846 0x18a41338c5f17f6 0x40f436c86810d2a 0xfdc06e86e90732) (w 0x25b2011c53b06a2 0x26bc4c080231466 0x25644d98021135a 0x266c45a9187152e)) (q (w 0x2c000800717b6 0xfdc2c0808e8047 0x8c09f40258732 0x2f6c4cd88b5230e) (w 0x2e0058001000e 0x2011cdc712dd 0x38640004031a24e 0x2005c00b007f))))))))) (q (q (q (q (q (q (q (w 0x7e44474045a312 0x17e5a988da80b7 0x178c34640638932 0x22e3d388e280eb) (w 0x23e0108f5d1399 0x188a04fc2ab0035 0x28d424b864f1566 0x1c29a86dd03fa)) (q (w 0x23a050c0010016 0x1c3ec808fa1b6 0x28600080a1230e 0x28e29a86dd1c41) (w 0x2a052c3f70ee9 0x2732051c0010146 0x1c3ec8021014a 0xc405080a30002))) (q (q (w 0xc48c380008063 0x2f6c051808e8063 0x1c00087d90062 0x14d45b08e208063) (w 0xc4000800b13ba 0xbbc5dc85e28063 0xc2047c0210d22 0xa845214031808a)) (q (w 0x1e0c2a2862b1e06 0xefc3858a5701ca 0x4a464385110a16 0x23542c08b190846) (w 0x4cc1688035133a 0xc44d0897d0016 0x4010899f12d6 0xf0a022c0070932)))) (q (q (q (w 0x321462f81590412 0xe6481e86d90d02 0x3fa434a89c68143 0x18a4315862d1422) (w 0x14ec70b8b590ff2 0x9e4288850b0142 0x1a344ce886b0bfa 0x1ba401a83990ae2)) (q (w 0x2c24c804512ae 0x844cf89a112fa 0x4003896b0062 0x1792022c0071336) (w 0x26f432d826314d6 0x1ff44058a111066 0x15ac5ac8f770ff2 0x236c2fe85430932))) (q (q (w 0x26b44b880351372 0xe6c0ac40a38042 0x14ec42e8079082e 0x150c1fb91cd1a5e) (w 0x2c05188cf0932 0x1142a180310002 0xc402280a3185a 0xf8452b40798002)) (q (w 0x10a052c5490a8e 0x35240528b650926 0x14ec2a380a112b2 0x17f42c089af1302) (w 0x32a021c3f711ae 0x380c80684b901ae 0x245c08386070b1e 0x1e743a387911016))))) (q (q (q (q (w 0x7443f387df05a2 0x3dcc26d8e8f12b2 0x16041fb8043004a 0xd434689ab11ae) (w 0x26044d7896d0dd2 0x2c02280a300f2 0x2352021c0010062 0x14fc1c14045800e)) (q (w 0x267c4d0897d008a 0x1c50980010042 0x1160218031068a 0x1141a0838311a9) (w 0x25f44d0899f1426 0xc41a280010042 0x2022c0070086 0x1e602285430262))) (q (q (w 0x2862378a2d13d1 0x284c05088d103e9 0xc41a283a30932 0x10c02280790a86) (w 0x26244e2814c80f3 0x284c02280010042 0x10c1a280790682 0x11403c8c2d0062)) (q (w 0x16240d188d6808b 0x26044d780071336 0x1e602280310086 0x28e51c8a710bad) (w 0xb2c052c0d70505 0x28c13383450a96 0x266c03c89ab0bfa 0x26b44c089af000e)))) (q (q (q (w 0x10c1a280010042 0x11400581330062 0x235c052832280f3 0x109421384930c06) (w 0xc4021834500f2 0x266c1fb89af1302 0x8402289ad000e 0x28e43dd40798002)) (q (w 0x1cc3e288190856 0x34144fe87e301ae 0x2604018834509b6 0x844d683f7135e) (w 0x1c4cd83d30002 0x28e022804300f2 0x2f443258fe717a5 0x20641d88e0d1882))) (q (q (w 0x1f8c3d987911422 0x12dc4f187e70fbe 0x2961e983450d2e 0x235c68280d70645) (w 0x29405184930c06 0xfdc4d78981068a 0x401089ad00f2 0x1c4cd80310086)) (q (w 0x1cc8b44043808a 0x27ec6438f771752 0x944df404585a2 0x258401089c9006a) (w 0x273c4c78711008a 0x25dc88d80211392 0x1c88d89a4804b 0x1140ce8330808b)))))) (q (q (q (q (q (w 0x319401283450e22 0x27244e7898f0062 0x1c4d280010042 0x2012c0431366) (w 0x2fbc4b540439b8e 0x10e00380310086 0x116000802100c5 0x1ff44f488d11319)) (q (w 0x2cc43e28747106e 0x12645a98b490f92 0x10c018804507ee 0x352c4364043804a) (w 0x1c41fb86e90ae2 0x844d68a9312b2 0x1145f7896c808b 0x2c00380431336))) (q (q (w 0x10e01280010062 0x116288849115ad 0x18e4e487a711bd 0x1c4d280010042) (w 0x9601280431366 0x4021cdc7119d 0xa5c48e883080e7 0x457c12f826d0722)) (q (w 0x1e4454e83ab0762 0x45b43e487bf0f66 0x1e8c3bc834507ee 0x3f3c3ad87b50ee6) (w 0x150c2a0853d1426 0x1e61e68499068a 0xfdc85a8fed1bc9 0x28403c83450b02)))) (q (q (q (w 0x1cc1d180010262 0x1c02d8bdb0a86 0x207a039c031004a 0x133c2658509096a) (w 0x8c2c090b507be 0x8e43983f7022e 0x1fe408b858b1371 0xd1401081311cd6)) (q (w 0x40118499185a 0x945ed803100b6 0x2162011c073000e 0x2b7444385710126) (w 0x2b244448021112a 0x46da039c8890dd2 0x284c3d68fcf15a6 0xd141fb84991a06))) (q (q (w 0x1cc0054079911a 0x1c0128bdb00b6 0x2192039c0010046 0x2b744a887d10126) (w 0x1cc6e380430a86 0x2f6c02d800b10e6 0x40118007004a 0x842a188da8087)) (q (w 0x41341c0894480e7 0x1f444ae80cd01fa 0x1cc0628aeb10e2 0x1264540800d08ca) (w 0x8444a89b917ce 0x1ce4468345079a 0xd141e6807914b9 0x16c1d180a100e6))))) (q (q (q (q (w 0x8c02180010062 0x2c012800717b6 0x142404784c88047 0x9d427f8ba88087) (w 0x3c5c264891905de 0x2e6c19889610a12 0x8ec1a288df0a86 0x3194005889b0062)) (q (w 0x8c00080211392 0x1c0128bdb00b6 0x150c02183308017 0x2c041896111be) (w 0x16c01089c918ca 0x2f6c018823b068a 0x4011889b000e 0x25c2003c03f004a))) (q (q (w 0x1eb2005c021180e 0x89403240238052 0xa0431c851e804b 0x2332018cdef1d86) (w 0x344c000403f8f4e 0x12ac0064001800e 0x8400589ac800f 0x18e459081808017)) (q (w 0x448c0e740438e9a 0x1ce40c8e5080cb 0x20147bb87e30a26 0x1e61fb84db03f6) (w 0x20e1fd80610841 0x2dea047c1db061d 0x14c428f4093894e 0x1fd402181ec8143)))) (q (q (q (w 0x1bac8d385cd0942 0x28e2888ed08087 0x12842ab88b11d65 0x328a052c6eb0f6e) (w 0x32053ce1d2076 0x1bac4a7917d0aa2 0x2e60b884ad016f 0x6c42ed88271de5)) (q (w 0x24fc05a40c18002 0x2d6000810d0976 0x31600086b70d1d 0x29ec050810d1589) (w 0x40c580c50976 0x41b98ec48143 0xfc422989ca818b 0x2bbc5d48c2d0382))) (q (q (w 0xb3c24c88e10a86 0x32e000837105ba 0x258c0658ca31369 0xbfc413811713b6) (w 0x30432e8a6105f6 0x2102060c0010362 0x453c47040cb8002 0x24c47ad89630a12)) (q (w 0x20ea066c0011b3e 0xc7c5ad8347066e 0x276c498812281a7 0x3d7400081f9019a) (w 0x1f946ab89ca819b 0x12d44b188e1070e 0x1bcc0538ca30f0a 0x30406688010a4e))))))) (q (q (q (q (q (q (w 0x25e2053c00103f2 0x62c05080a7224e 0x1a92050c0010056 0x208447d80bb0002) (w 0x16145428a630c6e 0x12fc49e40a78002 0x40d42ed86f515b6 0x6a060c0011bee)) (q (w 0x20aa066c1e517da 0x3cac00c89bb17da 0x76437a85e708b6 0x40d885850ba2) (w 0x20f435a8ea881af 0x3aa06cc00105be 0x38ec4ee40dd8002 0x28444f84bb1ce2))) (q (q (w 0x3864ef8117230e 0x2272071c00f10cd 0x276a072c0a1022e 0x39e00081170f4a) (w 0x360443b805d013d 0x165c05d8fc303ba 0x31422a8e6707be 0x45c29a84fd06ba)) (q (w 0x27e00081b1107a 0x1ea4082813b1635 0x1e6c50587450ffe 0x2384074c38711f2) (w 0x3744b182f7059e 0x1a6c04f88c10362 0x45c4bc80e70932 0x20cc307409f8002)))) (q (q (q (w 0xa3c289850d0e86 0x454c08282d7052e 0x12641c380e91706 0x38404f80e481d7) (w 0x394c0418d4c813f 0x144c2868a9d15a6 0x19dc06d87a90f5a 0x3a407589e11626)) (q (w 0x23044708499070e 0x272c04f833306e6 0x258c4e989530b12 0x25e407280e701ba) (w 0x20e00080e1022e 0x36405d8c031329 0x76437a8acd16ee 0x12ec04185850ba2))) (q (q (w 0x408b81b101c2 0x20c56782fe8107 0x20e00081b101c2 0x45c04181851369) (w 0x39e4017408381c2 0x384050889d005f 0x43d280e0813f 0x396000892c81b3)) (q (w 0xa6c03881cb1b65 0x3ae1998ba081cf 0x3ac000907905fd 0x25e406c89db0536) (w 0xbc04f808300e2 0x43d2402f81c2 0x20c526852e8107 0xbe01783a301c2))))) (q (q (q (q (w 0x1f6c0ba835f1105 0x430885db0dbe 0x20c06789da8107 0x272c07b8122813f) (w 0x269c04189db013e 0x44bc89df005e 0x352403283ce8107 0x258c82189cb07ee)) (q (w 0x23044ed90c504b6 0x3d6c30e8187031a 0x149c55286e10bb2 0x264c4e98083136a) (w 0xbc4d380a1113a 0x20e000897913be 0x61c54991331395 0x401b87db12c6))) (q (q (w 0x1c424c909c813f 0x36611189da819f 0x269c050889d013e 0x27e04189df005e) (w 0xa1c4e580230761 0x18f44a686690b9a 0x1a7426688fb0942 0x42842de83330cfe)) (q (w 0x162430886f71ea6 0x269c050889d1326 0x149c0418979005e 0x44ef809f136a) (w 0x1eb401489ca8047 0x61c8628d032086 0xa6c552861d0666 0x26d4293802313b6)))) (q (q (q (w 0x16244bc8083013e 0x269c050889d1326 0x8e00089df005e 0x456781b105fd) (w 0x456787da8107 0x75c4da808301b2 0x22744ef89a70046 0x45c011c02f0142)) (q (w 0xbc04587d88107 0x27348c380a1113e 0x20e04180230042 0x221c73c8b571135) (w 0x2845ed8fbb0bea 0x8c04e802f0fb2 0x292a045c0010106 0x286549809f8bba))) (q (q (w 0x258424c8baf1ded 0x39e4050809f0bea 0x1f64041808b07ee 0x27e0008023005e) (w 0x17d44ac8a930c9d 0x20c04e809f0dba 0x4011802f0fb2 0x126402f864e813f)) (q (w 0x27c4d689c90dba 0x20c04e808b1cf2 0xbc01180210fb2 0x20ac27d8f2c8047) (w 0x29ec0868987001a 0x3af400081b1016a 0x55c51e837a805f 0x84a02fc0010bb6)))))) (q (q (q (q (q (w 0x92c415802d0376 0x132c16e837b07da 0x298417d8781130e 0x6c401186a705fe) (w 0xb3c20540838002 0x76460585a28117 0x6c401186a70ba2 0x1ec4ed409d8002)) (q (w 0x200416e805f12f2 0xbec41382ff03f2 0x1a9c0d8802f0106 0xbe000802b0046) (w 0x17e32d828b09b1 0x20e0e78c430611 0x4345ec8bf509c9 0x27e02d84bb1d7a))) (q (q (w 0x358438b9137075d 0x3a8c3d487f71f26 0x254c40084710a86 0x2861c384d10602) (w 0x252c4ed84591181 0x3b6443b8089212e 0x4892802b12f2 0x137475f8f328113)) (q (w 0x2cbc1f885e50ef6 0x10c31f89db0b96 0x72c0e189cb0b0a 0x19cc33c82d70382) (w 0x284441988f9170a 0x1eac3d78a0b140a 0xc044a980890f52 0x1194862838709a2)))) (q (q (q (w 0x284770912510d2 0x8c4e9802b12f2 0x6e45cc40438002 0x10c47040898002) (w 0xd92017c02f013e 0x4142021c0010dde 0xe3457485490a8e 0x73c20c8c7509b6)) (q (w 0x27e502830112a6 0x180c28b8d3700bd 0xc140e1902480bf 0xe343be40b58612) (w 0x10ac3bc80b50716 0x15a05ac30112a6 0x2d202bc4b70a1e 0x250c04f83f300be))) (q (q (w 0xa4c3028db880bf 0x1dcc05a8825043e 0x15c02f8493091a 0x17e508830112a6) (w 0x1c52017c02f1139 0x27e06a842b01b6 0x2eea05ac001147d 0x30dc0638995080a)) (q (w 0x184139800505ca 0x4240828cd900ba 0x12ec017830112a6 0x23041ae8883014e) (w 0x3ffa070c0010362 0x278417c91d303a2 0x43b41808953170a 0x282c3d8880311c2))))) (q (q (q (q (w 0x3ae39e87450e8e 0x272c4e98b3301c2 0x176c0098bd9014e 0x38600080230362) (w 0x7044708fd31709 0x30da07ec0230696 0x402e8273058a 0x38407e8109020f)) (q (w 0x182a07ec02f13b6 0xeac8768381070a 0x28443d888030d66 0x1cfc3a287471616) (w 0x38428a834b01fa 0x3864ed80230b12 0x25e4161802506b5 0x4c0538bd901c2))) (q (q (w 0x6c418089db0bb6 0x2c6a012c001136a 0xd2441987ff1256 0x23e478787990f36) (w 0x38624c830112a6 0x18400282d911c2 0x254c084810519b2 0x940178b330602)) (q (w 0x44e58023136a 0x274c4e58b3301d6 0x2d12075c023136a 0x23ec1dd86250742) (w 0x76462e85e708b6 0x8c35385850ba2 0x2bb207ec0010362 0x272c07585150696)))) (q (q (w 0x1a9c1d1870501fa 0x9401186470602 0xb3c86940eb936a 0x9cc16082fb0426) (w 0x1e743a3810900ba 0x2d44608d071006 0x9424c80eb12f2 0x6c40178023136a)) (q (w 0x180441e40258002 0x34b477289951c9a 0x29c46486eb0caa 0x6c44ed85db0026) (w 0x269c012810d0976 0xa78002 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,136354542354496),(2,19949194611137382822494212),(3,1085487370991157393),(4,887262459080605704),(5,136896043548736),(6,14631420108),(7,1121514516997365801),(8,292766963879583761),(9,1085495068914720932),(10,1261144244769464340),(11,12102181084233474818073),(12,41875550220003123967808216567165026344),(13,8560081975006121230376),(15,3992298951315569400473496666271710353914265616),(16,2040039),(17,1876092),(18,9150616508034336612392),(20,1042376646607885932362908114969),(21,12953264180),(22,84121834545192),(23,136354810224664),(24,1153060609539842270),(26,136904567169064),(27,139104865886391),(29,3468280650071824998407),(30,1031430429486719028),(31,55009925258641807851724825),(32,9445858997602965242055),(33,15101075601),(34,563003284903215112),(35,7674638256168252833927),(39,139104865886423),(41,15436669071),(43,15385147557460805148701),(45,14362001432),(47,2556511639072721461943427122119258920105945607678049116189),(49,72544035183608147294363673),(50,124831036608031949542965303),(52,1121519462786007127),(53,106115691323432),(57,8620301411254326358110550232760386),(58,9445854494003337920553),(59,79723788034088),(60,2271884921786035912824605836042269),(61,9150094020649983418423),(62,74958013011088825471434781),(63,84121834528808),(64,84122371432488),(65,1022632172982434875678038409271),(66,76171551048213166906933438),(67,684622468900487209),(68,127558718603397),(69,103357583089701),(70,132506252443863),(71,855784546461147176),(72,14832746653),(73,132506252427473),(74,7121190900159715803176),(76,69823804943393746922299432),(77,108313439240333),(78,8855477612803756892200),(79,2150158270771006118225883240243206),(80,4543638598652838465877996955050015),(81,123315045764145496264917058),(82,1085495069049135329),(83,9150616446453028413480),(84,71938096854073946101915783),(85,59485488392382837678799481556271841326),(87,136903627317395),(88,12953575596),(90,12953354397),(91,132506252345504),(92,132506251894929),(93,12483674284),(94,69520577152638178315796614),(96,132506655170600),(97,139104395993303),(98,139105000063133),(101,136904567087257),(102,70126220951320829761740840),(103,4169428084752130580505),(104,1121502422301933622),(105,153825576576382884385822334307607022780445),(107,9298240004069145452584),(108,9150665977802659274777),(110,15369429032),(111,53332622385169),(112,2535581006038756115128399822209055),(113,9187446923244501762089),(114,2072733),(115,4169428067157797052441),(116,279803767727946051936307093529),(119,1121521665970716824),(123,127008962437172),(124,117659959230615),(125,104465886666804),(128,16845750444),(131,74962293178166113653170185),(133,103915527053364),(134,15369691269),(139,16711983144),(142,124824616366435576399953939),(145,9150404777821036273729),(146,106115154288692),(147,1117015860474339415),(151,16845865012),(157,11806335077677747380245),(163,467994533489602041545992814728),(169,106115557081140),(173,8892375573758436868136),(192,12819292332),(194,16980386007),(195,139100905914420),(207,72845455315073572302602373),(208,567611759503734255397161606097245829398557),(210,10773348927599102173188),(211,732948758531360015135107252228),(212,95118829191208),(215,90718635196456),(216,125905154768936),(218,125905692565556),(219,614082941149432597815218651165),(220,125905155432500),(222,1026915284114505769),(228,1153060605512835124),(230,1031448024693031127),(231,1860034479557951543),(236,1062976521021718568),(238,96218475716648),(239,127005338427432),(240,100616522227752),(241,127005875298344),(242,127004801294376),(243,138546787024920),(246,8892371100948827127849),(247,1035923583015108649),(248,1035927981061619753),(249,16980517089),(255,136904230830144),(259,91820295004200),(261,87971198967848),(262,97317853143080),(263,128104984256552),(264,1049422835011190824),(265,792724804889280552),(266,1044931881714614312),(268,1044926384022028328),(270,1044931881580167208),(272,262473514794756239832709087236),(273,9150094020649983221785),(275,76166901937212008021106743),(277,1788082988123365394),(278,13577312604387119865903),(280,279807395833728110513388732462),(281,1085495069049020609),(284,6653251867232541864648547640877081),(285,136905304703040),(287,484580037223544979833145699940831389499438),(290,117655261069376),(291,126034501461787381667758092),(300,12617965620),(304,1288056434617212954),(308,508960088569274407),(312,9261337509272361509036),(313,136349105725449),(318,9445858971761623122092),(322,5192910949640580324625887889039401),(326,1441187619047596049),(330,1441220604597739537),(338,277330607474187983474303238160),(339,132507124637873),(342,1085494515534463016),(343,1085494519158980801),(344,132504104698031),(345,132503634845841),(346,106114751766568),(349,22079152153),(353,132504104607784),(354,132503030603816),(356,9195003956),(358,1711436585126076507),(365,12282388532),(366,12550823988),(367,12013690932),(378,968374536742576180),(379,103366039732276),(380,1585335794821455903),(381,11946721332),(382,124825501864207505133215748),(383,12617809972),(392,1085489568940482612),(397,4612194978515957129245),(398,1117010917370028164),(399,4169450593402942357552),(402,968374534258720808),(403,1035951623783325748),(405,1030000268750843009832117837849),(406,1031430430359216180),(425,14020088508101261893661),(426,139104865722574),(428,106115556941876),(429,132506050896044),(430,102815344336948),(432,15385147569556372815908),(433,106115557072948),(435,136903559790678),(437,97868213100596),(438,132504104468532),(439,103915459944500),(441,139100905775156),(446,1139543209829457972),(455,8412706204990915739805),(459,100613635866654),(464,105565935550637),(466,100065759912069),(468,1080969473349263401),(473,1139543212849553460),(477,131956362371276),(486,548888),(488,881516675298209404273119911940),(489,51682885181447),(491,1711436584387829820),(492,141303955112000),(494,9445854485756463734944),(498,819690320177823768),(499,1153054010859249824),(501,9298194941127789568041),(503,125358017388676),(511,15436832983),(512,10920936392636995239961),(513,8892375605649576943782),(518,8486502191234995634310),(519,69521536631054379802312838),(533,15053020595190753755202),(537,1153043562679910572),(539,2398324453952106733576),(541,4612122911576070422557),(544,4612100385331260874783),(551,136904097587406),(559,139101979811892),(561,120959433736244),(563,13209454080476299665487),(564,1044962122311278799),(565,1765472634030112814),(566,188022327492687),(568,15237447501881062907935),(569,70126183859667699789512744),(571,1153048512227303590),(573,707149264204210309),(574,1126017567943016582),(579,1787965337627672585),(600,9150670555079096615127),(606,896320791733747847),(608,120410953269398),(610,9445804950558608949300),(617,1153060607257886927),(634,309518863544778468921390080008),(638,139102650925213),(641,137455128289455),(657,65804493416521889230372855713733558332),(667,123705595469960),(678,262472003637517751443241058334),(707,15436906723),(709,1878069771674361916),(712,1603336999258103813),(713,122060220317767),(716,869298644212678696),(717,103366375276596),(725,689131017068421252),(726,34155954870277359087591444),(727,1612349146651181143),(730,1135044010329170076),(732,18790686727),(733,1085491219684319404),(744,128108608659496),(746,132506789404712),(749,132506789388328),(751,136904634564649),(753,1080992019110461481),(754,4095636594410358423596),(755,8560320698773867495464),(757,277331515718263861816842534956),(759,1035890043883544624),(764,4611978777144930369544),(768,9445818460806795747517),(771,1603350193599430733),(774,132506789093553),(779,70124560519167615516966952),(783,97864924012605),(784,1153047963545297086),(786,1135039063399170220),(787,72544109497576520995094580),(806,4612172460519565484112),(814,12282265652),(815,1139542662422175796),(816,12819341489),(859,1157564206884790324),(860,1153054010657661100),(861,15237447501880391680031),(862,77380587633869427754631340),(863,1116972981668618280),(866,9298167942076121628828),(871,1085494518890553384),(890,127008962027560),(893,1017928976788996268),(894,136905372770529),(895,623993717859756210052324884622),(896,53801811167832815182774324),(900,1135037413527748797),(904,563003285842878534),(906,1842008532686258180),(918,131956899324119),(921,1769972931565568044),(922,106115154231348),(923,1035875746742345758),(924,58488567378209362966962027421277470764),(925,13208332681418425950249),(928,3449113),(930,3514649),(931,3547417),(934,132506252337342),(937,1153060604707446836),(938,3514655),(939,3547423),(945,11946795060),(950,3481897),(952,3547433),(955,1783483730447679532),(957,1819512527466643500),(958,1842030525603495980),(959,15385147562957692182545),(960,15100780697),(962,120958561230900),(969,2287643989510520619033),(974,3547447),(979,3800466176179530096665),(985,3547457),(988,23689633800),(994,3481929),(995,197367706468360),(997,125906027847732),(999,14610298737421724516418),(1002,3579091739244912386068),(1004,136903559970902),(1006,2924887),(1008,1004350550357254152),(1012,15101100189),(1014,103363018915880),(1015,69952773377026917369617220879855747097),(1017,188023401275474),(1023,3514721),(1026,53332421566493),(1029,3416421),(1036,3481959),(1041,124807187562548),(1045,9798992004),(1049,3481969),(1050,9445746381771072839720),(1053,2150175606465101724096830399414301),(1054,103365100068916),(1057,58032239807678381459578905),(1058,127008895590557),(1061,16712081448),(1062,876646),(1071,136904633532480),(1075,968374537145172100),(1076,136354073264332),(1079,57733181580107307199561768),(1081,16710942784),(1087,188031454339154),(1100,10920927390935567114248),(1107,1031424931592904756),(1115,5192910949640875522083311016607930),(1118,1585447395251560456),(1134,3579091739246523285552),(1139,140754468184116),(1142,124830741473687052800024663),(1144,9150148069891349381175),(1147,1585335795895246877),(1148,1396151622304153631),(1152,118209781997620),(1153,9298244508218461790415),(1154,15238163630849214046246),(1155,16980410593),(1158,4169428067158266929193),(1162,1153053461506171095),(1167,9445872498503692214324),(1168,2292174755704676234238833057022001),(1169,1080944184649654312),(1176,1117018613951438900),(1177,136904298946775),(1178,1139543211976876084),(1182,8560329691126360490116),(1184,127558717841460),(1189,1013431975908974737),(1193,1491011),(1204,139104328909025),(1219,11007057972),(1226,136349240836228),(1245,12617670708),(1260,11806479219254303899693),(1264,1441187618913443871),(1266,106115154108468),(1267,15101255830),(1268,202326246514785),(1275,9445813956658553520318),(1279,3579060201952221798408),(1280,1540284404713701407),(1281,118211594543302),(1282,3383639),(1283,2810185),(1285,3383607),(1288,3416445),(1290,139104328851662),(1295,391858252255797268),(1298,188022797295667),(1299,12282150964),(1307,9445818460258180800702),(1311,106113879220276),(1314,100615582834820),(1317,16980582632),(1318,17247993920),(1319,2941271),(1321,1153058959735447742),(1322,1855536379099578448),(1328,14161313844),(1330,96720817640513391863169065),(1332,11843372707404138905636),(1334,8265109705263628132448),(1335,119998505633616957727252489),(1339,262470492037476332793191841836),(1340,34155954726160522683949081),(1341,1802455),(1344,15369609373),(1346,1085494519158644788),(1347,125358420115613),(1349,262474118076930293647676858374),(1350,105015844151461),(1353,56630687752233),(1356,15101255837),(1358,3383655),(1362,16980385980),(1363,9150553418602596343848),(1370,3121509),(1373,14899929238),(1374,226503757905980),(1375,4612235510912603635741),(1377,1071980421272051902),(1379,123709756727446),(1381,684582881716527128),(1382,124258908332084),(1383,139101174472756),(1384,1035951623783465166),(1385,3449161),(1386,1540367426364694622),(1387,436899746759098376),(1395,15503990999),(1399,240186664709712207524212817951),(1404,15089999660526313381934),(1410,3514711),(1411,2810167),(1412,3969998169230718473196140661183904215261003817),(1413,1265580220942393389),(1418,3579091739246523301948),(1421,193521630584924),(1425,12617924660),(1432,3514697),(1433,68723839295543),(1441,12101528030948404568089),(1444,12101573072442370629657),(1446,436899746759081992),(1448,188022797295623),(1449,3579060207450451075097),(1453,4169450602750603296816),(1454,508960090381402120),(1455,1603336999258169389),(1459,1585329197751590943),(1460,11806479219254303727645),(1463,360326454774497288),(1464,3800484196078684782623),(1466,3579082725447514095624),(1468,279253416017076232),(1470,9445818460258180800552),(1474,1396151622304055327),(1477,77380144857960215316136109),(1480,1720413),(1483,1265559328745046071),(1486,8892344075504718160017),(1487,7121298999745717608488),(1488,292766964349476889),(1489,18790817817),(1494,1441255792191217705),(1498,136903559659584),(1499,436896997980028959),(1502,137454121574547),(1504,3579082717203525869585),(1506,11806425149670295044113),(1516,136354408882380),(1517,123159664394264),(1518,1031422182813835316),(1520,292768064330924070),(1522,4612194980714980540433),(1523,1794205),(1524,1761476),(1525,1441220604597764125),(1526,1044962122310688903),(1529,1085494518219284520),(1530,1117010915356762244),(1531,1333091880732508185),(1533,1860047126156468294),(1536,292768063391318033),(1539,16711950529),(1540,103366643712052),(1543,117657945956485),(1547,1040455223410835663),(1551,279253416017076244),(1558,508963389252026455),(1559,66497856856305024539598900),(1560,508966136084504593),(1561,193528878342224),(1562,7139717697535322519705594347487263),(1564,563012082002829357),(1566,74961518351852532266680345),(1573,14093983877),(1583,106115154460838),(1584,170427993694255),(1586,1080981565830127687),(1589,9445804949457486725286),(1600,1135012671898640540),(1605,1612345298225864751),(1606,117659959222405),(1634,1135030266232430748),(1635,1867923),(1644,18790686725),(1653,1477242806694608904),(1654,138001595465780),(1664,15238163663834562879558),(1665,1441214007528095785),(1669,14942159953224739758086),(1670,170428463505427),(1673,2040049),(1674,1116978477883990077),(1676,508960090381164569),(1678,1153060609472446652),(1686,123709488251015),(1688,1950110319858933786),(1692,193520556802065),(1694,14020088501504192159789),(1695,262463237633895815541051154436),(1696,15302541444),(1697,1589806406280986655),(1698,1612345298024915023),(1700,56630687752199),(1705,14765711556),(1710,108312969494662),(1712,1441220604597854239),(1716,1085495069048881318),(1717,1441187618040832017),(1718,1135030266031128732),(1719,136354543149262),(1724,127005875388591),(1725,17613609744133712665672854680073576454),(1728,43985028718600),(1735,2150098845719558013830939430526982),(1736,15385147562958698979373),(1737,1026942775261053080),(1741,446468079719961639672241948649216935002116),(1743,16980582641),(1744,125358957019342),(1747,2941239),(1749,2398355985747239272465),(1750,2398324448454548594696),(1753,216195324652494856),(1757,13577366650332836921392),(1759,1585335794821480477),(1763,2040001),(1765,4169401057655331938335),(1768,37782510824074426181738525),(1769,553978492455714871),(1772,15638085797),(1778,4612194980717128286268),(1787,132506655170695),(1788,136343804436535),(1790,130307430326404),(1800,508963389251969055),(1804,2040033),(1805,132506655138011),(1809,1605811),(1813,633898146676441614016524451974),(1821,7933045769745771864089),(1830,126457864577158),(1832,7261379967809664439706084396597314),(1840,4612122919274128351261),(1841,4612122919274464075836),(1845,1585320400987488287),(1848,16712081637),(1854,13208332683068834242601),(1858,16980123805),(1864,463918595073040422),(1867,1477242804748099601),(1868,1477242804882317329),(1871,1603340847884836900),(1873,68725987041367),(1875,623994626140793147029368209580),(1881,1153058959735447774),(1886,1761485),(1891,4612194980717128286244),(1898,127008023134415),(1903,8302034753246813757597),(1904,15369773261),(1906,14899929286),(1907,122060220809351),(1908,1080994217999245484),(1909,1441187618577842207),(1910,14899929223),(1911,118209782169747),(1912,3468280650071825096723),(1921,18790686737),(1924,136899398729752),(1927,292766964819312671),(1933,1603343596529541197),(1935,28412966787176825497002004),(1946,15680241429891399680048),(1947,37782510923156367232720925),(1949,140752992264399),(1951,1117020816129425449),(1954,1657386790648406055),(1955,1135037413527888044),(1966,2072825),(1967,1860038328989499447),(1971,8412152194057900466201),(1972,14430118095),(1979,6510272591),(1986,5192923331761425220952177470046368),(1989,59152937974807478921969944492704645156),(1990,15302287492),(1991,188022595969055),(1992,15235514564),(1994,3579082729298288107551),(1997,252559716987521837668862312452),(2003,66498963705999737037668492),(2014,4169401036213244305413),(2026,103371939267685650061312087),(2045,1711436585125814331),(2058,1802419),(2061,4169459609948045951024),(2070,869295345343234198),(2074,132506655170758),(2090,76169411045737387634639004),(2091,141300197097568),(2100,188022327492615),(2104,1153058958460182727),(2105,57430728741723228793978967),(2106,28412966787176826168139801),(2108,743120329546866696),(2113,8486186851289075605528),(2123,1117016417277452433),(2124,1661888742552166470),(2126,463918595743883272),(2127,1116984526607818884),(2132,34155881083301064249384968),(2136,139104395952189),(2137,93694038664112275101630468),(2138,37783101282035265012547652),(2141,37783101313557161721536541),(2142,508942496181723153),(2146,136354543165644),(2160,216195324518277128),(2162,436896997912551432),(2166,193522435891277),(2184,43985162936328),(2185,15906603213),(2188,120410952876103),(2194,1843419),(2195,16711123008),(2198,8486511133003174191143),(2203,2150158270771006118245676664365097),(2211,1333156203773370385),(2215,3579082729298489434143),(2217,436899746758729748),(2218,515044718533180521813973803150),(2219,62871780364736985262334092),(2231,54500498010216865679595968775403913282),(2241,1605779),(2243,16711123040),(2244,16711950460),(2246,123705326968968),(2247,4612172442925433061431),(2248,2924897),(2279,125908847091845),(2280,53171655395067583412431608611286155295),(2281,193520556695583),(2284,15385147566807593812028),(2288,16912449632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742598 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132447085090881 0x230425d80230696 0x3ae4d380251532 0x3ac4bc80d7064d) (w 0x269c01280a70c8e 0x9600080230d4e 0x3bc41e980670009 0x254c2a189ff1e3e)) (q (w 0x26d447080010602 0x1145858a76814f 0x7040e881070212 0x274c18089531d22) (w 0xfdc7bb8ea31666 0x272c1fb80a70a2a 0x9401189db0182 0x45ba022c9b5005e))) (q (q (w 0x1943df87f721da 0x272c1fb8c2d0a76 0x12644e9830112a6 0x934066899480cb) (w 0x179c22d8625107a 0x17440ec86f5013a 0x191c38280650b0a 0x1a9c2c483a3008a)) (q (w 0x26d401281b10046 0x44c340458002 0x87484f821480cb 0x1942ed82c31282) (w 0x148a053c0010362 0xbfc0848333090e 0x1fe406a87471422 0x3a8c7bb91531006)))) (q (q (q (w 0x29c4ed84991636 0x25e405a88c10a2a 0x254c01189b5008a 0x944e981b10602) (w 0x3c0a022c001005e 0x238443b8387172e 0x30629490c5173a 0x3454066c1cf1579)) (q (w 0x9401183f70182 0x6c40098df9005e 0x4e00080450bb6 0x176c00980a51395) (w 0x2c1c5374013808a 0x336408287772166 0x33439e83490212 0x2ccc1808953039e))) (q (q (w 0x8c6fc80a587ee 0x3a440e88d4913a6 0x272c012802f07ee 0x2a7405586ac8183) (w 0x1cf43388675096e 0xc044a98105143e 0x2ae1a583f71666 0xd4c3028139048d)) (q (w 0x1d743bd81a5052e 0x284405580db1a16 0x744060834b0656 0x272c6a483f71d22) (w 0x274c18089530b12 0x8c0098b3313b6 0x2ae000802f004a 0x127414f86291e69))))) (q (q (q (q (w 0x42443b85c90e86 0x6c02e8923009a 0x20f4126862703ca 0x179c2fd845b0c4a) (w 0x16142e881d9013a 0x6c401186a70156 0x400989db005e 0x5c02e80948027)) (q (w 0x13639e87bf0212 0xdfc314853b1585 0x28140e78bfb15aa 0xfdc74881c1009a) (w 0x62026c4d11396 0x179c313845b17da 0x1a9c2c285d103b2 0x40d880650046))) (q (q (w 0x25e405389db009a 0x6c401280450026 0x732009c001005e 0x238200ccabb158e) (w 0x1c40e580259b5a 0x12c2022c02f0026 0x11602289cb17ce 0x1db4183808b0801)) (q (w 0x72c39e87431416 0x13603881090002 0x22e00088c106b2 0x22c4e585cd0465) (w 0x2304009804512f2 0x30cc6a94045805e 0x36043a383df1006 0x276c24c808b8212)))) (q (q (q (w 0x230454c89b5008a 0x116017801300e2 0x16c439983f508d5 0x100433b82370e76) (w 0x282c54e876d060e 0x1cf43a1838d0716 0x23840848b791b66 0x72c017807113a6)) (q (w 0x1d740d340958026 0xfec0138d0b0ee2 0x2d745ba8b4d1006 0x72c04a84991636) (w 0x1c418089530b12 0x8c28a802f0026 0x1b6a013c001008a 0x18cc0f686a10ab2))) (q (q (w 0x1ee458d40958962 0x9c4e5809513b6 0x1c418080230a2a 0x269c022802f0026) (w 0x10040c88064804f 0xdfc18487990eda 0x29e2022c1cb0e9a 0xc9c4bc4095870e)) (q (w 0x238402289db012a 0x279c6968ad101ea 0xbc07f83010b52 0x9c4da84bb0026) (w 0x1322022c001134e 0x1144e58c171ade 0x269c25d8027136a 0x9c42ce8666804f)))))) (q (q (q (q (q (w 0x24f423e80652306 0x37dc81a81ed08d2 0x2a142e686350112 0x2a4c4e585850602) (w 0x2a045f3800d0026 0x116000802709a2 0x4c017802701b2 0xa6c21b88e08113)) (q (w 0x2764ed8071012b 0xdfc14e81c10f25 0x27dc43b84b308ee 0x431437780431dbe) (w 0x1144ed809d12f2 0x2244da85291dc2 0xbc0138a931396 0x33b423e40458026))) (q (q (w 0xabc6fb903503da 0x2a4c4e584d10602 0x40228013004e 0x27625a887e8113) (w 0x282c4e9805f11c1 0x1f14419880311ee 0x1cfc39e87430e8e 0x276c54980710212)) (q (w 0x230400980230112 0x4e0178027008a 0x8544a0804b1055 0x3cc4154027843a) (w 0x6600c810d01e2 0x1942ed82c3004d 0x258a013c0010362 0x444e80131262)))) (q (q (q (w 0x4c06e8962805f 0x1294056819e808b 0x12e8e780910292 0x3bbc13d8145028d) (w 0xc744ca8087062e 0x21dc15980a90096 0x2ec199863b0022 0x11407f835d05ee)) (q (w 0xb6c5ee8181005e 0x46000801312c6 0x474c6b0913723a1 0x1ffc3d788bd05f2) (w 0x8043b7876d1662 0x6e418e83170382 0x264c4e980110322 0x26d4017804500e2))) (q (q (w 0x2f740c080230032 0x4009896305b6 0x35ec46e401191c2 0xc64274853b0faa) (w 0xb6c0c0837b097a 0x407980390746 0x2b5c88c88688097 0x11c24484a50956)) (q (w 0x3cc02582bf04aa 0x2304038899313a6 0x30d2023cbc110ee 0x1d1c58582891006) (w 0xdec18c8ba31742 0x4552025c3a30d4e 0x10340298e4d085a 0xdfc58a853b09d6))))) (q (q (q (q (w 0x21e00082db062e 0xafc043810d0639 0x320402381ef0096 0x3dc4c989d30d4e) (w 0x14545e088770976 0x11401188c10696 0x64008817b136a 0xbc07f801312c6)) (q (w 0xb6c17b80010746 0x11e000801312c6 0x22f417c91d30bd5 0x284459887ff0d66) (w 0x70410087690ede 0x17e40c0831d062e 0x11c0c881b50372 0x1c416d89930b12))) (q (q (w 0x14541a5802f008a 0x8c4ed80111182 0x4c4b18019136a 0x464d388e10002) (w 0x144428583f50441 0x3ef468c91111b02 0x4414d85ad0932 0x264c4e980230b12)) (q (w 0x3dc4e5804500e2 0x258c4d38019136a 0x46000802f0026 0xf481687cb0639) (w 0xb6c4d3801112f2 0x46000801312c6 0x272c1fb89ff11c1 0xbc022807101ee)))) (q (q (q (w 0x400989630022 0x34043e282388033 0xfdc5d1873d0e86 0x1bac35c81b50c2a) (w 0xbc02280710fc2 0x3dc4e5801107ee 0x644da801312c6 0x41e417b40198002)) (q (w 0xa43d68d030666 0x162400c89db0536 0x11403882db1326 0x4c4b180f71396) (w 0x66000802f0022 0x4244da88ed0e79 0x25e401e88e10f4e 0x11403880110032))) (q (q (w 0x258c07b89cb05b6 0x46000802f0026 0x3af441583bb1dd9 0x2b2c4864013815e) (w 0x434009889b022e 0x4c44440198022 0x440868e711b8e 0x221c00c8894805f)) (q (w 0xbc08680210026 0x4e02d80111ce2 0x237a00cce710021 0x1c40e580e71b5a) (w 0x272471d89ac805f 0x256471d8960808b 0x8425d8045005e 0x131437f8100805f))))))) (q (q (q (q (q (q (w 0x1a2c1ee80410742 0x14c54c86e70c42 0x113c772847f0042 0x73477681f10002) (w 0x6401780419266 0x8401186a7022e 0x42017c3a30022 0x2e1446a4045822e)) (q (w 0xa6c5fb87671416 0x1140e58019134a 0x4c017899f12ae 0xea2017c0110042) (w 0x52c0a4828722ae 0x3da46d9810b06b2 0x72c0388091009a 0x13ec6b640478002))) (q (q (w 0x29ec0238cc5089e 0x4425d86a70abe 0x301c02040478046 0x4401080230d4e) (w 0x7fc023885e8083 0x6400980210082 0x106008802f008a 0x25844a88e3b01a1)) (q (w 0x4c00884bb0082 0x4e01780450032 0x9f2020cdc70021 0x6d4591812f05ba) (w 0x443748a3f06b2 0x1044b540478002 0x1322009c02f0026 0xc6c43d402f8a52)))) (q (q (q (w 0x2a4c00940419136 0x372c46d404b808a 0x22544e48e1900d2 0x4401080190096) (w 0x2a4c022404d8026 0x1cf423888da80a7 0x12c4d680710212 0x11400880210dfa)) (q (w 0xc7a043c013009a 0x2262b080a315f2 0x134038843711b5 0x12c4e480450536) (w 0x12e04380110042 0x2574026ce111199 0x644b080110042 0x2f6a043c04b0026))) (q (q (w 0x4c26880871c32 0xfc4ac40a78022 0x257402280130dfa 0x29c00880210096) (w 0xf7c15d8b428153 0x2da44558529099e 0x21c4ac80290f5a 0x29c05489610536)) (q (w 0x1624022804b12ba 0x254c00880210046 0x14c43940298026 0x12e01480110026) (w 0x844ae803f004d 0xf94009801112a2 0x9e00080290096 0x22ac3e287fd11ed))))) (q (q (q (q (w 0xfdc01a80471692 0x4c011802712c2 0x25441f2802112ba 0x400880290096) (w 0x4c70c89588027 0x25c2009c0110096 0x3ec41540279086 0x229c6ec8181097e)) (q (w 0x1a4416d87cb0cba 0x38a014c0010022 0x22ca01ac00105b6 0xa401a89a50636) (w 0x1f2c02280190046 0x4009801105b6 0x11401a8bb4807f 0x4400982db0f96))) (q (q (w 0x228201fc001007e 0xa6c24c8b530876 0x84014804100c6 0x32c00c803f008a) (w 0xa601180130022 0x10600090790cb9 0x704482853b14a9 0xc3c37484330a2a)) (q (w 0x4941cc803d10f6 0x21cc11d88890932 0x4406582db0046 0x8401340478002) (w 0x2d4c47b88a0804f 0x18c3b784990ffe 0x19740e081910402 0x9c092832d061e)))) (q (q (q (w 0xfc014804700e2 0xb6c01080230032 0x400980450022 0x8c70c899a8047) (w 0xb6c3e58045006a 0x9e00080110026 0x102014ce191365 0xa6c70c8bdb00e2)) (q (w 0xd400c80230052 0x4c16d87cb008a 0x10ca00cc0010022 0x1ba41fb80710fc2) (w 0x3c2470c896d007a 0x8c01380190016 0x4c16d80cb008a 0x11ca005c0010022))) (q (q (w 0x2ea008c82b00fe 0x1d4c0ee81871812 0x4016821d0432 0x8640ef81868027) (w 0x20ac008807f0fda 0x4600089870026 0xdba009c3d90d15 0x417b40198002)) (q (w 0x9e00082fa8047 0xd8a014c0011645 0x416f40358002 0xfe00082da807b) (w 0x2b3a020c00105b9 0x41b940458002 0x12e000859a808f 0x54a029c0010215)))))) (q (q (q (q (q (w 0x439a40638002 0x29e0008762810f 0x722054c001030d 0x412c40ab8002) (w 0x2be0008822815b 0xc42060c00119d9 0x400240cb8002 0x3460008f66800b)) (q (w 0xdb206bc00106d5 0x41be40d98002 0x38e00088e681bb 0x24d2073c001123d) (w 0x432f40eb8002 0x3d600089ba81e7 0x289a07bc00113c9 0x438040fb8002))) (q (q (w 0x41e0008a6081fb 0x1972085c0010591 0x40f3410d8002 0x45e0008124821f) (w 0x68208dc00106b1 0x456641218002 0xae000802a824b 0xe5a094c00108bd)) (q (w 0x40d7412b8002 0x4be0008784825b 0x6a2098c00105e9 0x410841358002) (w 0x4f600087ec8273 0x56a09fc00114c9 0x430b41418002 0x51600084628287)))) (q (q (q (w 0x16620a3c0010649 0x4480414b8002 0x53e0008326829b 0x30ba0a8c0010765) (w 0x435b41538002 0x44423d85aa8003 0x55e12d80ba8223 0x269a0accdad11ad)) (q (w 0x46c014415b9526 0x58602080ba82bb 0x44a0b2c367134d 0x5a60b38537154e) (w 0x5b441a806b0795 0x402035c6ef0236 0x2c436c86d70c82 0x2fc25280068203))) (q (q (w 0x4f40a48118800f 0x29ec25d8d410216 0x4b401340bf8016 0x20ac07880fa8217) (w 0x3c601f81470216 0x46615a81350425 0x11416186f90785 0x3d409e882a828f)) (q (w 0x181c8c890ec81eb 0x29ec662844e8293 0xfc0a6886682df 0x2c4e0400f801e) (w 0x2ec0208028829b 0x175415681410152 0x5040b080d682e3 0x6f20a0c5d5055a))))) (q (q (q (q (w 0xdfc7af4161814e 0xae015889c82e7 0x2d40ae812d1f19 0x363c08241758016) (w 0x3346a4873d03a2 0x5ee1fb81cf1d22 0x34fa0bec00b1b25 0xccc014417f9132)) (q (w 0x8c12881bc8307 0x54e005815502a6 0x5560058161004d 0x2fd2015c02b12f1) (w 0x2362089c1130416 0x40540a941618016 0x46c294816d02a7 0x52e0a580f482db))) (q (q (w 0x61e02d804f13b5 0x26d44608543036d 0x276c47081f301ca 0x43c0a6818709a2) (w 0x1a2400080e68313 0x12ec75e869b17b2 0x161c1d1805b113a 0x25a4093800b0b52)) (q (w 0x2c08781890c8e 0xa409e8f8c8003 0xe942c940e78016 0xf7c6fe853b0832) (w 0x1ffc27e80c50ad6 0x1e643cd88c10f8a 0x3fc47088f901d2 0x276c24c869b12c6)))) (q (q (q (w 0x3a6167800b009e 0x12ec0c28689136a 0x1a6c00085a90b0e 0x49e00589a713be) (w 0x11c478f87a90275 0x4ee1c385431f2a 0x1cf47788cd90009 0x150c09d84711e3e)) (q (w 0x35244da88e10277 0x258c4ef8127120e 0x600589530002 0x2fc53d83ff0a71) (w 0x16a42af81279d7a 0x269c44e80010d4e 0x342b990708313 0x3af453d8ee50182))) (q (q (w 0x5a408983ff0aaa 0x22744d38189136a 0xeaa089c5a90746 0xa320b4c3390702) (w 0x126c0454189870a 0x369c630418b80da 0xd240c582a51916 0x62e0b489e11dd6)) (q (w 0x30f41fa87c71a89 0x28e4e985090146 0x34e440187471e05 0xa540c4877d0146) (w 0x5a44e980b30936 0x40c588e08147 0x5344d3896313a6 0x74c00240b38226)))))))) (q (q (q (q (q (q (q (w 0x2e140828cd91a1a 0x282c3a088e1070e 0x254c05987a90f5a 0x2ce099811312c6) (w 0x121c09a81570eed 0xd2416782d90046 0x2ccc8c780e10666 0x55e24c83870116)) (q (w 0x2382051c06d0145 0x17f425d812502ae 0x254c2d485870166 0x269c4b189d30002) (w 0x2ce0058113029a 0x34f20abc34b1ba1 0xe141528b5f156a 0xeac5f581690146))) (q (q (w 0x258c4e9858112a6 0x5341a5807d134e 0x2cc46085150226 0x119c2a6407d8002) (w 0x28443ff83d71b7e 0x1ea43d587b1153a 0x23040ab807d0696 0x16044a981490166)) (q (w 0x5344b189d30002 0x44c07f817c80fb 0x269c03e89b50aaa 0x276c2fe918e80fb) (w 0x95c7a391128147 0x1372059c00b0e12 0x15d425a8b050a76 0x16bc6b78da11036)))) (q (q (q (w 0x24c37586290c72 0x8fa089c00b07ee 0x3ddc40486a903a2 0x2dc47518b33019a) (w 0x16041c38471229e 0x10401340cd87ee 0x198c33488b7041e 0x16a437580930226)) (q (w 0x3942013c00b224a 0x3ddc0a48ad5149e 0x16042a18e111d46 0x254c470811389a2) (w 0x62603e814d0002 0x2f141d6801f0b5d 0x1eac3e087df102e 0xe1c01389db0b16))) (q (q (w 0x39c05988e10696 0x6244da87811182 0x1f400086a70b02 0x7e0a6889d12c6) (w 0x7446a4817b0149 0x9e1c383f71d22 0x7c4e9800112a6 0x6470896300fa)) (q (w 0x7e41580c11779 0x1f601f839f011d 0x60409a886f0095 0x784189830f0092) (w 0xfc08580d7003e 0x161c000801f80fa 0x600583a30b52 0xd54042804120a9))))) (q (q (q (q (w 0x3b545ec80c10216 0x3af453d80e71a82 0x22744d380bf0976 0x272c1d1855f0016) (w 0x2b9c4da407d8002 0x269c00089cb00fa 0x5a414a873880fb 0x1d1c3d888031ad6)) (q (w 0x3c0c29f85450e8a 0x324002408581be 0x1d54033806104c2 0x9743cd8025183e) (w 0x3bac1a482a518c2 0x2141c383ab02d2 0x254c4e9896311c2 0x10240638d5c804b))) (q (q (w 0x6c00280911f22 0x17420185c51ad2 0x42466c81c10b72 0x282c3a08309020a) (w 0xb1401287a90f5a 0x23841c3808510ee 0x191c4b189d312a6 0x18cc0a889df0baa)) (q (w 0x269c36789b50266 0x1603e80011396 0x6e460815711c1 0x5444ef8963000a) (w 0x269c36789b50c66 0x8a002c0011396 0x11c774813501d2 0x1f434d84fd018a)))) (q (q (q (w 0x144d38a99136a 0x2a2c6a140258016 0x3bac4ec828f186a 0x2482023c38702d2) (w 0xb346dd90ed23a6 0x284441987ff1ff6 0x11c3d587af0f62 0x17f424c808b00c2)) (q (w 0x26d401289df11c2 0x27044e989531532 0x1f44d3800112c6 0x96005800513b6) (w 0x2d9c2a28d311005 0x8aa023c83b026e 0x454c40180d50e8e 0xa3c3bb80471636))) (q (q (w 0x27847758347066e 0x3e6a023c3870932 0x33642dc826901aa 0x282c3a08b85020a) (w 0x238402387a90f5a 0x274c4a98185136a 0x23044ed800112c6 0x1f44ef8005004a)) (q (w 0x1cb44da4047934e 0x1401280470036 0x44e58963134e 0x23841f88bb6800b) (w 0x19424d82071ad2 0xb4040882b10ee 0x175444e814100fe 0x6e00280011396)))))) (q (q (q (q (q (w 0x14244ef90b113c1 0x11c48a78f370f52 0x38ac6b44025870e 0x440168207041a) (w 0x18cc2ea86df02e2 0x4473089de8023 0x6c46088e10a86 0x1426880011396)) (q (w 0x3c6c4904011913a 0x20cc7fd84d71b76 0x1ff44058a11140a 0x39ac7bb87f90fee) (w 0x12642fe864d0a86 0x3944ef88e10037 0x276c4e089d312a6 0xb60058011000a))) (q (q (w 0x33ac7a2801d1f15 0x47c1f18aef0cea 0x57c1e88a2509ae 0x202c5028ad31066) (w 0x1fdc3fd87fd0eae 0x3ddc40288030ff2 0x12641c385431cd6 0x254c4e9896311c2)) (q (w 0x1401688c11382 0x46005801113b6 0x11c439e803b0211 0x238400ec5430276) (w 0x258c0028011005b 0xa3c3f7400592a6 0x17f46f28c3916b6 0x4658d87fb0932)))) (q (q (q (w 0xb64a9802d12c5 0x24c36a860101cd 0x44942ea86330dd6 0x11e040918c8077) (w 0x241c43b8be513bd 0x276c0738333008e 0x22743c080c10076 0x44e589c10746)) (q (w 0xee0058005136a 0xa1c1628273086d 0x386c04988e10cd6 0x258c2ea86330dd6) (w 0x144da80011396 0x1a1c0c140478076 0xccc43b816b071e 0x276c4e080a3217a))) (q (q (w 0x241c4ef803b008e 0x144da852912c6 0xee4b18df90016 0xec460834b11e1) (w 0x26d448389df0bfa 0x11c4ed8963000a 0x4f2002c00b1382 0xee522807f10de)) (q (w 0x8c415804910dd 0x3c4607803f00ca 0xc3c0c081350076 0x272c01dc1e30626) (w 0x60008005007e 0x3864010812700b5 0x384446c40059eba 0x1ca023c00b137e))))) (q (q (q (q (w 0x1fcc3ef87e306c2 0x6447bb8ea30292 0x32346a084b5020e 0x2c2c084d112a6) (w 0x38640348333008e 0x272400d88da808f 0x1a402389b9138a 0x39c7ae810f000a)) (q (w 0x386442589530042 0x1608a800b0002 0x400281390d21 0x2c077805a800b) (w 0x6c708887c8037 0x226c4488021112a 0x3864000884b000a 0x248404440058002))) (q (q (w 0x11e7ae89dc8037 0x3fc024c00b01dd 0x17411387d880bb 0x4425804712ca) (w 0x461c0008f5d000a 0x293c53740478002 0x3ddc27a87cf1ca2 0x1744d28c650e22)) (q (w 0x27244e785810292 0x2c4a98021137e 0x402e800480c3 0xccc167802880bb) (w 0xe1c599918f01c2 0x26744cf85fd11aa 0x212c02380610042 0x2c02e8001000a)))) (q (q (q (w 0x2ccc00d80108053 0x42644f440118bfa 0x3a440e880110bda 0x16041fb8c2d0292) (w 0x3ddc000884b12a6 0x236c00280471d46 0x212c030802102c2 0xa44a9801d0002)) (q (w 0x255a008c005008e 0x25744b08049009a 0x1407f80210022 0x3c3a008c0011096) (w 0x1b1c46b8689059e 0x29b445a816f0696 0x3fc2c384bb0d1e 0x2c0108e190d4e))) (q (q (w 0x9c70c88d68037 0x26b44d7801b1336 0x840088e1912b2 0x11c000800512a6) (w 0x161c1d1801e800b 0x2c00280010042 0x1a0409a827c8003 0x160ae811b016a)) (q (w 0x13a4003809717b1 0x16402a80510982 0xac403b80bb0232 0x161c09282c301ea) (w 0x12ec000897917e6 0x3d1c26340078016 0x42c25588b71bfa 0x140c1ad868117b2))))))) (q (q (q (q (q (q (w 0x1c03180350c76 0x161c092800502f2 0x3fc25d804f17e6 0x25e406c86ed0056) (w 0x51a002c00b0002 0x122c728400781ba 0x20643fb86070aca 0x1f8c502880b00ae)) (q (w 0x23842a18a010fbe 0x14544e0858107ee 0x50c07a40118016 0x3a9c1148035026a) (w 0x277c00889cb0baa 0x269c0ba88c1000e 0x25e44ed82c3000a 0x2c2af89530002))) (q (q (w 0x26c2188fa6800b 0x14245cf8d5307de 0x4d40968ec70162 0x277c01e80410322) (w 0x3a140ae811b016a 0x2c00089791382 0x1142698d1c800f 0x12ec4bc8a4d13be)) (q (w 0x20cc11681208023 0x2d6c3fc87fd1b22 0x6e2fe88f70a2a 0x126400388c10022) (w 0x2c00089c113a6 0x178435f8098800f 0x2bc0a180f902f2 0x3e1411482b5026a)))) (q (q (q (w 0x4a468e80f50d7a 0x29344ef80450d36 0x3fc663897902ea 0x6c00580010056) (w 0x25e400381751182 0x191c24c89d31382 0x2c000855f000a 0x53c27a89a6800b)) (q (w 0xc5be89cb04e6 0x276c4da90570086 0x44e0802b12f2 0x1e005800512a6) (w 0x46017809d1295 0x427200dc55502f9 0x9e43b806d093a 0x41a4236809f0205))) (q (q (w 0x1efc33a8747140a 0x1b474b858d0f92 0xb6425c811c8053 0x1d0c1f987c51b36) (w 0x274c00a8b6f0e7a 0x2c43b806d1382 0x14ec01a8100802b 0x281401c8b5101ea)) (q (w 0x366c21587bf0e2a 0xf445038016805f 0x354017854907e6 0x15c01483e3002a) (w 0x1b424e85fd13a6 0xac4bc80271396 0x27043bf880b0002 0xba00ac00b10ee))))) (q (q (q (q (w 0x35406d83e107e6 0x40c74b8e991f1e 0x5439f87c10fbe 0x269c01389cb11c2) (w 0x230424e806d0036 0x10c001806b10ee 0x258c4da80ff0dde 0x274c4e0802b12f2)) (q (w 0x44a98005000e 0xfc01d40058016 0x7c07b814a800f 0x2c00280070b0e) (w 0x1e0009127000b 0x5600280bf0091 0x6443f987dd1d3d 0x25bc2668145096a))) (q (q (w 0x4002802112e2 0x388c07e40178016 0xf7c00b8509004f 0x544b583f7216a) (w 0x17f401089710b02 0x25dc4b6800712de 0x2c00080051096 0x5e2da8004802b)) (q (w 0x844b8802712dd 0x4002884b12ee 0xfdc85a83df0016 0x22b428a801712d6) (w 0x160400386a7002a 0x25dc010897112de 0x44b680051096 0x842c3801f0016)))) (q (q (q (w 0x1470c800b000a 0x46e380048003 0x400580d08003 0x55460780fa800b) (w 0x1344003c001007e 0x8a00ac0ff01a2 0x5e334825304ae 0x2200fc6df01c5)) (q (w 0x16c25d8be91722 0x44c000849b00de 0x21dc47083cd1396 0x270400f810f136a) (w 0x16a004c00b1a26 0x238400480a1108a 0x43c68989d312c6 0x26000800b003e))) (q (q (w 0xe1c60080212105 0x221c43e889d10b2 0x2f2004c0010012 0xcc0768a031daa) (w 0x4446a08a871896 0x16c25d8be9198e 0x274c4b188e10142 0x7c0878d1302c6)) (q (w 0x26000800b0012 0x8402d80cd1129 0x221c43e889d01de 0x2444988971122) (w 0x2c1e6801f021e 0xd2c6e98abe8013 0xe1c0128187021e 0x26d44b188e11182)))))) (q (q (q (q (q (w 0x2004c0091a26 0x1b7c055402582a6 0x35e402988c0804f 0x41cc73189cb0a2a) (w 0x4c4087805b0a86 0x9c4da89c10302 0x344c12788e10666 0x2c01f810d015a)) (q (w 0x9c689889c804f 0xb406840098012 0x1cda013c00b0002 0x2c00080d1003a) (w 0xa627a895c803b 0x841f5801d12b6 0x254c03880d1004e 0x44b2016c0010016))) (q (q (w 0x25644da81590042 0x4038802d005f 0x7e004801f005b 0x2334455807912b9) (w 0xc400e853b12b6 0x254c06880270042 0xbc000800b0dbe 0x2400f8071005a)) (q (w 0x54000401d8002 0x3d7401b40158016 0x5468989b4803f 0xaa004c009003a) (w 0x31aa00ac0091a26 0x1aec7af81c106fe 0x18cc08483f10e7a 0x272c376854313fe)))) (q (q (q (w 0x258c0ad897911c2 0x1cf200ec00109a2 0x46c08483c302e6 0x236c4b8860d0a86) (w 0x840388a930026 0x2572009c0010dca 0x4c013c8cd0f4e 0x2c22009c0010042)) (q (w 0x135c2b286750922 0x202c02b8a051006 0x439439f873d0e8e 0x22e42a181090a2a) (w 0x2a4c42689b911b6 0x9c005800100e2 0x4c010800112a6 0x4e0008071003a))) (q (q (w 0x840098d9f07d5 0x140008071003a 0x140ff89b4800b 0x32a002c009002a) (w 0x4e25d81170d8a 0x25e4007c00f0001 0x552009c01f0026 0x4c003401d981e)) (q (w 0x24002801501fe 0x1a4401085e2800b 0x2c00289db000f 0x1a3c79f40058002) (w 0x14740068f3b1206 0x16c061808d0a4a 0x2600580010dd6 0x1ea40ca819b05f9))))) (q (q (q (q (w 0x23041a583a71b56 0x23840b38299070e 0x27044b189df10ee 0x7cc04980b713a6) (w 0x48928e190172 0x2e1443e40138016 0x72c73e881d0f3a 0x221c44e8021112a)) (q (w 0x1400480131126 0x2da004c00b0002 0x24c09786b90ade 0x1bac01f9125014e) (w 0x140048e19113a 0x19f41bf80828013 0x4e3198eb30db2 0x140048e190055))) (q (q (w 0x72c0388dac8013 0x255c0b288d50002 0x4a00ac0ff0036 0x1cf429d80139416) (w 0x272c470810920ea 0x7e0008a9300e2 0x23e433b859102fd 0x1d0c4058a0b0eda)) (q (w 0x36b4084873f0e7a 0x7c01088db1372 0x2a4c42686eb00e2 0x462200fc00b0002) (w 0x256c4b180210052 0x254c0388015003e 0x14004800b0002 0x7e1438b8a802b)))) (q (q (q (w 0x35bc15f8f3b0509 0x16ec04683e702ee 0x470c86eb1532 0x1c427a89ca804f) (w 0x264c2af80eb23c2 0x2c0008e191382 0x36cc00f86fa8053 0x19fc7ea81c103d2)) (q (w 0x294c006853b0cfa 0x18cc375874d0db2 0x21da006c0011c36 0x645ce8023228e) (w 0x5a00cc0010a52 0x23041a583a7050e 0x386401f86eb0032 0x18cc2af80eb23c2))) (q (q (w 0x12a00bce1b0126 0x43145c58a8d0cc2 0xdfc1ce8181002e 0x28143b687b1001a) (w 0x42439e87430e8a 0x9c4d380290c66 0x2403880ff1c32 0x5400286eb0746)) (q (w 0x56c4e5400d8002 0x560008e1912c6 0x42486280130e79 0x28dc33480b10c36) (w 0x258c4bc82a70126 0x5401086331c36 0x1c407f801b048a 0x2400280010dd6))))))))) (q (q (q (q (q (w 0x155400e4013801a 0x38644bc80870196 0x4c000803f01fe 0x260028009001a) (w 0x2c01086e700e9 0x1400489db0002 0x2611880d2800b 0x6443d88bad0045)) (q (w 0xa6c08490e10e8a 0x2ac552400d8002 0x24344e540138dc2 0x28544708ed5070e) (w 0x43c4d384bb14f6 0x564b180010c8e 0x179200bca930001 0xa6c80d8be10386))) (q (q (w 0xe1400440198002 0xd1c7bb88050032 0x5c24c829b066e 0x48c00a40098002) (w 0x292a00ac005136a 0x43c00a80210bc6 0x400580050c8e 0x258c03d80d0802b)) (q (w 0x5e0058001136a 0x2c0688a4b136d 0x2445c40198002 0x2a4c4d689b91742) (w 0x2c000829b0bde 0x2564067895c8013 0x641f580f30012 0x5400b80210bc6)))) (q (q (q (w 0x4002864712a6 0x29c09840098016 0x5601f889d134e 0x2a46bc8e111395) (w 0x26d400a80ad11c2 0xfc002810f1eba 0x3444da40158012 0x1200bc0010016)) (q (w 0x26d400080712152 0x2d4c0954019829a 0x26da00dc0010932 0x3c3ec801b1eba) (w 0x1400480150032 0x3e77588e08013 0x36ec41c87b312c6 0x26d424c829b029a))) (q (q (w 0x5600280090002 0x64430f8361105d 0xfc4e0810d1b76 0xa6c4da8499002a) (w 0x400580050012 0x40028647000e 0x2c48340078016 0x142485d4009821e)) (q (w 0x269c54c8a7b1182 0x1c004814d0bfa 0x4200ac001000a 0x476443b87df212e) (w 0x941ef83331862 0x17f429487e902ce 0x3a008c001224a 0x23041a5858b0f56))))) (q (q (q (q (w 0x53444e89630022 0x1414d8009002a 0x258a004c001000e 0x140048071012a) (w 0x4c08740098002 0x64430f8a68801f 0x3c4e0810d027e 0x2401f8007000a)) (q (w 0x32007c00b0002 0x240078071007e 0x1a004c001000a 0xac003c0091c32) (w 0x5c11189b48013 0x3600080050012 0x24546638ee7081d 0x2c37785550976))) (q (q (w 0x1f14419805e801f 0x1cfc39e87431416 0x454980710212 0x274c2af896311c2) (w 0x269c0b688c10006 0x340038979001e 0x24002864701fe 0xa746d940038002)) (q (w 0x10c62f88770382 0x25e40388003007e 0x1c0028009001a 0x842ef40038002) (w 0x800b0006 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h11 h16 h28 h36 h44 h52 h58 h59 h63 h64 h74 h79 h92 h106 h108 h122 h123 h127 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1013 u28 28) u52 52),Z1791,Z2766⟩,⟨⟨Z184,Z3921,Z184,Z184⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R u121 Z2941 121)⟩,⟨⟨(R (R (R Z586 u11 11) u16 16) u28 28),Z4000,(R (R (R Z586 u11 11) u16 16) u28 28),(R (R (R Z586 u11 11) u16 16) u28 28)⟩,Z1341,(R u101 Z2311 101),Z3309⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4085,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1554,(R u57 Z2490 57),Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1052 21),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2798⟩,⟨⟨Z308,(R Z3940 u79 79),Z308,Z308⟩,Z1203,Z2045,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z622,Z4020,Z622,Z622⟩,Z1470,(R u106 Z2362 106),Z3341⟩,⟨⟨Z904,Z4127,Z904,Z904⟩,(R Z1600 u79 79),(R Z2589 u122 122),Z3598⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1083 21),(R u37 Z1906 37),(R u127 Z2850 127)⟩,⟨⟨Z403,(R Z3958 u60 60),Z403,Z403⟩,Z1225,(R u121 Z2102 121),(R Z3209 u122 122)⟩,⟨⟨(R Z695 u16 16),Z4041,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1511,Z2387,Z3434⟩,⟨⟨Z936,(R Z4145 u60 60),Z936,Z936⟩,(R Z1653 u92 92),Z2639,Z3653⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3900,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1132 21),(R u101 Z1941 101),Z2892⟩,⟨⟨Z476,(R (R Z3978 u60 60) u79 79),Z476,Z476⟩,(R u121 Z1274 121),Z2214,(R u127 Z3293 127)⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4061,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,Z1536,Z2437,Z3501⟩,⟨Z970,(R u36 Z1724 36),(R Z2694 u100 100),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1022,Z1811,Z2771⟩,⟨⟨Z262,Z3925,Z262,Z262⟩,Z1187,Z2011,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),Z4004,(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2329,Z3318⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4089,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1561,Z2541,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u37 Z1879 37),Z2806⟩,⟨⟨Z332,Z3944,Z332,Z332⟩,Z1213,Z2052,Z3178⟩,⟨⟨(R Z643 u5 5),Z4026,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1487 85),(R u106 Z2368 106),Z3380⟩,⟨⟨Z920,Z4131,Z920,Z920⟩,(R (R Z1628 u28 28) u64 64),Z2594,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),(R u37 Z1911 37),Z2862⟩,⟨⟨(R u1 Z411 1),(R Z3963 u79 79),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1230,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u127 Z3241 127)⟩,⟨⟨Z713,Z4045,Z713,Z713⟩,Z1515,Z2400,Z3445⟩,⟨⟨Z944,Z4150,Z944,Z944⟩,(R Z1657 u92 92),(R Z2645 u123 123),Z3660⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3905,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1142 21),(R u37 Z1960 37),Z2909⟩,⟨⟨Z542,Z3983,Z542,Z542⟩,Z1296,(R (R Z2221 u108 108) u123 123),(R u127 Z3297 127)⟩,⟨⟨Z817,Z4066,Z817,Z817⟩,Z1540,(R (R Z2459 u16 16) u64 64),Z3509⟩,⟨Z980,(R u106 Z1756 106),Z2700,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1031,(R u36 Z1819 36),Z2790⟩,⟨⟨Z286,Z3931,Z286,Z286⟩,Z1193,(R u36 Z2022 36),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4010,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,(R (R Z1390 u92 92) u123 123),Z2343,Z3323⟩,⟨⟨Z883,Z4096,Z883,Z883⟩,(R Z1579 u63 63),(R (R Z2565 u52 52) u58 58),Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),(R u101 Z1891 101),(R Z2832 u63 63)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3948,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1217,(R Z2059 u100 100),(R Z3183 u58 58)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4030,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1496,(R u106 Z2372 106),Z3399⟩,⟨⟨Z924,Z4136,Z924,Z924⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z2616 u52 52) u59 59),Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u101 Z1932 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z3967 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1239 57),Z2170,(R u127 Z3257 127)⟩,⟨⟨(R Z720 u74 74),Z4050,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1519,(R u127 Z2411 127),Z3458⟩,⟨⟨Z954,Z4155,Z954,Z954⟩,(R u37 (R u1 Z1672 1) 37),Z2677,Z3666⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3911,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1156 85),(R u37 Z1971 37),(R u57 Z2924 57)⟩,⟨⟨Z554,Z3987,Z554,Z554⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2284 37),Z3301⟩,⟨⟨Z821,Z4072,Z821,Z821⟩,Z1544,Z2475,Z3515⟩,⟨Z986,Z1765,(R u37 (R u21 Z2720 21) 37),Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3789,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1039 u92 92),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2794⟩,⟨⟨Z290,Z3935,Z290,Z290⟩,Z1199,(R u36 Z2028 36),(R u57 Z3112 57)⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z4014,(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,Z1447,(R Z2351 u42 42),Z3331⟩,⟨⟨Z898,Z4100,Z898,Z898⟩,(R u127 Z1586 127),Z2580,Z3577⟩⟩,⟨⟨⟨Z88,Z3832,Z88,Z88⟩,(R u21 Z1078 21),(R u101 Z1898 101),(R u127 Z2840 127)⟩,⟨⟨(R Z379 u16 16),Z3954,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1221,(R u57 Z2080 57),Z3204⟩,⟨⟨Z689,Z4035,Z689,Z689⟩,Z1504,Z2379,Z3415⟩,⟨⟨Z929,Z4141,Z929,Z929⟩,Z1642,Z2623,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3895,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R u101 Z1936 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z465,(R Z3973 u79 79),Z465,Z465⟩,(R u57 Z1251 57),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z744,Z4056,Z744,Z744⟩,Z1529,(R u127 Z2420 127),Z3488⟩,⟨⟨Z962,Z4159,Z962,Z962⟩,(R u101 (R u65 Z1698 65) 101),Z2684,Z3675⟩⟩,⟨⟨⟨Z175,Z3916,Z175,Z175⟩,(R u85 Z1166 85),(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨⟨(R Z561 u79 79),Z3992,(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2299,Z3305⟩,⟨⟨(R Z825 u79 79),(R Z4076 u60 60),(R Z825 u79 79),(R Z825 u79 79)⟩,Z1548,(R Z2484 u108 108),Z3522⟩,⟨Z992,(R u36 Z1774 36),(R u101 (R u85 Z2746 85) 101),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1014 u28 28) u52 52),Z1808,Z2767⟩,⟨⟨(R Z189 u100 100),Z3922,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z587 u11 11) u16 16) u44 44),Z4001,(R (R (R Z587 u11 11) u16 16) u44 44),(R (R (R Z587 u11 11) u16 16) u44 44)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2313 101),Z3310⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4086,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1556,Z2511,Z3546⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R Z1059 u5 5) 21),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2802⟩,⟨⟨Z309,Z3941,Z309,Z309⟩,Z1204,Z2046,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z631,Z4021,Z631,Z631⟩,(R u85 Z1475 85),Z2365,Z3347⟩,⟨⟨Z906,Z4128,Z906,Z906⟩,Z1606,(R Z2591 u122 122),Z3608⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),(R u37 Z1907 37),(R u127 Z2852 127)⟩,⟨⟨Z404,Z3959,Z404,Z404⟩,Z1226,(R u121 Z2106 121),(R Z3210 u122 122)⟩,⟨⟨(R Z697 u16 16),Z4042,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1512,Z2389,Z3436⟩,⟨⟨Z941,Z4146,Z941,Z941⟩,(R Z1654 u92 92),(R Z2641 u123 123),Z3654⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3901,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1133 21),Z1957,Z2906⟩,⟨⟨(R Z481 u42 42),(R Z3979 u79 79),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u121 Z1277 121),(R (R Z2217 u108 108) u123 123),(R u127 Z3294 127)⟩,⟨⟨Z814,(R Z4062 u60 60),Z814,Z814⟩,Z1537,(R (R Z2456 u44 44) u64 64),Z3505⟩,⟨Z971,(R u36 Z1728 36),(R Z2696 u100 100),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1025,(R Z1813 u100 100),Z2776⟩,⟨⟨(R Z270 u5 5),Z3926,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1189,(R u36 Z2016 36),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4006,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R (R Z1367 u11 11) u59 59),Z2332,Z3319⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4090,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1565,Z2560,Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),Z2812⟩,⟨⟨Z333,Z3945,Z333,Z333⟩,Z1214,Z2053,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z644 u5 5),Z4027,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1488 85),Z2369,Z3384⟩,⟨⟨Z921,Z4133,Z921,Z921⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2607,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u37 Z1913 37),Z2863⟩,⟨⟨(R Z429 u11 11),(R Z3964 u79 79),(R Z429 u11 11),(R Z429 u11 11)⟩,Z1231,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u127 Z3245 127)⟩,⟨⟨Z717,Z4046,Z717,Z717⟩,Z1516,(R Z2406 u63 63),Z3447⟩,⟨⟨Z945,(R Z4151 u60 60),Z945,Z945⟩,(R Z1658 u92 92),(R Z2646 u123 123),Z3661⟩⟩,⟨⟨⟨Z158,Z3908,Z158,Z158⟩,(R u21 Z1143 21),(R u37 Z1961 37),Z2910⟩,⟨⟨Z546,Z3984,Z546,Z546⟩,Z1305,(R Z2222 u123 123),(R u127 Z3298 127)⟩,⟨⟨Z818,Z4069,Z818,Z818⟩,Z1541,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3510⟩,⟨Z982,Z1757,(R u37 (R u21 Z2710 21) 37),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1036 u92 92),(R u36 Z1822 36),Z2791⟩,⟨⟨Z287,Z3932,Z287,Z287⟩,Z1195,(R u36 Z2023 36),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),(R Z4011 u60 60),(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,(R (R Z1391 u92 92) u123 123),Z2344,Z3325⟩,⟨⟨Z894,(R Z4097 u60 60),Z894,Z894⟩,Z1580,(R (R Z2567 u52 52) u58 58),Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1894 101),(R u127 Z2837 127)⟩,⟨⟨Z353,Z3951,Z353,Z353⟩,Z1218,(R Z2060 u100 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z671,(R Z4031 u60 60),Z671,Z671⟩,Z1500,(R u106 Z2373 106),Z3401⟩,⟨⟨Z925,Z4137,Z925,Z925⟩,Z1635,(R (R Z2618 u52 52) u59 59),Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z1933 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z455 u74 74),(R Z3968 u79 79),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u57 Z1242 57),Z2181,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R Z722 u74 74),Z4051,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1520,Z2413,Z3460⟩,⟨⟨Z956,(R Z4156 u60 60),Z956,Z956⟩,(R u37 (R u1 Z1677 1) 37),Z2678,Z3668⟩⟩,⟨⟨⟨Z162,Z3913,Z162,Z162⟩,(R u85 Z1157 85),(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨⟨Z558,Z3988,Z558,Z558⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2285 37),Z3302⟩,⟨⟨Z822,Z4073,Z822,Z822⟩,Z1545,Z2477,Z3517⟩,⟨Z988,(R u36 Z1770 36),(R u101 (R u85 Z2736 85) 101),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3791,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1040 u92 92),(R (R u36 Z1840 36) u44 44),Z2795⟩,⟨⟨(R Z296 u69 69),Z3936,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1200,(R u36 Z2029 36),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z618,Z4017,Z618,Z618⟩,(R u21 Z1449 21),(R Z2354 u42 42),Z3335⟩,⟨⟨Z899,Z4124,Z899,Z899⟩,(R u127 Z1588 127),Z2583,Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3833,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1079 21),(R u101 Z1901 101),(R u127 Z2841 127)⟩,⟨⟨Z400,Z3955,Z400,Z400⟩,Z1222,(R u121 (R u106 Z2093 106) 121),(R Z3205 u122 122)⟩,⟨⟨Z690,Z4036,Z690,Z690⟩,Z1506,Z2382,Z3417⟩,⟨⟨Z930,Z4142,Z930,Z930⟩,Z1646,Z2626,Z3641⟩⟩,⟨⟨⟨Z139,Z3896,Z139,Z139⟩,Z1129,(R u101 Z1937 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z470,(R Z3974 u79 79),Z470,Z470⟩,(R u121 Z1265 121),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R (R Z745 u11 11) u16 16),Z4057,(R (R Z745 u11 11) u16 16),(R (R Z745 u11 11) u16 16)⟩,Z1530,(R u127 Z2425 127),Z3491⟩,⟨⟨Z967,(R Z4162 u60 60),Z967,Z967⟩,(R u101 (R u65 Z1703 65) 101),Z2686,Z3677⟩⟩,⟨⟨⟨Z178,Z3918,Z178,Z178⟩,(R u85 Z1167 85),(R u101 Z1988 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z563 u79 79),Z3997,(R Z563 u79 79),(R Z563 u79 79)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u101 Z2304 101),Z3306⟩,⟨⟨(R Z826 u79 79),Z4077,(R Z826 u79 79),(R Z826 u79 79)⟩,Z1550,Z2485,Z3524⟩,⟨Z1001,(R u36 Z1775 36),Z2753,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3765,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1015 u28 28) u52 52),Z1809,Z2768⟩,⟨⟨(R Z190 u100 100),Z3923,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1180,(R u101 Z1999 101),(R u121 Z2943 121)⟩,⟨⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),Z4002,(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R u101 Z2317 101),Z3316⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4087,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1558,(R u121 Z2516 121),Z3551⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u37 Z1873 37),Z2803⟩,⟨⟨Z317,Z3942,Z317,Z317⟩,Z1205,Z2047,(R u121 Z3150 121)⟩,⟨⟨Z634,Z4024,Z634,Z634⟩,(R u85 Z1481 85),(R u106 Z2366 106),Z3352⟩,⟨⟨Z907,Z4129,Z907,Z907⟩,Z1608,(R Z2592 u122 122),Z3610⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3866,(R Z113 u11 11),(R Z113 u11 11)⟩,(R u21 Z1086 21),(R u37 Z1908 37),Z2855⟩,⟨⟨Z405,(R Z3961 u79 79),Z405,Z405⟩,Z1227,(R u106 Z2148 106),(R u127 Z3239 127)⟩,⟨⟨Z700,Z4043,Z700,Z700⟩,Z1513,Z2391,Z3437⟩,⟨⟨Z942,Z4148,Z942,Z942⟩,(R Z1655 u92 92),(R Z2642 u123 123),Z3656⟩⟩,⟨⟨⟨Z155,Z3903,Z155,Z155⟩,(R u21 Z1140 21),Z1958,Z2907⟩,⟨⟨(R Z484 u42 42),Z3981,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1282,(R (R Z2219 u108 108) u123 123),(R u127 Z3295 127)⟩,⟨⟨Z815,Z4063,Z815,Z815⟩,Z1538,(R (R Z2457 u16 16) u44 44),Z3506⟩,⟨Z972,(R Z1737 u42 42),(R Z2697 u100 100),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1027,(R Z1814 u100 100),Z2777⟩,⟨⟨Z284,Z3927,Z284,Z284⟩,Z1190,(R u36 Z2017 36),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z596,Z4008,Z596,Z596⟩,Z1384,Z2333,Z3321⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4092,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1570,(R (R Z2562 u52 52) u58 58),Z3568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),(R u101 Z1889 101),Z2813⟩,⟨⟨Z336,Z3946,Z336,Z336⟩,Z1215,Z2057,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z654,Z4028,Z654,Z654⟩,(R u85 Z1490 85),Z2370,Z3388⟩,⟨⟨Z922,Z4134,Z922,Z922⟩,(R (R Z1630 u16 16) u64 64),Z2613,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R u37 Z1915 37),Z2869⟩,⟨⟨(R u65 Z443 65),(R Z3965 u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1232,(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u127 Z3247 127)⟩,⟨⟨(R Z718 u74 74),(R Z4047 u60 60),(R Z718 u74 74),(R Z718 u74 74)⟩,Z1517,(R Z2408 u63 63),Z3452⟩,⟨⟨Z946,Z4152,Z946,Z946⟩,Z1659,Z2674,Z3663⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3909,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1144 21),(R u37 Z1969 37),Z2911⟩,⟨⟨Z547,Z3985,Z547,Z547⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),(R u127 Z3299 127)⟩,⟨⟨Z819,Z4070,Z819,Z819⟩,Z1542,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3512⟩,⟨Z983,(R u106 Z1758 106),(R u37 (R u21 Z2716 21) 37),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1037 u92 92),(R u36 Z1825 36),Z2792⟩,⟨⟨Z288,Z3933,Z288,Z288⟩,Z1196,(R u36 Z2024 36),Z3105⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R Z4012 u60 60),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,(R (R Z1392 u92 92) u123 123),Z2345,Z3327⟩,⟨⟨Z896,(R Z4098 u60 60),Z896,Z896⟩,(R u127 Z1583 127),Z2570,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u101 Z1895 101),Z2838⟩,⟨⟨Z365,Z3952,Z365,Z365⟩,Z1219,Z2064,Z3193⟩,⟨⟨Z677,Z4032,Z677,Z677⟩,Z1501,(R u106 Z2374 106),Z3410⟩,⟨⟨Z927,(R Z4138 u60 60),Z927,Z927⟩,Z1636,(R (R Z2619 u52 52) u59 59),Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u101 Z1934 101),(R Z2882 u52 52)⟩,⟨⟨Z460,(R Z3971 u79 79),Z460,Z460⟩,(R u57 Z1245 57),(R (R Z2191 u44 44) u59 59),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R Z723 u74 74),Z4052,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1521,(R u127 Z2414 127),Z3465⟩,⟨⟨Z957,(R Z4157 u60 60),Z957,Z957⟩,(R u37 (R u1 Z1678 1) 37),Z2680,Z3670⟩⟩,⟨⟨⟨Z172,Z3914,Z172,Z172⟩,(R u85 Z1158 85),(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨⟨(R Z559 u79 79),Z3990,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1319,(R u37 Z2287 37),Z3303⟩,⟨⟨Z823,Z4074,Z823,Z823⟩,Z1546,(R Z2482 u108 108),Z3519⟩,⟨Z989,(R u36 Z1771 36),(R u101 (R u85 Z2742 85) 101),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3792,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1041 u92 92),(R (R u36 Z1841 36) u52 52),Z2796⟩,⟨⟨(R Z298 u69 69),(R Z3937 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1201,(R u36 Z2030 36),(R u121 Z3137 121)⟩,⟨⟨Z619,Z4018,Z619,Z619⟩,(R u21 Z1456 21),(R u106 Z2356 106),Z3337⟩,⟨⟨Z901,Z4125,Z901,Z901⟩,(R u127 Z1592 127),Z2586,Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3835,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),Z2842⟩,⟨⟨Z401,Z3956,Z401,Z401⟩,Z1223,(R u121 (R u106 Z2096 106) 121),(R Z3206 u122 122)⟩,⟨⟨(R Z692 u16 16),Z4037,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1507,Z2383,Z3432⟩,⟨⟨Z932,Z4143,Z932,Z932⟩,Z1647,Z2627,Z3645⟩⟩,⟨⟨⟨Z141,(R Z3897 u79 79),Z141,Z141⟩,(R u21 Z1130 21),(R u101 Z1938 101),Z2887⟩,⟨⟨Z471,(R Z3976 u79 79),Z471,Z471⟩,(R u121 Z1268 121),(R (R Z2196 u11 11) u59 59),(R u127 Z3291 127)⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4058,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,Z1532,(R Z2430 u79 79),Z3495⟩,⟨⟨Z968,Z4163,Z968,Z968⟩,(R u101 (R u65 Z1704 65) 101),Z2688,Z3716⟩⟩,⟨⟨⟨Z179,(R Z3919 u79 79),Z179,Z179⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨⟨(R Z564 u79 79),Z3998,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1339 u74 74) u122 122),(R u101 Z2307 101),Z3307⟩,⟨⟨(R Z827 u79 79),Z4083,(R Z827 u79 79),(R Z827 u79 79)⟩,Z1551,(R Z2486 u108 108),Z3525⟩,⟨(R (R Z1011 u28 28) u52 52),Z1782,Z2764,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1018,Z1810,Z2770⟩,⟨⟨(R Z191 u100 100),Z3924,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1182,(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4003,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u101 Z2322 101),Z3317⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4088,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1559,Z2537,Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R u37 Z1875 37),Z2804⟩,⟨⟨(R Z323 u5 5),Z3943,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1206,Z2051,Z3158⟩,⟨⟨(R Z642 u5 5),Z4025,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1482 85),(R u106 Z2367 106),Z3378⟩,⟨⟨Z908,(R Z4130 u60 60),Z908,Z908⟩,(R (R Z1627 u16 16) u28 28),(R Z2593 u122 122),Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1102,(R u37 Z1910 37),Z2859⟩,⟨⟨Z406,(R Z3962 u79 79),Z406,Z406⟩,Z1228,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u127 Z3240 127)⟩,⟨⟨Z705,Z4044,Z705,Z705⟩,Z1514,Z2395,Z3439⟩,⟨⟨Z943,Z4149,Z943,Z943⟩,Z1656,(R Z2644 u123 123),Z3658⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3904,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1141 21),(R u37 Z1959 37),Z2908⟩,⟨⟨Z541,Z3982,Z541,Z541⟩,Z1288,(R (R Z2220 u108 108) u123 123),(R u127 Z3296 127)⟩,⟨⟨Z816,Z4065,Z816,Z816⟩,Z1539,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3508⟩,⟨Z979,(R u106 Z1755 106),(R Z2698 u100 100),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,(R Z1815 u100 100),Z2778⟩,⟨⟨Z285,Z3930,Z285,Z285⟩,Z1191,Z2019,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4009,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,(R (R Z1389 u92 92) u123 123),Z2339,Z3322⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4095,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1577 u63 63),(R (R Z2563 u52 52) u58 58),Z3569⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u101 Z1890 101),(R Z2830 u63 63)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z3947,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1216,(R Z2058 u100 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4029,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u85 Z1493 85),Z2371,Z3395⟩,⟨⟨Z923,Z4135,Z923,Z923⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z2615 u52 52) u59 59),Z3617⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1107 85),Z1931,Z2875⟩,⟨⟨(R u65 Z446 65),(R Z3966 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u127 Z3251 127)⟩,⟨⟨(R Z719 u74 74),Z4048,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1518,Z2409,Z3456⟩,⟨⟨Z953,Z4154,Z953,Z953⟩,(R u37 (R u1 Z1666 1) 37),Z2675,Z3665⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3910,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1145 21),(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨⟨Z548,Z3986,Z548,Z548⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2281 37),(R u127 Z3300 127)⟩,⟨⟨Z820,Z4071,Z820,Z820⟩,Z1543,Z2465,Z3514⟩,⟨Z985,(R Z1761 u100 100),(R u37 (R u21 Z2719 21) 37),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,(R u36 Z1831 36),Z2793⟩,⟨⟨Z289,Z3934,Z289,Z289⟩,Z1197,Z2025,(R u57 Z3111 57)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4013,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R Z1393 u123 123),Z2349,Z3328⟩,⟨⟨Z897,Z4099,Z897,Z897⟩,Z1584,Z2579,Z3575⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3831,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1077 21),(R u101 Z1896 101),Z2839⟩,⟨⟨(R Z378 u16 16),Z3953,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1220,(R u57 Z2076 57),Z3200⟩,⟨⟨Z681,Z4034,Z681,Z681⟩,Z1503,Z2375,Z3412⟩,⟨⟨Z928,Z4139,Z928,Z928⟩,Z1640,(R Z2620 u59 59),Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),(R u101 Z1935 101),(R Z2883 u64 64)⟩,⟨⟨Z462,(R Z3972 u79 79),Z462,Z462⟩,(R u57 Z1248 57),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z740,Z4055,Z740,Z740⟩,Z1527,(R u127 Z2416 127),Z3467⟩,⟨⟨Z959,Z4158,Z959,Z959⟩,(R u101 (R u65 Z1692 65) 101),Z2682,Z3672⟩⟩,⟨⟨⟨Z173,(R Z3915 u60 60),Z173,Z173⟩,(R u85 Z1159 85),(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨⟨(R Z560 u79 79),Z3991,(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2291 37),Z3304⟩,⟨⟨(R Z824 u79 79),Z4075,(R Z824 u79 79),(R Z824 u79 79)⟩,Z1547,(R Z2483 u108 108),Z3521⟩,⟨Z990,(R u36 Z1773 36),(R u101 (R u85 Z2745 85) 101),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2797⟩,⟨⟨Z305,Z3938,Z305,Z305⟩,Z1202,Z2031,(R u121 Z3138 121)⟩,⟨⟨Z621,Z4019,Z621,Z621⟩,(R u21 Z1461 21),(R u106 Z2361 106),Z3339⟩,⟨⟨Z903,Z4126,Z903,Z903⟩,(R u127 Z1597 127),(R Z2588 u122 122),Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3840,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),Z1905,(R u127 Z2849 127)⟩,⟨⟨Z402,Z3957,Z402,Z402⟩,Z1224,(R u121 (R u106 Z2100 106) 121),(R Z3207 u122 122)⟩,⟨⟨(R Z694 u16 16),Z4040,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1510,Z2386,Z3433⟩,⟨⟨Z934,Z4144,Z934,Z934⟩,Z1648,Z2630,Z3652⟩⟩,⟨⟨⟨Z149,Z3899,Z149,Z149⟩,(R u21 Z1131 21),(R u101 Z1939 101),Z2889⟩,⟨⟨Z473,(R Z3977 u79 79),Z473,Z473⟩,(R u121 Z1271 121),Z2209,(R u127 Z3292 127)⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4059,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,Z1533,Z2435,Z3500⟩,⟨⟨Z969,(R Z4165 u60 60),Z969,Z969⟩,Z1712,Z2691,Z3718⟩⟩,⟨⟨⟨Z181,Z3920,Z181,Z181⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨⟨Z565,Z3999,Z565,Z565⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u101 Z2310 101),Z3308⟩,⟨⟨Z830,Z4084,Z830,Z830⟩,Z1553,(R Z2487 u108 108),Z3528⟩,⟨(R Z1012 u52 52),Z1785,Z2765,Z3762⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
