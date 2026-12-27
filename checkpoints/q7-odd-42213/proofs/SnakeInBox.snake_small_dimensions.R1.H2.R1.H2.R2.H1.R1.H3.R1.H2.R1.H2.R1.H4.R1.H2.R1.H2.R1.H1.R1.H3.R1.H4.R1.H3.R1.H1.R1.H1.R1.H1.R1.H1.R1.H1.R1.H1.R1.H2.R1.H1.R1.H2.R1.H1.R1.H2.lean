import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2676385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9663963152) (lf 57349) (lf 57349)) (lf 88858040197222780681601030) (lf 56630687948871) (lf 1612345298024710182)) (node (node (lf 110512261111943) (lf 2031646) (lf 110512261111943) (lf 110512261111943)) (lf 15906218149) (lf 15906480325) (lf 3113068)) (node (node (lf 86321931657349) (lf 13422362691) (lf 86321931657349) (lf 86321931657349)) (lf 828761849185206420) (lf 121510330785989) (lf 3244331)) (node (lf 120409073885339) (lf 103916332548268) (lf 53332690034775) (lf 3539287))) (node (node (node (lf 4630585349) (lf 10200793112) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 8486466157489704943750) (lf 1941613)) (node (node (lf 112710479126669) (lf 14362632278) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 14966972615) (lf 3219847)) (node (node (lf 17044108140551) (lf 2031683) (lf 17044108140551) (lf 17044108140551)) (lf 105015777091735) (lf 119311441649815) (lf 3473719)) (node (lf 10551960982613777399830) (lf 4228309023) (lf 123710025195735) (lf 3309923))) (node (node (node (lf 2617368583) (lf 16644243480) (lf 2617368583) (lf 2617368583)) (lf 101716705222821) (lf 119310502109321) (lf 1076488969238724782)) (node (node (lf 1812111379) (lf 109962437656616) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 15101206735) (lf 3227925)) (node (node (lf 118207768879239) (lf 16644735060) (lf 118207768879239) (lf 118207768879239)) (lf 136901614280873) (lf 123709622493385) (lf 3293509)) (node (lf 1859747) (lf 1614019) (lf 141302345441489) (lf 3309933))) (node (node (node (lf 40133315338247) (lf 16644276252) (lf 40133315338247) (lf 40133315338247)) (lf 1532079) (lf 1695939) (lf 679987)) (node (node (lf 29139004497941) (lf 125356405981236) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 6107586579) (lf 3522845)) (node (node (lf 101715094462613) (lf 15435915366) (lf 101715094462613) (lf 101715094462613)) (lf 9224227824150620029082) (lf 16846135515) (lf 3342667)) (node (lf 125905424130181) (lf 125908377215173) (lf 1603340847750594628) (lf 3391869)))) (node (node (node (node (lf 9518817198302440767492) (lf 100065222246416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196615) (lf 118211393167559) (lf 130857387704486)) (node (node (lf 92919001325701) (lf 12080930868) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 8707854109071898083468) (lf 25502253116)) (node (node (lf 117108257235077) (lf 14362001475) (lf 117108257235077) (lf 117108257235077)) (lf 34638307680295) (lf 990910679573217476) (lf 3211569)) (node (lf 1279055281468375052) (lf 1564735) (lf 6510338135) (lf 3211615))) (node (node (node (lf 78582687194285503361908741) (lf 98966247473176) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26940786647049) (lf 44535120453641) (lf 15906676941)) (node (node (lf 113811198713999) (lf 15302156388) (lf 113811198713999) (lf 113811198713999)) (lf 3288719401) (lf 14966972559) (lf 3293443)) (node (node (lf 47830433718279) (lf 123158724870216) (lf 47830433718279) (lf 47830433718279)) (lf 855785096552530086) (lf 999917878962077846) (lf 3440955)) (node (lf 123705863938201) (lf 12819284142) (lf 1843297) (lf 3424613))) (node (node (node (lf 9597689991) (lf 92369446043676) (lf 9597689991) (lf 9597689991)) (lf 792726454291169416) (lf 972888033719779464) (lf 17248936145)) (node (node (lf 12013707411) (lf 125355600674856) (lf 12013707411) (lf 12013707411)) (lf 3691405331) (lf 15101206733) (lf 3227927)) (node (node (lf 819738705199775878) (lf 14362173526) (lf 819738705199775878) (lf 819738705199775878)) (lf 1116994424628641944) (lf 119311307448473) (lf 3342663)) (node (lf 29139809902597) (lf 1613893) (lf 9445746397716005191840) (lf 3309935))) (node (node (node (lf 22541666164741) (lf 12080021534) (lf 22541666164741) (lf 22541666164741)) (lf 1053944579064430754) (lf 1925339) (lf 1859795)) (node (node (lf 46732801155093) (lf 16644472884) (lf 46732801155093) (lf 46732801155093)) (lf 11363464594523139899412) (lf 14698602707) (lf 3227941)) (node (node (lf 119307280507017) (lf 2031851) (lf 119307280507017) (lf 119307280507017)) (lf 499771) (lf 14698569883) (lf 3342673)) (node (lf 6641602578041397330052) (lf 117111747289221) (lf 1603340847750348836) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 116557896908816) (lf 1597573) (lf 1597573)) (lf 127004935774343) (lf 118210990497927) (lf 1925227)) (node (node (lf 110512261177481) (lf 1597475) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 7449747535) (lf 25636356158)) (node (node (lf 117110136348821) (lf 15301640259) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 990910679573102740) (lf 3391797)) (node (lf 121508719730829) (lf 4228309039) (lf 6376087639) (lf 3375457))) (node (node (node (lf 11074117765) (lf 109961363914776) (lf 11074117765) (lf 11074117765)) (lf 1333091880732508168) (lf 1477220814650114056) (lf 1957999)) (node (node (lf 114908697059465) (lf 1335403) (lf 114908697059465) (lf 114908697059465)) (lf 11215841098488869093392) (lf 44535523123217) (lf 3449251)) (node (node (lf 47832447049751) (lf 15772221512) (lf 47832447049751) (lf 47832447049751)) (lf 855784546461073558) (lf 136903762043093) (lf 3408193)) (node (lf 1335331) (lf 175926021685296) (lf 193520556818512) (lf 3359079))) (node (node (node (lf 10134610055) (lf 13087506460) (lf 10134610055) (lf 10134610055)) (lf 483373) (lf 647235) (lf 15906513073)) (node (node (lf 14161207443) (lf 16644374568) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 14027399313) (lf 3424537)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 11584834534455804051482) (lf 136904298930329) (lf 3457353)) (node (lf 55528894275589) (lf 46734143692805) (lf 1859683) (lf 3391859))) (node (node (node (lf 40133852274697) (lf 13422362654) (lf 40133852274697) (lf 40133852274697)) (lf 7315267629) (lf 7315529805) (lf 141303956054201)) (node (node (lf 83417800140907063963435012) (lf 116560447045686) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101716973740181) (lf 1744981) (lf 3375401)) (node (lf 7969822190145161576596) (lf 499765) (lf 121510733455517) (lf 3473749)) (node (lf 1368103) (lf 8412634141899923931268) (lf 125909249589412) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 126453501706256) (lf 1335443) (lf 1335443)) (lf 8486322024707362447522) (lf 127007486173319) (lf 1941739)) (node (node (lf 15944059559941) (lf 13423108168) (lf 15944059559941) (lf 15944059559941)) (lf 11879702671) (lf 7449862223) (lf 17249009888)) (node (node (lf 1237015) (lf 876611) (lf 1237015) (lf 1237015)) (lf 1396149973036613654) (lf 1540282755446358038) (lf 3522869)) (node (lf 8117414157133615939724) (lf 516143) (lf 52232641437727) (lf 3490145))) (node (node (node (lf 13221798021) (lf 125354526933016) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 110514274869385) (lf 13503516619794991923246)) (node (node (lf 7674638256168252850316) (lf 98967321215016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686289) (lf 12396576851988690042896) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 125358553464916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107875993) (lf 123709622509721) (lf 3522881)) (node (lf 811043) (lf 565315) (lf 123710025179297) (lf 3506535))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 1695949) (lf 140753461969072)) (node (node (lf 29138736029715) (lf 109963242962996) (lf 29138736029715) (lf 29138736029715)) (lf 6863008549520194945170) (lf 6107603027) (lf 3162395)) (node (node (lf 153933305790484) (lf 126459138850916) (lf 153933305790484) (lf 153933305790484)) (lf 12819325083) (lf 1794139) (lf 3195211)) (node (lf 99517413531813) (lf 97926090784102505085681668) (lf 8634112179769926238370) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 15301640222) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 14027432133) (lf 16711876792)) (node (node (lf 117108257235091) (lf 126456051843126) (lf 117108257235091) (lf 117108257235091)) (lf 101716973625493) (lf 1531270608053633044) (lf 3506473)) (node (lf 1269787) (lf 4094074925) (lf 121510330736797) (lf 3408215)) (node (lf 56628540153895) (lf 47834058006599) (lf 61029808365607) (lf 3539327))))) (node (node (node (node (node (lf 548869) (lf 10939924496) (lf 548869) (lf 548869)) (lf 88859811084653856798556166) (lf 56630687883271) (lf 127008828350631)) (node (node (lf 84122371432581) (lf 11274616867) (lf 84122371432581) (lf 84122371432581)) (lf 15906349229) (lf 13758931085) (lf 25502253116)) (node (node (lf 99516339658901) (lf 13423370312) (lf 99516339658901) (lf 99516339658901)) (lf 846776247694688404) (lf 121510330785941) (lf 3309867)) (node (lf 119859250946194) (lf 103916332548252) (lf 6510338139) (lf 3359067))) (node (node (node (lf 2483200005) (lf 10200834072) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 1646665) (lf 7315693645)) (node (node (lf 112710479093893) (lf 15033172003) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 16040714439) (lf 3227907)) (node (node (lf 30238650343447) (lf 2031811) (lf 30238650343447) (lf 30238650343447)) (lf 101717107859607) (lf 999917878962176198) (lf 3506487)) (node (lf 10551960982613777399822) (lf 4228243487) (lf 123710025162959) (lf 3342691))) (node (node (node (lf 2617434119) (lf 10469228572) (lf 2617434119) (lf 2617434119)) (lf 101716168319113) (lf 972891882211819716) (lf 17248936173)) (node (node (lf 1812127763) (lf 116559507521576) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 14027448465) (lf 3277077)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 136901614280857) (lf 136904298930389) (lf 3211591)) (node (lf 1351717) (lf 1630403) (lf 123709622460577) (lf 3342701))) (node (node (node (lf 22541666164743) (lf 286750) (lf 22541666164743) (lf 22541666164743)) (lf 1925295) (lf 1794255) (lf 203416228479026)) (node (node (lf 46731190542357) (lf 126455917625396) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136125476) (lf 14430150867) (lf 3359007)) (node (node (lf 119307280507029) (lf 15772467302) (lf 119307280507029) (lf 119307280507029)) (lf 1548349) (lf 14832853147) (lf 3178833)) (node (lf 99517413499013) (lf 117111478853765) (lf 1603340847750594596) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 9664225296) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 127007486189767) (lf 127008761233574)) (node (node (lf 110511187370117) (lf 12214255651) (lf 110511187370117) (lf 110511187370117)) (lf 4228259887) (lf 1695823) (lf 7449862207)) (node (node (lf 117110136316053) (lf 14362894422) (lf 117110136316053) (lf 117110136316053)) (lf 34638307680279) (lf 990910679573217428) (lf 3309873)) (node (lf 88521223397525) (lf 4228341815) (lf 53332690001951) (lf 3293535))) (node (node (node (lf 10000343173) (lf 100065759117336) (lf 10000343173) (lf 10000343173)) (lf 10920688686960707141640) (lf 44535120437257) (lf 15906676909)) (node (node (lf 113261375774854) (lf 15435874339) (lf 113261375774854) (lf 113261375774854)) (lf 3288703017) (lf 8781650092566125265038) (lf 3326211)) (node (node (lf 47832447000599) (lf 125357748158536) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552530070) (lf 999917328870719638) (lf 3522875)) (node (lf 123705863938193) (lf 4228358193) (lf 193520556818512) (lf 3457381))) (node (node (node (lf 10134560903) (lf 98966515908636) (lf 10134560903) (lf 10134560903)) (lf 828755251310133384) (lf 972891882211819656) (lf 17248936113)) (node (node (lf 14161191059) (lf 126455112319016) (lf 14161191059) (lf 14161191059)) (lf 92484965266054652776169490) (lf 14027432081) (lf 3277079)) (node (node (lf 963853893275631750) (lf 15772336214) (lf 963853893275631750) (lf 963853893275631750)) (lf 1531963) (lf 136903762026649) (lf 3375433)) (node (lf 55528894308389) (lf 46734412161093) (lf 9445746397716005126304) (lf 3342703))) (node (node (node (lf 40133852209157) (lf 12214255646) (lf 40133852209157) (lf 40133852209157)) (lf 1417261) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 46731190509573) (lf 12214362166) (lf 46731190509573) (lf 46731190509573)) (lf 1387141674136010772) (lf 14430134419) (lf 3309861)) (node (lf 119307280490633) (lf 4094124085) (lf 16846119067) (lf 3375445)) (node (lf 8412526040113757855906) (lf 125907840311429) (lf 130307497435301) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 127007083520135) (lf 893035)) (node (node (lf 110512261243017) (lf 1335363) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 5436465167) (lf 210014103650366)) (node (node (lf 117110136283269) (lf 15302418532) (lf 117110136283269) (lf 117110136283269)) (lf 1396149973036711974) (lf 1761367) (lf 3424565)) (node (lf 6936696433977169445004) (lf 4228309023) (lf 52232909938719) (lf 3408225))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (lf 1333091880732491784) (lf 1477224663142154248) (lf 7449927759)) (node (node (lf 97317584773257) (lf 1925283) (lf 97317584773257) (lf 97317584773257)) (lf 11879702697) (lf 53331750395977) (lf 3457285)) (node (node (lf 47832446984199) (lf 16644636744) (lf 47832446984199) (lf 47832446984199)) (lf 101717107974313) (lf 119311441764505) (lf 3440961)) (node (lf 303139) (lf 21475344432) (lf 193520556818512) (lf 3408231))) (node (node (node (lf 11208351879) (lf 109961632350236) (lf 11208351879) (lf 11208351879)) (lf 876591) (lf 745551) (lf 140753462198480)) (node (node (lf 14161240211) (lf 100067638165556) (lf 14161240211) (lf 14161240211)) (lf 12550856883) (lf 15101206673) (lf 3473689)) (node (node (lf 13745439023113) (lf 15033262176) (lf 13745439023113) (lf 13745439023113)) (lf 12819341499) (lf 136903761928345) (lf 3490121)) (node (lf 88253503491431971867082756) (lf 55530236715013) (lf 6913040483) (lf 3506547))) (node (node (node (lf 40134926016521) (lf 14227767326) (lf 40134926016521) (lf 40134926016521)) (lf 7315234853) (lf 5436448781) (lf 17181909208)) (node (node (lf 83418980732527781374738436) (lf 117659958689846) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103915996995749) (lf 46734814781461) (lf 3408169)) (node (lf 7969822186296669536392) (lf 4094009373) (lf 123709890928845) (lf 3490133)) (node (lf 30239724216359) (lf 8412670170696942895236) (lf 129757741613220) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 15771762704) (lf 1597587) (lf 1597587)) (lf 8486285992611741450374) (lf 127008023044231) (lf 1958123)) (node (node (lf 24740957921293) (lf 14227767331) (lf 24740957921293) (lf 24740957921293)) (lf 16040468655) (lf 14027448519) (lf 3162371)) (node (node (lf 17044108140563) (lf 1925187) (lf 17044108140563) (lf 17044108140563)) (lf 11437260579116744491030) (lf 1540278906820018198) (lf 3359031)) (node (lf 8117414155484147122316) (lf 516127) (lf 6376054815) (lf 3514795))) (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 101716705222823) (lf 119311039013063) (lf 16040911055)) (node (node (lf 7674638256168252850312) (lf 100066832859176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879653521) (lf 12396644407632502292496) (lf 3383707)) (node (node (lf 100615582834835) (lf 126458065109076) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297257) (lf 136903762043081) (lf 3547567)) (node (lf 1351843) (lf 581699) (lf 141302345490593) (lf 3539303))) (node (node (node (lf 13356032135) (lf 125354795368476) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 1679555) (lf 140753327751344)) (node (node (lf 46730922074131) (lf 116560312827956) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 5704933395) (lf 3244315)) (node (node (lf 1261021641035644936) (lf 15301697636) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16845889723) (lf 1558297154224275482) (lf 3244363)) (node (lf 125905692598437) (lf 97926681079912863791333380) (lf 1876069) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 15435874334) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 14832771277) (lf 140754200232120)) (node (node (lf 99516339626131) (lf 12214689846) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 1531270608053633044) (lf 3522857)) (node (lf 10404224882845128286226) (lf 4094074909) (lf 1008927827197264028) (lf 3424599)) (node (lf 56627600613383) (lf 56630687899719) (lf 61029808136231) (lf 83572547584016))))) (node (node (node (node (node (lf 155655) (lf 92368640737296) (lf 155655) (lf 155655)) (lf 88859811120685952352403462) (lf 98531217785703672605851654) (lf 131407143297191)) (node (node (lf 92918464454789) (lf 11275624488) (lf 92918464454789) (lf 92918464454789)) (lf 15906218125) (lf 15906611405) (lf 3113020)) (node (node (lf 117108525703317) (lf 14227767363) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163456660) (lf 121510599237829) (lf 3326251)) (node (lf 1286173) (lf 103916332482716) (lf 53332690034719) (lf 3391835))) (node (node (node (lf 4630683653) (lf 10939990040) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 44535120453701) (lf 7315693613)) (node (node (lf 43432789811215) (lf 15033720928) (lf 43432789811215) (lf 43432789811215)) (lf 8781505959783715618958) (lf 13893165199) (lf 3252619)) (node (node (lf 47830836387863) (lf 116561655005256) (lf 47830836387863) (lf 47830836387863)) (lf 105015642841255) (lf 999917878962176150) (lf 3522871)) (node (lf 10551960982613777367054) (lf 12819316918) (lf 1008928926708973774) (lf 3375461))) (node (node (node (lf 4764917767) (lf 10469269532) (lf 4764917767) (lf 4764917767)) (lf 6789194545579406164104) (lf 7969930299079227113608) (lf 16040960209)) (node (node (lf 5570224147) (lf 117659019165736) (lf 5570224147) (lf 5570224147)) (lf 3557187603) (lf 123709085556937) (lf 3293461)) (node (node (lf 118209782145171) (lf 125358687682646) (lf 118209782145171) (lf 118209782145171)) (lf 136901614182553) (lf 123709622493337) (lf 3227975)) (node (lf 24741763391493) (lf 1728707) (lf 9445746397716005191888) (lf 3211631))) (node (node (node (lf 40133852209159) (lf 1335326) (lf 40133852209159) (lf 40133852209159)) (lf 1532067) (lf 1925327) (lf 2056403)) (node (node (lf 29138736029701) (lf 12080472116) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136125460) (lf 14698586323) (lf 3522847)) (node (node (lf 119307817394327) (lf 16644882534) (lf 119307817394327) (lf 119307817394327)) (lf 4094124085) (lf 14967070931) (lf 3211601)) (node (lf 125906229502117) (lf 125907571875973) (lf 1603336999258325028) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 13087408144) (lf 1204357) (lf 1204357)) (lf 100616656707719) (lf 113812943986823) (lf 130857387475110)) (node (node (lf 110512261111941) (lf 12215148598) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 5436465223) (lf 25636487262)) (node (node (lf 99516339626117) (lf 15033172035) (lf 99516339626117) (lf 99516339626117)) (lf 30239992635415) (lf 972894631594852500) (lf 3227955)) (node (lf 88521223348365) (lf 4228341791) (lf 6510338127) (lf 3318163))) (node (node (node (lf 11074084997) (lf 10201096216) (lf 11074084997) (lf 11074084997)) (lf 1333091880732508196) (lf 1477224663142154308) (lf 130307497500845)) (node (node (lf 1187857) (lf 15436374118) (lf 1187857) (lf 1187857)) (lf 3288702993) (lf 1712209) (lf 3350935)) (node (node (lf 47832446984211) (lf 126457259802696) (lf 47832446984211) (lf 47832446984211)) (lf 828762948696850582) (lf 123709622509781) (lf 3350935)) (node (lf 123705863905425) (lf 175926021685296) (lf 193520556818512) (lf 3506533))) (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (lf 828759099802173576) (lf 972891882211803272) (lf 17248919761)) (node (node (lf 10403111059) (lf 11275165736) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 15101206729) (lf 3375385)) (node (node (lf 963870386017198226) (lf 16644751446) (lf 963870386017198226) (lf 963870386017198226)) (lf 4228358203) (lf 136904298930377) (lf 3408201)) (node (lf 55528088969221) (lf 55530505183301) (lf 9445746397715736690848) (lf 3482023))) (node (node (node (lf 40134925950981) (lf 548894) (lf 40134925950981) (lf 40134925950981)) (lf 3288703013) (lf 1679437) (lf 1728691)) (node (node (lf 46732801187861) (lf 13087719478) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447603) (lf 14698569875) (lf 3211559)) (node (lf 6789122479188201341064) (lf 4094074925) (lf 123709890978005) (lf 3391829)) (node (lf 8412490009117514285188) (lf 125908377182341) (lf 129757741859012) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 127008023109831) (lf 909419)) (node (node (lf 6198790635083801870468) (lf 1597603) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 6375989319) (lf 210014103650366)) (node (node (lf 6641530511650192507012) (lf 15435874371) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973036711958) (lf 52232641372183) (lf 3473717)) (node (lf 8117288054694580748428) (lf 516151) (lf 6376087583) (lf 3440993))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 97318121824421) (lf 1477224663142137864) (lf 7449927727)) (node (node (lf 7674566190327676371080) (lf 2031651) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702673) (lf 53331750395921) (lf 3482023)) (node (node (lf 84022336846697872777953286) (lf 117661971955796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717107974297) (lf 123709622509769) (lf 3473729)) (node (lf 319523) (lf 21475328048) (lf 23623114832) (lf 3424615))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 876623) (lf 140753462198448)) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 1728595) (lf 3490073)) (node (node (lf 1261021641035644936) (lf 15772418144) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12685107355) (lf 8265118743802991411352) (lf 3539273)) (node (lf 88255274378863047984037892) (lf 55531042086981) (lf 106993846205060452603936802) (lf 3539315))) (node (node (node (lf 40134926082057) (lf 14362001438) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 7315497029) (lf 17181909176)) (node (node (lf 83418980840616371454885892) (lf 123157516910646) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103915996995733) (lf 186922681647172) (lf 3424553)) (node (lf 7969822190145161576584) (lf 499757) (lf 123709890928797) (lf 3539285)) (node (lf 56628003282983) (lf 8412670172895966150788) (lf 1892455) (lf 3473791)))) (node (node (node (node (lf 873787397950718084) (lf 16644177936) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322021408760414342) (lf 7896134315035445444742) (lf 1925347)) (node (node (lf 86321394720901) (lf 14228414548) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 14966989007) (lf 3187075)) (node (node (lf 30238247673875) (lf 1597547) (lf 30238247673875) (lf 30238247673875)) (lf 101717107957927) (lf 1540282755446259734) (lf 3408183)) (node (lf 8117414157133615890572) (lf 4228341815) (lf 6375989279) (lf 3539297))) (node (node (node (lf 1543577607) (lf 10201423896) (lf 1543577607) (lf 1543577607)) (lf 97318121824393) (lf 119310502125705) (lf 16040911023)) (node (node (lf 7674638256168252833928) (lf 11274838056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 797232803100295312) (lf 123709085573321) (lf 3293455)) (node (node (lf 118207768879251) (lf 14227955796) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297241) (lf 119311441666201) (lf 3178821)) (node (lf 1368227) (lf 680003) (lf 123709890961617) (lf 3178861))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 1794253) (lf 811091)) (node (node (lf 46731190509587) (lf 117659824472116) (lf 46731190509587) (lf 46731190509587)) (lf 33538661834773) (lf 6107619411) (lf 3293467)) (node (node (lf 153933305790472) (lf 15772450916) (lf 153933305790472) (lf 153933305790472)) (lf 12550824091) (lf 14967087323) (lf 3260747)) (node (lf 99517145063557) (lf 117111747322053) (lf 59930162520101) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 876574) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 15906513101) (lf 16846119099)) (node (node (lf 117108525670547) (lf 15772074038) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571364) (lf 186922681532436) (lf 3162411)) (node (lf 10404368998033204142098) (lf 103916399665309) (lf 995415378645057692) (lf 3473751)) (node (lf 56628540203047) (lf 47833655336967) (lf 1612349146651181126) (lf 85771570872336))))) (node (node (node (node (node (lf 548883) (lf 98965710602256) (lf 548883) (lf 548883)) (lf 100617059377319) (lf 98531217821735768159698950) (lf 130857387704518)) (node (node (lf 110510650499205) (lf 12080021539) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 15906480269) (lf 25502253116)) (node (node (lf 99516071190661) (lf 14228676692) (lf 99516071190661) (lf 99516071190661)) (lf 1499191) (lf 119311307415701) (lf 3178801)) (node (lf 33537051025429) (lf 103915929829532) (lf 53332690001999) (lf 3490139))) (node (node (node (lf 4630814725) (lf 92369177608216) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 40136939708425) (lf 13429720636300764741676)) (node (node (lf 9961593105863934074886) (lf 15301640227) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1450033) (lf 16040845519) (lf 3260675)) (node (node (lf 30238247673863) (lf 117661166649416) (lf 30238247673863) (lf 30238247673863)) (lf 105015642742935) (lf 972895731106496662) (lf 3391803)) (node (lf 88521223381137) (lf 12819316910) (lf 123160269373646) (lf 3391845))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (lf 828759099802173604) (lf 936859236700815496) (lf 16040960177)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 14027432137) (lf 3211543)) (node (node (lf 118209782145159) (lf 126458199326806) (lf 118209782145159) (lf 118209782145159)) (lf 833265998702641304) (lf 136903762026697) (lf 3293511)) (node (lf 55528357437477) (lf 1859779) (lf 8302034753247350751392) (lf 3285391))) (node (node (node (lf 40134925950983) (lf 11274616862) (lf 40134925950983) (lf 40134925950983)) (lf 1925307) (lf 1794243) (lf 2056371)) (node (node (lf 46730922074117) (lf 15772057652) (lf 46730922074117) (lf 46730922074117)) (lf 1387137825643986964) (lf 14295916691) (lf 3178789)) (node (node (lf 101715094462601) (lf 2031723) (lf 101715094462601) (lf 101715094462601)) (lf 4094124061) (lf 16846151899) (lf 3293521)) (node (lf 125906229436549) (lf 125908377247941) (lf 13134568224772871192612) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 109960827043856) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 127008023060679) (lf 1071983720075411622)) (node (node (lf 110511187435657) (lf 548899) (lf 110511187435657) (lf 110511187435657)) (lf 4228243495) (lf 6376005711) (lf 25636487230)) (node (node (lf 117108525670533) (lf 15033983072) (lf 117108525670533) (lf 117108525670533)) (lf 34638307581975) (lf 990909030104334484) (lf 3375413)) (node (lf 121508719763613) (lf 516155) (lf 6510338079) (lf 3342687))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 1333088032240467976) (lf 12101424440460528091144) (lf 1067481769849749676)) (node (node (lf 79724190736521) (lf 1925155) (lf 79724190736521) (lf 79724190736521)) (lf 3288670225) (lf 53331750412361) (lf 3416479)) (node (node (lf 47830836371463) (lf 13422649416) (lf 47830836371463) (lf 47830836371463)) (lf 855785096552431766) (lf 119311441764553) (lf 3375425)) (node (lf 123156108083344) (lf 21475344444) (lf 23623114846) (lf 3539301))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 13355786375) (lf 13355786375)) (lf 828759099802157192) (lf 745549) (lf 17248919729)) (node (node (lf 12013723795) (lf 15771959336) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 123709085524113) (lf 3408153)) (node (node (lf 963870386017198214) (lf 125359358771296) (lf 963870386017198214) (lf 963870386017198214)) (lf 4228341811) (lf 123709622395033) (lf 3424585)) (node (lf 55528894341157) (lf 55531042054213) (lf 9445746396616225063072) (lf 3359091))) (node (node (node (lf 22541666230281) (lf 1597470) (lf 22541666230281) (lf 22541666230281)) (lf 4094042157) (lf 5436448837) (lf 137454121795762)) (node (node (lf 46732801122309) (lf 109963377180726) (lf 46732801122309) (lf 46732801122309)) (lf 101716973740197) (lf 8043744303020015894674) (lf 3309863)) (node (lf 7969714099905612644488) (lf 4094074909) (lf 123709890977949) (lf 3424597)) (node (lf 8412526037914533249156) (lf 7822338331541218279556) (lf 129757741858980) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 125353990062096) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 118211393151111) (lf 876643)) (node (node (lf 7379382255801213173892) (lf 13422362659) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 7449731143) (lf 17249018081)) (node (node (lf 7822122132367603810436) (lf 15436636262) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396146124410372118) (lf 1540282755446358086) (lf 3506485)) (node (lf 8117414157133615939732) (lf 4228243487) (lf 6376054863) (lf 3473761))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (lf 101716168335525) (lf 119310502125765) (lf 7449731119)) (node (node (lf 7674638247921714299016) (lf 2031779) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686313) (lf 53331750363153) (lf 3514795)) (node (node (lf 84023517438318590189256710) (lf 123159530176596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614297269) (lf 136904298930391) (lf 3506497)) (node (lf 417827) (lf 1597507) (lf 141302345490653) (lf 3457383))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 12175328519692063703106) (lf 130857723101360)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 5839167571) (lf 3522841)) (node (node (lf 1261021641035644936) (lf 16644833376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16845873339) (lf 9150562459341049888920) (lf 3162443)) (node (lf 88255274414894044026257412) (lf 55531042021381) (lf 15504023779) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 15033171998) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 5167947789) (lf 140754200232120)) (node (node (lf 99516071190675) (lf 125356540198966) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447589) (lf 186922681647124) (lf 3457321)) (node (lf 7969822190145161560200) (lf 499741) (lf 123709890863261) (lf 3359063)) (node (lf 30239321546759) (lf 1630279) (lf 61029808365639) (lf 3506559)))) (node (node (node (node (lf 1409359877) (lf 85772107743256) (lf 1409359877) (lf 1409359877)) (lf 8486322024707295297670) (lf 8486430125394151096454) (lf 2056427)) (node (node (lf 95118293082253) (lf 14362001443) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 16040730831) (lf 3195139)) (node (node (lf 47830433718291) (lf 1925315) (lf 47830433718291) (lf 47830433718291)) (lf 105015777091751) (lf 119311441748167) (lf 3424567)) (node (lf 52231030431767) (lf 4228309039) (lf 105784551419033653416149022) (lf 3228003))) (node (node (node (lf 4764803079) (lf 15771828248) (lf 4764803079) (lf 4764803079)) (lf 101716168335497) (lf 119311039013061) (lf 131407143362735)) (node (node (lf 1543675923) (lf 13087604776) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 14027448521) (lf 3178773)) (node (node (lf 100615582834823) (lf 15772319828) (lf 100615582834823) (lf 100615582834823)) (lf 101716973658265) (lf 136903762043033) (lf 3227973)) (node (lf 1466531) (lf 811075) (lf 123709890961569) (lf 3244397))) (node (node (node (lf 13745036271623) (lf 10469859356) (lf 13745036271623) (lf 13745036271623)) (lf 1433763) (lf 1925325) (lf 811059)) (node (node (lf 46732801122323) (lf 123157382692916) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 5839151123) (lf 3326235)) (node (node (lf 153933305774088) (lf 16644866148) (lf 153933305774088) (lf 153933305774088)) (lf 16845856923) (lf 14832853203) (lf 3293515)) (node (lf 125906229469349) (lf 125907840344261) (lf 59930162274341) (lf 3375485))) (node (node (node (lf 110511187370119) (lf 1925150) (lf 110511187370119) (lf 110511187370119)) (lf 11611185293) (lf 14832738501) (lf 138004414546106)) (node (node (lf 117110136283283) (lf 16644489270) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 119311307530437) (lf 3195179)) (node (lf 102814874558611) (lf 103915996946589) (lf 1826911) (lf 3490135)) (node (lf 56628540137479) (lf 56629748359175) (lf 1612349146651181094) (lf 9663922192))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145a4b5c393075d 0x161c28b496d87f6 0x1f643ca496f8802 0x16bc4b9c6d112e3) (w 0x25de166832a92eb 0x25e608681dd0609 0x14624bdc3a10d21 0x1f8c3d3497d89ae)) (q (w 0x1aec3bb851c92ff 0x162c4c0c15d0d9a 0x26162c5851c9307 0x261e16080e905c9) (w 0x1d2c4c4c7ef0eed 0x26363f7871a9317 0x56418a898f8d9a 0x25ea4c8c0e90582))) (q (q (w 0x1f8c3f049938b1e 0x1a044cbc793132b 0x188c4cdc5af1333 0x120c23f819a933b) (w 0x18c0348008933f 0x268e33586089343 0x60a4d2c12b02b1 0x60e0ca819d06aa)) (q (w 0x1a424d3c9890d99 0x1dec4d4c6b10fe6 0x26b633085189357 0x142c01b80fd0039) (w 0xb0418a49af8a12 0x135c27b49b18262 0x3dc083801c9367 0x26de3f787ec936b)))) (q (q (q (w 0x1a1434889b98fbe 0xbfa4dec59b1377 0x146a4dfc3030486 0x14624e0c4d70262) (w 0x135c098859b1356 0x168c20485289387 0x271e1f1850c938b 0x4944c249c98226)) (q (w 0x23642a388da930b 0x154c49249cb91d2 0x15244a049cd8a96 0x20ca4e6c9cd1266) (w 0x273442088310a8e 0x154c2a88928939b 0x255c2a78932939f 0x153441b49cf939e))) (q (q (w 0x27464e788411062 0x274e3bb87ef0ed5 0x1d624eac7e30e61 0x1fbc3c849d78fba) (w 0x16cc4edc7ed13b3 0x1aec3e7866293bb 0xcfc1a188d08f9f 0x27863ec871293bf)) (q (w 0x278e3db87cd0ef9 0x17924f2c98d0e1d 0x1f8c3b649e78cba 0x1dda4f5c79313d3) (w 0x103c30549d993b2 0x27be3cd879893db 0x275438849f18e6e 0x27d63c985b093e7))))) (q (q (q (q (w 0x1dba4fbc40f0a4d 0x77c2f849f98fb2 0x27f63f1879293f7 0x23a24ffc3dd0a11) (w 0x277e4ef88b9068a 0x7640ef895d04d1 0x10442944a018376 0x28161ca86909407)) (q (w 0x112a503c7ef0e5d 0x1fbc3ef4a09899a 0x4d636381349417 0xc4c506c98d0e5d) (w 0x7641344a0f8766 0x212c08588549423 0x28561ee85109427 0xb9a50bc71b0625))) (q (q (w 0x1e343af4a198582 0x286e12a84570e06 0xbfa50ec0c90039 0x3fc00e4a1f85a2) (w 0x288e208801c9443 0x1c1612a86ad0e09 0x1792512c4e30a15 0x1f5c3644a278cbe)) (q (w 0x40c08288da8d93 0x15e42354a139426 0xb3417f4a298ae2 0x112423c844a9457) (w 0x28be13b8268945b 0x72518c7e30e21 0x23fa491c8b71246 0x1c5a519c339068a)))) (q (q (q (w 0xb9c51ac7730f36 0x154c4a64a3789f2 0x14fc4934a398a7a 0x1dc251cca391266) (w 0x179427c87ab0f9a 0x28f64f585b49477 0x183251fc2d50039 0x281c3f64a41841e)) (q (w 0x13ea522c3b31487 0xba61748a478cc2 0x1dca51eca3d09f9 0xd0433a4a498f36) (w 0x288e1e18a229497 0x92a526c1a910ed 0x280a527c1bb037a 0x1fbc3d84a038b42))) (q (q (w 0x294e336832c94a3 0x932381c70304a9 0x128c3204a558422 0x2966240865294af) (w 0x83c2098a3f0659 0x157423f846a947f 0x50409e801c94b7 0x2194437801c94bb)) (q (w 0x297e50683ae90df 0xafc1bb8395062e 0x15c42b088530cde 0x142c286847f08d6) (w 0x23bc08c893103e2 0x1c6c18b4a618646 0xb943878a638d76 0x214c46c82c106de)))))) (q (q (q (q (q (w 0x31c00e810f0226 0xc8c4778a6101ae 0x7c40de85250232 0x1f92530c67909c6) (w 0x1a1417289e193c2 0x299e070837b14cb 0xc4a4d7ca29135d 0x1aec38d88710726)) (q (w 0xdec16082e50e1e 0x29a63ec87e49453 0xbac535c9e10d09 0x2304537c1cb14db) (w 0xdec51488ef0676 0x44c5104a2983e2 0x35c51488d91443 0x11fc2f6850d1256))) (q (q (w 0x19e42ae846b090a 0x24c427189af10a6 0x28a44954a71837a 0x19bc2b3846b07ce) (w 0x7407f80c911b2 0x142c28480d7006e 0x29844d7885314e2 0x107449284e30cf2)) (q (w 0x16c0de83c31262 0xe541d74a298c06 0x1c44357873114c3 0x23cc538c2c105ca) (w 0x29bc4624a73841e 0x12142354a7394e6 0xd4286851109ca 0x17c411b828103d2)))) (q (q (q (w 0x29cc4a283e10bda 0x6f446e80e106de 0xc0a539c6791296 0x11ec1c2844d005a) (w 0x11ac00e83dd0a22 0x29d633684e509ce 0x11ac16885610cdd 0x142c1f183dd003a)) (q (w 0x29d65108a750a1a 0x15e41ee810f0a21 0x1394273846b003a 0x15e450a4a77935e) (w 0x29e6272846b142b 0x7253dc62f0cad 0x5ba53ec10901f2 0x15842bd4a7f811e))) (q (q (w 0x143428589af07d2 0x297416c866f07d3 0x142a16cc161027a 0x29f452dc50d14b6) (w 0x9842b3867e94fb 0x17bc49c4a8184c6 0x2a164dc8a049507 0x19ba543c9b90d05)) (q (w 0x98c5408a5b05e2 0x25ac506831085e3 0x26343ef43118726 0x464188882092d7) (w 0xbc440f852506ee 0xd1c41984e3135e 0x1492178c263060e 0xc4a188c4e314fa))))) (q (q (q (q (w 0xe544b5c68512d6 0x20cc1a188da94fb 0x5841f48a5c9513 0xcdc415416189c6) (w 0xd0c46943e99052 0xb621f4c3e9067a 0x23f410b831104c2 0x297627181bd067a)) (q (w 0x72c32b86291071 0x16c417582a7095a 0x1cc43c98713076a 0x1f843f286af0d62) (w 0x159c34280d708d6 0x1494337857f14b6 0x20ac1b88323063a 0x16a42718a5d107e))) (q (q (w 0x29761f482db0442 0x464292857f1409 0x1aec38d87ed0632 0x2a2e1ca83b30e5e) (w 0xeba546c3950625 0xb0453e4a8f8e5e 0x207c415882906de 0x209c4d7820f0682)) (q (w 0x138c0f881bd107e 0x27543f04a918cf2 0x29f2549c3af13ab 0x1f8c3794a9586e2) (w 0x2a660808176952f 0x2a6e37a87d90e65 0x20e454ec3e10be1 0x19ba54fc1c30396)))) (q (q (q (w 0x131c2264aa18cfa 0x44453c4aa387ba 0x95c1308a75135e 0x29ac1714a75842e) (w 0x8841a34a7986f6 0x8fc5514aa5860e 0x2a8e2a38aa5104e 0x145a53cca9f14f1)) (q (w 0x1aec3bb8a9f8b12 0xdbc552c6850fbe 0xcdc53a4aa79052 0x151c33c81bd0682) (w 0x29e43308aa694eb 0x2a8c415833b104e 0xfdc41485470cf2 0x2a8e33082e494f3))) (q (q (w 0x1ac43bb87130a2e 0x1a143ef87e50d76 0xdec553c0d70b12 0x2aa627285610a16) (w 0xafc414837b14f9 0xc7441584e50cde 0x11ac2728aa90cde 0x207c53a882914f2)) (q (w 0x151c41a867914ee 0xfdc1e1840f0816 0x180c02d81f1037a 0xdc50e4a79907e) (w 0x19bc2bd85090a16 0x28760c281bd0b52 0x16ba554c7df0d09 0x1ddc35d8aab8f22))))))) (q (q (q (q (q (q (w 0x1624557c517155b 0x287426a8aa49563 0x287602d83f70786 0x142a559c661153d) (w 0x2874332857b154e 0xf0c289841d08c6 0x61402d85a907ee 0x31c00e4a1d86de)) (q (w 0x14242858525006e 0x2a9e27185610ace 0x19bc55ac31d068d 0x2a442358221154e) (w 0x287441a841509c6 0x180c02d81bd0786 0x20a433c8a79107e 0x6f45408216943b))) (q (q (w 0x2a041838a5c9503 0x297611084590cf2 0x29742928323068d 0x138c1108ab50cde) (w 0x287422c841d1522 0x180c302805b0786 0x16ba50ec67914f2 0x1abc3c98a5d8b12)) (q (w 0x2a463428a818fc2 0x105441a8ab586e2 0x6f41e18665135e 0x207c414883f00b6) (w 0x275c3e24ab7943a 0x20d255cc63908ae 0x19bc26a84e3154a 0xfdc1b88347063a)))) (q (q (q (w 0x138c4d74aa59052 0x16c0de83c3083a 0x180c1108aa49577 0x1c7a552cab70cf2) (w 0x2ade18989a99352 0xb0455ec3950b12 0x2a94413820f1056 0x207c55d8415106a)) (q (w 0x20fc0f88829143a 0x1f643bd4a1d94f2 0x145c55fc7f3154b 0x2af43308a051583) (w 0x2a9c33f4ac38b12 0x138c17882bf0cde 0x9845618835082a 0xd0419b83e9042e))) (q (q (w 0xf0c33c8a1d05b6 0x16c0f881bd07ee 0xbc6278883f0c06 0x208250ec39b0765) (w 0x1f643a74aa78736 0x10cc563c795158b 0x1c7a565c5b31593 0x2b3e3f98acd8fb2)) (q (w 0x1a8a568c1311041 0x243808ad38fae 0x2b5e2f6883895ab 0x2b661078ac31055) (w 0x1a4256dc7d90de9 0x1aec3f68aa7954e 0x16241fb842d0e96 0x1fcc5534add906a))))) (q (q (q (q (w 0x2b4c3ad4aa78b12 0x314569c4570012 0x1474033806d09ba 0x1d3c3bd84310a2e) (w 0x2b742598aa70d62 0x20b441e882307ee 0x18e2036c8350b12 0x2b76348868d0732)) (q (w 0x208c004812f1041 0x18843414adf905a 0x2b7c013822e95c3 0x115c3ad86a50d46) (w 0x145c28e84dd018a 0x2a9c35886f50ef6 0x20f40f884b30856 0x2a9a013c589105a))) (q (q (w 0x2b8e0108433158a 0x11d435d87df0d01 0x1d6c56e84570fda 0x1a8c35086a50f8a) (w 0x13740628adf0d3e 0x2a9a062c82d107a 0x1472553c77b0d62 0x2b8c5538517018a)) (q (w 0x16241fb806d004e 0xd6c33f4027906a 0x1b616a866f0656 0x122c4188027104d) (w 0x2b6402d83c3083a 0x14c441a81f10bea 0x9e1fb8a7905e2 0x1a12062c9990b55)))) (q (q (q (w 0x266635782f18fc2 0x16d453cc9970d09 0x28465088300954f 0x1d6a56cc2c105c5) (w 0xb341804adf8fae 0xf3c3108ad695c7 0x1f7c27a86810792 0x145c3bb86bb0ed6)) (q (w 0x1d3256bc4d70b12 0x20ca572c76d0fc6 0x9c30183f715ae 0x2b9e1ca8a0e95af) (w 0x1d2c50bc6bb142d 0x2bae2c7882095d3 0xeca576c2cf04d1 0xd8c17f4aef872a))) (q (q (w 0x2bce32f831295e3 0x179257ac2c10625 0x276c3484af78396 0x163c57dc5b315f3) (w 0x1ab43554afd8736 0x1ab616880d48d57 0xf241e789fb1071 0x17bc327824e93f7)) (q (w 0x2a5257fc34103be 0xd5c17e4b018582 0xadc13482cf0cde 0x19841894b03849e) (w 0x1c6c3b68b0589ea 0x1d2c3a686bb0d5e 0x20a41ca89fb085a 0x20cc0f883f71602)))))) (q (q (q (q (q (w 0x19742f04b079056 0x1abc3b687a709ea 0x3c41bb83b09613 0x4dc31c8001051a) (w 0x1a8435f86c70f8a 0xc6c3ab87590d3a 0x160c33084db08ae 0x1a4434784f509fa)) (q (w 0x1fb4398876f1326 0x1aec35786b10e36 0x1a043ef87e10fca 0x195c1ca89fb0c42) (w 0x1fec58082bb1052 0x12b425984af096e 0x17d4107882b160e 0x20f4301860503e2))) (q (q (w 0x1b1e0138833105a 0x1a843e28aeb15b9 0x13d426c84570eb2 0x1fc4416883d0bea) (w 0x2b7607d801c93f7 0x207c16682ff021a 0xdc41bb882907d2 0x19ba575c30706c6)) (q (w 0x13a433e8b0785a6 0x18a4315846b04d2 0xf241e788390bda 0x12bc4fd4b0b907e) (w 0x1dbc3f086af0966 0x2bac34287e50d62 0x1abc3c98b0b0b6a 0x85c57586850fc2)))) (q (q (q (w 0x180c02d81bd0786 0x9c4198835082a 0x2082363cad70d8e 0x2b5e3f889fb9326) (w 0x1ac43f986390d1d 0x2adc189858d0e3e 0x13dc1e880f08e3f 0x1c7c33082c909ea)) (q (w 0x1a7435086bf0f8a 0xddc12a86fd0dfe 0x1a04342827506d2 0x1a861ca876d0fc2) (w 0x2c0435086af15ad 0x1b1c14382131056 0x20f441181f10bea 0x2772363c0271066))) (q (q (w 0x1dfa56bc9930b1e 0x2c363918b0b8f36 0x287a587c4d7155d 0x25e400e8a1f81f6) (w 0x2c4e16982689623 0x20d458ac4d71561 0xfdc3638831081e 0x5ea013c0271066)) (q (w 0xe5455b46c78182 0x2c663108652962f 0x2a5258dc6210ca9 0x2ada54ac2c103e2) (w 0x1c4258ec58f0742 0x10ec32c49fd93fa 0x16bc4f883ae963f 0x2c8e33084f49643))))) (q (q (q (q (w 0x1adc38b8371130d 0x135c28b47738ee6 0x2c9e14a8658964b 0xeba549ca930d09) (w 0x2ca617289f393e6 0x194a53cca790b5d 0x261213dc65904f6 0x14c43394aad955a)) (q (w 0x194c13d862e9657 0xa5411d821684f7 0x2cbe4ea8682965b 0x2cce1b88b31876a) (w 0x188410b833711ba 0x196432982a70476 0x107424d8b27037a 0x16c1e189350a8e))) (q (q (w 0xc5a593c6730c0a 0xb0428e8b35961a 0x196259bc5890256 0xf0c58f841d0936) (w 0x6f410b82951673 0x4944c14b3b80b6 0xa9c3108b309307 0x126c32c8b3d8ca6)) (q (w 0x2cf458f4b3f8c0a 0xdc459f841d0876 0x181402d83c31396 0x21a403a89829397) (w 0x2c6459949839172 0x2c6415386589633 0x108c20e849b1306 0xf0c59d83371396)))) (q (q (q (w 0x19cc593805b07ee 0x1e6c3a949cb8c0a 0x2c7e21986f91633 0x16c4e5823b1671) (w 0x236a4e5c6730c0a 0x83c1a088f11602 0x2bf44394b2783e2 0xa5459dc659095a)) (q (w 0x2a0a59ec1bd042e 0x1c4417181c30396 0xed431087310d5e 0x66a59fc3711666) (w 0xa0c0af8b4181ae 0x1abc13486cf013e 0x1f8433e856b0ac2 0x188423e868308d6))) (q (q (w 0xabc32c86551022 0x299c42a8b3f054e 0x1b5a5a1c371127e 0x2d160af86d78d72) (w 0x1bd40af82df0455 0xed439986b10da2 0xdc45a18b3b054e 0xc7419b866f11b6)) (q (w 0x6f41e18b3d0426 0x180c302805b03e2 0x249459388c300ea 0x103c20a8b2b0a3e) (w 0x272e01386731396 0x572593c0750865 0x2c7c1174b3b8232 0x272e4e58674963f)))))))) (q (q (q (q (q (q (q (w 0xf3c479840f11dd 0x2cf627b84fd09ae 0x13d25a1c73115dd 0x12b42da4b47879e) (w 0x1abc32c87931693 0x8ec58d86810fc2 0x1f925a5c6050cea 0x1a0427e8b4d93f2)) (q (w 0x17bc2f886210792 0x2cf659e88f6969f 0x2d4635286a30011 0x2d4e358876f09ed) (w 0x1a1417287e50cc2 0x1b3c0af4b5594d6 0x2a7a5acc6af16af 0x2d6e26b84f713a6))) (q (q (w 0x13f41178a970ed9 0x19f41344a97879e 0x195423e862b08d6 0x25d40af4b5d8cb2) (w 0x3a41b88b5496bf 0x272c5b1c02716c3 0x2d9e256865296cb 0x1f943408621085a)) (q (w 0x1dbc35786b10e9a 0x23241e784fd0eda 0x3525b4c1c3169e 0x2db633f8b6b8ad6) (w 0x85c337801d04c2 0xcdc17782f903ce 0x2dbe0de88cf1172 0x79c3378b6d0039)))) (q (q (q (w 0x98c13082ef05f2 0x6f410b834716db 0x1bdc1154b718cea 0x1b4c5ae86b5054e) (w 0xcdc33788e702be 0x1d45b88213063a 0x147c290841516de 0x2d3c33986750aaa)) (q (w 0x7c40de85a90786 0x13c4301860500b6 0x2d9401389cb1696 0x1d454b46b58846) (w 0x2d7619b88b911c2 0x195432c847d0c5d 0x98c5b9c29516df 0x2d745bac21704ae))) (q (q (w 0x7c40de86b50cea 0x272c5a5860500b6 0x2d5a35acb65004e 0x95c5b94b5780ea) (w 0x25745aec337042e 0x2da25b9c1bd11c2 0x13f43b686af16ae 0x2d3c33a8b73079e)) (q (w 0x16c1fb86b50386 0x272c5a586030c0a 0x22e235acb65004e 0x2d760de88cf16ba) (w 0x19741538b1b0bc1 0x1e9c37c84f50462 0x1d4c35786b70eda 0x2d7403a84310e9a))))) (q (q (q (q (w 0x1d4e0f88b73079e 0x11743d3c25b0cfd 0xfbc33788e703d2 0x2dc401c831d066e) (w 0x1a0431085ef0bda 0x13c43f08b1b837a 0x10bc256865896bb 0x2dc414a85f10792)) (q (w 0x6f41fb83c3042e 0x163c4344b6980b6 0x1d45b483370b5e 0x2d7435787930e9a) (w 0x19cc2aa851f0a42 0xfdc3a985a909e2 0x9c5a58b650846 0x16c30286031396))) (q (q (w 0x54c18c4b718786 0xcdc45d8b69072a 0x1c743a68b711172 0x147c2908b5d0d5e) (w 0x16a41e186730aaa 0x108c278860303e2 0x2d2c5b287530d6a 0x16c30280271396)) (q (w 0x237235ac67507ee 0xfdc46c840f162a 0x1d4c19b8b748ea7 0x2d2c5b286b50cea) (w 0x181402d81bd1396 0x2dc6037815c96d3 0x16245b9c58f10e9 0x1abc3c985af16eb)))) (q (q (q (w 0x18843408b778fc2 0x16a42aa84370bda 0x1dbc582443789e2 0x1ac438e83c9160b) (w 0xe543f286af0be2 0x23bc58d8b5d16da 0x10dc20785210a3e 0x2da43a98337042e)) (q (w 0x2d9435a86730cea 0xf0c4e584f11696 0x180c02d81f1037a 0x1ac438d8b04886f) (w 0x1ad63ef87e50d76 0x79c3a9c47907dd 0x1a0431085ef0cae 0x13c41e486b51397))) (q (q (w 0x1c6c08c8318960b 0x1f7c27486bb16da 0x1884314868108d6 0xe5458285ed0be2) (w 0x1b3c59d4b0584c6 0x1f8427486af16da 0x1884314868108d6 0x2c6e13185ed0be2)) (q (w 0x4642bf84d50a49 0x1dbc0ae85af09ea 0x1abc35886cf0f26 0x272c59dc7e10fca) (w 0x23bc03a8b1b0792 0x85c1a38b051176 0x272e27881f1037a 0x17bc32b80390ea5)))))) (q (q (q (q (q (w 0x2c162748aa08ea7 0x18ac314826908d6 0x1d4c2f64b1b8c32 0x84c18e8b1b1697) (w 0x272e27881bd1396 0xcdc13b803903d1 0x193c10b85ef0bda 0x19c40de89cb052a)) (q (w 0x2d7603a84309397 0x1a141b888b911b2 0x1abc358874d0fca 0x2d9627a876d0ede) (w 0x2da646c83cf11c1 0x1ac42bf87950b5d 0x10c426a874f0a4a 0x2da4191807516ca))) (q (q (w 0xfdc1a388b911b2 0x1e545a44b6d96c2 0x1d3c31086b10cae 0x1d459d84310d02) (w 0x1c143e54b3b87ee 0xdd45bcc3691693 0x22ec1ca8a7d0e3e 0x2cec5bdc883119a)) (q (w 0x2dfe310865696fb 0x16d43408b81895a 0x1ac43c987e51707 0x2e163b6876f0d5e) (w 0x29f438f82ab16f1 0x225c47783951516 0x19845bd8b7d125e 0x1c7e5c284f509aa)))) (q (q (q (w 0x1494366811902b1 0x2adc38d857f0d76 0x13cc59e83950626 0x2e0a279c4d50cc2) (w 0x1a7a545c7910fbe 0x18e400487c50fba 0x6dc093858d0c2a 0xc4c18c8a050d1e)) (q (w 0x23dc1e788ee967b 0x2de41ca8b3c96f3 0x2a2c35d871b0fda 0x13cc27b80db01ce) (w 0xa545c2871f0772 0x2db419b8217050e 0x6f42fa83c31396 0x180c302805b03e2))) (q (q (w 0x19c40138415081e 0x17c45b444f3886e 0xc4c33084f50792 0x2a2c1ca86bb0e36) (w 0x8dc11d88d3170a 0x2d84279820f0682 0x103c301860503e2 0x11d434044f3804e)) (q (w 0x1abc22b87e10e3f 0xecc35287310eb6 0xa3431b86a30b06 0x24347869104a6) (w 0x1aec07387ed167a 0xee45c28a8b09ee 0x6dc18c811d024e 0x2bc2129c3130cc2))))) (q (q (q (q (w 0x13dc342863781ae 0x17cc3b687e116d2 0x85c39882350d5e 0xa9c14a864f0766) (w 0xc4c15f866104a6 0x2d841e481f1037a 0xa9c1d94253860e 0x23024e5c72f1516)) (q (w 0x177c5bc822d041e 0x1ef431385db079e 0x163422b87570d3a 0xdd430984750b06) (w 0x1e6434286810b5e 0x1ac435b87e10dea 0x1cc439987370d5e 0x177e1dc81f10766))) (q (q (w 0x1adc3f087991705 0x2bc639887370d5e 0x3ec424807510a5 0x35c01a815f003a) (w 0x2cf616682ff05fa 0x2db65b48b79041e 0x1e5435886d10bda 0x6f432b84ad0b6a)) (q (w 0x6f45b64b7d8792 0x7450f884c96db 0x2cf60ef81e7167a 0x83c215822f1171) (w 0x70c59e88d311b2 0x1e4c2da8b6d0be2 0x1f8435786cf0de6 0xddc5be86210d02)))) (q (q (q (w 0xa9c57883af06c6 0x1aec38d82530bbe 0x7c40de85f51396 0xcaa129cb610792) (w 0x177e0de82131626 0x77c215822f1175 0x16d42ef88d311de 0x1f8435786f30f26)) (q (w 0x188429081c30d02 0x18ac33c85f10c32 0x103c30181f10bda 0x148433c4af18792) (w 0x2bc45b48b7912ee 0x2d841298389072a 0x180c302805b0786 0xc9458d4253881e))) (q (q (w 0x18ac0de82130bbe 0x3a446943258c32 0x2e1413484fd059e 0x23f4327862b1636) (w 0x17bc11a875295e3 0x6f41058af10bda 0x163c435475389e2 0x1f8435787930b5e)) (q (w 0x2d2c310868115e3 0xf0c3a98217052a 0x180c302805b037a 0x1d4e2788415081e) (w 0x2d2c14a8235042d 0x1ad434086210bde 0x6f41e18753072a 0x180c302805b03e2))))))) (q (q (q (q (q (q (w 0x1b23a9c4f1081e 0x741f7845d08be 0xc942f685ef0072 0x19e4290851f0ea6) (w 0x180c02d81bd0786 0x94c2788415081e 0x28ac21688d880db 0x1f843a7868506c6)) (q (w 0x1e4c3ca86af0d62 0x13f425680e90b6a 0x9a23a9cb850cae 0x19bc4bb861f06b6) (w 0x13f20f5c1eb059a 0x2e143a98a2b81ae 0x7ae13b81ea8ea7 0x201a589c2cd05f9))) (q (q (w 0x1a141b888d9096e 0x13f43b786b10fca 0x25c437a476f947a 0x1d425b82310b6a) (w 0x3a446c88b9100e 0xae413c8b130ede 0xd6c337476f854e 0x9a42ef82d312e3)) (q (w 0x239a2efc213037a 0x187c3378b61059a 0x1d4c0f5876f0bbe 0x6f41fb85210a3e) (w 0x103c301860503e2 0x1bea0f5c213041e 0x1d5411886fb8d72 0x1d459d8431054e)))) (q (q (q (w 0x1d4e1fb88d91172 0x2ba2392c6b90e49 0x1d44698431072a 0x1d4c45c866103d6) (w 0x18140f883f716ca 0x1b420788d904a6 0x1cc41d9475396c2 0x1db45c286af054e)) (q (w 0x1c6c189866109ea 0x234c1ca89cb0d76 0x18140f88753041e 0x2c0a3a9cb6104a6) (w 0x8f60de8235047a 0x25e43b7c2d10039 0x1a141b18ae985fe 0x21343c986af0fc2))) (q (q (w 0x12b406b80e30b6a 0x8f45c2865709fa 0x2e1211ec1bd11fa 0x198417e84f5046a) (w 0x1c6c1b18313057e 0x272c35a86bb0d0a 0x7c4105823d072a 0x23bc03a842e847b)) (q (w 0x1e54358874f151a 0x198438d85b516f6 0x195c27a86bb095a 0xa1c14a8b851516) (w 0x147c0f5823d042e 0xfdc1e187530cf2 0x16c0f881bd0bea 0x94c20786030c0a))))) (q (q (q (q (w 0x82c13441eb80da 0x10be2f088f6847b 0x25dc337835b074d 0x14842178213059a) (w 0x2382217c6030cf2 0x1ea4546842f0bc2 0x135432e86610e36 0x1f9427a86bb0d62)) (q (w 0x193c3408b851516 0x1b45b081eb0c42 0x18140f884f304a6 0x2862036c437004e) (w 0x1ae438c41eb81d2 0xf5c1e8892a84a7 0x13ce56a8254885f 0x2b8a35ac6210d01))) (q (q (w 0x2b1c2da46b9866e 0x1d3e5b088b88e33 0x13da3a9c70104a9 0x198434088e1969a) (w 0x1d6e3ad84569433 0x2a2e1bf837d04d1 0x1dba56ac34115d2 0x1dbe18282ff03ba)) (q (w 0x187c33383571421 0x1c443f186ce9423 0x2c0e4bf86f295d3 0xbfa59dc03505fd) (w 0x3a41734b3d84fa 0x1d463e6875096cb 0x1fb45024b698da6 0xcdc5894b6d8d76)))) (q (q (q (w 0x2df639983b296f7 0x2e1e03a80711009 0x57c5c4c9730b69 0x2e3619b89769717) (w 0x5725c7c1230631 0x2e4e18c8b91931e 0x225cac9e90d9d 0x2c4234dc69d0d36)) (q (w 0xe845c7469d8682 0x1abc3b684f69623 0xd456e4b978d9e 0xcdc5458b7b05fe) (w 0x3443374add859a 0x2e6e3e686f69733 0x2cd428d4b9d8da6 0x2e7e08c851c966b))) (q (q (w 0x2d925d0c58b10d1 0xe245c64b6584a6 0x162c5564ba38232 0x13dc5ca8158955b) (w 0x2e9e1fb8b14974b 0xe54546898d1395 0x1abc1538b429397 0x13dc310876d0cae)) (q (w 0x10ec4e586611432 0x16a41a086790aaa 0x2374278860503e2 0x10ee0368ba716c6) (w 0x272c3308b8509ed 0x23cc21d8217052a 0x181402d81f1037a 0xeba21dc06d174e)))))) (q (q (q (q (q (w 0x4645c6838906ee 0x1db6367873102b2 0x1abc3f083770d09 0x84c56e88570eda) (w 0x16c0de83c30876 0x2e9c5b188dd1296 0x2b7221dc02700da 0x85a3b6c1bd0426)) (q (w 0x2e0a4e5c1bd15aa 0x57436886b10f2a 0x1a8c4d08009024e 0xda412a87010d4a) (w 0x24243f082f106ea 0x57250cc949113e 0x26840048ad5824e 0x95438086a50d46))) (q (q (w 0x1cc4530837506d2 0x231450c86af0d9e 0x272c14382950416 0x38c42b876d11e6) (w 0x10ec06b80db01ce 0x25244a58b6311ba 0xf0c5d38909113e 0x1b4013860500b6)) (q (w 0x10ee3ec86d080db 0x2b760ac8a198e66 0xe4c18c4b438766 0x2e0e26b8ba496c7) (w 0x2e16095812310e9 0x2a7a596c1bd1659 0x4944354ba789ae 0x2eae2a3841c9753)))) (q (q (q (w 0xa4c31c838f1691 0xed25d6c68d0d22 0x1dda5d7c6bb0e5e 0x21aa503c3b5140e) (w 0x2ec635d8777130a 0x21ca58fc1cb163d 0x2e8c3484bb38b1e 0x16243bb87ed0a3a)) (q (w 0x2ed64c288669747 0x29d25dbc26b0bbd 0x180c02d83c30816 0x2ee62a3867894eb) (w 0xb44287802f0039 0x9e4180824f0cda 0x2eee510876f03b2 0x19bc0ee84e70039))) (q (q (w 0x2eec5768a210602 0x118c23289cb0af6 0x14c42a3841d08b2 0xd043b786791422) (w 0x2884301820f0416 0x272e1e181bd00b6 0x2bb633784d51561 0xbfc13e826906ae)) (q (w 0xfdc10b82cd0d72 0x233c301805b037a 0x1c8c5b188669777 0x2ed4095877f0d6e) (w 0x84c46288bb07ee 0x19e429888c51776 0x16c510802703e2 0x16a44e583c3037a))))) (q (q (q (q (w 0x146c33083168d6f 0xfdc56188c496c7 0x19bc15f8a7c976b 0x11fc1bb846b0ac2) (w 0x26bc285850d1092 0x6f41e1841509c6 0x233c301805b03e2 0x19c419b88bb176a)) (q (w 0x28840f884370d6e 0x272c1e181bd00b6 0x118c33f46b78b52 0x2ed602d83c3083a) (w 0x29ec5ddc3ed0be1 0x19bc2738bbd803a 0x181417682f7176a 0x98412b81bd0c06))) (q (q (w 0x107424d8459052a 0x16c1318a750786 0x2ed61688bbc85db 0x126c22c8a210602) (w 0x29ea5dec3c3083a 0x2efe00e8a7b83ce 0x126c22c866f09ce 0x2ef417983c3083a)) (q (w 0x98c14a8a7505da 0x16c302860304ae 0x198428d42ed837a 0x1c6c3bb8b6285e7) (w 0x98433f82ec96c7 0x29d41e1841d08c6 0xe12176c05b04c6 0x105429884e3135e)))) (q (q (q (w 0x16c0de83c305da 0xbb6131826104ae 0x158433782d10291 0x1434292847f08d6) (w 0x14c42718a5b0a16 0x16c5108603082a 0x98c10983c3037a 0x18143388b38977b)) (q (w 0xb445df4b3980b6 0x2ed25dfc2ff060a 0x17ac32b4bb585de 0x740f684e70a1a) (w 0x2ce45da830314f6 0x28843018605177e 0x95c2d489cb037a 0x126c22c82ed052a))) (q (q (w 0x29d41e18bbd083a 0x572176c05b04c6 0x1d41da8a759432 0x2ebc5d14a7b924e) (w 0x18bc32b82a714f6 0x139c08c801d03ce 0xd5c1a9866f171a 0x1164232849b04d2)) (q (w 0x14c42a38363083a 0x1ae433c82ff04fa 0xbb410b8337059a 0xf0c51089cb0d6e) (w 0x16c0de85a907ee 0xbb601386030c0a 0x2a4a35bcaad10e5 0x19e42908b8d0712))))))))) (q (q (q (q (q (q (q (q (w 0xe5454949cb866e 0x24d44e588f11443 0xddc01383f70d6e 0x1a7235bc06d05da) (w 0x1a760de820b1516 0x7c438d8b8f10e5 0x48c439471b872a 0x1aec36689cb82ba)) (q (w 0x103c49280750e36 0x7c41fb8ac3126a 0x23c434e88c3004e 0x24fc35b88550eda) (w 0xbb403683c300b6 0x1a760e18a8285db 0x57a35bc3710d05 0x2684368871b81ca))) (q (q (w 0x1e5435186b10012 0x124438085b30d4a 0x2cfc1558bad04aa 0x1a44346838f0732) (w 0x24f4482889b0bea 0x1a961538b808d47 0x1f7c1da85b30d06 0x1a8a368c72f0f22)) (q (w 0x147433084df0252 0x1aec3bb87ed0a2e 0x230c1b885890da2 0xfdc59b88f1041e) (w 0x9c301860503e2 0x1a8e03682ed11b6 0x2d2c2568b1f1271 0x24941fb83c30cae)))) (q (q (q (w 0x1db60e5822e8e03 0x24e4192831d1635 0x1bcc0ae81190eda 0x1a0c3f086af0d9e) (w 0x1d40f881bd0c42 0x8aa192c21306e2 0x1ac437a876d0d3a 0x1c0415383b50e66)) (q (w 0xdc458088f1064a 0x18140f883c300ea 0xbb446d80270c06 0x24d42078925082a) (w 0x23c2115c06d0d46 0x8ac461820f1602 0xbb403681f111b6 0x4642bf85248457))) (q (q (w 0x1b3c3c981590b5e 0x38434287e10d5e 0x23f41b889af109a 0x6f41e18b0109c6) (w 0x1054298805b03e2 0x29da192c22b004e 0x6f41e1841d0a8e 0x2ec4368469d80b6)) (q (w 0x2a54479858906e2 0x9c30283f7064a 0x1a8e2c5886a864b 0x1b6237ac731075d) (w 0x14c455d46d98fb6 0x16ca380c69d081e 0x5724d0c51d13b2 0x198455849af96d2))))) (q (q (q (q (w 0xfb42884a6794ce 0x14942bf8a7894ef 0x14c427186790646 0x29ee1b883250456) (w 0x11343f0805d16b1 0x143423d80d70d0a 0x2a0e33283dd0a12 0x1c4424886af13e9)) (q (w 0x1fb41758bad0d1a 0x1b4442d86bb0396 0x162413580d707c2 0x1584134850b0a12) (w 0x151c541846b0cfa 0x215c422885f1092 0x6f41e1869d083a 0x199430f837100b6))) (q (q (w 0x67c11488668d3b 0x57c1d783b505d6 0x1b3c398871302b2 0x1f843f286af0d62) (w 0x67e1b8868514f2 0x199430f87a70bbd 0xc94107819e8453 0x66c421419f804e)) (q (w 0x21c403a88668d63 0x18ba389c39b0e23 0x187c32b867f04b6 0x57438983ae8f4f) (w 0x1f8435786cf0e62 0x1c4e1b881190d0a 0xfb41af80d50039 0x199430f87a70cfe)))) (q (q (q (w 0x1cc41da82a70cce 0x143434287e10d5e 0x35c38982290ce2 0x118c24d840b033e) (w 0xf0c332869d08b2 0x181402d81bd0bea 0x84c107822b0c06 0x29ec1b88027064a)) (q (w 0x8a62c78690833f 0x2eda333c8750736 0x4643378bad063a 0x147426a887d10c6) (w 0x199c2c48a9f130a 0x17d41fb87770fda 0x199e24584650c06 0xa9c34ecae10cad))) (q (q (w 0x1aec39787df076a 0x126c1b886050cce 0x57c03a89268ccf 0x199a357c0e114ce) (w 0x10541fb86af033e 0x1b3c19280270816 0x188434187e10fc6 0x181424d82a70cae)) (q (w 0x1a0c54088c506e2 0xed415386570c42 0x181424d841506e2 0x1abe4cc87308ccf) (w 0x2312333c3710cce 0xb5433746bb8b12 0x1fdc5d6471389ce 0x1e6453c879b06ea)))))) (q (q (q (q (q (w 0x23623d3c5890b5e 0xfdc33388dd1306 0x102c20a82ed004e 0x237456188d28ccf) (w 0x7c4333820f064a 0x10dc20a82ed07ee 0x19cc5958baa886f 0x2d143ce46678786)) (q (w 0x15fc52d85af01ae 0xc8c45c852500ea 0x107429884e30676 0x1f86473805b0786) (w 0x234c3f6c3771441 0x239c380884b0fc2 0x14c433c8a2914f6 0xbb401383c3083a))) (q (q (w 0x16c115843700da 0x1e445d085ae80db 0x23740958b630fde 0xfdc0f8832511a6) (w 0x1b420782ed004e 0x201c268869c864b 0x1fa41da82a7055e 0x16bc3cc879b0e6e)) (q (w 0x1c0442583771742 0x181446e88e71172 0xcec207843705da 0x1b42a38679064a) (w 0x299c539469d8456 0xbb430183c307ee 0x151c21b8027081e 0x9e34e822b00da)))) (q (q (q (w 0x9c0cf8aed10ad 0x103c30183f70e02 0x10dc3338325063a 0x1b42a3867900b6) (w 0x252a013c69d0456 0xfdc013861f15da 0xc9418e840f0c06 0x8ac03685470cf2)) (q (w 0x1b629f8678804f 0x152c33c419f867a 0xbb62a986788457 0xb0458b4325867a) (w 0x199e3f786f0886f 0x299234ec3a11385 0x2bd2380c37b01da 0x27cc17147998726))) (q (q (w 0x1a42403c3710fc3 0xdec53c49838736 0x19e429f8874930b 0x21aa4f9c027067a) (w 0x16244f98a299602 0x10dc4354a5b83e2 0x2d22532c1f1086f 0xa4c33186390372)) (q (w 0x9d41b582dd0922 0x16ac34686910c26 0x1fcc3e986810d0a 0x1f643cd87df0f22) (w 0x1ddc3bd877f0fde 0x1dde26b8ba716b6 0x296c3bb89f314c9 0x21ca3bdc3f70bea))))) (q (q (q (q (w 0x27ce013833d0456 0x299252dc3450455 0x14924f9c77b13e6 0x252c2a58a6589c6) (w 0x10541884a67927e 0x152c43a83118786 0x21cc013805b037a 0x27cc2bf858914ce)) (q (w 0x10da3bdc0270ef6 0x23ca21bc1f10b12 0x10de0f884371602 0x10dc20a84e305b1) (w 0xcf41a2821704c2 0xf0c0de854b0456 0x9c2d4860300b6 0x28a216cc77b05b6))) (q (q (w 0x19ba21bc1f1067a 0x1dda1aec35f06ba 0x19e429f88750b12 0x17d416c8873086e) (w 0xb6643f802707ee 0xe6c34889b70da1 0xb64302858f06e2 0xb041c9896a85b3)) (q (w 0x10de552851686bf 0x1b4622b89d70f11 0x5da1aac3550701 0xabc1da43818126) (w 0x1dee586851a8eef 0xcf433c431b8636 0x25ae1a186788f13 0x1f8c3f8899310d1)))) (q (q (q (w 0xd1410b82870d42 0x6f40f8833d07d2 0x2394443815100b6 0x14fc4b588d90cf2) (w 0x19bc15f8b1c8d43 0xc441f4816110d2 0x1a8446d822b09c6 0x14fc20a896b11ce)) (q (w 0x17d40de81f1081e 0x16a4301805b0786 0x58616c802702a2 0x2372188cba1161d) (w 0x7c41f483431586 0xb64013815107ee 0xfdc188460382c2 0x9c301822b11b6))) (q (q (w 0xb6616c816111ba 0x1e9a188c27d0709 0xf0c20e848b0bea 0x24f40b0893500b6) (w 0x154c301822b1136 0x122e01382d912d6 0x85c0f18295177d 0xbfc16882cd003a)) (q (w 0x78e0de876f060a 0x1f8c3c98b730b5d 0x34427742f185e2 0x122c58a82f08d43) (w 0x116424d81e306c6 0x25ac2a9841d08ca 0x58430182d9136a 0x16c1e183f7037a))))))) (q (q (q (q (q (q (w 0xe1a013c0270c0a 0x19d20b0c38304b6 0x162450241e3868a 0xbc62a5867285b3) (w 0xb921c1c5510ce5 0x283418c438793ca 0x1534339448b8766 0x1dbe19b86748c07)) (q (w 0x1e9e2f884810bdd 0x13d24dac55112d5 0x5724ebc689169a 0x1bde37b87cd0da6) (w 0x2b741da49f38462 0x299e1c988769453 0x19e2539c4e30a19 0x166c4c14a7b8aaa))) (q (q (w 0x2a0e1bd8b549307 0x19e254ac65f0bc5 0x2e445c74aad8a62 0x8c255dc3950246) (w 0x1a843374add80ea 0x187c234861d123e 0x6400a814a8d43 0xfec2cd851c95db)) (q (w 0x2c5e29b8676961f 0x19da58dc7d90fe5 0x1a5c33a4b1f8a86 0x95c12d83a6966f) (w 0x2cfe2eb860a9673 0x2d16006800b0295 0xbfc16882cd0299 0x2bb40f781ed04fa)))) (q (q (q (w 0x2b9421a4aed968a 0x29a653487a89693 0xd4c1c24b4b8d06 0x2d6e2d1852296b3) (w 0x2cee1668b3b16f5 0x2d8e27485a10a45 0x2da60a284eb0a4d 0x149a5b9c1451245)) (q (w 0x13da2dcc52b0b72 0x55a5c0c97d13a6 0x282c3d84b91972e 0x2e5e2a686789417) (w 0x38c470c8e10d09 0xb3c0f682fc9743 0x282c2fe4ba384b6 0x16402d832c9417))) (q (q (w 0x18cc31a8a1a974f 0x2ebe32e86009757 0x18225d8c98b0861 0x1340ba4bb58bae) (w 0x26cc4e9851a976f 0x25ea5dec4d707f6 0x1ee43004bbf8b36 0x1dfe3bf865f0f36)) (q (w 0xba6076837b05d1 0xc6e28d877f0635 0x178a3bfc7d90f51 0x18940e3868714d2) (w 0x1ea658d87b48d0f 0x17223dbc7cd0f6d 0x1ec22e4c5a10ade 0x22c54c46678cce))))) (q (q (q (q (w 0x1ee65a585e88f63 0xba63b8871505d1 0x19ea3d5c7cd0f55 0xd4c1884a998d2e) (w 0xca2188c30105fe 0x2ebc28d4b1b8426 0x2f061fb86009697 0x251a532c52d14c9)) (q (w 0x28ba5e1c93b09ae 0x13c3054a2f852e 0x2f1e085850c978b 0xc025e4c66b05f9) (w 0x138c5e34bcb8cd6 0x1aae3558008979b 0x10d25e7c5a10a51 0x8541964bd180e6))) (q (q (w 0x2f561fd831a97a7 0x26f25ebc353074d 0x9841c249bd8736 0x2f6e0f3830097b3) (w 0xcb25eec2a10651 0x2f7e1668977053a 0x17fa5f0ca430d25 0x2f7c5eb4be38ba6)) (q (w 0x2cf41804bd792ee 0x2f961ab866e967b 0x1ce25f3c3771379 0x134c05e47398e76) (w 0xfec2e9860097d3 0x260c55f851897d7 0x2f5c17f4bed8b36 0x135c5d04bef859a)))) (q (q (q (w 0x2fc6065866e9743 0x5360a780130299 0x53e009800b022d 0x1ed25f9c0570651) (w 0xf7c2f647b58fb2 0x175c30347d98c52 0x2e0626b8b8097eb 0x2fde28b83fb12c9)) (q (w 0x10de3f9859b086d 0x1a42372c73b0dc9 0x104c5044a87950e 0x2fee1bb884c97f3) (w 0x214a5fec37710b9 0x2b7c39f4bff86ee 0x291256fc3db08ae 0x1a42600c9830736))) (q (q (w 0x9fc0f64c038b36 0x872018c1bb0062 0x6f410c421d837a 0x19fe30f867e8433) (w 0x1082320c61b0c81 0xf0c20f44218786 0x17661e385d8883f 0x13ba20ec3c30839)) (q (w 0xf041fa44ef878a 0xfbe1e083ee87eb 0xfca1f8c3c107e1 0x14d44e243f38782) (w 0x85e0de8216938b 0x86a10fc1bd043d 0x1864317421b837a 0x7b60dd81ec8c5f)))))) (q (q (q (q (q (w 0x7ba0f4c1bb03d1 0x186c52b41ef8376 0x2f362998bcc94af 0x189a517c1bb145d) (w 0x6d410046278c26 0x8160da82048403 0xb2a101c1b50405 0xee41ed42cb836e)) (q (w 0x101e1dd840687b7 0x74a202c3bb0809 0xee41ec41d38366 0x18e630a863887b3) (w 0x7522eac6170ba9 0x6cc0eb41d58366 0x30160408a5483af 0x19e259dc3371675))) (q (q (w 0x14ec33c4c078676 0x2c3e0928b0e9813 0x2e8a541c0ed1505 0xf0c51f4ba384ca) (w 0x2eae30a8baa947f 0x22575c82f15d5 0x1a7c00446a98d52 0x2635380088d3f)) (q (w 0x952014c6b30051 0x1bfc12a46a78dfa 0xb2e38682ca84ab 0xd42359c72706a1) (w 0x1cac1a846fd8e52 0x1bfe3ab845686a3 0x115a386c75908ad 0x1d7c22b47278eba)))) (q (q (q (w 0x115e3b084568e53 0x156a395c7830ab5 0x1e1c2ad47578f0a 0x1d663cf85d48ab7) (w 0x17523aec7a30ba9 0x1f4433145d58f42 0x1d863ea86628ebf 0x1b8a331c7d30cc5)) (q (w 0x1fbc39546e38fde 0x1ace3f186b28e57 0x1d7a3abc7e30ead 0x1f34014475f8fc6) (w 0x1b563cd86d48053 0x1b822adc79b0ab5 0x1cec1a846e18e76 0x1a9e3ed86a686a3))) (q (q (w 0x1a7a37fc7db0dfd 0x1f7412a469f8fba 0x1c363ee870c84ab 0x1ba2360c7d70d81) (w 0x1f5c39f46e98fae 0x1cfe3eb87448e77 0x1d62165c7d70595 0x1f1c00447458fae)) (q (w 0x1c9e3e387268013 0x1b1235ec78d0d79 0x1e3436e46c58f1a 0x1d063c687408dbb) (w 0x1d9a3a3c78d0e8d 0x1e343c547598f1a 0x1aa63c686a88ecf 0x1b7a394c78d0e51))))) (q (q (q (q (w 0x247c00e46df8e5a 0x1186230801c8e5b 0x721e2c3c50039 0x224400e43c18782) (w 0x1e1648e801c8f07 0x721dbc3b70039 0xf1c00e43c38786 0x116e22d801c878f)) (q (w 0x72233c4670039 0x244c00e4787917e 0x1e36481801c8f17 0x723cdc9070039) (w 0x23b400e479f9216 0x1e8e48b801c8f43 0x723e3c82f0039 0x235c00e47cd921e))) (q (q (w 0x1f4e406801c8fa3 0x11aa00ec8510039 0x2254235401b8036 0x46008846a8fab) (w 0x1f5200bc01708d5 0x22cc396446b9166 0x17660e085d88e5b 0x1e123c1c1b10f05)) (q (w 0x224c1db47859162 0xf1e0e083c6876f 0x17523aec1b90eb9 0x6e43a245d58372) (w 0x1e1e44287868e8b 0x1e323c5c8a90f15 0x22743cd478d9132 0x1e7e450879e8f37)))) (q (q (q (w 0x1e8a3d0c88d0f41 0x20943e347a3915a 0x1f3645287cc8f8f 0x1f4a3e8c8890fa1) (w 0x211c00e47d39006 0x1f564128aea803b 0x1f5e0e58a2705c5 0x13ca3edc07f17f1)) (q (w 0x11323eec2c50586 0x1fbe26687e387c2 0x1f5e518897f0fad 0x4400b801b1245) (w 0xf94226480392d2 0x4ec491480d899a 0x4c418a482f827e 0x83c30548478726))) (q (q (w 0x2246392831490a3 0x18ac1c248958ff2 0x22c618085ef059e 0x22fe0ef8bcb060a) (w 0x235e46c83fb11c5 0x147426f83fd16a1 0xb0442348ed8a32 0xb340ee83009207)) (q (w 0x294c10683c4920f 0x243e27383c09217 0x244e438839311dd 0xe4c16083871361) (w 0x245e4d5897c870f 0x220248ec20f0c11 0xd417e491f8246 0x294e5d182cf144f)))))))) (q (q (q (q (q (q (q (w 0x2b4a575c73d07b1 0x13f2569c4db09b2 0x38c51e4ba381c6 0x302e5ca84fc97f3) (w 0x303e0718c0d82be 0x179238cc7190869 0x35c32e83050386 0x27a44bf84fd09ea)) (q (w 0x27a452382e49823 0x7ec2794a479462 0x4745a84c1383ea 0x305e2c18690982b) (w 0x5f260cc0fb0f35 0x7e45f140c38186 0x16162c285ae82fb 0x1b5c0ae830f0461))) (q (q (w 0x243654c1b8df6 0x49c35541398272 0x57c0ae80e701b6 0x47406d8158983b) (w 0x1a403186aa983f 0x307e60f8c1d1843 0x305c611c9db0b5d 0x47418a4c258b06)) (q (w 0x7cc38286ab058e 0x8c40e681c703ee 0xb2418a4c278466 0x309a615c11d1853) (w 0x16ba610cc2b1842 0x46c0ac4c278b06 0x26dc3484c2d81b6 0x2be657c85ae985f)))) (q (q (q (w 0x13dc618c6610629 0x1b3c36689e9131a 0x2202619c12302b2 0x163c4404c358736) (w 0x30e600486c2986f 0x142a61dc1f90c01 0x30d41d94c3d8222 0x3106089850a987f)) (q (w 0x10d2621c7390769 0x2f2622c075079e 0x572043c09d010e 0x3052623c0630242) (w 0x1d40ae4c15824e 0x214c207885c9893 0x3136113815c9897 0x682627c9b70d99))) (q (q (w 0x1a0a0d0c7f90dca 0x14bc2854c518c26 0x2dca62ac11118a7 0xa343474b73828e) (w 0xee427a4c578516 0x942f44c59877a 0x1d8e37f876298b7 0x103c2914c5d8972)) (q (w 0xeec1dc8b5c98bf 0x318e30b85e298c3 0xb2e1a782cb0ea5 0x18021a7c6390d1d) (w 0x7341174c658cbe 0x31a6309868098cf 0x8ba635c5d30ebd 0x1a22636c1b50366))))) (q (q (q (q (w 0xf54584468984de 0xda43424c6f8c46 0x30e661c80f498e3 0x2f8a639c0450c01) (w 0x57a63ac28d0512 0x31ca63bc06901ce 0x174c2f04c738086 0x316e0e68c5a98f3)) (q (w 0x1a32629c4e318a5 0xe3c3484c7b8c2a 0x31fe268844698fb 0x1a32640c363075d) (w 0x12462c685b30922 0xeba631c61318c5 0x138c62a4c83871e 0x321624985b298ab))) (q (q (w 0x210a643c0390781 0x3156438887318aa 0x314e4788c5311dd 0x32261b4838d075d) (w 0x21e2645c4b70869 0x18c56a4c8d8246 0x323e011822e95ab 0x1a22648c6270d01)) (q (w 0x1a4119468984e2 0x14bc4fb4c93839a 0x4446294c9589c6 0x562629c84d11e2) (w 0x6ec6434c978daa 0x32662bf8528990f 0x326e23784711611 0xeca64ec58d0d21)))) (q (q (q (w 0x185c2f04c9f872e 0x6c1e14ca18c26 0x329623886809947 0x329e39487c10c4d) (w 0x13ca654c7cb0c71 0x322463b8c47185a 0xaac15487390dae 0x32942478a1a9957)) (q (w 0x16d42d7858518e2 0xaa4655879d0fd6 0xdd42794cab8556 0x311c6168397195b) (w 0xecc1da8c8918ee 0x16bc3ce87390dae 0x25ce4b9815c995f 0x1c0a641c3691905))) (q (q (w 0x1822658c2a90556 0x1e7a659c63d0426 0x252c00d8011002e 0x16cc5638434996b) (w 0x32de39c8c82958f 0x32e663889d51911 0x275663889d51905 0x32ee1d98a9b0461)) (q (w 0x1a4265ec3630d09 0x1ce44db8c3f0756 0x16bc53c879d0f22 0x319c5a84c3f986e) (w 0xe2c08e830f0ea6 0x1bec1d78ad502ba 0x1a143f587390dae 0x7cc1c88cba98cf)))))) (q (q (q (q (q (w 0x1a462d8028997f 0x2d442378473039a 0x27bc6158ad50b6a 0x1fa439286d70efe) (w 0x1a043f587e50fce 0xaac3a98a1b0c46 0x188c22b40298552 0x265456d86811842)) (q (w 0x1cbc3988733131a 0x16342c180290766 0x2812014c9d5072a 0xa60148c219846) (w 0x316e20881470a4d 0x16d2660c739075d 0x7ec3004ac99592 0x31f663e8a1a9987))) (q (q (w 0xeba662c4d909e9 0x57a663c43b0e66 0x26dc3494cc99432 0x2f865f083b29997) (w 0x33361d98c2f0e5d 0x10d2333c6670461 0x8ba667c6d30ea2 0x174c0fc85e51606)) (q (w 0x1af43e4863899a3 0x7e40f980a70d2a 0x26dc0d28b110082 0x57436686e3131a) (w 0x1782020c3a10246 0x188c237868114d2 0x5f424b8600814f 0x317a34ac1f90ba6)))) (q (q (q (w 0x1c0a35ec52f09c6 0x103c22547c9873e 0x2c44567899299a7 0x35c2ae850a99ab) (w 0x1b5c31d81550b4e 0x264c0f887f90c1a 0x32ba66bc5a919aa 0x32be2c78cab9956)) (q (w 0x88455689250e22 0x1d4480892f112e 0x11fc1f84cd9866e 0x3fc66dc50b0a1a) (w 0x1640a48cdd801a 0x138c29885250a46 0xecc1138b1099bf 0x30aa113c7390e4a))) (q (q (w 0x2d4460f898f931e 0x1fe260fc75b08ae 0x1c444898993044e 0x336403a88ef0442) (w 0xcdc5564711987e 0x225c65788709227 0x244c4928901125e 0x244c5d94cd991de)) (q (w 0x1ae406b8c0c99c3 0x1b4c5cd822f0386 0xca408c81f102ba 0xf3c19b82cd12ee) (w 0x33961b18a9299c7 0xb3460680d705fe 0xf3c6718389066e 0x294c1d34ce199c2))))) (q (q (q (q (w 0x2e345ef8bef17ae 0x4644ba815c94a7 0x7b24bac33712ee 0x338e19b8b131676) (w 0x1484673c63d0c19 0x46453a4ce98cf2 0xd8c5eb83af19d7 0x25d41c48b3919c6)) (q (w 0x33844bac3370442 0x229c4ad8cae97af 0x33241d94ce19222 0x3386670893899db) (w 0x244e5eb88791226 0x32ba5cecb9d045d 0x2f5e47d88eb1116 0x311c6168c7716a1))) (q (q (w 0x337c65788f0988f 0x23ac445815110d6 0x1c4466c891311f6 0x18943dc4913987e) (w 0x29e23dcc1c706ea 0x15fc4ba4cd98b1e 0x33be00b8c8692eb 0x444678cbfb14f1)) (q (w 0x5242934cf38a1a 0x169c1f884a10016 0x444285855d08fe 0x15fc2d48cf319e2) (w 0x14c40a884e319ba 0x222c2bf8caa99e7 0x23c443588fb11d6 0x30fc489897519e6)))) (q (q (q (w 0xc1c66f49138e22 0x26dc114497582a2 0x48c0ae86cd0453 0x1c943dd4cab8726) (w 0x33ce1bb8a9299bf 0x21ca5e0cbc10a55 0x2cbc1d74cab9956 0x16342c1872899eb)) (q (w 0x32fe1548cbe99ef 0x33e62c685830eb5 0x30545a8898f02b9 0x30fc4ba8caa931f) (w 0x21c24bac9130e22 0x32140d24cab8b1e 0x1b3421d86e30f2a 0x2df23cac12302ba))) (q (q (w 0x574020843b055e 0x21c4020c1230f2a 0x1c0a3cac3951956 0x36c07386a90f72) (w 0x1ca2642c3cf181a 0xeac6284cab998a 0x1ebc3d58c1b0fce 0xda463343ab9942)) (q (w 0xaac60dccbf190a 0x31465c981271976 0x314250bca170de1 0x27a462c4c51872a) (w 0x101a633cc610e9a 0x3074218874917c6 0x1eb436b8a511632 0x185465087af0f4a))))))) (q (q (q (q (q (w 0x49c1e78c5108aa 0x115663383951726 0x6e46368b030bc9 0x71c1194b038366) (w 0x1d0c3a382551962 0x311421884af080e 0x5743698b9b0ea2 0xf3c581838b061e)) (q (w 0xc3e0fb81f303f2 0x2c0c64282511835 0x39c60f4251879e 0x1c6460684af0966) (w 0x1d445ae4747984a 0x7dc0f982509633 0x9461e78b0308aa 0x25fc1d982230bc9))) (q (q (w 0x31843aa874d0e72 0x11541878251077e 0x1a3a128c3cf1606 0x32841d587a5136e) (w 0x1e541e782510c2a 0xc3e5ce815c84a3 0xeae1ca8c8d1725 0x16cc24b8ccb0f21)) (q (w 0x307c67c84af1596 0x309421783cb131e 0x2444453895b0e8e 0xeac0fb83951256) (w 0x244c388897504a2 0x138c298850a84a3 0x10be2bf8c208757 0x16ba128c2511226)))) (q (q (q (w 0x199c300445593e2 0xbf2333c5d303f2 0x182a388c1bf0376 0x26623a3c52b0cd2) (w 0x723cacc1106c6 0x328a489c1110226 0x18ba4bac4090822 0x2cc32b83030502)) (q (w 0xa443c418f831e 0x21ac431887d10da 0xc40c9498f866e 0xad405c49f18606) (w 0x63c4f88a8b0322 0x1ec3d082d1019a 0x112c2d384a70952 0x15e44ba85230a4e))) (q (q (w 0x314c44681110ae2 0x13c4211884d11fa 0x63e26884e31392 0x124c25c87590e05) (w 0x16c416386230c4a 0xc540d28c690d02 0x1c94372899513de 0x7cc3fc87f10fee)) (q (w 0x163c66a897b036a 0x108c0c8c3a10246 0x89c66b86bc834b 0x7e43fc885d1896) (w 0x163c2118cd512f6 0x124e1d0812309c6 0x148c4ac822719ad 0x25ec4ba81f90ff2))))) (q (q (q (q (w 0x25741ee857119aa 0x69428683ab1152 0x48c1d084930222 0x163c11085a9031e) (w 0x63e271853b1392 0x63c40b81911011 0x2f5c478418f8846 0x6440d28ce08323)) (q (w 0x9444c78337031e 0x5c1e0418f987e 0x15c42bc850d0036 0x23f4629888d0222) (w 0x69627184f1109a 0x89e397898d0629 0x8a2254c39b19e5 0x12a44c746e58726))) (q (q (w 0x27220c7cc3f031e 0x1ec225481789c6 0x11224f8c411131f 0x244a581ca2d07ea) (w 0x15c4235491381fe 0x85a5cec01d0786 0x2f5e30586070542 0x112a5bec43b16f9)) (q (w 0x1ee03d8c1b89a2 0x149c225804b0129 0x5440d28409097e 0x205c27184230442) (w 0x21ac0c884a90a76 0x2b461f833704a2 0x12fc2d34191831e 0x696291844b0aba)))) (q (q (q (w 0x21744b185710035 0x199c66a8878983b 0x2e741578c1d03f2 0x6941fb840f0812) (w 0x25428683ab07ba 0x8842d481511226 0x205c271806f015a 0x4442494b9d8a76)) (q (w 0x12c0d283ab18aa 0x16a45ce84110a4e 0x138c278853b0846 0x18742ec41a58fda) (w 0x176604a8b028927 0x2e76225802f0885 0x14a427485a7097e 0x176400681490a4e))) (w 0xbb3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(19,1121523314164293729),(20,262473817284411505779656638489),(24,125355601207437),(32,240188779665768702777594421256),(54,136903627571353),(61,972888033719361671),(67,62871559003799854209179781),(83,55531914534989),(97,10404368998033204142103),(98,59380138229840),(154,118476722705714804257079302),(156,1744450650320982405170890815881220),(166,117659959230615),(167,954848893111279751),(176,12685050012),(190,13208364209366676987945),(193,66498963579883003948712076),(199,4624921759768970885605907711074320),(200,4624921759768970885605908583620633),(207,136903627563161),(208,14130629332913430413334),(210,338959124812380067708944174518227244883985),(233,10773132750418941878276),(234,10773348923201055662084),(235,10773348927599370608644),(241,140754199847065),(244,810742502202318980),(245,11363577185613537116185),(246,1026915284316102788),(247,1026919682362613892),(256,10846928735012546469894),(257,10847144907794660253702),(258,10847144912193109417990),(267,819750800968704134),(268,1035927981531660455),(269,1035923583082487942),(270,1035927981128999046),(271,1035927981531652230),(275,1445689568937787414),(276,227055661203487),(277,136903493353625),(286,70730683680981960566825122),(296,564565645056450526020601454617),(297,3547445),(298,14499618255385133416482),(317,9445804951108767580364),(357,2150091414754444278743078294274066),(364,210013231177783),(372,15643221817860978671645),(374,136902688047257),(376,140754200207513),(377,1540278906014556182),(391,1512804170622910513160),(392,7047484998006233858196),(397,255041945254946268964603609110),(402,136902688039065),(423,14094960845858043052078),(424,15975159623998677336090),(426,103915929829531),(430,124258908332187),(431,270246217769074719),(448,65289410679062857581273236),(449,140754200305817),(451,3210003715043230998548),(469,1121517267924459668),(475,80273342496835),(480,887298196832829572),(481,896305396087570564),(482,950348591616016516),(483,124804368744580),(492,11953868503918762827780),(493,11953940561512800755716),(500,1121498015665127448),(503,954875284611965060),(504,1026932878649892996),(505,1026937276696404100),(506,1026937276964839556),(514,12027736546106405347334),(515,12027736550504854511622),(526,963883583378350214),(527,1035941177416278150),(528,1035945575865442438),(535,14966071351),(539,1724926491542208543),(541,3449113),(554,21542740062),(555,15053020595190753755202),(557,923326993851793540),(560,932334193106534532),(563,986377388634980484),(565,119860593524899),(581,279253416688271382),(584,210030344020047),(585,15436906723),(596,253981),(631,981902380739747986),(633,2150098843603384418178676142686212),(685,1932095923296026650),(706,193520556793887),(732,8302003222551192674454),(740,77379554476576516559077533),(746,1819510331262394434),(748,2542589881526769328203181229441383726195015814),(751,4746655843864697994391114873102486),(769,140754200305865),(787,1639370194458083372),(791,130307430383788),(795,828761849184362517),(796,1648378493358686254),(800,131407076245678),(817,235302065684530),(819,31133566412661804285370376),(831,16846110906),(835,454917442461081641),(836,25501769773),(842,13208332683068297371689),(845,14351864145614343290884),(846,47834460512287),(847,14499438098204019703812),(848,1058463574404776087),(849,819708464871432246),(850,130849199235121),(851,14352044302795457003554),(852,14942159955973048942596),(853,15089733908562725355524),(854,7748447747163028619411),(855,2629692),(856,66497856748212035271245852),(857,15384863813639971684378),(858,3113197),(859,25502253109),(860,1121496924677243028),(861,963862685744357416),(862,1040453574143418569),(864,3252501),(866,3318037),(867,10404224882845128286229),(868,3252503),(872,12950091770787864870978),(874,3514649),(875,3547417),(876,3186971),(878,3318043),(879,3350811),(880,3547421),(881,3383583),(882,227055661146143),(884,3252517),(890,27917795388),(891,163279154626568),(893,3547433),(894,15495544278082228994074),(895,14352044320389790793794),(896,46732801359901),(897,14905446625006743552034),(898,15089914065743839068194),(902,14499618272979467206722),(904,103366442524835),(905,1126024165952250003),(908,436893149219553288),(909,1261037034399662085),(911,25501999173),(914,3547447),(915,14794766178158820032578),(916,14942340130748496445506),(917,1860038329258098714),(918,129202415255684),(924,3547457),(925,3252549),(927,3252551),(928,3318085),(930,1787985133870800962),(931,8523395679381877997718),(935,810740297608003609),(936,3481929),(937,14610298719827390726178),(939,1878052727767580698),(940,3318097),(941,14610298737421724516418),(942,1837524729771876418),(943,229254751731762),(944,237501088940082),(945,12433582936723997425730),(947,3318111),(950,10920927384338228887560),(951,140754199961781),(953,1535774205868941337),(955,175925887311889),(957,1400667318371532822),(959,3449189),(961,80273342496803),(962,80273342496875),(963,756685010740740136),(964,136903694672025),(965,1026900988382969956),(966,900800198816596040),(970,15385413319317783224388),(972,1396146124611698719),(973,954843394345042004),(975,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(979,125909249663140),(980,3137895),(981,3481957),(984,65289410679057909577621637),(986,3449191),(987,3481959),(988,55529900974121),(995,684627416702812184),(996,122105418774579839123161122),(998,1008886589873487968),(999,227055728476210),(1000,810728206269186100),(1001,657604719426961424),(1002,9187302791011042304024),(1003,15385039458423552778281),(1004,125909249663177),(1005,8523409190730717143175),(1006,2150098842092411620113824656441348),(1008,279256165802983460),(1009,8449581680390435315848),(1014,450589),(1015,8449622214436684636296),(1025,136354073264332),(1027,34088417640484),(1030,8449622214435878797445),(1035,7969961830873889677445),(1047,1116993323170717828),(1059,1396163716932059167),(1064,1040455772025577641),(1079,80273342496798),(1096,1950092727203282966),(1098,1724912745834758166),(1112,567044849275210414162625921172),(1119,8449437547607555801236),(1131,8486403092793753395252),(1136,46734747598868),(1142,8052963392049551181626759792738308),(1153,1396163716932083743),(1155,6789226077374068719749),(1157,522466313918402277334697787524),(1159,7859263343234412232836),(1161,959366236432547868),(1163,423386199433396246),(1166,1071983720075288745),(1167,136343133036567),(1169,136349240836228),(1205,136903694655641),(1206,12618036868861838114889),(1207,12618036870511105556559),(1208,1017928977325973682),(1209,194065480204296),(1210,579421832775745762476176982148),(1211,855785096552554646),(1212,6936804533563372576901),(1213,210013029589023),(1214,1540282755446382614),(1215,3416421),(1216,3468379737509561810952),(1217,25636298783),(1218,53332622614557),(1219,11363577188362450542617),(1220,3383639),(1221,2810185),(1222,3383607),(1223,7969930299079226695815),(1224,3136225745947647483926),(1225,210013230915615),(1226,3416445),(1227,3121505),(1228,3416124),(1229,7248552030),(1230,55531847532621),(1231,7564052382712138514580),(1232,3579091736498750930966),(1233,130857387319462),(1234,1261055728110739476),(1235,2810137),(1236,20871626814),(1237,23019110462),(1238,1540282755446104086),(1239,180871340670984),(1240,11437373172956055117855),(1241,186922815889428),(1242,136904298635417),(1243,3383679),(1244,3137917),(1245,6308741180),(1246,5838962719),(1247,6936791021115222950025),(1248,12617964806318856790047),(1249,391859900986613791),(1250,1013428127551529110),(1251,7969952822025367224453),(1252,7969952822025367494789),(1253,10331131490581531009032),(1254,119302649348120),(1255,119307280056392),(1256,119303454654488),(1257,2810197),(1258,59),(1259,486435494503678012),(1260,2892119),(1261,3137889),(1262,210562987049040),(1263,101715093651496),(1264,3121461),(1265,2941271),(1266,2548021),(1267,1603336998251692068),(1268,3416405),(1269,2892117),(1270,1040455773166575782),(1271,3514721),(1272,7969961828125110313095),(1273,1771072099553237975048),(1274,228704928907344),(1275,8523368657784919367830),(1276,3449173),(1277,1720458627049250840),(1278,2892085),(1279,8117540287063797637321),(1280,6863004042621361627236),(1281,68010158000122906362953863),(1282,25636356151),(1283,23018831920),(1284,1013428676904665224),(1285,1715931938080702534),(1286,2629943),(1287,279253416822571046),(1288,621503028255454755554388623508),(1289,689132662241525788),(1290,7969952819276588228756),(1291,1337603177880895526),(1292,2629913),(1293,2150158270771006118241827568320546),(1294,21475229727),(1295,846777897163399315),(1296,491575),(1297,7933005284632488460420),(1298,990910679707459732),(1299,6936804533563976491141),(1300,270242367599198228),(1301,186926976639044),(1302,972890232944377992),(1303,1053947328648847525),(1304,3416373),(1305,101716168220726),(1306,2793781),(1307,25692699239112873404039188),(1308,119307279974472),(1309,30528992889958886600376340),(1310,436895898468384788),(1311,4685734330490177342700902465847428),(1312,1071983718196240553),(1313,3137857),(1314,25703202864),(1315,15384967400829514850324),(1316,3514709),(1317,140754199945385),(1318,725165861937872926),(1319,101166412488840),(1320,3383655),(1321,75264044815071226579189910),(1322,8523224521153614774407),(1323,131407076188334),(1324,1153052360450875589),(1325,136903493230745),(1326,23623114839),(1327,20871364668),(1328,21475328055),(1329,1860016886029533206),(1330,1013431976379195542),(1331,123151745278007),(1332,3121509),(1333,2531388),(1334,32988905898004),(1335,454896551270359060),(1336,32989040254996),(1337,972895731307806868),(1338,176473294159880),(1339,8449599696438547349637),(1340,6510329916),(1341,75263897376242569917694104),(1342,32989040230438),(1343,65289410570967669760229521),(1344,25569271895),(1345,5704687645),(1346,25569247287),(1347,59379936641084),(1348,9187433413538822389784),(1349,8633927506343123763357),(1350,170427993702438),(1351,27649359932),(1352,6510272572),(1353,507964),(1354,1603340847750209572),(1355,250089580302722929639039336456),(1356,136904298922168),(1357,2629929),(1358,1031448573777617060),(1359,1540284404713799750),(1360,1017933926403367090),(1361,1387154318989631508),(1362,3449175),(1363,6510215228),(1364,3375164),(1365,27649646686),(1366,136903627808952),(1367,436900846740586566),(1368,53332153090118),(1369,1540284404713701427),(1370,6510272565),(1371,423372453524684838),(1372,274854729019115366590001463342),(1373,247718872306884616),(1374,436896996302143526),(1375,3137879),(1376,1724930340168548422),(1377,436896997308817446),(1378,3449161),(1379,3579091732649990455304),(1380,436893149219569672),(1381,3579091732649990471688),(1382,3449143),(1383,3137847),(1384,684594975807307799),(1385,2150145892881844370974053398265860),(1386,1261038134985170951),(1387,53331683106847),(1388,1387141674270367780),(1389,3449129),(1390,10920801280799883444249),(1391,2150183033198643116711202311913476),(1392,25503309884),(1393,828762948898160788),(1394,2793801),(1395,30239925600294),(1396,2531609),(1397,14315051745353585434628),(1398,564565342234641302597271740564),(1399,21475287088),(1400,209469179699254),(1401,1396170314471628838),(1402,1396149973036736550),(1403,13134536697924198768681),(1404,6510329918),(1405,53332622835774),(1406,6510215199),(1407,77682671420237203461447816),(1408,3691421734),(1409,68916741666347340694356100),(1410,1017933926738911410),(1411,1126024165750956215),(1412,1878060425020088388),(1413,3514711),(1414,2810167),(1415,12618036865012607475737),(1416,1396146123605008409),(1417,846777897297813668),(1418,53332153114694),(1419,1153058408905760952),(1420,15680061263913387630617),(1421,8523251547150365376687),(1422,436879403780456479),(1423,1153058408905744568),(1424,53332622688316),(1425,186922681532467),(1426,1540282755446382662),(1427,12101424440460527869977),(1428,279256165802983444),(1429,140754200223957),(1430,833265998501306502),(1431,21542830140),(1432,7248248880),(1433,7248191536),(1434,26297162157928486757777430),(1435,16711950520),(1436,1564845),(1437,1121499673590669445),(1438,828761849185280148),(1439,127008962560166),(1440,8117414155484147056661),(1441,279249566853939220),(1442,117657945956485),(1443,1531279404348096585),(1444,1535771458297954312),(1445,108211478892374323542409238),(1446,3121493),(1447,1031448570488332308),(1448,14647012050793696116740),(1449,231452902572052),(1450,46733271146516),(1451,1873537579912208404),(1452,105016045437084),(1453,8302007728900404797638),(1454,12101392913613734617113),(1455,436900842579329032),(1456,5704687641),(1457,1013430327178879174),(1458,15975263202941212065817),(1459,140753462198353),(1460,972895730301067411),(1461,75868175800576053846638739),(1462,27716730935),(1463,9445804951108767318188),(1464,1261030437330010129),(1465,1117010917370028164),(1466,14362091615),(1467,25570230369),(1468,8412616117598292582454),(1469,1121499673590669476),(1470,18858098736),(1471,130855843790957),(1472,423386199433068564),(1473,391859898503315476),(1474,117651435364375),(1475,756683907134595081),(1476,18858385488),(1477,436893145997934600),(1478,1121500773102297238),(1479,11437260579115939127321),(1480,3136315801445440061448),(1481,2287643984011888607240),(1482,2793753),(1483,136904298799288),(1484,1126024163603177619),(1485,3481897),(1486,972891882211819653),(1487,1540314091997552710),(1488,391859900852183065),(1489,1531270607113789465),(1490,382851049981132820),(1491,896317493198864519),(1492,819702964561322007),(1493,274853821881965740856030101538),(1494,115456326942359556882530338),(1495,1612345297018077222),(1496,1544774809060671496),(1497,116554742882388),(1498,130857387729062),(1499,65288783413198209519108231),(1500,136903493492920),(1501,1031448573777313925),(1502,3800421139085892173844),(1503,210012559826975),(1504,886432171444366678834109235238),(1505,1035945576267300947),(1506,1040455769877717127),(1507,7969952822025031950489),(1508,1022420481855627428),(1509,1022418282630906004),(1510,968391031027835033),(1511,8302021240249378193558),(1512,12101424440460393652241),(1513,8523224525002509566087),(1514,255041945254959779763485720598),(1515,8523413684433464918150),(1516,103915594285212),(1517,8449437547608159715461),(1518,8818399452329718202543),(1519,828762948898250902),(1520,60479448268848),(1521,1612349146651205670),(1522,1017928977191755954),(1523,5838725149),(1524,8301827554674377588872),(1525,13208332683068834390054),(1526,47834258989078),(1527,828762948898046100),(1528,1126024163603161235),(1529,7010591510958326341767),(1530,130857387729094),(1531,103372308197990951555842121),(1532,3579051200253008257049),(1533,100066027610166),(1534,126454307012669),(1535,109961632350269),(1536,5838864415),(1537,210012559884319),(1538,8523301086745796616327),(1539,136903694672041),(1540,136903627710648),(1541,154487088513044),(1542,382843353399721992),(1543,382843353668198408),(1544,126037453499358650271703108),(1545,17614360195764927671581866039235985412),(1546,119988322814686348131360772),(1547,210013231210558),(1548,64079746868077093224218708),(1549,972888033719361672),(1552,6510329911),(1553,25703489630),(1554,6510305342),(1555,23623114843),(1556,1396149973036482579),(1557,1396149973036507155),(1558,1261054626988498963),(1559,27716730942),(1560,1396161518378606614),(1561,3136225745946171088916),(1562,2031679),(1563,16643792991),(1564,1703885830509216145507382959587332),(1565,13208332681418425950249),(1566,8117540287063797440669),(1567,2031713),(1568,8117540287063797440645),(1569,29058629680),(1570,99135643833552435346219033),(1571,983009019136208714960434618393),(1572,1261048030589820950),(1574,10330397380201695879190),(1575,3137817),(1577,544758603763801647820906610716),(1579,25635987503),(1580,22817710147),(1581,7969961829224622252167),(1582,262470492148165809933201719312),(1583,8523395679932775022793),(1584,1477220814448566297),(1585,195720251220004),(1586,1612345296145506342),(1588,3113067),(1589,1878057676240994354),(1590,162730472661000),(1591,229254953082957),(1592,3113019),(1593,1612345298024325127),(1594,1612345298225864751),(1595,1261054627659587589),(1596,1603340847884836932),(1597,25636462686),(1598,63472786966907651102848931731830308898),(1599,905332389907144840),(1600,21476384830),(1601,2621499),(1603,108312969494662),(1604,21475319839),(1605,12101501001654058754056),(1607,10920657160112907026437),(1608,1711567976228552748),(1609,10920927381589449711621),(1610,1040449725718405270),(1611,235846922059796),(1612,972895730300797023),(1613,1878056575655616589),(1614,210013231112254),(1615,175925082054687),(1616,195720251220036),(1618,25502031949),(1619,269902968788186869195566759980),(1620,1837529677708247086),(1621,1002834194426917858628946395202),(1622,2150098844510521513754616307695620),(1623,262472607915870025684401512473),(1624,14905446625006944854050),(1625,127008761110703),(1626,981902380337037398),(1627,3547195),(1628,483359),(1629,279249567927812104),(1630,3113149),(1632,29058646076),(1633,13208332681418425835527),(1634,186923084324932),(1635,18858098748),(1636,176473294143496),(1637,227056533880894),(1638,6308741168),(1639,1265555480655724552),(1640,31133566403654604560826376),(1641,8523368657784785150088),(1642,436879402975092761),(1644,6510051359),(1645,68916741670855888258367620),(1646,68916741670855888258637971),(1647,2941239),(1648,68916593587934407610851353),(1649,75264044833085625088704680),(1650,1548350),(1651,127006881996966),(1652,75264155635147806638129303),(1653,176481749901320),(1654,279249566853922824),(1655,70730204155725630730969234),(1656,819740900598726710),(1657,507933),(1658,7248265276),(1659,14942340134597927993410),(1660,14610298741271156064322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676385,get4 s2676385 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676385 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec1c9858f0081 0x307667088788083 0x1bc15786670081 0x110a020c3f7081e) (w 0x116425f866787ea 0x149c29484e90b4e 0x17640058b030096 0x16a40a88c1d0082)) (q (w 0x694056853b0442 0x30fc19b82510322 0xe546664041831e 0x6460fc848a831f) (w 0x32ea0d2c0ff0a19 0x27ac27b45d983f2 0xbfa60ec5af1607 0x10433c4a27944e))) (q (q (w 0x1061288c3f0a76 0x14a2128c5610cfd 0xf1260fc411028e 0x276c3464c4b89d6) (w 0x2840ce4c518b5e 0x319e55d887498ab 0x215c0888aed0d71 0x21d4529839b19e6)) (q (w 0x2a2c17f4a53866e 0x294c2aa4aed8222 0x16a40a883370cf2 0x294e0208c3f0442) (w 0x227c529802911e5 0x1044a289491212 0x227c65788748053 0x24d2529c9491212)))) (q (q (q (w 0xa45298c859772 0x30fc02088f3066e 0x163c1cd8be08053 0x63c3668c4c94a7) (w 0x48c2c78cd50dca 0xa6020802910ea 0x101a372c5470ce5 0x1c46454c4d8e92)) (q (w 0xf3431185e09917 0x101e203842c991b 0xc5a651cabb1101 0x1d4c3548c1503fe) (w 0xafc31b4caf8e06 0x74e13981d28c6f 0x32fe1eb80e709f9 0x19da66bc35b0cfd))) (q (q (w 0x1ef43134ce18a7e 0xf840f64cfb8d4e 0x33fe2a3867a99fb 0x16c2680c4b70b65) (w 0x40c17f44b5896a 0x341625e85cc9a07 0xea2683c75f0fe1 0x10821d2c3a504c2)) (q (w 0x292427d43a98942 0x2f160268bc489f7 0x2b2a684c6290be5 0x265c2d84d0b87f6) (w 0x16bc4ec85188b63 0x27664cc87f0932f 0x5da23bc4770311 0x1fc1e24d0d8106))))) (q (q (q (q (w 0x34462c589969a1f 0x149c29284a1083d 0x4640b94d1389d6 0x12c0bb417380ba) (w 0xf8c67e4d1582e2 0x345e5e585f099fb 0xf6e34d873d07b5 0x1cf61808b3d03d9)) (q (w 0x25b268cc4e50a1d 0x7942f74baf975e 0x9c3044d1b8c56 0x274c5a34d1d8c0e) (w 0x175c2f74d1f92da 0x348e2eb85ec9a43 0x149a5eec2a317b9 0x3ec3c34d2589c6))) (q (q (w 0x34a610a8b3e9a4f 0x2fce1668bf31719 0x3472695c3cf1745 0x278c3004d2d8bae) (w 0x14ec20784429a5f 0x174c1e78a3a9a63 0x15041f085089a67 0x34de2968a249a6b)) (q (w 0x1a3a69cc4cd0cb5 0x4345ed47a98f52 0x34f60a38d249a77 0x178a69fc3cf09f9) (w 0x4346934d418ba6 0x160426e89969a4f 0x1a2634483b49a87 0x13342e64d4586ea)))) (q (q (q (w 0x6d40db83129a8f 0x352e095851a9a93 0xb926a6c5d70cdd 0x325c38b4d4f8582) (w 0x142401b850a992f 0x2c6658c86d29aa3 0x38c605cc0b02b1 0x35564f484f49aa7)) (q (w 0xd040ae80751179 0x35661c983b29aaf 0x16246adc3951355 0x357e3188d2c9abb) (w 0x35861de83bb1a95 0x34426b1ca3505c9 0x14d42e24d658262 0x102c3034d67899a))) (q (q (w 0xcfc0ef83049ad3 0x35b61b883ae9ad7 0xb041b887cf1551 0x35be1df83bd1553) (w 0x2bda051c0a30305 0x7a20c1c3bf0772 0xeec61d4d718502 0xf842864d73877e)) (q (w 0x35de20784489aeb 0x19e2333cb9d0ccd 0x12842934d79868a 0x14c42924d7b8a4a) (w 0x35fe1a182fe9afb 0x3606285847f0a19 0x1792488c5e51221 0xeba6c1c7150f56)))))) (q (q (q (q (q (w 0xe4c1b88d85844e 0xabc1d94d878582 0x362e6838a049b13 0x1a3a6c6c5511531) (w 0x4ac6ab4d8f872a 0x14dc2a689091202 0x2c46588886c9aaf 0x364629180590a49)) (q (w 0x364220bc4170a51 0x24426c9c4e30a62 0x13e2488c1c303be 0xee41de80e90ee6) (w 0x297e1c98a5e8ee7 0x14a424e84e9002d 0x14ec2258a2d0a4e 0x19ca24ec04d00ae))) (q (q (w 0x365e29b8d958d2e 0x149a6ccc3ef0be1 0x18b40f44d9b80ae 0x36764e98c588c5b) (w 0x352a6cfc6310c19 0x368603a84311316 0x19d42a88d571059 0x355e6b087810dae)) (q (w 0xb046d1c3950629 0xef407484f89b4b 0x356c54f4da78772 0x2a7e1de83bb0b12) (w 0x2b0a6d4c07102b9 0x154c6bc4dab83f2 0x36be25f844c9b5b 0x11126d8c4c50b8d)))) (q (q (q (w 0x3526d9c4c507be 0x4f407b82d109d6 0x271450180169b6b 0x36de273850a9407) (w 0x105e2d18141082d 0x280a406c08b1019 0x1fc0a084111b66 0x36ce2738d749407)) (q (w 0x17c26dcc363032d 0x358c27c4dbb8bae 0x36f63af871c9ac7 0x24826dfc40f0c19) (w 0x4ac6d24dc19b2a 0x371656287329b87 0x369c46a86971aad 0xef46a5877913d2))) (q (q (w 0x23ac29b89090776 0x150c4828551105a 0xb8a6abc9211b82 0x274c6b04da786e2) (w 0x3706482882d18b2 0x18026e3c58b10d9 0x12745eb4dc994a2 0x22f402085d7167e)) (q (w 0x355c486891b0682 0x27da020c909081e 0x12743054dcb89d6 0x1a4a24ec40f17ae) (w 0x175c24e4dcd93ba 0x7e466a886c9b9f 0xd0402088bd122a 0x23ac4b58679105a))))) (q (q (q (q (w 0x14ec2898d57121a 0x23546b788ea8083 0x16246c540418082 0x355c48683bf077a) (w 0x10448488eb0582 0x154c2a38dc09b17 0x3706020890911d6 0x2a946b0896b1059)) (q (w 0x37042c48a050fe6 0x355c4868d8b11aa 0x10647580411212 0x23ac4b58d6f11a9) (w 0x14fc54f89089ac3 0x23ac6b08d57121a 0x132c05080bc9ac3 0x355c54f890c8997))) (q (q (w 0x2ab44824a9f91d6 0x20b446a83470ee6 0x23ac54f89091ac2 0x32c436280f48ee7) (w 0xebc1d9815f06ee 0x223c39c86d71906 0xe00380031232 0x35cc3478d5f1229)) (q (w 0xa41ca87bb0ff2 0x355c48682210ee6 0x23ac6b0882d153e 0x1f146b9834e800f) (w 0x1dac12a8a51136e 0xecc62c83750552 0x1ce40018c83075e 0xe543b982db000e)))) (q (q (q (w 0x88448c888f08a2 0x20b4020890100ea 0x2352001c8eb1ac2 0xef455683411552) (w 0x2a7c48488eb077e 0x57a003c003117a 0x31643ba86d701d2 0x35844168007120a)) (q (w 0x57c31b87ce869f 0x23541a08395075e 0x23ac1df83bd069e 0x1dd436b87390ed6) (w 0x22f4003890518b2 0xd3e6b0882d0006 0xee41a08911049d 0x31643b887ab077e))) (q (q (w 0x1c440582bb00ba 0x9240f88b1088a3 0x114446a81eb0386 0x174038880b0576) (w 0x1dd43928253069e 0x22f4003890518b2 0x24046b0882d0006 0xe49088eb0082)) (q (w 0x16ba003c3e10885 0x107c29140418b16 0x42c2998a2483d7 0x11462748524869f) (w 0x18de2f88d710bd9 0x133422646c58cd2 0xc19e89208ee7 0x202e6e385168f8b))))))) (q (q (q (q (q (q (w 0x2482447c0f91b65 0x5c23e2c7c50cf2 0xeec40548bd8352 0x24146ce880b877a) (w 0x14fc2a5890d1212 0x1f163e289210aa2 0xc02475c20f0659 0x11742d349118216)) (q (w 0x289619e822a9233 0x2a7e0ef80f70601 0x2aa62a7809302e9 0x2b8a588c33305fd) (w 0x17c262cc33303be 0x26b418b4d578a0e 0x3dc083879a9abf 0x149420d8c4a9ac3))) (q (q (w 0xacc1264c4b8a52 0x13c2104d6f8416 0x35c6221844d0946 0x2fac1fd82250861) (w 0x35ce2a18672844b 0x9f46c5c03903d1 0xa441004d9d8bda 0xc02100c5fd0c02)) (q (w 0x36ce16683370222 0x370606f80ef0d55 0x4400b801b0f8d 0x3fc3564dc7907e) (w 0x26b418a4dd189ce 0x374e4c4898d0256 0x1a123eec7dd05c9 0x15cc4ff4dd586f6)))) (q (q (q (w 0x375e246840493ff 0x369a561c3fb1585 0x25f26ecc1b3036e 0x4c43918ddb9616) (w 0x376c33149b19362 0x6e40db84d70b12 0x377639783ac9bb7 0x228c58bc697162d)) (q (w 0x2fac4f1851c9bbf 0x4944314de187f6 0x35c08c8bee9bc7 0x379619b815f02ba) (w 0x29e26f3c589132d 0x44417f8de986c6 0x37ae2c48337059a 0x21146f6c37714f1))) (q (q (w 0x376c44d85891bd6 0x37be1c48af89bd7 0x16246f58119171a 0x124c1ad8bf09bd7) (w 0x83410782690f06 0xb3445781b103b2 0x51c5c1889e97e3 0x444086889b0f06)) (q (w 0x2e0e06380d70232 0x1b3a663ccc702b1 0x37ce0ac8df19332 0x2e0c4228df586ee) (w 0x1dba5c1c11901ae 0x1bdc6364df78d2e 0x1d418746f780ea 0x1bde08c86f6861f))))) (q (q (q (q (w 0x93421d805d1bc9 0xd4c1d78a2f0e66 0xb3445783290712 0x2e626f2c363066e) (w 0x83c3c18a110926 0x7746f28057040e 0x6c437b888318b2 0xcdc5c186b905fe)) (q (w 0x37ac44f46f7859a 0x1bdc44b86790a76 0x1bde19b8df71146 0x2e0e29b8ba1113d) (w 0x35c26b8de31721 0x2a2c5c682cd0622 0x22bc19b86f717be 0x29445e04b918362))) (q (q (w 0x1a1457c87df0afe 0x2e0c4518b91113e 0x226c33c824f00ba 0x6e40da80ff0196) (w 0x9f413c83630712 0xc44422835304d2 0x2f7c4578b8d1516 0xcb410788ab0362)) (q (w 0x2e0e19b82cd0dee 0x2e0c3c1802b049d 0x2a2c188832d041a 0x9a413e8279059a) (w 0x2f7c0d88b8d06a6 0x2e0e45783370dee 0x303445383c90be5 0x302444b8075152e)))) (q (q (q (w 0x37d44318125113e 0x9f414181b3036a 0x35c422835304d2 0x2e341668a8b0622) (w 0x2f7c4578b831106 0x9f60d883370dee 0xebc1fd8dc90e5d 0x2ee45568897113e)) (q (w 0x85445581b9036a 0x226c07f81130f06 0xd8c545831104fa 0xcb45ef88af0362) (w 0x2e341c48337059a 0x77c5f841b18dee 0x170457e88a284fb 0xabc67645c1895a))) (q (q (w 0x63405b48a780de 0x8a445140b78176 0xa9c1d986970e5e 0x13402985c1016e) (w 0x229c40080fb0f06 0x9f444186790cea 0x35c59d82fd065a 0xe2416681b105fe)) (q (w 0x2e3419b8bdf10c6 0x163c2d740bb8dee 0x1cdc45189ef031b 0x21141bb83af0d2e) (w 0xe2433a88630176 0x2ee37b8b8d066e 0x208c0d8c3371b19 0x35c4d942298176)))))) (q (q (q (q (q (w 0x4643e78bef0ed6 0x226c44f8ddb09ae 0x6dc33c822b0a7e 0x2ec41183370372) (w 0x149a05dc2291146 0x2ec45a42298286 0x9f629788168177 0x17061998107120d)) (q (w 0x1bde0ee802b0495 0x57a3c1c2131769 0x8841a4481780de 0x138c2978d748693) (w 0x21163348a9c8a5f 0x226e1d98a0d1a91 0x225a457c34319c1 0x17403a83f71836))) (q (q (w 0x1edc400822f0c02 0x2b9c39082af1736 0x6cc0db81b5151a 0x220c1a188230372) (w 0x6ce05d888b0682 0x31b4378898d1519 0x6cc29d889700ea 0x2ec44581b7036a)) (q (w 0xd0c41183411106 0xe54567868e8367 0x222c0db81b5151a 0x34b431881b98176) (w 0x228c01481b31156 0xd0c44188231b2e 0xfba0d9c5130682 0x1a9434048018902)))) (q (q (q (w 0x18c41ca889b0b6a 0x27bc38e89950372 0x2ec4458a8d0e46 0x6cc6ef81b5036e) (w 0x6e606b8b4e8367 0x1c943fc8bbf10c5 0xd0c411812b062e 0x222c59b81b3113e)) (q (w 0x1a960db81b50176 0x2af2411c5890d19 0x2ec44581b7036a 0x1a9445181b3113e) (w 0x12dc2da40bb916a 0x6d61058ce68367 0x10720dbc1190a55 0x218e30486a58946))) (q (q (w 0x94c05d8dd9110d 0x1c5c52484f69107 0x153c1c0488b89ae 0x225e2a986728703) (w 0xeba44dc09302dd 0x220c3f5489f8736 0x2ec44383710d0a 0x220e3f586848177)) (q (w 0xfba443c13d1b95 0x133c04348a38072 0x1f1441648ab8356 0x17561df85d48f8b) (w 0x1d723a2c3bf0e89 0xcdc5f9475d877e 0x22d62718d7c905b 0x223a483c10b1ac1))))) (q (q (q (q (w 0x14f4443488f8a92 0x1fbe2a087ee910f 0x1f123edc54f0fb5 0x153c4064a9798c2) (w 0x2a7e19f8a9e901b 0x344a55ec3430455 0x14f45014b838026 0x2a7e1688a9e9407)) (q (w 0x248a5c8c4e719b9 0x6625ccc8d10102 0x2bda0ccc47f0906 0x6c6774ba18ba6) (w 0x2fc63984f2976b 0xb9c171828b069a 0x94c57a8317045a 0x7e416087250df6))) (q (q (w 0x9bc171428b8176 0x1bec129828b045a 0x8b2145c1f90582 0x7e463a8293142e) (w 0x2fc35444f382fa 0x179418b802518e6 0x28c44bf898d05ce 0xc16086f30de2)) (q (w 0x7e40e585d3060e 0x7c1734a178176 0xc16082530516 0x136c3b0428b860e) (w 0x109c23a86a907b2 0x1ebc2f285e30042 0x285c117803f0516 0xc1c00187030e82)))) (q (q (q (w 0x13cc2e981f90c02 0x5f430a81cb0582 0x13843b044f38176 0xf64569876089c3) (w 0x2ec23a875b0e76 0x1a6c26c8aea87b3 0x11d41ec84e10ec2 0x1ebc2f285e3084e)) (q (w 0x1a5418380030516 0x8bc01f817d0c2a 0x2ec2e981f90c02 0x1d4c5d587448517) (w 0x1a3413a8293069a 0x1fdc63486810d22 0x2c2c4ca875f0eae 0x4b4060897d0ef2))) (q (q (w 0x135c18380030592 0xd343a940c18176 0x1a4434682750526 0x26543fb8c690d02) (w 0x4cc28d87791616 0x1afc360869b07fa 0xf6605d83070006 0x1a4413a834d0f91)) (q (w 0x26543fb8c690d02 0x109e05d87791616 0x31ec34082750ea5 0x1d7c3e787f10fbe) (w 0x2ec185834d073e 0x3c40c3855a88eb 0x1d7c63482dd08ae 0x1a443f887f7132a)))))))) (q (q (q (q (q (q (q (w 0xfe41fd875d08ea 0x1aa435584270a2e 0xc099812b16a2 0x61e05d83d9060e) (w 0x9d41a6839f19f5 0x1fdc63486810d22 0x25f43bc8b0b132a 0xf3c26b80c1030e)) (q (w 0x30605d83cb07a2 0xc2c355875d0f9d 0x1a441fe83fb025a 0x26244db85170a32) (w 0x61e05d83070006 0x1dac34280c109ed 0xf3c1e881870fbe 0x1c1465440c189ae))) (q (q (w 0xfec1a6839f04ea 0x31ec340868507f2 0x1fa428b86910d1a 0x1dac5248989136e) (w 0x2ec26b80c109ea 0x61e0e882e68183 0x8ba16ecb4909e9 0xf6a0fdc1fb00c6)) (q (w 0xcec33a430b8176 0xf6e51a82ea87b3 0x1d443d582250bc9 0x2d1c3b5877114a2) (w 0x19da112c5d309ae 0x26246af4427866e 0x269c6a54475931a 0x156e6c182e689c3)))) (q (q (q (w 0x1a560ac89a712f9 0x17f22ffcaf30bfd 0x4ac0ad45fd87f6 0x1cee19f8d028d83) (w 0x146a3a0c11f0a31 0xc2c27a474587f6 0x4b416483168617 0x27a438f84f48ebb)) (q (w 0x94656471f932a 0x27a427b84f50d0a 0x3c23b0c0bb132a 0x1f2605d869b0d7e) (w 0x34324d3c26d03ad 0x4cc3e44a17820e 0x172a51ac12b025a 0x2c42575c4c90aee))) (q (q (w 0xdd43424af3859a 0xb0411383ac9623 0x10c09b4227872a 0x14a25a4c3150626) (w 0x14a25dfc05700b6 0x2d8a5e0c04b009e 0x4c418c4b63881e 0x1d242024bf18742)) (q (w 0x16442cb8a1a8e93 0x4940ae4bf38176 0x2eb605d8bac9837 0x304a5d5c0bb1755) (w 0x2ec34d4c138176 0x2605d80088d37 0x2b4a34fc0bb0d3d 0x2ec3554ad38176))))) (q (q (q (q (w 0x2d4605d8b508d57 0x1c0a354c0bb0d51 0x2ec38247038176 0x1d4e05d87528e0b) (w 0x952353c0bb0d4d 0x2ec47642558176 0x4e605d813891db 0x286a630c0bb18f9)) (q (w 0x2ec1654a1b8176 0x31b605d8cb08597 0x30e2623c0bb188d 0x2ec60a4c398176) (w 0x31d605d8cae982b 0x37023eec0bb0fb9 0x14cc4a640bb8176 0x152c41a4c7d9082))) (q (q (w 0x179a63ecc7d0a62 0x14fc41945e7879e 0x1bbc1014cad926a 0x15742d34caf8d52) (w 0x337635487029963 0x2ca263ecc7d1959 0x175c48e4b2981d2 0x25140e588c4923b)) (q (w 0x338605d8456995b 0x1fe2673c6410cad 0x9dc32b4cc19982 0x1aa43754ced8502) (w 0x162457c41d583aa 0x4400b87cc99df 0x314267dc9550036 0x1aac22b4d038b12)))) (q (q (q (w 0xed41c58c6c9a1b 0xfe42164d13875e 0x5142924d49895e 0x72c1734d5f89d6) (w 0x35f63118a1a9ac3 0x360e126802d048d 0x183411ec1bd0479 0x372619a8bde9b83)) (q (w 0xb8c172802303a9 0x4d634f813483ab 0x182a6e5c3331625 0x29fa6ecc2110836) (w 0x2fc3e44a7f8a7a 0x161c2c0875a8f93 0x41c19a8bda9bb7 0xe4c52f83149bbf))) (q (q (w 0x378e1e58d0c94bf 0xf8c08485490a21 0xb0409583149bcb 0x17b445185ee9bd7) (w 0x117e30e861908be 0x181a451c04f0839 0x186c6fac60900b6 0x32c3964df98c3a)) (q (w 0x187c51382ff0cde 0x1cfc2024a278c3a 0x162406044058eb6 0x5d406381768183) (w 0x37f60fc8af49bf7 0x2e3a6ffcbab0d1d 0x16545d54b8f83f2 0x117a700c68f0d22)))))) (q (q (q (q (q (w 0x138c0f54e03955a 0x9d427941eb9b26 0xb046fe82e3073a 0x1bc4528898d1462) (w 0x72c379897f0bc6 0xf3c11242758ba6 0x9d613a822c844b 0x1d22702c12b0a39)) (q (w 0xfdc5cf47498d56 0xdc1f74b9f8662 0x382668e8cfa9c0f 0x362e2f78d8b0bd9) (w 0x382e30e861904ba 0x2eda706c057042d 0x134c3294bb780ae 0x3474707c9550d2e))) (q (q (w 0x384630e86190c36 0x9627a80251469 0x14720c7c589031d 0x21fa51ac5891aba) (w 0x38444b44e13943a 0x3846131825d057a 0x98c4ae8a010bdd 0x280630e861904ce)) (q (w 0x186c4aa8d1d12d1 0x153420e4e158c3a 0x8ec33c8e178a6e 0x25a43048df90c0e) (w 0x384430e84650c36 0xaec40d44659c2a 0x37e61c9887e9037 0xcb2708c2cd0651)))) (q (q (q (w 0xf62350c2cd0d42 0x38664b48e158d2e 0xf3c216869716cd 0x1d446f588e71402) (w 0x352c3c0877d0e4a 0xfec70c88fd072a 0x20fc4a5893109ae 0x154429b854d127e)) (q (w 0x25a430c861b0a86 0x206a216c46512c6 0x24c41e7881b9916 0x252c399853b158a) (w 0xe54153818f0766 0x322e1fd8b1496cf 0x154c6f5c94b1262 0x255423289630a7e))) (q (q (w 0x257429d845e9c33 0x20fc0c78b671296 0x24fc4aa82a71c32 0x1ccc562881a96cf) (w 0x380c4ae83cf1c26 0x24fc15389310aaa 0x25a45b388fd0676 0x206e216895502a2)) (q (w 0x384e1b2836d0e09 0x1a5408c8def065d 0x1a842c488e701d2 0x255440d853b1296) (w 0x2d9c47e833b127e 0x20fa34ac969085a 0x25a449f86951c32 0xdc45034695885a))))) (q (q (q (q (w 0xb3408c88e70a3a 0x206e1538329065e 0x206e40d83891999 0xfec0c788fd0676) (w 0x151c4a589310b12 0x10b44aa86950a62 0x25a42328963054e 0x1a5634b8954885b)) (q (w 0x31d2503c94b031e 0x7f44c68a31030e 0x1cc41b2836d023a 0x2ca44c88ae70e5e) (w 0xa9c48d86110766 0x3a4160846512c6 0xd042f788e712ba 0x187430c86790482))) (q (q (w 0x906091887e830f 0xa9c4738371044e 0x2ab4503422791fa 0x24fc11383410cf6) (w 0x301c47e8395030e 0x61e4b4842d054e 0xbf418081030709 0x2646133825d044f)) (q (w 0x10b40c38d79107d 0x301c47e418792d2 0xa2503c395085b 0x19cc34b8955031e) (w 0xc1c153883f068e 0x72c13a4b29919e 0xd0c594427583f2 0x257413a88e70cf2)))) (q (q (q (w 0x233c2328963054e 0x117c208807a9653 0x252c27584e3078a 0x19bc34b8955031e) (w 0x19e401c82ef0ce6 0x2ca42f685ef1c16 0x187430c88b30c3e 0x98c12e82bd054e)) (q (w 0xb0c1628c129167 0x2b6c1718c93045a 0x1cc439986251462 0xdc40e583b51666) (w 0x246c3088e0b12ba 0x233c2328963054e 0xcdc41f822d91ce 0x19e445988fd067a))) (q (q (w 0x2d4467c48b3830e 0xf3463980d91653 0x5740af871b0b66 0x294436a89ef0bca) (w 0x1bcc37886f912fe 0x25742e981cb0466 0x20fc4738e0b00ea 0x246c308833d066e)) (q (w 0x233c2328963054e 0x184603a8cba879b 0x20fc29f8ac31295 0x23f40fc83950c22) (w 0x13444aa8931079a 0x19c432984ad09a6 0x258c15386190c36 0x97415e88cf08ca))))))) (q (q (q (q (q (q (w 0x37ac49f43cd84c6 0x258c2a5853f0aa6 0x1624685461188ca 0x2d9e5b088e69587) (w 0x14c4701893f0052 0x206c47e4c139296 0x304c0c7858907f6 0x11944b182a71262)) (q (w 0x184441f88cf079a 0x2d9a40dc1871166 0x252c0c788fd0d42 0x206c2a3853b127e) (w 0xf341538611107e 0x186c70781871166 0x9740c382bd0c32 0x2eba0c3c96904c6))) (q (q (w 0x4cc5a5418f87f6 0x319418946118806 0x206e3928a510d43 0x8ca459c1251301) (w 0x16c6cd4b4b80ea 0x2624528818e975f 0x186411a85ee831f 0xe12632c1870c3a)) (q (w 0x19bc065872d021a 0x87c1668b7b0d72 0x99c131861f04ba 0x25a411a84650c3a) (w 0x904514425d830e 0x8ec1538991107e 0x97410688fd046a 0xbd41b180d7030e)))) (q (q (q (w 0x7c41538a0e8483 0xafc12e820d11fa 0x8ec11a824105fa 0x83447e8df9030e) (w 0x2b9a120c18704ba 0x83447e81f1054e 0x90418082bf04ba 0x8d60c382350476)) (q (w 0x24c45f58c430f75 0xa9c1b883b48483 0x26343cc887e84bb 0x239c0c381f10e5e) (w 0x8d4473825d046a 0x23f429f8c0684bb 0x10b2133c96904ba 0xed212ec96904ba))) (q (q (w 0x25fc27c85e505c2 0x1eec3d9873913d2 0x25741e78beb0ba6 0x9742a98c651262) (w 0x24fc133894b09ae 0x11944b182a70456 0x61c11d896903e2 0x2d9a133c23511ce)) (q (w 0x2ab449f82e1846a 0x20fc4b481870476 0xb8441f423b84ce 0xdc4120426784ce) (w 0xa9c133893f0a8e 0x61c0f8846512c6 0x31944ae823511ce 0x97411d894b12d2))))) (q (q (q (q (w 0x8ee66c887e846b 0x25a41b8869712aa 0x2d8441f833d0cea 0x61c13182350432) (w 0x862120c96908ca 0x25a412088e70ede 0x11940c38263046a 0x14fc609883e84bb)) (q (w 0x1a5c33c8c0912aa 0x19bc277851304ba 0x9044738337059a 0x1874234861f09e2) (w 0x86410d8013119e 0x11940c38263046a 0x63c378424192d2 0x304c03a85890462))) (q (q (w 0xa9c5dc86791262 0x258c34b895503e2 0x90449f8a25107e 0x11940c382630432) (w 0x63e11a88cf12d2 0x20fc0c783370459 0x8d410c8969144a 0x24fc232818704c6)) (q (w 0xf3433941878482 0x61c4b482350cea 0x187430c85ee830f 0x186c0c38654831f) (w 0x42c17f42198c32 0x26b444a8692845b 0x162409583951aba 0xfec1768930846b)))) (q (q (q (w 0x258c115893f162a 0x252c30d861d1a3a 0xdc411d406d80da 0x9060fc8b008477) (w 0xd0c47e88cf11ce 0x258c036833d068a 0x1a5430e861b1a3a 0x1aa4377406d8432)) (q (w 0x2944095811f0402 0x2684032806b00ea 0x174c1fd8ac30f22 0x16244b184ad0b66) (w 0x252c4988d1d0cae 0x150c5568bb912aa 0x246c30e86190c36 0x976036883f030e))) (q (q (w 0x289a131cc251bfd 0xe5447e82cd105a 0x35141b182630712 0x265463789b70d0a) (w 0x1e743c987910e72 0x275432b84ad0b6a 0x186430d8d1d12c6 0x24fc0c3891b0c3a)) (q (w 0x86434a867904ba 0x1d42568ac684c7 0x252c49886570b12 0x150c5568bb912aa) (w 0x20fc0c386190c36 0x10fc32b426780da 0x233c1e4826708be 0x98c4ae8a010bda)))))) (q (q (q (q (q (w 0x61c30e86190c36 0x2d8449f42638cf2 0x1b441f825d04cf 0x16cc4fe82e284bb) (w 0x195c2c482bf095a 0x13fc4aa894b0cde 0x186c30f8543155a 0x18742f68371030e)) (q (w 0x25740c781c30c32 0x19e413188e704ba 0x20fc13188e704ce 0x17ec55b418780da) (w 0x16246ae8a35135a 0x9760958395046a 0xd0447e88cf0052 0x61c036883f066e))) (q (q (w 0x187430d8d1d12c6 0x98c11d88e684c7 0x335443f423b8bb6 0xd0447e88cf03f2) (w 0x61c036883f066e 0x187430d8d1d12c6 0x281c16087e080db 0x382c1b8833b11fa)) (q (w 0x63c0e1806d11ce 0x61c338823b12ba 0x1b610c86950432 0x1ed44b6865d0bf9) (w 0x162441187f3154a 0x63e2c485aa830f 0x142428681050af5 0x8ee2bf8bbe8433)))) (q (q (q (w 0x28144d589ad1129 0xe54133c12b04c7 0xbd65a68b4685c3 0x1ed42fe43cd8d02) (w 0x37f44f282e2885b 0x72c171445f8582 0x11a61ca85d888cb 0x17661da8a9b0465)) (q (w 0x13e202ac055083d 0x1624702441f879e 0x186608e81588bfb 0x74e2f281d30bc1) (w 0xc4a161c2c305c5 0x18cc34645e1858e 0x16042d7461b8b1a 0x3a41e78a468c3b))) (q (q (w 0x1a561e78cc48c3f 0xfec26e85910a2d 0x1e6635387bc8e5b 0x1f860e382ab0465) (w 0x17923b1c7630975 0x16d241fc1cd07ae 0x8c2f2487f8966 0x19434f8708912b)) (q (w 0x25a2384c2b100d6 0x133c2e3406d80da 0x1d4c0fb8b50919f 0x47c09486aa91cf) (w 0x246e0fc831891fb 0x24c61cc838f0e05 0x29da49fc4d70e3d 0x7c418c494b821e))))) (q (q (q (q (w 0x4c44d6884692ab 0x88c57a495d8b16 0x7fc3084963875a 0x2d2400486ca8c23) (w 0x1b2e01783ee8013 0x2d1c4b4c3cf13cd 0x43407d878a9323 0x27961ea84f493ab)) (q (w 0x165c28b84970d19 0x27f607d80d493cf 0x2806094806302b9 0x812503c6250d05) (w 0x81611782330512 0x8c2507c047045d 0xbaa4d3c22f134e 0x3a44344a2786de))) (q (q (w 0x165c49f84569453 0xfe422b4a778b22 0xdb40e782ea9537 0x281e1ba8a06956f) (w 0x1f3a561c4cd0885 0xda4341430d861a 0x2b1e10a860a8f9f 0x812573c01f191d)) (q (w 0xdac16142058dda 0xe341cb87528587 0xe5e01f8a0e871b 0x146c021803d045d) (w 0x6f4194422f872e 0x4b46144397837e 0x9a60368268941f 0x2dba2efc06d0bbd)))) (q (q (q (w 0x1b45454b4980da 0x9ee036827a9517 0x42517c06d145d 0x1b400b401180da) (w 0x6e036801a802f 0x25d2576c06d15d9 0x1b4501497580da 0x1276036849c9407)) (q (w 0x2ed25b3c06d1b9d 0x1b46e04b6f80da 0x1b6036823c976b 0x4d20ebc27303ad) (w 0x1c0a09ac7c5017e 0x6c3d0423d8722 0x5c3d142738022 0x2d1a5dfc0110036))) (q (q (w 0x274c3a24c1393d2 0x30a6049877293a7 0x17ba621c1df1a2d 0x31ce0ed8c658c56) (w 0x323e0df81bb0601 0x1e1a649c11902e1 0x20aa666c0110036 0x208268bc8d301d2)) (q (w 0x153c44d4a299452 0x75413683ac9137 0xdb438141d585c6 0xddc4244d9b86ca) (w 0x20dc07488de9b83 0x153c0498a089b9f 0x37ae1fe851a9413 0x37aa614c54f1851))))))))) (q (q (q (q (q (q (q (q (w 0x29344214df98266 0x210c0d387fe949b 0x380e0ef8dba9bff 0x9a2702c12502b1) (w 0x37aa705c2b3056e 0x77c6e5412f825e 0x4d607781349b97 0x4400d80170039)) (q (w 0x3ec08687c69bd7 0x73c1714e0f903e 0x12c12241cf86da 0x6a40d687fc848b) (w 0x1ff600b8ccc86db 0x23aa139c01704e5 0x19ac4284ccd859a 0xa3c1014e1991d6))) (q (q (w 0x17bc1b18ae0851f 0x386e705824c95c3 0x219a6f1c3d11bc5 0x39c3554e1d8b36) (w 0x2f2c5704e1f81b6 0x8441254ae1860a 0x18e614986389c43 0x5b24f2c9e913c9)) (q (w 0x293606b80ed149a 0x23ac21e82d31c35 0xeb270dc20f1c32 0x3bc66e4e2398ae) (w 0x2ec428b4e2581be 0x6fc47588ac9763 0x2ec61fd8bb09c4f 0x22da714c9b71b1d)))) (q (q (q (w 0x38ae0dd88890d72 0x2202431c8630c15 0x21dc2cd8e2d966e 0x1d12717c59b0b12) (w 0xda43b049e393c6 0x29e431a8793017e 0x135c62885af132e 0x20ba718cb150806)) (q (w 0x26643bc45c18b82 0xd8c08c8e3392fa 0x35c16682ff17de 0x235c28b4e359c5e) (w 0x38d470a88e89c6f 0x38ee5f688689c73 0x38c44714e3d8232 0xfdc71e8e1911aa))) (q (q (w 0x2972471c4d7162a 0x238c46f4e3193de 0x238e71a8e2f1c72 0x124c33780d10789) (w 0x1741e78bb08927 0x38b40b689330b36 0x257c26b81a90702 0x5b6666896518b2)) (q (w 0x5b44ab8c3519dd 0x4945f6416d8b82 0x21042e0c8810703 0x5b626b816d1763) (w 0x464717cbed1101 0x834166832d09ae 0x5b407d810d1246 0x135c5818a5c82db))))) (q (q (q (q (w 0x21845f3888094bb 0x23861bb88e09607 0x45a0b6c16d1605 0x2fb44374e35968a) (w 0x2f7c08c813b027e 0x38ac35c8a8b03ba 0x1cee16681030e76 0x2fb47168cef10ed)) (q (w 0x81c194838909ae 0xb3471582ff1516 0xa5c122814a9c57 0xb3454582070652) (w 0x33bc59b87cc848b 0x9141cb8389002a 0x43407d851305f6 0x28ec2e8860a848b))) (q (q (w 0x21c469983cf10f6 0xe246778877172e 0x21e4416820d174e 0x135c2898bed0296) (w 0x372c0e18119059a 0x38ac07d824516f6 0x5b439d88e30232 0xf1c4b8424589ae)) (q (w 0x3ec08683a71216 0xcb40de820d17de 0xb341228b8d17be 0x192c306424582da) (w 0x914166831085f7 0x83c50884928e77 0x1cec4168329040e 0x316435c82ff03ba)))) (q (q (q (w 0x72249c16d059a 0x135c09f810711c2 0x124c0638e35018e 0x914471851309e2) (w 0xe5e1d38396803b 0x7600e825f04ca 0x23846778e1510b1 0x745c6838909ae)) (q (w 0x76122816d11c6 0x46400e84d71c75 0x9161598d8282db 0x386c249c8a30499) (w 0xa8c2518269056e 0xcbc4d188510cf2 0x1cee19682d30cd6 0x20a45528dad1c6d))) (q (q (w 0x260c2cd83810fe6 0x5b439d84d710d2 0x144c00e88e91112 0x10de21b898282db) (w 0x235c70a8b1511bd 0x237a46bc20f11d2 0x135c46b8b971bce 0x7446b48e391d2)) (q (w 0xe3c3b0879291af 0x162467785af0732 0x20a446f811f0252 0x238c46b8dad172e) (w 0x7447488d509ae 0x17445a7401d82da 0xccc474416d8c02 0x7600e88d58676)))))) (q (q (q (q (q (w 0xddc17ac2f50d09 0x238e1638bf291af 0x242e47f869d1101 0x25c62c48d5b12f9) (w 0x1822508c01d1215 0x15bc4014c598c7a 0x356e5ca89a49a67 0x352a6f3c4d709f2)) (q (w 0x356c27b4d2f9a5e 0x135c4e98b469ab7 0x1c744f489b293a7 0x38ae09888809c37) (w 0xbd2716cd8d1421 0x38d6081830506c6 0x2eb271bc4d711ad 0x17a42e986250b12))) (q (q (w 0x1fc471a81c30bca 0x1eac3ca874d1a92 0x17a626b8b470ee2 0x23d42f48e371099) (w 0x176c00e88ef16f2 0x30443b45e99c5a 0x352634e88710d3a 0x1aaa2f4c5e91c5a)) (q (w 0x25be4b784570c22 0x17bc1e4862113ad 0x35ac5e583630be2 0x40c26b88f703be) (w 0x275c6c68d4893af 0x275e2f48a11003a 0x77c6b58bcb1161 0x7c41fd816c9163)))) (q (q (q (w 0x2944710824b11f2 0x13dc3d0876b00fa 0x2a7c45880d7020e 0x135c47788f703be) (w 0x3634060894e82db 0x17ba458c8b11256 0x238442c4a9f9002 0x30447088529a93)) (q (w 0x35c4da84d71a92 0x17a44eb816d1162 0xc120b6c01d1422 0x5b22f4c1031516) (w 0x2d1a0b6ca111b5a 0x1a5c52548b193d6 0x29ec4f5ca1113af 0x5b4508851309e2))) (q (q (w 0x352670f845694f7 0x1d22448c65f1121 0x38c6f34e21808e 0x17bc01b88009bcf) (w 0x7fc18d48018be2 0x341c347431b8806 0xf5c3ca4d07858e 0x281424b87f10e92)) (q (w 0x4cc0968589162a 0x31c43b04e2d9a06 0x18d450287f1132a 0x340c09681331c5a) (w 0xc26b89710b12 0x744158a7b0846 0x27ac0b688371072 0x38b61cc86909a07))))) (q (q (q (q (w 0x47c1b489b70ec2 0x29e43c987910252 0x162426b85af132e 0x38d600188f50ec3) (w 0xc1416781d904d1 0x38e65458e3785fe 0x844602841305f5 0xe544e1887685f7)) (q (w 0x38d409589711387 0x27ae68189eb003a 0x2b82602c12b12e1 0x27a44ca84f701ae) (w 0xe542c486910fe2 0x110457f4ae189ae 0x19e40ef8c431796 0x2b8441b44419496))) (q (q (w 0x2b865cb81df1056 0x35c26b8d5b11e9 0x310c00187609887 0x745708b970882) (w 0x27ac5088a7b02da 0x234c34e886882db 0x15dc00d401d803a 0x5b400e44418ade)) (q (w 0x5b41a08a1082db 0x29243f4868082db 0x1d8631183d509ea 0x572469c4d71c5d) (w 0x333c0ae49eb96fa 0x760b6801c9423 0x17ca0b6c5771a65 0x19ea53dc62907be)))) (q (q (q (w 0x1b462c4ae18aa6 0xb7c2f2406d84d2 0x27a44bf875f09f2 0x128c705849285bf) (w 0x23ac70c82d31346 0x2afc5924493841e 0x2afe2cb83f9140a 0xdc426b82f51265)) (q (w 0x2102621c01d16fb 0x260c4404ccf96c2 0x7426b82df0fe2 0x30a466742df8ba6) (w 0xb7e00e82df0792 0x6a4681cbe710c1 0x360a554caa91102 0x23ac51f82d31c16))) (q (q (w 0x4ac47f820f1c32 0x234c08c8aa91082 0x257c45b82df12ca 0x388a16fc95f1886) (w 0x1dec18a48d38732 0x2824160839507ee 0x7426b8ccf1466 0xf2406b8d6291d7)) (q (w 0x30a40d4889b0582 0x23ac08c8bb11466 0xdc426b8a8310c2 0x257c16f801d16fa) (w 0x4a4032815a85bf 0x113424d842091d7 0x1a5c16f4a098892 0x28ce107873a85bf))))))) (q (q (q (q (q (q (w 0x1fcc2498aa517ed 0x2fb42cd89830232 0x220449988b70a26 0x2034417449389ae) (w 0x135c5d884931552 0xce45d8449385be 0x28fe26288028673 0xce626b83390925)) (q (w 0x2c2c397812f03a9 0x1c74391898d1462 0xe1c423839301be 0x752249c2c109ae) (w 0x22020eac73904a6 0x176c11089330926 0x7447f83711242 0x175430880ba8927))) (q (q (w 0x1edc585872905ca 0x28c453b875f127e 0x1c8439185970b22 0xe5418a89170e3a) (w 0x1756160837109ae 0x23fc49085db0232 0x184616f8339003a 0x6a444d80d716a9)) (q (w 0xb04380886106e2 0x3a444589868e03 0x18441b887011082 0x7419c88ff0926) (w 0x83c43142df85be 0x124e367815a8673 0x21c2216c42d0fe5 0xe0443546118702)))) (q (q (q (w 0xb7e34b82de8e03 0x25ba445c3711331 0x3bc06f84d70c3a 0xc5c24a8e208c3b) (w 0x125626b851b12fa 0x376c5928dd70b55 0x245e16f86989137 0x38ca4b7cbed10ed)) (q (w 0x135c289896f16ea 0x30417a88f692df 0x38ca53bc37109ae 0xdc44b74aa98b12) (w 0x2c9608c801d12df 0x2c9224ac2c10929 0x293427b4b2585be 0x1f9449489f90126))) (q (q (w 0x253c34282f5137a 0xd1400e837109ae 0x1f9409a8b52949b 0x2c5466c8685008a) (w 0x29345a9c37109ae 0x54400e830712de 0xb8c2ee868292df 0x293651889950ebe)) (q (w 0x93404982f51251 0xeb454682a703e2 0xe5452687310e3a 0x135c47a894f0582) (w 0x2a145a942f586e2 0xdc42c48aa90d0a 0x25bc17a8151003a 0x245c1a282df003a))))) (q (q (q (q (w 0x1ea45f14917964a 0x2a161c0887692df 0xb7c41b82df09ae 0x2d4c5544b25922e) (w 0x2d841838aa986e2 0xb625bec01d16a7 0x2df4415888b0fe2 0x245c592801d16c2)) (q (w 0x2c965d383c2922f 0x18025bec4d71a3d 0x26f443b4bb18a2a 0x745fbc37117c7) (w 0x745a982df85be 0x87e14a821e96a7 0xb6402181d50ff1 0xb045808971072a))) (q (q (w 0x2aa41b88b5501be 0x2aa65b080030442 0x2d4c16f801d0bb6 0xe4c4d842df922e) (w 0x1e663cc8626922f 0xdc44d8c9bd1101 0x293438e4b53803a 0xdc426b85d5062a)) (q (w 0xfba2eac3950582 0x26e416c4a4d8992 0x1d0c44d4c298d0a 0x1254099869f16a2) (w 0x1de43c987b30c3a 0x135c44587610e3a 0xdc45aa80ef01be 0x1876263865a892b)))) (q (q (q (w 0x36323a1ccc9075d 0x4ac2ea4761868a 0x2d4c16f83d89117 0x208409885d49137) (w 0x1c022eac0031056 0x175400184d71116 0x2d4c3b0801d1136 0x222e2a68d468bab)) (q (w 0x211e4e08b0d108d 0x23ba4e0c12b1751 0xd145704b0d892a 0x20dc24a882a9753) (w 0xbd224ac4231752 0x176c00e8837068a 0x176c53b801c85eb 0xc00e82f5161a))) (q (q (w 0xc5a982df092a 0x78c41b42f5803a 0x78c554801c83c7 0x2d8416f8b5305ea) (w 0x78e44d85d5003a 0xb7e0dd81bd048d 0x83c428843d0499 0x100c2008d0c85eb)) (q (w 0x12561fb8d9e887b 0x8f2043c0871039 0xcec519423d8716 0x226e36681588bab) (w 0x172a519ca510515 0x16aa53bc4a10936 0x12dc5e848b19162 0x1e9437d8a329553)))))) (q (q (q (q (q (w 0x174c0e585e30f5e 0x1a945eb47a58582 0x28ce32f8a3a8d4b 0x2c361fb81f1167d) (w 0x18325a9c3b91bc5 0x1fc4914ba98c76 0xf940f385f097a3 0x332602b860a9887)) (q (w 0x226644c8093149d 0x2ea2527cae905d5 0x22c5e84ba98816 0x333e31d8d6897a3) (w 0xa8615082950ca9 0x10fc32ac2770cb5 0x10fe2f68d8b0bde 0x19566c586550bdd))) (q (q (w 0x9de6c582770bdd 0x36aa24ac1f10929 0x32cc1344d0d87f6 0x34ce70288669a3f) (w 0x8ba33bc33d0ced 0x1ffa117c6f30ef2 0x6a42e74d47811e 0x26dc63d4d638aa2)) (q (w 0x34c2b484ee9ad3 0xb4c583836101a7 0x367e03b89228ad3 0x377a5b1c53516c5) (w 0xccc6664dab859a 0x222e34b888a999b 0x7aa569c3bd15a5 0x1f143e441eb8a62)))) (q (q (q (w 0x1d261dd87488f93 0x38e209ac0e90269 0x1c4471b4c8f991e 0x2b7e1dc8ade9baf) (w 0x10f2202c3bb0809 0x4cc18d443d8776 0x341e1ce8d068637 0x2eb2145c1cb0515)) (q (w 0x2b4c1854bad98f6 0x34460928d108617 0x1b026edcba71a51 0x1a7441046c180ea) (w 0x378e41e81e29bbf 0x20aa702c555180d 0x57a705c3450676 0x12f40084e1980e2))) (q (q (w 0x206c3b544c5898a 0x337c300481b8eea 0x298e53186cc9c43 0x4ac697865f1669) (w 0x27ae03789ea9a5f 0x2202568c12b15a1 0x20c0b74d119a22 0x38ce0f88b929c47)) (q (w 0x2f5271ac69d10f5 0x1edc3504bd583f2 0x1a863c0877d0e4a 0x36762eb8d9d1a41) (w 0x18f46b788a31769 0x30d44dd48a384c2 0x22e603a88b8976b 0xb1408f8c9705cd))))) (q (q (q (q (w 0x38de2488bac992f 0x1f7271cc39b10cd 0x2ade55b82eb03a2 0x2eec71dc0350a21) (w 0x6f41964e3d87da 0x125c3a44e3f837e 0x390e2eb8a9c9c83 0x17d419d8e270e75)) (q (w 0x164428473b841e 0xa5c13443398672 0x26dc318868c852f 0x16cc1fb87910c1a) (w 0x2eea713c5891342 0x2e7a722c5d703c2 0xe24318860d1346 0x26242c486910d1a))) (q (q (w 0xf0c42849a3936e 0xdcc3814851878e 0x19ac194436786ce 0xfdc31883890c1e) (w 0x26dc28e868d0d22 0x125434643739312 0x26244db85fd08ea 0x260a24ac5890256)) (q (w 0x6c1e045fd936e 0xfb41f3846b002e 0xeec1de851687cf 0x391e02c832e973f) (w 0x392603283fd1301 0x3922102c69f0409 0x1624555469f8252 0xe544d48da49557)))) (q (q (q (w 0xe3c63649a98b12 0x3ca724c3b5075e 0x3ce3e2869b0d7e 0x127e23c849f002d) (w 0x2a560e58a9508c9 0x21da654c7051951 0xb042324e4b913e 0x393e27285089c9b)) (q (w 0x25764c6898912b9 0x394640e80711265 0x1bec1298ae71ac1 0x72c3d28d410f5e) (w 0x37823d2c1f90582 0xca419581f10232 0x293e527815e9a83 0x5721b7c36f01c2))) (q (q (w 0x12dc4044de18d9e 0x11d623a889a9ca7 0x388244dc9af0865 0x26be59a83170cba) (w 0x26ba59ac3430cf5 0x306a697cd2f0cc2 0x2faa710c93300ea 0xf4c2f24beb83f2)) (q (w 0xb1c66e41cd839a 0x34be0958d2e9cab 0xfec6974e5783f2 0x31c08a4d2f83f2) (w 0x374c3668c1a9cb3 0x396e1fd89509ba7 0x374a72ec46b0789 0x22ca6e9c3950b36)))))))) (q (q (q (q (q (q (q (w 0x12bc22b48b38b36 0xd9c6894e5f8966 0x398615483b29a27 0x98a1c8cd130722) (w 0x1021d0c3a10262 0x3982020c95d0f22 0xad4134495d8732 0x344e10a8328856b)) (q (w 0x35d2388c7111111 0xe6c43b4e618a92 0x1c6e034871a9cc7 0x1a32732c9b70921) (w 0x11420246398c72 0x183228bc5170a32 0xe8c3494e67842a 0x3ce01180f28747))) (q (q (w 0x2a72734c3e1088d 0x2d72735c1bb0382 0x17f443b4e6d87f6 0x6b60d685c69cdf) (w 0x39c6226804f0885 0x39ce25f84c70021 0x1d0273ac0e50d51 0x6ac467474189be)) (q (w 0x39de121844c919f 0x384273ccbc502dd 0x24a2708c20f0666 0x1a9c3834e7b9a5e) (w 0x22cc43b46a78562 0x28d2383c3fb00ea 0x22cc4404e7d8256 0x3a061ca88ba9cff)))) (q (q (q (w 0xb8a1d0c59b0741 0x1bb40e8825506ca 0x4cc0e78203195e 0x94c57a8a0f062a) (w 0x33d20e7c2c10e4a 0x198451d41d186e2 0x80e0e583cf0ab6 0x318c3d587e70d6d)) (q (w 0x2f6a12ac6130396 0x14dc4b346ed8226 0x28ee521868e941f 0x2fd2631c3cf1941) (w 0x26e435b4ca18c76 0x7461cd81d09d07 0x1a5c309842711ca 0x252443e8a0f12ce))) (q (q (w 0x35a43ef442791f6 0x21f42c7899a91cb 0x13da507c9530c26 0x109c5074aa39546) (w 0x131c3208cec884f 0xfa2507c25708b2 0xd0c0a8884b0fda 0x239e0f988e69097)) (q (w 0x212c6b4c3711441 0x3a1434b88f49d0b 0x33644354e85867a 0xcf45108e8786e2) (w 0x212e742884b06e2 0x18ec2908ba70839 0x3a16304860b065a 0xe7e1cf81fd12dd))))) (q (q (q (q (w 0x1824303805b042d 0x6fc0e0866e92df 0x3a2e20485229d13 0x25e6c180970499) (w 0x362a63cc3cf18f1 0x3a2a13fc5ef04fe 0xf126c1c5a30a6a 0x360c60f8d5f173a)) (q (w 0x168c29a84bd0812 0x14d42d18d04897b 0x148c334860e9a0b 0x3a2e33485228c1f) (w 0x25ca746c00b0291 0x8427e497380ea 0x1e7436b80e702be 0x17ca010c79313d2))) (q (q (w 0x5141e04e8f87c2 0x7c0ac4e91828e 0xdd42ec401f82ba 0x351c43845d98556) (w 0x2f2c5dd4d4782ee 0x44469b4e9383ce 0x3a56318868e9a6f 0x260a74bc19f1269)) (q (w 0x24dc74cc5891846 0x6c64398e970362 0x3a5e1b88cd910e5 0x236a74dc37119b1) (w 0x19da0d8c1b11d2e 0x3a7e2a88e9d8d2e 0x6c674f81b1126d 0x19e2750c37114f1)))) (q (q (q (w 0x2ad446d8ea3866e 0x144c21185a90aaa 0x260c4394ea58362 0x2a52753c6f1136e) (w 0x1fac3f282530efe 0x134c32d86210d6e 0x8cc15382af1022 0x1a5c1b881cb1d4e)) (q (w 0x20cc03a8df711b6 0x24e475289370362 0x3a9470a89368467 0x339a119c2331186) (w 0x195a54ac45908f2 0xd4c5178ce78c5e 0x147446e82ff0602 0x2dd42d787911312))) (q (q (w 0x34b433883291672 0xc861908674945f 0x2dd44c088b911b1 0xc84194833707d2) (w 0x9c067811907ee 0x2312190c3d9060e 0x20d446e88b98052 0xfdc51783d90642)) (q (w 0x9c067849b0232 0x107422c84a31a5a 0x152c063854700b2 0x80c32e841e8643) (w 0x6f40e0860a945f 0x3856450840f1bef 0xe5416081cb100d 0x6fc12c82269d4b)))))) (q (q (q (q (q (w 0x2292113c2650376 0xdc44378cd91b2e 0x6429f896b0fa2 0x32ba753c015001e) (w 0xa2402180bf0046 0x369456c82e50446 0x1ce43928253075a 0xb045808e950ff2)) (q (w 0x224e1b88893072a 0x2faa22fc39508bd 0x3772657cdfd19be 0xa9c2c48c2f06e2) (w 0xd143b082df114a 0x22161ca8caf110a 0x643d0833d072d 0x99412f8015001e))) (q (q (w 0x22647528786872f 0x226600a800f0032 0xaac1b287b709e5 0x37f413a845f0e42) (w 0x22641a287870396 0x540078019110a 0xd0c1134275872a 0x228413a8396844f)) (q (w 0x5411387d11d4e 0x182213ac019001e 0x22b40de81c11126 0x89c3e88275072e) (w 0x640078015116e 0x190c44b841c84eb 0x5459f86090c76 0x7040dd85ef037a)))) (q (q (q (w 0xb040fc8a7c86cb 0xc946d687a10f0e 0xdc400a800f0032 0x1e1c68688a4864b) (w 0x28941a286970f42 0x1e341f7822b05e2 0x540078019064a 0x6ec2f885ef0902)) (q (w 0x22a41b287a30382 0x1f4475388a104ea 0x3c00a88b7044e 0x9d641282278032) (w 0x7040de801510c5 0xc96368859e85e3 0xd960e081bb0bdd 0x221cbc5771b61))) (q (q (w 0x2616080df01de 0x7aa22fc9e11ba9 0x1b4633f84630ace 0x1f4644489130605) (w 0x7060e081bb0f4d 0x28ba3d3c39d0d1d 0x9743d0486381d2 0x224e2ba8510910b)) (q (w 0x1c4418081110709 0x9940dd81bf04b2 0xddc3e843859112 0x540df836306e2) (w 0x15d469b47118376 0x222653b841c8fa3 0x30ac18a80651ca9 0x10ec566815d003e))))) (q (q (q (q (w 0x36c07386a8912f 0x22a6298850c9133 0x107a456c5470a11 0x28be26b86c1172a) (w 0x86233bc5510ced 0x151444942198a96 0x29de2d18d909127 0xeca566c5a11b21)) (q (w 0x1432657cc6d047a 0x41c3cf41098212 0x1a5c3724d3781ee 0x377620586669b63) (w 0x325e06c81cb192d 0x27a44bf896909e9 0x37f61a0867892d3 0x2a6203cc07914a9))) (q (q (w 0x10546504a558a86 0x3a9634b8d729cab 0x14246a883e103dd 0x38ee01c8e3a9d4f) (w 0x3a9c754c3e10d89 0x5720f7ce3b03de 0x2ba60958ad915d2 0x35d271dc6290bd9)) (q (w 0xfec4d74ea79d52 0x12bc4d049af83f2 0x138c45445878b0e 0xe401a88a89343) (w 0x174c2ad48a989c6 0x157425083e68ab7 0x12862718c4b0a4e 0x3aa630384a70a45)))) (q (q (q (w 0x3aae032804302b9 0x42664ccc917ad 0x2d6a756c5790ae2 0x3845134b5b882a) (w 0x69627381a481c3 0x16d42d7848f0971 0x6541aa819c944f 0xd560e5855a832b)) (q (w 0x25aa228c5a108a1 0x103c561455b8a7e 0x4261f181089587 0x17c2757c5710a15) (w 0x151c1f08d750cd2 0x224e08288929d63 0x3ace27380ff0a15 0x243a538c0d714e1))) (q (q (w 0x34540bb850b005e 0x224e0d485751126 0x1ca450d8c6d193d 0x16d42c284b3095e) (w 0x1cdc3ce8c711a8a 0x1b3c36a86d7132a 0x1a045888626921f 0x12bc3ad8695193f)) (q (w 0x26544f487bf0966 0x35141c683b28f7f 0x1efc2da879d0e72 0x1efe4ca8c7118da) (w 0x1e4c2da85851cbd 0x48435486ab0f7e 0x311c6168c771892 0x33dc3814585921e))))))) (q (q (q (q (q (q (w 0x118c2bd47bf92ba 0x1024008490f88b2 0x25cc2d9497592ea 0x30b65678bf092e7) (w 0x28a6a2c6970705 0x5f2051c45d0aee 0x1dfc63c417d8f52 0xe6c54947a98fca)) (q (w 0x30061578c0098f3 0xb243ae84df1b79 0x1d763308b4689bf 0x35e23d6c9ef0f59) (w 0x2c08a4dbd8a7e 0x1c943da85fe9cbf 0x2d365a68d2a8bff 0x34f221ac06b0869))) (q (q (w 0x16245c04eb58836 0x3ade069835c9703 0x1fca75cc2c711cd 0x17fe34787f90bfe) (w 0x2222133c58904cd 0x175c5fa860900b6 0x16c5964ebb8c06 0x19fa75ec6070c12)) (q (w 0x3afe1ae866f0ad6 0x19ba06ac2d701a9 0x31c06485250ace 0x1284067866e9d83) (w 0x3b04285850d0ac2 0x348a067c5d709c6 0x15861f384a18c52 0x3b06035806516a1)))) (q (q (q (w 0x148a761cd9711b9 0x246a762c53109c6 0x22c687491b8726 0x246622c89189a1f) (w 0x16aa31cc6390d21 0x13d22d5c58d095e 0x149a763c0e715a6 0x5141964ec98836)) (q (w 0x10347344ecb85aa 0x31c1e14e698102 0x22d67628d93116a 0xeaa6c9c0131cbd) (w 0x138c2988d51116a 0x22d61ca8d888757 0x32521acc359052d 0x28a72fc3e31d22))) (q (q (w 0x28e0d4800d0202 0xce019848307dd 0x9e61a98279052d 0x83c19986f70d71) (w 0x13ac0a4429783ba 0x116424d8ce68def 0x228e15981b51146 0x2ab468e866b15da)) (q (w 0x308a673c3411772 0x4845a84c238b12 0x104c563411b8236 0x2a862768aa09d9b) (w 0xb3417f83230d59 0x1e0c15183308d5b 0x1f6420e42a38426 0x182c2518ecf8036))))) (q (q (q (q (w 0x13b427580130bae 0xd4c18f82fe9da3 0x333c00d4ed3859a 0x17bc24083ef199f) (w 0x15a44bb82f70be2 0x139c332800d0bae 0x34627680d109d6 0x3447698ed10c11)) (q (w 0x3b3a065c5d70196 0x182419884a3028a 0xd6c33e80130c16 0x175c16680cb0cde) (w 0x17bc2408cce81a3 0x25dc17c88010be2 0x34435680ff018e 0xd741ab867d06b6))) (q (q (w 0xb342eb80cb0cde 0x3461bb88548197 0x175c1098d1b04d1 0x319217bc0cb0032) (w 0xa8c196826905f2 0x32c00c82cd018e 0xc0a276c5d705ee 0xa0e0f285ef0506)) (q (w 0x25044ab8b151299 0x250c4c188768d5b 0xa0c62c826898cb 0x6406582f709da) (w 0x2f6a065c2cd0bae 0xbde0f38c431002 0xc0c13484ef17c9 0x1074400862b08c6)))) (q (q (q (w 0x2c0f38c430bde 0x2f96628883689db 0x2f940928c5110ed 0x145619a894d0a2a) (w 0x25dc1e28b390bbd 0xb3408c851505ee 0x182c10a8df70196 0x14562eb86ad07ee)) (q (w 0xd5c33784d51c5d 0xa0c181894d04d2 0x248c0f38c431002 0x37dc10982150a2a) (w 0x175c35683f70c16 0xf0a28ac0cb059a 0x1e0c0de821509da 0xb342eb86090c0e))) (q (q (w 0x3b341e044ed8196 0xa0c2f880371002 0x32c16685d703ca 0x190c32285c48507) (w 0x157c22e83ef0bda 0xd6c33784ef0aca 0xcd419885570a2a 0x182c5d38059066e)) (q (w 0xb342eb8ecd042a 0x177e27686310196 0x1ab6321876f1245 0x177c1e087838bda) (w 0x9a427680cb0bae 0x157c2e245df8506 0x191433780110aca 0x155c1ab863b0c86)))))) (q (q (q (q (q (w 0xcdc1f583030a2a 0xbdc2f885ef1002 0x177c6d581e71886 0x18c416685d704d2) (w 0x107217bc28309da 0x182c02c83c31886 0xbdc109863f0546 0x13b406582cd0bae)) (q (w 0x190c3b788b68547 0xa8c0dd85ef05ef 0xbc2151c5d709da 0x38ec00b44ed9cd6) (w 0xd6c33784e507ce 0x181420e80590662 0x32cc68d8269059a 0x18ec15184ed0bae))) (q (q (w 0x8540f3892286b7 0x17c45dd83c08a2b 0x190c3b785148aaf 0xd6c30582150aae) (w 0xa8c27685d70196 0x8542ab8c870bda 0x32c2eb835b0c16 0x155a1adc2a309da)) (q (w 0x181c10a83c303ce 0x13b406585d70c12 0xf843c145158546 0x14541ad8ecd1886) (w 0xa8e06585d70546 0xf0c2f686ad0c0d 0x32c2ab81e7190e 0xbdc304435b8bae)))) (q (q (q (w 0x175c1ad81bd06ca 0xd6e20d8ac685ef 0xf041f5863b0021 0x17b40f386ac8a2b) (w 0x9a458285150be2 0x181c6fb82130506 0xbdc06582cd0c16 0x14562eb82a306b6)) (q (w 0xfac0088b051a3d 0xa0c1e181e70be2 0xd6c17b80cb059a 0xa8c28a84150bae) (w 0x6ec0e08d988197 0x145420780cb001e 0x175c151835b05ee 0x249c4c188708197))) (q (q (w 0xa8e522868e8507 0xbde1cd859b17c1 0x2f4a28ac13f17a5 0x29d450e4557828e) (w 0x17161f385ec8acb 0x143428485711b25 0x18b46dd45df89ca 0x18162eb83e70b8a)) (q (w 0x1432316c4d90ead 0x2540158d1d0cd2 0x110c22484d10c92 0xf04224463f8a8e) (w 0x11742d246ad8786 0x82c545475788b2 0x20046b588bf0c12 0x1e0e19f85d703be))))) (q (q (w 0x286a45fc9cd1a8d 0xa3c18b4a7590fe 0x3b1c27e428f862a 0xeb41388682958f) (w 0xf6c27c468386ea 0x15b42b9880287b7 0x4ac3bd8318974f 0xa7c10b477b89ae)) (w 0x333e0898e9297cb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(3,8449581680390435315910),(4,421964425907086625676175469955228434079750),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,761166616981053492),(15,153933305790469),(16,194069506760709),(18,56493954600969034386773374402056871957),(19,1121523314164293729),(20,8412530502476195242009),(24,125355601207437),(25,116561655931021),(32,53332152868895),(42,1035941177416278159),(54,8523413677835724071074),(60,8523224521153614848135),(61,972888033719361671),(67,614081131044552416204174696464),(75,495231632795869496454140788870),(81,1013422626637553797),(83,55531914534989),(91,62870636581021727692275848),(93,15089819494550180372486),(96,436896998315597879),(97,10404368998033204142103),(98,59380138229840),(101,127008962437301),(103,4685803661178187157829537433280644),(104,116558702215229),(105,117661972979867),(106,7748474768760792842387),(112,1387137824704405529),(121,25388807397082652290990086),(132,7969952822025367265413),(141,14647012049144898576388),(151,12617964804669790478343),(154,25691666153878105062809606),(156,212945636025492529259076435972),(166,117659959230615),(167,954848893111279751),(176,12685050012),(182,1117016417478754461),(185,7969822186296534294537),(190,4058747622507218919465),(193,1603336997177827369),(195,495452590369857609),(198,23623114783),(199,193520556761168),(200,3800308532600855928854),(202,66497561681378247422673036),(204,7564052382712339865754),(207,136903627563161),(208,14130629332913430413334),(210,972894630655205523),(214,68010268698602297355346065),(216,1121512867729973332),(217,193520556646417),(218,127006881996969),(219,999917328870719511),(220,1031448570488856661),(224,15369609379),(230,13134536697924534214661),(231,589386673847065438610858651662851745628200),(232,7248191519),(233,881501563282706316697627066372),(234,71946493676245762537683182017566621702),(235,10773389486384832880644),(241,92915846799445),(244,810742502202318980),(245,75264118773201901591314632),(246,1026915284316102788),(247,66498890031621680764616869),(253,10920936384940078211079),(256,886453927976544622506294968326),(257,30528992889953937791459348),(258,49183504813245866964854251157456994308),(267,819750800968704134),(268,616561847453757594453954560153),(269,1035923583082487942),(270,1035927981128999046),(271,1035927981732978822),(274,3800484190580992712745),(275,1335449),(276,7969961829224420925593),(277,136903493353625),(278,7859159753297432559769),(279,15348082927576656674823),(281,75264044941172009836642377),(282,495449291163623449),(285,972895728220299359),(286,1819512527802261548),(288,56628540252201),(290,828758550046359685),(296,16846135482),(297,3547445),(298,58830650515497),(302,463924093772029977),(305,423386197889835030),(307,436896996771946521),(308,102266259734690),(313,981897982156128310),(314,1335320),(315,8707894651362471190696),(316,105016045478050),(317,1153052361793077452),(318,968391031363379333),(319,8707894651362471116941),(321,210021083840584),(325,7261835529744121302002566739337220),(327,767611684168060962188527058950),(331,9187518980838741319813),(336,140753327480999),(337,7382482992),(346,837766849014022289),(353,169328750534692),(357,262462330902642123870004674578),(364,210013231177783),(366,3136315831685432770568),(367,101166882300067),(368,51682885427225),(372,15643221817860978671645),(374,136902688047257),(376,127007955943587),(377,1540278906014556182),(378,571996610465446166234165280937),(379,60478978392095),(381,9482666895913900122247),(389,462801633311871894194208710472142482882564),(390,15237452002731239989271),(391,2693409303239453777942),(392,7047484998006233858196),(397,3800421137435886804999),(400,338959623313445785767220354047211844935732),(402,2150173131189928875084353894891550),(412,69823804974946435258982551),(420,1116994424628510761),(423,990910129817165977),(424,15975159623998677336090),(426,31133566403653505653219348),(428,860284847150874779),(429,1040455773166428295),(430,124258908332187),(431,270246217769074719),(434,15839568035),(435,1819512527667970077),(438,1013398437112283152),(439,238710573406298120),(441,1022608294705032921024213737494),(448,47834258989081),(449,140754200305817),(450,117110337724468),(451,3210003715043230998548),(454,1783483730783207455),(456,14906410421715883859997),(459,68010268680581851062206621),(463,495452590638030895),(464,5838921759),(465,1720435537103675423),(466,1564854),(468,1035950524204638342),(469,9187478468785342161058),(475,80273342496835),(480,887298196832829572),(481,896305396087570564),(482,950348591616016516),(483,124804368744580),(486,486444290798141513),(492,140754199961769),(493,25692699239116721896062996),(499,1031444175731146949),(500,1121498015665127448),(503,954875284611965060),(504,1026932878649892996),(505,1026937276696404100),(506,1026937276964839556),(514,262474119257666047147497807878),(515,6653437517734143567478510691319814),(523,8302007728900203028615),(526,963883583378350214),(527,12544240880419607224340),(528,1035945575865442438),(531,7181353014),(534,14130701413051953504329),(535,14966071351),(538,12101424440460393521157),(539,47834259308575),(541,3449113),(542,262474421489161483201370275844),(543,633896635187098682454921609384),(544,1013431426018943123),(552,1013430327178879126),(554,21542740062),(555,15053020595190753755202),(557,923326993851793540),(559,20737073181),(560,932334193106534532),(562,11363649245956354228265),(563,986377388634980484),(564,463901001410486280),(565,119860593524899),(570,28412966742131482971783188),(571,10478097448975510773780),(581,279253416688271382),(584,210030344020047),(585,1873511190358032392),(586,15238050989730165088281),(590,75264155684704446714396840),(591,1076480171736342663),(592,127008962617540),(596,253981),(602,1585320401457225745),(606,8302003220902126739618),(610,1013429776953188485),(613,7563957791726800871560),(623,441400595929415699),(624,10367462027677024051225),(630,1040457422367006883),(631,981902380739747986),(633,886396201694690895436865437737),(637,1932090974889607188),(650,8523224525002509590663),(651,56826647007791321735487001621160362056),(663,1031442526463664276),(683,8523364137141049639047),(685,136903627546777),(688,8523427206229543993549),(690,216189826221916168),(692,619038331847659695132846284983),(706,262472607915901564626158215193),(707,3579060206902843064342),(725,193520556695625),(728,209463475421264),(732,8302003222551192674454),(736,136345280987161),(738,8707894651365021622478),(740,77379554476576516559077533),(746,75264155630643656852258966),(748,24741763383304),(751,66196658576715274691739783),(752,1396149973305188390),(755,107598382897339361951031332),(756,55617266207344130883035289),(766,27716673567),(767,495452588020785190),(769,140754200305865),(770,4685803660875844981924644397580420),(775,71939609662750368669941926),(776,900767759733424153),(780,1261038133911388179),(781,210013633912911),(782,1153051260737888432),(783,126034243319974085320417305),(787,1639370194458083372),(790,1878052727767605274),(791,130307430383788),(795,8449626707038980866180),(796,1720576275129286734),(799,349851650101857587602992896449732175511649),(800,131407076245678),(810,77379960349987631531458728),(817,235302065684530),(819,68916741666351189388239046),(827,1153058408905498777),(831,16846110906),(833,208928684621869),(835,454917442461081641),(836,208928684605485),(842,1531279404750774345),(845,1751936540138848260),(846,47834460512287),(847,423386198627786759),(848,12654930343813439741990),(849,819708464871432246),(850,591805162583386717836973244550),(851,32038674262801896899411984),(852,1823994134176776196),(853,1842008532686258180),(854,65289410579971019784634500),(855,2629692),(856,66497856748212035271245852),(857,15384863813639971684378),(858,3113197),(859,25502253109),(860,1121496924677243028),(861,963862685744357416),(862,1040453574143418569),(864,84628017435285879810891796),(866,8449559153044570308740),(867,10404224882845128286229),(868,3252503),(869,954875284611965065),(872,75869282695312814160543930),(874,3514649),(875,3547417),(876,3186971),(878,3318043),(879,3350811),(880,3547421),(881,3383583),(882,140754200207561),(884,3252517),(886,8449568153646822473861),(890,27917795388),(891,7933050311282242281606),(893,3547433),(894,15495544278082228994074),(895,14352044320389790793794),(896,819702966440607769),(897,1819512527466643500),(898,1842030525603495980),(899,67703646360091815833837593),(900,12130544221903226470881691335905116169),(902,14499618272979467206722),(904,14295523389),(905,1126024165952250003),(908,436893149219553288),(909,1261037035473543173),(911,229253879316557),(914,3547447),(915,14794766178158820032578),(916,14942340130748496445506),(917,1860038329258098714),(918,1540287703517159497),(924,3547457),(925,9187518997881305768086),(926,68915560935102388437680260),(927,3252551),(928,1540282755445891091),(929,279256163923689480),(930,12618036865013211799574),(931,8523395679381877997718),(932,30830486416546749686530052),(935,810740297608003609),(936,3481929),(937,1783483730447679532),(939,123160269340877),(940,3318097),(941,14610298737421724516418),(942,1531279404348022835),(943,229254751731762),(944,136904298537113),(945,262472305868950137102397882384),(947,3318111),(950,10920927384338228887560),(951,140754199961781),(953,1013428676904648840),(955,175925887311889),(957,26297272838396777641328665),(959,3449189),(961,4827785483186072899830664922415257),(962,80273342496875),(963,756685010740740136),(964,136903694672025),(965,1026900988382969956),(966,900800198816596040),(970,15385413319317783224388),(972,32947139744644019507281964),(973,954843394345042004),(975,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(978,3984960646211910934569),(979,210014103363639),(980,14056905429558061867081),(981,3481957),(982,2924897),(984,65289410679057909577621637),(986,3449191),(987,3481959),(988,55529900974121),(991,6490633545776819385620020783841321),(994,548888),(995,684627416702812184),(996,15717068780757343856017412),(998,1008886589873487968),(999,25502253115),(1000,1013428127954018461),(1001,657604719426961424),(1002,9187302791011042304024),(1003,15385039458423552778281),(1004,125909249663177),(1005,1040455222470844551),(1006,51177427936563469212387987540404125700),(1008,1333121018059104264),(1009,8449581680390435315848),(1014,450589),(1015,1031448024021803144),(1022,981897982156013608),(1024,8449626715836416032917),(1025,136354073264332),(1027,34088417640484),(1029,188022998622275),(1030,1031448023216103557),(1035,1261030437329993745),(1037,12581143367518601535526),(1041,210014103674967),(1046,1121500773102297223),(1047,1116993323170717828),(1055,13134536697925339521029),(1058,1031441426817818788),(1059,3210116313280386842655),(1061,1157562005848293529),(1064,69822218352273219801628804),(1073,102762421292392473237463065),(1079,80273342496798),(1087,193520556679241),(1089,3539004),(1090,450654305036616297564489834521),(1091,1040449724912705683),(1092,633893310308999296356407574662),(1093,1121520017173192864),(1095,1031441426146336915),(1096,1950113068638199830),(1097,557138307531822040482724389012),(1098,13134536697924198506501),(1099,69952773394358380187960934883754450966),(1100,14942245541958624911366),(1101,2951807853050911178760),(1103,21475328031),(1105,4827785482883915231904952137121961),(1107,279245718563225617),(1108,1121514519010779269),(1109,8301940153461960220805),(1110,9187469457737461080260),(1111,1153058408234393753),(1112,30528956037004786034933833),(1113,391851652568784904),(1114,175925551767569),(1116,68916667739741308687400985),(1118,68010047175511386971357332),(1119,3732359554131351894541599047352336),(1127,68010268698602296885616785),(1129,210028196233263),(1130,101717107875892),(1131,454910297112125469),(1136,46734747344916),(1137,2150170652891482066175843270770732),(1138,25569353822),(1139,2150098843603716459575852614696964),(1141,10330568534578782437383),(1142,983027757818548728225922727940),(1150,15089828501747556081668),(1153,1396163716932083743),(1155,815235655193903188),(1157,136351656370261),(1159,123160135065756),(1160,7859141737249454194841),(1161,959366236432547868),(1163,3468379745757912539167),(1164,15034212557),(1165,11437445226700862644246),(1166,1071983720276615337),(1167,136343133036567),(1169,136349240836228),(1176,222108462866476),(1183,229254013558861),(1189,8449599696438547423365),(1194,1396207697866973206),(1198,21475221545),(1201,792375319181330021054232731685),(1204,15385039467770274152484),(1205,136903694655641),(1206,12618036868861838114889),(1207,8781690634856698331304),(1208,436896998315450390),(1209,29319919473868719998050326),(1210,8043748802220925706402),(1211,855785096552554646),(1212,6936804533563372576901),(1213,210013029589023),(1214,1540282755446382614),(1215,3416421),(1216,3468379737509561810952),(1217,25636298783),(1218,53332622614557),(1219,11363577188362450542617),(1220,3383639),(1221,2810185),(1222,3383607),(1223,7969930299079226695815),(1224,13135613059885548773412),(1225,210013230915615),(1226,3416445),(1227,436900846740586518),(1228,3416124),(1229,7248552030),(1230,55531847532621),(1231,7564052382712138514580),(1232,1121514519011033236),(1233,15238051037014467027031),(1234,1261055728110739476),(1235,732948758531360015135107252228),(1236,436896996302168086),(1237,23019110462),(1238,1540282755446104086),(1239,31133049917338539434254358),(1240,16643711036),(1241,186922815889428),(1242,136904298635417),(1243,3383679),(1244,3137917),(1245,6308741180),(1246,5838962719),(1247,6936791021115222950025),(1248,100061396803607),(1249,1008859098928291895),(1250,1013428127551529110),(1251,7969952822025367224453),(1252,7969952822025367494789),(1253,10331131490581531009032),(1254,119302649348120),(1255,119307280056392),(1256,119303454654488),(1257,3800484190580992712726),(1258,8412530535465772695652),(1259,136904298635433),(1260,3137596),(1261,3137889),(1262,210562987049040),(1263,101715093651496),(1264,3121461),(1265,13245226163519336554518),(1266,1878056575655624781),(1267,1720563079983022159),(1268,3416405),(1269,2287612460463764455441),(1270,1040455773166575782),(1271,3514721),(1272,7969961828125110313095),(1273,1771072099553237975048),(1274,228704928907344),(1275,8523368657784919367830),(1276,3449173),(1277,1720458627049250840),(1278,63475284052849770200481939),(1279,8302007727800893153481),(1280,1261055727171215367),(1281,8449622213886123122823),(1282,25636356151),(1283,25502195757),(1284,69521204585161854402232454),(1285,1715931938080702534),(1286,2629943),(1287,1035940627727360165),(1288,2951807851951399550984),(1289,689132662241525788),(1290,7969952819276588228756),(1291,65288783476248604302254213),(1292,2629913),(1293,262470492037476332793191841836),(1294,21475229727),(1295,846777897163399315),(1296,491575),(1297,7933005284632488460420),(1298,136903493345433),(1299,12988021090697735634960),(1300,810731501514899477),(1301,186926976639044),(1302,972890232944377992),(1303,250090185208498719256916205588),(1304,3416373),(1305,30528513261094473547677716),(1306,436896997308817430),(1307,25692699239112873404039188),(1308,119307279974472),(1309,21542846526),(1310,436895898468384788),(1311,9150598490336890831049),(1312,1071983718196240553),(1313,3137857),(1314,25703202864),(1315,15384967400829514850324),(1316,3514709),(1317,140754199945385),(1318,8301989711202689261700),(1319,2213847999418284015624),(1320,3383655),(1321,60479649480735),(1322,136904298897592),(1323,131407076188334),(1324,1153052360450875589),(1325,136903493230745),(1326,53332153114644),(1327,270246217567690774),(1328,21475328055),(1329,1265541735216627734),(1330,1013431976379195542),(1331,123151745278007),(1332,3121509),(1333,2531388),(1334,32988905898004),(1335,454896551270359060),(1336,81917643251765),(1337,972895731307806868),(1338,58488181990141856815158426107096973356),(1339,8302007728900404797575),(1340,6510329916),(1341,125907840344228),(1342,32989040230438),(1343,64987179116064012466552977),(1344,25569271895),(1345,5704687645),(1346,1008859098928267289),(1347,59379936641084),(1348,9187433413538822389784),(1349,851279847053607069),(1350,170427993702438),(1351,27649359932),(1352,6510272572),(1353,507964),(1354,8707899143418367312046),(1355,180324806451241),(1356,136904298922168),(1357,1010191111911895880212456988738),(1358,1031448573777617060),(1359,69219342056131922356371588),(1360,1017933924859789459),(1361,12545173125540996358164),(1362,3449175),(1363,6510215228),(1364,12101501001654058950673),(1365,27649646679),(1366,136903627808952),(1367,436900846740586566),(1368,53332153090118),(1369,1540284404713701427),(1370,6510272565),(1371,6247244631740855176926266120110086),(1372,274854729019115366590001463342),(1373,247718872306884616),(1374,136903493329049),(1375,391859902127611959),(1376,1724930340168548422),(1377,8523409190731657060548),(1378,3449161),(1379,841831266384576189692098322438),(1380,436893149219569672),(1381,3579091732649990471688),(1382,8302021240249378291847),(1383,3137847),(1384,83568722632727),(1385,32039670540121858879045636),(1386,1261038134985170951),(1387,53331683106847),(1388,1387141674270367780),(1389,3449129),(1390,10920801280799883444249),(1391,262473514794756239832910438404),(1392,1153058407294894233),(1393,828762948898160788),(1394,2793801),(1395,1333088032240345093),(1396,26296350433634148675690504),(1397,9445746397714998100125),(1398,64382089111547529435299997),(1399,21475287088),(1400,209469179699254),(1401,846777347407683732),(1402,1396149973036736550),(1403,13134536697924198768681),(1404,6510329918),(1405,53332622835774),(1406,6510215199),(1407,77682671420237203461447816),(1408,3691421734),(1409,16644276311),(1410,1017933926738911410),(1411,1126024165750956215),(1412,1878060425020088388),(1413,3514711),(1414,127008961519655),(1415,12618036865012607475737),(1416,3113005),(1417,846777897297813668),(1418,53332153114694),(1419,136904298913976),(1420,10367398970685036765209),(1421,8523251547150365376687),(1422,436879403780456479),(1423,1153058408905744568),(1424,53332622688316),(1425,186922681532467),(1426,60150848751903525773131908),(1427,12101424440460527869977),(1428,262472608284849956897687650308),(1429,140754200223957),(1430,833265998501306502),(1431,21542830140),(1432,7248248880),(1433,7248191536),(1434,1153058408301502617),(1435,16711950520),(1436,1564845),(1437,1121499673590669445),(1438,828761849185280148),(1439,127008962560166),(1440,8117414155484147056661),(1441,279249566853939220),(1442,117657945956485),(1443,1531279404348096585),(1444,1153052361792815276),(1445,10920801280799883427865),(1446,14056873894463186116633),(1447,1031448570488332308),(1448,1787965337157812228),(1449,262470492295739760873408970758),(1450,46733271146516),(1451,1873537579912208404),(1452,105016045437084),(1453,8523409190731657134287),(1454,12101392913613734617113),(1455,436900842579329032),(1456,5704687641),(1457,1040455223679312073),(1458,15975263202941212065817),(1459,75264155698215245596508328),(1460,972895730301067411),(1461,75868175800576053846638739),(1462,27716730935),(1463,981897982156251301),(1464,1261030437330010129),(1465,1117010917370028164),(1466,14362091615),(1467,25570230369),(1468,8412616117598292582454),(1469,1121499673590669476),(1470,3800484194429417726025),(1471,130855843790957),(1472,436896998315180052),(1473,8486475169636828758163),(1474,117651435364375),(1475,756683907134595081),(1476,18858385488),(1477,436893145997934600),(1478,1121500773102297238),(1479,93695551328666361425813529),(1480,8412688192242479177875),(1481,2287643984011888607240),(1482,2793753),(1483,136904298799288),(1484,9150490364358582894632),(1485,3481897),(1486,972891882211819653),(1487,188022797295683),(1488,13134545706772720951337),(1489,1531270607113789465),(1490,382851049981132820),(1491,1117016417478811854),(1492,127007486189734),(1493,33551491928950896100589612),(1494,1720431139057418284),(1495,972895731106242695),(1496,108202661326193491427246103),(1497,116554742882388),(1498,16643768380),(1499,7969822193993922060423),(1500,136903493492920),(1501,1031448573777313925),(1502,3800421139085892173844),(1503,1035947774888738918),(1504,999917878961578119),(1505,1035945576267300947),(1506,127008760733831),(1507,7969952822025031950489),(1508,1022420481855627428),(1509,1022418282630906004),(1510,968391031027835033),(1511,8302021240249378193558),(1512,1117003218775326857),(1513,8523224525002509566087),(1514,255041945254959779763485745174),(1515,8523413684433464918150),(1516,103915594285212),(1517,8449437547608159715461),(1518,1076461478293684399),(1519,828762948898250902),(1520,60479448268848),(1521,123151745474620),(1522,819747502366515334),(1523,5838725149),(1524,8301827554674377588872),(1525,108202661339699891323461673),(1526,47834258989078),(1527,828762948898046100),(1528,1396163716931960863),(1529,262472003526792244406432153644),(1530,130857387729094),(1531,123151745474613),(1532,3579051200253008257049),(1533,100066027610166),(1534,126454307012669),(1535,109961632350269),(1536,47831507525649),(1537,210012559884319),(1538,436896998315450393),(1539,136903694672041),(1540,136903627710648),(1541,382843353399738388),(1542,382843353399721992),(1543,382843353668198408),(1544,126037453499358650271703108),(1545,1878056575655624777),(1546,14647012062339038109700),(1547,210013231210558),(1548,64079746868077093224218708),(1549,1261055726500126728),(1550,436900846606368788),(1551,8191327264457543311495),(1552,6510329911),(1553,25703489623),(1554,6510305342),(1555,23623114843),(1556,53332152909879),(1557,1396149973036507155),(1558,1724926489730007071),(1559,27716730942),(1560,1396161518378606614),(1561,3136225745946171088916),(1562,2031679),(1563,16643792991),(1564,207993875794555023565875363844),(1565,13208332681418425950249),(1566,8117540287063797440669),(1567,2031713),(1568,8117540287063797440645),(1569,1031448572972146821),(1570,99135643833552435346219033),(1571,119996218156275477900419097),(1572,1261048030589820950),(1573,69823657410009289765077124),(1574,15053002578593220976646),(1575,3137817),(1576,7382769758),(1577,544758603763801647820906610716),(1578,66498484090639526938181777),(1579,25635987503),(1580,127008761045158),(1581,7969961829224622252167),(1582,262470492148165809933201719312),(1583,8523395679932775022793),(1584,7748142940296344128765738736795692),(1585,1603340297994674249),(1586,210021755043936),(1587,7895593803354762059784),(1588,3113067),(1589,1878057676240994354),(1590,1819512527466668073),(1591,229254953082957),(1592,3113019),(1593,125909249401001),(1594,3456759802610970293228846808983953707041439748),(1595,1261054627659587589),(1596,491551),(1597,25636462686),(1598,1121515609998917656),(1599,905332389907144840),(1600,21476384830),(1601,2621499),(1602,9187442429540881317972),(1603,108312969494662),(1604,21475319839),(1605,463924093772275785),(1606,1603336999258398793),(1607,6789217066326523355284),(1608,1711567976228552748),(1609,7969822190145161560087),(1610,1040449725718405270),(1611,3726634145196720463891),(1612,972895730300797023),(1613,1878056575655616589),(1614,210013231112254),(1615,208931637723212),(1616,127008962633926),(1617,1116922946707988488),(1618,25502031949),(1619,269902968788186869195566759980),(1620,33551602663459632861003820),(1621,1002834194426917858628946395202),(1622,8412679160296561352741),(1623,122113314174698170788184105),(1624,123160269398222),(1625,127008761110703),(1626,981902380337037398),(1627,3547195),(1628,483359),(1629,279249567927812104),(1630,3113149),(1631,1531279404347629573),(1632,25703202876),(1633,13208332681418425835527),(1634,186923084324932),(1635,279256163923705876),(1636,8523413684433464918167),(1637,227056533880894),(1638,1040432131384615062),(1639,1031441425005715589),(1640,31133566403654604560826376),(1641,8523368657784785150088),(1642,436879402975092761),(1643,16846110911),(1644,6510051359),(1645,68916741670855888258367620),(1646,262463237744553761983627837444),(1647,2941239),(1648,2150158272886700134584118252052486),(1649,75264044833085625088704680),(1650,1548350),(1651,338960786671930494340168389144995450560609),(1652,75264155635147806638129303),(1653,176481749901320),(1654,130855843766437),(1655,6510272574),(1656,819740900598726710),(1657,507933),(1658,7248265276),(1659,14942340134597927993410),(1660,14610298741271156064322),(1661,1008926177124515936),(1662,7859218307238809895077),(1663,1153058408100339896),(1664,1585320401457192977),(1665,136349911539743),(1666,9445746393866841956512),(1667,495449840583925815),(1668,125907840303268),(1669,31133418946813199999639560),(1670,3800466176181677776937),(1671,7785431311701242953865),(1672,1116946039740973081),(1673,8523251547150365376647),(1674,7969822190145161560199),(1675,6715425574331791884309),(1676,990912328840544404),(1677,125909249466541),(1678,1121527164602957921),(1680,129757876101284),(1681,129757876101316),(1682,972895731307823254),(1683,6678478045741919027240),(1684,1040457421293019271),(1685,12544240880419002884121),(1686,1121527164602982497),(1687,3800421132487614603289),(1688,9187518998432739565764),(1689,10330933333846187515924),(1690,8449622216635707965641),(1691,7896021699202881994838),(1692,1153051262080065712),(1693,8449437547608159789189),(1694,7969961830873688367239),(1695,1531279404348022804),(1696,3854113441943198152676959230550089),(1697,53332421566486),(1698,16711950489),(1699,534845713462633787397194891280),(1700,2150158272886700134584116373004294),(1701,12617964804669589348377),(1702,1126026915805282482),(1703,1387141674270367764),(1704,990910679573217413),(1705,382843353668198422),(1706,229253879316548),(1707,8449626718586067517589),(1708,175925551824927),(1709,3210116319877456404500),(1710,188572754436151),(1711,999917878961954963),(1712,11363649242107862130708),(1713,77380439947315850935247001),(1714,436896998114123807),(1715,9445746397716005183689),(1716,450613),(1718,21475344437),(1719,1040432680737775752),(1720,72241804197143180798927044),(1721,140754200305877),(1722,8449581680390569533588),(1723,8523368657784315347080),(1724,136903694557337),(1725,972895731106570390),(1726,2211045120615058287348242096439340),(1727,9187325324955051303060),(1728,972894631594926228),(1729,1013428127752904905),(1730,279256165937201174),(1731,30240126787606),(1732,175926021529617),(1733,8707894651362471149736),(1734,136904298659993),(1735,25636487223),(1736,999917878962176135),(1737,810733705035423879),(1738,16711950552),(1739,16711950551),(1741,1819512527668027438),(1742,8707903660211597377704),(1743,9150274191577006022788),(1744,215426352508498191853126230041),(1745,170427993702422),(1746,170427993726998),(1747,169328347856932),(1748,1261048029516054545),(1749,1031424932129742981),(1750,136902687924377),(1751,972891332455989384),(1752,136904298897609),(1753,9187437916045448609949),(1754,968373436022988947),(1755,990910679572709523),(1756,8117288054694580748349),(1757,127008962543780),(1758,136903627448473),(1759,1071983719337238694),(1760,92369446215720),(1761,1396163716932083737),(1762,2695489),(1763,981897982155882520),(1764,824258249356419222),(1765,1031427681043259561),(1766,495449291633590334),(1767,8264952076524132671509),(1768,959366236768223379),(1769,391843406231576584),(1770,25501802525),(1771,6936804533563708219540),(1772,1040455773166313607),(1773,8523427187535832825991),(1774,571997214891512038192984981705),(1775,684594977820827672),(1776,228700096479240),(1777,761191905748492312),(1778,990909029500002437),(1779,3210116312180875042841),(1780,12684370014),(1781,981897982155915292),(1782,6510329885),(1783,12818587742),(1784,2302012),(1785,32987026735124),(1786,130857387704455),(1788,12617964804669790674951),(1789,7969822190145161552008),(1790,136903694655657),(1791,725163654659670032),(1792,945817322658087977592191025183),(1793,1040457421158785193),(1794,616561847306179132765683130520),(1795,954875284611965077),(1796,616566079173800146065191190732),(1797,1121498023382663192),(1798,819750800968704151),(1799,6678405983748827086872),(1800,1040435979809628329),(1801,1842030525804879918),(1802,127007083225174),(1803,9187491977934352736390),(1804,1261048029516038161),(1805,170979897286676),(1806,92365352788008),(1807,15089819494548301324294),(1808,84633957858852359148658713),(1809,65287897906426778783719557),(1810,2150145887743171664255145149112326),(1811,8523143412924109422614),(1812,27716862007),(1813,136345280765975),(1814,25636356143),(1816,28790497367),(1817,6161491774034134876168),(1818,1035883995227398199),(1819,14094897795464535195692),(1820,11274805288),(1821,125909249663172),(1822,8449626720235536687237),(1823,101167352012950),(1824,33551454954395203388096516),(1825,1040457422299799716),(1826,1040457422299537541),(1827,7342659926432953974919),(1828,1819630178432155689),(1829,175936893616188),(1830,11363649245956488470569),(1831,990912329042010308),(1832,1117002668414541833),(1833,6715263414508368502838),(1834,127008962699471),(1835,3800421130838347161625),(1836,6641530511650326749316),(1837,8486511133005321936967),(1838,65894242622850078675615876),(1839,69823399142073764716929186),(1840,8449568167941815607444),(1841,15033172031),(1842,227072774250575),(1843,1071983718196240519),(1844,69218862422775455957721223),(1845,125908377215139),(1846,99135717629532080812924953),(1847,227064184307799),(1848,972891882211803271),(1849,119860794826885),(1850,122406174444903459155230726),(1851,65289669010055928265121957),(1852,571996610428368013457378934919),(1853,554657587691292767194385293337),(1854,436896997308817433),(1855,1116940541041516552),(1856,100066832932904),(1857,25703579701),(1858,571996610465441662634537926822),(1859,100062068129845),(1860,16778936483),(1861,1022439175701061830),(1862,819738705199775877),(1863,1062975420436652196),(1864,7932987261437885997188),(1866,25637543998),(1867,116554742792245),(1868,6510272543),(1869,6509994015),(1870,1121520016770392217),(1871,136904298651801),(1872,6510329909),(1873,136903694672053),(1874,16711950549),(1875,567041827846181653771925487748),(1876,69823804983961882663182534),(1877,1261048030455603207),(1878,995412629462950021),(1879,8080646798916378140820),(1880,9187509990133503131796),(1881,990910679572979859),(1882,8523368657785120546951),(1883,1017931177758515355),(1884,2150098842696874520912291057254404),(1885,5192913424614001442187910292619424),(1886,8781690634856899723441),(1887,124258908258459),(1888,14647043593583743614985),(1889,1121520014353678388),(1890,1121518367436087494),(1892,8523368657784918950023),(1893,968375087236694163),(1894,1040455772226904199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676385 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b324ffc54113fd 0x151c0034acd89d2 0x2b0e29a8ac2800f 0x3aa20f7c54703dd) (w 0x18546544d1f882a 0xa2e160828a9953 0x377254ac4811529 0xfe42c34d6b88b2)) (q (w 0x25a61e789688b0f 0x27aa476cb9f11d9 0x4ac23a49eb855e 0x22fe0a888be88eb) (w 0x2aa004c7c50011 0x2ae05e80b50532 0x128214cc54f0895 0xa544b74b9f87be))) (q (q (w 0x9ea14ac6570c12 0xccc6474a5994b2 0x13042554333836a 0x380c0ef8a9e9b33) (w 0x164431c4a9f8bae 0x93a31cc7cb08ae 0x1e0c2f7802f0c8e 0x175c70181df153e)) (q (w 0x95c5ec433f867e 0xf1411487a08f07 0xd0460442298786 0x1ce43418c908f97) (w 0x2f663f889950ff2 0x57c0ae81271c3d 0x33e422b8ec11bbb 0x387c30c4df78b1a)))) (q (q (q (w 0x377403580650d56 0x9b613685e28c33 0x3ac44a18e7b12a1 0xfb408989a11b76) (w 0x106465049a183ce 0x32862eb8e3b002e 0x23622ffc3950bfd 0x33046c748d9936a)) (q (w 0x3f46db4cc1872a 0x1a407384929b6f 0x124e2028749127e 0x265449f86831435) (w 0x352c3c087790e72 0x7cc0fc81f70926 0xb8418c85970b22 0x7de09584d7072a))) (q (q (w 0x56e03480e702b5 0xb1c184868311cd 0xe5418a83190592 0x9a2184c3070006) (w 0x124e33582d318e6 0x107a1a6c34d1951 0x197427d441f89ae 0x110c23f866689f7)) (q (w 0x3584072828a8e93 0x1edc5cd871d1462 0x2fba145c3170e42 0x1cf4006800b0296) (w 0x1dd432f8b64862f 0x3a40e588630406 0x218e5198a368e43 0x34d21cbc39712e9))))) (q (q (q (q (w 0x258a2b6c4e50ada 0x3a124b1c7250e72 0x399217ac20f05ea 0x28ce36686d70f3a) (w 0x31b251bc2af1975 0x5ac5f74b659132 0xabc245416982d2 0x41c07b8b2482d7)) (q (w 0x136c5a94d35859a 0x358627e84f709b2 0x2b4a6eec2cd0659 0xb3418b4e2f907e) (w 0x39962ed8221066e 0x2b7663688e715b9 0x113c26c84bb05b9 0x57409180c308a6))) (q (q (w 0x38c36b83cf055e 0x2d4436d8e1f0ed2 0xeb403a80e701b6 0x8f456e82c706a2) (w 0x1c8446e80291292 0x1bec3f087390bb6 0x226407380db00ea 0x39944a643519212)) (q (w 0x5441a8845391e6 0xd4606b872111ba 0xd441b48add08a5 0x5444a489091132) (w 0x1bec3f0872111ba 0x39c06d80d700ea 0x399456a88f286a3 0x54406b8351129a)))) (q (q (q (w 0x57c36b872111ba 0x13f21a8c6d700ea 0x114e1e783510eea 0x2d1c32e8c8d1c5d) (w 0x31145ae848d008a 0xd443aa87750f5e 0x352236dc3cf1292 0x1f862e983ff191a)) (q (w 0x2d1a56ece1f1899 0x27ca5a8cc8d0cba 0x1c343b284bb055e 0x1f8456e804716a2) (w 0x31145ae8695091a 0xa43aa87750f5e 0x237422986db06a2 0x252448480750e42))) (q (q (w 0x1c62023c3cf0bb6 0x28e425b83cf00e6 0xd464a28029106a 0x2cc2229c07516bd) (w 0x1b6e15583750c4a 0xa1614284870c5d 0x263a243c5891c59 0x311c1c6470d8826)) (q (w 0x1d9631183cc871b 0x36123f0c58905c1 0xc5246ec369058e 0xbce4c6898905e6) (w 0x363a4c7c38110d1 0xae415a49f38ff2 0x236c26b898e856b 0x1a5c6a288291ae6)))))) (q (q (q (q (q (w 0x226438142b99d86 0x236e2c78af89053 0x237c434898f8736 0x1b1c60e42b98572) (w 0x2eac36e84d90c5a 0x1e4c1b483751262 0x29e46f68af918a2 0x188c5d544d98b5e)) (q (w 0x1fe439c88b48c5b 0x22b40f788448d8f 0x1b140168a9c83df 0xb2c63548458cd2) (w 0x47c3c984971952 0x16bc55783690732 0x1b6c5488af9132e 0x1fe224bc58918a2))) (q (q (w 0x21a66308a1b196e 0x237e4ae8a43090d 0x30ea0e2c1c50bb1 0x26bc32f866113c6) (w 0x1b1e36382d88bb3 0x34744d7c63118a1 0x1e4c43f49e38b12 0x2b7630c84569487)) (q (w 0x2f644ca8b111261 0x2b2a598c7c10fe2 0x21a643484af07f2 0x2aba521cc6f1485) (w 0x2eaa565c58109ba 0x32425a8c36906ea 0xae447447c38f86 0x23a65038bac8573)))) (q (q (q (w 0x388a5afc2a90ea5 0xa1c4b741018202 0x31cc0364bd99952 0xe5a626c5d70cfa) (w 0x129402a43978a6a 0x11ae235897480ab 0x32d2252c67d06c1 0x31ae23e8c618936)) (q (w 0x29de5668a77002d 0x1aca566c5d71a35 0xc121cec2c7073a 0x2fba359cbc91aae) (w 0x151c1f84c91866a 0x3612287c50b0a1e 0x26b66ae8589135a 0x2b6265acb610571))) (q (q (w 0x3ae24b1c25312c6 0xcd44884cb78592 0x279c28b4911859a 0x43e08789c68a2f) (w 0x9da145c1f90515 0x11466e42778c8e 0x2be41bc836b0526 0x31444cb80df01de)) (q (w 0x162452e8ab11522 0x7e423a40df89ae 0x38622f80e081df 0x30c2145c2c10515) (w 0xb422242938e4a 0xde6206844286d7 0xcba222c4850c5d 0x18ba22fc04d0096))))) (q (q (q (q (w 0xf0c221447584ae 0x191e0a381451d22 0x5145b4845112e9 0x175c63949c78a6a) (w 0x1adc4f082ea9563 0x30c641188f293c3 0x1e84387841b136e 0x19bc15f82d705c6)) (q (w 0x8dc62684e5167e 0x17bc2e28e450386 0x18c4321863b11e2 0x23d41b88d1d16c2) (w 0xae4558869700da 0x22342eb83411c16 0x23d2036c6790ce6 0x175c479869713c6))) (q (q (w 0x332476442d78ce6 0x6943024ab18836 0x1e84067827307ce 0x138c5588d1f111a) (w 0x2eea067c5d700da 0x33e2eb80cf1152 0xc302c58510d5 0xfa2558c8bb11f6)) (q (w 0x1a5c47a8ab11d0e 0x2d9c47780cf11e2 0x1b433c867305ae 0x33e26b870080db) (w 0x150c478853711e6 0x1b447a85511056 0x1c0675e865885af 0x1c02526c0391499)))) (q (q (q (w 0x32d47054ab18b86 0x30c25ddc6751496 0x20ac4cc8dbd0fe2 0x77c15c8b6106e2) (w 0x347431886430bde 0x23c45dd85d705ae 0xae415f8da69777 0x70c0ef8c4d1a9a)) (q (w 0x17bc2e2825309fe 0x18ec32187f90bda 0x3474318888d1046 0x14c447985d705ae) (w 0x208a618c06d1776 0x313615c86211d06 0x94c5528ab305c5 0x2ace41187f90fe6))) (q (q (w 0x70c11b8b3f07ee 0xae41b88c4d0bde 0x23cc61886751496 0x18c40368bbb0a62) (w 0x2eee2eb82d71a3a 0x23c2572cae509f9 0x14c441588ef0c0a 0x23ec001853f0a76)) (q (w 0x2eec45d82d700da 0x175c4f182d680db 0x3922036c06d11e6 0xbd216bc95d1b36) (w 0xf6432582df0926 0xb7e2eb8cb30676 0xe2410a8e471a51 0xafc16a8807190e))))))) (q (q (q (q (q (q (w 0x124e0e180cb0572 0x21cc6f685050d61 0x51406380cd16ea 0xe2451d8d6c8c0b) (w 0x376c1e086050656 0x9fc01c8e9b0926 0x19c42f685ef1b3a 0x347416f86310c86)) (q (w 0x32c15c8b610bae 0x13fc5b587128d63 0x18141f78b6f0a0e 0xe464384791d36) (w 0x10fc32d8d9d04fe 0x9dc15c863b0bde 0x175c68e80cb05be 0x10fe550801a84ef))) (q (q (w 0xf940088b050aa9 0x9a421f83c107da 0x16a413b862b0c52 0x175c68e863b1966) (w 0x32c15c8b6102a2 0x66c559885684ef 0x17bc6ce827f0386 0x15ac67a8cf30c42)) (q (w 0x141427f83e71a9a 0x15541fb83890a0e 0xd6c69480590662 0x16a413b82151d9a) (w 0xb7c1b8863b0c62 0xae40a885d71a3a 0x24d213bc6b10196 0x1f7c27289b71046)))) (q (q (q (w 0x2c1433e86b70cde 0x1884315801104d2 0x9dc69186371c76 0xb7c31d8cb30c62) (w 0xae45b085d71a3a 0x3a6c43a42778196 0x70c1ad8ab304ff 0xfdc2f685ef190e)) (q (w 0xc741348b3f0c56 0x19d413b82d505a6 0xdc465986310d62 0x32c15c85d71a3a) (w 0x227429884ec84ef 0x32c15c8b6104ee 0xc7674d882084ef 0x208a198c1b11065))) (q (q (w 0x347431889990fe2 0x32c15c83710bae 0x13b618e82b887cb 0x9de13b84ff8196) (w 0xf9413b853f04fd 0x293a13bc0cb0572 0x215c2b8850b01ae 0x249c272807506de)) (q (w 0x24d446283e10b8a 0x19fa1b7c5ef0386 0x353429283e58ace 0x3a4464382d509d6) (w 0x2d84548836f06b6 0x6ec01c825b09fe 0x190c2f685ef1b16 0x9dc60387890ce6))))) (q (q (q (q (w 0x32c15c863b06e2 0x1cea13bc5d71a3a 0x14ec6bb43398672 0x9de13b806c86df) (w 0x321c16a84eb1a99 0x301a27fc5d706b6 0xfac00842df85be 0x17bc31086b687d7)) (q (w 0xf6c52481c30fd2 0xdc407484d709f2 0x14164de887289f3 0x250a283c4a31c2d) (w 0xae42a1853117ee 0x14fc63245678196 0x94c4db82eb1b9e 0xdc435b87eb0fbe))) (q (q (w 0x27822b5c2b9126e 0xdc40e888731452 0x19f42b441d18572 0x15ac2a881d08ad3) (w 0x348c6dd86210386 0x19520e8c5670196 0x3aea2b5c5ef149a 0x14dc2de85c30c8a)) (q (w 0xc7c2b445c38d2e 0x584253860b0022 0x6542e58ebb1112 0x65600580cb0bae) (w 0xa0a2b4c5051269 0x1b3c3f8815f170e 0x1fea141c0e9148e 0x209c41a88211802)))) (q (q (q (w 0x5840d585690506 0x2cca0b0c2b906c6 0xfac31d8659054e 0xa0e06582b90cfa) (w 0xc7c2318e17167d 0xa0c6a6836109de 0x15441e4819502c2 0x381c3108033166e)) (q (w 0xfbc005800d05a6 0x9a475b85c30c52 0x32c34b856b0c56 0x14dc2a682f11966) (w 0x157c6a641618bae 0xd5c0c941958cfa 0x654277857d160e 0x3475b81610b7e))) (q (q (w 0x9a470383ef05a6 0xbc42b5862b0c52 0x153429b86970066 0x5862eb8cb30196) (w 0x159c0b08e6f0fbd 0x124c337419383a2 0x11744cf867f01a6 0x96c1ed83ef01ae)) (q (w 0x362c6ce81c30072 0x64c35b86210bde 0x274441b8423067a 0xdc44a184d709f2) (w 0x175c49b8a8310b2 0x7441e4856702c2 0x2d5a069c0cb0572 0x20dc6e78929148e)))))) (q (q (q (q (q (w 0xdc4069819f0a76 0xf240b088c7126e 0x32c15c856703a2 0x3a441f28c4a81a7) (w 0x17b42f7803909fe 0x5862eb825b0c56 0x18a41698b0519f5 0x39540b08d8b04d2)) (q (w 0x22942eb8cb30196 0x250a0b0c0d31b2a 0xdc40b0819397c6 0x32c15c80d31b2a) (w 0x2472069c27700da 0x1b603680d305be 0x21e4069c4d70701 0x24920e8c94502c3))) (q (q (w 0x135c5f642338466 0x23c40f188f284b7 0x9de47d8a5b0a7e 0x21aa141c8eb156d) (w 0x19a466442df9836 0x10542d18b5b0a52 0xf6e16d8346863f 0x21e21f2c3750e09)) (q (w 0x1ae2231c11917da 0x2d6467144938386 0x2a6a277c82d1672 0x2a2c17f44f99c3e) (w 0x1c543d5899089ff 0xae22afc7171492 0x19a44fb45678052 0x15ae3eb86f48ad3)))) (q (q (q (w 0x15f64cc87311c95 0x192c17a45bf86e2 0x2c9217ac20f0c12 0x9e45208af3018e) (w 0x333470882cd0c96 0x1fcc552851c8b87 0xccc4c1859b07ee 0x31c0a283111286)) (q (w 0x170c126804b078e 0x333408c887705ea 0x22941078e11052e 0x1dbc19b8679059a) (w 0x192405b88148c0b 0x12c028860d114e 0x20dc1cd821509de 0x58c43b87cd164a))) (q (q (w 0x1b439e80d7018e 0xcdc33c82cd114a 0xae430288c70ede 0x20da028c8f50b7e) (w 0x2de06b81071be6 0x58e08c8e63198d 0x24dc5dc830f1251 0x58e08c816301c6)) (q (w 0x58c41b853f0325 0x2164188832903e2 0xd8c30288c70cf2 0x1ae40e182cd066e) (w 0x8ac26b81b082c7 0x21dc4a1814b17da 0x58c545821319d2 0x2c59d8363016e))))) (q (q (q (q (w 0x229408c8051001a 0x23d42df82b9066e 0x52e6728b3a80a3 0x1f3407d8cf310b1) (w 0x2fbc5e983890296 0x52e166833712ee 0x31c3e68b251ccd 0x64e16688a50e7a)) (q (w 0x2dc58d8a8b02c5 0x64c59d836304f2 0x52c08c80510c96 0xcdc166876f0c0a) (w 0x229447a85bf0572 0x130413d405180da 0x24d205bce1708b2 0x1c8441a414b8466))) (q (q (w 0x2da0b1c945124e 0x2bda05bc6970a0e 0xbac3d5871709f6 0x72c1bd80ed05d2) (w 0x16602c80b681db 0x2de47d81e3068d 0x35140288d970299 0x80c438419380a2)) (q (w 0x58c1b881d1137a 0xdc44de416381d2 0x58c46288670407 0x20d412d882082c7) (w 0x16430585d102c6 0xcf43b782b90232 0x52c33983230676 0x1a5c6b98d970c06)))) (q (q (q (w 0x1440c98b3700da 0x58e59b805080b3 0x230430f86cf1a65 0xdc407488c51192) (w 0x35cc0e8814a8327 0x29bc028806d0d2e 0x52c07483710326 0x1dbc15c8d7300da)) (q (w 0x58c19d80510d2e 0x365c02886970c06 0xdc42b5419380a2 0x20e419883cf0572) (w 0xe6c19d882700da 0x1dbc6b98e9f1042 0x58e0b180510d2e 0x2ee4f380bb0c71))) (q (q (w 0x58c10ac9d11b29 0x180a0b1c0510326 0x8ce02881938d2e 0x365c47880b711e5) (w 0x14434b8d7302a2 0x234c14140b782c6 0xae447d800306e2 0x1ce436b8253136e)) (q (w 0x23cc20f87750ed6 0x23dc68b80b7162e 0x8cc477815100da 0x1a5c6b9816311e2) (w 0x1d416f40b780a2 0x96c60986ce84b7 0x365c45d88f309ae 0x8cc47780b71496)))))))) (q (q (q (q (q (q (q (w 0x58c478806d11ee 0x2de02886971ae6 0x1de43f8822f0175 0xf3c43187d70eca) (w 0x358a05dc4d70396 0x114413984c90aee 0x2ec42688f3063e 0x8cc4778b7901da)) (q (w 0x26d445d82b906e2 0x2dc41587610aa2 0xc47d88f711e2 0x1a5c6b9805902c6) (w 0x14603685f500a2 0x1663f2877f15ed 0x2de26b85891161 0x19c3a8873f080d))) (q (q (w 0xb743b8858d19f2 0xf3c3b284f51162 0xa44154067816e 0xb8a05dc8f30ab6) (w 0xae40e583710abe 0x23dc33084d70176 0x2ec2c48bac81db 0x1fa434283710572)) (q (w 0x1dac52484af136e 0x1ee407684f500ce 0x14447d80030bea 0x1b447b88f1079e) (w 0x3b6743805080cf 0x125a0b1c0bb0571 0xfa4115423391f6 0x58c119825b9056)))) (q (q (q (w 0x1b447b805101da 0x267443440ed80ce 0x1d436d858911be 0x1440b184dd04b6) (w 0x1b447b88fb0006 0x1192033c0ed00ce 0x1984033837114d6 0x19e03688f701da)) (q (w 0x3a1c15c827712d5 0x19c45d80511056 0x2ab454888f281db 0x58e1b88b6111e2) (w 0x35c03c8e531479 0x19ac30682ff0c96 0x1e841088dd90836 0xd8c5fd8979143e))) (q (q (w 0x2ab447883cf0d0a 0x2bc40b182b91496 0x23dc03388bb01da 0x339a119c05100da) (w 0x323c12b82778c7a 0x37b442682838222 0x8cc47985550b12 0x16a40b182b90cf2)) (q (w 0x22ec211806d111a 0x144076815100ce 0x58e07e8cf081db 0x3b41a08e870571) (w 0x19e02880671176 0x3b625f84c704e5 0x8fc45d80bb068d 0xf740b382731752))))) (q (q (q (q (w 0x1b40768d3119a6 0x32545dc853b00a2 0xae205dc8f311de 0xe6c74d8cf318a6) (w 0x1af405d855d10d6 0x23bc479805109e2 0x12b457e40bb80ce 0x103c22e866710d6)) (q (w 0x3b46b585a682cf 0x1442d4806d02ce 0x19c47788f30a76 0x8fc66940bb8176) (w 0x13a466489ed01da 0x14a429186790cd2 0x23cc29d840f0176 0x23c205dc06711de))) (q (q (w 0x102c58a827307ba 0x59e226844b07ee 0x26dc3f489e711d1 0x13d43b58a491312) (w 0x2f92119c58909ae 0x2ea4255823f009a 0x2ee41ee82730c76 0x110c1e4823311e2)) (q (w 0x59c03688f70bea 0x19c47780bb01da 0x1354557427380a2 0xf0a16ec5890a1a) (w 0x23c416e802b02c6 0xfdc0278439162a 0x1624446816704e6 0x23bc07680510176)))) (q (q (q (w 0x4a4720416380ce 0x265c1eb8c51023e 0x20ac26b8b150466 0x23bc2a3855311e2) (w 0x26dc28b42738b12 0x12b40c787911312 0x8cc1fb83d50cce 0x23ec47884d7162a)) (q (w 0x63e2c488ef11ee 0x84422586490c19 0x41420983470102 0x36dc28784670222) (w 0x22340368571021e 0x23bc3728bb908ba 0x63c087ccf109ca 0x9cc0b1855908ba))) (q (q (w 0x1b447b85f50b12 0x58e05d805100ce 0x58c2bf810f00a1 0x43e03388ef0a8e) (w 0x85c119c4750cad 0x59c026823f165a 0x1694076863b1752 0x2ee42a38757021e)) (q (w 0x23bc02885a900da 0x58c05d851300ce 0x1b46b585a4821f 0x3b413980510b52) (w 0x23bc03688f70bea 0x2ec289805100ce 0x9ca076c10f02c6 0x19c03688f70bea)))))) (q (q (q (q (q (w 0x11740c780bb00a2 0x2ec08780ed0ab2 0x14403685f500ce 0x119205dc3d900cf) (w 0x208c46289450eba 0x1f9412989b713f2 0xdc434287eb0fbe 0x43e43f8cf681db)) (q (w 0x59e16b81638b5e 0x37c20c7c98f1041 0x3aac102423f86e2 0x59a102c0750eda) (w 0x1be45cd89ef0e6a 0x3940b3c23f040a 0x9ce03a8a4f01b2 0x2d8449a86e5124e))) (q (q (w 0x25144848cad06e2 0x14403685f5118a 0x19c3b782b90176 0x72c13942dd884e) (w 0x24e448288c3124a 0x14c429d837116c2 0x14403685f505ba 0x1dbc15c86730176)) (q (w 0x1a12139c42700ce 0x119432f805980b2 0xdc441883cf0abe 0x31f441a81cb0a76) (w 0x1b413988271072 0x19d419e86730176 0x2ee033876f0572 0x9ce3c987f11c6d)))) (q (q (q (w 0xb762c48ea10571 0x144033876f0176 0xb7e7568d508177 0xba631d84150c19) (w 0xc3e1668111062d 0x19c02885a91c09 0x38b41a68684862f 0x26dc3f486911046)) (q (w 0x2d1c312876b1492 0x2dc26b84af079a 0x67c03340b78b12 0xe2446d8874863f) (w 0x18c407643238652 0xb3468e83390572 0x144033806d0cd6 0x59401880aa8673))) (q (q (w 0x204c69b8bef0d72 0x3b415c816906a2 0x1b4318863b0c92 0x83c46280510176) (w 0x19c19e8679063e 0x2dd46f688568063 0x34dc6bf8a8b0157 0xae41b8805881db)) (q (w 0xc468e85d101da 0xcf428a8051044e 0x83c4628213079e 0xcf4191831f00ce) (w 0xc7c19c805100ce 0x1b418f8945124e 0x249c02388c48063 0x1b44a28835062e))))) (q (q (q (q (w 0x2d842b3405989e2 0xb8c4fc875c81db 0x72c342855f0fca 0x17920b2c2b906e2) (w 0x34fc32e80d70926 0x1f944fc877f168e 0xb342ab87d50d0a 0x1b40768165066e)) (q (w 0x5961e7805100ce 0x21220b4ccd910cd 0xd8c1bb82ff1a4e 0xcdc166855702d2) (w 0x19c0b288270e9e 0xf1c17a416580a2 0xb3414b8c070aae 0xcec1078ecb0176))) (q (q (w 0x2d84410416980ce 0x5a415c82139d36 0x3b441c422780a2 0x16411381651192) (w 0x59603680510062 0x59441880ed1181 0x1b40188059044e 0x3a6c438403180a2)) (q (w 0x2ab419b82b900b3 0x19c0288927124a 0x2a5c10241658062 0x72c36786f30e9a) (w 0x25fc0c18166840b 0x293c06c80e5040a 0x59e1b880750396 0xa415c8e9b10f2)))) (q (q (q (w 0x144213806d0bea 0xae474d88668307 0x60c4618aad066e 0x60e018806700a2) (w 0xcc4556831d07d1 0xc403380510306 0x59c2b3418382ca 0x60c4a28835118a)) (q (w 0x109c028806d0bea 0xccc188416582ca 0x12c42880ff0642 0x22840a585c3049a) (w 0x384466681690cf2 0x1b415c82cd052e 0x83c19d80bb00a2 0x2ab4439416780ce))) (q (q (w 0xcec0b38e9b10ea 0x59e018806700a2 0x59419e822b0361 0xc6033803102ce) (w 0x9da0b2c051156a 0xc3c6d98aed03b2 0x1442d4806d0aaa 0xcdc33c82cd05e2)) (q (w 0x263c438416780ce 0x2fba0c1c05102d3 0x37b442d846313aa 0x145419884d7016e) (w 0x1b42fa81510456 0xb3402880310b12 0x59415c8067066e 0x2f4c48940b78306))))))) (q (q (q (q (q (q (w 0x55a102c2cd17de 0x3b0432e83d3112a 0x2a943a0851911da 0x2eb43fc87f30dae) (w 0x4642c38d430eb6 0x281c139897f040a 0x216c42f899d1502 0x16242fa881f109e)) (q (w 0x2dc2aa81671bda 0xae419b86790306 0xc4289858902ca 0x19c02885a900da) (w 0x1445ba8dec8063 0x24d40768834816f 0x30620b2c5890d76 0x37ba0b3c855021a))) (q (q (w 0x38fc2ea897702ca 0x2ee460482ed00a2 0x1b40188067066e 0x1e7c086885682cb) (w 0x46406b80c71702 0xd8c5bb86848307 0x37ba102c2cd05fe 0x8140c18d1316ea)) (q (w 0x59c27f4183859a 0xb3419b882d1636 0x55a102c855113a 0x1b0c000803f01ea) (w 0x14742468727080a 0x1fcc3668aa50e82 0xc9c34889a31c4e 0x26746a182050712)))) (q (q (q (w 0x24f448289390b12 0x4640c189350662 0x30245dc80b702ca 0x1b42fa82db066e) (w 0xc4211806700a2 0xdc454889348003 0x14640228134807f 0x3a6c26b8b1509ee)) (q (w 0x20d451c8788808b 0x1b42c4804480db 0x1f7c3f2898913f2 0xdc401f8b610d0a) (w 0xc7c1098050807f 0xfc74b80010572 0xc4211806700a2 0x18fa01fc0010572))) (q (q (w 0x103c75a8e151cbe 0x289405d80510a26 0x19c5dc833b0a8e 0xae413f8050808b) (w 0xc401f80450002 0x6028800105ba 0x3522018c64713ed 0x1924225403f87fa)) (q (w 0xc1c59f8bd7009a 0x17ba022c5d70002 0x82c62c40518c86 0x380c0178afe80cf) (w 0x1b62eb8a4b153e 0x2de16880ff0605 0x37942888113068d 0x138c29885088177))))) (q (q (q (q (w 0x4d616f8cda81eb 0x1b544ca87370d11 0x23720abc3750d9e 0x10441041658716) (w 0x127c22540418002 0x37b4141881e8307 0x20d441285db0b12 0x19e42a18837155a)) (q (w 0x77c02842059066 0x20e4109c5d71a5a 0x150c41b8675040a 0x89e41982058cf2) (w 0x7541d68289039d 0x1fe4021812d0e72 0xe5416c8b011352 0x20dc11382b90582))) (q (q (w 0x2ab433c88350a86 0x418380030bea 0x73e419883d0442 0x7561a2834109d9) (w 0x20cc0ea8ea5106d 0x3a5c49b41d5868a 0xdc40e78a5b0d2e 0x73e0ea867503aa)) (q (w 0x323c12b863d1145 0x16246f68a1310aa 0x108c63e851303aa 0x26d449b8dfd139a) (w 0xcfc0e782b91066 0x273421182751066 0x89e0e782b91bfa 0xae41138a5b0409)))) (q (q (q (w 0x20d20e7c1d5039e 0x1d846f141d58ec2 0x250a0eac1d5039e 0x73c00081d51386) (w 0x16641fe8ce083ab 0x245c42383870b26 0x81616083070006 0x21c40e780c10001)) (q (w 0x35e42a980011aca 0x3060e784d703aa 0x304113c98f10e9 0x10c00440c183aa) (w 0x25c401289b28013 0x30a43f8837113d2 0x135c183800305b2 0x20d402081d4804b))) (q (q (w 0x63c41b40418182 0x156c6fe85370087 0x365c02040c18082 0x1c940048da483ab) (w 0x2c0466c86850fd6 0x75441b8371072a 0x30415c837116aa 0x40e780410a26)) (q (w 0x360068e8c8013 0x260208dbd0011 0x3aea020c9b712f5 0x418387010b7a) (w 0x30633986750bae 0x46cb8ddf1069 0x73e41b8ea51066 0x75626b8c130fe1)))))) (q (q (q (q (q (w 0xc18a8cb70631 0xe540004273860e 0x1c741e58d5484ef 0x81626b8903040a) (w 0x14fc4a189c30001 0xa0e0e7854b126e 0xae414bc9631105 0x9dc0e7828312d6)) (q (w 0xa0e0008009118e 0xb762fa863117b1 0x1f0c54681f30e09 0x7543928995127e) (w 0xb746c787f90fe2 0x24dc55f82bf0cd6 0x8ac4a189d11afe 0xd0c2ad896b0206))) (q (q (w 0xdd41b482b910b2 0xa0c1b1837106ee 0x231c4a981cf060e 0xa5a0eac0010012) (w 0x35140ea422b86e2 0x95c5a441cf839e 0x3aba0eacebd12de 0xe54115428389ca)) (q (w 0x3a6c1158866852f 0x263c0e742df8572 0x33bc0e742e390ea 0x2552171c27705c6) (w 0xbb6293860d0232 0xc1c29d85690939 0x257465442f58002 0x32743dc830f9906)))) (q (q (q (w 0x17d43f883cf0d1e 0x156c004882704ee 0x16aa18bc1cf05c6 0x1afc39186ff13de) (w 0x136c47380f10626 0x281c01183770cc2 0x34fc5a3869518e2 0x26544b4899918de)) (q (w 0xc1c001831713d2 0x20f416d82770002 0xb8c2ad8009104e 0x246429140f1839e) (w 0x127420786670cd2 0x3c441884d10a76 0x16a41838d890ff6 0x176c13b81cf0002))) (q (q (w 0x24171855b104e 0xf411840f189e2 0xc6436482c9026e 0xaa40f98cf90626) (w 0x1a045038ca90c46 0x264c348868f193a 0x418380030bea 0x24413883d04ee)) (q (w 0x2b6c39789b7131a 0x1cc44ca8c710e66 0x73c17185130ab6 0x3832078c0f1007b) (w 0x35ec5d78b2d0466 0x371c31d82e90986 0x1fec0888d810506 0xf46798d89103e))))) (q (q (q (q (w 0x31f4419867909c6 0xc1c2ad882701e2 0xb8c28980010012 0x2416f85db04ee) (w 0xf613b81cf0002 0x4004855b05bd 0x3c613b82e3039e 0x20cc59885ab1955)) (q (w 0x11b425085610792 0x1fdc6e389e913de 0x1a3c1678b050fe2 0x18c431e883104d2) (w 0x39545b382b91a36 0x20e411585d71a5a 0xc078883d104e 0x40048275060e))) (q (q (w 0xf413b82e3039e 0x23041e788c28013 0x243f08000807b 0x18f421f826881e3) (w 0xb442518acd173e 0x4183879f17ae 0x4de2eb8c431142 0x34b409b84130089)) (q (w 0x2407888c50052 0x4de15c86731bfa 0x250a022c04517e9 0x13145ce41cf9b2a) (w 0x8c602286668457 0x1c940adc15b0611 0x1e0439787df0d9a 0xe540958d4b05e6)))) (q (q (q (w 0x270c49b423389ae 0x4dc0e786730d2e 0x1c9417641378002 0x281411887f90c92) (w 0x21dc1c9857f1232 0xc1c24e86690a46 0x148a118c001081e 0xc1c24e8669085e)) (q (w 0xb7e2078dfd0002 0x4dc16f8d950461 0x4de15c86731bfa 0x1122118c3771981) (w 0x382216fc413178a 0x3972171c4c70c92 0xd8c51042e98022 0x401683030613))) (q (q (w 0xc5c3f0879e862f 0x216218bc0090002 0x15e418b831f8fda 0x102c171844d05d2) (w 0x140c28082df17ae 0x19a427284e309ce 0x37f400083070cda 0x39f43cf42df8ce6)) (q (w 0xfdc0d282e38f9a 0xb8e1fb82e2862f 0xc1c00481510299 0x6c2b18dd10002) (w 0x104c18b83dd05c6 0x24000840b081e 0xc7a0a6c2df1392 0x33f218bc0010ae2))))))))) (q (q (q (q (q (q (q (q (w 0x12fc31d80b719da 0x37f40008a2106c6 0xf7418b801b034a 0x1fe450240b7834a) (w 0x129c17687250643 0x1574433801b0726 0xa446286bd0afe 0xf746fe80090002)) (q (w 0x2aaa176c1a507c2 0x1f841764323892a 0xb7c0048001016e 0x60c1b740b7829a) (w 0x2ebc025855d0c1a 0x23143c382f50d7a 0x37f400480450052 0xb7c07889c90ce6))) (q (q (w 0x4dc6ca80b7029a 0x12fc00b40458572 0x21da0c1c47b01e3 0x18344a1863105ee) (w 0x12c02682af05ea 0x60c386844b102a 0x1143e68317118e 0xb7c4e4814d016e)) (q (w 0x365409b82b91bfa 0x20541ca88a6808b 0x231c03d80090002 0x142c1e080d70826) (w 0x3acc2728e4f1392 0x5a03dcdfd114a 0x19a428483dd1752 0x3c205bc07b0c16)))) (q (q (q (w 0x2dc026844b145a 0x19a44e4407b80f6 0xc1c03d8bd70f9a 0x1ee7598dfd0002) (w 0x1ea05bc3e30175 0x2dc75987cd0826 0x41838dfd0cf2 0x56424a86cc80f7)) (q (w 0x24000812b01ae 0x139424f86068177 0x3c628585110cd2 0x2ee00480bb0051) (w 0x240008b891349 0x15fc7408afa829b 0x2ec0a688c50d7a 0x3c406b82f91c86))) (q (q (w 0x37f40008307095a 0x8d446240bb8cf2 0xa2078c0090002 0x2400080f1046a) (w 0xbd430686311bfa 0x1c225804b009a 0x1ee03d8dfd0176 0x1ec05dc3c717ad)) (q (w 0x37f433c80b71d66 0xb8a03dc001060e 0x2dc03d840f0826 0x4dc6ca80451d66) (w 0x2400083070cf2 0xa2022c2b91bfa 0x1824289864306ca 0xf0c013867305e2))))) (q (q (q (q (w 0x243e68787078e 0x36844a140279bfa 0x347403dc8c71252 0x144420e83c90946) (w 0x44c26a866909c6 0x41fb80271882 0x9e7598dfd0012 0xc1c620866917ad)) (q (w 0x2ec0138dfd0002 0x37f40008307004e 0x24641f840279d66 0x2ee1d08876816f) (w 0x4de00080f19286 0x37f400087e11171 0x4de09b814d8012 0x4dc76280b701e9))) (q (q (w 0x14205bc0270016 0x19e4339850b05f2 0xf9c65040518bae 0xbe46dd40f58c76) (w 0x139407a41378a22 0x9c05b8bf500a2 0x19e41f38136816f 0xf240a6807a826f)) (q (w 0x106c20c84e5026e 0x135405b83f7004e 0x1ee00480011bfa 0x24a44a184e10d81) (w 0x144406b814d118e 0x1354272813700f6 0xfdc6fe80090002 0x9c05b841b0832)))) (q (q (q (w 0x250c58c86c080f7 0x40a688c71252 0x106c1fb8dfd0012 0x14241e48027016e) (w 0x4de03d850b01ae 0x4dc2eb80510c11 0x9c05b805b00f6 0x1461188856804f)) (q (w 0x215a03dc41b0c19 0x365401340b786ee 0x250a013c0450572 0xbbc0ca41379172) (w 0xd9469085c504d2 0x2b342eb863d0c86 0x534696831e829b 0x20c1c90f0002))) (q (q (w 0x37045104195863e 0x60c0ca83230052 0x9c6ca86790ce6 0x415c8dfd0012) (w 0x2be42bf8ec48307 0x4dc01487fd082a 0x400483950646 0x111414a41959bfa)) (q (w 0x181c4b7849b04ae 0xe428642318c76 0x19ac334830319b6 0x33ec51083630462) (w 0xc1c6fe8d95032a 0x9446a641958002 0x1f3413082d109ce 0x33ec31d8df512de)))))) (q (q (q (q (q (w 0x418388c71342 0x532118c5d70012 0x6541188d2d0c76 0x36546fe86730cf2) (w 0x60c08885710af2 0x9e02282b9004e 0x5364a780291191 0x60e5a38b9502b9)) (q (w 0x36ea0caccc90a51 0x3732118c1e707d6 0x18646fb8457095e 0x8d661283070006) (w 0x1a4c1d982ab0f7d 0x1b544db87370f4e 0xe5418380030d9a 0x312408e8234852b))) (q (q (w 0x352211ac395052a 0x2afc3b283fd0b22 0x28bc26b823305c2 0x253c49b8953118e) (w 0xc09b87e11252 0x65209bc3070572 0x126418741959d16 0x26544db86831b1e)) (q (w 0x1d543a6874b0e72 0x15fc0ca83f716ba 0xe541e783070bea 0x31142468adc832b) (w 0x31bc562869516ba 0x1fc43f986d713d2 0xf3c0ca8a050ff2 0x24a449b8953118e)))) (q (q (q (w 0x418380090006 0x3a0446d8866832b 0x144c0a681950052 0x36540138045026e) (w 0xae41838dfd0012 0x21f411a41378002 0x21c40cac86710e6 0x34840f383ef08da)) (q (w 0x163c31886431a46 0x46fe80091a5a 0xb7471442958ce6 0x5740b282ab0d9a) (w 0x21dc091859d0aca 0xa5449488c700ea 0xc1c6fe80091b2a 0x57214ac5d70002))) (q (q (w 0x1b5c43b82dd8246 0x1d450282df8ff2 0x246ca8929118e 0xb8e14a80011bfa) (w 0xa5417189af1a59 0x9c15c8045026e 0xc645868d4a804f 0x1fe43f98725154a)) (q (w 0x2409583951b1e 0xa4c3fc40458002 0x4ac1ca8d8f008a 0x56a022c0010012) (w 0x1c9436b8995170a 0x363c3fc87f10e72 0x1144628949126a 0xd0431880090002))))) (q (q (q (q (w 0x240a88555166e 0x30209bc2b9004e 0x175c00083071562 0x155459b81370d2e) (w 0x306013800902a2 0x18241fb81f10ef5 0xe54022863117ea 0x3042a689371286)) (q (w 0x175c01380090002 0x30655d8876808b 0x175c000860903e2 0x1b4463892900ea) (w 0x9c29b853b0572 0xb7c6c741378012 0x1d400081370c62 0xae403688c71252))) (q (q (w 0x2401385370a76 0x6dc5c94045808a 0x183430381f10cd2 0x2b5463b8cdc80db) (w 0x1b5c641895d1856 0xc1c00187390e4a 0x18c40364137872a 0x28146c783f70afe)) (q (w 0x4dc3aa87f916ba 0x231c03a83950db6 0x14ec49483cf12a6 0x40138537129e) (w 0x31bc192406d8012 0x2bbc24587310246 0x31c46548291051a 0x281c5028d8f0932)))) (q (q (q (w 0x1dd43f587f90d2a 0x56e1ca83070006 0x20544df80d71c31 0x376403c824d0cd6) (w 0x287c4bc87cd0422 0xa9c1b1837710b2 0x1ce436b83b3075e 0x254c28985f502b6)) (q (w 0x40368341072a 0x14ec49482b90012 0x24dc0138537129e 0x1b602280270a6e) (w 0x1fe43928c2b03ed 0xc1c0018d8f1a0e 0x85a03cc39509ae 0x10145f9803b050e))) (q (q (w 0x24fc3978c710d06 0xc6438e898d132a 0x17d4318860d03e2 0x165c1ca83070006) (w 0x1fe20adc3f70b22 0x56c6c780791122 0xe5417080798466 0x4ac2118953118e)) (q (w 0x7400489430002 0x5444a985551286 0x7603680270012 0xd04460839500f1) (w 0xae449782e1166e 0x409580270a9a 0x1d40c140798012 0x1ff20adc4d70256))))))) (q (q (q (q (q (q (w 0x2bac2b7827b0c76 0x60e0d584d30b96 0x40c1857f05c1 0x13e20c1c6970012) (w 0x1a5420f8d4b1bf2 0x1b344f48c6f1312 0x135c18380030d9e 0x7de26b8b46836f)) (q (w 0x56c147865f03a5 0x39c44c86eb0dde 0xff41e7812b0bea 0x1dc43d587750e4a) (w 0xc1c001800903ee 0x1e40db89a50002 0x20120adc0010012 0x2cdc1a088490306))) (q (q (w 0x146c3be875116ba 0xae40db8da902b6 0xf3c6f384d70256 0x56e000800900f2) (w 0x1e40ad86130799 0x275c462407989ae 0x2403c8927008e 0x11e013854d0572)) (q (w 0x7402381d10011 0x378200ec06d008a 0x1d400089350256 0x9c49b854d124a) (w 0x18c44f940478012 0xc540ea80798e4a 0x4183865f0ba2 0x1e4139415b84ee)))) (q (q (q (w 0x431086250ca6 0x1b544e5407984ee 0x178c0e382730e46 0x24f40ad81cd00f2) (w 0x134c03a89390442 0x1a5c13b89eb1022 0x2cdc00480010256 0x24dc2a68925126a)) (q (w 0x11e023897f004e 0x24dc02389d71185 0xae4022806d003a 0x429880f0803b) (w 0x76013801d0a86 0x11600080090fc2 0x1394167835d0949 0x18f407a8a8b04d2))) (q (q (w 0x175c5668d2d0d4a 0xc1c29888a11172 0x9c15c80090002 0x169c2954047803a) (w 0x9a41678b051caa 0x34b431e82b9159a 0x5442aa841b1992 0x742d480270012)) (q (w 0x175c00083070846 0x2e1c55d819480db 0x4004818b016a 0x1e600e8d2d0c62) (w 0x196c1538a530329 0xd8403c82ff0ce2 0x7c4029806d0cca 0xcc240847908da))))) (q (q (q (q (w 0x32845e28017167e 0x18c472a80010836 0x15541678b051516 0x240a88045008e) (w 0x9a421185a9004e 0x34b431e82b9159a 0x27f2019c5d7003a 0x147c29083c306ba)) (q (w 0x2c14118803317ae 0x41838269059e 0x395415c8acd0bae 0x54402280470aaa) (w 0x108c2d480270012 0xce00e8d2d0c7a 0x6ec0e083ef1b75 0x1140238033001e))) (q (q (w 0x315c57740338846 0x1b3436a89b70e6e 0x163450d84570c32 0x2a4c57c837506d2) (w 0x230c1ca8a43184a 0xcc01488c9119a 0x2400e82b90006 0x1140238001060e)) (q (w 0x198454640338846 0x27a44c684f5008f 0x21e2029c6cf0d9a 0x10ec16e88730bce) (w 0x1884398873312fe 0x2c41b18657075e 0x70c1e38097143e 0x339c152805d009e)))) (q (q (q (w 0x35bc12285d1048e 0x6d403382b30c7a 0x54412b825f0416 0x2415c83410846) (w 0x740198001072a 0xf1c108807a80cf 0x15fc665406d9a3a 0x12c0af87470d9a)) (q (w 0x84420d824d00ba 0x4747608cf88097 0x290c6058c51181a 0x1e2c0b38785079e) (w 0x1b4318864b0096 0x44408680fb0aaa 0xc0338c8f01ae 0x16a40138151060e))) (q (q (w 0xd0452581850846 0x41ca80090572 0x72025c01d0066 0x19e15c8a4b0426) (w 0x122a019c0330096 0x5c174404b854e 0x418383a480db 0x18c402840338066)) (q (w 0x402288b91a5a 0xcc00e82b90012 0x12cc42f823480a3 0xebc2da837701a2) (w 0x1fe43fb873913de 0xcc00083951b1e 0x7469686310012 0x144c01480270a62)))))) (q (q (q (q (q (w 0x7415c800900a2 0x18c46e08cc08053 0x1d6a03cc0011a5a 0x1ac60a8793184e) (w 0x354c4f484b3095e 0xf46958bf9181e 0xc1c0018079029a 0x108c2d482b90002)) (q (w 0x212446685130012 0xa4461801d0066 0xa601380510a62 0x3b046318cf90b5d) (w 0x47425987ab0f26 0x303451e877113d2 0xc1c0018d3f1816 0xa1c381403d879e))) (q (q (w 0xdd457c8cf71bae 0x2884521836306d2 0x35c071885f072a 0xf61838003007a) (w 0xf601e87ed10b5 0x215a028c7ed10a9 0x10a451a40798fda 0x1b343c8815d0b66)) (q (w 0x1e409584950b12 0x19c01e80510a62 0x2401980270002 0xa415c8341003a) (w 0x14ec02289348053 0xce0138029124a 0x151c29887e1124d 0x2400e80010066)))) (q (q (q (w 0x1fe2019c0270052 0x28843478375026e 0x19c31888c5072a 0xcc00480011a5a) (w 0x1e7a019c949003a 0xd8c4bc8a1f05f6 0xd045258a2100f2 0x415c80331172)) (q (w 0x9c29d8009003a 0x74014804502d2 0x151c29889268013 0x36c073830a803b) (w 0x249429d8934804f 0x2d8449b4029803a 0xf65b089348067 0x57c27e842b0b69))) (q (q (w 0x246b48000808b 0x265b089248003 0x24bc49281e3124d 0x19e1a082b880a3) (w 0x14629b854300a1 0xa6c12b862f1a71 0x1334333827b14ae 0x64c0288d9480f7)) (q (w 0xf7c73b8a7a80a3 0xd5c33f4097898e 0x2d61f385088163 0x20a2068c4e31b05) (w 0x8aa078c1fd03fe 0x1f4415c40f596c6 0x56e30188c0829b 0x219a088c1110571))))) (q (q (q (q (w 0x40c15c4169931e 0x60e5c682b88207 0xae20c5c55b0571 0xb4415c419392d6) (w 0x6d611f815e832b 0x37aa0dbcb3b0571 0xbe412641c786ee 0x1b840c441cd8492)) (q (w 0xdfc15c41899106 0x7560ec82b883a3 0xae20ecc3430571 0xc0415c41e385fa) (w 0x8464bb82b883ef 0xae2109c2ff0571 0x42c15c422b866e 0x8c618182b88217))) (q (q (w 0x45211ac3050571 0x43415c411585b6 0x3ee07d82b8821b 0xae207bc0f70571) (w 0x41c15c40ff81fe 0x44e08982b8820f 0xae211fc2f90571 0xcd415c41dd83ba)) (q (w 0x9ce16682b8848b 0xae213bc2cf0571 0x77c15c427b86fa 0x7960f282b883bf) (w 0x7a20f3c1e70571 0x2c4c15c41e985b6 0xa365bd82b8850f 0xae2147ca8b0571)))) (q (q (q (w 0x1dbc15c42938d72 0xb365e382b8852b 0xae2167cbcd0571 0xc4415c42d1967a) (w 0xb8e5f782b885bf 0xae2174cbdf0571 0x2f2415c42ed97b6 0xbc65e582b885df)) (q (w 0xae217acc110571 0x272415c42f79722 0xbee57682b885f3 0xae217ec9130571) (w 0x36d415c42ff905a 0xc0e69d82b88603 0xae2182c8af0571 0xb6c362430b920e))) (q (q (w 0x9f613e82b8861f 0xae2188cae30571 0x36cc15c4317869e 0xc9655e82b88647) (w 0xae2193ca170571 0x36ac15c43339b92 0xcde70782b8866b 0xae219ccdcb0571)) (q (w 0x287c15c433f8bd2 0xd0e62182b88683 0x18da1a3cccf0571 0xb6c72c434d85b6) (w 0x8b611682b8869f 0xae21a8ceb30571 0x1f2c15c41a5834a 0xd7616d85de86af)))))))) (q (q (q (q (q (q (w 0xae21b0c2db1b25 0x32c15c43658dda 0xdbe6ee82b88197 0x21120f7c2db03dd) (w 0x34d415c437d85b6 0xe1e48882b886ff 0xae21c9cea30571 0x1acc15c43ad9922)) (q (w 0x59e0b382b8879b 0xae216dc2db1d4d 0x2cd415c43d3959a 0xf5e3ca82b887ab) (w 0xae21f1cc3d0571 0x449d41cd839a 0x4c46c342b99282 0x2841ef84888263))) (q (q (w 0xff629a8cd287bf 0x101613b827b0461 0x5b42e48a3f0b9d 0x2d2203cd050a6a) (w 0x224a05ac52d09c6 0xda41f2440b8a8a 0x104e2d88dd487cb 0x2ed2108c2450421)) (q (w 0x15fc1ee88ad06e2 0x641a88d5f138e 0x27fa1a8c4e30a6a 0x14d46a843dd89c6) (w 0x365c491441989c6 0x138c62d84190837 0x149a1a8c3510a6a 0x29dc0a4845108d6)))) (q (q (q (w 0x5a0a4c5351b06 0x104429a89c5179e 0xd4427181488833 0x114400d435187ba) (w 0xf7429a80c7138a 0x50420c40c786a2 0x3e413a85090782 0x138c29a81511bca)) (q (w 0x14d428580c707ba 0x3445d340c789c6 0x9b2063c0c71b2e 0x6540a440d184e2) (w 0x3344cf40f98cda 0x52634b8304819b 0x9b651889e91545 0x1fc29e814102dd))) (q (q (w 0x13446b88cec84e3 0x28c439887771026 0x23140e181e905d6 0xfdc1118600860b) (w 0xed4129800705d6 0x1cc43d987eb0c9a 0x174431089990d6e 0x44a38a9d0be6)) (q (w 0x88e49a837107c2 0x35c11180350609 0xa433988c50002 0x24d41f083710846) (w 0x2c0168a0885d7 0x417582db1d62 0x24d41f084230052 0x12fc206800685d7))))) (q (q (q (q (w 0x17b43cf8485002e 0x144433484e503ce 0xf840d28d751d62 0x1e2118029126a) (w 0x188405b8b2f14c1 0x8ac11f88f30be6 0xf840038111190a 0x88c3394007926a)) (q (w 0x23ca05bc4230052 0x23141298c071a9e 0xdc435b80b70fd6 0x108c01485f30c42) (w 0x318205bc93507c2 0x1134224835d08f6 0x46d682431412 0xf84111c2eb0cf2))) (q (q (w 0xbae06b80b7126a 0x11342248c6b0bd9 0x393c45682430cd2 0x35c05b82eb03de) (w 0x2de49a83e10cf2 0x2dc75882230a21 0x1e003893507c2 0x58a05bc3710d09)) (q (w 0xb5c05b87e913de 0x17ca05bc3710d5e 0x39cc22641ef83be 0x7e41af88748447) (w 0x23cc1b88001128e 0x23146c681d90cee 0xc160fc85fe85d7 0x1d844a6869705d5)))) (q (q (q (w 0x89c4a142eb929a 0xe2c27942eb85d6 0x1c3c4c68a5115ea 0x7e43d28e4d0c4a) (w 0x5de081817686a3 0x1f8a1afc1051cc1 0x223c7358d0f0a92 0xf7623d857a8717)) (q (w 0x1b2206c37b1331 0x17b4224847d0936 0x1394334854907c2 0xe2c4478e6b1a1e) (w 0x10342c589f48717 0x10364ab88611102 0x1134221807f0785 0x1124049834c8833))) (q (q (w 0x223c73583c3078e 0xe2c08483e1059a 0x212c33c434d8a92 0x15241c5835f0ce6) (w 0x107420682ea883b 0xd3403f84490822 0x1334256835f059a 0x15241c581090832)) (q (w 0x1fe73583e1111e 0x1b9443085891309 0xdec57441098c9a 0xcb4420886111fe) (w 0x70c12182390cf2 0x17403f81091d1e 0x13c4003894c8213 0xdec51088f4800f)))))) (q (q (q (w 0x4244ab8859180e 0x32429484cd000e 0xac08a8095069e 0x15ec272855d1aea) (w 0x110c23d84cd09a2 0x32603f83e10892 0x4262e680b30cb1 0x234015837d1ae9)) (q (w 0x30dc209423987c2 0x1934595895710c2 0xd422685f3095a 0x31c29783e10056) (w 0xd41a78524806b 0xd6271852f00fe 0x15ec53d81c301c1 0x7a2070c0c70aba))) (q (w 0x29ec33c8a0f012e 0x21040708860812f 0x29ec226802d012e 0xd42ae857b07ba) (w 0x1fc1f080c7081e 0xdec4d8402d8192 0xd60168861129a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,1491011),(3,8449581680940526674006),(4,954873076997595161),(6,100065759912069),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,1121515618521759816),(15,153933305790469),(16,194069506760709),(18,436896998315450396),(19,462801633311871894194208710472142952767494),(20,1121515609998917704),(22,4645219034023523983684328517320757),(24,4685771473528018525867083314774148),(25,1008922871206420505),(26,5030604625044728455830158565228597),(30,963886874261626905),(31,144294679154210597713272559296924237373461),(32,227055459819551),(33,15033630744),(34,871612556682188534184180654100),(35,170429872791590),(37,797171222596337686),(40,136904298537032),(41,1265558229099143206),(42,126457260597391),(44,109957672927285),(51,136901614182452),(54,981900731069595794),(60,117658213859383),(61,633894821761471268215095656649),(63,125908377215129),(67,614081131044552416204174696464),(81,1013422626637553797),(83,55531914534989),(85,117658213949526),(88,16846110909),(90,69219305198682468769243342),(91,3911146632926883913769),(93,123151745474615),(96,8264573720825226797064),(97,10404368998033204142103),(98,59380138229840),(99,123709488275657),(100,4645219034023450142663188883226677),(101,127008962437172),(102,61964717119177838510112915),(103,819702966641934361),(104,1603336999258169389),(105,47834460315673),(106,7748474768760792842387),(111,3911146640624740483125),(118,8412152194060115058713),(119,31133308234805965547053076),(120,17614360242809067532637432951517421589),(121,25388807397082652290990086),(122,69823768090473734640025733),(123,84122639949876),(124,557138004968402315688916746292),(125,86321663205428),(127,117107988783156),(128,65287897924442826694860933),(129,86321931657268),(131,84122639835188),(132,633897239502416522232036728969),(133,117108257234996),(134,86321663090740),(135,122416726221243988654497858),(136,117108525670452),(137,117107988668468),(138,5756068780064155664437),(141,14647012049144898576388),(151,12617964804669790478343),(152,47832447229983),(154,564565947767651439914572292244),(155,130870131065863442436268057),(156,212945636025492529259076435972),(164,1121520016703037492),(165,75264044950195159594098772),(166,1013428127953821748),(167,954848893111279751),(171,2301997),(173,9445854485752838684712),(176,1026875696461029401),(177,14943448025054197653570),(178,3959873558),(179,7822090597270244720668),(180,11275083816),(181,2287643985662028464145),(182,1117016417478754461),(185,7969822186296534294537),(187,65288783381671362859958324),(190,4058747622507218919465),(193,1121500773102043188),(195,495452590369857609),(196,32987295154188),(197,136903627317300),(198,23623114783),(199,10201341976),(200,3800308532600855928854),(201,136903694426164),(202,12013690932),(204,7564052382712339865754),(207,136903627563161),(208,14130629332913430413334),(210,972894630654926900),(214,68010268698602297355346065),(216,1121512867729973332),(217,193520556646417),(218,29138736021512),(219,1121499673590276148),(220,1031448570488856661),(224,15369609379),(226,24741763153925),(227,981897982155915325),(230,6494015113552253222964),(231,1121515068833136726),(232,103915459944500),(233,881501563282706316697627066372),(234,95119098552372),(235,10773389486384832880644),(236,136901614051380),(238,92919806599220),(239,125905424130100),(241,846777896962129972),(242,125905692565556),(243,125905155432500),(244,774711505958502453),(245,75264118773201901591314632),(246,1026915284316102788),(247,1062975419295539252),(251,828760198978109492),(253,10920936384940078211079),(256,886453927976544622506294968326),(257,5838905375),(258,262469585601352524755626270751),(264,855784544783220788),(265,846777896961998900),(266,1121520008716419096),(267,819750800968704134),(268,616561847453757594453954560153),(269,1035923583082487942),(270,1035927981128999046),(271,1035927981732978822),(273,8043753304170949574789),(274,3800484190580992712745),(275,14362091606),(276,534855082711522775972787028022),(277,136901614297140),(278,7859159753297231028276),(279,15348082927576656674823),(280,846774597487591476),(281,32039744336100953516482585),(282,846777896022474804),(284,69218973125754593521737781),(285,972895728220299359),(286,1819512527802261548),(287,101715899752500),(288,56628540252201),(290,101717107744820),(296,16846135482),(297,3547445),(298,58830650515497),(301,9187437915487169052696),(302,463924093772029977),(305,423386197889835030),(307,436896996771946521),(308,102266259734690),(310,1878047777884643348),(312,7933005263191407755399),(313,12282388532),(314,1335320),(315,12550823988),(316,105016045478050),(317,103916399468596),(318,968391031362986036),(319,117654254436405),(321,986407079945412756),(322,15906668685),(323,846777897297674292),(325,31133566345106709893292054),(326,1121499673590530100),(327,851275997957562420),(329,1121496923536261172),(330,140754199961652),(331,3691421737),(332,8301971692405998690440),(336,140753327480999),(337,7382482992),(346,102266460979345),(348,14227914836),(353,169328750534692),(357,262462330902642123870004674578),(359,968391031027605556),(360,828760199582089268),(363,1819630178432098345),(364,210013231177783),(365,567041827846181647173513412661),(366,1261038134314082312),(367,7047484996355489955892),(368,51682885427225),(369,828762946817654836),(372,828762948495392820),(373,14362550358),(374,8449437545956878884916),(375,1022420481855488052),(376,1022418281489924148),(377,15237402456538739040278),(378,126037453499314668732710964),(379,8412688192242478899252),(380,7969952822025367101492),(381,64382089098034530724585524),(382,959348643239198748),(383,1121500773101920308),(384,968358592548855860),(385,8449437545957482864692),(386,60480052191273),(388,1548343),(389,689132665597231156),(390,15237452002731239989271),(391,8449559153043764707381),(392,828762947757178932),(395,990910129816936500),(397,3800421137435886804999),(398,83569393704984),(399,123155772080183),(400,28991799351),(401,9187437916044307701812),(402,136903493099572),(403,65288783381669163299807284),(408,1121512867729408024),(409,824254949345116212),(410,1031424930250530868),(411,5608481308422950846488),(412,1031427681043161140),(415,55617007907890002828402740),(416,846777895552704564),(417,1031448572971753524),(419,1031441425005322292),(420,1116994424628510761),(424,3800484175735572308009),(426,31133566403653505653219348),(427,1121514518205505588),(428,860284847150874779),(429,1040455773166428295),(430,66196658576715272812552245),(432,702645114753835061),(434,8449568153646620778548),(435,1819512527667970077),(437,65289669010057028514914437),(438,1013398437112283152),(439,828762947891413044),(441,1022608294705032921024213737494),(444,7969930302377963323527),(447,60150848751894729076154420),(448,47834258989081),(449,140754200305817),(450,117110337724468),(451,959367336950964276),(454,5679337158002905140103077129609241),(456,14906410421715883859997),(457,136903694671924),(459,4564091872093458728512109260570781),(462,1878034033922203674),(463,495452590638030895),(464,5838921759),(465,1720435537103675423),(466,1564854),(468,1035950524204638342),(469,9187478468785342161058),(470,824242854515867700),(475,80273342496835),(480,887298196832829572),(481,896305396087570564),(482,950348591616016516),(483,124804368744580),(486,69219010019235597269631028),(489,127008962355252),(490,1153058408301273140),(491,15385413275336244232244),(492,140754199961769),(493,833265997897203765),(495,584376917663376681140766351505),(497,8117540287063797243956),(498,224857241919534),(499,1031444175731146949),(500,1121498015665127448),(501,1031444175261311109),(503,954875284611965060),(504,1026932878649892996),(505,1026937276696404100),(506,1026937276964839556),(510,8523409190181431484552),(514,842263300809064500),(515,77380403053824954267336861),(517,68009936495049693761577108),(523,8302007728900203028615),(525,1013428123457339524),(527,12544240881519320178708),(528,1035945575865442438),(531,7181353014),(534,14130701413051953504329),(538,12101424440460393521157),(539,47834259308575),(541,3449113),(542,262474421489161483201370275844),(544,1013431426018943123),(552,1013430327178879126),(553,3579091728799551922196),(554,21542740062),(555,15053020595190753755202),(557,923326993851793540),(559,855785096552194183),(560,932334193106534532),(563,986377388634980484),(564,463901001410486280),(571,10478097448975510773780),(579,210013231177775),(584,210030344020047),(596,253981),(602,1585320401457225745),(606,8302003220902126739618),(613,7563957791726800871560),(620,262474421747447430378833854494),(623,441400595929415699),(642,116554071703612),(688,8523427206229543993549),(690,216189826221916168),(691,8412152194057900466201),(694,1031448024424554697),(702,15033172028),(706,262472607915901564626158215193),(725,193520556695625),(732,8302003222551192674454),(735,15033172021),(736,136345280987161),(740,77379554476576516559077533),(748,31133049917346786107006998),(752,1396149973305188390),(766,27716673567),(769,140754200305865),(775,71939609662750368669941926),(776,900767759733424153),(780,123622995615123215393153049),(781,210013633912911),(782,1153051260737888432),(787,1639370194458083372),(790,274855635750423111901601284140),(791,130307430383788),(800,131407076245678),(817,235302065684530),(819,68916741666351189388239046),(827,1153058408905498777),(831,16846110906),(833,208928684621869),(835,454917442461081641),(845,1751936540138848260),(846,47834460512287),(847,423386198627786759),(848,12654930343813439741990),(849,819708464871432246),(851,32038674262801896899411984),(852,1823994134176776196),(853,1842008532686258180),(854,65289410579971019784634500),(855,2629692),(858,3113197),(867,436896996302069777),(869,954875284611965065),(872,75869282695312814160543930),(874,3514649),(875,3547417),(876,3186971),(877,6778363945),(878,3318043),(879,3350811),(880,3547421),(881,3383583),(882,140754200207561),(884,3252517),(891,7933050311282242281606),(893,3547433),(894,15495544278082228994074),(897,1819512527466643500),(898,1842030525603495980),(899,67703646360091815833837593),(900,12130544221903226470881691335905116169),(904,14295523389),(908,436893149219553288),(909,1261037035473543173),(911,229253879316557),(914,3547447),(916,14942340130748496445506),(917,1860038329258098714),(918,1540287703517159497),(924,3547457),(928,1540282755445891091),(929,279256163923689480),(930,12618036865013211799574),(932,68916926151808524284928198),(936,3481929),(937,1783483730447679532),(940,3318097),(943,229254751731762),(945,262472305868950137102397882384),(946,454910297112158281),(947,3318111),(953,1013428676904648840),(957,26297272838396777641328665),(959,3449189),(961,12685009052),(962,80273342496875),(965,1026900988382969956),(966,900800198816596040),(972,32947139744644019507281964),(973,954843394345042004),(975,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(980,14056905429558061867081),(981,3481957),(982,2924897),(984,65289410679057909577621637),(986,3449191),(987,3481959),(994,548888),(995,684627416702812184),(996,15717068780757343856017412),(998,1008886589873487968),(999,25502253115),(1001,657604719426961424),(1004,125909249663177),(1005,1040455222470844551),(1006,51177427936563469212387987540404125700),(1008,53332152868889),(1014,450589),(1015,1031448024021803144),(1024,8449626715836416032917),(1025,136354073264332),(1029,188022998622275),(1030,1031448023216103557),(1035,1261030437329993745),(1037,12581143367518601535526),(1041,210014103674967),(1047,1116993323170717828),(1055,13134536697925339521029),(1079,80273342496798),(1087,193520556679241),(1089,3539004),(1090,450654305036616297564489834521),(1091,1040449724912705683),(1093,1121520017173192864),(1099,69952773394358380187960934883754450966),(1100,14942245541958624911366),(1101,2951807853050911178760),(1103,21475328031),(1108,1121514519010779269),(1109,8301940153461960220805),(1113,391851652568784904),(1114,175925551767569),(1118,68010047175511386971357332),(1119,455610297135174791814160039952),(1127,68010268698602296885616785),(1129,210028196233263),(1130,101717107875892),(1131,454910297112125469),(1132,9187491968584946090036),(1136,46734747344916),(1137,2150170652891482066175843270770732),(1138,25569353822),(1150,15089828501747556081668),(1157,136351656370261),(1159,123160135065756),(1165,11437445226700862644246),(1167,136343133036567),(1169,136349240836228),(1176,222108462866476),(1183,229254013558861),(1189,8449599696438547423365),(1198,21475221545),(1204,1878056575655551012),(1206,12618036868861838114889),(1209,29319919473868719998050326),(1210,8043748802220925706402),(1213,210013029589023),(1214,1540282755446382614),(1215,3416421),(1216,3468379737509561810952),(1217,25636298783),(1219,11363577188362450542617),(1220,3383639),(1221,2810185),(1222,3383607),(1223,794655),(1225,210013230915615),(1226,3416445),(1227,436900846740586518),(1228,3416124),(1229,7248552030),(1230,55531847532621),(1235,732948758531360015135107252228),(1236,436896996302168086),(1237,23019110462),(1238,3579060197556121690134),(1240,16643711036),(1241,186922815889428),(1243,3383679),(1244,3137917),(1245,6308741180),(1246,5838962719),(1248,100061396803607),(1250,1013428127551529110),(1254,119302649348120),(1255,119307280056392),(1256,119303454654488),(1257,3800484190580992712726),(1260,3137596),(1261,3137889),(1262,210562987049040),(1263,101715093651496),(1266,1878056575655624781),(1268,3416405),(1269,279245718563242001),(1271,3514721),(1272,7969961828125110313095),(1276,3449173),(1277,1720458627049250840),(1280,1261055727171215367),(1281,8449622213886123122823),(1282,25636356151),(1283,25502195757),(1285,1715931938080702534),(1286,2629943),(1288,2951807851951399550984),(1290,7969952819276588228756),(1292,2629913),(1293,262470492037476332793191841836),(1294,21475229727),(1296,491575),(1297,7933005284632488460420),(1298,136903493345433),(1299,12988021090697735634960),(1301,186926976639044),(1302,972890232944377992),(1303,250090185208498719256916205588),(1305,18858385487),(1307,279245719435616264),(1310,436895898468384788),(1313,454916894383251529),(1314,25703202864),(1316,3514709),(1319,2213847999418284015624),(1320,3383655),(1321,60479649480735),(1322,136904298897592),(1324,1153052361793077445),(1326,53332153114644),(1327,270246217567690774),(1328,21475328055),(1329,1265541735216627734),(1330,1013431976379195542),(1331,123151745278007),(1332,3121509),(1334,32988905898004),(1336,81917643251765),(1337,972895731307806868),(1338,58488181990141856815158426107096973356),(1340,6510329916),(1341,125907840344228),(1342,32989040230438),(1343,64987179116064012466552977),(1346,1008859098928267289),(1347,59379936641084),(1348,9187433413538822389784),(1350,170427993702438),(1351,27649359932),(1352,6510272572),(1353,507964),(1354,1035940627458949294),(1356,136904298922168),(1358,1031448573777617060),(1362,3449175),(1363,6510215228),(1364,12101501001654058950673),(1366,136903627808952),(1370,6510272565),(1372,274854729019115366590001463342),(1373,247718872306884616),(1375,391859902127611959),(1376,1724930340168548422),(1377,1040455223410761924),(1378,3449161),(1379,841831266384576189692098322438),(1380,436893149219569672),(1381,53332421566534),(1383,3137847),(1384,83568722632727),(1385,32039670540121858879045636),(1386,1261038134985170951),(1387,53331683106847),(1388,1387141674270367780),(1389,3449129),(1390,46525130010744942251767835077227503641),(1391,262473514794756239832910438404),(1392,1153058407294894233),(1394,180875367579668),(1395,1333088032240345093),(1399,21475287088),(1404,6510329918),(1409,16644276311),(1410,1017933926738911410),(1412,1878060425020088388),(1413,3514711),(1415,12618036865012607475737),(1416,3113005),(1418,53332153114694),(1419,136904298913976),(1422,436879403780456479),(1423,1153058408905744568),(1424,53332622688316),(1425,186922681532467),(1426,60150848751903525773131908),(1427,12101424440460527869977),(1428,262472608284849956897687650308),(1440,8117414155484147056661),(1441,279249566853939220),(1442,117657945956485),(1444,1153052361792815276),(1445,10920801280799883427865),(1446,14056873894463186116633),(1447,1031448570488332308),(1448,4095641104608263684157),(1449,262470492295739760873408970758),(1455,14610298719827592052777),(1456,5704687641),(1458,2150145887743171646237996585492486),(1460,972895730301067411),(1462,27716730935),(1464,1261030437330010129),(1465,1117010917370028164),(1468,8412616117598292582454),(1470,3800484194429417726025),(1471,130855843790957),(1473,8486475169636828758163),(1474,117651435364375),(1476,18858385488),(1477,436893145997934600),(1479,93695551328666361425813529),(1481,2287643984011888607240),(1483,136904298799288),(1484,9150490364358582894632),(1485,3481897),(1488,13134545706772720951337),(1489,1531270607113789465),(1490,382851049981132820),(1493,33551491928950896100589612),(1496,108202661326193491427246103),(1497,116554742882388),(1499,7969822193993922060423),(1500,136903493492920),(1502,3800421139085892173844),(1503,1035947774888738918),(1504,999917878961578119),(1505,1035945576267300947),(1512,1117003218775326857),(1514,255041945254959779763485745174),(1515,8523413684433464918150),(1518,1076461478293684399),(1520,60479448268848),(1523,5838725149),(1524,8301827554674377588872),(1525,108202661339699891323461673),(1528,1396163716931960863),(1529,262472003526792244406432153644),(1531,123151745474613),(1534,126454307012669),(1535,109961632350269),(1536,47831507525649),(1537,210012559884319),(1538,436896998315450393),(1539,136903694672041),(1540,136903627710648),(1542,382843353399721992),(1546,14647012062339038109700),(1547,210013231210558),(1550,436900846606368788),(1551,8191327264457543311495),(1552,6510329911),(1553,25703489623),(1555,23623114843),(1556,53332152909879),(1557,1396149973036507155),(1558,1724926489730007071),(1559,27716730942),(1561,3136225745946171088916),(1562,2031679),(1564,207993875794555023565875363844),(1565,13208332681418425950249),(1567,2031713),(1570,99135643833552435346219033),(1571,119996218156275477900419097),(1572,1261048030589820950),(1573,69823657410009289765077124),(1575,3137817),(1576,7382769758),(1578,66498484090639526938181777),(1579,25635987503),(1580,127008761045158),(1582,262470492148165809933201719312),(1583,8523395679932775022793),(1587,7895593803354762059784),(1588,3113067),(1590,1819512527466668073),(1591,229254953082957),(1592,3113019),(1594,3456759802610970293228846808983953707041439748),(1596,491551),(1597,25636462686),(1598,1121515609998917656),(1599,905332389907144840),(1600,21476384830),(1601,2621499),(1603,108312969494662),(1604,21475319839),(1605,463924093772275785),(1606,1603336999258398793),(1609,7969822190145161560087),(1611,3726634145196720463891),(1612,972895730300797023),(1613,1878056575655616589),(1615,208931637723212),(1617,1116922946707988488),(1618,25502031949),(1619,269902968788186869195566759980),(1620,4095636594410358423596),(1623,122113314174698170788184105),(1624,123160269398222),(1628,483359),(1629,279249567927812104),(1630,3113149),(1631,1531279404347629573),(1633,13208332681418425835527),(1634,186923084324932),(1635,279256163923705876),(1640,31133566403654604560826376),(1642,436879402975092761),(1643,16846110911),(1645,68916741670855888258367620),(1647,2941239),(1653,176481749901320),(1656,819740900598726710),(1657,507933),(1658,7248265276),(1659,14942340134597927993410),(1660,14610298741271156064322),(1663,1153058408100339896),(1664,1585320401457192977),(1665,136349911539743),(1668,125907840303268),(1669,31133418946813199999639560),(1670,3800466176181677776937),(1672,1116946039740973081),(1674,7969822190145161560199),(1676,990912328840544404),(1680,129757876101284),(1682,972895731307823254),(1687,3800421132487614603289),(1692,1153051262080065712),(1694,7969961830873688367239),(1696,3854113441943198152676959230550089),(1697,53332421566486),(1698,16711950489),(1699,534845713462633787397194891280),(1708,175925551824927),(1709,3210116319877456404500),(1711,999917878961954963),(1712,102762605759835960454053894),(1715,9445746397716005183689),(1716,450613),(1720,72241804197143180798927044),(1721,140754200305877),(1722,8449581680390569533588),(1725,972895731106570390),(1726,2211045120615058287348242096439340),(1728,972894631594926228),(1730,279256165937201174),(1732,175926021529617),(1734,136904298659993),(1735,25636487223),(1736,999917878962176135),(1739,16711950551),(1740,8781663611061588770958),(1743,9150274191577006022788),(1745,170427993702422),(1748,1261048029516054545),(1751,972891332455989384),(1752,136904298897609),(1755,990910679572783251),(1756,8117288054694580748349),(1759,1071983719337238694),(1761,1396163716932083737),(1762,2695489),(1769,391843406231576584),(1780,12684370014),(1782,6510329885),(1784,2302012),(1786,130857387704455),(1789,7969822190145161552008),(1791,725163654659670032),(1792,945817322658087977592191025183),(1801,1842030525804879918),(1802,127007083225174),(1804,1261048029516038161),(1805,170979897286676),(1806,92365352788008),(1808,84633957858852359148658713),(1810,2150145887743171664255145149112326),(1813,136345280765975),(1816,28790497367),(1817,6161491774034134876168),(1818,1035883995227398199),(1820,11274805288),(1822,8449626720235536687237),(1832,1117002668414541833),(1834,127008962699471),(1835,3800421130838347161625),(1837,8486511133005321936967),(1844,69218862422775455957721223),(1845,125908377215139),(1846,99135717629532080812924953),(1847,227064184307799),(1848,972891882211803271),(1850,122406174444903459155230726),(1852,571996610428368013457378934919),(1855,1116940541041516552),(1859,100062068129845),(1860,16778936483),(1866,25637543998),(1867,116554742792245),(1868,6510272543),(1869,6509994015),(1870,1121520016770392217),(1871,136904298651801),(1874,16711950549),(1887,124258908258459),(1888,14647043593583743614985),(1890,1121518367436087494),(1893,968375087236694163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676385 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42108db1121d 0xb6064802d006a 0x2043ec87ef0af5 0xd746ba82db0cd2) (w 0xf84016800b06c2 0x38f408a400b80fe 0x1424288866909ce 0x2e03f83e10016)) (q (w 0x1f640408daf002d 0x19a4272830f078a 0x39ac284894b1b6e 0x39a2016c00b07c2) (w 0x1b418783c5097e 0xd61f08e6b09ce 0x25e00b84bf06f1 0x2541218cff1245))) (q (q (w 0x2a742f684d10c9a 0xf0c1e384490886 0x39ac01a8d7501fa 0x15e42b8809700fe) (w 0xd61f0800b005a 0x15c401a82390445 0x2e1f0800b005a 0x1b404b834308c1)) (q (w 0x28546ba82830cd2 0x2c0d28e6b0222 0x13342bd402d87c2 0x116c1e284430a12) (w 0x2c0d28e6b0786 0x39c2016c02d07c2 0xbe201ac097098e 0xb2036c3430cd2)))) (q (q (q (w 0x2c03683e1006a 0x23fc2c480ee805b 0x21044b2895711a2 0x35c2b6807f000e) (w 0x17cc11f8b250bae 0x119c6c8866b1aea 0x15740d28e6b00da 0x13941f0800b0a12)) (q (w 0x16240624035805a 0xd4310800712ae 0x364473884ad0ada 0x694735806d08ce) (w 0xf8400585090aba 0x23ca003c02d09ca 0x17ca01ac9c1170a 0x19cc33c864d047e))) (q (q (w 0x7bc32881cc812f 0x25c027805b000e 0x39ac03684671ce2 0xb42728d75034a) (w 0x205a003c3e10016 0x255c40e804f9712 0x1c2248b991082 0x35c2b6807f012e)) (q (w 0x134425684e51aea 0x1b401684671ce2 0xf8400581a51cd6 0x23440278840800f) (w 0x193467f8957103a 0x2a742f681df047e 0x39c425684d1000e 0x13942338d7501ae))))) (q (q (q (q (w 0x694036802d0ada 0x1fc1f08e6b0016 0x18ac0f285f2800f 0xb661f89568017) (w 0x1e00385470a82 0x8c2027c9b71045 0x35cc463406d83ca 0x231c34b88d102d2)) (q (w 0x231a03fc8d102d2 0x56a04bcd9702d2 0x231c26b869712da 0x234404b8169118a) (w 0x1fe03f88c3154a 0x1fc3f98e390d21 0x231c6cb88d080ff 0x4468409782d2))) (q (q (w 0x6b203fc07f1196 0x387446240c58a72 0x8c203fc07f012e 0x38c6ad40979456) (w 0x34bc49240c989ae 0x200c0008bbe81c3 0x3be2d0880281c7 0xb5a07ec3a11101)) (q (w 0x233a08ac71b0d52 0xce403f415b8a6a 0x6960398a3682d3 0x47608e81270d35) (w 0x34220d6c9950d01 0x2e920e6c01107d6 0x1a452741e58cc2 0x7ec08a406981ca)))) (q (q (q (w 0x7be39c86d70df6 0x2962ce80a50345 0x1fa0d0c1a10d21 0x77c03f41a3849e) (w 0x3dc0ca81f683bf 0x8e670a86ac8447 0xcca11fccdf1875 0x12dc51e42438286)) (q (w 0x504491424f879e 0x1f403f4141827a 0x409e8b8280fb 0x41420542cd8a7e) (w 0xb6e125807e820b 0x14f428988870471 0xbe631e8dbe8473 0xed41c782ab0e09))) (q (q (w 0xc3e4ae8e13075e 0x2382199c001128d 0x113c2cf433989ae 0xd362078bd68687) (w 0x2d3c3988899195d 0x6b456a837506d2 0x1c3cd8a2100a6 0x1e1431084810c5e)) (q (w 0x1e8c0fc87c7076e 0x1fc1e38307069a 0xf0412c8c870792 0xd540a98cd080a7) (w 0x159c0e582c10516 0x1fc02985ef0f16 0xd343d187c70a26 0x321c1e483c7060e)))))) (q (q (q (q (q (w 0xf0475288b680a7 0x70430183ee8517 0xf0414588b70d2e 0xaf4059844a869b) (w 0x14432d84210b9e 0x153422c847f0902 0xfcc1fa8423099a 0x22dc0008697069a)) (q (w 0x97c12c841b0516 0xd5c03f40518782 0x13642c4879f01da 0x9d43d18b61131e) (w 0xf041db87850002 0xfcc3cd80510f9a 0x2ce49183f508da 0x9441b88a710a15))) (q (q (w 0x301c3d08aad00ce 0x138c744853104ca 0x1c4434240ed8782 0x159c5d087ab0fce) (w 0x1f341e480ed00fe 0x43d1878b00a2 0xf043cf88b70166 0xf02128c3c104ea)) (q (w 0x7bc3d7425984ea 0xe4c0e58ba1192e 0x151c3d1825d111a 0xedc3c288b70002) (w 0x2cc3c583c10792 0x94402887cd04b2 0x2e84115838483df 0x34bc3a6888d12fe)))) (q (q (q (w 0xf2400087a31cda 0x944059878b0782 0x7bc3c6892304b2 0x92c19d888483df) (w 0x1f340de8c8700ba 0x1fc12c825100a2 0x22dc00087a303de 0x1e5c680424b8782)) (q (w 0x10c415d87510fa6 0x1e341f883fb152a 0x7bc03f825f0792 0xf0445b80010f46) (w 0x1443e685890496 0x301c442424b84a2 0x1443e6824b0a8e 0x7bc03f825904a2))) (q (q (w 0x22dc00087a30166 0x193c12340b38782 0x7be44683d90676 0x19c3d080530f3d) (w 0x1fa40fb822b1c62 0x2d3c34080d701d2 0x17bc0a883ef0c42 0xf040df82750382)) (q (w 0x2cc02887cd0f36 0x2192029c3c7190e 0xf04076879f0262 0x17bc1e081bd03de) (w 0x3b664383c70166 0x1f341db8785016d 0xf04735878d00a2 0x3b6076807f0166))))) (q (q (q (q (w 0x99427186d11d11 0x8ac44641318002 0x1f34076838504ba 0x43d1827500a2) (w 0x2cc73581310f3e 0x14649180530782 0x7aa029c2fd02cd 0x69c08040b38002)) (q (w 0x40622c856081db 0x1e62098c24506fd 0x18d41cf41678c26 0x6fe30a8ab8837b) (w 0x26b20e0c613194d 0x134c08441eb872a 0x7be1a2807e8213 0x1fa125c2b700fd))) (q (q (w 0xcec03f41d583aa 0x96615d807e84a3 0x1fa12fc2b300fd 0x24c03f40918122) (w 0x226044807e8127 0x1fa042c08500fd 0x77403f40818102 0x99646a807e83bb)) (q (w 0x1fa103c20700fd 0x82c03f42098412 0x83e107807e8417 0x1fa0edc1db00fd) (w 0x23403f41e183c2 0x8de11b807e811b 0x1fa106c20d00fd 0x91c03f406780ce)))) (q (q (q (w 0x936126807e848f 0x87203fc24900fd 0x88410b421d8442 0x86e110821a842f) (w 0x7a20f6c22103d9 0x88404a41e98442 0x88611083da812b 0x21ba124c1df0be1)) (q (w 0xa040f4428b931e 0x19e20f4c5ed0be2 0xace29f828183de 0xade49182370ce9) (w 0x9cc17d81c71521 0x6ec230846708b6 0x1f843d08207156a 0x1e7c15b86970f9a))) (q (q (w 0x6ee4918237155a 0x71e13982450459 0x1f320f7c1ef1b19 0x248c0f7822d8516) (w 0x1e34645879a846f 0x154c2a5879f0f9a 0x43d1853f0aa2 0xd443c5428b9246)) (q (w 0x7643d081e906e2 0x1e8c1e38051067a 0xade11b89230002 0x8bc4d982c31c49) (w 0x94c4fc88d309ae 0x1cc43f8879f0d0e 0x72c2e987eb0fca 0x1e2c34289990452))))))) (q (q (q (q (q (q (w 0xedc0f483710482 0x1e8c11b83c70f0a 0xf1422d82190f36 0x413a846700a2) (w 0xadc33d869702a2 0x30a20f4c9230516 0x1e7c012c02506ee 0x7a41c9818b0f42)) (q (w 0x1a5c3e682190f36 0xf1402882b70cf6 0x248c13a846708b6 0x21ba0f4c28b02a2) (w 0x19d210cc37118f2 0xea4084422984a2 0x11346b88443012a 0x2e5c266854d00ce))) (q (q (w 0x410c81e900a2 0xa543d040958d2e 0x7a43e382191a5e 0x144c04a878d0d2e) (w 0x274a084c0010f46 0xa543c587a10256 0x2543c681090492 0x1f1c1e380510d2e)) (q (w 0x43d1821903d2 0xd8c10940518a26 0x8ac52e8a9101ae 0x1443e6821904e6) (w 0x1f1c02887cd110a 0x14600087a303d2 0x1f1c000825d0f45 0x19c33d410983d2)))) (q (q (q (w 0x1a5c04a878d1a5e 0x1f1c08487cd0a86 0x43d1821903d2 0x256028879b0a26) (w 0x984146821b0375 0x335c33f80b10652 0xe141e284670cde 0x2543d082730456)) (q (w 0x1f1c1e380510f36 0x864491800103d2 0x1e7c6cb822c80a3 0x1a9a028c92300a2) (w 0x2c6503809598ae 0x42612c81ab17d1 0x13341fe41bb813a 0x259c000896083d3))) (q (q (w 0x92c12f82688433 0x3be2d180ee845b 0x6c00b801100a1 0x2f402480b88023) (w 0x25344858940802f 0x5d409f80508037 0xe2434840499bf6 0x83c1b98119065e)) (q (w 0xb1417340b9936e 0x5fc06a417581b2 0x234040805081ab 0x149c51684eb0103) (w 0x8de0ee8386845f 0x19e2130c2590345 0xfb4539427580ce 0xa361f682ce8517))))) (q (q (q (q (w 0xade5928d3d00a1 0xaee08988a90525 0x86a15ec2510cf1 0x514765832b053a) (w 0x87c16d429d85aa 0x81c134421f8346 0xa062a982808587 0xb162a98bf70325)) (q (w 0x142167c0bb11e9 0x21da09dc13f0276 0x289449b84d7086e 0x2544162892907f6) (w 0xc4209fc2cf0002 0x4fc4ab42c583be 0x31b411e85e0827f 0xce442c423d8556))) (q (q (w 0xca413c8246859f 0x986042826085cf 0xbf61cc86350d1d 0x1600280d90fb9) (w 0x68a15ec5470579 0x824026826903aa 0x8261058c58809b 0x1874329825f0c81)) (q (w 0xce60ef85f28623 0xcee4068a0300a1 0xdba026c04d048d 0xd16132820d028e) (w 0x1421a6c13f1285 0x97c02681a30112 0x88c081833f080a 0x1ffa19fc1df13be)))) (q (q (q (w 0x54028434f8356 0x122007c019001e 0x15bc1cb40158f62 0x24446781ab0896) (w 0x6629a800f099e 0x17bc1e4866b012d 0x6a40bb40498be6 0x153c04989df0123)) (q (w 0xb6c02d821e8127 0x25e1a6883680b7 0x31520bbc27703c5 0x74403641e3834e) (w 0x746177880080db 0x2c121a6c91b1075 0x1b9c4d3435184ee 0x476573811d02a6))) (q (q (w 0x1c220a9c1430421 0x77c03f407180e2 0x18546c784268423 0x12cc187845686ab) (w 0xe8c50d430f8b06 0xb4c16143579756 0x9ae195832f04d6 0x297a161c1431041)) (q (w 0x9ac49842d38246 0x200a135c00f0712 0x29fa080ce550202 0x365c49b432f834e) (w 0x1fe0f0807e86bb 0x78600080130539 0xa7625789dd0c35 0xd7e7608c1502b9)))))) (q (q (q (q (q (w 0x2d62d085a30169 0x5021b0c3d10869 0x15c400843738112 0x27bc43f43798af2) (w 0x2c8460a873719f2 0xdee1ca8d85075e 0xd861e88ae506c1 0xa3a134c00f04d1)) (q (w 0x3c17d428f801e 0xdf6007897485f7 0x12f21bfc00f1895 0x3c13c4385801e) (w 0xd66007835884f3 0x2c921c3c00f0755 0x3c15a438b801e 0x4c60078130856b))) (q (q (w 0x412018c00f0061 0x3c5114105801e 0xcfe007833e872f 0x8b215bc00f056d) (w 0x3c026422d801e 0x3e00782e6809b 0x2340d18c870ee5 0x31e4440408d80a2)) (q (w 0x103c07a42e786e2 0xe7e3f6886081eb 0xe8e30d89db0b55 0x27bc60b84b506ad) (w 0x1cbc39b8633136e 0x163c1578d8914a6 0x14e420b43578736 0x183c14f82168753)))) (q (q (q (w 0x286418742179b32 0x136c1ff8b28853f 0x1e7427b8b270b5a 0x1b4c36b89e90ea2) (w 0x30340af83cb0d9e 0x330a187c36100ea 0x294427b8d610cba 0x1b3c36684af13d2)) (q (w 0x30340af830f084a 0x15cc008430f80ea 0x23c205ac5a3016a 0x2a5436541b18362) (w 0x18ac0ed81a30be6 0x35820edc2570496 0x35a4743424b8eea 0xd866b488f484af))) (q (q (w 0x365c556825104ae 0xdec03587428757 0xc1c001893d072a 0x1e4c524804480d7) (w 0x261c13687170d9e 0xdea022c2c100d6 0x11407480e5127a 0xdc418380030582)) (q (w 0x1ae5b08e96808b 0x365c1d580330756 0x2da021cd970086 0xa7c0af426d922a) (w 0xa7e257807508a6 0xefc53c868b1415 0x2dc54986850776 0x413680b786e2))))) (q (q (q (q (w 0x1642898307084e 0x16fc0218aad0442 0xa7c5c540599b2e 0x1d448a893b01d2) (w 0x144c0228427016e 0x2402c80430002 0x365c02c803300b2 0x365c18e88368013)) (q (w 0x9441b040098012 0xd72019caad1b2e 0xce019804396c2 0x2082004c00905cd) (w 0xb4a022c37118f2 0x166160887306e2 0xcc03582bd04ad 0x7ec0ba8e748067))) (q (q (w 0x24c437d825314da 0x21ec36d87eb0396 0x2a4c342887910da 0xc1c21383711d36) (w 0x144c0038bb90442 0xce03580330002 0x10c1b880c70af9 0x11417380090066)) (q (w 0xce14b88f88013 0x67c01982411d0d 0x23d2019c2b30002 0xcc14b819f1b2e) (w 0x2617380090566 0x26dc0278487037d 0xb5a019c6cd1466 0x39406c86a90d5e)))) (q (q (q (w 0x10e1b8869f036a 0x1a32022c62907bd 0x12dc685404f9582 0x20c6cf406b80e6) (w 0x13d43968b528107 0xfec26b881b0d42 0x1a60e48068816f 0x21ea06cc2eb1069)) (q (w 0x26f443840e5937a 0x496092887a81d3 0x20820bac4b31591 0x6c441941b5840a) (w 0x208433b886a8363 0x726004827e837f 0xb9c0e48ea51285 0xf20e4c009126a))) (q (q (w 0xf60e4800909e2 0x44a88b0f10ed 0x2c2c39287f905b2 0xb9c01e8dc30e46) (w 0x72437289288393 0x1c943fc82d9126e 0x72601e82e71b86 0xdc453c86a30079)) (q (w 0xb9a0e4c1c911ea 0x72402c81cb9ae6 0x1640e588f080b3 0x2d8417382290392) (w 0x72655a803c80b3 0xf402c869717ee 0x22cc435405985ce 0x3961b880e48397)))))))) (q (q (q (q (q (q (q (w 0x392102c03b00a1 0x39601e82e70002 0xee4405898b1cd9 0x185c2168c7a8443) (w 0x11bc39442518c2a 0x1d4439b8e6d05ae 0x226c0ae86d30daa 0x165c2c883fb00ea)) (q (w 0x4a4357811484af 0xdc412b8df1023e 0x16407280750086 0x3a944864043807a) (w 0x3a944a940e585ce 0xb9c55a80e50086 0xaac0024043807a 0x94c4ae83b5022a))) (q (q (w 0x280434287eb0e72 0x161b880691be2 0x1a60038ea51251 0x1a44958db1129d) (w 0x164002803c81cb 0x24046d8890c800b 0x45412a8004822b 0x16402181c901ca)) (q (w 0xdc4282400585ce 0x13a002c005007a 0xf62cb86330802 0x2b62002cb610009) (w 0x1c3c16082e501e6 0x26a4617812d0266 0x16246f68371072a 0x10e004800501b2)))) (q (q (q (w 0x21aa027c2291055 0xc745128e9b0086 0x6c2021c2e7000a 0xb9c02188730742) (w 0x10e004800501b2 0x6c202cc3891355 0x3ce000893b1a1a 0xc7208ace9b10f5)) (q (w 0x9040d8411f800a 0x72675280968253 0x10c1738009000a 0x4094893a8453) (w 0xb9c002883303de 0x1402180970452 0x408a40438012 0x1406c8c8b05ce))) (q (q (w 0x6d208ac0430012 0x45404b81ef107a 0x364021837105ce 0x7bc0278009000a) (w 0x1408a80970d2e 0x13e14b82e70012 0x13c34b8203037d 0x3641738115012e)) (q (w 0x25a027c009000a 0x24002811f042a 0x37a08ac2e7009e 0x10c08a813f0f8a) (w 0x2394004800501b2 0x4fc1b885890d0a 0x2400280d9022a 0x35a474e88ee8087))))) (q (q (q (q (w 0xb9c08a8551009e 0x26f4435404f8086 0x1406c83711ad2 0x13c570833d0012) (w 0xb9c08a80430d2e 0x110c7388420800b 0x10e1ad80508013 0x1374395874102f5)) (q (w 0x142027c9890b02 0xa6c32040df828a 0xcac10383a6822b 0xb542758ecb01aa) (w 0x22c443805081ab 0x22c07a82388117 0x1dc028408b8fb6 0x47e6ff8d4680ef))) (q (q (w 0xc92094c1430759 0xe8443d413f800a 0x6d6002835082f7 0x82412483e704d2) (w 0x142eb83d31caa 0x80e0028274837f 0x80a10ac1e1056d 0x44c14542298a62)) (q (w 0x140338bb88473 0x24a412e88ee8483 0x19c33a4253925a 0x35ec1bc4255800a) (w 0x142718533062e 0xa340a087ed10c2 0xe7a12bc2eb000a 0x3f412b425d829a)))) (q (q (q (w 0x3fc0fb42579082 0x1411c426d832a 0x9d648f82568473 0xb240f88b1d1101) (w 0x1740328c390422 0x9d40ae8159003e 0x24cc183800309e2 0x10141168257000e)) (q (w 0x140ef88610222 0x320c3418a74803f 0x1cdc3ce82fd182e 0x1b5436b8995136e) (w 0x7c032c6cf0d9a 0xe544b383070006 0x24cc0df89650746 0xe8c032401f800e))) (q (q (w 0xe54679801e80cb 0x964108401f92ae 0x6fe002805d1ca2 0x144a6825d003d) (w 0x846002826c803f 0x7a12ec2f3151d 0x11c40e0401f81fa 0x299422880b48383)) (q (w 0x43c11e40b58a5a 0x1be44c68b6d13de 0x2e4c0af811d0de2 0xc0fc846900ca) (w 0x141ca8075060e 0x248c2f58210821f 0x18f462c8df50542 0xd1c0da8d1904d2)))))) (q (q (q (q (q (w 0x39541e9810106f2 0x1a6408789650bae 0x44449989670bb6 0xd24003814d12ae) (w 0x95c0a8801f060e 0x25343f68861000a 0x1d46e988808203 0x24cc00f82570202)) (q (w 0x42c094401f800e 0x9e422f4101800a 0x834132824705b6 0x844028811d800a) (w 0x5a4139826506ca 0x142094c00503be 0x2d411c8145028e 0x11c40b340b58a5a))) (q (q (w 0xd8c4d841478d02 0x23fc080894d038e 0x57e0028841003e 0x8441b2811d1245) (w 0x9cc0ef826502d2 0x71e002801f11fe 0x7c47f80b50059 0x1d473f40b5929a)) (q (w 0x2d41fd815f038e 0x32c4b280071266 0x7e002801f11fe 0x197c69283f71875) (w 0x1ed418c83130232 0x27ec3fc87f30e4a 0xfa441d839503f2 0x140008aad0316)))) (q (q (q (w 0x8a46cb818b106e 0x31f406c8005003e 0x21c205ac01f09e2 0x24b449481f919aa) (w 0x71e30a830482bf 0x263c43d410f821e 0x7e40604239821e 0x57c03a823912a2)) (q (w 0x8e64c7886a82bf 0x42ed815f11ea 0x365c00f8229000e 0x80c00f415f803e) (w 0x249c08781ce8453 0x44a385db000e 0x57c4798229003e 0x193c026410f816a))) (q (q (w 0x7dc12a85ef04ee 0x3b043a180d705e2 0x27bc615887f19f2 0xebc3978737131a) (w 0x1444a483951376 0x7c0338211068e 0xf341b1800503be 0x23cc00181df00ce)) (q (w 0x43c2a18943003a 0x1405a815f003e 0x7e403a8c66839f 0x251c087801d039e) (w 0x7c000815f11e6 0xd8c614401d816a 0x25c03381df079a 0x1400f85430a26))))) (q (q (q (q (w 0x8a409f801d1056 0x396c12e40b5803e 0x4ac1ca81eb04a6 0x9ec12f804c821f) (w 0x43a026c005051e 0xd8c120801d0002 0x77c1e68543016a 0x1400f80670452)) (q (w 0x37b4026884c816b 0x14405a88f50b12 0x8441e683470a86 0x740ef80670452) (w 0x22fa026c005003e 0x2fc441881d91bfe 0x2d600281f91a1a 0x7640d38c9304c5))) (q (q (w 0x44405a883b1032 0xe5400084f1030a 0x1fe439285890d8e 0x214a05ac00505b2) (w 0x2982087cd0d0fda 0x1ce405a810f17fa 0x2d600082d90ff2 0x43e002857507c5)) (q (w 0x57e28980b50391 0x5ea034c069003d 0x4034817b9a5e 0x134003815f04ce) (w 0x1a61ca801d003e 0x273441d8d0d012d 0x34bc4a8415f8a26 0x150c0af826704a6)))) (q (q (q (w 0x13c400380690a96 0x13400e801f0002 0xfec2ec4069872a 0x1412d801e8393) (w 0x71449841cf80d2 0x115c47e83e51376 0x5d44c086350e52 0x16240c383a31596)) (q (w 0x72a0bac3fb00ea 0x71647c83fb00ea 0x7400388ef0002 0x73c00f8069009a) (w 0x7c512818e803b 0xd8c074404d803a 0x1413981110426 0x1a46f6885280d3))) (q (q (w 0x1c55682270b12 0x1400f801d0456 0x884128817480d3 0x89c03480e98b12) (w 0x8ac5568129009a 0x1a6002801f003a 0x31244b984b30065 0x24b409285891a86)) (q (w 0x1341138069122a 0x8ac55680070002 0x1400e801f0252 0x25c3838950800f) (w 0x29540728aad1286 0x7c11580010bb6 0x14003801d0252 0x9cc2988214800f))))))) (q (q (q (q (q (q (w 0x87a00ec0050456 0x112a00fc0510112 0x8146b04033872e 0x1406b810701ee) (w 0x16d42c181c0809b 0x2b72034c4910b5e 0x1ad402440e5984e 0x12600289e9132a)) (q (w 0x41e11a82ef0371 0x1fac3fc80690d01 0x28841ba81370f3a 0x41e002810680d3) (w 0x1f043678995193d 0x16bc43f8cf701ca 0x79453141258b56 0x27a4591412982b2))) (q (q (w 0x68a0dcc73114fa 0x273433c41c18c9e 0x1421180071512 0xa04012882a8397) (w 0x30fc0338c0901b2 0x154c0c941cf800a 0x51a0c9c005187e 0x1fc439c899512ba)) (q (w 0x20844c98ad70ff2 0x28842ed837506d2 0x72c0e781931056 0x37b442a4147987e) (w 0x24940798589067e 0x140c582eb000e 0xbac0a380250327 0x72e0028c3f0316)))) (q (q (q (w 0x72c47c8c8b11dd 0x40c582eb0326 0x63c0028c3f028e 0x34541938050828f) (w 0x64e0028103034e 0x5de002827b02ed 0xd520d3c1d10469 0x30140348c691372)) (q (w 0x41e1b1810680d3 0x17dc1cc82cb0cc5 0x314406d8e3106ea 0x29745488b1515f2) (w 0x72e00284d70b12 0x1c0e7c98f10e5 0x41e0838a2083a3 0x140e881df00ce))) (q (q (w 0x7942ed806883cb 0x30fc0a3800303a2 0x55c498806480d3 0x161409c88991892) (w 0xc3c06d80e701d2 0x1a6034823881d3 0x10ec4f7887f01c9 0x69a072c7330e6e)) (q (w 0x77c0338005000e 0x2a246c64139800a 0x250400280071066 0x51e0348007126e) (w 0x84a0abc00503ed 0x1411841a7800a 0x796002823483a3 0x3da088c0050221))))) (q (q (q (q (w 0x1407f40f7800a 0x44e002811281ff 0x9ca0cac0050329 0x1413b41eb800a) (w 0x816002827a83ef 0xa1a0f3c00503cd 0x140c14211800a 0x84e00283e88307)) (q (w 0xa4a10ac005051d 0x140db421f800a 0x8860028294836f 0xb7a114c00505a1) (w 0x141744231800a 0x94600282ec846b 0xbda129c00505e9 0x141654257800a))) (q (q (w 0x976002856684b7 0xbfa133c00505f5 0x14180426d800a 0x9d6002830284e7) (w 0xc5a13bc00504f9 0x141914279800a 0x9f6002833484f7 0xb8a13fc0050f91)) (q (w 0x1419b4281800a 0x75e00281d6850f 0x532145c0050681 0x140c5414d800a) (w 0x74e00281d28317 0x2362065c0050195 0x141b7428d800a 0x4c60028130851f)))) (q (q (q (w 0xeb2149c0050725 0x140294295800a 0xa5e00283d280a7 0x3ea14dc00507c5) (w 0x1418540fb800a 0xa8600283d6853f 0x8aa122c0050489 0x140ec422b800a)) (q (w 0x40e002810283b3 0x432085c0050215 0x1407c410d800a 0xaf600283d481f3) (w 0x522160c0050809 0x140054149800a 0x19e00280668017 0x277a0efc00503bd))) (q (q (w 0x140ee42c9800a 0x996002826483bb 0x90a0eac00503a9 0x141114243800a) (w 0x5a600281688447 0x24a162c0050589 0x140484093800a 0x92600282488123)) (q (w 0xd12165c0050671 0x1415d42d1800a 0x8de00282368577 0x54a036c00500d9) (w 0x280c00f4005800a 0x54e0ef82c90446 0x255a169cd971081 0x16e216ac0970566)))))) (q (q (q (q (q (w 0x54c5db88010cd2 0x15c02d80070a72 0x88c00f807d05b6 0xa6202bc1df0592) (w 0x38ac5de4153899a 0x15c06c81531266 0x55c06b82d503de 0x68c02d822d03ee)) (q (w 0xb24111801f00fa 0x7e0ef85f500d2 0x210402bc69704a9 0x51c034801f106e) (w 0x25c0c58956803f 0x104397405b80d2 0x20742e38d890afe 0x6a419784411102))) (q (q (w 0x4f44e280f70a72 0xcec1cf8041872a 0x1da03ec149099a 0x1de081816f01da) (w 0x27416082b50179 0x20c03b814103ce 0xd8c4ec40778206 0x11042bf819d12f6)) (q (w 0x15405780a90a52 0x5bc13482b5054a 0x4f410e806d02fe 0x1dc009819504e6) (w 0xe940d2881d09a6 0x5241ca89330a72 0x52444081030352 0x17d41828631073e)))) (q (q (q (w 0x4e0a4807d03f2 0x2a6202acc2d1805 0x153c440806d83b2 0x2da03bc39500aa) (w 0x72418d807d825a 0x1b44b38933157e 0x259c099807c80db 0x15444e7803d17aa)) (q (w 0x1dc03684d703f2 0x36426b81f9072a 0x1c744ca8c7080db 0x1b203bc23d18da) (w 0x7c02d801300d2 0xb4c41b4013828e 0x208202dc0690026 0x1b60fc839500aa))) (q (q (w 0x7e401e8395016d 0x724096813309ae 0x16c036883480fb 0x255a009c01f0026) (w 0x4c03489510002 0x1440a08e78803f 0x172432685c680b7 0x28c69081cd01de)) (q (w 0x5b40d4853903ce 0x3afa036cd971caa 0x16c0ca827309d6 0x21840d4810300da) (w 0x14e44b285d70fda 0x3514485405b9b2e 0x4c0a3805b01b2 0x4420401f803e))))) (q (q (q (q (w 0x4e009801f1076 0x19c60483090271 0x227c5068b8e803f 0x18c5b2405b872a) (w 0x2aec094819102ca 0x21dc1ca81f90246 0x1c49b800300c7 0x44a8801f12a6)) (q (w 0x4c034895700d2 0x91c02e8e32803f 0x5dc11683950346 0x1b609581df00ce) (w 0x1741e48c7f1029 0x1b5406084f516e2 0x1c7439183f713d2 0x24a453383190ef6))) (q (q (w 0x216403681f91a5e 0x4ac00089510192 0x1c034893709ae 0x1a44ab801f1286) (w 0x2e64019401f8026 0x195a019c10d01f6 0x1cbc31089b71d2a 0x8b41b183af19ea)) (q (w 0x3e401982c103a2 0x544266853514f6 0x1ef2036cd9703be 0x20e31380c30db2) (w 0x36c03880f11575 0x30cc6ac8c8906ea 0x122038c39518f2 0x36a2024c995197a)))) (q (q (q (w 0x1a0425d87df061a 0x1aac56986210ed2 0xf241e883cb0596 0x17e40df84310866) (w 0xc0f881ff0bf6 0x2504009896700d2 0xd0a04ec933000e 0x1a0438181670ece)) (q (w 0x32040e840a38d06 0x1f944fc8d6101ae 0x49c15f82c70146 0x1c404e8319151a) (w 0x281417e868f0c66 0x259c03480030bb6 0x30ac3a686cf1266 0x144c4a080490e3a))) (q (q (w 0x77c00f8d97000e 0x1243f883950026 0x77c4a0839500da 0x7c6cb80070026) (w 0x1b4024873080db 0x365c0ef80071282 0x7c6cb839f003e 0xc5404186fc80db)) (q (w 0x20e16383690f9e 0x9a431481b501c5 0xa5c72a82091a42 0x1b40ef89650bae) (w 0x142036c01f1b2e 0x22ac028409d821a 0xabc145881d13e2 0x16c0c88363054e))))))))) (q (q (q (q (q (q (q (q (w 0x220429a83950246 0x13340a88d970692 0x4dc44c824a80b7 0x2e4c1558077024e) (w 0x18cc03a83951976 0x16c4998077860a 0xe7c4b3800303f2 0x365c03680071282)) (q (w 0x37d202dc013003e 0x4dc02887f91d2a 0xd8c1ba81e70516 0x175c1ca8a21020e) (w 0x259c1cf805b12ca 0x365c1a480071282 0x4c00f806d02a2 0x1b60338b9680b7))) (q (q (w 0x386c4f4893f004d 0x1dec18c84030e3a 0x1b400d40278256 0x20c5f940a3800e) (w 0x1f7c392893f0d06 0x1de455281fd0e5e 0x1d143bd82f30f02 0x135c095839507f6)) (q (w 0xb842c8869d0192 0xbc105807e8107 0xb041f7822d04d2 0x348412488010c52) (w 0x20c4b285d7052e 0x259c4a68933073e 0x77c05180571282 0x16c00180070bb6)))) (q (q (q (w 0x1962017c013003e 0x1fe434786310096 0x7e409583190e4a 0x250415c89350d2e) (w 0x9a025c4cd072a 0x1c00d402783f2 0x2e3c43a407f80b6 0xe5450287f90e4a)) (q (w 0x2e140b588128107 0x20c2bf888b0356 0x1e603c81f9072a 0x1a7401e887d004d) (w 0x108c1ca807909ae 0x15fc1a7888a80f3 0x1a744f582e110ba 0x1e44a3812b0192))) (q (q (w 0x176c025807f0002 0x7c02d8003000e 0x7e01783950026 0x249a025c0e11269) (w 0x7e4001894900ee 0x1de00380130096 0x34bc01e892f004d 0x176c025807709ae)) (q (w 0xe540098003000e 0x251c71a82b88027 0x7c00d80010026 0x4e02d8007005e) (w 0x6ea00dc5370405 0x365c47f401f810a 0x9e009806911ea 0x23fc6a280cf1055))))) (q (q (q (q (w 0x1c478802711e6 0x4e034801311ea 0x9e00385550405 0xe7436f80c31b45) (w 0x286c22b82c706d2 0x20c41468932805f 0x12e199894c807b 0x6a4048837302e1)) (q (w 0x16e16485390206 0x1a600d82b3106d 0x1c419811d053d 0x994162816903be) (w 0x88c02840778026 0x4c13281df04fa 0x4c168884100f3 0xb0c1a9818280ff))) (q (q (w 0x30240ed898f04d2 0x6143c1807f00d2 0x1c1688079050e 0x99416281690196) (w 0x238414340698026 0x36426b811d00f2 0x5a40ef807700d2 0x4c13282c501ae)) (q (w 0x1de0e7893680d3 0x1e600389410036 0x15c49b85891bd9 0x14c03c89351282) (w 0xb140ef8007023a 0x1e6009816904ca 0xdc01581c10595 0xd4c0c18145022e)))) (q (q (q (w 0x88460481db04d2 0x3c1038215005a 0x77c06581eb000e 0x54413282c502d2) (w 0x2072015c01300d2 0x9841cd8e010136 0xd4c1958b731102 0x11dc00582690696)) (q (w 0x1b844fc84fd0792 0x62444187e50fe2 0x35c1b186850092 0x32c4b28921058a) (w 0x3c103821510c2 0x5a40f5826503be 0x1e4015801b0026 0x255c26b8d108017))) (q (q (w 0x26456f401b929a 0x11cc4fc8c5d1746 0x123c2c181890fca 0x109c48488570d0a) (w 0x176c52e8aa714f2 0x35c0b48363060e 0x1a40098265058a 0x250a015c00b00f2)) (q (w 0xb1406b802b059e 0x8540a880270846 0x2c00d800f040e 0x9940ef806900f2) (w 0x3e009816903d6 0x7ac13a80fb00a1 0x6e0098265058a 0x47400d88e110c1)))))) (q (q (q (q (q (w 0x5a40ef894d09ae 0x4c13282c501ae 0x3c02b80790016 0x3e00389408017) (w 0x1c0078d9700ed 0x163c22a8a1c801f 0x32245af83b28037 0x2182013c38d188e)) (q (w 0xe24081802b99e6 0x91441780050502 0x3ba01bc01304fa 0x21840b6815b008a) (w 0xe142668a9306ee 0x313c62340458026 0x7ea034c7531c02 0x2e6c073889903ae))) (q (q (w 0x1b3c3698c0d035a 0x176c0348c470796 0x1d4c374800b00ea 0xda4636888100d3) (w 0x207402289331526 0x109c15482ab055e 0x248400783070a26 0x210400980cb12ca)) (q (w 0x116016800b006e 0x59c3c78c470685 0x31c434083e50ea6 0x10ec3488a931622) (w 0x18d431989b7132a 0xa8c39787310e66 0x109c2ed80450766 0x248400783070a26)))) (q (q (q (w 0x210400980cb12ca 0xb42d4800b006e 0x32945134037986a 0x1b5c4ca879d0b6a) (w 0x1d4c3ac8c470d9e 0xabc15582a918da 0x20da022ccb90b0a 0x4c01b819f131e)) (q (w 0x1dc0cf882080ef 0x24a203bc013006e 0x32c022895100d2 0x8ac03b800f1812) (w 0x31b415582a9006e 0x4c1838513084e 0x263c48640698016 0x1a41b48a9280f3))) (q (q (w 0x2d2a034c0790736 0x63402489290386 0xdc1158c09001e 0x2b6c4f7800b0026) (w 0x287439887330e6e 0x142024c07700d2 0x3a406b803b04a2 0x21dc43d8871061e)) (q (w 0x7ac03b804910da 0xc1c28984270196 0x8ac0f08c09001e 0x365c0058013006e) (w 0x3a6406c400f806e 0x69a01bc00f012e 0x135c60e80d71bd2 0xd8c08181a68093))))) (q (q (q (q (w 0x7ac5f389bd10c2 0x3c06c8841048a 0x13441d40698026 0xfe44f481a712c2) (w 0x10dc3f8836307f6 0x32c0f58983137a 0x8ac5cb803d09ae 0xcc400780d9006e)) (q (w 0xde0348013000e 0x2504069800f1299 0x24da026c037000e 0x166c33a869715f2) (w 0x8ac0078007126a 0x1a61cd8013009a 0x1a5c4a180450035 0xc1c21389090cea))) (q (q (w 0x4c115800b006e 0x34c026800f00d2 0x69a005c03700d2 0x3c43a401b86c6) (w 0x2c439400f8016 0x16240244007800e 0x116009803783d6 0x21da024c00b1101)) (q (w 0x2c33a8697008a 0x1c00980490456 0x44c0284007801e 0x1bac0e9400b81fe) (w 0x22d46e28aa8801f 0x279439280468027 0x58c67b879d0f26 0xe441b381b8808b)))) (q (q (q (w 0x7e431a8c21008a 0x1161e7839502fa 0x2c2435485dd001d 0x374030897f12d2) (w 0x93c38c879301d6 0x3e1e784b70366 0x286c30c8c4f18ad 0x9bc5218c8308ae)) (q (w 0xe5407283af0766 0x12610582f8808f 0x21fa026c0fb0139 0x63a030cc8d0f5a) (w 0xa843c940698316 0x263c43c40778b5e 0x77406f4079800e 0xb44026821f0502))) (q (q (w 0x2de403b407f80ce 0x2ab4610807911e2 0x1fc03386790a76 0xba03bc007005a) (w 0x1cbc3988625131a 0x115c1f283af19ea 0xe542e98061037a 0xae449c893d0052)) (q (w 0x1c03f8003030a 0xbf43308c748053 0x1c944db871f1856 0x1e44010845704de) (w 0x320c1d7879d0f26 0x194092861915de 0x24ac4ac839501ca 0x21c2010c00712b6))))))) (q (q (q (q (q (q (w 0xbe03386790a76 0xa843f88355008d 0xc010802f079e 0xa4000853b00fe) (w 0x19c556867900d2 0x1dc2c1858d0b1e 0x1dc2c7886b005a 0x69a010c02d00fe)) (q (w 0xe241b1826d009a 0xa60f58af914f2 0xac2010c021044d 0x1f941d8877f01a2) (w 0x33dc34287310e16 0xddc4cc81bd001e 0x20c440f85d31486 0x31f441e88391076))) (q (q (w 0x2be418380030002 0x214a007c007072a 0x215442f885b008e 0x160c2c6800f19e6) (w 0xc1c001839515f2 0x84556818b000e 0xb403386790a76 0x33dc1358cf2801f)) (q (w 0x263c5218ded0586 0x20e4418881f1056 0x14ec03387c518fa 0xa82017c007084e) (w 0x21544298793079e 0x2ecc023cded0b5e 0x74a030c0670a76 0x1f944fc877f197e)))) (q (q (q (w 0x115c37483e50d0a 0x1962c6858319f2 0x1a61de88d7109d 0xa8403287f105f9) (w 0x1a12032c3cf0ba6 0x2ff442e8077969a 0x21c4521806900ca 0x1e4023858f00c2)) (q (w 0x14ec0338001005e 0x62c33c800f084e 0x840168067155a 0xcb4106800a801f) (w 0x8400780aa805f 0xd7c0738e18801f 0x1fc45778c2b012a 0x1d4c398871d0d9e))) (q (q (w 0xd8c1b4837504a6 0x6f41ca83cf1442 0x254c486807f11ea 0x2ab449b818b106e) (w 0x19c33c853b1252 0x44a8894f1286 0x1da010c007005a 0x24a4010885906ee)) (q (w 0x19e449b88370a76 0x253c0338aad0316 0x3c003802d1286 0xe1c48780b2801f) (w 0x14c40888cda8043 0xd32030c00709c6 0x84c4108a05159e 0x1c00081d904ba))))) (q (q (q (q (w 0xdf4762857f155a 0x4446c08283001e 0xa6c1bc8d7b0232 0x196016853109c6) (w 0x19412e813f1061 0x196003802d001e 0x97440f87ed1055 0x1de00381d900d3)) (q (w 0x3c13b801d155a 0x23ba00ec065005a 0x97441881010fda 0x3c032801d10a6) (w 0x764006401d800e 0xaec6bd8aad005a 0x138c0888061026a 0x74211802d0a62))) (q (q (w 0x8ac03b400d800e 0x9e44878cb080c3 0x1de15d82b680cb 0x1a403cc53103d6) (w 0x3c010806100ca 0x1c016853104ae 0x3600e8423001a 0x2b5c1ab80a70971)) (q (w 0x5f431985d31042 0x1da41ba8369072a 0x20f441c81bd07ca 0x8fc18c401d800e) (w 0x1494291811907ee 0x7441d402183f2 0xb4000800f04ba 0xc1098a21000e)))) (q (q (q (w 0x3c11581d904ba 0x14ec33c8007005a 0x5cc234401d805a 0xa02030c3950322) (w 0x18447780658286 0x40c0c9880f055e 0x1a4411d821a80c3 0x90c4db828f0712)) (q (w 0x23bc3ef8143000a 0x214c5ff87ed0d0a 0x14fc0ec82cd00c2 0x74496825d1062) (w 0x1c016800f0002 0x3c12e818e803b 0xb40ec800700c3 0x6944c787fe80d3))) (q (q (w 0x14fc166819303f2 0x4a03fc3950846 0x256449d8819079e 0xb340c9800100fe) (w 0x8e4003853f0846 0xb4007810300ca 0x3400e806900c2 0x263c4214013800e)) (q (w 0x2be2030c39519e6 0x1941c481311932 0x263c4358143000a 0x86a002c53f00c2) (w 0xa3c1408235029e 0x114415898f0586 0x20e441e883b103e 0x1c12e87c51066)))))) (q (q (q (q (q (w 0x740348013000a 0x34016800f0002 0x1c942bf8320800b 0xe540fc83190042) (w 0x8ac0f08076801b 0x46400688f503d6 0x14c414d83791af6 0x25444a785d309c6)) (q (w 0x3c0168001000a 0x62c016400d800e 0x254c48680628027 0x4c41b800d126e) (w 0x144a8822b11ea 0x76007802d0002 0xa8439886cf004d 0x254c48688770db6))) (q (q (w 0x1c4a783cf001e 0x7460480219252 0x3449b8013106e 0x1418f8005005a) (w 0x30240108936801b 0x23d411581e100f2 0x3c0098837001a 0x20d2002c02d000a)) (q (w 0x14175894304ba 0xb62002c007001e 0xa52006c0051846 0x3e11b813b0216) (w 0x18d4312825b0ebd 0x2be44cb80bf0f26 0x29742d78c511336 0x174c007894109ae)))) (q (q (q (w 0x257c42089670b12 0xb6a007c00711fe 0xcb441781dd0112 0x7ac0078965041e) (w 0x1442088ff0592 0x2f745a4400f801a 0x97c13281eb0452 0x7ac0888267000e)) (q (w 0x2e44b2401384ca 0x25042d781cb0f22 0x37b413288610026 0x3c34c896711fe) (w 0x3e0028589001a 0x2152009c0251065 0x164194401d804a 0x99c08c82070a3a))) (q (q (w 0x24ac0f5828107f6 0x1c088895911ee 0x69c1b18a908043 0x2b2c5a840278222) (w 0x23bc1fd8a91030e 0x9c0f5800311f2 0x19c0008021133a 0x216a010c5890482)) (q (w 0x802013c0071bda 0x1bbc3f9803b0f6a 0x8c439486910016 0xa742e98acb0712) (w 0x217442f83fb1a82 0x26746f6884f10a6 0x8467881eb004e 0x19c00085890482))))) (q (q (q (q (w 0x2e006800f000a 0xa4c0148553103d 0x866f6898f10d6 0x23dc47c8b7d11dd) (w 0x11c013402d800e 0x1624010802d0052 0x23e2010c1b10002 0x9e47d88f10396)) (q (w 0x2a1c1168bdd16fd 0x7ac1b18205042a 0xd640d781988077 0x111c12683f504b2) (w 0x2041c5826d041a 0x69c14581d500a6 0x12b401d81b70422 0x1a443fb89ef0b66))) (q (q (w 0x7ac03380050b12 0x69a01dc00710aa 0xca40268207042a 0x215401d838904da) (w 0xdc0a581eb00ce 0x16242898ded004e 0x19c01081510002 0x340058007000a)) (q (w 0x13c3c8400b801e 0x362c48bab0b5e 0xa041148b4503d9 0xa4c09f882a801f) (w 0x4fc568403b8a8e 0x162401d839504c6 0x57a01dcc3f000a 0x400280b50a96)))) (q (q (q (w 0x1ac404404589e2 0x33c447788f90326 0x42a582570526 0xa440f4047800e) (w 0x84c023882b1bda 0x142c4803b008a 0x314201dcc3f0016 0xe3c49886dd001a)) (q (w 0x267436d898f15f2 0x23dc47d88f9030a 0x16243f0800319e2 0x42a38293000e) (w 0x5d447c400d800a 0x1f8400188ef11f6 0x217442f8174808b 0x16246f68853109e))) (q (q (w 0x444007827a808f 0x1140f5822b008e 0x144c01d8151001a 0x30fc000800b000a) (w 0x40c08f400d800e 0x740ec85530742 0x37b421186c70026 0x84c010400f8b12)) (q (w 0x2c61f800d001e 0xa442a400f800a 0x9c6f6822b006e 0x400285890fc2) (w 0x7607989248027 0x940168213006d 0x1624009800f003a 0x30fc000800b000a)))))))) (q (q (q (q (q (q (w 0x2ec002400b801a 0x39bc002400d8016 0xbc140400f8016 0x6c44f401383d6) (w 0x4640ac887701ae 0x3c39786cd0026 0x2c0028513012e 0x1a42007c22b03d6)) (q (w 0xcb41c481f11762 0x8ac0f581190306 0x24a2009c9b714a2 0x8ac0078bb90e0e) (w 0x44a8800d11ea 0x14289809712ae 0x2a1404b400d8016 0x3449b84d70a26))) (q (q (w 0x257a002c00b000a 0x1c00289451b2e 0x3629c808a8017 0x1c00583a110f1) (w 0x1a5c1c18838801f 0x19ea00dc007000a 0x58449c401d80ce 0x3c47b822b163e)) (q (w 0x257c00d80050d2e 0x2182005c0070016 0x16c440800f8952 0x141648b17000a) (w 0x860a6839e8037 0xabc0434025800a 0x5bc08c8191054e 0x1044b28bd100a2)))) (q (q (q (w 0x14e4266800d04e2 0x6a40818149072a 0x3bc062400d800a 0x40c0a484d303c6) (w 0x32a437180a4804f 0xa8c397846903e6 0xabc6c48073034a 0x65c0bc8027103a)) (q (w 0x6a40818149072a 0x1ea43404027800a 0x38041538a448053 0xa431086230cae) (w 0x1b6c1ca817d0c62 0x18ec20a8216805b 0x13041d4802d12ca 0x9c2bb816d01de))) (q (q (w 0xc1c29c836306d2 0x34499800b0db6 0x944a087ed10c2 0x220451080050292) (w 0x6c00287c50292 0xac08188bc801b 0x23fc0a18245186a 0x340a480050a72)) (q (w 0x365c002400d800a 0x3606c800d1082 0x8b40ee820503c9 0x6e026808d00a2) (w 0x13400d814501a9 0x2da433480428037 0x14d407a840f0062 0x99400d4025899a))))) (q (q (q (q (w 0x6e002853505a2 0x6841b181790335 0x1884142857f19ea 0x11642bb83111ace) (w 0x133429a80c700f6 0x332013c007000a 0x2e64333822f042a 0x103c0f48ac30092)) (q (w 0x133401980c701ea 0x3802015c0070a6a 0x36e2016c6810c46 0x16ec4dd81a102f2) (w 0xbe002857f0b6e 0x3c2018c3951865 0xc6518565055a 0x22040918967060e))) (q (q (w 0x74c5348a06806f 0x22641e486eb0e06 0xdc02e805f0ee6 0x6440e803101ce) (w 0x48c0b28027005e 0x259c18380031102 0x14d42668033072a 0xac4b281bd0ba6)) (q (w 0x140638941073e 0x26543fc802c8033 0xc5c7871d0e4a 0x1bda013c395060e) (w 0xae62f837f1782 0x1b340bc8b4102a9 0x26ec5b681a106c6 0x17401584830afe)))) (q (q (q (w 0x7a456183f50e92 0x9c4b280f5081e 0x220409186db02ca 0xe542668535060e) (w 0x54400280c7073e 0x1cca00cc0070032 0xa40388625112e 0xc1c001800b037a)) (q (w 0xa60068123072a 0xab44f48cc51435 0x1b3c64d84b10512 0x36a45088abb0aca) (w 0xc1c001881d1ca2 0x2204091816512ce 0xae4998941079e 0x1b341ba89b70129))) (q (q (w 0xb65a18159198e 0x9a40088181032d 0x195c31e863b042a 0x4242658285013e) (w 0x1c0d5825909a6 0x26544db80b08023 0xb742b286cf0d9a 0x195a018c1230016)) (q (w 0x44142816d0c76 0x35c018805d0212 0x2b42698259005a 0x250401489650056) (w 0x24cc4b38005029a 0x5941ca800b0032 0x1c00688810246 0xa843674011873e)))))) (q (q (q (q (w 0x1d44a083cf05ba 0x54444083070692 0x3400580050042 0x3400c89330022) (w 0x31bc56340118016 0x365c008401993d2 0x3540284011800a 0xb44026826516e6)) (q (w 0xebc67582348043 0x7947288363042a 0x13401081dd003e 0x994168801b186a) (w 0x18b4340401b800a 0x2654348859518e2 0xa8c3978731136e 0x6ac40e82af1b12))) (q (q (w 0x1b6c0028921080e 0xe41b5401f8736 0x2a4c204836303a2 0x86002853502da) (w 0x16546388d7d0d01 0x18cc4db89950d22 0xa8c397873103ea 0x1bc1578d891976)) (q (w 0x144010815b103a 0x248460f8d5f009a 0x1b6c002853503d6 0x5c02640218736) (w 0xa9c08d80a1005e 0x287441f8753103a 0x1ce44bf895d1b12 0x26ec3fc87f106d2)))) (q (q (w 0x15fc07785bb0d22 0x1b6c1cd801f0042 0x140a689411242 0x133401289650ba6) (w 0x12c46224017800a 0x1ccc0908ac50032 0xf3c6c489eb0e62 0x32ec1488be0803f)) (w 0x46c354875318da 0x10c39b0242 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1491011),(2,224),(3,229),(4,69521204585165703364550852),(5,100),(6,704536),(7,16644276255),(8,14429110327),(9,124830778177974532880130071),(10,534850852282945979700842012808),(11,41210429085104387110884483555297320985),(12,1032474033024852088682172325894),(13,9150553435095672619033),(14,140754200231976),(15,2150185507567379882445288782372881),(16,1182067452659392753297339136219004038983778308),(19,255046175609803640737701814297),(20,262474421341578521762098118687),(26,117659958190103),(30,123708480487448),(31,144294679154210597713272559296924237373461),(37,14362132566),(42,391847256132993055),(43,16711950376),(54,136904298799144),(61,633894821761471268215095656649),(62,32040334640926759022157865),(73,1013420427614298152),(105,47834460315673),(126,16643711031),(129,10537345173),(130,1013427026496037017),(135,1013428677710069917),(136,14295474325),(138,131407076245681),(141,14647012049144898576388),(151,12617964804669790478343),(165,75264044950195159594098772),(166,123709488275613),(178,3959873558),(189,8485894127209840713753),(211,103366442500244),(216,1121512861085384728),(226,69519949634537311202254873),(227,58830784749609),(236,16711622809),(242,103366442385556),(245,1499315),(265,136901613240344),(268,876646),(272,17181909175),(274,3800484190580992712745),(277,16711622839),(281,32039744336100953516482585),(290,12416639129),(306,12416639016),(319,1033125767164584837124),(320,101167351906452),(348,14227914836),(350,140754200232089),(356,12416393256),(368,51682885427225),(382,25636429871),(386,60480052191273),(438,1013398437112283152),(448,47834258989081),(527,12544240881519320178708),(531,7181353014),(542,262474421489161483201370275844),(623,441400595929415699),(736,136345280987161),(766,27716673567),(776,900767759733424153),(833,208928684621869),(846,47834460512287),(877,6778363945),(914,3547447),(924,3547457),(937,1783483730447679532),(945,262472305868950137102397882384),(946,454910297112158281),(987,3481959),(1137,2150170652891482066175843270770732),(1198,21475221545),(1204,1878056575655551012),(1214,1540282755446382614),(1215,3416421),(1217,25636298783),(1226,3416445),(1240,16643711036),(1246,5838962719),(1256,119303454654488),(1257,3800484190580992712726),(1266,1878056575655624781),(1268,3416405),(1282,25636356151),(1288,2951807851951399550984),(1303,250090185208498719256916205588),(1322,136904298897592),(1324,1153052361793077445),(1350,170427993702438),(1353,507964),(1362,3449175),(1375,391859902127611959),(1409,16644276311),(1483,136904298799288),(1505,1035945576267300947),(1523,5838725149),(1525,108202661339699891323461673),(1536,47831507525649),(1542,382843353399721992),(1559,27716730942),(1591,229254953082957),(1606,1603336999258398793),(1631,1531279404347629573),(1665,136349911539743),(1687,3800421132487614603289),(1692,1153051262080065712),(1739,16711950551),(1752,136904298897609),(1808,84633957858852359148658713),(1835,3800421130838347161625),(1846,99135717629532080812924953),(1871,136904298651801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676385 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x840ae8c2f0d99 0x303406d80e70736 0x1d4c398895c8043 0x1b6c090811b0032) (w 0x661cd8a9306d2 0x28443678c6f0ec5 0x16742ca801902ba 0x7c1b480e70042)) (q (w 0x1b6c1cd8a93181a 0x1d449080050b52 0x2c49983cf001a 0x5344a0801b002e) (w 0x109c006800b000a 0x3c440801111fe 0x3e0028d971102 0x150c49380291269))) (q (q (w 0x12c4a4801d00da 0x14007894d0d2e 0x4436d80268023 0x12c006800b02ca) (w 0x344798035001e 0x882006c00f10ea 0x3c4a6800d0d2e 0x414581400d800a)) (q (w 0x3e42082c9000a 0x4bc13f802312d1 0x2a9401e841f12fa 0x1fc43f9809313d2) (w 0x166c5f3898310c2 0x210400580051102 0x3c4a0800d09ae 0x3f4006400f801a)))) (q (q (q (w 0x99400bc8ff0023 0x69c08888608033 0x7ac4d8836306ee 0x6400888ff0037) (w 0x135c2e04011801a 0x3400780111282 0x46122801a801f 0x24cc4e8808f0029)) (q (w 0x70c4b48841048a 0x1fc41b1810303ca 0x26f440e886106da 0x16a46008be71306) (w 0x2504122800b000a 0x220400688410022 0x10f2008c00f002e 0x1c744f489e5197e))) (q (q (w 0x395c0fc84df0632 0x5626b812b0ba6 0x150408784d50701 0x1b347108d03000a) (w 0x250200bc8810bfa 0x34440801701a6 0x15c007c011001e 0x36c40074011800a)) (q (w 0xbf44714017800a 0x32343418a8d140a 0x1c944bf89950fea 0x1eec3d987b70e72) (w 0x2fac0fc83950033 0x20ec41e882b0ba6 0x150c00b803d057a 0x1a5c000800d0016))))) (q (q (q (q (w 0xc0088005001e 0x243188a588037 0x20ec03d8459060a 0x153426681d90426) (w 0x40068513172e 0x44002800f0d2e 0x7e400c401d800e 0xae449e85d317d6)) (q (w 0x661ca800b001a 0x1a7443d81c700f9 0xf4000800d0032 0x440078005003a) (w 0x8611288f8803f 0x7401e801f0362 0x3400580050036 0xc008800f0002))) (q (q (w 0x7e402a88708037 0x5ec1ca8001125a 0x714477401d8002 0x40068017003a) (w 0x5e00d8011001e 0x120452c81151a71 0x133403d84590012 0x400685130a9a)) (q (w 0x5c002800f0d2e 0x164400a4009800e 0x2494496892f05c2 0x2c008800f0002) (w 0xfa00ac395001a 0x28bc2c882330eca 0x2afc17082191786 0x2c00a8d2f0032)))) (q (q (q (w 0x6c00180110002 0x144c00780170012 0x844774003801a 0x5c004800311e2) (w 0x3c000800d0016 0x35c20f40038022 0x46400982810ed6 0x20ec4e885d313a6)) (q (w 0x400580050b52 0x1844004c00d0456 0x135c34b86731d3e 0x8ac52a8b970296) (w 0xc0078513000a 0x1d2a00ac007001a 0x174c4e98e6d0026 0x21ec00583cf001a))) (q (w 0x40048381002a 0x1a5c3398e9f0022 0x29545cb814b09ae 0x3c28980050456) (w 0x3800d0006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h16 h28 h32 h44 h46 h52 h56 h58 h59 h62 h63 h64 h79 h116 h120 h122 h123 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3898,(R u1 Z3 1),(R u1 Z3 1)⟩,Z957,Z1782,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z177,(R (R Z3978 u60 60) u79 79),Z177,Z177⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z496,Z4079,Z496,Z496⟩,(R Z1338 u122 122),Z2148,Z3521⟩,⟨Z654,(R (R Z1548 u96 96) u126 126),Z2383,Z3724⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3919 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,Z1817,Z2753⟩,⟨⟨Z288,Z3998,Z288,Z288⟩,(R u85 Z1168 85),(R u101 Z1995 101),Z3320⟩,⟨⟨Z517,(R Z4097 u60 60),Z517,Z517⟩,Z1373,Z2205,Z3577⟩,⟨(R Z747 u16 16),(R u63 Z1572 63),Z2409,Z3773⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3937 u60 60),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1026,Z1859,(R Z2858 u127 127)⟩,⟨⟨(R u1 Z411 1),Z4022,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1239 57),(R u120 Z2045 120),Z3415⟩,⟨⟨Z547,(R Z4121 u60 60),Z547,Z547⟩,Z1435,Z2260,Z3639⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),Z2478,Z3816⟩⟩,⟨⟨⟨Z148,(R Z3958 u60 60),Z148,Z148⟩,(R u85 Z1066 85),(R u101 Z1894 101),(R u57 Z2928 57)⟩,⟨⟨Z471,Z4042,Z471,Z471⟩,Z1305,(R u57 Z2083 57),Z3458⟩,⟨⟨Z594,Z4148,Z594,Z594⟩,Z1496,(R u101 Z2310 101),Z3670⟩,⟨Z925,Z1752,(R (R Z2562 u52 52) u58 58),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z968,Z1796,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z181,Z3984,Z181,Z181⟩,(R u21 Z1130 21),Z1957,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z500,Z4083,Z500,Z500⟩,Z1352,(R Z2164 u122 122),Z3546⟩,⟨(R (R Z697 u16 16) u46 46),Z1553,(R u63 Z2388 63),Z3752⟩⟩,⟨⟨⟨Z61,Z3923,Z61,Z61⟩,Z1001,Z1825,(R u120 Z2791 120)⟩,⟨⟨Z336,Z4002,Z336,Z336⟩,(R u32 Z1187 32),(R u101 Z1999 101),Z3325⟩,⟨⟨Z521,Z4105,Z521,Z521⟩,(R Z1389 u123 123),(R Z2221 u123 123),Z3593⟩,⟨Z816,(R (R (R Z1604 u79 79) u96 96) u127 127),Z2435,Z3778⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3943,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1038 u116 116),(R Z1868 u116 116),(R u120 Z2893 120)⟩,⟨⟨(R u65 Z440 65),Z4026,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1251 57),(R u120 Z2051 120),Z3425⟩,⟨⟨(R Z559 u79 79),Z4127,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1445 u96 96),Z2264,Z3651⟩,⟨Z897,Z1712,Z2484,Z3824⟩⟩,⟨⟨⟨Z155,(R Z3964 u79 79),Z155,Z155⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨⟨Z475,(R Z4047 u60 60),Z475,Z475⟩,(R Z1313 u58 58),(R u121 Z2102 121),Z3491⟩,⟨⟨Z600,(R Z4157 u60 60),Z600,Z600⟩,(R u62 (R u32 Z1504 32) 62),(R u101 Z2320 101),Z3696⟩,⟨Z930,Z1756,(R (R Z2567 u52 52) u58 58),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,Z972,Z1800,Z2700⟩,⟨⟨Z186,Z3990,Z186,Z186⟩,(R u21 Z1142 21),(R u37 Z1961 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z504,Z4087,Z504,Z504⟩,(R Z1362 u28 28),(R Z2169 u122 122),Z3564⟩,⟨Z717,(R u32 Z1558 32),(R u63 Z2394 63),Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3928,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1014 u28 28) u52 52),(R (R Z1842 u44 44) u52 52),Z2806⟩,⟨⟨Z386,Z4007,Z386,Z386⟩,(R Z1205 u56 56),Z2018,Z3333⟩,⟨⟨Z531,Z4109,Z531,Z531⟩,(R Z1393 u123 123),Z2252,Z3615⟩,⟨Z830,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3948,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1046 21),(R u37 Z1878 37),(R u120 Z2901 120)⟩,⟨⟨(R u65 Z447 65),(R Z4031 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1271 121),(R u120 Z2056 120),Z3434⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,(R Z1470 u61 61),Z2268,Z3656⟩,⟨Z903,Z1727,Z2488,Z3835⟩⟩,⟨⟨⟨Z159,(R Z3969 u79 79),Z159,Z159⟩,(R u21 Z1080 21),(R u37 Z1908 37),Z3097⟩,⟨⟨Z480,Z4054,Z480,Z480⟩,Z1317,Z2117,Z3508⟩,⟨Z614,(R u62 (R u32 Z1513 32) 62),Z2362,Z3712⟩,⟨Z936,Z1761,(R (R Z2591 u116 116) u122 122),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,Z984,Z1810,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z258,Z3994,Z258,Z258⟩,(R u85 Z1158 85),(R u37 Z1972 37),(R (R (R Z3313 u96 96) u126 126) u127 127)⟩,⟨⟨Z512,Z4091,Z512,Z512⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z3570⟩,⟨Z721,(R u63 (R u32 Z1562 32) 63),Z2400,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3932,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1018,Z1848,(R Z2829 u56 56)⟩,⟨⟨Z403,Z4017,Z403,Z403⟩,(R u120 Z1224 120),(R Z2034 u56 56),Z3339⟩,⟨⟨Z538,Z4116,Z538,Z538⟩,Z1428,Z2256,Z3619⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),Z2468,Z3791⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1061 85),(R u101 Z1889 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z462,Z4038,Z462,Z462⟩,Z1282,(R u57 Z2070 57),Z3441⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4141,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u85 Z1487 85),Z2276,Z3663⟩,⟨Z920,Z1734,Z2537,Z3861⟩⟩,⟨⟨⟨Z173,(R Z3973 u79 79),Z173,Z173⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z489,Z4058,Z489,Z489⟩,Z1328,(R (R Z2141 u44 44) u58 58),Z3514⟩,⟨Z618,(R u62 Z1518 62),Z2373,Z3718⟩,⟨Z945,Z1770,Z2607,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3899,(R u1 Z7 1),(R u1 Z7 1)⟩,Z959,Z1785,Z2636⟩,⟨⟨Z178,Z3981,Z178,Z178⟩,(R u85 Z1111 85),(R u101 Z1938 101),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z497,Z4080,Z497,Z497⟩,(R Z1339 u122 122),Z2150,Z3524⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1549 u96 96) u126 126),(R u63 Z2385 63),Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3920,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,Z1818,(R u62 Z2770 62)⟩,⟨⟨Z291,Z3999,Z291,Z291⟩,(R u85 Z1170 85),(R u101 Z1996 101),Z3321⟩,⟨⟨Z518,(R Z4098 u60 60),Z518,Z518⟩,Z1375,(R Z2217 u123 123),Z3578⟩,⟨(R Z748 u16 16),(R u63 Z1573 63),Z2413,Z3774⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3940 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1029,(R Z1865 u116 116),(R u120 Z2887 120)⟩,⟨⟨(R u1 Z417 1),Z4023,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1242 57),(R u120 Z2047 120),Z3417⟩,⟨⟨Z548,Z4124,Z548,Z548⟩,Z1436,Z2261,Z3644⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2479,Z3817⟩⟩,⟨⟨⟨Z149,(R Z3961 u79 79),Z149,Z149⟩,(R u85 Z1068 85),(R u101 Z1895 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z472,Z4043,Z472,Z472⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2093 121),Z3460⟩,⟨⟨Z595,Z4149,Z595,Z595⟩,Z1500,(R u101 Z2311 101),Z3689⟩,⟨Z926,Z1753,(R (R Z2563 u52 52) u58 58),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3904,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,Z1797,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z182,Z3985,Z182,Z182⟩,(R u21 Z1131 21),Z1958,(R u63 Z3231 63)⟩,⟨⟨Z501,Z4084,Z501,Z501⟩,Z1353,(R Z2166 u122 122),Z3550⟩,⟨Z698,(R u32 Z1554 32),Z2389,Z3755⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3924,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1010 u28 28),Z1831,(R u120 Z2792 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4003,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 Z1193 32),Z2009,Z3327⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,(R Z1390 u123 123),(R Z2222 u123 123),Z3596⟩,⟨Z818,(R u32 Z1608 32),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3780⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3944,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1039 u116 116),(R Z1869 u116 116),(R u120 Z2894 120)⟩,⟨⟨(R u65 Z441 65),Z4027,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1256,(R u120 Z2053 120),Z3427⟩,⟨⟨(R Z560 u79 79),Z4128,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1447,Z2265,Z3652⟩,⟨Z898,Z1723,Z2485,Z3825⟩⟩,⟨⟨⟨Z156,(R Z3965 u79 79),Z156,Z156⟩,Z1076,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨Z477,Z4051,Z477,Z477⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2106 121),Z3495⟩,⟨Z606,(R u62 Z1507 62),(R u101 Z2322 101),Z3707⟩,⟨Z931,Z1757,Z2586,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,Z980,Z1801,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z187,Z3991,Z187,Z187⟩,(R u21 Z1144 21),(R u37 Z1962 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z505,Z4088,Z505,Z505⟩,(R (R Z1363 u28 28) u59 59),Z2170,Z3566⟩,⟨Z718,(R u32 Z1559 32),Z2395,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3929,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1015 u28 28) u52 52),(R (R Z1843 u44 44) u52 52),(R u63 Z2823 63)⟩,⟨⟨Z396,Z4008,Z396,Z396⟩,(R u120 Z1215 120),Z2022,Z3334⟩,⟨⟨Z532,(R Z4111 u60 60),Z532,Z532⟩,Z1422,Z2253,Z3616⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3949,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1052 21),(R u37 Z1879 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u65 Z450 65),Z4034,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1274 121),(R u120 Z2057 120),Z3436⟩,⟨⟨Z567,Z4135,Z567,Z567⟩,(R u85 Z1475 85),Z2269,Z3658⟩,⟨Z904,Z1728,(R u57 Z2490 57),Z3840⟩⟩,⟨⟨⟨Z160,(R Z3970 u79 79),Z160,Z160⟩,(R u21 Z1083 21),(R u37 Z1909 37),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z481,Z4055,Z481,Z481⟩,Z1319,Z2126,Z3509⟩,⟨Z615,(R u32 Z1514 32),Z2366,Z3713⟩,⟨Z941,Z1762,(R (R Z2593 u116 116) u122 122),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,Z985,Z1811,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z261,Z3995,Z261,Z261⟩,(R u85 Z1159 85),(R u101 Z1985 101),Z3317⟩,⟨⟨Z513,Z4092,Z513,Z513⟩,(R Z1367 u59 59),(R (R Z2194 u44 44) u59 59),Z3572⟩,⟨Z722,(R u63 (R u32 Z1563 32) 63),(R u63 Z2401 63),Z3763⟩⟩,⟨⟨⟨Z88,Z3933,Z88,Z88⟩,Z1020,Z1849,(R u120 Z2838 120)⟩,⟨⟨Z404,Z4018,Z404,Z404⟩,(R u120 Z1227 120),(R Z2035 u56 56),Z3341⟩,⟨⟨Z541,Z4117,Z541,Z541⟩,Z1429,Z2257,Z3620⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),Z2471,Z3792⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z463,Z4039,Z463,Z463⟩,Z1288,(R u57 Z2074 57),Z3445⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4142,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1488 85),(R (R Z2299 u46 46) u61 61),Z3665⟩,⟨Z922,Z1735,Z2541,Z3866⟩⟩,⟨⟨⟨Z174,(R Z3974 u79 79),Z174,Z174⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z491,Z4059,Z491,Z491⟩,Z1331,(R (R Z2142 u46 46) u58 58),Z3515⟩,⟨(R Z639 u5 5),(R u62 Z1519 62),(R Z2379 u126 126),Z3719⟩,⟨Z946,Z1773,Z2613,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3900,(R u1 Z9 1),(R u1 Z9 1)⟩,Z962,Z1788,Z2639⟩,⟨⟨Z179,Z3982,Z179,Z179⟩,(R u85 Z1112 85),(R u101 Z1939 101),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z498,Z4081,Z498,Z498⟩,(R Z1340 u122 122),Z2154,Z3525⟩,⟨Z671,(R (R Z1550 u96 96) u126 126),Z2386,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3921,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,Z1819,(R u62 Z2771 62)⟩,⟨⟨Z309,Z4000,Z309,Z309⟩,Z1180,(R u101 Z1997 101),Z3322⟩,⟨⟨Z519,Z4103,Z519,Z519⟩,Z1378,(R Z2219 u123 123),Z3579⟩,⟨(R Z749 u16 16),(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z2429 u127 127),Z3775⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3941,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1036,Z1866,(R u120 Z2888 120)⟩,⟨⟨(R u1 Z421 1),Z4024,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1245 57),Z2048,Z3418⟩,⟨⟨Z554,Z4125,Z554,Z554⟩,Z1440,Z2262,Z3645⟩,⟨Z895,(R u101 (R u65 Z1703 65) 101),Z2482,Z3820⟩⟩,⟨⟨⟨Z150,(R Z3962 u79 79),Z150,Z150⟩,(R u85 Z1069 85),(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨Z473,Z4044,Z473,Z473⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2096 121),Z3467⟩,⟨⟨Z598,(R Z4151 u60 60),Z598,Z598⟩,(R u32 Z1501 32),(R u101 Z2313 101),Z3690⟩,⟨Z927,Z1754,(R (R Z2565 u52 52) u58 58),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,Z1798,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z183,Z3986,Z183,Z183⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z502,Z4085,Z502,Z502⟩,Z1355,(R Z2167 u122 122),Z3557⟩,⟨Z708,(R u32 Z1556 32),(R u63 Z2390 63),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3926,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1011 u28 28) u52 52),(R (R Z1839 u44 44) u52 52),Z2798⟩,⟨⟨Z353,Z4004,Z353,Z353⟩,(R u32 Z1196 32),Z2011,Z3328⟩,⟨⟨Z528,Z4107,Z528,Z528⟩,(R Z1391 u123 123),Z2250,Z3613⟩,⟨Z821,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3782⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3945,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1040 u116 116),(R Z1870 u116 116),(R u120 Z2899 120)⟩,⟨⟨(R u65 Z443 65),Z4028,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1265 121),(R u120 Z2054 120),Z3432⟩,⟨⟨(R Z561 u79 79),(R Z4130 u60 60),(R Z561 u79 79),(R Z561 u79 79)⟩,(R u21 Z1449 21),Z2266,Z3653⟩,⟨Z899,Z1724,Z2486,Z3830⟩⟩,⟨⟨⟨Z157,(R Z3967 u79 79),Z157,Z157⟩,(R u21 Z1077 21),Z1905,(R u121 Z2944 121)⟩,⟨⟨Z478,Z4052,Z478,Z478⟩,Z1315,(R u121 Z2109 121),Z3500⟩,⟨Z612,(R u32 Z1511 32),Z2356,Z3708⟩,⟨Z932,Z1758,(R (R Z2588 u116 116) u122 122),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,Z1808,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z188,Z3992,Z188,Z188⟩,(R u85 Z1156 85),(R u37 Z1969 37),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z506,Z4089,Z506,Z506⟩,(R (R Z1364 u28 28) u59 59),Z2188,Z3568⟩,⟨Z719,(R u63 (R u32 Z1560 32) 63),(R u63 Z2398 63),Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3930,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1016,(R (R Z1844 u44 44) u52 52),(R u63 Z2824 63)⟩,⟨⟨Z401,(R Z4011 u60 60),Z401,Z401⟩,(R u120 Z1218 120),Z2026,Z3335⟩,⟨⟨Z533,Z4114,Z533,Z533⟩,Z1423,Z2254,Z3617⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3787⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1880 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,(R u121 Z1277 121),Z2064,Z3437⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4136,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u85 Z1481 85),Z2271,Z3660⟩,⟨Z906,Z1729,Z2511,Z3841⟩⟩,⟨⟨⟨Z161,(R Z3971 u79 79),Z161,Z161⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z484,Z4056,Z484,Z484⟩,Z1320,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3510⟩,⟨Z616,(R u62 (R u32 Z1515 32) 62),Z2368,Z3715⟩,⟨Z943,Z1763,Z2594,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3915 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z986,Z1813,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z284,Z3996,Z284,Z284⟩,(R u85 Z1166 85),(R u101 Z1986 101),Z3318⟩,⟨⟨Z515,Z4093,Z515,Z515⟩,Z1369,(R (R Z2195 u44 44) u59 59),Z3574⟩,⟨Z723,(R u63 Z1566 63),(R u63 Z2402 63),Z3764⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3934,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1021,Z1853,(R u120 Z2839 120)⟩,⟨⟨Z405,Z4020,Z405,Z405⟩,(R Z1229 u96 96),Z2042,Z3388⟩,⟨⟨Z542,Z4118,Z542,Z542⟩,Z1430,Z2258,Z3632⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1677 1) 37),Z2472,Z3810⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,(R u85 Z1064 85),(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨⟨Z466,Z4040,Z466,Z466⟩,Z1294,(R u57 Z2076 57),Z3447⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4143,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u85 Z1490 85),(R u101 Z2304 101),Z3666⟩,⟨Z923,Z1749,Z2548,Z3868⟩⟩,⟨⟨⟨Z175,(R Z3975 u79 79),Z175,Z175⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u121 Z3150 121)⟩,⟨⟨Z492,Z4060,Z492,Z492⟩,(R Z1336 u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3517⟩,⟨(R Z640 u5 5),Z1532,(R Z2380 u126 126),Z3721⟩,⟨Z954,Z1774,(R (R Z2615 u52 52) u59 59),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3901,(R u1 Z16 1),(R u1 Z16 1)⟩,Z967,Z1791,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z180,Z3983,Z180,Z180⟩,Z1129,(R u101 Z1941 101),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨Z499,Z4082,Z499,Z499⟩,Z1341,Z2158,Z3545⟩,⟨Z677,(R (R Z1552 u96 96) u126 126),Z2387,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3922,(R u1 Z45 1),(R u1 Z45 1)⟩,Z995,Z1822,(R Z2776 u56 56)⟩,⟨⟨(R Z323 u5 5),Z4001,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1182,(R u101 Z1998 101),Z3323⟩,⟨⟨Z520,Z4104,Z520,Z520⟩,Z1384,(R Z2220 u123 123),Z3591⟩,⟨Z814,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z2432 u79 79) u127 127),Z3776⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3942,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1037 u116 116),(R Z1867 u116 116),(R u120 Z2889 120)⟩,⟨⟨(R u65 Z434 65),Z4025,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1248 57),(R u120 Z2049 120),Z3424⟩,⟨⟨Z558,Z4126,Z558,Z558⟩,(R Z1441 u96 96),Z2263,Z3649⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),Z2483,Z3823⟩⟩,⟨⟨⟨Z151,(R Z3963 u79 79),Z151,Z151⟩,(R u85 Z1073 85),(R u101 Z1898 101),(R u121 Z2941 121)⟩,⟨⟨Z474,Z4045,Z474,Z474⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2100 121),Z3488⟩,⟨⟨Z599,(R Z4156 u60 60),Z599,Z599⟩,(R u32 Z1503 32),(R u101 Z2316 101),Z3694⟩,⟨Z929,Z1755,(R Z2566 u58 58),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3906,(R u65 Z22 65),(R u65 Z22 65)⟩,Z971,Z1799,(R Z2646 u123 123)⟩,⟨⟨Z185,Z3989,Z185,Z185⟩,(R u21 Z1140 21),(R u37 Z1960 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z503,Z4086,Z503,Z503⟩,Z1358,(R Z2168 u122 122),Z3563⟩,⟨Z713,(R u63 (R u32 Z1557 32) 63),(R u63 Z2392 63),Z3757⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3927,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1013 u28 28) u52 52),(R Z1840 u44 44),(R Z2804 u126 126)⟩,⟨⟨Z380,Z4006,Z380,Z380⟩,(R u32 Z1199 32),Z2016,Z3331⟩,⟨⟨Z530,Z4108,Z530,Z530⟩,(R Z1392 u123 123),Z2251,Z3614⟩,⟨(R (R Z828 u79 79) u96 96),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3783⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3947,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1041 u116 116),(R u37 Z1875 37),(R u120 Z2900 120)⟩,⟨⟨(R u65 Z446 65),Z4029,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1268 121),Z2055,Z3433⟩,⟨⟨(R Z563 u79 79),Z4133,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u21 Z1458 21),Z2267,Z3654⟩,⟨Z901,Z1726,Z2487,Z3833⟩⟩,⟨⟨⟨Z158,(R Z3968 u79 79),Z158,Z158⟩,(R u21 Z1078 21),(R u37 Z1906 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z479,Z4053,Z479,Z479⟩,Z1316,Z2112,Z3505⟩,⟨Z613,(R u32 Z1512 32),Z2359,Z3710⟩,⟨Z933,Z1760,(R (R Z2589 u116 116) u122 122),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,Z983,Z1809,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z189,Z3993,Z189,Z189⟩,(R u85 Z1157 85),(R u37 Z1970 37),(R u120 Z3307 120)⟩,⟨⟨Z507,Z4090,Z507,Z507⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2191 u44 44) u59 59),Z3569⟩,⟨Z720,(R u32 Z1561 32),(R u63 Z2399 63),Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3931,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1017,Z1846,(R u63 Z2826 63)⟩,⟨⟨Z402,(R Z4012 u60 60),Z402,Z402⟩,(R u120 Z1221 120),Z2029,Z3337⟩,⟨⟨Z534,Z4115,Z534,Z534⟩,Z1424,Z2255,Z3618⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,Z2464,Z3789⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,(R u121 Z1280 121),(R u57 Z2067 57),Z3439⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4138 u60 60),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u85 Z1482 85),Z2273,Z3661⟩,⟨Z908,Z1732,(R u121 Z2516 121),Z3854⟩⟩,⟨⟨⟨Z172,(R Z3972 u79 79),Z172,Z172⟩,(R u85 Z1103 85),(R u37 Z1912 37),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z488,Z4057,Z488,Z488⟩,Z1325,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3512⟩,⟨Z617,(R u62 (R u32 Z1516 32) 62),Z2370,Z3716⟩,⟨Z944,Z1765,Z2606,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3918,(R u1 Z37 1),(R u1 Z37 1)⟩,Z988,Z1814,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z287,Z3997,Z287,Z287⟩,(R u85 Z1167 85),(R u101 Z1987 101),Z3319⟩,⟨⟨Z516,Z4094,Z516,Z516⟩,Z1372,Z2198,Z3575⟩,⟨Z743,(R u63 Z1571 63),Z2404,Z3769⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3935,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1023,Z1855,Z2851⟩,⟨⟨(R u1 Z408 1),Z4021,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,(R u120 Z2043 120),Z3412⟩,⟨⟨Z546,Z4119,Z546,Z546⟩,Z1434,Z2259,Z3635⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1678 1) 37),Z2474,Z3813⟩⟩,⟨⟨⟨Z146,Z3955,Z146,Z146⟩,(R u85 Z1065 85),(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨⟨Z469,Z4041,Z469,Z469⟩,Z1296,(R u57 Z2080 57),Z3449⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4145 u60 60),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u85 Z1493 85),(R u101 Z2307 101),Z3668⟩,⟨Z924,Z1750,Z2560,Z3873⟩⟩,⟨⟨⟨Z176,(R Z3976 u79 79),Z176,Z176⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z495,(R Z4062 u60 60),Z495,Z495⟩,(R Z1337 u122 122),Z2145,Z3519⟩,⟨Z650,Z1543,Z2382,Z3722⟩,⟨Z956,Z1775,(R (R Z2616 u52 52) u59 59),(R Z3897 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
