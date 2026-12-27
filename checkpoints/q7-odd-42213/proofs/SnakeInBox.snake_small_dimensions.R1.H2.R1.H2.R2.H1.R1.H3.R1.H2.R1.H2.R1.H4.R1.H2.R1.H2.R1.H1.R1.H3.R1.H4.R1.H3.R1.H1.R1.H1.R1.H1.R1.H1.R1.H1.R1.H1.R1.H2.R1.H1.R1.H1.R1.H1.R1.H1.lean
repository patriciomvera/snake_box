import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2745293 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 127005875298439) (lf 5436448837) (lf 14093884496544365527102)) (node (lf 110512261111941) (lf 1450033) (lf 14430134419) (lf 3375413)) (node (lf 117108525703317) (lf 101717040857256) (lf 69825498701903) (lf 3490145)) (node (lf 1286173) (lf 55531042021381) (lf 15906676909) (lf 1286173))) (node (node (lf 11074117765) (lf 828759099802173604) (lf 5436465223) (lf 3326211)) (node (lf 113811198713999) (lf 1466419) (lf 1540282755446358086) (lf 3350935)) (node (lf 5838675991) (lf 9224227824150620029082) (lf 1144037465621479630) (lf 3309933)) (node (lf 1288081172219478030) (lf 1630279) (lf 17114718415) (lf 1288081172219478030))) (node (node (lf 11208302727) (lf 7315267629) (lf 53331750412361) (lf 3408153)) (node (lf 10403094675) (lf 1387137825643986964) (lf 123709622493385) (lf 3457353)) (node (lf 118209782145171) (lf 12684992669) (lf 1859683) (lf 3416479)) (node (lf 55528894341157) (lf 127008023109831) (lf 1007667) (lf 55528894341157))) (node (node (lf 22541666230281) (lf 4228259887) (lf 14027432081) (lf 3227943)) (node (lf 29138736029701) (lf 1396146124410372118) (lf 53332555817045) (lf 3539285)) (node (lf 7969714099905612644488) (lf 140200551866551) (lf 61029808136231) (lf 1490998)) (node (lf 56628540153895) (lf 114912455614661) (lf 1702429936633724986) (lf 56628540153895)))) (node (node (node (lf 9798992004) (lf 26940786663461) (lf 7315497029) (lf 140204511707358)) (node (lf 42333143965709) (lf 3288703017) (lf 51132995510293) (lf 3506485)) (node (lf 99516339626117) (lf 4228358203) (lf 6376087639) (lf 3391845)) (node (lf 33537050976269) (lf 125907840344261) (lf 15906676941) (lf 33537050976269))) (node (node (lf 13221798021) (lf 828759099802157192) (lf 6375989319) (lf 3482023)) (node (lf 44533509398537) (lf 3959873587) (lf 12617996332616565440534) (lf 3473729)) (node (lf 3691175955) (lf 33539064504349) (lf 1585320401457348688) (lf 3285391)) (node (lf 88521223381137) (lf 47833655336967) (lf 140203773452463) (lf 88521223381137))) (node (node (lf 13355901063) (lf 7315234829) (lf 53331750363153) (lf 3522841)) (node (lf 14161240211) (lf 103916265447589) (lf 1008925627905638600) (lf 3195211)) (node (lf 1253401) (lf 516155) (lf 1876069) (lf 3441023)) (node (lf 99517145063557) (lf 963883583378350214) (lf 1666398938913718322) (lf 99517145063557))) (node (node (lf 79790579942186610048679940) (lf 7449468967) (lf 15101206673) (lf 3424553)) (node (lf 46731190509573) (lf 101717107859607) (lf 53332555767837) (lf 3473751)) (node (lf 7969822190145161560200) (lf 175926021685296) (lf 1612349146650951718) (lf 123159530176596)) (node (lf 56628003266567) (lf 7969930299079227113608) (lf 17114816731) (lf 56628003266567)))) (node (node (node (lf 2483101701) (lf 1333091880732508168) (lf 14027432133) (lf 1148555359906676926)) (node (lf 112710479126669) (lf 11215841098488869093392) (lf 12544200348022960848916) (lf 3424567)) (node (lf 6641530511650192507012) (lf 12819341499) (lf 123710025195735) (lf 3359079)) (node (lf 88521223397525) (lf 125907571875973) (lf 69826438291535) (lf 88521223397525))) (node (node (lf 2617319431) (lf 163831125229612) (lf 7449731087) (lf 3178761)) (node (lf 7674638256168252850316) (lf 12148170899) (lf 999917878962077846) (lf 3178821)) (node (lf 5838659591) (lf 33538661785629) (lf 193520556818512) (lf 3359091)) (node (lf 88521156264080) (lf 12027736546106405347334) (lf 15973843152) (lf 88521156264080))) (node (node (lf 13745036271623) (lf 12684992677) (lf 14027448521) (lf 3375389)) (node (lf 29138736029715) (lf 846777897163571364) (lf 6376104027) (lf 3342667)) (node (lf 1261021641035644936) (lf 8523341879) (lf 1603340847750348836) (lf 1179664)) (node (lf 125906229436549) (lf 44535120453701) (lf 1859795) (lf 125906229436549))) (node (node (lf 110510650499207) (lf 11879702695) (lf 5704933395) (lf 3195179)) (node (lf 86321931657363) (lf 855785096552530070) (lf 12839352759550854397980) (lf 3178845)) (node (lf 6107144219) (lf 21475344432) (lf 127008761233574) (lf 1835104)) (node (lf 10847144912193109417990) (lf 972891882211803272) (lf 16779149500) (lf 10847144912193109417990)))) (node (node (node (lf 4630814725) (lf 101716705222823) (lf 13758931085) (lf 3227907)) (node (lf 3154255887) (lf 11879686313) (lf 972894631594852500) (lf 3391803)) (node (lf 30238247673875) (lf 12819325083) (lf 140202833862863) (lf 3506535)) (node (lf 720662262378037388) (lf 125908377182341) (lf 1648386740299874350) (lf 720662262378037388))) (node (node (lf 2617434119) (lf 12483674284) (lf 16040714439) (lf 3293455)) (node (lf 1812111379) (lf 33538661720085) (lf 119311441764505) (lf 3342663)) (node (lf 118207768879251) (lf 12685107357) (lf 123709958062240) (lf 3449251)) (node (lf 29140078370853) (lf 113812943986823) (lf 15973613744) (lf 29140078370853))) (node (node (lf 13745036271621) (lf 15906218125) (lf 14027432137) (lf 3440927)) (node (lf 46732801122323) (lf 846777897163456660) (lf 14967070931) (lf 3391829)) (node (lf 119307817394327) (lf 69823216705591) (lf 125909249589412) (lf 100066027552796)) (node (lf 1368103) (lf 1477224663142154308) (lf 2056315) (lf 1368103))) (node (node (lf 84122371432581) (lf 16040452263) (lf 14430150867) (lf 3326251)) (node (lf 117108525670547) (lf 101717107974313) (lf 6510338139) (lf 3318163)) (node (lf 120409073885339) (lf 55531042054213) (lf 200118431940652) (lf 120409073885339)) (node (lf 100616656707719) (lf 1695949) (lf 2089087) (lf 100616656707719))))) (node (node (node (node (lf 1106053) (lf 819750800968704134) (lf 6241787981) (lf 1720444884026638398)) (node (lf 92919001391241) (lf 3288719401) (lf 14698569875) (lf 3391797)) (node (lf 99516071190661) (lf 101717040857240) (lf 6510338127) (lf 3514795)) (node (lf 33537051025429) (lf 11953868503918762827780) (lf 1941709) (lf 33537051025429))) (node (node (lf 13221601413) (lf 792726454291169416) (lf 6376005711) (lf 3350935)) (node (lf 113261375774854) (lf 3691421747) (lf 1540282755446358038) (lf 3375425)) (node (lf 30238247673863) (lf 1548349) (lf 1144036915530088654) (lf 3342701)) (node (lf 1288081174635429910) (lf 47834058006599) (lf 17114718383) (lf 1288081174635429910))) (node (node (lf 13355786375) (lf 4094009381) (lf 53331750412305) (lf 3424537)) (node (lf 14161191059) (lf 11363464594523139899412) (lf 123709622493337) (lf 3490121)) (node (lf 118209782145159) (lf 851282596235411612) (lf 6913040483) (lf 3359103)) (node (lf 55528894275589) (lf 118211393151111) (lf 811091) (lf 55528894275589))) (node (node (lf 40133852274697) (lf 3288719375) (lf 15101206729) (lf 3309863)) (node (lf 46730922074117) (lf 1396149973036613654) (lf 53332555816989) (lf 3359063)) (node (lf 7969822190145161576596) (lf 140200551833775) (lf 1612349146651181126) (lf 116561655005256)) (node (lf 56627600613383) (lf 119311039013061) (lf 2089211) (lf 56627600613383)))) (node (node (node (lf 1089541) (lf 10920688686960707141640) (lf 7315628109) (lf 140204511707326)) (node (lf 9887797121270329483268) (lf 26941055115281) (lf 1531274456545771588) (lf 3522869)) (node (lf 117108525670533) (lf 4094124083) (lf 69825364418639) (lf 3457381)) (node (lf 51131384569877) (lf 112713432342661) (lf 15906676909) (lf 51131384569877))) (node (node (lf 1105927) (lf 385069) (lf 7449731143) (lf 3514795)) (node (lf 6493974569610265067656) (lf 3691405331) (lf 999917878962176198) (lf 3506497)) (node (lf 5838659603) (lf 4094074925) (lf 1585320401457348688) (lf 3309935)) (node (lf 123705863938201) (lf 56629748359175) (lf 1144045712428351662) (lf 123705863938201))) (node (node (lf 13356032135) (lf 11879686309) (lf 12396576851988690042896) (lf 3244315)) (node (lf 7748434236364146507923) (lf 103916265447573) (lf 1008925627905638552) (lf 3244363)) (node (lf 1261021641035644936) (lf 8523341883) (lf 1603340847750594628) (lf 3473791)) (node (lf 125906229469349) (lf 1035941177416278150) (lf 2056419) (lf 125906229469349))) (node (node (lf 79791760533807327459983364) (lf 4228243471) (lf 1728595) (lf 3457321)) (node (lf 46732801187861) (lf 105015642841239) (lf 53332555702301) (lf 3490135)) (node (lf 1269787) (lf 175926021685296) (lf 131407143297191) (lf 1736788)) (node (lf 56628540137479) (lf 936859236700815496) (lf 17114816699) (lf 56628540137479)))) (node (node (node (lf 4630585349) (lf 1333091880732491784) (lf 15906513101) (lf 3162371)) (node (lf 112710479093893) (lf 11879702697) (lf 1531274456545656852) (lf 3473719)) (node (lf 7822122132367603810436) (lf 12685107379) (lf 140202833862875) (lf 3408231)) (node (lf 103914654638235) (lf 125908377247941) (lf 69826438291503) (lf 103914654638235))) (node (node (lf 4764803079) (lf 1433773) (lf 14027448519) (lf 3244301)) (node (lf 7674638256168252850312) (lf 12550856883) (lf 999917328870719638) (lf 3227973)) (node (lf 5838921751) (lf 11658617006051033448476) (lf 193520556802128) (lf 3391859)) (node (lf 123156108116120) (lf 12027736550504854511622) (lf 15973843120) (lf 123156108116120))) (node (node (lf 22541666164743) (lf 11611185293) (lf 15101206735) (lf 3440925)) (node (lf 46730922074131) (lf 846777897163571348) (lf 6241869851) (lf 3391821)) (node (lf 153933305790472) (lf 516143) (lf 130307497435301) (lf 85772107743256)) (node (lf 810742502202318980) (lf 40136939708425) (lf 1859763) (lf 810742502202318980))) (node (node (lf 92919001325703) (lf 12819243183) (lf 6107619411) (lf 3244331)) (node (lf 99516071190675) (lf 828762948696850582) (lf 1826911) (lf 3277149)) (node (lf 10404369013426366930962) (lf 21475328048) (lf 130857387475110) (lf 1867876)) (node (lf 100617059377319) (lf 647245) (lf 2048188) (lf 100617059377319)))) (node (node (node (lf 9463472261) (lf 101716705222821) (lf 15906480269) (lf 3252619)) (node (lf 5301739535) (lf 11879686289) (lf 117112082825364) (lf 3178813)) (node (lf 47830433718291) (lf 16845889723) (lf 140202699612375) (lf 3539303)) (node (lf 846764701413228692) (lf 954875284611965060) (lf 17114718439) (lf 846764701413228692))) (node (node (lf 4764917767) (lf 1417261) (lf 16040845519) (lf 3326223)) (node (lf 1812127763) (lf 11363464594523139899412) (lf 123709622509769) (lf 3375433)) (node (lf 100615582834823) (lf 103915996946589) (lf 123709957996704) (lf 3187075)) (node (lf 55528357437477) (lf 127008023060679) (lf 15839396016) (lf 55528357437477))) (node (node (lf 22541666164741) (lf 8707709976289488437388) (lf 114912724066449) (lf 3490079)) (node (lf 15944596496389) (lf 1499191) (lf 14967070875) (lf 3424597)) (node (lf 119309428072601) (lf 69823216672815) (lf 1062975421309026468) (lf 1277980)) (node (lf 30239724216359) (lf 1477220814650114056) (lf 8523833435) (lf 30239724216359))) (node (node (lf 110510650499205) (lf 12819226767) (lf 14698586323) (lf 3178801)) (node (lf 117110136283283) (lf 101717107974297) (lf 53332690001999) (lf 3375457)) (node (lf 102265051635858) (lf 46734143692805) (lf 200118431744044) (lf 102265051635858)) (node (lf 127005875314855) (lf 1794253) (lf 1720444884832075870) (lf 127005875314855))))) (node (node (node (node (lf 1204357) (lf 1035927981531652230) (lf 7315529805) (lf 14093884496544365527102)) (node (lf 110511187435657) (lf 26941189333009) (lf 981902380739747986) (lf 3424565)) (node (lf 117108257235077) (lf 101717040758936) (lf 8523620447) (lf 3539297)) (node (lf 51129237069845) (lf 11953940561512800755716) (lf 1941677) (lf 51129237069845))) (node (node (lf 11074183301) (lf 828755251310133384) (lf 7449747535) (lf 3416479)) (node (lf 1187857) (lf 3959857203) (lf 1540278906820018198) (lf 3408193)) (node (lf 47830433718279) (lf 4094124085) (lf 1843297) (lf 3211631)) (node (lf 1288081174635429902) (lf 56630151028807) (lf 16040714415) (lf 1288081174635429902))) (node (node (lf 10134610055) (lf 7315234853) (lf 53331750395977) (lf 3473689)) (node (lf 10403111059) (lf 1387141674136010772) (lf 119311307448473) (lf 3539273)) (node (lf 819738705199775878) (lf 1564735) (lf 15504023779) (lf 3383707)) (node (lf 99517413531813) (lf 127007486173319) (lf 811059) (lf 99517413531813))) (node (node (lf 40134926016521) (lf 7449485359) (lf 123709085524113) (lf 3375401)) (node (lf 46732801155093) (lf 11437260579116744491030) (lf 51133398294557) (lf 3408215)) (node (lf 7969822186296669536392) (lf 105015844192430) (lf 1612349146651181094) (lf 123158724870216)) (node (lf 30239724199943) (lf 119310502109321) (lf 2056411) (lf 30239724199943)))) (node (node (node (lf 872488965) (lf 1333091880732508196) (lf 7315496973) (lf 140204511576254)) (node (lf 86321394720901) (lf 3288702993) (lf 1531274456545771540) (lf 3359031)) (node (lf 117110136348821) (lf 4094124059) (lf 6376054863) (lf 3506533)) (node (lf 10478164998020038606868) (lf 125908377215173) (lf 15906480301) (lf 10478164998020038606868))) (node (node (lf 1006706695) (lf 483373) (lf 5302181903) (lf 3547567)) (node (lf 7674566190327676371080) (lf 12282405043) (lf 999917878962176150) (lf 3522881)) (node (lf 47832446984211) (lf 4094074909) (lf 193520556818524) (lf 3342703)) (node (lf 123705863938193) (lf 56630687948871) (lf 16040960209) (lf 123705863938193))) (node (node (lf 7305658333200028598407) (lf 12685025453) (lf 12396644407632502292496) (lf 3277083)) (node (lf 1220629) (lf 101716973625493) (lf 1008925627905540248) (lf 3260747)) (node (lf 1261021641035644936) (lf 4228309039) (lf 1603340847750594596) (lf 3506559)) (node (lf 125905424130181) (lf 1035945575865442438) (lf 2056403) (lf 125905424130181))) (node (node (lf 79791760605864921497911300) (lf 7449600047) (lf 5839167571) (lf 3522857)) (node (lf 46732801122309) (lf 105015642742935) (lf 51132995575837) (lf 3539287)) (node (lf 1946378259) (lf 21475344444) (lf 130857387704518) (lf 1753174)) (node (lf 10846928735012546469894) (lf 972888033719779464) (lf 16846119099) (lf 10846928735012546469894)))) (node (node (node (lf 2483200005) (lf 101716168335525) (lf 14027432077) (lf 3187075)) (node (lf 918828892453707908) (lf 11879702673) (lf 118761551708356) (lf 3506487)) (node (lf 1237015) (lf 12685107355) (lf 123710025162959) (lf 3424615)) (node (lf 103914654638229) (lf 117111747289221) (lf 69826438094895) (lf 103914654638229))) (node (node (lf 1543626759) (lf 1532077) (lf 14966989007) (lf 3211535)) (node (lf 7674638256168252833928) (lf 12282388627) (lf 123709622509781) (lf 3260741)) (node (lf 47832446984199) (lf 103916399665309) (lf 123710025113761) (lf 3539315)) (node (lf 123156108116112) (lf 118211393167559) (lf 130857723101360) (lf 123156108116112))) (node (node (lf 40133852209159) (lf 15906218149) (lf 14027448465) (lf 3522845)) (node (lf 29139004465171) (lf 828761849185206420) (lf 6376087635) (lf 3178833)) (node (lf 153933305774088) (lf 8523341871) (lf 129757741859012) (lf 116558433779736)) (node (lf 1026915284316102788) (lf 44535120453641) (lf 1728691) (lf 1026915284316102788))) (node (node (lf 110511187370119) (lf 16040468655) (lf 5839151123) (lf 3260715)) (node (lf 117108257235091) (lf 855785096552431766) (lf 53332690034775) (lf 3293533)) (node (lf 102814874558611) (lf 1613893) (lf 1071983720075411622) (lf 1884262)) (node (lf 96218610196615) (lf 745551) (lf 16779149500) (lf 96218610196615)))) (node (node (node (lf 11074084997) (lf 97318121808009) (lf 1062963875027648652) (lf 3260675)) (node (lf 9961593105863934074886) (lf 11879653521) (lf 118761551593620) (lf 3277117)) (node (lf 1677910023) (lf 12550824091) (lf 140202699579599) (lf 3178861)) (node (lf 846763051944411276) (lf 1026932878649892996) (lf 16040911055) (lf 846763051944411276))) (node (node (lf 4765048839) (lf 3288703013) (lf 16040714383) (lf 3277077)) (node (lf 5570224147) (lf 1387141674136125476) (lf 123709622509721) (lf 3408201)) (node (lf 118207768879239) (lf 12685058221) (lf 1013431976446263456) (lf 3219847)) (node (lf 55528894308389) (lf 118210990497927) (lf 1007715) (lf 55528894308389))) (node (node (lf 40133852209157) (lf 1433647) (lf 15101206733) (lf 3522847)) (node (lf 29139004497941) (lf 1396149973036711974) (lf 14698569883) (lf 3473749)) (node (lf 119309428007049) (lf 8523341879) (lf 129757741613220) (lf 1376296)) (node (lf 56628003282983) (lf 1477224663142154248) (lf 8523833403) (lf 56628003282983))) (node (node (lf 92919001325701) (lf 16040583343) (lf 14295916691) (lf 3211569)) (node (lf 86321931657349) (lf 101717107875993) (lf 69825498701911) (lf 3408225)) (node (lf 119859250954395) (lf 55530236715013) (lf 1941733) (lf 119859250954395)) (node (lf 127004935774343) (lf 14631420108) (lf 1720444884832075838) (lf 127004935774343))))) (node (node (node (node (lf 1204359) (lf 1384489) (lf 6241755205) (lf 140203773386943)) (node (lf 110512261243017) (lf 3288719377) (lf 1744981) (lf 3473717)) (node (lf 117110136316053) (lf 101716906541208) (lf 69825364451415) (lf 3375461)) (node (lf 51131384569883) (lf 117111747322053) (lf 15906480301) (lf 51131384569883))) (node (node (lf 13221666949) (lf 828759099802173576) (lf 5436465167) (lf 3449251)) (node (lf 26939175854089) (lf 3557187603) (lf 1540282755446259734) (lf 3440961)) (node (lf 47832447000599) (lf 4094124061) (lf 53332690051153) (lf 3244399)) (node (lf 1288081174635397134) (lf 56630687899719) (lf 140203773452495) (lf 1288081174635397134))) (node (node (lf 11208417415) (lf 7315365933) (lf 53331750395921) (lf 3490073)) (node (lf 14161207443) (lf 103915996995749) (lf 123709622395033) (lf 3162443)) (node (lf 963853893275631750) (lf 4228341815) (lf 15436906723) (lf 3408255)) (node (lf 125905692598437) (lf 127008023044231) (lf 679987) (lf 125905692598437))) (node (node (lf 40134926082057) (lf 4228243495) (lf 14027399313) (lf 3408169)) (node (lf 29139004465157) (lf 105015777091751) (lf 53332555767885) (lf 3424599)) (node (lf 7969822190145161576584) (lf 139650796044462) (lf 1612345298024710182) (lf 1638472)) (node (lf 56628540203047) (lf 972891882211819716) (lf 2056379) (lf 56628540203047)))) (node (node (node (lf 1409359877) (lf 1333088032240467976) (lf 100344827939109294114897932) (lf 140203706269886)) (node (lf 95118293082253) (lf 3288670225) (lf 1531270608053633044) (lf 3408183)) (node (lf 117110136283269) (lf 94905178124558541550665754) (lf 8523604055) (lf 3539301)) (node (lf 10478164998020038557708) (lf 117111478853765) (lf 1957999) (lf 10478164998020038557708))) (node (node (lf 1543577607) (lf 483375) (lf 7449862223) (lf 3383707)) (node (lf 7674638247921714299016) (lf 12550840499) (lf 972895731106496662) (lf 3547567)) (node (lf 3691175943) (lf 4094009373) (lf 1585320401457348688) (lf 3482023)) (node (lf 123705863905425) (lf 56630687883271) (lf 16040730801) (lf 123705863905425))) (node (node (lf 1122313) (lf 15906250925) (lf 123709085573321) (lf 3326235)) (node (lf 15944596496403) (lf 103915996881045) (lf 1794139) (lf 3293515)) (node (lf 153933305790484) (lf 516151) (lf 1603336999258325028) (lf 3539327)) (node (lf 125906229502117) (lf 1646665) (lf 2056371) (lf 125906229502117))) (node (node (lf 84122371432583) (lf 7449468943) (lf 6107603027) (lf 3162411)) (node (lf 83418980840616371454885892) (lf 855785096552530086) (lf 12839366271999406604316) (lf 3359067)) (node (lf 3959660571) (lf 175926021685296) (lf 130857387704486) (lf 139652339056726)) (node (lf 10847144907794660253702) (lf 972891882211819656) (lf 2048236) (lf 10847144907794660253702)))) (node (node (node (lf 4630683653) (lf 92919941079177) (lf 15906480325) (lf 3195139)) (node (lf 1140973575) (lf 97318390276241) (lf 118761551708308) (lf 3522871)) (node (lf 1677910035) (lf 16845873339) (lf 140202833862871) (lf 3457383)) (node (lf 103914654638221) (lf 125907840311429) (lf 1648378493358686254) (lf 103914654638221))) (node (node (lf 4764852231) (lf 1532079) (lf 14966972615) (lf 3244303)) (node (lf 1543675923) (lf 1482805) (lf 119311441764553) (lf 3342661)) (node (lf 100615582834835) (lf 12685107381) (lf 123709958062288) (lf 3252619)) (node (lf 1351717) (lf 127007486189767) (lf 130857723101360) (lf 1351717))) (node (node (lf 40134925950983) (lf 15906349229) (lf 123709085556937) (lf 3359007)) (node (lf 46731190509587) (lf 846776247694688404) (lf 104576584825608357357961242) (lf 3375445)) (node (lf 88520954929289) (lf 1040447) (lf 129757741858980) (lf 1245208)) (node (lf 1026919682631049348) (lf 44535120437257) (lf 137454121795762) (lf 1026919682631049348))) (node (node (lf 110512261111943) (lf 12819226791) (lf 6107586579) (lf 3309867)) (node (lf 99516339626131) (lf 855784546461073558) (lf 69825498701915) (lf 3342685)) (node (lf 120407060603027) (lf 46734412161093) (lf 1941613) (lf 2080894)) (node (lf 127005338443943) (lf 181425459019852) (lf 1933500) (lf 127005338443943)))) (node (node (node (lf 13221568645) (lf 6789194545579406164104) (lf 1695823) (lf 3293443)) (node (lf 96216999387271) (lf 797232803100295312) (lf 1761367) (lf 3309885)) (node (lf 3691192343) (lf 16845856923) (lf 1008928926708973774) (lf 3244397)) (node (lf 846764701413179532) (lf 1026937276964839556) (lf 16040911023) (lf 846764701413179532))) (node (node (lf 10134560903) (lf 4094042157) (lf 1712209) (lf 3375385)) (node (lf 10134659219) (lf 1387141674136125460) (lf 119311441666201) (lf 3424585)) (node (lf 118209782161559) (lf 12685058205) (lf 123709555343520) (lf 3277179)) (node (lf 55528088969221) (lf 127007083520135) (lf 1007699) (lf 55528088969221))) (node (node (lf 40134925950981) (lf 3288719399) (lf 123709085556881) (lf 3211559)) (node (lf 46731190542357) (lf 1396149973036711958) (lf 1126021967331868826) (lf 3490133)) (node (lf 6789122479188201341064) (lf 8523341871) (lf 1892455) (lf 1474612)) (node (lf 30239321546759) (lf 1477224663142137864) (lf 8255135803) (lf 30239321546759))) (node (node (lf 110511187370117) (lf 16040452239) (lf 14698602707) (lf 3326257)) (node (lf 99516339658901) (lf 101716973658265) (lf 6510338135) (lf 3440993)) (node (lf 119859250946194) (lf 55531042086981) (lf 15906676941) (lf 119859250946194)) (node (lf 127005875364007) (lf 1679437) (lf 1720444884831944766) (lf 127005875364007))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12823bcc34f06d9 0x13ec250477b874e 0xc8c2fa477d875a 0x190c39c86fe8eff) (w 0xbc23c1c52d0f03 0x11b42514785855a 0x1e262df85fe8f0f 0x129a384c7410e11)) (q (w 0x1e2e31f862f0dc6 0x1e3e27f878d82a6 0xafa3c8c4ff094d 0x1474255479381ca) (w 0x1e5e3a286e28f2b 0x171417046bb8d76 0x18ac38b86950ace 0x129c37486eb0c52))) (q (q (w 0x1a32314c3a703c2 0x1e6e31f87998e8a 0x1e76151814f05be 0x174c2b7479f81ca) (w 0x1e8e093814e8f43 0xe723d2c5cd0c11 0x125424b857d004e 0x1e9e23d85e50bde)) (q (w 0x3060c880c102f5 0x6640cf831502fd 0x6663cb863e8323 0x170416f47a98946) (w 0x1d2434a87ab8bfe 0x1b9c37586270c56 0x1ebe2e384a28f5b 0x17bc3d8c5cd092d)))) (q (q (q (w 0x4cc15182de8f67 0x1ede2f185ee8f6b 0x12923dcc7450e85 0x128a3ddc46d0266) (w 0x11b4099850f0f5a 0x14541da84b08f7b 0x43c1c784988f7f 0xcb406e82be8f83)) (q (w 0x4843c847c38b8e 0x1f162a185628f23 0x1f1e3b384c50ed5 0x131c3b347c98eae) (w 0x1f363ab87cb8ee2 0x1b5a3e7c107092d 0x1f4e37187d18e8a 0x63c34287390ca5))) (q (q (w 0x1d0435242bb8576 0x1f5e2be87b68fab 0x14da3ecc73d0d91 0x178c2f947db88c6) (w 0x1f7e3a286fa8fbb 0x1f8e29887e18e86 0x1f9625087d3091d 0x1cc631787310b91)) (q (w 0x1da23f3c2ff0eb9 0x1d8a3b2c765098a 0x1d8e3b284c70986 0x1ba2342c7390d09) (w 0x1a023b2c7170e5e 0x1d0436c47698f32 0x1b8a3f5c6fd0fd3 0xeec2b847df8fbe))))) (q (q (q (q (w 0x1c0638187008fdb 0x1fc629887ef8d56 0x1f5434147f386de 0x12ba3fac3690fab) (w 0x1ce436d47f78776 0x194e0c784910ca6 0x125236dc5bf0bf5 0x1f9c3af47f9870e)) (q (w 0x1fee2f185f08fcf 0x17fa3fec3bd0961 0x1d1435147ff86a2 0x200e23183ee9003) (w 0xb12402c7990d45 0x1a161b486a70d0a 0xb72403c3870939 0x118c29f468d8d1a))) (q (q (w 0x1d7c083876a9013 0x20362be85f69017 0x1b3a407c5cf0be1 0x8c41fb86770df2) (w 0x204e15882d29023 0xef4004481581f6 0x206619185f2902f 0x19e611886230cf1)) (q (w 0x125a248c7890921 0x1e24250481b88f2 0x207e0fc82f4903b 0x17ca410c5c50a9d) (w 0x10441f74823867e 0x92c11c482587da 0x20a63a08682904f 0x17da415c2fd0ec1)))) (q (q (q (w 0x1c0c344482d8b06 0x20c6160882f8dbe 0x20d61518833891e 0x20de3b384bf0ed9) (w 0x123c385872f0db9 0x1fac29948398a9e 0xe1c07c849c9077 0x20fe19f82d2907b)) (q (w 0xd8411c4841821a 0x211640087429087 0x1b7a41dc83b0925 0x15dc2fb46df8e06) (w 0x212628887fc908f 0x17fa388c7450e21 0x15f42d8484b8bb6 0x213e2ea82f2909b))) (q (q (w 0x123a428c5e509bd 0x19dc11848538b8e 0x120c0bb84de8cef 0x215e3c484a290ab) (w 0xdb241fc2ad107d 0x2140b04859900a 0x21761a882dc90b7 0xb7242fc6a306d9)) (q (w 0x5a2430c35110b2 0x1ce4353486381fa 0x17b42eb48658cd2 0x21a622c83f090cf) (w 0x171c15f486b870e 0xfdc3ec872490db 0x20723ecc3550b2e 0x189c31587490dd6)))))) (q (q (q (q (q (w 0x13f416e86910d2a 0x1ce4373462786a2 0x128440ec7490c57 0x189c2e085c70ffe) (w 0xd5c1b8462789fa 0x1afe39c86be90df 0x21ce1ee88718dfe 0x178c30448758a62)) (q (w 0x1d2439c869090ef 0x21e62ff82dd0d23 0x19cc43dc7370c31 0xcf411c487d8002) (w 0x19a639c866890ff 0x1b2a43fc33710fd 0x21ee1fb800110f6 0xb52440c7370d95))) (q (q (w 0x13f42504883855a 0x1b643a086bc910b 0x1a36317868c910f 0xb72444c35106e1) (w 0xd0411c488b8546 0x6f42a7488d8672 0x22463f085fe911f 0x224e1ab85050a62)) (q (w 0x32a310c6230c41 0x170c2a546238562 0x225e15985d6912b 0x1a5444cc7030dd5) (w 0x227637d852c9137 0x832409c0f71025 0xacc11c489f837a 0x228e084883e9143)))) (q (q (q (w 0x18be371862f1139 0xd44445489d8942 0x229e2e1848e914b 0x1232454c5e50bad) (w 0xdb2455c4e901d6 0x22be29688ad8fde 0xdb2458c7eb0a59 0x129a3eac2bf0faa)) (q (w 0x17ac11c48b39136 0x22d644d82e08bd7 0x1b0a3c7c1210f1d 0x18b432446c38e06) (w 0x22de1bc848a8c93 0x186630d86190001 0x55230dc78302a9 0x18bc442478380ce))) (q (q (w 0x11fc43348b989fa 0x22ee15682d090cf 0x1a5a336c62d0cd9 0x7dc11c46978c5a) (w 0x18b6316868a917b 0x14ca345c87d0461 0x19cc118487d90e2 0x1b2e36583f68ce7)) (q (w 0xcd619d83350471 0xcfc41185cf05ad 0x23060278154917f 0x155a41dc4e91075) (w 0x1d0432048c38afa 0x1c2435e48c58d06 0x1b6442982c0918f 0xb4a341c6250d06))))) (q (q (q (q (w 0x39416048c984a2 0x47c1ae879e9197 0x233e2e785f2919b 0x96a360c72f0d81) (w 0x221c24748d1811e 0x236046819e910f 0x189631286d90925 0x155a36cc6a706e1)) (q (w 0x47c17148d38b16 0x235e2e085fe91ab 0x1e6e171879b02a5 0x122a46cc7e90c81) (w 0x184c00048db89ce 0x18fc0a946138c2a 0x19ae397866a8c2b 0x129246ec4e90a59))) (q (q (w 0x45425348b5916a 0x238631688ca91bf 0x238e24688d9029d 0x190a472c12302a5) (w 0x239e35386438e72 0xb8a474c371029e 0x6dc10548eb869e 0x23be2f1860a91db)) (q (w 0x22c627488b11155 0xb02478c46d1109 0x552479c155118a 0x200437148f580ba) (w 0x23de1cc85589003 0x55247cc5c70949 0x6f410748fb81c2 0x23fe352836c91fb)))) (q (q (q (w 0x240625387df0a61 0x175a481c3990939 0x129a482c47d056a 0x17fa317c4ff0c5e) (w 0xc742eb490786ae 0x21c0b4431d863e 0x24261478372863f 0xb96172889b0949)) (q (w 0x242e1b8880505c5 0x1c1a486c66d0419 0x143c483490f8e8a 0xb042e2854c920f) (w 0x16e420985b29223 0xd4408f879a9227 0x158c2de8604922b 0x245e05f81128c0b))) (q (q (w 0x17c42e7824b05a1 0x11941f4424f849e 0x8cc11a83669233 0x1400181469237) (w 0x247e2d48238923b 0x248623f85110955 0x248e0a08481095d 0x1232492c1410011)) (q (w 0xb42493c7870fa6 0x8d611a82af03aa 0x24a6024804b05e5 0x24ae2c885931021) (w 0xf6a496c5c30acd 0x15142b7492f8d76 0x5a400e82d49263 0x1c642b349338206))))))) (q (q (q (q (q (q (w 0xb9437585c50e06 0x115c29f42e5894a 0x1c660b884d68dd7 0x17c249ac7030e19) (w 0x1d1432849378aee 0x5c438c818d0dde 0x1f443a1417188e6 0x19463978716831b)) (q (w 0x1c5e22985150a79 0x218a38cc5110a71 0x264345474380fe 0x69c0b7816d012e) (w 0xe842ba40978346 0xbca431c58f0fa3 0x1c2a49cc1d9022a 0x3fc16c470b8e5e))) (q (q (w 0x24ee0ff82ee8e5f 0x1e1a49ec37507d1 0x15f42f8493f903a 0x153c48786e29283) (w 0x150c1d38379094a 0x209e1398826921f 0xb524a1c5d305a1 0x118c2dc49458ba6)) (q (w 0x106e20d8094928f 0x1dd2310c6210001 0x1444258494983c2 0x25361d382e49297) (w 0x210a4a7c31106cd 0x74416a484386c6 0x122c0c281a292a3 0x1ce436b8659091e)))) (q (q (q (w 0x128c37186e70e8a 0xbba32cc46d06f2 0xd8c30586e384f2 0x9dc17946e78bc6) (w 0x180a4a9c2ad0f0a 0x254c11c4955908a 0x150c2b249578bce 0x1e144a9894e92b3)) (q (w 0x232646482d492b7 0x1d9a443c88707b5 0x1abc356493d927a 0x257642187848d5b) (w 0x257e1d385430acd 0x143c483881d0945 0xab44ad82d292c3 0xab4373887e92b7))) (q (q (w 0x12641c681d492c7 0x24d4323496585aa 0x1c5639c8714926b 0x1ce62bf83890aa9) (w 0x249a4b3c5450ad9 0x163c2ba492788da 0x1976357865c92d3 0x17aa4b5c3bf1005)) (q (w 0x17ae307860d0b46 0xe141fb88810d65 0x220635683708d67 0x17bc2adc5cb0ab5) (w 0x8412981d492db 0x1efe25d87be92df 0x93a475c13311d5 0x14240b8424f867a))))) (q (q (q (q (w 0x187e30f800082e3 0x230bc6170001 0x19bc11840018c3a 0x19be33882308c3b) (w 0xc3a118c6750461 0x1b1c1fb430f8d32 0x19d636483f68ce3 0xfda34cc6cd07ed)) (q (w 0x1b441fb46c78d9e 0x103e369840e87ef 0x172226bc6ef09ad 0x1cd42e446c98e66) (w 0x178639f85e08b93 0x135a32bc7450cad 0x1d0418744d78e8a 0x103e3a0840e861f))) (q (q (w 0x191a364c7410d91 0x1c0c32d46478e06 0x195635786548cb7 0x19c230ec73b0c39) (w 0x1cf430b46718e76 0x19be39e866e8c2f 0x198233ac73d0ce9 0x1ca435a46618e6e)) (q (w 0x639480008d5f 0x1a62118c7290461 0x1be431c46998e52 0x1ad637c86f48c73) (w 0x1b1a30fc6f90c3d 0x1a8431d46c78df2 0x193e350864e8c77 0x1e9a33fc6a10cfd)))) (q (q (q (w 0x6f448846a187f6 0x1e942d083fc8d9b 0x1ed440283688d9f 0x6f42a846d1869e) (w 0x6f441082bc8da7 0x1bd628c83fc8ddf 0x1ecc23d85830d9e 0x1d44b546cf892e)) (q (w 0x11f41c780088df3 0x1a2a381c497093a 0xfc2394c2a7054a 0x740ea4733871a) (w 0x1bba39ac2d51192 0xfc2377c8290e12 0x2239bc4630722 0xb7a39dc13b026e))) (q (q (w 0x15c239ec34f0266 0x1a5c16f473f83f6 0x1bd23a2c74f0e83 0x210c17846f58a26) (w 0x90420488108f4b 0xd923d3c54d0a9e 0x178c43b860d04fa 0x11d41d48618900b)) (q (w 0xb52410c4a3094e 0x14da488c2ad0392 0x25ce28c897188a6 0x8941778361104d) (w 0x7ec2cd87a1044e 0x1b4619686d092eb 0x126a4bbc11f05bd 0x17743ff497986ea)))))) (q (q (q (q (q (w 0x25f6191837292f7 0x2ae139827b0155 0xabc4bfc02505a1 0x1ac41c14235846a) (w 0x11c4237887a8d63 0x260e06f84929303 0x5544c2c8d90925 0x262627480df130f)) (q (w 0x153a43ec87d07bd 0x3342e182d9036e 0x1fa438484930916 0x1fa442982be9317) (w 0x78c345498d9052 0x178c306498f83ba 0x9412a81d49323 0x17cc2e782d105a6))) (q (q (w 0x8d416949938bee 0x46430c4235855e 0x212e27b884a932b 0x5524cbc5cd095d) (w 0x7844ac499981b6 0x267627c852c9337 0x38c06981230c41 0x53a4cfc15502a6)) (q (w 0x18824d0c11901a6 0x267c4d1c05b00a6 0x1f8429649a19342 0x269627084f71096) (w 0x1884154811905bd 0x6ec0ef81db0cf2 0x269e1098211037e 0x4644d4c2ab05bd)))) (q (q (q (w 0x26ac4d189a69357 0x269e270848a9347 0x13844d6c4f70a59 0x2676270899c935f) (w 0x26c60698117029d 0x1fa43dc87890919 0x26ce29686fd0df6 0xb7a4dac51b07f9)) (q (w 0x6dc16b49b78b8e 0x179c2f949b9819a 0xccc118869c9377 0x5544dc82128463) (w 0x18f234ec6690c86 0x138c4d6463d8002 0x26f620c8094935b 0x159a4dfc0290739))) (q (q (w 0x141430149c183c2 0x268c1fb49c386ba 0x13cc08a87aa9347 0x125a4e2c4ab095e) (w 0xed43ca49c7821a 0x272608784968f2b 0x14c438286ad10dd 0x33c30f49cb8a0a)) (q (w 0x273e2e082dc939b 0x2746033837907bd 0x274e029811d02a5 0x54a4cac1231329) (w 0x19740d149d580ce 0x1ee43d549d78e9e 0x1c1437d86970f57 0x276e25b849693b3))))) (q (q (q (q (w 0x17f2492c1431249 0x180a4eec26104ca 0x5524efc26104ca 0xab418249e1819a) (w 0x83a4f1c2d905ae 0x192402981530072 0x1c742bd49e58cda 0x90420289e78ce2)) (q (w 0x97c4e789dc93d3 0x19c436a49cf84c2 0x12aa225c44b0dab 0x9042bd49eb8776) (w 0xe0c31086b693db 0x12dc2564383802e 0x9e443f46b788f2 0x19fe33f83f693df))) (q (q (w 0x27c6130825f05c5 0x278a077c63d01dd 0xec2b3463d836e 0x99412f895893e7) (w 0x16c071815492b3 0x124c1bf898093eb 0x10bc2b149f7891a 0xe44f9442f8852)) (q (w 0x101620289ec93e7 0x6924fcc5430a95 0x110436549fb82e6 0x54c08b861693fb) (w 0x102c2a849ff93a6 0x33c2784a01880e 0x1a6430c86f301a6 0x11e44ed4a038d96)))) (q (q (q (w 0x233e46782d6940b 0x281e1a585dd0bfd 0x152a504c5c50a95 0x5cc0d1440b8816) (w 0x28361dd856c9417 0x692507c4790935 0x19cc1a4836d061a 0x17ba508c9d30c32)) (q (w 0x10942fd4a138aee 0x2250ac5010a62 0x98c4fd4a178052 0x27944dc815493f7) (w 0x23924dcc64900a6 0x5410748e580a6 0x34c05e848c802b 0x6fc02d8212817b))) (q (q (w 0x11e425b87f693cb 0x286e2cd85729433 0x18f250ec5bd1429 0x18f60aa8213019a) (w 0x287e23c810d0935 0x18f2510c3450bfd 0x81c0a486490cda 0x288e39385968c7b)) (q (w 0x17f2512c35306e1 0x168443b4a278bba 0xcf42c287fa9453 0x28b611a82389457) (w 0x54a517c72d0b2d 0x168c43f4a318f02 0xa0c14486769467 0x167c0ff856e946b)))))))) (q (q (q (q (q (q (q (w 0x14c443883de946f 0x1a8c3dc85fe90e3 0xdc443282109473 0x28f628287769477) (w 0xac407d88c912c9 0x50c25749658f82 0x3ec24b4a3f877a 0x1f0451f80091483)) (q (w 0xe1c1f44a4388f2 0x146c01f83fd08b2 0x11e43ca84ab095e 0x210c3064a45877a) (w 0xdb2523c5e31456 0x25f431e4a498d5a 0x21cc299463d8d5a 0x25f6197867690e7))) (q (q (w 0xdc41b9834b06aa 0x13cc5238a3c9497 0x28cc3ee4a3d8ec2 0x28ce515884311de) (w 0xc9c51cca3906d9 0xd2c2ee84f1148f 0x293633888110de2 0x19b417b81d9041d)) (q (w 0xf6c0ea86c51236 0xb5c1ba81b70052 0x1d6c19f810d143e 0x100c2208a4d09c6) (w 0x81c25983a110ea 0xa0c5198777055a 0x12ce23c84870512 0xdb40c3830d0461)))) (q (q (q (w 0xd5c32b86a70346 0x4540a9863f0c86 0x19244f08a0e8d8b 0x14c4438870506ea) (w 0xb5c1fc89be93c3 0xcfc0868a1f0a42 0x293426784e30eb6 0x12cc4f084030882)) (q (w 0x1b141568525090e 0x28cc3bb82830512 0x12ce15b876700ce 0x26e40aa89f51405) (w 0x1d3c2ff46c58c92 0x20441a585dd0d8a 0x1d6c438833f0882 0x139c27484e106f2))) (q (q (w 0xa0c14484b30ed6 0xab43b380670ee6 0x280a259ca330eee 0x5544f282110072) (w 0x1a9c321866902a6 0x1b1c37884f11496 0x1b62362c0670ce2 0xcfc34e86d986ae)) (q (w 0x121c36284e30eb6 0x1542362c0670ee6 0xd2c19981bb048e 0x1a74353837106e6) (w 0x1d6c338833f0d36 0x1dac27484e106f2 0x14c420184410d8a 0x12cc31e87050e1e))))) (q (q (q (q (w 0x1d9c0338773056e 0x12ce5198777055a 0x284431a842d0139 0x21cc1be803b0c2e) (w 0x2dc32e86ad10fa 0x1c14324815302aa 0x204234dc0670a5a 0x5ac26b469d940e)) (q (w 0xd5c4b78789033a 0x176c3dc833f05ae 0xdb40c184d682d7 0x1ee435683570f12) (w 0x176c033864902aa 0x1b16237848a89af 0x1a7426b816b0eb5 0x33434d8441088a))) (q (q (w 0x55414782830512 0x1bec324863d0f72 0x1ddc259852d0e0a 0x1d841568a3d1466) (w 0x19c3b9876d040e 0x21fc516416b8ece 0xff42c185ee8967 0x168c43b851b0a3a)) (q (w 0x12ce2f18a2b0966 0x135e32186a706d9 0x21c44f083790ed5 0x1d3c32489a08d37) (w 0xa0c34e83f7149a 0xa844bb48738512 0x1d6c3a788410d2e 0x1384271884b0ed6)))) (q (q (q (w 0x12cc3bb835110e6 0x19a44d14841840e 0x1a8c353884b0f32 0x210431e83710e9e) (w 0x1dcc34d84030882 0x1ddc282835100ce 0x52416d83050966 0x36c30f469b840e)) (q (w 0x1ffc2ee8231146a 0x23940aa82830512 0x18f43dc836d1356 0x1bec35686970c92) (w 0x141434d852d0e0a 0xc14259877706a2 0x1d9c033816b05b6 0x1db410382b70292))) (q (q (w 0x28cc18284b282d7 0xb5c01c88ec8967 0x5544fa80cd1406 0x18f6321866902a6) (w 0x290a34dc8e702a9 0x17743004873896e 0x28441b684310462 0x192435683571362)) (q (w 0x1bec3dc87050cba 0x21f615b82890506 0x1dac38286ad10de 0x2842472c05b10e6) (w 0x18043a786ad0cba 0x26c430c86730bba 0xa24141805300b6 0x1ee4301460186ae)))))) (q (q (q (q (q (w 0xd5c300863f11cf 0x23b64aa83708c03 0x14c421284270c02 0x1dac274835711ca) (w 0xa2434e460190e6 0x1ab43dc83710506 0x112c29887050df6 0x138427383570c02)) (q (w 0x184439876b079e 0x25561ab89b28c03 0xa0c144809d1421 0x239443786190c6e) (w 0x19744aa80d301be 0x14b438286ad0c92 0x16c02980610c02 0x81c25987770a0a))) (q (q (w 0x1d84439876b0292 0x27d2300c76d02d6 0x18de382887d0c92 0x19744fa89b11421) (w 0x180c3a786ad0c92 0x14c4212842706ae 0x18de14182890c6e 0x8c40ec81bb0415)) (q (w 0xd2c1aa811505ee 0xdc41b98153068a 0x82e35686490cda 0x23b243ec5e70be9) (w 0x14c421288e586ae 0x13a431b820b0e0a 0x21cc3b582ad056e 0x37c31b820a92ab)))) (q (q (q (w 0x14b4382864902aa 0x1dac15682b712aa 0x1f8c34e495590e6 0xa3c14182890896) (w 0x268c31e86d89347 0x139c274875b067e 0x27231ec2ad09c2 0x274c4ff8a110c6a)) (q (w 0x82c14782830512 0x5544fa80bd01be 0x192432e87e902a6 0x14b438286fd0d5a) (w 0x1dac30089550c7a 0x1d84156850510e6 0x12cc3bb8773056e 0xf3c0a482070eda))) (q (q (w 0x61c1b640bd82d6 0x190c32b86a70346 0x33408f814f0c7e 0x82e25b8479092e) (w 0x1bec34b87b91389 0xef4105852d0e0a 0x1f044e380090eb6 0x81c23c84b712ca)) (q (w 0x18dc420420b86a2 0x82c3b584e909ce 0x14c421283f68c03 0x1aac32187011342) (w 0x18041b888ed0d4e 0x82c3b589a509ce 0x1774118460186a2 0xdb43ff82830512))))) (q (q (q (q (w 0x37c35687b906e2 0x14b44d987050df6 0x1414105876b0c02 0x2f416d8351060a) (w 0x12cc3bb82b702d6 0x2f60a482070eda 0x1a8c0b5c7990f55 0x15d44a4420b86e2)) (q (w 0x266c21585668967 0x27aa300c1e10a86 0x17ea31bc4b708f2 0x18ec04e463d8b1e) (w 0x9e411c463b834e 0x172c2f385710ada 0x9e62fb85f30b0a 0xff236cc3bb07dd))) (q (q (w 0x14b23d5c45108b2 0x167c2b948418846 0x1a6e34d837090e7 0x8e443f85850be1) (w 0x12ac02481449293 0x27d430c4955895a 0x1c6a4b2c9d31362 0x13dc36349a18d2e)) (q (w 0x13dc36549a38a02 0xaa443c49b98a02 0x37c4d949bf8bba 0x11bc4d349c589d2) (w 0x1a363468664934f 0x1bea432c86506d1 0x1d3c30148e791ce 0x1fbe3f7852c93a7)))) (q (q (q (w 0x279627384470a65 0x27ae0aa87810a61 0xb7a4fac3b507f9 0xfb24ffc6a30f32) (w 0x5aa412c825073e 0x2764298416b86a2 0xf9a516c1151423 0xf9a51ec3ef003e)) (q (w 0xd441054a43873e 0x292e07d84988417 0x14b43f5c7eb0919 0x25fe4bf82d2949b) (w 0x12c249bc323126d 0x22527c3bd0286 0x2440cf4a518902 0x29562c187b694a7))) (q (q (w 0x14c2472c50511c9 0x295e22083d90852 0xdc2512c2871449 0xd3c16f4a5992b2) (w 0x29762e38a5b823e 0x14c252fc4170739 0x2104299442f885e 0x47c1a781a69083)) (q (w 0xd340f382dc94c3 0x1094210856294c7 0x1662217c42f14cb 0x6dc16a45998e4a) (w 0x299e14683728e4b 0xbba534c5030a61 0x146c2554a6b83e6 0x29be2cd856c94db))))))) (q (q (q (q (q (q (w 0x29c61c080e30925 0x14c2539c0c70909 0x6c04a4a758892 0x14ba00dc0b10166) (w 0xd441b640b1888e 0x29e62be85ee94ef 0xf2a53dc4330791 0x15fc2dd43cb8086)) (q (w 0x29fe1d3887494fb 0x128a4b4c9690c05 0x1f7c2514a818b7e 0x15dc2a547df8a5a) (w 0x4fc42784ae9507 0x2a1603a8008909f 0x752543c4ff0fbd 0x11ec24d4a899192))) (q (q (w 0x24b6496877a9517 0x16062c081cf0aad 0x14c2546c7970f0d 0x15142ab4a8f89fe) (w 0x2a4e3cb84a29523 0x1b8a54ac5450aa9 0x11e425746e384fa 0x1bec2df8a92952f)) (q (w 0x260a549c5311126 0xe9c253498386f2 0x2246448852c9533 0x188254dc24513cd) (w 0x208454ec11b024a 0x158a54fc6cb07ee 0x159a550c4a70eca 0xde441c4aa38eca)))) (q (q (q (w 0x12d440d4aa58a86 0x2aa613a860e954f 0x1532555c4630b75 0x11cc3ef4aad8a86) (w 0x14f6231853c955f 0x135626884d50919 0x175a558c1270949 0x19c4c44ab38a8a)) (q (w 0x12540138496956b 0x2ae64c2814e956f 0x285a55dc0df09d2 0x2af616c82d30562) (w 0x126a55fc0dd029d 0xd3c1b84abd957a 0x37c27484929583 0x13f41a887ac9587))) (q (q (w 0x237627e88dc958b 0x2212417c82f057d 0x4cc5434ac78f2e 0x2b2e26187ce9593) (w 0x2b3623184bb0a6d 0x2b3e085838f0939 0x15b2568c4690a75 0x166c3044ad3876e)) (q (w 0x24e049819095ab 0x74a0c8c0eb057d 0x154c24d4ad784aa 0x12661c6849895b3) (w 0x160c521ca3d1485 0x2b6e55584630976 0x1c3a3a0c7410dd9 0x18b4387490d921a))))) (q (q (q (q (w 0x12b421b84ae95bb 0x47c4ec852c95bf 0xa8c4bb4ae1869e 0x2b8e333821292ef) (w 0x2b0e35287e91585 0x2b96343870b0a9d 0xdc24ffc9ff06d9 0x1a8c3bc4ae7851e)) (q (w 0x2bae36083da95d3 0x25da576c3510bf9 0x124256497786ba 0xf0c2584aef8956) (w 0x2bc632d86948787 0x47c52d834f0346 0x11e02384ae95e7 0x2bd6151835105bd))) (q (q (w 0x54a57bc57d14bd 0x1a5c42e4af980c6 0x189e0f0862695f7 0x1fe257ec67b0521) (w 0x125a57fc479096e 0x11e425c8b018202 0x2c1622883f09607 0xfa2583c5cd0be5)) (q (w 0x32a584c4570712 0x4e407982b10902 0x1efc42483fc9617 0x2c3623e84969093) (w 0x16da587c57d10f9 0x4f41e14b1184e6 0x1fc39b43c38a2a 0xef458488488e6f)))) (q (q (q (w 0x1262424c075027a 0x1444428449988fa 0x20be417848e9613 0x15ca589c5cd0bdd) (w 0x1a5c4e94b158776 0x2c5e24087f693a7 0x1cd23f1c7e30c05 0x24405a4b19810e)) (q (w 0xcfc40640b588c2 0x178c19f89409637 0x2c7e22885b8963b 0x12c403a843507d1) (w 0x13fc2964075827a 0x41c25c881a9643 0x206e23f84ac8973 0x17442ac8ad70aa9))) (q (q (w 0x2c8e23183f095af 0x14ea24cc0f50931 0x152a592c4f3087e 0x7ec1794b279426) (w 0x2cae08382d49653 0x2cb600f802702c9 0xdb21fdc3fb0a41 0xa3c1b44b2f8316)) (q (w 0x72c07982d49663 0x131c04381669667 0x2c6658c8164966b 0x32a514c5191451) (w 0xb4a065c48302ee 0x72c441417785f2 0x1ebc1704b3785f2 0x12b41e38a509673)))))) (q (q (q (q (q (w 0xa4c2d94a518962 0x2cee2fb888d0b3e 0x2cf60fb8293044d 0x94459fc02903a5) (w 0x17bc2e585570aaa 0x7b25a0c57d101a 0x7b62b1856704d2 0x2d0e11c888d10f9)) (q (w 0x2d1606c80ed0c41 0x23ba584c47f1611 0x1ebc16f4b479086 0x2d263cb8799024e) (w 0x17bc12b83110471 0x1ca415f4b4b8be6 0x29b623f8a6c8e53 0x1e1a5a6c4210761))) (q (q (w 0x4cc5a7c6951132 0x11b44874b518f6a 0x257c3b284a6921f 0x135c0a74b53874e) (w 0x184147869a89af 0x2d56282852c8d37 0x2d5e17c81031221 0x24c25acc7b90f11)) (q (w 0x15dc2a6493183fe 0x2d7628289b296b7 0x2d7e23481af0165 0x55236dc6db0945) (w 0x175416a406180c2 0x2d8e103830496c3 0x14c25b2c59b11dd 0x15145064b67887e)))) (q (q (q (w 0x1a4634885fc96d3 0x21ca5b5c4170735 0x1cc0af487383ee 0xe3424d4b6d8276) (w 0x2c7e2d08b1e96df 0xaf2404c4c71011 0xc8c4234b718c5a 0xc7e263831e96e7)) (q (w 0x58c0af80870991 0x13262e6849a82c7 0x125a5bac08702c1 0x14fa5bbc4c3160e) (w 0xd5c1b64b79886a 0x2df620184f096f7 0x2dfe23184c10a7d 0x285421085bf1109))) (q (q (w 0x2c5e09c8b169703 0x16ea5c1c0290735 0x1fda5c2c58308ba 0x131424c47f7897e) (w 0x2c5e25f8b168933 0x1be2488c2f91221 0x131c39b46f9898e 0xbfe17f8b328e6f)) (q (w 0x1c0a599c2fd16d9 0x12fc42447038982 0x291625b8a449093 0xbfa549c4fd1525) (w 0x11f452042ff8562 0xfb401388249483 0x1d7403b800896db 0x138427383f6970f))))) (q (q (q (q (w 0x2e2e2a1888e9713 0x2b624e6c0db1399 0x17cc2fb88cf0b9a 0xff256cc10d067e) (w 0x86c1f185b90b4a 0xa420b81d5073a 0x125c24d82d30472 0x173c2f385e504aa)) (q (w 0x208c46785f70b9a 0x1a2a10dc10d067e 0x98418480b713e6 0xb8410682c1057a) (w 0x1a5c336862d1116 0xaf21f1c1e10546 0x18b41f1820d047e 0xf8e0f082a30cda))) (q (q (w 0x2564136868d0419 0x187a345c99b03c2 0xb8400b89f3016e 0x1c243cc82c10a9e) (w 0xa8c33386651052 0x1a360f081bd0a86 0x18b41f1800f0581 0x10244f643e38546)) (q (w 0xf8c387854f0a9a 0x1c74346820f041a 0x150c0f086770c3a 0x1a2e0de82a30d16) (w 0x11de2ef84770b91 0x1ac2346c40913cd 0x11dc2e4861308de 0x904345868d0bbe)))) (q (q (q (w 0x153c2a683d30812 0x83430083e30e1e 0x7842b3820f0066 0x70c16042418a86) (w 0x78c029820e87c7 0x674002817e83c7 0x208a204c96f03aa 0x151c2eb44778bca)) (q (w 0x180620b85f68b93 0x1a2e3cc87971671 0x2e22232c4650a7d 0x1a3645b848f168a) (w 0x1e1a358cae50581 0x158a0ccc14f0332 0x175a2b1c543074e 0xcf42fb49598bc6))) (q (q (w 0x130429b496f8b0a 0x46c251499b88c6 0x2ce61d6887a95cb 0x2e363c384a10236) (w 0x2caa5c7c3a70949 0x1dba544c1071512 0x15d23b7c50509fe 0x9142bd491f923e)) (q (w 0x9162e1854f0a96 0x12525bccb790a71 0xab40bb4b91896a 0x24861dd892082ef) (w 0x2e4e1ae813305c5 0x2e562ed85070bf5 0x2e5e090850f0db5 0x1e4a1d8c6b90761))))))))) (q (q (q (q (q (q (q (q (w 0x174424d4b99854a 0x2e7609081529737 0x2e7e29884030a59 0x2e8607880fd0011) (w 0xd5c28288d70fa9 0x2e965cf83f69747 0x2e9e30f866303dd 0x2df45d4c6990de5)) (q (w 0x69401a86209757 0x39c0c280d50346 0x68c01a81a481ab 0x3645a28173006b) (w 0x193c37880d516fa 0x2e7c21283f70ce2 0x1a8c32b852d0a62 0x180c1b686ab0e02))) (q (q (w 0x14142ff85dd1096 0x68a06acba306ae 0x1c9a073c0b70172 0x10ac1d485970c32) (w 0x20420c2c77b110a 0x2e7c393c44b051a 0x10f40574b7d8a62 0x94e2c282530b6a)) (q (w 0x354524ca490e9d 0x7cc17940d586ae 0x2e8e2fa8b430b9e 0x179c17981f30471) (w 0x5fc0ce4bad8b9e 0x5fe00280250042 0x92e12a824b0b69 0x1b45d7c6130c61)))) (q (q (q (w 0x19dc32589fa80db 0x29324fdc61f0c32 0x6625d8c4f509c2 0x108443d4bb3824e) (w 0x5c1bf80b70076 0x122c25087870a52 0x1fa43158701091a 0x11b43a387490e9a)) (q (w 0xd1c51a401789fa 0xf6205bc36d06e6 0x222a315c4410746 0x79c2c9835b0d22) (w 0x12040a084ac8d23 0x2ede2be85ba976b 0x8825dcc1bd0581 0x17ba5ddc227003a))) (q (q (w 0x95c0cf4bbd8b9e 0x22f42b94bbf84b2 0x2f0617d8952917b 0x6625e1c2b90aa1) (w 0x8dc1a14bc58242 0xbe445d4bc78466 0x216e25f885a9793 0x2f2e27d84f50d95)) (q (w 0x22825e6c2650b2d 0x228617a87a503e6 0x2f3e08182fb12a1 0x27fa308c8430c21) (w 0xcb40c84bd1869e 0x2f4e1bb887a8323 0xe3c08284c50939 0x2f5e087849a97ab))))) (q (q (q (q (w 0xb7a3e8c1d90fa1 0x223a5ecc2a3024e 0x10c1e44bdb8b8a 0x2f7e0de821297bb) (w 0xb925f0c13f05e5 0x2fc0b44be38266 0x7844454be582ce 0x23560f088d497cf)) (q (w 0x5a2486c90d0a99 0x18841d84be9820a 0xbdc1d088de8763 0xe6a5f5c57511bf) (w 0x171c5584bed804e 0x2cfc2aa4bef85c2 0x11d43644b3f8aae 0x2fce07e815e97e3))) (q (q (w 0x82e27e81270415 0x2fd627e8ac5094d 0x2fde0d48ba102c1 0x2a2615682fb1511) (w 0x2ada5c8c4791721 0x91c2a64bf988f2 0x3945e242478486 0xc94195867897f7)) (q (w 0x1ee43c4877a97fb 0x2141f74bff8f2e 0x28ee0338a3a9803 0x3002601c5930ce5) (w 0xde45c54c01897e 0x24b61d3892c980b 0x18a2035cbaf00d5 0x4843c64baf8266)))) (q (q (q (w 0x30260338212980f 0xf2e25783cb02c1 0x24b2023c04b008d 0x2f62496c7970e22) (w 0x41c169485990b2 0x1ebc3a2860297b3 0x13f40938351158a 0x2e361c08b8c9817)) (q (w 0x2fd43d7856110f1 0xd4460584fd158a 0x3944c64879824e 0x152c46383d897eb) (w 0x1fbe3f78372918f 0xaf23a2c7af0e89 0xde42474c0d837a 0x46608c814e981f))) (q (q (w 0x2632608c2a905b9 0x1282609c0e506f2 0x30561d384730a0e 0x28d260bc98f0acd) (w 0xa241094c198c3e 0x1b542264c1b8376 0x6fc1c0854e889b 0x15430b867c8dab)) (q (w 0x186260ec29100ba 0x14ca60fc67303be 0xc45f74c2189ce 0x197a5f7c1270066) (w 0x19da611c1ef0cde 0x240a612c3550696 0x16f42b249038216 0x2fce03e8bf2984f)))))) (q (q (q (q (q (w 0x13fc09987af0e79 0x30ae1a386729853 0x30b6133826d0ac9 0x30be0ec81b7043d) (w 0x30c651284431021 0x122a619c0ed0c31 0x13ba205c37f0816 0x13ba61ac6990de6)) (q (w 0x2d342504c3787ea 0x4940298152969b 0x84c12f81f080a7 0xf41074c39841e) (w 0x17d42ec85fa9877 0x30fe1448672987b 0x10a400983d30d65 0x1e1c26a84a502a2))) (q (q (w 0x11b4246848f080e 0x99e133836a82a3 0xf4e19581c10589 0x20fa214ca3506d1) (w 0xbca26ac0ff05f6 0x8042b84c4185f6 0x176451082f09887 0x1394276887a988b)) (q (w 0x3c00a4c4781d2 0xa161428672802b 0x31260dc832b0589 0x17fc21585db07ed) (w 0xc242ff4c4b8c06 0xe8c1c24c4d8bba 0x1bc437986710d5e 0x20221c2c40709de)))) (q (q (q (w 0xa2c14246718356 0xa2e2be855c850b 0xa1412f806b041d 0x19ca035c6190ce6) (w 0x30da142c34906a6 0x1ac106434987e6 0x177c39846af931e 0x60c1b445df8ce6)) (q (w 0x1bc60198c3a8307 0x129401c802f041d 0xcc416246f18de2 0x134427741b98372) (w 0x166c2b743319402 0x15c1ed44ef8a8a 0x172c2aa46f38752 0x280606b8c468e63))) (q (q (w 0x26a261bc5a910ed 0xd3433b49a9825a 0x184637186109877 0x2e3a371c7e9116d) (w 0x21c59147d38fa6 0x313e1578804988f 0x19da5bac4c716e9 0x200a628c3250656)) (q (w 0xa2a401c4c7010e 0xea42524c5386ea 0x311e2638c4698ab 0x1f6a62bc5430a9d) (w 0x313c16a47db898e 0x178c3084c598396 0x315609a8c548c23 0x1f7262dc88d0bed))))) (q (q (q (q (w 0x184443f4c5d911a 0x184615681771192 0xcec19a884314d5 0x7e46204a6b82ee) (w 0x21c26381649883 0x18341b18b4a98bf 0x53a631c5e318c3 0x4ec40f4c658242)) (q (w 0xa4c14c8238903f 0x31a60908abe98cf 0x2f221a9c3531021 0x10e43044c6b8396) (w 0x147a636c3cd086e 0x147e4c888ef0876 0x1eda450c8431141 0x168c62d4c6f8b0a))) (q (q (w 0x9442fb45ad8b5a 0x316e14c85850452 0x1d4c07b81090011 0x31c61ba8c468ea7) (w 0x31ce19581c10579 0xdca63acc3718b9 0x2efc3db423d847a 0x166c14c85b2977f)) (q (w 0x31e61568b2898ef 0x1cfe59485d30e7d 0x2e7c54e842107ed 0x13f40718531135e) (w 0x31f62bb855098f7 0x2f4a0f7c26903dd 0x38c3104bd386f6 0x9cc10f40d381a6)))) (q (q (q (w 0x18846254c7f90fe 0x2df4123836e9903 0x150c30185931256 0x1fa42a1840a96fb) (w 0x2f341b54c838e12 0x24bc2504c858bfa 0x15f43984c87874e 0x95411c473194f2)) (q (w 0x2dd60d58b749913 0x7be44581ef0c05 0x1864339835b1895 0x313400c82430c42) (w 0x123c16082bf080e 0x2efc45042438546 0x2e3c3b2895e977f 0x1d6c06f87569917))) (q (q (w 0xab45358776991b 0x87c126884294d7 0x18443bb4c8f85de 0x13fc3b84c91819a) (w 0x1d7c2798c909927 0x33441f4c918a1e 0x2d5e5ab873a992b 0x1d342a58c451425)) (q (w 0x128437288990e12 0x317c3b383a706f2 0x31e43ba8543055a 0x2cdc3b9846d16ae) (w 0x18841ab8c4a9427 0x227401d8c830f72 0x13a43ef86fd0df6 0x1dd4509877111ba))))))) (q (q (q (q (q (q (w 0x3a406b8b5718f2 0x1dcc64a875b191a 0x33459b8c9108da 0x1e1c63d84a09427) (w 0x311623688990e02 0xfa2509ca130ebd 0x228263dc4570716 0x1cec4ae4c919192)) (q (w 0x23244888777191a 0x33453580cd055a 0x30d2488ca130ebe 0x10c42698a13880e) (w 0x69c0d1848f0c06 0xd5c32e87e90e9a 0x1e1c37686e51132 0xbcc2368115124e))) (q (q (w 0x60415685250a1e 0xf5c49e4c9583f2 0x1fa421f814d091e 0x1bb43728a930c92) (w 0x45401f80490f0e 0x2ab21ebc4fd08da 0x1b943b981b70e12 0x1e1c6358bc90aee)) (q (w 0x246c090833f1746 0xf5c63c82f50eea 0x32543b884cb09fa 0x4243ab800903f2) (w 0x121c41f80ff01ee 0xf5e2fc8911093e 0x317c3b387251549 0x1dd459b8773055a)))) (q (q (q (w 0x132e2368b5718f2 0x11b446e84e90fd5 0x10c42de87a68e4b 0x69c4838a070c06) (w 0x1974384874d06de 0xc8c0db825d0d5a 0x139437686e51132 0x1e1c16982d510fe)) (q (w 0x143c1ab8121124e 0x2cdc3b984cb0eae 0x1d6c3928771055a 0x1e9e1678c7e8997) (w 0x2a9441c8c710ecd 0x2f243b981b70a86 0x207c0fc87a718d6 0x31e4004877500e6))) (q (q (w 0x11b45ab810301e6 0x194a3f5c7250ee2 0x226276837f0112 0x5b4218802d10f5) (w 0x69c24786030026 0x1fa43a6814d0346 0x1b9444c86490cba 0x1e1c27684e50dda)) (q (w 0x143c1ab8121124e 0x1d6c26587eb0eae 0x536488846d07ae 0x210c19a81c505a1) (w 0x240fc82ef06c6 0xab453580f70212 0x324207bc14d0eee 0x22084c2ad16ae))))) (q (q (q (q (w 0x40c079873b1882 0x29ca084c2ad0212 0x151c2eb861109b2 0x2cdc156849f090e) (w 0xbbc1b1887e82db 0x3244156816d03f6 0x5b62f18177055a 0x121c05f891d0225)) (q (w 0x21fc1684113893e 0x44c4508953038a 0x1ddc07b810902da 0x15c207bc2ad029a) (w 0x24fc48341098a82 0x3dc3af41138a1e 0x5365ee822681ef 0x3dc0b6c2f90ebd))) (q (q (w 0x5de2cf856e81ef 0x11b424788d90f45 0xf5e5518ab0866b 0x10c614981f5044d) (w 0x30d2265c4690a7d 0x30bc645461186fe 0x11b459e8775121e 0x29ec2dc47eb8526)) (q (w 0x1dd42cf88bd103f 0x3cc16a81b7121e 0x1f403980090562 0x21fc19b82930fd6) (w 0x238a3f5c767093e 0x1e1a41fc757191a 0x1d6a43dc4fd158a 0x89a46cc4e91046)))) (q (q (q (w 0xa4c043894713de 0x44a3f5c87f0fd6 0x1f742f987770bb2 0x135a089c96f0fd6) (w 0x1d5c191833f191a 0x1ef43ee87768fd7 0xd3c09981130fd6 0x11b43e988b68227)) (q (w 0x1d8408987709223 0x39c6078b7c8227 0x281c13781730b2e 0xd3c3ee87771386) (w 0x1b1c395875b067e 0x2a3c2138b890c9e 0x1bec3a681a70346 0x1ab432e87e90e12))) (q (q (w 0x226427484e709c2 0x1f7c37686e50f2e 0xd3c08984ff0f0e 0x3dc3b0846d0266) (w 0x191c44c815081cf 0x44e34786950fd2 0x1ddc3ab835105be 0x1f7406680ff0542)) (q (w 0x54619f82d905a2 0x72c16a85cf14f1 0x314c247493d8ee6 0x143c3c386e50fd2) (w 0x72c236893d019a 0x16245de493d8ee6 0x316428c851307fa 0x2aa249fc1cb05aa)))))) (q (q (q (q (q (w 0x7d437a821f0f4e 0x1f742f7887f0b12 0x2403985e30396 0x24f43bb893f0206) (w 0xb4217fc77305fe 0xd3c3f582df0542 0xbfc64687570226 0x1dcc0e5876102a2)) (q (w 0x54619f872e8227 0x5443ad84e9150d 0x20fa17fc1cb08da 0x2c74397c75b09d2) (w 0x1dcc236887b0eee 0x1d84089877105fe 0x1d8407381330ee6 0x282416f40e781ee))) (q (q (w 0xbfe3b285628227 0xcd23b2c68f05bd 0x9c5b5433581be 0xb923d3c5590aae) (w 0x54a172c3af03d6 0x39c3af483f97de 0x1ef61a887bc81cf 0x24fe07b893d8ec2)) (q (w 0xcd44a383790ecd 0x21fc3ad8c670b46 0x178c3ee8823066e 0x1ddc3b887730eae) (w 0x1d8410387e7127e 0x44a19ac0e701ee 0x1bb438384890d2e 0x13fc3c38b491766)))) (q (q (q (w 0x178c19f85f50aee 0xd3c093887b0eee 0x1d8409383350e5e 0x81c3f3875701ee) (w 0x2a1c23680e70ee6 0x1d5c093846d066a 0x39c3b082070fce 0x15cc3ba411381ee)) (q (w 0x49c3f5880c866b 0x1d84089834f0eae 0x81c07387e701ee 0x31541d4892e81cf) (w 0x44e0d68ad081ef 0x264443b827d1695 0x39c3af472f8bc6 0x19443a6860481cf))) (q (q (w 0x164425086e91132 0x22da1d6c3ad0a16 0x2b543ba46058dbe 0x169c43b47eb89e6) (w 0x15fc1c4855c8b4f 0x24443f58786925f 0x11b445b86d70f2e 0x10e4633814c8fd7)) (q (w 0x2ca439f82b30f42 0xe84250414d83f6 0x3ac5ba875a8e7f 0x257c3ba4911819a) (w 0x1dea49fc1d903f6 0x24a400442ff85fe 0x28260758724928f 0xea407b80311169))))) (q (q (q (q (w 0x18ac35d878694d7 0x2d1430c8b891796 0x1aee27380d901da 0x2f12102c2710409) (w 0xd3c5a84a7389fe 0x87a551c4ff14f7 0xad40044aa5839a 0xf3658f83cc9553)) (q (w 0x14a2142c6190509 0x117429f4529969a 0x2b4622c85ba9563 0x1cf258fc8290321) (w 0x1e7a3ddc7bb1136 0xebc59c479f869e 0x2fcc5548b28966f 0x1ef63de87769553))) (q (q (w 0x1a3a1eec03107b9 0x9bc34e4b1f963e 0x1d340d38603084e 0x100c37688990cba) (w 0x11b45498a870f0e 0x2ce61ab89a509fa 0x1f961d083750fc9 0xc941728b45057d)) (q (w 0xfdc34c85e1068e 0x11b44148c830d92 0xb962a180e70546 0x13fc2f0cb4f0e79) (w 0xa8c17287648d33 0x1a3c39e42e581ce 0x1a6609986988d93 0xf7259ecaa30ec1)))) (q (q (q (w 0xea437488b50d82 0x184424643dd98aa 0x20a43f48191091e 0x129400c83848c23) (w 0x644160848f091a 0x1a5441487e91132 0xa8c23682df0d1e 0x1b5c2b08ac6870b)) (q (w 0x5c245860303de 0x2f0c1b54ac788da 0x97c35687090af6 0x2e9c3a787470456) (w 0x139c5c483ad03de 0x81c23688a5158e 0x197c5a2872306a2 0x3b443d81350c2e))) (q (q (w 0x312a1b5c0e701b2 0x1d3c24588f109ce 0x1a5434b87e91132 0x269a563c46d0d1e) (w 0x2b1c1b5884b031a 0x21ec09a8b4506a2 0x226c442418d81ce 0x5c1d68c4b03de)) (q (w 0x39c103846d07ee 0xdae3a08786802f 0x14a42a181e70bbd 0x1e5c37e82dd18e6) (w 0x1b5c3f486970c5a 0x7ba294c2a30dc2 0x1ee447886030ac2 0x185c452865f0f2e)))))))) (q (q (q (q (q (q (q (w 0x1b8436b81c30d2e 0xd44236848f106a 0x7be43d812d026a 0x2e9c2ca825f11d9) (w 0x15861a88207114a 0x22643a7824311e1 0x1a5434b88290fd2 0x5c1d685610d1e)) (q (w 0xdfc1a8846d07ee 0xe0430b865f0c42 0x4d410380e703de 0x1232121c87b025a) (w 0x1ae412184e10a52 0x7bc1c086210c32 0xf3c073820708da 0x21ec096813506a2))) (q (q (w 0x90e2878776825b 0x90a294c28711d9 0xb922b0c4f318c6 0x22dc2688349069e) (w 0x31d43ba87d308da 0x1d6c279846d0eee 0x16f415c8c8485cb 0x1d3c45b840b0662)) (q (w 0x1fa43848c830d46 0xb7c34787990d2e 0x142c283835107ee 0x2d1437b872d05ca) (w 0x15843b082a307ba 0x14e429d87cd087e 0x11b4075875b0356 0x1dc4279875701ce)))) (q (q (q (w 0x1f44ba877685cb 0x1dd40a6873b0a1e 0x123c36b8797171e 0x11b424f876706f2) (w 0xcc627987db05fa 0xb0e41c85c50585 0xb943b883310ead 0xd4430887648663)) (q (w 0xa8c236850b0a0e 0xb7c1a289908693 0xde424786e10d2e 0x11b40d585390f9a) (w 0xcb45e843dd8546 0xd243bb83dd0eb6 0xb9419887610546 0x1dc4279875701ce))) (q (q (w 0xcc6099876085cb 0xb9627f82e50ac2 0x134c0b9832506d1 0xd5c0d381a3014e) (w 0x4318864d00d2 0xf641ef83a90c26 0x19743f486c1116e 0x1bb437286e90d5a)) (q (w 0x81c23687770f0e 0x10fc07680d905ca 0x14e43e683790a76 0x39c075875b0356) (w 0x30aa034c7710eae 0x243c1b586190382 0x9743ba82a314d6 0x318c62e8c750ec2))))) (q (q (q (q (w 0x14e43e6837900d2 0x3b406c82e508da 0x39c075875b0356 0x1dd2034c7570ee2) (w 0x7060278aa9190e 0x241c2ec85bd164d 0x20ac18f876706f2 0x1a5c384874d15ea)) (q (w 0x1e1c37686e51132 0x1d6c0d580cd0eee 0xc7e3b880e701d6 0x2efc09b80930e75) (w 0x1782049c1ab05fa 0xff404987610546 0x1a418f85190a26 0x39c06680eb0eb6))) (q (q (w 0x1a63b882e50eae 0xdd41bc8c470ecd 0x1e1c37287e9091e 0xb943b8806908da) (w 0x2a3436b40698eae 0x24e2368379091e 0xbf459981c102bd 0xb9423683310383)) (q (w 0x3ac3ad81ab019a 0x454488876706f2 0x39c3ab877100d2 0x2ca42e98968863f) (w 0xe9c17a8775068a 0x1ee4250893f0742 0x123c36b87970e22 0xd263bb846d06f2)))) (q (q (q (w 0xb0c25081c31901 0x1b5c31687970f72 0x39c236848f0dc2 0xcb40448c710eee) (w 0x4c4095875b0ea2 0x2cd40d581af06ae 0x11b417e83490ece 0xcc43bb811501ce)) (q (w 0x1a43b882e50eae 0x16341fe4089863e 0x318c3db85190a26 0x1dc43ab82fd1142) (w 0xcc40448069022a 0xcac59c406980d2 0x1ddc073808981aa 0x163c59b87c48587))) (q (q (w 0x316c4ba8b470eea 0x210c267851e863f 0x19446418c5b063e 0x127c3c386e50dd2) (w 0x39c07680d908da 0x1f418fc9750eea 0x127c24381630e76 0x33416182fd0a4a)) (q (w 0xf7c01983d88663 0xde445b84490d76 0x21c18f43dd88da 0x1fa436083dd0ece) (w 0x14943c386e50dd2 0x1d6c19881a90ea2 0xbf416180e701d6 0x2d1c2d683ea863f)))))) (q (q (q (q (q (w 0x4ec4ba8c5b18da 0x21c17e85e3093e 0xcc462d88a08663 0x123c3b38375010e) (w 0x1e1c37287e90126 0xc7c16182fd08da 0xb0e458875a8127 0x2cf4073846d0126)) (q (w 0x1a4172875701ce 0x1a8c32b81a48127 0x264512831f82e6 0x187c30c86770c96) (w 0x4c41958325134a 0x6a43a880d506ae 0x3643bb8a090eb6 0x269400b409981da))) (q (q (w 0xd440c6837f0912 0x3b430f8663168a 0x20ac09a80e701b2 0x121c066809902c6) (w 0x1ddc08a8525093e 0x4b43b3401781ce 0x81c41581ef06f2 0x5e00b877701ce)) (q (w 0x2eb4178823306cd 0x1d842f985cf0bce 0x5c06a81330646 0x5e08a80e70eee) (w 0x228204cc3471875 0x4cc3b0882b18de 0x1a40498017022a 0x1eea00bc75705ca)))) (q (q (q (w 0x1ddc63a8775074e 0x1d843e682a30a1e 0x1d6c0d585610a72 0x1dc43ab80e701d6) (w 0x323c3fd406989e6 0x210c17582ed0b16 0x73428787771322 0x1d84415873b00fa)) (q (w 0xd3c1c2409389e6 0x1dcc049812d8a12 0x26441198b4a8127 0x90c09ac5e31142) (w 0x1d5c415876109e6 0x39c0348093025a 0x4d2034c0170eae 0x20ac121811509e6))) (q (q (w 0x1d5c03481330ec2 0x29e42e588c280d3 0x1d8439d81cd0127 0xdd4398412d8eae) (w 0x1d9c0d581c1026b 0x33407589110eb6 0x123a0b1c76108da 0x1b943f48163026a)) (q (w 0x1dc4096846d0f0e 0x71c5d6412d8eae 0x4542be85ef0126 0x1d5c3b0882b025a) (w 0x1dcc073806914f6 0x4b627f8069802e 0x39c06a83231019 0x4d603480170ee6))))) (q (q (q (q (w 0x1cec13a807d1549 0x22344508b4703e6 0xb0c2f185f30682 0x1d8441581350eee) (w 0x1dcc3ab80e708da 0x2a8c0968069002e 0x2f1200bc06901ce 0x143450940698a1e)) (q (w 0x1fa42478bc50a12 0x4840a788e30c82 0x5c072846d0302 0x13cc630412d81ce) (w 0x20a43cb81910f5e 0x1ddc320863f0bc6 0x1d6c0908069157e 0x39c00b80e5025a))) (q (q (w 0x39c00b80e514e6 0x49c3cf412d8ec2 0x5e0738017025a 0x902073c88d0be5) (w 0xde4419412d8e22 0x20c42464135837a 0x1a2436f88aa82c7 0x1c1c336812c831b)) (q (w 0x150c0de854d0e1e 0x10ec4c8412d8546 0x20e20e0c5e30c16 0xde409a81cd8b8a) (w 0xc8c1624135837a 0x143c1ae836a83df 0x1c242bb86cc8487 0x1bb437285f70c5a)))) (q (q (q (w 0xb12161c46d0946 0x1e1c19186ed0c5a 0x1b32161c1bd0586 0x15ca172c2c516e6) (w 0x63416242eb8b3a 0xcc612881d2831b 0x90a1a3c59d0b71 0x80400442438266)) (q (w 0xe440e8855886d7 0x21c0ab814c870b 0x9020a6c1fb044e 0x1c2433586510daa) (w 0x6f42a1868f0d26 0x211c36641578546 0x2eda120c8290e12 0x231416243dd88c6))) (q (q (w 0xbae1db82ea8817 0x319c189831105dd 0x14262c28c7689a3 0x8e21a3c451068d) (w 0x172c2f9453b9376 0xff41db82788ac3 0x9e641685f30bca 0x17dc1dbc5850471)) (q (w 0x17cc2e585e7146e 0x9e613c87668b1b 0xb14344864718c9 0x16ca2d6c1bd01ca) (w 0x1d822efc585049a 0xd142ef8b4716a2 0x2b542cd8b6509e6 0xc8c06a45e18bc6))))))) (q (q (q (q (q (q (w 0x28c0428b5e8c23 0xa0414783470ea2 0x2f1c1ab80eb0d0a 0x1dc433886f90eb6) (w 0x3543ab875f0646 0x6f42d685e10eee 0x9e43b983230ebe 0x9bc18f40a38ece)) (q (w 0x19dc32688e510de 0x4c430f8001146a 0x2241958325134a 0x282427e835701aa) (w 0x2a12000c0d901da 0x1674569408980fe 0x9be0728a4c8263 0x2d1a13cc15717cd))) (q (q (w 0xc7e44683410b46 0x15dc2d6c70b1559 0x6f416285ef0d0e 0x184e42288d68bc3) (w 0xd44430863186da 0xc9409586ae8c9b 0x211c55646778656 0x1aee16286870e16)) (q (w 0xe0437887870cee 0x90441c86670dca 0x19de2a181bd08da 0xc7c3ad80eb0319) (w 0x6f423687dd0646 0x19020c6c75f0ee6 0x1b360728c650482 0x3ac33b84f30a6d)))) (q (q (q (w 0x1d5c3e686710eb6 0x1dc43b384630d9a 0x1d6c07585e08cef 0x63433b8323063e) (w 0x1dd43af87770bc6 0x2e320c6c7730146 0x2ec409284e70dca 0x66413782411072)) (q (w 0x150c0de846d01ca 0x1c2c4f38aac8333 0xb040b1868709c2 0xcac19286af054e) (w 0x6f441c837f0702 0x27cc3be86bb0a86 0xb0c33386e50e26 0x150c0de846d0482))) (q (q (w 0x600084fd0332 0x187c4c78a351219 0x31244658325054e 0x2ab4387862d058a) (w 0x20e41c085f70aee 0x6f437286f10a86 0x58e23682410cce 0x2cdc27285db02e1)) (q (w 0xcb416184a10256 0x1d5c338875b0a1e 0x1b941c0837f02c6 0x1d9c23682411072) (w 0x4ae3b88543037a 0x3ac3ab86710eb5 0x1dc4095816381ca 0x1a12000c7670002))))) (q (q (q (q (w 0x6bc1ab8751051e 0x1d9c03487571012 0x18443b88323037a 0x28c3ba818d0002) (w 0x1dc40b1875f0ee6 0x1d7c0c680010c22 0x28c3ba87730ece 0xa8c0ab873c8003)) (q (w 0x1dcc3ba80010ec2 0x65a080a30ebe 0x1dda051c5cb14f1 0x28c59f412b81aa) (w 0x17942fa40a38682 0x6000875c82af 0x231a0b1c3a70c4d 0x5c621f85770742))) (q (q (w 0x179c0c6ca370471 0x1bcc34641998b96 0x11b436186df0c56 0x211c2a8424186f2) (w 0x223c2e282bd0646 0x90434483790e1a 0x143c39f4241837a 0x167c3bb86e50ae6)) (q (w 0x223418f86ef03fe 0x1d6c1bc858d0646 0x9be236813501d6 0xde419186ef0d91) (w 0x1a5c39e42c38546 0x17dc2bb86d30e1e 0x9bc3b082a30586 0x2c941ec426f86f2)))) (q (q (q (w 0x1c343cb86c30942 0x1dd41d38c050e0e 0x9043b881ab04de 0x39407587570eb6) (w 0x4d62368379026a 0x90609a880d0ee5 0x4d43b9857d0145 0x43af875d0482)) (q (w 0x221c02f898e8147 0x171415382a50ace 0x263441783a70e26 0x25b454883750eea) (w 0x179c1a1823b04a2 0x1dcc2be846d14f2 0x3ac1208323026a 0x1d74051875f0eb6))) (q (q (w 0x16a45a340018002 0x28e30f8c5080bf 0x309209ac5890bdd 0x226c251423b8d8e) (w 0x94618883428483 0x642137c5d91031 0x2d2431f42c38546 0x116c048841c8687)) (q (w 0x232048c5890712 0x184c3ea408d81fa 0x32426e848488b7 0x32615988970642) (w 0x26f2190c7f5057d 0x12ec49044858046 0x16261568bce89bb 0x313a2d4c4b517f1)))))) (q (q (q (q (q (w 0x47c3cf45e1855a 0x184e1ee8ada8c23 0x204a129c29b04a5 0xf94218462b867e) (w 0x8e424b8417073a 0xc12a81d5055e 0x175424d8553157a 0xb6416985cf0bea)) (q (w 0x86a218c33f021a 0x1154129421b95b2 0xdd41d083e684a7 0x19de1a78be28aa7) (w 0x17cc2fb85e7076d 0x18c0aa43b7911a 0x16b62d686868d1b 0x1a63ab80690eed))) (q (q (w 0x2357c5cf05ed 0x1f9462346bb802e 0x2a32364c46d1006 0x303c1a486d7022a) (w 0x1c943ad434988da 0x1a43bb86bb09aa 0x123a366c7610ee2 0x1e5c3f484a10aa6)) (q (w 0xa3c1b486a30d4a 0x264c0d783230ea2 0x118c35d846d1012 0xd5c364875d098e) (w 0x152403482fb0a1e 0x1b3435d87610eee 0x8e42e585808aa7 0x9d443f8b0f1282)))) (q (q (q (w 0x1dcc1ee857d0b62 0x1b3435d84630aa6 0x1b263c1875c8aa7 0x1ddc17c850f0691) (w 0x1b243ab42f98d76 0x25fc079836a8693 0x2f0443f895b05e6 0x128c3bd81150eea)) (q (w 0xd2428782fb055a 0x1b5c324879705f2 0x1aec2368c0f0dc2 0x154c3b387610eee) (w 0xb440e7895685f3 0x21fa1a4c2ad1282 0x162439d83491782 0xbe43b9806905f6))) (q (q (w 0x1a63de87610d76 0xbe622b844f07f9 0x18042d8859f10fd 0x15540e8839b08ba) (w 0xdae2be85451522 0x249a22bc9a10acd 0x1d8409985e311b2 0x154e35d80691466)) (q (w 0xaa4144820900d5 0x1cf41b489a903be 0xe045e2834f11d6 0x1f7453c83230ee6) (w 0x1a5c35685e3091e 0x1b943f486ed0cda 0x28cc3b081330946 0x1ae23686bb00d2))))) (q (q (q (q (w 0x191c3d187cd0a6d 0x1dc423188eb0d2a 0x2b543ba81e109fe 0x178c3b3806b09e6) (w 0x1aec0348a330ec2 0xdac607877280d7 0x1dc437287750fd2 0x4cc2a984a30c52)) (q (w 0x28cc3b0846d090e 0x154e1e786bb00d2 0x1dd41d381e10ced 0x1ac2a984f315aa) (w 0x28cc3b085e308da 0x1d72034c6bb00d2 0x3222034c069002e 0x258c16887fb046a))) (q (q (w 0x1a62035c2fb0dce 0x200425442358542 0xfa414783a106d2 0xc8c0d780290ea2) (w 0x40c4bf893305aa 0xbec156875d00fe 0xd1c138820280ff 0x6bc265434785d6)) (q (w 0x132e147875107d3 0xdb2035c2ad00d5 0xd1c1fe445b88b6 0x171445a43478006) (w 0x199a1ebc12707ae 0x313411845538dde 0xdc41b682830512 0x3114355874d06ae)))) (q (q (q (w 0x1a43ab80e501be 0x10a22b3c4fd0eba 0xec30f8357140e 0x22e43ef86ad0f72) (w 0x13a419187050df6 0xb4c07480d711ba 0xbec26a82ad0eb6 0x13f403480cd08da)) (q (w 0x1ddc2b38001127a 0xfaa214c75d0ee2 0x8d44bf4567809e 0x28cc0ea8761060a) (w 0x323419f89e31456 0x10a403480cd0002 0x40348c8d163a 0x45454342358852))) (q (q (w 0x1d6c46484e912ba 0x11b417d84d5055a 0xc160008069019a 0x1c241a38aad0ee9) (w 0x1b943b381b703aa 0xa843d787eb05ae 0x15dc34c84ff0266 0x20b446c84770ff6)) (q (w 0x178c03480cd1456 0x419f87610ee6 0xd1e2148235060a 0xd1c3ad84e91591) (w 0x10a423683050ec2 0x9dc2774235846a 0x1e40b0430596ca 0x10a43eb823480f3)))))))))) (w 0x95420442358ee2 0x11dc2fb88cf0bce 0x1a3c823067e 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,98967321501781),(10,1333088032240345093),(11,11342110805),(13,515044718053547161499015979150),(26,1288081174635429895),(35,972895731106242695),(41,1261055727171215367),(47,1148544910854840492),(48,1261030437329993745),(52,5839167508),(53,9408866398924373819545),(54,21762140573662811898560516),(58,534855084371945943980223701127),(60,65287897906426778783719557),(63,168384721212175101446411419430807791991596216710840342),(68,110511187443849),(70,6936696433977102311557),(72,1031437028099858577),(73,1876132),(75,708130114515592900495888490500),(76,222105577119788),(81,2250741493062791380996),(85,7047444454062500708488),(88,12986944728738600427537),(90,7563957791726800871560),(91,1819630175345106985),(94,8412530502476195242009),(96,102265387180181),(100,619038331847659695132846284983),(101,8080475631340185878675),(105,1842018978516606982),(106,69825498415157),(115,16778641565),(119,25389360799403214108672004),(123,26297162171446432800768007),(132,127006881923171),(137,123709957578897),(140,1261038133911388179),(149,139644486778933),(150,32644797613767974375989252),(152,127008761307337),(154,16779092173),(166,571992982470421144289531928729),(168,828761848245624985),(171,15839486140),(177,38387195238940657974698025),(181,1860056471401062422),(182,101717107875892),(184,71636566447461446955114564),(187,127008761045158),(191,8043627195132965789829),(193,11806195456741235449877),(194,465527381693864558343302455483131960115204),(198,1040455771220271276),(200,1387155418031472669),(204,138004212932780),(220,11363433064927097757716),(224,17114456254),(230,30528513261094473547677716),(241,10920936384940078211079),(246,886453927976544622506294968326),(247,1387212592636002324),(258,1035927981732978822),(261,4685909891718528237593),(269,14295670941),(280,2250764014361342476316),(282,123156577312853),(285,4685878361574743728172),(286,175925887344677),(288,1400671166997872662),(289,572004987136565298),(290,13430833022658805334084),(291,1603336999258267693),(293,130855843766437),(295,101167217909933),(296,860291444757594268),(297,932340241695645832),(307,1441184869329002535),(311,1007677),(316,31133566480219647456485417),(322,283750966988161028),(325,15369535652),(349,227799103071384261606796066828),(353,1387155418165714973),(370,107605761594944103806959636),(373,127007486189734),(380,123709689569481),(383,33249260523596731722121289),(386,140203236565167),(391,126035017979635242799349786),(398,124258908332187),(399,140200417616029),(400,2287666510258040602644),(408,851279296895164548),(410,130855172620390),(417,10367493555622657843225),(419,1026920232118362260),(420,8449455563656272453782),(425,3320765255824324378668),(437,8523427210077767532725),(449,25390246441303524251942918),(450,1031448572972146821),(470,4685936913318104653886),(472,30830486416546749686530052),(475,1425565),(481,8302007728900203028615),(485,38219686411668413205998678092641648788),(486,77077507466587350813245574),(489,1387164214124453908),(491,31133049957879182753316889),(494,125909182521520),(497,11363649242107861958661),(500,123709554892945),(507,224306412503116),(509,1144037465621381325),(514,200118431785009),(517,1265544484197007380),(519,126034501605920164077404172),(525,1067447680156934276),(535,13209454080476299665487),(536,117110337872029),(549,3320778767723590647824),(550,3542180230654153293840),(555,1400676115538296870),(557,4685896367176086364180),(562,1013428676904353937),(571,14698324125),(578,108313439338637),(584,7748722306208515335563014614532116),(588,1031441426146336915),(601,71939425087195741988134951),(604,118211795656857),(612,138003005079700),(613,1013428673682219049),(616,6973698022810840277158),(618,100617461932185),(619,279256163923705876),(622,1040455223679312073),(644,140203236106409),(655,1148541064913273022),(660,4685968442362444505105),(669,12617892012),(670,1013431976446206112),(681,10957820880733260390441),(685,1130533264211607716),(688,1859772),(689,13208364209366677250121),(691,936859236700815369),(704,125909249466541),(708,1031424932129742981),(710,15503687863),(716,1765480330611507246),(723,140203236507855),(724,123709488275589),(726,1391671665398423588),(740,1126026365982359730),(751,15973458093),(752,140202632192179),(757,140202632265900),(770,15827761329388399509577),(776,46732935602201),(777,8302003223650905931952),(778,226501073223688),(779,216055242866692),(780,218254266122244),(781,3579091739243838603272),(782,213858904293420),(783,222652312633348),(784,224851335888900),(785,7748447747163028619411),(786,1878051627853185044),(787,38387195238940657773371433),(789,101167217746067),(790,3547445),(791,436899747228860438),(792,572008833883799603),(795,1040453574143418569),(796,3318031),(797,8296213658008639173179419511619590),(798,1720506457818873950),(801,3449113),(803,3514649),(804,3547417),(806,572008833749540902),(807,3350811),(808,3481959),(809,227806659927749087301724176396),(810,3547421),(811,3383583),(812,250092300902524074245352562710),(813,3514655),(814,3547423),(816,3252519),(820,3449129),(821,3481897),(822,3547433),(823,216057927548972),(824,123708548292761),(825,217707194990636),(826,216060075294796),(828,224854020571180),(831,167681563672652),(833,15384967400829044949012),(834,2287666510257906286612),(837,15237433991081509568534),(838,1261048029516038161),(840,4686022490505305563183),(843,3547447),(845,279245718563225617),(846,945824576877196547209141010476),(848,120411020501192),(854,3547457),(855,1130507972356915350),(856,30528992813381748808515604),(857,30226466255621554296102916),(858,3318109),(859,999917329072070806),(863,3449161),(864,3481929),(865,3514697),(866,1531274456948449348),(867,222657145061452),(869,217709342736460),(871,1148541614534860948),(872,391843407708160029),(873,13134568224770857803817),(874,13134536697925339521029),(876,8523368657784785150088),(877,115465033918161135642271766),(879,3514709),(881,15385039471619370270793),(885,1013428677173125280),(887,15385039458423552778281),(890,140202833862860),(892,1040455222470844551),(896,3514721),(897,1013427027636813958),(900,3416421),(901,3481957),(904,3383655),(906,3449191),(907,1013428677844263072),(908,1013430327178879136),(915,222853690697250034379311685678),(916,762589200042650530362150666244),(919,2089182),(921,8449581680390435315848),(922,68915560935102388437680265),(923,1031448023216103557),(924,125909249663177),(925,100615582834820),(926,170430141227058),(929,65289410679057909577621637),(930,115767265224433358701256726),(937,6678405983748827086872),(945,977365238222061640),(948,2548021),(951,139652338819167),(956,21475328055),(957,12618036868861838114889),(959,16779149373),(960,2892057),(961,1261048030589820948),(962,855785096552554646),(964,1720444882952806462),(965,1265563178176659478),(966,3468379737509561810952),(967,436896997308571656),(968,1540284404713701401),(969,11363577188362316300313),(970,9408812373322977894601),(971,3383639),(972,3383607),(973,2287643984011888607240),(974,2287643992258225815572),(976,130857387319462),(977,1261055728110739476),(978,9408668240540568223894),(979,8449626715836416032917),(980,1265563178176757782),(981,14631444681),(982,12655038443398636167190),(983,1540282755446104086),(984,138003206545556),(985,129756869337236),(986,1396163717401862197),(987,2089196),(988,3383679),(991,1013428127551529110),(992,7969952822025367494789),(993,1387154318519672857),(995,119307279958088),(996,119302649348120),(997,119307280056392),(999,972894631594729625),(1000,1071983720074371111),(1002,279256165802983444),(1003,2089189),(1004,38387490409365485067534399),(1006,2089148),(1007,3579091739247999860758),(1008,3137889),(1009,4685968444013859700798),(1011,101715093651496),(1012,3416405),(1013,631424981625926536411480662038),(1014,1040455773166575782),(1015,436900847075950640),(1016,176478126587984),(1017,3579091732649252192304),(1018,169878707732528),(1019,8523364151435908554902),(1020,972894631594926281),(1022,8191327264457543041159),(1023,1720444884831944759),(1026,140202632233142),(1027,972894631259349140),(1028,123708548317337),(1029,84122639433780),(1030,1876156),(1031,15839232179),(1032,3320765255823988736044),(1034,959370087072440467),(1035,968384434159108228),(1036,2048061),(1037,999919528296767638),(1038,3137879),(1039,8781614059370522738822),(1040,119998505593084561550655492),(1041,16778698909),(1042,68916741666347340694356100),(1043,105015844151461),(1044,3416373),(1046,1679548),(1049,25692699239112873404039188),(1051,119307279974472),(1052,30528992889958886600376340),(1053,3579051200253008257044),(1054,7969952819276588228755),(1055,846844688952788766475218501639),(1056,193520556802127),(1057,140200551833772),(1059,1540205),(1060,8449622213886123122823),(1061,1720444883154198590),(1062,15973785808),(1063,65289927250955564112724121),(1064,122060489244826),(1065,1531270607113969684),(1066,1126021967331434643),(1067,115465033918152339079282710),(1068,3210012724991399206937),(1069,64987179116064012466552977),(1070,1396185707164614694),(1071,27649359932),(1073,1040455769877504071),(1074,163281637965872),(1075,1017933926738911410),(1076,972890232944361608),(1077,972894631259349128),(1078,1387154318989631508),(1079,21475876912),(1080,3579091732649990455304),(1081,127006881996969),(1082,3579091732649990471688),(1083,17114710238),(1084,38387896242242555199545369),(1086,15839232187),(1087,12685058222),(1088,29058646064),(1089,828762948898160788),(1090,12618144956902162448454),(1092,175930383720496),(1093,1396149973036736550),(1094,12685000861),(1095,13134536697924198768681),(1096,4686022487209388245054),(1097,69827176439888),(1098,1603340847750471748),(1099,1126024165750956215),(1100,3514711),(1102,3579091739247999860806),(1103,10920927384338698674214),(1105,828762948898103429),(1106,1396185707164639270),(1107,1531278304836354068),(1108,124259512500402),(1109,12544222866021097578525),(1110,23689936956),(1111,436900847075967036),(1113,1400671166997774358),(1114,26297162157928486757777430),(1115,12544240884268099321929),(1117,846777897297813668),(1118,8781690619463803961513),(1119,99516809453716),(1120,153940822007828),(1121,15369781412),(1124,828761849185280148),(1125,11363577184513824161817),(1126,572003885611655193),(1127,103366241058964),(1128,71333560125763489279221905),(1129,125909249400996),(1130,11437445230550092947481),(1131,1720444882952634419),(1133,12544222866021097775172),(1135,846811137941312940441556729943),(1136,15975263202941212065817),(1138,69826371133488),(1139,1589840494832894014),(1140,279249566853939220),(1141,170430141227046),(1142,572017632124321840),(1143,17114710206),(1145,1955580071587468181512),(1146,1261048029516038149),(1147,1031448573777313925),(1148,1540278906014556182),(1149,1261037034399662085),(1150,10920927384338228887560),(1151,27917795388),(1152,3579091736498750930966),(1153,1031443076219117701),(1154,1126024165952250003),(1155,210015244730455),(1156,175925887311889),(1157,279253416688271382),(1161,15973589168),(1162,571987391796158472),(1163,7822122132367738052740),(1164,68010047252095123510665352),(1165,17047216301),(1166,117657945956485),(1167,77077544414117043620905126),(1169,972895730301067411),(1170,118209782145156),(1172,896317493198864519),(1173,38387490413869084560539692),(1174,15237474527328594370598),(1175,125907840344228),(1176,1071983720276615343),(1178,2924825),(1179,16778108989),(1180,828762948695810071),(1181,8523251547150365376687),(1184,16779092156),(1185,1022420481855627428),(1186,1022418282630906004),(1187,7342632904285098229892),(1188,137451437203630),(1189,8302021240249378193558),(1190,255041945254959779763485720598),(1191,139650796069038),(1192,8449437547608159715461),(1193,828762948898250902),(1194,67103352950441142543122578),(1195,9261094287951093137558),(1196,140202900865202),(1197,9371774752393350267028),(1199,13208332683068834390054),(1200,572024228724490262),(1201,1148521821177831605),(1202,1788082989398564889),(1203,130857387729094),(1205,8523409190730717003911),(1206,129757741613220),(1207,1482925),(1208,123709958062287),(1209,140202833805519),(1211,1396185707164639257),(1212,117112082432069),(1213,1720444882952609847),(1214,1819487788455018525),(1215,846777897163571333),(1216,3136320334185749331972),(1217,102762421323924269040902169),(1218,1265562078530797588),(1219,3394583752915957219336),(1220,3579051193653321211912),(1221,1032498819066746063026261762116),(1222,15384967400829514850324),(1223,31131979875570177766735876),(1224,17114579134),(1226,1787959290313760772),(1227,1130522268155822230),(1228,1261023840260128773),(1229,123709958037705),(1230,193520556793941),(1231,15090697706923012333576),(1233,1824027674583752780),(1234,572010485097603134),(1235,1531277205727518788),(1237,1396149973036507155),(1238,1585336894333083677),(1239,1585336894333083733),(1240,153937332346899),(1241,38386973864503724162400276),(1242,1148540514956067020),(1243,1396161518378606614),(1244,1783495277937418316),(1247,4685896367176019271718),(1248,13208332681418425950249),(1249,1720444884026662967),(1250,38386973864499874327928857),(1251,972894631594729629),(1252,972894631594729605),(1253,69825498578992),(1254,1823973793681547270),(1255,14094708658021262041135),(1256,99135643833552435346219033),(1257,1400689310483333182),(1258,1261048030589820950),(1259,1724930338490368022),(1260,13023973324872827199510),(1261,968391031967522964),(1262,1720444884831576111),(1263,1720444882952527919),(1264,532378595771699729860166623240),(1266,1585320400853245969),(1268,490941842843090993),(1269,3579091732646768836616),(1270,200118431744049),(1271,131404324577447),(1272,1396146124343336982),(1274,981902929958609095),(1275,841829755485587614731245502468),(1276,1603340847884836932),(1277,389298648012074461388361259449365779496964),(1278,14610258205025279508553),(1279,279256165937201174),(1280,3431477246561202905094),(1281,230284051016056423103342886916),(1282,118211795820692),(1283,210015244501051),(1285,5801467373239612149856074912153618),(1286,1071983720075550921),(1287,118211795779732),(1288,38386973864497125549072406),(1290,14094897809210108289103),(1291,108312969494662),(1292,1040449725718405270),(1293,140203236311206),(1294,14094897809208564785231),(1295,968391031027835037),(1296,1720480069539807326),(1297,1783486482179801134),(1298,21475221521),(1299,1720444884026376251),(1300,17114603727),(1301,17114243245),(1302,45641635600347819841929271),(1303,1837529677708247086),(1304,194065480204296),(1305,17114259637),(1306,222105241526313),(1307,127008761110703),(1308,572024229194088508),(1309,2693503884329522348057),(1310,972891882211819653),(1311,7969961829224622252167),(1312,118761551470739),(1313,68916741666351189388239046),(1314,1148536116775297159),(1315,4686022485557973049373),(1316,25703202876),(1317,7969952822025031950483),(1319,8191327264457543311495),(1320,8523395679932774531204),(1321,7564011834922329342097),(1322,2089165),(1323,12987985061900918005828),(1324,13209309965288424849455),(1325,170427993702425),(1326,170429872791577),(1327,1067478469435760772),(1328,1288081174165659662),(1329,1396172513025081391),(1330,1612345298024800335),(1331,175925887344657),(1332,193520556703823),(1334,1148538315999994054),(1335,140203236540614),(1336,12544240884268098854917),(1338,1585320401457192977),(1339,175930383761463),(1340,2048229),(1342,125908041703600),(1343,31133418946813199999639560),(1344,1540298698834763798),(1345,1603411766250586180),(1348,68916630855267512113897604),(1349,120410819035284),(1351,193520556761168),(1352,129757876101284),(1353,572010484829126678),(1354,129757876101316),(1355,972895731307823254),(1356,12618036868861838041110),(1357,490941842641748005),(1358,1842020078028251140),(1359,6936816844380297962602180143947780),(1360,33249260510085932839911446),(1363,123709488275604),(1365,129757473218736),(1366,1603340847884836900),(1367,3579091739248268337174),(1368,123709555318944),(1369,1126026915805282482),(1370,29319587400947447055491097),(1371,118761551708293),(1372,3394583752915957235732),(1373,3579051193653321211926),(1376,21475287088),(1377,11843246591219194896409),(1378,12655038445049581330454),(1381,1013427028241064089),(1382,123709958054089),(1383,972894630990553221),(1384,129756131041456),(1386,140204511650014),(1387,8449559153044570308740),(1390,2924853),(1391,972895731106570390),(1392,4685909895569302020121),(1393,1873523836016951304),(1394,12617996332616565071891),(1395,175926021529617),(1396,27649343543),(1397,1914069978505052168),(1398,1720444884832075831),(1399,999917878962176135),(1400,2547999),(1401,423368604898246681),(1402,1396185707164639254),(1403,130305551278212),(1404,1261048029516054545),(1405,1950128461331185702),(1406,14314894102872073764880),(1407,118211795853513),(1408,972894631594533017),(1409,118211795460249),(1410,972891332455989384),(1411,1728700),(1412,123709756727450),(1413,968373436022988947),(1414,118761551200403),(1415,15369470139),(1416,1071986467646464175),(1417,1933523),(1418,1071983719337238694),(1419,1040449724912705683),(1420,4624924240484863793642370216673428),(1421,15369412765),(1423,1400666216913584157),(1424,193520556802135),(1425,1013428676904648840),(1429,7859141737249454194841),(1430,7969880750134456926341),(1431,1441203012210237461),(1432,1441185969645887505),(1437,129757875609757),(1441,129754050429085),(1442,1842018980395655174),(1444,15237433991081979469849),(1445,16778780846),(1449,31133566520765789206003734),(1450,193522570109020),(1452,1860056471401291838),(1453,1603411766250586148),(1454,4685909894469320687636),(1456,950360688592978068),(1457,101717040627753),(1458,17114652862),(1459,193528073035870),(1460,1071983720276877513),(1462,68916741666347340694462600),(1463,1031441426750709908),(1464,1950091627557437476),(1465,892989),(1467,1013427026764439700),(1468,123709555335328),(1469,21475876924),(1471,123709353959584),(1472,945892588104301574292467490895),(1473,954875284611965093),(1474,15101173936),(1475,905303798645293096),(1476,1837521980522930254),(1477,13134545706772720951337),(1479,12618036865013211799574),(1480,123709488275652),(1481,1396185709312139302),(1482,1720444884026613847),(1483,14094852773213029195801),(1484,11363577188362718978073),(1485,124808865546388),(1486,153937466564616),(1487,193520556818509),(1488,86321931657350),(1490,15054128484548451450958),(1492,191870819483724),(1493,28110846098320300186370076),(1495,3800452665382795665449),(1498,999917878961954963),(1500,11363649242107862130708),(1501,828759099802173573),(1502,1933491),(1504,824258249356419222),(1507,103915929854108),(1510,1648378493358686257),(1512,32989040230422),(1513,27203967239142594794635270),(1514,117111478493317),(1515,959382182505652357),(1516,7859159753297432559769),(1517,13134536681430517702697),(1519,10920927384338698674184),(1520,7932928714643804045465),(1522,7969822190145161552008),(1524,65289853400915678338285701),(1525,56829324605287432133439569433671221335),(1526,954875284611965077),(1528,15385134050510213890067),(1530,15384967400829514850329),(1531,65287787225962336325009542),(1533,423386199433322521),(1534,224854221955118),(1535,124826276812127629019258942),(1536,7933036810931807658129),(1537,14610393324560448962604),(1538,107598198429891477224464425),(1539,423386198426460168),(1540,10920801280799883427865),(1541,4685968444013389733913),(1542,11363649245956354228265),(1543,12544240880419607224340),(1544,1396149973305188390),(1545,126034243319974085320417305),(1546,12618144960200965808201),(1547,7261357683376656186071449692422148),(1548,2140043011473245519876),(1549,1333121018059104264),(1550,1480737233094692327419541605974025),(1551,143617668984422448746939432964),(1552,1585320400853270605),(1553,30829748429675369062522886),(1554,222109872152620),(1555,1612356293946564646),(1556,1540401503373287479),(1558,1612345298024652847),(1560,792310944914547797315796959249),(1561,14647097629632178044934),(1563,140203236507823),(1564,732949363068065805943653335046),(1566,14094375425188773609566),(1567,1783457341564633129),(1569,1040455772025577607),(1572,1387137825308483604),(1576,222105442885678),(1579,1603338098971279396),(1586,153937466564628),(1587,12483698857),(1588,1261055727976554521),(1591,2089133),(1593,1387164214124494893),(1597,68010047270111171421732997),(1598,1603411766250340388),(1606,85772108210197),(1609,15033163863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2745293,get4 s2745293 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2745293 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e4a07bc05701ed 0x90628781330482 0x16e2204c1e11299 0x3341a3442984e6) (w 0x28021a3c00100d2 0xd3c3f586590a1a 0x11b41bc80f70266 0x178c3ad87730eba)) (q (w 0x3234000806b0ec2 0xec207bc069068e 0x12940ef81e10a1a 0x1e643cb88eb0946) (w 0xd3c19183690d46 0x1f2c09984cb0fba 0x8d4292846d01ee 0x1d6c06b80e90eba))) (q (q (w 0x3234000806b0ec2 0x256a035c069068e 0x454099876105f6 0x1f2c28783570cb2) (w 0x1dcc11a8525019a 0xd1c646875b0002 0x3de035877700d2 0x2c640ea811500fd)) (q (w 0xbec15682d51192 0x1296197836880ff 0x1bb430c86ad0ce6 0xaa425181df03b6) (w 0x1d8412181330482 0x132c287835700fe 0x334236876708c6 0x3234000875d046a)))) (q (q (q (w 0xd1c3ad80d701d2 0x3dc035877700d2 0xab439a816480ff 0x454099876105f6) (w 0x1fc28783570cb2 0x43b980cd01ee 0x1a41a38c8d0eb6 0x68a035c06b0eee)) (q (w 0x1e6432d86a30306 0x26c1d8407f8d2a 0x1e5c3a881a70952 0x202435181af0cae) (w 0x1864339832f06d2 0x77c0f081db0552 0x132c03f8b930e7a 0x4cc28787670eba))) (q (q (w 0x4844b0407f86ba 0x208c3ee85d90eee 0x3234072875f067e 0x26e034846d0eae) (w 0xbec13a887f0691 0x118c3b085b10e76 0x1f2c03f83dd0e6e 0x1d6c2be85250ece)) (q (w 0x1fe3eb87771636 0x232439d895714f1 0x3de17d82ad0b12 0x3dc3b081e10481) (w 0x1fc1e7836b0eea 0x3a406b87d70eee 0x11b42438b1b0eb6 0x1d7411a8069019a))))) (q (q (q (q (w 0x6000809b00d6 0x1e643cb8643107d 0x298a034c6a30d4e 0x1ae1a8859313a6) (w 0x17c2000c0170001 0x166c42185850bbe 0xe6a00bc5e316ca 0xbc203fc3e10822)) (q (w 0x3940a7409b8ba6 0x2d94284884281af 0xbdc1a2860281d3 0x15c42b985d30b1e) (w 0x221425183a1022a 0x3de27e87970f72 0x14ea051c0ed0145 0xcb406a418390fe))) (q (q (w 0x8d61ab845a83bf 0x90663281210f51 0x1e242fd8a150fb1 0x16fc382874f173e) (w 0xd1e0de88f28487 0x6f4414870905c9 0x46c3d4814e85cb 0x1e2c0a7434988ea)) (q (w 0xec6141881086d7 0x53a1f0c0f91619 0x13fc09085310f02 0x12a6012849c88db) (w 0x11921ccc39911ee 0x143c54044658982 0x43b544cb920e 0x2eec12a81d689df)))) (q (q (q (w 0x171c12042558442 0x9cc11c42bf857e 0x17943fc83fc8a13 0x20a415f450d8b9a) (w 0x1dda15fc14f0c82 0x3a4191853b96f6 0x241c3bb40e98b1a 0x177e2f987dd0bb2)) (q (w 0x178c30684f3057d 0x2dec26b8777068a 0x1ee435585df0646 0x484632863f0c8e) (w 0x2d6431f45f18ebe 0xd5c2878c650482 0x15cc3d088de8c03 0x1e242fd83450b1e))) (q (q (w 0x1e5c27e80f70b7e 0xc9c4be40f78f72 0x160c58987f88c1b 0x3de0fd80f68c53) (w 0xd142ba85d305dd 0x1b6c3c483a10b1e 0x1e5c3dc84a3094e 0x17c62f887568cb3)) (q (w 0xb1233bc0f90011 0x216211ec32b047a 0xedc3ac4699869e 0x2e1235dc1fb03ee) (w 0x15bc2ce83fd18ce 0x1b262e585e70bca 0x173c2ec863d17d5 0x1e5c3dc8a210b96)))))) (q (q (q (q (q (w 0x1ee4265463d8bb2 0x11ec29146cd8f2e 0x13044cd82eb092e 0x163c1d088bc85d7) (w 0x1e5c3dc8b97094e 0x1a8c5bd45238242 0xc8c1a083390a46 0x1aec3ad86c90be6)) (q (w 0x143c3b885f101ba 0x148e1c983fc8683 0x4845ce86590c7d 0x1b9e0ff83b68d93) (w 0xbac3b380670d91 0x1d843ae83b703fe 0x143c3ad85f9093e 0x17c406680dd060e))) (q (q (w 0x43b583410ee2 0x15f4149825485d7 0xc0c59d83b70d76 0x1a8c07442558eb2) (w 0x17c406e825501ee 0x48432c40e985d6 0x1e8421482ee81ef 0x3dc37d8531087e)) (q (w 0x1d6c37383b70b3e 0x37407483070ec2 0x3a617584fd0be2 0x1b6c410842b1445) (w 0xea43c640f7894e 0xd540c2425580aa 0x2a7c2398b951096 0x9520c2c4fd0882)))) (q (q (q (w 0x3a43af4255824a 0x128c136878881d3 0x132a07bc0f70db6 0x1a5c3a786951132) (w 0x3a43af812715ea 0x1e5c3dc80f681d3 0x28d2136c61501ef 0xbae1b9836d0696)) (q (w 0x39a181c47b0a45 0x17e2f18c6f00be 0x126a073c31f1059 0xc8c5744307870e) (w 0x13cc2f987611692 0x2d9456a805f068a 0x3a43bb875b0bc6 0x1a6202fc5f101ba))) (q (q (w 0x1d7a074c7dd0646 0x7c056434180be 0x128a00fc39d0046 0x10a628380ad88e6) (w 0x2e7c29889ad13f9 0x17c62e382bc8a0f 0x12821a0c3410ead 0x10f402644a190c6)) (q (w 0x180a026c3c50aea 0xff21e2c7890942 0x14fc5bc86a108ba 0x53221ec4c31012) (w 0xbf421e858d09a2 0x30343b9414d83f6 0x53453c84a18eba 0x241c46b87610bb2))))) (q (q (q (q (w 0x1e643dc88290f6a 0xcb41b686a30d4a 0x1ddc3ad83570a1e 0xd0421e81ab093e) (w 0x1bbc0668978829b 0x19e451744d185ca 0x1d7c0a687708aeb 0x16361ce8494829b)) (q (w 0x536000814d0ed5 0x303230ac7f51819 0xc8c60646bb8546 0x178c3eb85f30ee6) (w 0x1b2600b87610546 0xa0411181f71695 0x178c15e8369036e 0x1d841518b65068a))) (q (q (w 0x1d740438819002e 0x1e6441486a30d92 0x4cc15182df0d1e 0x2d941a280170ec2) (w 0x303200bc5e30ece 0x1dcc2bb81bd0b5a 0x12522d6c7d70f6e 0x78434546c988f6)) (q (w 0x33423584968d17 0x18fc44c8c650946 0xd3c52d8b490d2a 0x128e151812709fe) (w 0x90432088290f85 0x2d2a120c0dd18d2 0x10d42dc46db8bc6 0xda4350828107fa)))) (q (q (q (w 0x1e6400b86a3079e 0x206425187b50eae 0x2b545b283450b36 0x1b6a00bca550bc6) (w 0x1bc63b084a386c6 0x1d82345c1330d15 0xc4c4ac46f3975e 0x1dcc2e382fe8627)) (q (w 0x23bc2c787d70b5a 0x1bcc18f8bc70db6 0x178c40c82b70eba 0x1cf217fc77509fe) (w 0x16b615181331166 0x31bc2a383130471 0x1b6c28f847b0fae 0x16b43b0831f178e))) (q (q (w 0xadc24f8775074e 0x21cc41484a08627 0xd941d0868f060a 0xb6c15185ad0f6a) (w 0xc443788b65068a 0xd962f1881916ca 0x19f453080a70521 0x196c1b48b9d18e6)) (q (w 0x1a8c31f86810c2e 0x4b45a483af0d2a 0xa8c1a785ad0f6a 0x1d8412e87730aee) (w 0xc7c1db87d70f6e 0x90406880e10eb6 0xc4c3e48121057e 0x206400083650eea))))))) (q (q (q (q (q (q (w 0x149427f85f30bc6 0x18e451a40a78bc6 0x5bc2168037013a 0xa3c0d181a7094e) (w 0x1a541b4865b1132 0x78434588eb0d46 0x30a201bc34f0266 0x2aa189c7990f2e)) (q (w 0x126c0ad815d090a 0x1f3a1b2c47b0d42 0x247c00d85d102b6 0x1f3a0adc437086a) (w 0xff423d8365098a 0x28ac52a821b02b6 0x9dc13985e315aa 0x56e0838b6504f6))) (q (q (w 0x297c01489450add 0x41c3e7849b098a 0xd942e8856e86cb 0x9dc18285a302b6) (w 0x1d9a0adc7b716ca 0x54c00d806708ce 0x1d440ad87570366 0x9cc13d8369051e)) (q (w 0x97401b877516ca 0x1494191833710fe 0x295410d875b09fe 0x1a8c1a781331456) (w 0x1d843ae83130c7e 0x1d9a01bc7dd1466 0x16da0adc75100c6 0x2bca139c585049a)))) (q (q (q (w 0x2ee205cc2ab0172 0x545dc42778d02 0x2ab4387866d0c5a 0x78415181bd025a) (w 0x30342e38884802b 0x1c3c383862d0f2e 0x76408a8b52825b 0x30321b2c2ef05e2)) (q (w 0x561518015126e 0x374205c40b02a9 0x170c22b442d865a 0xf5c2e388b505c2) (w 0x126c1ba86d285c3 0x17ba1ebc5cd0aee 0x30342e685c516b6 0x10d60de870909a2))) (q (q (w 0xc8c2fb83d70be5 0x1c2417280cd086a 0x115e08a86ae87af 0x2b52242cadd0589) (w 0x20a41eb44a18a26 0x1d441ab8b3087af 0x2e72268c43d035e 0x257a289c76700ce)) (q (w 0x23543ba451f83c2 0xa459545ad8f32 0x12ca31cc2fb1512 0x12ce09982e303b2) (w 0x10dc25986390ec1 0x114c2d287990a6e 0xd5c26883fd0d46 0x11ec19185830eee))))) (q (q (q (q (w 0x1b3c24e85d50ba2 0x130c5658b770f66 0x25bc0c1875d020e 0x12ce04f80ae886f) (w 0xdf60df837d0a9d 0x1c44253893912bd 0x1632268c3a70f2e 0x49c170458d956e)) (q (w 0xb8231cc1e105c3 0x442345c1e1074e 0x1a2c3b346db817e 0x2d2431f8b9c8de3) (w 0x10b60de842c8de7 0xd0e1a7834318c9 0x2e3a28cc5190b4d 0x169e099873d0b8e))) (q (q (w 0x301a389c96f0305 0xc8c3ee47258a1e 0x2dc12e860c8e5b 0x138c363896f0306) (w 0x14c42968b9f0882 0x2de30680b68307 0x1cc622284eb0a65 0xd3439ac28306e1)) (q (w 0x33426440b7816e 0x215a172c2e50bde 0xd7409987ad0e8a 0x1cf62a1842e869b) (w 0x2f5a39fc6fb1641 0xd5439a4741871e 0x25b4167849a8e6b 0x1d6614a82388e8b)))) (q (q (q (w 0x1d961c684c50929 0x26623becba909e1 0x16c47d478180b6 0x1e5c5c0853080b7) (w 0xa241b947878f72 0x13ac501478b865e 0xd7c301479f89c6 0x19d4134859886bf)) (q (w 0x18822b1c56312be 0x15522ccc0e101a2 0x215a208c4130822 0xbda33ac7970f72) (w 0x26e2e9809b042a 0x2e6c2fa80cd03dd 0x16fc3bd41ef8b96 0x1ee43cb89070a1e))) (q (q (w 0x1dee30f860c842b 0x25b2314c4c10c51 0x273430647a986ea 0xfc402183e68f6b) (w 0x1eee4db8b8e8f6f 0x1ef6287813302d5 0x129a3e2c10f0011 0x2b92092c125075e)) (q (w 0x23d430f447588ea 0x8dc38947cb939a 0x18b42f18014846f 0x147c0b1871b0eee) (w 0x1dcc3ae87750ebe 0x1f7200ac7710ece 0xd1422b416385fe 0x2ffc40c84a703b2)))))) (q (q (q (q (q (w 0x1c1c0968797125a 0x241a096c4ff074e 0x17bc17285d90e8e 0x153c55683750aee) (w 0x1d840b18777025a 0x1d743ba81bd0a86 0x1dc43b387730ebe 0x187433d4015802a)) (q (w 0x138c44e412d8522 0x36c54e83f708e6 0xa3c0328ae282c7 0x1dcc3a881bd07ae) (w 0x10f40d7875d05cb 0x144a00ac0150eae 0x1d743b983d70c82 0x563af8767002a))) (q (q (w 0xd94268834510bd 0xbec156897f0646 0x13f431387611512 0x1dcc3ab80370eee) (w 0x543ae83a70ee2 0x1ee41be818485ff 0x190431f87090f2e 0x1e3408d816302aa)) (q (w 0x1ddc43a8441088a 0x18e43b08a3309fe 0x1d743ad854300ce 0x86c1d387710ee6) (w 0x46e3ba82ff002a 0x49c43c8ac51501 0xd2c408416389fa 0x46e08d8766830b)))) (q (q (q (w 0x46c00a84370ead 0x28cc39287768237 0x46c03386f10ec2 0x1dd41d3875d002a) (w 0x29c00b40158ece 0x5e5b284a30ec2 0x10d2053c4fd0699 0x1c1437e811b8c5a)) (q (w 0xf442a98c3885ff 0x1b921bec1bd0752 0x90a08dc6ed0236 0xdf21d4c5c716e2) (w 0x46c1d4888507aa 0x26b429885070cc2 0xcb427e81bd05fe 0xbfc31e88188237))) (q (q (w 0x7c24d42ff8df6 0xff440c80a10b9a 0x6a42db858301aa 0x2eac3a884cf052a) (w 0x14b421f84410892 0x167c17f8531173e 0x1d6c08086e7076e 0x13f42af80010236)) (q (w 0xd043af80a70ec2 0x5c3bb87670ee6 0x5e3ae875f002a 0x1ee41b6826f0ffd) (w 0xd4438286fb0d5a 0x1a741ea8c1a803f 0x1e5c3dc8669110a 0x1a9c35682430882))))) (q (q (q (q (w 0x26b42988b9f0d46 0x1c4c12e801f0306 0x7e10d875b09fa 0x4541ab80f710bd) (w 0x2c169895b0646 0x1ddc0838a8905f6 0x36c13640a7855a 0x1d5c03381210c02)) (q (w 0x13f400f8761014e 0x1dcc2af80370eee 0x5c10d875b0eba 0x5e3b88767002a) (w 0x1dda00fc60d06d9 0x2ac3a8403786ae 0x1ef435140a78892 0x10dc172875e8157))) (q (q (w 0x3de3ae843d035e 0x2dec3b08a330eed 0x1aac2ef83230ef2 0x144c31f86470f72) (w 0x3dc1a087570eba 0x5600b80150ece 0x1d8200bc50f0699 0x4fc3fb40f78da2)) (q (w 0x1ac42e388388237 0x25420c1c1bd06f2 0x16744b34243821e 0x9be51e800884db) (w 0x1232172c3570c05 0x16ac12542ff90da 0x8ce11983f908b2 0x307a1a6c5030a5d)))) (q (q (q (w 0x103404541db83b6 0x15b402582028117 0x64c0bd42038ade 0x206c2f980c5062a) (w 0x1db458485390bca 0x2c7c57a40c58002 0x3020bdc7610546 0x11ec24b84df062a)) (q (w 0x17942f9876b0bca 0xbda060c0c50a72 0xde44fc404b8096 0x293c5da826e818b) (w 0x145425d844f076a 0x123c2bb88948327 0xc563f487090bee 0x17ba1bec5110181))) (q (q (w 0x136429043a9932e 0x124a1ebc4b1095e 0x192407181550026 0x103637e87e90e0a) (w 0x10d60a9800f029d 0xb860f583af05c1 0xc45308af111d5 0x145c4c84031805a)) (q (w 0x55401789f6886f 0x2602227ca71029e 0x124c246802f0026 0x112a22bc14f02aa) (w 0x21941094287850e 0x2e3a109c28f00ca 0x18fc41487970f86 0x134606e814f0c82)))))))) (q (q (q (q (q (q (q (w 0x13660c185c3181d 0x2c5c25f804704dd 0x15f454840478776 0x29941d283d884df) (w 0x140e2f1894089bf 0x289a28fc0d91865 0x39426c454f86b2 0x154e423854a89b3)) (q (w 0x2bba2efc51515dd 0x4ec00446018a22 0x189e06886168277 0x18e62a18c2d14b1) (w 0x12a231ec3c104d9 0x15fc2aa44a98052 0x13ec22089008cc3 0x15401c815289f7))) (q (q (w 0x19ee23e8a4a8073 0x154a368c76f0a59 0x2fd424783230b86 0x206a2a9c7e90e12) (w 0xa8c3ea46e58a22 0x276429746e786a2 0x1c965a4873e8de3 0x1cfe27987f106d9)) (q (w 0x125a3b7c9d916cd 0x91460747bd8db6 0xf6a122c7e90e12 0xaa40ed47c38756) (w 0x15fe2bf8a9483b7 0x1f3602e80550c31 0xfb2172c50505c9 0xfe41fd47d3942e)))) (q (q (q (w 0x168428e887687f7 0x1f661bb88da8b43 0xf641ef80330765 0x1f961e384ae8fb7) (w 0x1fae15a814105e5 0x141a3f8c13d095d 0x110453447f59372 0x20061a88ae68ff7)) (q (w 0x18b4075886d1155 0x200e37e87e90e0a 0x1f4a313c0e10c4d 0x1f4e25f8b170776) (w 0x14223c3c4fd0f0d 0x15e2126c311049a 0xa12284c61d0e3a 0x1862142c117023a))) (q (q (w 0x11922bcc117023a 0x170c3584465835a 0xefe1df8c428e3b 0xab416982e90c45) (w 0x24c413e82f685d3 0x1ce41e4462383fe 0x15c421c881387fa 0x120c24080070a8a)) (q (w 0xc4417382d29033 0x4c41fe42e7855a 0x155c20b839b0623 0x3243c282c90ab2) (w 0x11f42e680050a8a 0x1624180c70902 0x1417388190add 0x204a002c5450186))))) (q (q (q (q (w 0x15bc17b84390282 0xc6c2f680070ae2 0x151415680050bae 0x155c20b8310800f) (w 0x1e1416687a70ab2 0x1c17480fb017e 0xc7418b85ed0636 0xab42a280050bae)) (q (w 0x7fc2c08238800b 0x234a003c0050a8a 0x188c1798239059a 0x1c00282ad017e) (w 0x95c16b40c38a8a 0x8e2063c1cf0aae 0x1c06180c702ee 0x161568545000a))) (q (q (w 0x7441c287a712a1 0x21fc0cc85f2800f 0x8042b880490c46 0x242a28581055a) (w 0xb5a064c0050187 0x24743d3862310fe 0x151406481d1070a 0x30a064c2fb055a)) (q (w 0xab42a280c9000e 0xefc0044007800a 0x31c2ac80270f4e 0x141568545039e) (w 0x148c33083fc8187 0xbdc18d85d708f6 0xab42b583c90092 0x151451b85810472)))) (q (q (q (w 0x22063c59d000e 0x95e10080c983a2 0x95c173c8f70011 0x31c2b882578402) (w 0x31e0038545000a 0xb9e00481d105cd 0x142a282570add 0xe140044007800e)) (q (w 0x151400380c7077e 0x141734007800a 0xf1c62140c78a8a 0xe5c2ce83fc84af) (w 0x3242ac42e78012 0x30c11c886705ce 0xab42b8856d03fe 0x1c12b80c7000a))) (q (q (w 0x219c0c640c98a8a 0x7442ac839707fa 0x1415680c30012 0xf042a28257018e) (w 0x22a2002c0070192 0xcf416b400788fe 0x1e944ad40c3839e 0x1db2063c2ad1192)) (q (w 0x209a064c76b0002 0x3ec3e2418d8566 0x1e04029861884af 0x22e124808a85cf) (w 0x1fe2046c1a90119 0x11fc30042498982 0xc6e1d184fa85d3 0x2eaa18ec7450bed)))))) (q (q (q (q (q (w 0x13fc39243a38806 0xf1e56f83ca877f 0x154a143c2870e4d 0xe242bf43cb81ca) (w 0x15bc13882028807 0x17a425042038b6a 0x32e15a80ca84e3 0x159a20bc8430bd5)) (q (w 0x1114610443986ea 0x188406981188907 0x4664cf805d00aa 0xc26185830905bd) (w 0x2bb2185c5450fd9 0x80a250c3511492 0x15b40e881cb00fe 0x80e54a8a910a8a))) (q (q (w 0x190227dc51512e1 0x1f343e145538796 0x11c426f86cb1302 0x19c379456788de) (w 0x1714470456f869e 0x6f426c81830dc2 0x73441944d981ca 0x19243828786839b)) (q (w 0x9fc05745718c7e 0x15fe324896484ff 0x28322ebc3bb1801 0x11c45e945af8b5e) (w 0x11be249848d08de 0x186a2f5c2ad05e5 0x49c03445ed80ce 0x1e5c47c82de80d3)))) (q (q (q (w 0xa6c3ac46018f32 0xd5c28288908537 0xef40428bf68c37 0x1aac38087868c47) (w 0x4641fb46618d46 0x13d4239889c8de7 0x54c08e80d288e7 0xfdc36587cd02aa)) (q (w 0x110429847259362 0x120c3fd87248e4f 0x3f403c4725933a 0x97c132856880f3) (w 0x129e09084a68e8b 0xc8212cc2590835 0xc8607582a3065a 0xba617485df07f9))) (q (q (w 0x1c6220dc5450b01 0xd641874581896a 0x31a187c5dd0552 0x1ebc4ff435985f6) (w 0x26d22efcac509fa 0x4f43f2451d8a3a 0x76e15581da8e33 0xaae15682fb1655)) (q (w 0x22423acc9951371 0x1e1e27e87df0b7e 0x17a428d8855102d 0xf9e1dc83e68f4f) (w 0x2fc2227c841089d 0xeec51e47af854e 0x248c37289f48f87 0x201a3e2c4bb0282))))) (q (q (q (q (w 0x25243af47df8982 0x13e627c83f68fcb 0x2e623f6cb9f0ef9 0x314417547f9864a) (w 0xe5c1fe42eb8e6a 0x11d623a82e6872f 0x190222fc45f0a7d 0x1a2218ac155062a)) (q (w 0x2f43af46058c0a 0x60c2e181cc817b 0x15ca0c1c379037a 0xb5a0e6c59d0782) (w 0x1ac21e0c2b101f6 0x222cec2a3037a 0x1be0b0807900de 0x2f4203cc4f50159))) (q (q (w 0x4bc05140ad8266 0x18b457a82bd0582 0xb8a051c2a30d2e 0x125a0edc2df03b6) (w 0xb1c2fa42c188f6 0xb1e2f2847b1566 0x28f2358c57d1529 0xd443c342f985f2)) (q (w 0x43c2548b609027 0x49c40948199392 0x117e0d6845e9027 0x54a40dc4410fc5) (w 0x138c5574821823e 0x2cbc0a744f589ea 0x20ae473852c904f 0xf2a227c4e9089d)))) (q (q (q (w 0x1c7441943cb86f2 0x20be2ca87e28e3b 0x70c38e48318882 0x1c7619287d48387) (w 0x47c282835d1421 0x25dc3b48bb88fab 0x1d3c34b89768ed3 0x20e661188a4906b)) (q (w 0x20fe07286410d19 0x222a420c5230929 0x20d44e148458d2e 0x20f625b883c906b) (w 0x1332423c97f0ebd 0x1d2183c497060e 0x137417c4075876a 0x436086875e90ab))) (q (q (w 0x2a5229bc45d0a6d 0x182a42bc57d0a46 0x1d7a305c5a31622 0xac43af40ff81fe) (w 0x21665ff885e8563 0x28623ecc7e90fb1 0xcec3af485f827a 0x7160e2875e8677)) (q (w 0x1d7a168c2d10ebd 0x1e143af42d585aa 0xb4e169875e8f0b 0x1d7a083c1070ebd) (w 0xb643af42d785ae 0x44615b811085b3 0x1d7a079c0f30ebd 0x40c3af40fb81f6))))))) (q (q (q (q (q (q (w 0xb2e165875e8207 0x1d7a087c10f0ebd 0x7243af42cd859a 0xbee17d875e8393) (w 0x1d7a156c2ad0ebd 0xcdc3af42af855e 0x72e0e5875e866f 0x1d7a0e7c1cf0ebd)) (q (w 0xadc18041d183a2 0x74e15b81d28603 0x1d7a0ebc2b703ad 0xb3c3af42c98592) (w 0xcfe19f875e859f 0x1d7a19ec33d0ebd 0x22ec3af47cf8f9e 0x218e451875e90c3))) (q (q (w 0x1d7a127c24f0ebd 0x21fc3af48659192 0x21ce4ad875e90db 0x1d7a43cc9630ebd) (w 0x250c3af487b92a6 0x22164a2875e90ff 0x1d7a443c9c70ebd 0x29043af48959316)) (q (w 0x1f063e0875e9133 0x1d7a44dc8cf0ebd 0x208c3af48a193de 0x228e565875e9047) (w 0x1d7a452cb0b0ebd 0xadc56b44b98972 0x220e441875e9153 0x1d7a455c96f0ebd)))) (q (q (q (w 0x11dc3af48b19636 0x86e10d875e88ef 0x1d7a459cbd70ebd 0x16243af48b59782) (w 0x22e615b8bc68b13 0x1d7a45dc9570ebd 0x22fc3af44d589aa 0x17862f0875e917b)) (q (w 0x1d7a3a9c7530ebd 0x28cc3af415182a2 0x10c6218875e917f 0x1d7a315c62b0ebd) (w 0xadc02f4385870a 0x94615b825080bf 0x1d7a0a6c2b70299 0x8dc3af431d863a))) (q (q (w 0x1c4e389875e846f 0x1b6a1a0c2b70681 0x2f643af46db856e 0xcc615b8330918b) (w 0x1d7a33dc67b0ebd 0xadc3de4815902a 0x31e063875e856f 0x1d7a061c0c30ebd)) (q (w 0x90c3af425784ae 0x16002875e8487 0x1d7a101c2030ebd 0x287c3af45eb8bd6) (w 0xaae155875e8f7b 0x1d7a1acc3590ebd 0x1d043af43c18782 0x106e20d875e8e83))))) (q (q (q (q (w 0x1d7a163c2c70ebd 0x214c1f1475f9032 0x171c46548198702 0x4c008848f891e) (w 0x12d423c884090a7 0x1e0e3c187669083 0x1e1233bcacf0ced 0x15c411d478585f6)) (q (w 0xcbc0c580610d36 0x11d2030c4eb09c6 0x1a8c35387970c86 0xdb43c58c248477) (w 0x13f436386cb0476 0xd2223ac4eb09c6 0x19cc0298619139a 0x1cd43c0834b184a))) (q (q (w 0x19842b8836d0f16 0x1a72029c4fd08ea 0x1ee438289ad173e 0x1e2c31f86490ae2) (w 0x33c1a444758e6a 0x1cf45b287748693 0x24241b6844b068a 0x1dcc00a8323079e)) (q (w 0x32410387d70fba 0x14c45cf84e3093e 0x1c4438287770a5a 0xb9c31f864908ea) (w 0x132a11dc3490476 0x11d63dc8797022a 0x1f12265c2350eed 0x11e4124469d95fe)))) (q (q (q (w 0x11e425d8ab68493 0x12ec23c8a3f0012 0x27d4257469d8d3a 0x12ec17481450dca) (w 0x1efc4a583fc828b 0x512174c3bd0976 0x1a76124869d08f2 0x2fc3df86e507f9)) (q (w 0x2fe34e82490976 0x3d4004813d05d1 0x125c05f824917aa 0x270205fc4790976) (w 0x92638882dd0b8a 0xba62f4851b0c11 0x17a609984ff16a5 0x5162ea82b10289))) (q (q (w 0x17dc2d48af71721 0x2e7c3654609817e 0x20a43f482fe8d3b 0x295c4ce83b085ff) (w 0x1a9435e86fd06e2 0x2bd418482308763 0xd44356869706da 0xa8c19689fe8613)) (q (w 0x27fc2e084a08dcb 0x194461344a186a2 0x1cd43c581848e7b 0x454485418586da) (w 0xcfc07f82d28f7f 0x1cf639e86928f8b 0x1cca463c2b105a5 0x1cce24c8089098a)))))) (q (q (q (q (q (w 0xfb4209843307f9 0x1744262838d0aaa 0x1ccc24c808908f6 0xe6408844138eca) (w 0x125424e85d108fa 0xff2088c413071a 0x2439c8077160a 0xf842e8847b1152)) (q (w 0x4441c684951206 0xff422883e68223 0x44433d80088733 0x11643db43e7871a) (w 0x17443e043998732 0xe641f34433870a 0x4460888433071a 0x446088838d0d91))) (q (q (w 0x12a1ccc47b07f9 0x18402940498092 0x7640f083348097 0x2dbc16785f480c3) (w 0xa2c2aa85cb0ba2 0x26a167c38d0afa 0xcc423a836d068a 0x1dfc01286a50ec2)) (q (w 0x1a0441481630bea 0x1dd43bb85cb1736 0x17c3eb855503de 0x1f24209838d0afa) (w 0x13043b88487079e 0xb3c08884b70eda 0x961c6828b036e 0x188202fc2690ae9)))) (q (q (q (w 0x73c16b40338066 0x4462828a068137 0x7be1a781330dc9 0x17041918793067d) (w 0x1a32167c5fb187a 0x6dc247433181ca 0x3942aa855706ea 0xddc22283d8866b)) (q (w 0x277412f8c26871b 0xd6c0f2888a87cf 0x10ce5618a7686b7 0x1006249840108ad) (w 0x160c416860b1119 0x31bc11c445788b2 0xba442881790b46 0x20620bcc47f0a36))) (q (q (w 0x2a0c2fa445981da 0x17da247c5d90b7a 0x2a643b64493867e 0x14441fe44998ece) (w 0x6c05082388bf7 0x228c3ab401b87f2 0x19ee06485f30b9a 0x135c01589f10ef5)) (q (w 0x22cc066800911d2 0x641ba889b0782 0x17142a6854b036e 0x17cc2e689ab05be) (w 0x1ed21e0c21b0eb6 0xdb444489dd00aa 0x1a8c3a787a302a6 0x1a543cc86970c8e))))) (q (q (q (q (w 0x1ed22a6c351024e 0x22243d18039139e 0x1ab432487b906da 0xd44171870f0e0e) (w 0xd442a683c1024e 0x49c3b987770eb6 0x1db42f985d90436 0x19ec2fb87dd0aee)) (q (w 0x5c3bb40398192 0x30dc2d387748783 0x1e5c3cc8a550dea 0x1eec28585968a9b) (w 0x1ddc1a8816b0942 0xc8c436825d0a9a 0x1cac3cb8799024e 0x1a432187a3139a))) (q (q (w 0xc8c3bc86a30d4e 0xe419f875b0eae 0x17427685668073 0x1b7c0aa8983181e) (w 0x1c3432487110d86 0xde42a1870f0e0e 0xe43b6406981be 0x41c36787768073)) (q (w 0xe400b876b0986 0xff201cc76d0002 0xf0452a84a192e6 0xf02285c3cf0d42) (w 0x142c261875701d2 0xe606480390eda 0xd62074cc7d0be9 0xaac08384a90e76)))) (q (q (q (w 0xf06271847286b3 0x5604180850029 0x127c3b388370ff9 0xd743ce4473827a) (w 0x187c17544a9823e 0x3c019405b80b6 0x16a007c3df07b2 0x1ab4324866d03c6)) (q (w 0x1744ca87f48067 0x1c040aa814f0e62 0xe043ac41e38c8e 0xf6a175c4d706fe) (w 0x135e02b803d807a 0x17fa285c65d0e9d 0x6bc404454d93ae 0x8a6114875c8acf))) (q (q (w 0x1d722d3c5d305a5 0xac416a41cb8396 0x3cc46345ff81e6 0x1a3609f88b48cf7) (w 0x1b0e09c813d0011 0xb4a364c51d10ed 0x197404b46e58b9e 0x1ce039875c812f)) (q (w 0x22112c2250eb9 0xa2433c4707962e 0x2ff41b683730696 0x14342f9470d8e6a) (w 0x1cce2608ace8a1b 0x124a39cc4c107c1 0x118c42647598b0a 0x1dee4b286728ecb))))))))) (q (q (q (q (q (q (q (q (w 0x1baa3c9c5ab0b61 0x12fc03a46eb8982 0x184e05f861280eb 0x177a311c4bf0c45) (w 0x9941f345df86a2 0x1be0d4806e87cf 0x1d72071c0e310a5 0xa643ae4297852e)) (q (w 0x7160e2875c8533 0x1d7214ec29d0eb9 0x8643ae42938526 0x87610e875c8433) (w 0x1d72041c0830eb9 0x1f43ae4087810e 0x1de03b875c80fb 0x1d720e4c1c90eb9))) (q (q (w 0x5b43ae42fd85fa 0x7ce0f9875c82db 0x1d720fac1f50eb9 0x7f43ae41f783ee) (w 0x7ee0fd875c83fb 0x1d720e3c1c70eb9 0x85c3ae40818102 0x7e60fc875c842f)) (q (w 0x1d72110c2210eb9 0x89c3ae421f843e 0x88e111875c844f 0x74a0eac20703a9) (w 0x81c14f41d3840e 0x81e1038300853f 0x1562180c0df089d 0x21c1f6444f8396)))) (q (q (q (w 0x30622acc4bf07db 0xbec462475d80ae 0x130448c479d855a 0x88e0fd82228f47) (w 0x1ede17e80870449 0x194a3ddc2fd17c1 0x4c00682bb0b8e 0x1414570400d8022)) (q (w 0x14c42808b888023 0xa4c11c40138a66 0x2dcc36942bb8532 0x171e1bc87090dde) (w 0xde41d887fb06a5 0x1d7444f43538dfa 0x13841a943b191fa 0xd4a329c3250656))) (q (q (w 0x1b4a1a9c3250656 0x1b1436e870b0af6 0xcac1bc865306a6 0xd4e0c1851f0e3e) (w 0xd4c1f984450fb5 0x1af41bc8b450d72 0xcac33383b1131e 0x60c07680d9064a)) (q (w 0xde419283b109ae 0x199c0c180ed01b2 0xf410743538d7a 0xf635e866700ae) (w 0x26045c486050579 0x28d42228421054a 0xde45ef83df07b6 0x3b430f8b45037a))))) (q (q (q (q (w 0x15ea02bc18301b2 0x301436983b307e6 0xa9415e86870e16 0x83e0de8379045a) (w 0x1a1c3858109111d 0x99c0f8410986f2 0xe943ba81090d76 0xe8430b865f0d4a)) (q (w 0xec40ec861f146a 0x1c7c5a286b9041e 0xde40de803d0a3e 0x364076866706a6) (w 0x17c445b41098306 0x2e2c38586dd0d0e 0xf540848b890fb6 0x15c0c18b450d72))) (q (q (w 0xd4c1bc81bd007a 0xaf202bc6670d7a 0x1b74316870b17b6 0x26045c4848b0dc2) (w 0x15c1ec838d0882 0x1af41a9803d168a 0x60c07681bd06f2 0x7e4427403d8b8e)) (q (w 0x4fc0b28ba1077a 0x15e17e8087097e 0x129a084c08707dd 0x7663b3876d074e) (w 0x19da0f8c5150bf5 0x11e425b8497147e 0x47408b89fa841f 0x1dac22c89af01ae)))) (q (q (q (w 0x21bc4bb8761041e 0x197431687e90e02 0x1d3435686970c92 0xc941ab874f0e8e) (w 0x77c3ad80d50656 0xe54085849a845b 0x59a085c76b08f2 0x2209dcbe50276)) (q (w 0x7fc100823902ea 0xd142e983c482cf 0x196408a82f505e6 0x5d63dc879703f6) (w 0x7fe56787a714d9 0xaaa040c081170d 0x2adc36d42018392 0x89c15982ba84cf))) (q (q (w 0x21a215ec2fd0f76 0x2fa409d43538712 0x40c0e482d88277 0xfc0218a968713) (w 0xe3617d88728087 0x81611482050449 0xbd4179818d044d 0xbd40f98238831b)) (q (w 0xace3d288430566 0x220a1cac2990451 0x7ec11343b18396 0x28d404c8c108767) (w 0x63411240998512 0xef60fc8077031b 0x2a6a1e2c4fd0249 0x150c0628c5709be)))))) (q (q (q (q (q (w 0x8e40e2822887b3 0x882020c1f50082 0x10542db43df838a 0x5da20ac58704b6) (w 0x2e145c1417783ee 0x172c15d85551186 0x15f44068a79062e 0x16cc0b885b8862f)) (q (w 0x5dc14985730a82 0x16da0b8c1f70b3e 0x9ce2d58273053e 0xa7e2be80050405) (w 0x2222cc1cb0ab9 0xfa2245c7371092 0x10411044a78986 0x160455883fc8083))) (q (q (w 0x14f226bc4b50e2e 0x137e37586f50982 0x71c047829704b5 0x162c0e3855684b7) (w 0x1cc03e8008838f 0x218215ac2b5052f 0x3cc063453d838a 0x50c2f54137826e)) (q (w 0x14f20a1c16d03f2 0x3a19ec16d067a 0xf62007c0d90912 0x29541fe453d934e) (w 0xd36220834c8a83 0x178c39781350de9 0x155629b83fc826b 0x16840bc845707f9)))) (q (q (q (w 0x161420b44578bc6 0x16841fe85f70a36 0x19ca073c0e7063e 0x4742bc806d144a) (w 0x8f43fc80e31362 0x162c12d40e381ca 0xe560e2839484b7 0x87a20bc5171599)) (q (w 0x1c1a10fc2ed049a 0x7f41dd85590722 0x1e843dd41fd8616 0xba41fe42ed83f6) (w 0xb42174c5a114aa 0x7dc113430b855e 0x28a42a0451b8526 0x210c15d83de8a83))) (q (q (w 0x5b40fd82ef06c2 0x6a452943df855a 0x26e19d809a8aaf 0x234219dc2af10cd) (w 0x156619f81cf0b16 0x26d22aec13f0f09 0x26442bdc5a114aa 0x28a406085548b03)) (q (w 0x168c43640c18a2e 0x175a2aac50305d2 0x18c60e458788ce 0x41608280088b17) (w 0x5ca2d9c08710d5 0x2ee0d381a50176 0x7ec15e87eb052d 0x69614e83b282e7))))) (q (q (q (q (w 0x2e220e3c1c71685 0xfda15ec5010e1a 0xece27b84450e1a 0xd7e495835f1021) (w 0x1c722e3c2fd0ead 0x1c0439242a5854a 0x1a9c35586430baf 0x5541ea87448bd7)) (q (w 0x1d2440886490e2a 0x23b430184410e9e 0x116c195892b0fc6 0x38c06b43d5854a) (w 0x1ab4324862d0fd2 0x14c44f587050dfa 0x15c3ab40e381ca 0x6600c86b28be3))) (q (q (w 0x1ac47684430259 0x17de1a885010fc6 0x8f6356862d0479 0x70a2fdc5011061) (w 0x97c42241c38702 0x165430188ed0e9e 0x20e212fc3510a02 0x276443a8697005e)) (q (w 0x4c495842b0e0a 0x20444d184410fc6 0xd441528bfd18a2 0x1a42215c6e70656) (w 0x24ac53181e70e7a 0x15140e341e78546 0x4a430c41c78afa 0xec57586928253)))) (q (q (q (w 0x4a401dc35b005e 0x70e15181c306f2 0x70c16f82450d1d 0x70e1a882a306f2) (w 0x1dd40e181c70ee5 0x1b1c365872103ce 0xcac215825d04be 0x138427386e7054a)) (q (w 0x1c1400941c386a2 0x2ff440880a30882 0x277a009c3250656 0x1b043a7800f0a4e) (w 0xec34986971216 0x2e245a2835b03ca 0x35415c801304be 0x139c0e180d90912))) (q (q (w 0x17da007c35109c2 0xeec1eb40139256 0xec21f8a2c8077 0x107c00987750db2) (w 0x149462888111346 0x21c1a885f90546 0x136c25540138656 0x1eac011847f033a)) (q (w 0x1b641f6882516da 0x8e04383bb03fa 0x8c00981e70ee9 0x354191832b064a) (w 0x1d5c00788370ece 0x139c243849f119a 0xd3c39f400f89c2 0xce43058805087e))))))) (q (q (q (q (q (q (w 0x160c4168323111a 0x178c2d0817907fa 0x3e3b0800f0eee 0x1dcc1ba81b70515) (w 0x394609898d058a 0xdb435280139052 0x1c1414888808047 0x19f44f5853100c6)) (q (w 0x204433789a30882 0xa94011832b18a2 0x175a01dc0e506ae 0x180c3a7874d0c92) (w 0xf542f58371179a 0xec1aa80e50a0a 0x1cac00780e70eee 0x17ec27084e70d8e))) (q (q (w 0x39c3bb803b06aa 0x13842738767001e 0x24ac17687748077 0x268c22087e30b1e) (w 0x3541958c511022 0x197405d40a3854a 0xd7c476874f04c6 0x141405dc22b0b26)) (q (w 0x6045c4819d8c9e 0x28c15281730eea 0x3c073877706ae 0x206a0e1c4e109ce) (w 0x28c2c981c30a02 0x1dd4073877706ae 0x1384273800f02e6 0x1ddc5fe80d48147)))) (q (q (q (w 0x16443f141c381ce 0xd7a0e3c5010882 0x15a4328874b0a0a 0xeac117822b0b26) (w 0x28c5a281c303d2 0x5cc3ba81c71712 0x3c073877706ae 0x2d0a051c4e109ce)) (q (w 0x70e3b9857d04b6 0xec2e380a30ead 0x6201dc767001e 0x20a44c682c507a6) (w 0x1d3c50e842e8033 0xda051c7050e36 0x23fa01bc00f01ce 0x2e244088bfd0032))) (q (q (w 0x6615284e709c2 0x1094221829111c9 0xcac337867d01c6 0x1ddc00c850108b6) (w 0xdc15283cf01ce 0x3c01d85f101ca 0x7ec2c78b148033 0x2ec143877511ca)) (q (w 0x2e24327850501c6 0x1ddc27384e10302 0x39415283cf01ce 0x8b40e140bb8be2) (w 0x1f8c30184430ea2 0x223405d85010b2a 0x17c401b801904ba 0x3c07387770076))))) (q (q (q (q (w 0x662bd872e801f 0xa8c27b84d315e5 0xcac05c858a806f 0x35425489cb10e2) (w 0x2ff4456403b8a0a 0x110412f86f70a62 0xd443be84f10a02 0x272c132803a8177)) (q (w 0x2ec2038445106a 0x643bb8181006e 0x1dac58187570ece 0x30944174037801e) (w 0x1ad406a832b17fa 0x13c428084410dee 0xc94096403b8efa 0xdb41b88a750656))) (q (q (w 0x1d3c3a686ad0e02 0x278205dc4f71096 0x1d9c3a8815b0892 0x1c5431c81c281c7) (w 0x1d3c3a4825d0d5a 0x1aba05dc84b0176 0x24942f3859f06ce 0x1184085877f0b6a)) (q (w 0x7ec0e683fd0b06 0x35419180bb0eea 0x13dc071829d06ae 0x1d9c00c8777099e) (w 0x2ee3b58b030eae 0xc9405285930259 0x272c07187e30656 0x1d5c1ab850501aa)))) (q (q (q (w 0x1dac00c87771606 0x42e1328574814b 0x272c3f1832b064a 0x294282835701aa) (w 0x2ec01d83f3088a 0x6043b380370ec2 0xde00780190eee 0xfbc19184510a19)) (q (w 0x2e1c40b87610dce 0x2b3c10783e1019a 0x643bb84b7140a 0x3e007876b006e) (w 0xde53b81e30d55 0x1dda01dc57d0b69 0x2ee00c80a583be 0x1c64004412d8eb6))) (q (q (w 0x4b20e1c47901ea 0x201c1fe400f801e 0x29143ca81ff0cee 0x244a0e6c479096e) (w 0xbc40f982190b56 0x67440841e385ee 0xcac19281c71712 0x139c27080d506ae)) (q (w 0x79631e8856833b 0x79e0de84851715 0x110435a8a351395 0x21c20f4c77d09e2) (w 0x28ea0fec407088a 0x17e1ab88e500be 0x19b432e80351871 0x20d401ac65f0e9e)))))) (q (q (q (q (q (w 0xa0c085866f05ca 0x19c3b981bd00be 0xc9419583570ece 0x1dd40f2877701aa) (w 0xfd426784d30032 0x35419281fd03d2 0x13cc00c8777090e 0x7fe007876700ce)) (q (w 0x454151816b04ed 0x1dcc06682198ec2 0x94502820f1432 0x13cc00c877703fe) (w 0x7fe3ba875b001e 0xb9441a81bd0069 0xa0c08587730cde 0x133c269805f03ca))) (q (q (w 0xc940fe81e907ea 0x141406a83570656 0x19c24380190eee 0x1dd40ff86370ece) (w 0x101c4384035801e 0x16a02fc1e90746 0x45c02dc6ad0c92 0x212c2a6874f023a)) (q (w 0x71c02f85db09a6 0x19c06a8357064a 0x1d9c00c87770a0a 0x17e01a8487001e) (w 0x12542a183750b39 0x12dc3b980cd0ec2 0x17c0128a05041e 0x11e4007875b006a)))) (q (q (q (w 0x17e1378772806b 0x19c205842d036e 0x42e06e832d0ece 0x281425b82671431) (w 0x60423c81490216 0x1ddc05181848217 0x191c32480190d56 0x7a63b3806702aa)) (q (w 0x1dcc24a837503cd 0x1dd40f48025096e 0x138c19680dd0216 0x3c23c803509d6) (w 0x15142be8334806b 0x1dcc41487e90217 0x1d9c3c184d90c82 0x10e41a341e781ca))) (q (q (w 0x8b43c488d71066 0x7a61ab80e5037a 0x15f4201815707f9 0x119c0f4877304da) (w 0xd5c191869b0ea2 0x1ddc1dd80e501aa 0x14143ba81e708ae 0x13a43ad84570eee)) (q (w 0xd43b5877503ce 0xaf416741e7801e 0x1fe462487771256 0x1ee435587d70afa) (w 0x18fc32387731052 0x1d9c3c184d90c82 0x1d6c07284e709c2 0x15fc33941e989d2))))) (q (q (q (q (w 0x239417282830e9e 0x35419583251256 0x138427384570eee 0x79c0f484e90eb6) (w 0xd600780350ed6 0x1d5c3b58b030259 0x127c01e412d806a 0x23920f3c767007b)) (q (w 0x92c3a8858f051e 0x74c19185570822 0x1ddc01480d50736 0x9bc3eb857d152a) (w 0x121c0f387730a8a 0x1dbc51e41e7819a 0x46c00481150ec2 0xeec58b8719095e))) (q (q (w 0xd5c1918b07097e 0x115c3bb80d50a0a 0xd43ab800f03ce 0x79e09684e90eb6) (w 0x1044125858f05c9 0x1a0c1cd81d30e8e 0x6dc3bb83750052 0x9bc3eb857d152a)) (q (w 0x1d9c0c187730a8a 0x79c0968487001e 0x46c10c87f68307 0x1dcc1c886b083d3) (w 0x2c1c3fb81e90d86 0x1ddc06a85050646 0x3c0f3818308ae 0x13a43ad80350eae)))) (q (q (q (w 0x216a0c1c775025a 0xd3c13c41e78352 0x39c3eb87610ee6 0x13a43ad819d0eee) (w 0x6760c1800f025a 0x234361862307ad 0xa3c4088751083e 0xc9449588e50506)) (q (w 0x149406a83230656 0x1d9c41b84570eee 0x1d5c007849f033a 0x1d6c27384e1006a) (w 0x3e0c1812d09d2 0x2a9c304819509ad 0x3c3b8876b006b 0xdd45fa86a4825b))) (q (q (w 0x65c147841d06d2 0x117c191853f0ea2 0xd5c416858308ba 0x1d5c1be84fb07fa) (w 0x6dc3d48bf48307 0xc8c0aa840b0c82 0x13643b9880d0afa 0x60c25d876700ce)) (q (w 0x20fa0c1c75701ca 0x2b443b987670796 0xce43a882bb14fa 0x20b42c1845d08be) (w 0x6561be84fb07fa 0xa740f888c10169 0xcc43a88113035a 0x154c0cbc75701ca)))))))) (q (q (q (q (q (q (q (w 0x1d9c18b877306f2 0x1d5c0c181950976 0x3c3b88183890e 0x39c3b04195825a) (w 0x6543bb87570c22 0x11740f8412d825a 0x6ac0cac53f0a72 0x1dc4096819d897a)) (q (w 0x246c128412d801e 0x13cc28b84ca83d3 0x1d6c3ab80dd065a 0xdf427d83fc83fb) (w 0x4b40fe81ff8a6e 0x2dea10cc00f0ee2 0x4e19680130d4a 0x1ddc21b83450045))) (q (q (w 0x12ec3b587670026 0x1d5c1968219096a 0x3c3b8812d0eb6 0x16a40e187928027) (w 0x14d428a876b154e 0x7fc0f88583032a 0x6f402f4023897a 0xa3c1398685036e)) (q (w 0xa04190405f8ea2 0x78c2d587610b6e 0xc843dd87608387 0x16ec2d882810ad6) (w 0x160c5de83a90386 0x45409f817a8387 0x70c075805e82f7 0x22e40f4802302f6)))) (q (q (q (w 0x14d42c1882d06ae 0x65428a81f1035e 0x12f43ad832d03fe 0x4c09680238bf2) (w 0x1dda02fc00f0ee2 0x4c25e805f0182 0x54a007c00f0ee2 0x27d2009c7cd132a)) (q (w 0x1454420405f8196 0x136c1fe40cb8a22 0x2622075cadf095a 0x2d72096c37b00ba) (w 0x13cc397417b86ae 0x3c32487050a5a 0x1cc41a684f8832b 0xa141b641c38a5a))) (q (q (w 0x70c38286ad047a 0xbc02e81170c42 0x1ddc0ca814f02aa 0x374196800f03be) (w 0x1d9c3b887570eb6 0x78e00780108387 0x78c0f4c0190eed 0x45c2c542198ee2)) (q (w 0xdc40a7815504ca 0x20ac38286ad0c92 0xd5c2828b550656 0x45e3b3800f01aa) (w 0x162c339857902a5 0x1ab4324886f04ca 0xcac192882b0e0a 0x3541ab850516aa))))) (q (q (q (q (w 0x3c08b80e101a2 0x1dda08bc7670ee2 0x8643b0811701ce 0x147208bc7570386) (w 0x45402786b710d6 0x1ddc0ca814f02aa 0x65606e84b703be 0x34316823d0e51)) (q (w 0x5543708261005e 0x10041b6837301ae 0x14cc35286410846 0x1dac40182ff0a5a) (w 0x374196800f032a 0x3e441e805e801b 0x28fc4928009095e 0x1ddc56781e30ec2))) (q (q (w 0x1d6c23c81cd096e 0x5ec3bb402f801a 0x1dac072805f88ae 0x343ad800f005e) (w 0xbe3b88757022e 0x2ee3ad80bb0ee1 0x35e22083b30eed 0x1aac38285330032)) (q (w 0x17b40aa86470c92 0x66007876700ce 0x83c46b87690ec1 0x1ddc1ab8505045a) (w 0x6401281cd0ee6 0x2ec01787710eae 0x3e65188b548033 0x3e4382811d00b5)))) (q (q (q (w 0x1d9c03381e916aa 0x33406889db001e 0x1dc43ab84790032 0xf4460b4019805e) (w 0x14cc3ba85c308e2 0x42c0dc848d0652 0x1fa417f87110e0a 0x18fc32487731052)) (q (w 0x136455a812d0c82 0x3407287670f06 0x1dac3b8802f001e 0x35a006c7570032) (w 0x1c1419185330a06 0x19243b982ff0d56 0x13642f686410c8e 0x17c07287670f06))) (q (q (w 0x1dac072800d0eb6 0x1dc43ab800f0032 0x7f4256400d805e 0x11e425a85a9056e) (w 0xbe006876b0033 0x16e25a80cb03fd 0x27e202fc00d062e 0x88c31987750116)) (q (w 0x1d8415381b70f9a 0x644162818f053a 0x56c02e80630586 0x18b432a870b009e) (w 0xde437086dd130e 0x1d5c06e87671306 0x17c3b9802f065a 0x65a017c00f0eb6)))))) (q (q (q (q (q (w 0x1dac0728379130a 0x343ab800f006a 0x1d9c017805f0ee6 0x1e0c17f8640805f) (w 0x64006405f8ed6 0x1d6c06e832d00be 0x663ab802f001e 0x60c3b981350eed)) (q (w 0x1d5c01a876b09b2 0x640178767001a 0x2e144fa86128033 0x2152017c4bb06fa) (w 0x7f4566405f8776 0x1daa045c00d0032 0x105c3bb80bf0306 0x3600680190116))) (q (q (w 0x12f406080230eed 0x5ca00cc00d0176 0x1744098402385fa 0x12fc09f811b07ae) (w 0x1eac023408b8776 0x29bc50d8a6d0ba2 0x34581876a808f 0x120403740bb8032)) (q (w 0x1f64408406f878e 0x71c2df86fd0b26 0x14b4415832b064a 0x3541ab861b134a) (w 0x32060c76b0a0a 0x304065c0191606 0x1dd43bb8767001e 0x1c4435f853c8183)))) (q (q (q (w 0x1bec37f87e90e12 0x10fc279852b0dfa 0x223419c860b100a 0xffc416858306f2) (w 0x5e43eb83fd0ee6 0x2ec2f185a101ce 0x1d9c3ba8019001e 0x55a05dc7710182)) (q (w 0x20943d580c18afa 0x3c407e88170212 0x35e5818087097e 0x12fc22883b50211) (w 0x39e097812881bb 0x14bc35184471861 0x14141a889d902d6 0x306060877281e3))) (q (q (w 0x1a243dc86df0921 0x3041f183810d02 0x3c409780e70a3e 0x14141a882a3099e) (w 0x354192832b0646 0x2424084ac81e3 0x14841f884730716 0x1d4407887ab07fa)) (q (w 0x12fc1e7800f03ce 0x35c581876b0ec2 0x15c06e80d50646 0x1ddc00680870032) (w 0x212c61840d78ee2 0x1a8c3a78751088e 0x5ac184808d0a5e 0x35c08a86c313b2))))) (q (q (q (q (w 0xc8c19583250ce6 0xd4428280d500d6 0xa8c0c0800f0eee 0x1dc400c80570ec2) (w 0x15e00c8457001a 0x2f941f78743102d 0x1d4404284670352 0x21743cc86a31002)) (q (w 0xb6c15181e1040e 0x1ae00684bf0032 0x12fc22883b507dd 0x2c41af40d7801a) (w 0x16443dc87011096 0x2b9c47286a30d56 0x2c61ab8505051e 0x21431180d707ad))) (q (q (w 0xcac19280b10ea2 0x1ac3b0813f01aa 0x1dc400c800f0eee 0x2ec02b800d097e) (w 0x6405d84570eea 0x1ae25e83c280af 0x2c600c819d0019 0x3400c819d00ad)) (q (w 0x2ee28286f080af 0x1ab432e89fb1581 0x1c1407680d9025e 0x26cc4ec832b064a) (w 0x141406a89a50a5a 0x244a06bc34f0eee 0x2d94364882d049a 0x35c3b540d98b36)))) (q (q (q (w 0x640c0800f0196 0x15c00680230ec2 0xf402b877101b2 0x92a011c7710ece) (w 0x2a545a1839700fe 0x15f4060856d146e 0xc8c2c7876104de 0xd5c06a882b01ae)) (q (w 0x1dac0c085f90a0a 0x1dda01ec7730a8a 0x1dcc01e807f8fae 0x1dac01187730c7a) (w 0x15c00c800f0196 0x290a011c0b10ee2 0xf61fc826d08a2 0x1b0c05d843f0f85))) (q (q (w 0x2c0c01e83d7022a 0x1ddc045876106ba 0xeec25f8019001e 0x1dc4006802300ae) (w 0xeec25f8046801f 0x1be417c80088033 0xeec00c800f09ba 0x15c01184bf162e)) (q (w 0xf9c108400d801a 0x9ac04e400f83ba 0x1df426981a10346 0x13fc18d862f173e) (w 0x189c32e86fb0c6a 0xdac376879700c6 0x1e443c7825517f6 0xe9c09084ff0482))))))) (q (q (q (q (w 0x343b3876d0eea 0x1db41a087570ee2 0xc7c3ee4019801a 0xc7c01c87608047) (w 0x1ddc3ad87dd0fae 0x1d5c090850f09a2 0xd043ba80190ece 0x14ea01ec00d0eda)) (q (w 0x187c12e86f518a2 0x44c0d6829d016a 0x17406883b70d5a 0x1d6c376804f02b6) (w 0x76412a878d06d6 0x643ab81210482 0x1db41a08775074e 0x6601e8767001a))) (q (q (w 0xf400c8067180d 0x1db41a08775074e 0x663ab800d0ece 0x324c01ec99b0191) (w 0x13cc00c800d0eda 0x1db43ad8241008f 0x10a2027c757001a 0x18fc2b883a30f2e)) (q (w 0x11b41ab8c650f0e 0x14a202bc0010242 0x187c3398c250b26 0x15a02cc0590c32) (w 0x1db43ab804f0302 0x49c3b04057801a 0x1f74191831f057e 0x11c3ab80570eee)))) (q (q (w 0x15e027800d0eda 0x19243d780590295 0x1764483874f0e8e 0xc8c19583250be6) (w 0x1ddc0158121046a 0x119437a80090ea2 0xf431487330e72 0x1dcc2a180570ee2)) (w 0xd040648775004a 0x643ab800d0eda 0x1ec04f008e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(2,127008962437172),(3,124259512541362),(6,1761333),(7,945894399795930544750801002504),(8,572010485164466201),(9,119996218102226233984172036),(10,8412674648454556885079),(11,8523538487),(12,13423018037),(13,515045625116864774940935815313),(15,1819630175479250973),(17,17114259613),(18,15369674953),(23,123709488177328),(24,3468379729263224496135),(25,1072094461216180075045761261586),(26,123709488275613),(27,314466089123107125559617069076),(28,1026944424460492855),(29,130857253339312),(30,10200981524),(32,56221839806623085169639464),(33,972895731307323527),(35,10201325621),(36,896320791733747847),(37,314466089861098478001356742673),(38,69823804943402543954854023),(39,10470228021),(41,314466089861098488447522545689),(44,21103583754024974037863585826771902470),(45,125909182636245),(47,8523409190731657060485),(48,1071965566656651303),(52,107900429884795134517944345),(53,1013428127551135879),(54,21762140573662811898560516),(55,38219686411665389194155528105957163153),(57,84121834545192),(58,7933032307332046069895),(59,110510113611816),(60,1540284404982276118),(62,84121834528808),(63,1876094),(64,110510717607976),(65,84122371432488),(67,110511187370024),(68,110511187443849),(70,846763051877277829),(72,1031437028099858577),(73,1876132),(75,1072084486065494701316231012356),(76,14906365357681660993574),(77,8449410521610939695156),(81,1945624864925425743),(82,139644486721565),(83,472945991415212087346048147529),(85,176480139796535),(86,47832782790706),(91,1819630175009447965),(92,423368603220484115),(94,8412152194057900466201),(95,123709488275657),(96,14698381412),(97,1031422182813761588),(98,13134568225872584286281),(99,828762946817654836),(100,1753300),(105,1842018978516606982),(106,69825498415157),(108,17114652887),(113,64987622018060815231074329),(115,218256749289476),(116,13135207783748914937892),(117,7969961829224823349398),(119,25389360799403214108672004),(121,84122639949876),(123,819702964494401565),(125,117107988783156),(127,86321931657268),(129,84122639835188),(130,959350843269857414),(131,117108257234996),(132,7969930299079226761256),(134,117108525670452),(135,117107988668468),(136,210015244525627),(137,123709957578897),(140,15090697706924220538905),(146,12618036868861837647879),(149,139644486778933),(152,127008761307337),(155,828762947018973236),(157,65289853400928323191906440),(161,968374534258720808),(162,557138004968402315688916746292),(166,1144041305388277813),(168,828752501926993972),(171,15839486140),(177,4685936918815998140441),(179,69822218365786768201179268),(181,1860056471401062422),(182,101717106917416),(184,8523183947518839390248),(186,1022608294705032899583736995880),(187,127008761045032),(191,8043627195132965789829),(194,792320011858181396235859337245),(198,6789226069126456344616),(201,1013428127551529143),(204,138004212932780),(206,123709487816857),(210,8523224525000294858792),(224,17114456254),(226,95118829191208),(227,4685936918815461417022),(228,90718635196456),(229,125905154768936),(231,125905692565556),(232,125905155432500),(233,774709854475821097),(234,1026915284114505769),(235,1026915284114505781),(237,93694038664121072536961028),(239,69825498357789),(242,1040457422635458773),(243,64987179102553213584441489),(244,1761406),(246,886453927976544622506294968326),(247,47832447229981),(248,123710025162956),(249,100617059360808),(250,96218475716648),(251,127005338427432),(252,100616522227752),(253,127005875298344),(255,123709958062295),(256,7859137218253643218984),(257,71939794170730649035915316),(258,69520023849405603923410984),(261,4685909891718528237593),(265,2693503890926592098321),(266,1860056472005304393),(267,91820295004200),(269,14295474228),(270,97317853143080),(271,472950223541218124266982146088),(272,828759099600830504),(274,828753601908244520),(275,828759099600601128),(276,828759099466383400),(280,2250764014361342476316),(281,9371981930072179581093),(283,1531956),(285,119989466688488441722937369),(289,8449568153646620778548),(291,1603336999258267693),(292,1022632168001088806074351689766),(295,101166949441588),(297,932340241695645832),(298,423386198627786759),(299,117107988676660),(300,130302598029444),(311,15504023716),(312,140203236532443),(319,72240992360238507778736264),(325,15369535652),(329,11879702568),(331,84122438541352),(332,11879686184),(333,12483698833),(334,11879456808),(335,1071983720276852788),(341,959367336950964276),(342,12282388532),(343,12550823988),(344,12013690932),(345,9408668240540165390376),(346,824257148368265256),(349,12483698728),(352,120411020501140),(355,71335146784469900607135796),(356,103916265316404),(357,103916265185332),(358,101715899752500),(360,846777896962129972),(361,846777896961998900),(362,828760198978109492),(363,846774597487591476),(364,846777896022474804),(368,463918594066161671),(370,210015244632161),(371,119996218165268932454457362),(372,17114710231),(373,172880225866912489856185561263796316741652),(381,101717107744820),(382,101717107744808),(384,871612556682206555180565241881),(385,1031441426817859781),(386,140203236565167),(387,67707742064264964581032084),(388,130870905694001601613889558),(389,846779546632224820),(391,15385156547615750807578),(392,1040455773367926985),(393,227055661408311),(394,56823240147033813940338696),(397,436896997912944662),(398,8707894644217659031604),(399,140200417616029),(411,12685107252),(413,1017933926738911284),(414,100616924201000),(415,12684861492),(416,127003794268213),(417,423386197419827220),(420,423386195674996755),(425,1031443075682607240),(428,972894629782560820),(434,3854113441943198152676959230550089),(446,123709756735703),(449,25390246441303524251942918),(450,1031448572971753524),(452,6936804518167793008680),(454,9371770232298968088628),(458,828757448319205416),(460,117112150016204),(465,3431499767861364768796),(470,4685936913318104653886),(472,8449437548705657290792),(475,1425565),(478,7416419880578057297960),(479,3579082729298288107545),(480,436899197473046557),(482,103367843513969610435272711),(486,77077507466587350813245574),(491,76775054659769705311027350),(492,59490174161313684644828501794215239748),(494,125909182521520),(495,1148544910853832744),(500,123709554892945),(507,224306412503116),(509,139653010940109),(512,841883854916015371039973515284),(514,200118431785009),(516,255041945254959779763485745174),(518,1589821251701121029),(519,126034501605920164077404172),(521,125908377215129),(522,8781573520375263109284),(525,127008962355252),(532,1540300897656692758),(536,117110337675316),(537,314466089565865014876189204505),(538,153933305790469),(542,123709353623705),(549,3320778767723590647824),(550,3542180230654153293840),(551,1031448572635545640),(556,1062975419294580776),(562,1013427027636887697),(567,102762089251001896586608646),(570,227059285614679),(571,14698127412),(577,1585320400853246025),(581,8449622213886123122834),(583,1603384829692125252),(585,15838978100),(588,12618536826695666352150),(592,1148541614669103308),(593,17114325175),(594,1441185968840613917),(595,123709353566353),(601,62870636662084321626095751),(604,118211795427380),(612,138003005079700),(618,100615851286580),(619,123709488275616),(623,1148541614333436064),(631,1736791),(634,436899197472710678),(641,17114636476),(643,119696643221686665119080477),(644,490947338857463852),(645,3137823),(649,1261117852665323545),(652,140203236532431),(653,1040432680737505320),(657,1031444175731146949),(672,17114603738),(678,4686022485557972779030),(679,1720444884026351671),(682,140203102232628),(683,7564011833272793464977),(684,8449401514411684929588),(685,1130533264211607716),(686,968378385771470900),(688,1859772),(689,7261414630130764430353781572075593),(691,123708548259985),(695,3468379739160842674201),(696,1265581320789745743),(698,4095636594410358423596),(704,17114521790),(707,1040449724912705681),(708,1031424930250530868),(710,8412688192243150454984),(716,1842001386330562566),(720,17114521807),(723,1022420481855356980),(726,15238046466886936633369),(727,8523413693781125963953),(729,7969952819276588195880),(740,1126026365982359730),(751,4685909891718863839254),(752,140202632175668),(756,31133566534276588088254502),(757,1445708812404727833),(767,828752501658509364),(768,15237402456538739040278),(772,123709488275644),(774,222105442828317),(778,30527664611779644701933609),(780,218254266122244),(781,69827176439900),(782,213858904293420),(783,222652312633348),(786,1878051627853185044),(788,123709353992393),(789,101165607051316),(792,572008833883799603),(797,8296213658008639173179419511619590),(798,127008962699471),(801,3449113),(803,3514649),(804,3547417),(806,572008833749540902),(808,3481959),(811,3383583),(813,3514655),(814,3547423),(816,1445725305884565583),(820,3449129),(821,3481897),(824,123708548292761),(825,217707194990636),(826,15237582613719651172374),(828,224854020571180),(829,846777895284269108),(831,167681563672652),(837,3800421132487614603289),(838,968374536943902772),(843,3547447),(844,391846156621488153),(846,14611406626779422212174),(848,120411020501192),(854,3547457),(864,3481929),(865,118207768879236),(867,222657145061452),(869,217709342736460),(870,227057674674198),(871,1148541614534860948),(872,1585406721173233756),(874,13134536697925339521029),(876,8523368657784785150088),(881,15385039471619370270793),(882,1130506872912248884),(889,693273625967052098187840380953),(890,140202833862860),(892,1040455222470844551),(896,3514721),(897,1013427027636813958),(899,8523364146484884848772),(900,3416421),(904,3383655),(905,1425460),(914,12987768889119206875161),(915,1585320401457242185),(918,2089021),(920,1585320400316342301),(921,1013427027636887685),(922,175930383654953),(925,100615582834820),(928,959382182840803380),(937,5608481308422950846488),(940,11611119668),(943,972894629849505844),(945,977365238222061640),(946,130857253478601),(956,21475328055),(957,84627943580750642961260569),(960,1261030437598470149),(961,1261117849578184724),(963,4685909894469454905366),(965,175924880678941),(966,3468379737509561810952),(971,3383639),(972,3383607),(973,2287643984011888607240),(974,959370087005102132),(975,240188478024492507091930497028),(977,68009936571630681253355656),(981,14631444681),(982,12655038443398636167190),(984,138003206545556),(985,129756869337236),(986,2250709958520020836358),(987,7416415367633520762920),(988,3383679),(990,968391031027638324),(991,680077632284786726),(994,828760198508388404),(995,119307279958088),(996,119302649348120),(997,122414069741441198682423302),(999,972894631594500148),(1000,1071983720074371111),(1001,69823399088010775026008198),(1002,572010484359159833),(1003,2089189),(1006,2089148),(1007,1013427027905683604),(1008,3137889),(1009,4685968444013859700798),(1010,137451437146164),(1011,101715093651496),(1012,3416405),(1013,968375087236694163),(1014,871539107576440138392872271900),(1015,436900847075950640),(1016,7969961829224420679815),(1017,3579091732649252192304),(1023,1720444884831944759),(1024,1441221703438245905),(1029,84122639433780),(1031,15839232179),(1032,3320765255823988736044),(1033,4685909894469454848025),(1034,959370087072161844),(1035,968384434159108228),(1038,3137879),(1039,8781614059370522738822),(1040,153935319080968),(1041,16778502196),(1043,96724396164720463477678102),(1045,4685968444013859799102),(1046,1679548),(1053,3579051200253008257044),(1057,140200551833772),(1059,846777896961876020),(1061,1720444883154198590),(1062,15973785808),(1068,38387195225429859092643900),(1070,1396185707164614694),(1071,8523364153085175996551),(1072,846777897297674292),(1073,828762947287294004),(1074,828760199582089268),(1078,12685000756),(1079,21475876912),(1084,1148521821177831476),(1085,828762948495392820),(1086,15839232187),(1087,1022420481855488052),(1090,1022418281489924148),(1091,972894631594532916),(1096,4686022487209388245054),(1097,69827176439888),(1098,1032498819066385770107799896116),(1099,1126024165750956215),(1100,118761551192116),(1102,3579091739247999860806),(1104,131404324462644),(1106,968358592548855860),(1107,1531278304836354068),(1109,1417268),(1111,436900847075967036),(1112,15369216052),(1114,824254949345116212),(1117,9261094287950488977460),(1118,90170490781748),(1119,17114259508),(1121,15369781412),(1122,7859159753297231028276),(1131,1720444882952634419),(1138,69826371133488),(1141,170430141227046),(1142,572017632124321840),(1143,17114710206),(1152,3579091736498750930966),(1154,1126024165952250003),(1162,571987391796158472),(1163,7822122132367738052740),(1165,17047216301),(1170,118209782145156),(1172,896317493198864519),(1173,38387490413869084560539692),(1175,125907840344228),(1178,2924825),(1181,8523251547150365376687),(1184,16779092156),(1187,7342632904285098229892),(1191,139650796069038),(1194,67103352950441142543122578),(1202,1788082989398564889),(1205,8523409190730717003911),(1213,1720444882952609847),(1219,3394583752915957219336),(1227,1130522268155822230),(1229,123709958037705),(1233,1824027674583752780),(1234,572010485097603134),(1237,1396149973036507155),(1238,1585336894333083677),(1239,1585336894333083733),(1247,4685896367176019271718),(1248,13208332681418425950249),(1250,38386973864499874327928857),(1253,69825498578992),(1255,14094708658021262041135),(1256,99135643833552435346219033),(1258,1261048030589820950),(1260,13023973324872827199510),(1266,1585320400853245969),(1268,490941842843090993),(1270,200118431744049),(1274,981902929958609095),(1282,118211795820692),(1285,5801467373239612149856074912153618),(1286,1071983720075550921),(1287,118211795779732),(1293,140203236311206),(1308,572024229194088508),(1315,4686022485557973049373),(1320,8523395679932774531204),(1321,7564011834922329342097),(1322,2089165),(1326,170429872791577),(1327,1067478469435760772),(1328,1288081174165659662),(1329,1396172513025081391),(1331,175925887344657),(1338,1585320401457192977),(1339,175930383761463),(1340,2048229),(1343,31133418946813199999639560),(1349,120410819035284),(1351,193520556761168),(1353,572010484829126678),(1360,33249260510085932839911446),(1363,123709488275604),(1365,129757473218736),(1372,3394583752915957235732),(1373,3579051193653321211926),(1382,123709958054089),(1383,972894630990553221),(1386,140204511650014),(1395,175926021529617),(1404,1261048029516054545),(1405,1950128461331185702),(1406,14314894102872073764880),(1408,972894631594533017),(1411,1728700),(1414,118761551200403),(1415,15369470139),(1419,1040449724912705683),(1424,193520556802135),(1425,1013428676904648840),(1430,7969880750134456926341),(1431,1441203012210237461),(1441,129754050429085),(1450,193522570109020),(1454,4685909894469320687636),(1457,101717040627753),(1458,17114652862),(1460,1071983720276877513),(1462,68916741666347340694462600),(1469,21475876924),(1471,123709353959584),(1474,15101173936),(1476,1837521980522930254),(1477,13134545706772720951337),(1480,123709488275652),(1485,124808865546388),(1487,193520556818509),(1490,15054128484548451450958),(1514,117111478493317),(1526,954875284611965077),(1535,124826276812127629019258942),(1537,14610393324560448962604),(1540,10920801280799883427865),(1541,4685968444013389733913),(1543,12544240880419607224340),(1546,12618144960200965808201),(1554,222109872152620),(1567,1783457341564633129),(1586,153937466564628),(1591,2089133),(1597,68010047270111171421732997),(1606,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2745293 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1c142cc80791749 0x19242b883af0f2e 0x15e0a9878d0c7e 0x1761b68a671849) (w 0x2e2a028c05100b1 0x1c3c1e28b9f0706 0x6f401986ed0e0a 0x69a019c0d101ca)) (q (w 0x49401686ed0cba 0xcac192805100da 0x4841ab80d500ae 0xf3c1a087750066) (w 0x1dcc06880e1008e 0xf4072876b004a 0x343b687770032 0x1774505402d8eae))) (q (q (w 0x1a8c51c86570bb6 0x192c02e812106ae 0x186430f87510646 0x1c0c01584650be6) (w 0x13043d881810eda 0x1ddc01687710ed6 0x13c0238019001a 0x39406880e1019a)) (q (w 0x1d8200cc757007a 0x1f74191831f0d32 0x1d5c027800d0eda 0x1cec0af40198032) (w 0x158a016c083011a 0x1ba44808651088a 0x126418d83a709ea 0x1db2019c76d0ece)))) (q (q (q (w 0xf60068777002e 0x2162023c2fd02e9 0xad40c6404f89fa 0x14617e81fb05e6) (w 0xb202bc0f50209 0x1bec53a87510352 0x40406a82150646 0x1ddc27e80010ed6)) (q (w 0xbf4006876d0ece 0x1d6c00c803d0ec2 0x6943a8402d814a 0x1bec39d8a7500fa) (w 0xb43ba804700a2 0x1ddc27e801905fa 0x1db43b3803d0ec2 0x112453f402d801a))) (q (q (w 0xa3c4e5404780ca 0x13400440598892 0x126c5cd847d0732 0x59c1378015073a) (w 0x67c39d808f03a6 0x6a4529808d0336 0x1d843bb80590ea2 0xc8c0168767007a)) (q (w 0x4ac06481010eda 0x64052875b001a 0x305440e884a805b 0x1bec3688a8f0746) (w 0x1dd41ab8215038e 0x1d9c0528001005a 0xb6006876d0eee 0x1dac3e38b071601))))) (q (q (q (q (w 0x354000875b0646 0x64006876d03be 0xb601683cf0eee 0x31bc2a388970471) (w 0x23bc1cc85a30fae 0x29542f18b650382 0x43b5803d8946 0x1db401681ef0ec2)) (q (w 0xc8c056404d801a 0x34016876d0fba 0xb202ec7610546 0x174026875b0046) (w 0x340f7876c8047 0x6ac21e402d8ec2 0x1dc400c802d0eb6 0x343b684ef0046))) (q (q (w 0x15c0fc8226805b 0x13626182fd02ca 0x126400580970dd9 0xa3402681150e76) (w 0x2ffc351836f0502 0x5341ab850f0eea 0x343b6803d0eee 0x1d6c19681af0ea2)) (q (w 0x130c17e813b0356 0x640118771005a 0x3d4586400b8ece 0x1dc4261800b052e) (w 0x1db427780190046 0x246c0eb400b801a 0x15c0fc87b705ea 0x1db4000876b004a)))) (q (q (q (w 0xbf45968165001a 0x21c2638b23005a 0x2c01187710032 0xef414c83cc809b) (w 0x34028804d0566 0x118c084802d05fa 0x1dc400c800b098e 0xe3c277404d8046)) (q (w 0x21c591804d0e76 0x1db4016800b098e 0x8c3b88019001a 0xda410a86a28017) (w 0x1d441968357051e 0x64006876d035e 0x13601187710016 0x1db4000843d0ed5))) (q (q (w 0x1dd4026800d00a3 0x1dc43b3875b0eee 0x1db40a680190046 0x322026c023001a) (w 0x340268057807a 0x6ac028402d805a 0x8c3b8802d001a 0x18c430a402d8032)) (q (w 0x1dcc196828f06ae 0xb400580c9004a 0x343b687770a1e 0x6433887510eb6) (w 0x13601680230ee2 0x3402681af00a1 0x13601187710032 0x14600680f70ed9)))))) (q (q (q (q (q (w 0xa3c028800d00ad 0x2e3ad804d0016 0xb400585670ea1 0x19c401187710032) (w 0x640118771005a 0x363f6852c8017 0xbba00cc46107f9 0x1c9c363402383e6)) (q (w 0xb639889ad1346 0x1360a780cd1409 0x16aa028c7350ef5 0x1c1a02bc19304ea) (w 0x2da41cf405d80be 0xf5c1fd843b00ea 0xc09e885f14a2 0x17202fc3bb097e))) (q (q (w 0xc0c24b405d8df2 0x22144614063893a 0x1b600581cb0fce 0x1d6016860d0309) (w 0x12e203cc13f0719 0xcfc2fa40838016 0x41c036408b8016 0xd5c027406d8016)) (q (w 0xc8c00580050eea 0x1d9c00b87610f3a 0x1db403f800b0826 0x102428c8774809f) (w 0x5c099834f0eee 0xd643b3846b0ec2 0x1dc42618063092e 0x104c083806d009e)))) (q (q (q (w 0x13e041800b0eda 0x148c11c800b0675 0x106c31e8177089e 0x22031c00b0a8a) (w 0x50c1d8824301f6 0x1b600582ad02da 0xcfc44385d505ad 0x9ba046c00b021a)) (q (w 0x2c2be81e5058e 0x25e3d8808a811f 0x1b2a04ec04f0ead 0x1c0442587310026) (w 0x33c06d87b90c86 0xdc35186a70d56 0x17d43ad832306da 0x1dd42e581c70116))) (q (q (w 0xd442be80631186 0x2c01287670396 0x1b43b085550eee 0x1dc2009c09d0016) (w 0x4e009803780b6 0x27403381e11229 0x23c3ba85550eee 0x2c00980250ece)) (q (w 0x10fc14d85b480b7 0x1694282889301c6 0x17642f383fd1686 0x22c0ab809b0726) (w 0x274086833f0f7a 0x942aa87770afa 0x2c02d8761055a 0xa6c21f801a80c7))))) (q (q (q (q (w 0x179c1c9889307fa 0x17d450785d90bca 0x2c2aa87770afa 0x13c0d980590ea2) (w 0x943b385250026 0x30c03185550eee 0x2c02d8761055a 0x26b439880748037)) (q (w 0x1aac38280a3001e 0x192438887b90cd6 0x3e31f86450c8e 0x47445781c70f3d) (w 0x6c191850506ae 0x1e040aa89d5019a 0x1dd4031875b001e 0x19c2aa808f0eee))) (q (q (w 0x943b3809d0026 0x24a009c0370016 0x1b2a00dc00b0396 0xde27e823b0782) (w 0x16e005810d012d 0x1ed461285dd1471 0x1cd40aa87cb0ce6 0x1c1435686490f16)) (q (w 0x95411d83490a0e 0x1dd2031c06709fa 0x1d84436868b060a 0x18c3bb803d0a06) (w 0x1d9c2be805b0eb6 0x1494266800b004a 0x1db40278757004a 0x2132009c01b0026)))) (q (q (q (w 0xc7429184530b4a 0x29e438985cd0bca 0x2c00987710afa 0x2c19b8b0e8027) (w 0x18043e882e2804b 0x13e3cc8248807b 0x18e005810700f1 0x1d5a036c00b110d)) (q (w 0x20ea03ac00b0fce 0xec3aa8753087e 0x88400488a101e6 0x33401382930082) (w 0x22141ba886d066e 0x15f4461845910fe 0x9e00581cb0026 0xee004807d0409))) (q (q (w 0x8e2013c075004d 0x93c0fa886d0616 0x2c0398229044a 0x8940fb886c8083) (w 0x2401d807d0712 0x10600585ff0082 0x2c5c1c2805f0011 0x2da03cc00b0a8a)) (q (w 0x21f411c407d805a 0x106c2cf82c9011f 0x15f4009829f04de 0x229440b40938016) (w 0xe4436180eb095e 0x230c497828b0ba2 0x27d204bc00b097e 0x119c1a983ef02ae))))))) (q (q (q (q (q (q (w 0x21625f857d010a 0x1ee442e850511ad 0x1d4440086a30f32 0x78404b82c9010a) (w 0xd4429280790eea 0x230a03cc00b0eee 0x3fc19f82d70ba6 0x2bec38240858016)) (q (w 0x25e30d8b550b82 0x1b1c37e83770c49 0x269427480b700fa 0x13a404b409b86a2) (w 0x4c3b580850eb6 0x574059408583c2 0xa54050845500de 0x6a42ab8b4307fa))) (q (q (w 0x3043b380590ea2 0xb340e7857d0a92 0x2140e886c30592 0x1d843bb80930eea) (w 0x111420740598016 0x142437e818906ee 0x1cd404d83270d8e 0x29dc05b878b00fa)) (q (w 0x1be1a889a509d2 0x1c04106802d0131 0x1a9c35587990cd2 0x1d6c0e3806f0d46) (w 0x78404281b700b2 0x1e404987670eea 0x1dac3b0877706a2 0x155401380130a92)))) (q (q (q (w 0x205c3f840598016 0x21b4047406f8012 0x203c3e240798b3e 0x1f6005857d067e) (w 0x15543bb81e1012d 0x1d6c009876b09d2 0x1e203ec00b00fa 0x1f43ba829f0836)) (q (w 0x4c02c87610afa 0x1d5c3b6800b004e 0x9c00984ee804f 0x1664d786f2804f) (w 0x4203cc00b1161 0x1fc009876b09d2 0x1d8401380790eb6 0x5ac31f8724804f))) (q (q (w 0x16203ec11f13b2 0x1aac32187010906 0x1ec00440598d4e 0x4c3b5407b80e2) (w 0x23e00582d0810b 0xb4a049c00b05a9 0x2c16b40978016 0x26e00582d88133)) (q (w 0x3ca04ec00b0219 0x2c07d40a18016 0x29600581028147 0x43a056c00b0595) (w 0x2c16640b18016 0x2de00582b0816b 0xab205dc00b0665 0x2c15740cb8016))))) (q (q (q (q (w 0x346005833e819f 0x202a06ac00b0f9d 0x2c43040d78016 0x376005886281b7) (w 0x2192070c00b049d 0x2c43640e38016 0x3ae005887881cb 0x2212076c00b10f5)) (q (w 0x2c44a40f18016 0x3d600587e481e7 0x8c207bc00b1131 0x2c07740f98016) (w 0x2f600580bc81df 0x229207dc00b108d 0x2c45540fd8016 0x40e00584768203))) (q (q (w 0x22d2082c00b0435 0x2c2c4410b8016 0x43e00588ba821b 0x208a08bc00b09a9) (w 0x2c45e411b8016 0x4a600585e0824b 0x22fa095c00b02a1 0x2c315412d8016)) (q (w 0x4d60058236825f 0x231209dc00b0e25 0x2c40a414b8016 0x31e00580c6829b) (w 0x95a061c00b0185 0x2c00241518016 0x5560058202800b 0x1d020adc00b0555)))) (q (q (q (w 0x2c20d415d8016 0x59e005843082bf 0x3fa0b9c00b05f5 0x2c08340ff8016) (w 0x5e6005875e820f 0x1f120a2c00b0289 0x2c3f3417b8016 0x616005867a8307)) (q (w 0x1d620c4c00b0925 0x2c2d3418d8016 0x64600586e4831f 0xd620c9c00b0391) (w 0x2c0b641958016 0x65e00581c482db 0x1e720cdc00b0d19 0x2c1c4419f8016))) (q (q (w 0x4de00581368343 0xe520d2c00b0679 0x2c0a141a78016 0x6a600582008287) (w 0x15620d5c00b0aa9 0x2c1ef41ad8016 0x2e005855c835f 0x2dc05080c30471)) (q (w 0x1d94245802504ea 0xfa205bc77107ba 0xe844cb40c3897a 0x171419189c11282) (w 0xb8c16e8369022a 0x19ac3cc87110d52 0xa3c03282110cca 0x12f43b380c30ea2)))))) (q (q (q (q (q (w 0x7841a880b70ee2 0x9c04280010eda 0x1dda032c7570036 0x19403f40b78356) (w 0x13e0f0804e80cb 0x8e2013c0270ee1 0x4c0af81550b3e 0x5562be80250eea)) (q (w 0x39c0ed406580ca 0x38413a823881cf 0x386012876507ba 0x159427284ed1255) (w 0x1714154846f0512 0x48c42e83a50422 0x1e64388804f0cd6 0x18fc322879b0fd2))) (q (q (w 0x1d9c3c180670c82 0x1e43ad8c8d01c2 0x2d8c00981e10ed6 0x1fc0aa83510292) (w 0x9e03280270036 0x1d82032c0130191 0x5bc1874027804e 0x251c4cb80f480ff)) (q (w 0x1cec09b84bd0336 0x9c065810d02e6 0x13a45ae4025804a 0x31c3ad8345019a) (w 0x5cc39d81170016 0x1dc40138085021a 0xff42d28b4281c3 0x16d43a88091035a)))) (q (q (q (w 0x15f400d8281051e 0x152406880c10f56 0x1c044b2869c8123 0x1a9c35585910c86) (w 0x2694282886f11ca 0x27143ad40c186ae 0xd5c28280c10122 0x143ba80850036)) (q (w 0x10042994091804e 0x3d631f86d70df6 0x3843ab80910ee1 0x47406987828123) (w 0x1d3c2a68b890c92 0x1774088830d0c36 0x1d9c2f5836d0a0a 0x3c07c40d386ae))) (q (q (w 0xdb414480d300a2 0x17ac06081c70e6a 0x2443b3806706ae 0x9c00287750036) (w 0x21407087570ee2 0x15c1ee400f816e 0x1601380050eca 0x17f419185d91281)) (q (w 0x16dc2c7835716f6 0xa04147875108d2 0x1aac31f87b90afa 0x1e464687830c8e) (w 0x1404280250eae 0x156a028c01b0bf2 0x20b44a0809917da 0xda46048323036e))))) (q (q (q (q (w 0x32c009835700a2 0x191433587670afa 0x32343c186470d56 0x214012875700f2) (w 0x6c01385f9000a 0x62002c0b7001e 0x192007c0af08aa 0x20c3ab4005800a)) (q (w 0x3ba009c76b0eda 0x62c05c876700aa 0x208421a814f009a 0x1a8c31f87790022) (w 0x1d8408f850502d6 0x1dc4009876d0ed6 0x2c40c980928027 0x2405180c68033))) (q (q (w 0x5b40a18019124a 0x18c3ab80bd0037 0x17e400980cb0ed6 0x6a009c76d000a) (w 0x4c3b8401b8196 0x29440b8b6c8027 0x12fc04381650142 0x6dc0744025800a)) (q (w 0x3fc068812b0322 0x16bc36c40278e12 0x64c01d822901e2 0x4f409c86c3014a) (w 0x12fc0c18087004a 0x1a3c3848246804b 0x164c326885d01f2 0x174c04c403b83c2)))) (q (q (q (w 0x17c50680890fa6 0x16f401d8775162e 0x4443ff88d70b1e 0xd443b985f905ca) (w 0x3fc0c087710a0a 0x4540f3403b800a 0x1cd414487510612 0x1d3c356886f1002)) (q (w 0x3fc0c080d10076 0x1d5c01287610eae 0x10142a5403b890e 0xdfc391852f10de) (w 0x19e438487010d46 0x1a3c34a87990d8e 0x193442e860d065e 0x14140f085930b22))) (q (q (w 0x1efc0b0404d89d2 0x2240308b6d051e 0x2c5c1dd8751036a 0x16f402687750b0e) (w 0x4443ff88d70b1e 0xd443b9884b05ca 0x121c01284bf0ec2 0x143ad87710a0a)) (q (w 0x1dd42a186d4809b 0x1d44339858701ce 0x200439a878b064e 0x1ab434b870906da) (w 0x1d6c026874f0e8e 0x1d841a887730076 0x142438757004a 0x44411f80f8804b)))))))) (q (q (q (q (q (q (q (w 0x1d1c531886f06da 0x9c15086a50d1e 0x6041bc835102f6 0x33c0bb8238804f) (w 0x4ac0bd818f032e 0x3fc013877501a2 0x1d5c0c187610ee6 0xc8c0794027800a)) (q (w 0x13a429688af0dfa 0xd4428280270eb6 0x60c3b983790ec2 0x1542013c0050eae) (w 0x82422089e90e12 0x4444df88930e8e 0x1cd414480f90bba 0x14141a8886f06da))) (q (q (w 0x1c2424787fe8077 0xec35186a50f72 0x1d843b9818101a2 0x1b8a01dc0050a0a) (w 0x2d5430d86fd0b7e 0xde401d875b09d2 0x1d841a889a50ee6 0x943b38027000a)) (q (w 0x2982012c7710026 0x2a40a940278a16 0x1a8c31f853106e2 0xee1a8816b13b2) (w 0x109421380270c05 0x47c3ea803b0896 0x2694273850506a2 0x1dc4008876106a2)))) (q (q (q (w 0xd4403e40278ec2 0x153c0628596809b 0x2ec38487b9045e 0x27b411f86410c7e) (w 0x1cac1b8836d0232 0x1645c4869f0e42 0x139c02685011346 0x140c083510ee6)) (q (w 0x25ea008c7610022 0x9a026c5310fc2 0x2792008c7710022 0x1834408861f081a) (w 0x10ca013c4e9064e 0x1461a889c505d6 0x2044091837f1575 0x9e1978327004e))) (q (q (w 0x1fa432187010601 0x15635286a70d56 0x273c30e802715f9 0xc9c197805506e2) (w 0x1e643dc89ab00a2 0x13a44e2850101ea 0x2694008875b191a 0xd440128149017a)) (q (w 0x4c3b087730ee2 0x65c11c4011800a 0x28407e809b0632 0x752012c1a10012) (w 0x39405280db1236 0x5cc005819b018e 0x3740044027800a 0x253c0124051825e))))) (q (q (q (q (w 0x66c00581730286 0x17e4013400b8eae 0x17e43ab800b027e 0x50c0b680508017) (w 0xd5c28289c4804b 0x2c05e80250eb6 0x1400980110ee2 0x64c04d400b8eda)) (q (w 0x460a681510012 0x1b52009c02903a9 0xf62012c381114e 0x1dca013c7110d82) (w 0xee40044051800a 0x42406a80f70732 0x15626285b317aa 0x7ac1fb865d0c75))) (q (q (w 0x11243768aa104d2 0x12641d385e9038e 0x2a4c21f80550ece 0x13f424f84e309d6) (w 0x4cc1a8875b0a86 0x14409987870016 0x2c1a8807502ce 0x2c000876b0eae)) (q (w 0x52a02bc00b02c6 0x69c0728239019e 0x107c1e440598a36 0x167c14685730aea) (w 0x1f8c3f9825d03ee 0x112419180e5009a 0x21c3a880110ece 0xd4402c801500e6)))) (q (q (q (w 0x15c27e849f0eea 0x1d5c002800b00ea 0x5600580010ed6 0x2e7c21484250cfd) (w 0x27643d685310522 0x177c01d823f04ca 0x13f41058c0b06a2 0x560058015024e)) (q (w 0x67c39d810b01c9 0x1d5c3b587610352 0xee00a800b0002 0x4ec149827d0b71) (w 0x42026c16d05ea 0x5b40f981f901ca 0x2a4c21f804c8023 0x127c06480110242))) (q (q (w 0xf9424d404d8016 0x2040a8847d01ee 0x4ec149822700ee 0x194401581ec80af) (w 0xb437481470cc6 0x1d9c24c80f7074e 0x11d437d8057099a 0x13f42a1804d022a)) (q (w 0x59c3ad87730292 0x127c064801102da 0xae00287610016 0x11401f829d0165) (w 0x3dc53a81470ea2 0x10fc02b84cd0ece 0xbcc37d81b30a62 0x44015877502ea)))))) (q (q (q (q (q (w 0x324065816d02ce 0x5427e849f0ec2 0x46005803b0292 0x16c046858503a9) (w 0xc4200ac005159e 0x12742e8847b070e 0x1614009402b81aa 0x1402d808d093a)) (q (w 0xb600b800a8027 0x2a2c007827b06c9 0x1d4414a81730196 0x67c0728773008e) (w 0x2a4a01dc0050ece 0x24ec08a8159014e 0x127401d87750216 0x8400e8bd50ece))) (q (q (w 0x38c07281d50052 0x32c0b9819f02b6 0x1d5c06b802d0ec2 0x2c000801109fa) (w 0x209c3ad4021800a 0x204c1a886a30c7e 0x49c5b1816b02ce 0xb60a484fd05b6)) (q (w 0x400682e70d95 0xd2c61f400d973e 0x14c12e88af0fde 0xee27e832301ca) (w 0xf9402582530ea1 0x13243d8889107fa 0x8cc2fa85d90bca 0x8ec01d85f90b0a)))) (q (q (q (w 0x13ac44e404589fa 0xeb41f583a1006e 0x574545846b0f56 0x1140ea8029003a) (w 0x76002855f09fa 0xa2419780530fdd 0xc9c601403789fa 0x19ca022c8af1056)) (q (w 0x74023c3550696 0x8ec01d8099006e 0x32c27e81050eb6 0x19cc14188ec803b) (w 0x14c27183271256 0x13f402284fd09d6 0x8ec01b8047006e 0x13f400e809d0eb6))) (q (q (w 0x2a2c2c18310803b 0x664014808b1736 0x32c068809903aa 0xc1c1fe4029800a) (w 0x22c2e585cd0262 0x344014858502ae 0xee2ee8a468053 0x190c380884b0019)) (q (w 0x1a9c35586610f72 0xec33987350d46 0x11c01b84fd0692 0x3627e823b006e) (w 0x127c00e80290ee9 0x343ad809d0292 0x1334009401d8016 0x343ad809d003a))))) (q (q (q (q (w 0x2c0a4849f0ec2 0x440058021005a 0x2e00580010ed6 0x1dc2006c0e303a9) (w 0x4d415d400b8016 0x66c09d4011805e 0x4940bf81d48027 0x8625e805c803b)) (q (w 0x6141fe806b0011 0xdf40c1882d0342 0x39c3394029897a 0x7fc5c281f0805b) (w 0x12f401480e50526 0xde25e81fe8053 0x22402783a118f5 0x173407e86a300de))) (q (q (w 0xc8c2f7817d06d2 0x7c44168583026a 0x6740108775006e 0x1d4414784bd06fa) (w 0x1fc01640218186 0x6fc35186a50f32 0x97410983690376 0x7c4416813b0646)) (q (w 0xa3c0108767006e 0x30c0ce87510eb6 0x4c3b083510016 0x1d5c028800b0052) (w 0x3dc4aa40138eda 0x7ec2e4402188f2 0x12040a087eb021e 0x50c0d280fb0012)))) (q (q (q (w 0xa600280cb02da 0x3a016c1510e05 0x6c4149809f0086 0x1a84072841902a2) (w 0x2e4455384d70b1a 0x11e425a80350c12 0x2be201bc0050022 0x1dd43a880c5126a)) (q (w 0x15dc0f881770226 0x62441683b70ac2 0xee008876701a2 0x1fa43cc8a5d181d) (w 0x32340a786410c7e 0x47c01b876b0076 0xde00887670292 0x34441681f11599))) (q (q (w 0x3ec48b84b08077 0x7c40a289f5012e 0x12ec1be80bf105a 0xa5401740458076) (w 0x6c402280e5005f 0x118c5b1853f0076 0x11600582db0976 0x2d8c07d81d5011d)) (q (w 0x3440c6811b0b9e 0x3a023c00505b6 0x6c4021809f052a 0x1634072841902a2) (w 0x18245c88aa709ae 0x12d4002837d08f2 0x76c14484a4801f 0x1c243cc86ab004a))))))) (q (q (q (q (q (q (w 0x190431f86470fd2 0x1dac3ad80df029e 0x11c08f8045001e 0x2c0a48351006e) (w 0x1084147844c804b 0x13b41ed89d106d2 0x1b04355832309ca 0x19143238315130e)) (q (w 0x32343c1806706f2 0xde0a487670eb6 0x96009802500a1 0x13942768069004d) (w 0x2ae43ba863f0c8a 0xde408a8171029e 0x1dac076875b191a 0x5b400d80e501a2))) (q (q (w 0x443b387610052 0x46005814900a2 0xec0d8802f0275 0x6e25d84630a7e) (w 0x19c18a80cd0039 0x1dac09a876706f2 0xd4068818d0206 0xd5c01b401d800a)) (q (w 0x14400585250ed6 0x44028801d001e 0x9400581490036 0x152007c76d0026) (w 0x1ecc0bc8a5f08c6 0x41c2618183093a 0x1d5c0058011800a 0x1dac000800e8027)))) (q (q (q (w 0x96413f40138026 0x16e400180770362 0x118c0168b7f1556 0x4ec08287670526) (w 0x5b43b080c90072 0x5c007401b800a 0x15a00bc16d0ec2 0x7609d802d03ea)) (q (w 0x1a8c31f87cb003d 0xd5c33a834904aa 0x743b3850f0242 0x4ec082825d0eb6) (w 0x5c24f800b0192 0x1d82009c00f0026 0x6541ab8ae70156 0x32425384c30ea2))) (q (q (w 0x3c3ab849f0016 0x1ec25940178026 0xc0d88295012a 0x14fc09d810101ee) (w 0xe2318629005a 0xc00584c10029 0x1b3431f85130982 0x13bc09081490016)) (q (w 0x1400680928007 0x4c001800e8017 0x7a43b64003802e 0x119c02a400d8006) (w 0x21c2628169036a 0x1dc43ad84ff0066 0x35c008813302ce 0x127c3ab87610306))))) (q (q (q (q (w 0xc2438051001a 0xff40948006801f 0x16042d08a550c0e 0x1ddc2af854705d2) (w 0x3240018005000f 0x1c3b6400f801e 0x2cba003c0050006 0xefc18983430d46)) (q (w 0x72008c34f09fe 0x1d6c00887710036 0x127c0648149020a 0x2e421a80ee8027) (w 0x4418983430c7e 0x3a008c12709fe 0x4e00387610026 0xe417080110ee1))) (q (q (w 0x127c00080130ece 0x140078761000e 0x1f7c16084a0800f 0x242f18904801f) (w 0x32c1b180228013 0x87c06d401382da 0xbbc01f8843032e 0x6400481f905e6)) (q (w 0xa2004c16d0196 0x1ddc009876d01ca 0x1dac0008003000e 0x151c00387770012) (w 0x1e00280030abe 0x1ddc00380d90ee9 0xaa004c0030eda 0x4e3ab8107098a)))) (q (q (q (w 0xc4c351872d0ef1 0x286a00ac0030eee 0x1cc10b821d103e 0x4c2cd80590082) (w 0x127c00387750eee 0xc3ab80750012 0x4e004849f0192 0xc4c31f80311041)) (q (w 0x121c008c4ff0022 0x13bc3b080090026 0x9c42a040098012 0x1dc43bb80070eea) (w 0x1dd2004c0030012 0x1c0048777035e 0xc3bb40078006 0x2624f800c8007))) (q (q (w 0x68c3bc81871641 0x1e6432d87010d46 0x23ac09984ff0d2a 0x7843b6875b069e) (w 0x2600380090ee2 0x1d9c3ba81070055 0x41400487570f92 0x5e2004c76b0ec2)) (q (w 0x5cc0058767098a 0x1dac00480cb020e 0x1b3a004c757000e 0x2429281070ec6) (w 0x175400540098006 0x274036873316c6 0x1d5a005c0070982 0x2f2004c76b0012)))))) (q (q (q (q (w 0x240088007000a 0xa009c7710ec2 0x4e0098017825a 0x266a00cc0bf0ed9) (w 0x763ef801b8dea 0x1c431f896b0b59 0x74066815118ca 0x643b081b1069e)) (q (w 0x240a484df0016 0x1c00984c10006 0x130404e800e8017 0x661c3801a801f) (w 0x1bd4303829b0829 0xd8442180ad016a 0x1e8c02489291336 0x740a880710032))) (q (q (w 0x52426f800f0362 0xc00580cb0012 0x263b587670026 0x1dc43b080150019) (w 0x5cc075819e8017 0x2e001800b0eae 0x1c05e80110ec1 0x4b40058771000a)) (q (w 0x1b3a002c76b0006 0x1dac3ab81070986 0xf2005c0050006 0x2b5430785cb068a) (w 0x145c010400f8b36 0x460a4876d096a 0x18fc2798799001d 0x19c3ba81530ade)))) (q (w 0x1d84003868b024e 0x2c004876b0022 0xe00b80050006 0x180010019) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h56 h58 h59 h62 h64 h79 h110 h116 h120 h122 h123 h124 h128 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3978 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u126 := (R (R (R Z4165 u60 60) u62 62) u124 124)
  have good : Claims4 f s2745293 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z982,(R u37 Z1906 37),(R Z3235 u64 64)⟩,⟨Z183,Z1182,(R u121 Z2106 121),Z3563⟩,⟨Z498,(R (R Z1442 u96 96) u124 124),Z2390,Z3762⟩,⟨Z671,Z1732,(R u120 Z2792 120),Z671⟩⟩,⟨⟨(R u65 Z67 65),(R Z1037 u116 116),(R u37 Z1959 37),Z3327⟩,⟨Z336,Z1235,(R (R Z2191 u44 44) u59 59),Z3613⟩,⟨(R u15 Z519 15),Z1496,(R Z2432 u79 79),Z3816⟩,⟨(R (R u15 Z746 15) u16 16),Z1765,(R u120 Z2840 120),(R (R u15 Z746 15) u16 16)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1080 21),Z2016,Z3433⟩,⟨(R u65 Z437 65),(R (R Z1312 u28 28) u58 58),Z2260,Z3656⟩,⟨Z554,(R u126 Z1546 126),Z2488,Z3875⟩,⟨Z901,Z1808,(R u57 Z2925 57),Z901⟩⟩,⟨⟨Z158,(R u21 Z1131 21),(R u120 Z2053 120),Z3501⟩,⟨Z473,(R (R Z1365 u28 28) u59 59),Z2330,Z3715⟩,⟨Z613,Z1592,Z2613,(R (R Z4062 u60 60) u124 124)⟩,⟨Z945,Z1845,(R (R Z3129 u53 53) u62 62),Z945⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z990,(R u37 Z1911 37),(R (R Z3258 u123 123) u128 128)⟩,⟨Z262,(R u32 Z1193 32),Z2135,Z3569⟩,⟨Z502,(R u21 Z1449 21),(R u15 Z2395 15),Z3776⟩,⟨Z688,Z1750,(R u126 Z2796 126),Z688⟩⟩,⟨⟨(R u65 Z71 65),(R Z1041 u116 116),(R u37 Z1969 37),Z3335⟩,⟨Z372,(R u57 Z1248 57),(R Z2196 u59 59),Z3617⟩,⟨(R u15 Z524 15),Z1506,(R (R Z2456 u44 44) u64 64),Z3823⟩,⟨Z814,Z1774,Z2850,Z814⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1086 21),Z2029,Z3439⟩,⟨(R u65 Z450 65),Z1325,(R Z2270 u124 124),Z3663⟩,⟨Z565,(R u32 (R u15 Z1556 15) 32),Z2541,Z3883⟩,⟨Z923,(R Z1813 u97 97),(R (R (R u57 Z2929 57) u58 58) u59 59),Z923⟩⟩,⟨⟨Z162,(R u21 Z1142 21),(R u120 Z2057 120),Z3510⟩,⟨Z477,Z1375,Z2342,Z3721⟩,⟨Z617,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R Z2619 u52 52) u59 59),Z4115⟩,⟨Z955,Z1866,(R u121 Z3143 121),Z955⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1014 u28 28) u52 52),(R u101 Z1932 101),(R Z3263 u123 123)⟩,⟨Z288,(R Z1205 u56 56),(R Z2142 u58 58),Z3575⟩,⟨Z506,(R u85 Z1475 85),Z2409,Z3784⟩,⟨Z698,Z1754,Z2823,Z698⟩⟩,⟨⟨(R u1 Z91 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1974 37),Z3351⟩,⟨Z403,(R u121 Z1271 121),(R Z2221 u123 123),Z3632⟩,⟨(R u15 Z530 15),Z1517,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3833⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1788 u33 33),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R (R Z824 u79 79) u96 96)⟩⟩,⟨⟨Z146,(R u85 Z1107 85),(R u120 Z2043 120),Z3451⟩,⟨Z462,(R Z1336 u122 122),(R u37 Z2278 37),Z3670⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1560 32),(R (R Z2567 u52 52) u58 58),(R (R Z3915 u60 60) u124 124)⟩,⟨Z929,Z1819,(R u121 Z2942 121),Z929⟩⟩,⟨⟨Z174,(R u85 Z1156 85),(R u57 Z2074 57),Z3519⟩,⟨Z486,(R Z1390 u123 123),(R Z2354 u62 62),Z3742⟩,⟨(R u15 Z622 15),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2644 u116 116) u123 123),(R (R Z4138 u60 60) u124 124)⟩,⟨(R Z962 u17 17),(R Z1870 u116 116),(R (R u126 (R Z3206 u122 122) 126) u128 128),(R Z962 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1020,(R u101 Z1938 101),Z3321⟩,⟨(R u15 Z308 15),(R u120 Z1221 120),(R Z2167 u122 122),Z3591⟩,⟨Z515,(R u85 Z1487 85),Z2416,Z3791⟩,⟨(R Z719 u110 110),Z1758,(R (R Z2830 u53 53) u56 56),(R Z719 u110 110)⟩⟩,⟨⟨(R u1 Z102 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1996 101),Z3388⟩,⟨(R u1 Z411 1),Z1305,Z2253,Z3651⟩,⟨Z542,(R u126 Z1536 126),(R (R Z2484 u110 110) u128 128),Z3861⟩,⟨Z894,Z1798,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z894⟩⟩,⟨⟨Z152,(R u85 Z1112 85),(R u120 Z2049 120),Z3463⟩,⟨Z469,(R Z1340 u122 122),(R u101 Z2313 101),Z3708⟩,⟨Z598,Z1566,(R (R Z2591 u116 116) u122 122),Z3945⟩,⟨Z936,(R (R Z1839 u44 44) u52 52),Z3105,Z936⟩⟩,⟨⟨Z178,(R u85 Z1168 85),(R u121 Z2093 121),Z3525⟩,⟨Z492,Z1422,(R u15 Z2386 15),Z3756⟩,⟨Z654,Z1726,(R (R (R Z2775 u53 53) u56 56) u62 62),Z654⟩,⟨Z970,(R u101 Z1889 101),Z3211,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z983 u81 81),(R u37 Z1907 37),(R (R Z3236 u59 59) u64 64)⟩,⟨Z184,(R u32 Z1187 32),(R u121 Z2109 121),Z3564⟩,⟨Z499,(R (R Z1443 u96 96) u124 124),(R u15 Z2391 15),Z3763⟩,⟨Z677,(R Z1734 u33 33),(R u126 (R u120 Z2793 120) 126),Z677⟩⟩,⟨⟨(R u65 Z68 65),(R Z1038 u116 116),(R u37 Z1960 37),Z3328⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 Z1239 57),(R (R Z2193 u44 44) u59 59),Z3614⟩,⟨Z520,Z1500,(R Z2434 u79 79),Z3817⟩,⟨(R (R u15 Z747 15) u16 16),Z1770,(R u120 Z2841 120),(R (R u15 Z747 15) u16 16)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1081 21),Z2020,Z3434⟩,⟨(R u65 Z441 65),(R Z1313 u58 58),Z2262,Z3658⟩,⟨Z558,(R Z1547 u96 96),(R u57 Z2490 57),Z3880⟩,⟨Z903,Z1809,(R u57 Z2926 57),Z903⟩⟩,⟨⟨Z159,(R u21 Z1132 21),(R u120 Z2054 120),Z3505⟩,⟨Z474,(R (R Z1366 u28 28) u59 59),Z2333,Z3716⟩,⟨Z614,Z1597,(R (R Z2615 u52 52) u59 59),Z4103⟩,⟨Z946,Z1855,(R u126 (R u121 Z3132 121) 126),Z946⟩⟩⟩,⟨⟨⟨Z35,(R Z1010 u28 28),(R u37 Z1913 37),(R (R Z3259 u123 123) u128 128)⟩,⟨(R Z270 u5 5),Z1194,(R (R Z2138 u44 44) u58 58),Z3570⟩,⟨Z503,(R u21 Z1452 21),Z2399,Z3780⟩,⟨Z690,Z1751,(R u126 Z2797 126),Z690⟩⟩,⟨⟨Z88,(R u21 Z1044 21),(R u37 Z1970 37),Z3337⟩,⟨Z400,(R u57 Z1251 57),(R Z2217 u123 123),Z3618⟩,⟨(R u15 Z525 15),(R u32 Z1511 32),(R (R Z2457 u16 16) u44 44),Z3824⟩,⟨Z816,Z1775,(R Z2858 u117 117),Z816⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1103 85),(R Z2034 u56 56),Z3445⟩,⟨Z455,Z1326,(R Z2272 u124 124),Z3665⟩,⟨(R (R Z586 u16 16) u28 28),(R u32 Z1557 32),(R (R Z2562 u52 52) u58 58),Z3884⟩,⟨Z924,(R Z1814 u97 97),(R u121 Z2939 121),Z924⟩⟩,⟨⟨Z163,(R u21 Z1143 21),Z2064,Z3512⟩,⟨Z478,Z1379,Z2344,Z3722⟩,⟨Z618,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2639,(R (R Z4121 u60 60) u124 124)⟩,⟨Z956,(R Z1867 u116 116),(R u121 Z3144 121),Z956⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1015 u28 28) u52 52),(R u101 Z1934 101),Z3317⟩,⟨Z291,(R u120 Z1215 120),(R (R Z2143 u44 44) u58 58),Z3577⟩,⟨Z507,(R u85 Z1478 85),Z2411,Z3786⟩,⟨Z700,Z1755,Z2824,Z700⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1060 85),(R u101 Z1985 101),Z3375⟩,⟨Z404,(R u121 Z1274 121),(R Z2222 u123 123),Z3635⟩,⟨(R u15 Z531 15),(R Z1525 u62 62),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3835⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1791 u33 33),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R (R Z826 u79 79) u96 96)⟩⟩,⟨⟨Z149,(R u85 Z1108 85),(R u120 Z2045 120),Z3454⟩,⟨Z463,(R Z1337 u122 122),(R u37 Z2285 37),Z3672⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 (R u15 Z1561 15) 32),Z2586,Z3918⟩,⟨(R Z930 u81 81),Z1822,(R u121 Z2943 121),(R Z930 u81 81)⟩⟩,⟨⟨Z175,(R u85 Z1157 85),(R u57 Z2076 57),Z3521⟩,⟨Z488,(R Z1391 u123 123),Z2382,Z3746⟩,⟨(R Z643 u5 5),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2645 u116 116) u123 123),(R (R Z4145 u60 60) u124 124)⟩,⟨Z967,(R u37 Z1873 37),(R (R u126 (R (R Z3207 u110 110) u122 122) 126) u128 128),Z967⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1026,(R u101 Z1941 101),Z3322⟩,⟨(R u15 Z309 15),(R u120 Z1224 120),(R (R Z2168 u110 110) u122 122),Z3598⟩,⟨Z516,(R u85 Z1488 85),Z2420,Z3792⟩,⟨(R Z720 u110 110),(R Z1760 u97 97),(R u120 Z2837 120),(R Z720 u110 110)⟩⟩,⟨⟨(R u1 Z103 1),Z1076,(R u101 Z1998 101),Z3390⟩,⟨(R u1 Z417 1),(R Z1309 u28 28),Z2254,Z3652⟩,⟨Z546,Z1543,(R (R Z2485 u110 110) u128 128),Z3866⟩,⟨Z896,Z1799,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z896⟩⟩,⟨⟨Z155,Z1128,Z2050,Z3465⟩,⟨Z470,Z1341,(R u101 Z2317 101),Z3710⟩,⟨Z610,Z1571,(R Z2592 u122 122),(R (R Z3958 u60 60) u124 124)⟩,⟨Z941,(R (R Z1842 u44 44) u52 52),(R u57 Z3117 57),Z941⟩⟩,⟨⟨Z180,(R u85 Z1169 85),(R u121 Z2096 121),Z3545⟩,⟨Z495,Z1423,Z2387,Z3758⟩,⟨(R (R Z665 u69 69) u79 79),Z1727,(R (R (R Z2777 u53 53) u56 56) u62 62),(R (R Z665 u69 69) u79 79)⟩,⟨Z971,(R u101 Z1891 101),(R (R Z3232 u59 59) u64 64),Z971⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z988 u81 81),(R u37 Z1908 37),(R Z3237 u59 59)⟩,⟨Z185,Z1188,(R Z2112 u97 97),Z3566⟩,⟨Z500,(R (R Z1445 u96 96) u124 124),(R u15 Z2392 15),Z3764⟩,⟨Z678,(R Z1735 u33 33),(R u126 (R u120 Z2794 120) 126),Z678⟩⟩,⟨⟨(R u65 Z69 65),(R Z1039 u116 116),(R u37 Z1961 37),Z3331⟩,⟨Z353,(R u57 Z1242 57),(R (R Z2194 u44 44) u59 59),Z3615⟩,⟨Z521,(R u32 Z1501 32),Z2435,Z3820⟩,⟨(R (R u15 Z748 15) u16 16),Z1771,(R u120 Z2842 120),(R (R u15 Z748 15) u16 16)⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1083 21),Z2022,Z3436⟩,⟨(R u65 Z443 65),(R (R Z1314 u28 28) u58 58),Z2264,Z3660⟩,⟨(R Z559 u79 79),Z1553,(R u121 Z2516 121),Z3881⟩,⟨Z920,Z1810,(R u57 Z2927 57),Z920⟩⟩,⟨⟨Z160,(R u21 Z1133 21),Z2055,Z3508⟩,⟨Z475,(R Z1367 u59 59),Z2336,Z3718⟩,⟨Z615,(R (R Z1600 u79 79) u96 96),(R (R Z2616 u52 52) u59 59),Z4105⟩,⟨Z953,Z1859,(R u126 (R u121 Z3137 121) 126),Z953⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1011 u28 28) u52 52),(R u37 Z1915 37),(R (R Z3260 u123 123) u128 128)⟩,⟨Z284,(R u32 Z1196 32),(R (R Z2140 u44 44) u58 58),Z3572⟩,⟨Z504,(R u21 Z1455 21),(R u15 Z2400 15),Z3782⟩,⟨(R Z694 u16 16),Z1752,(R u126 Z2799 126),(R Z694 u16 16)⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1046 21),(R u37 Z1971 37),Z3339⟩,⟨Z401,(R u121 Z1265 121),(R Z2219 u123 123),Z3619⟩,⟨Z528,(R u32 Z1512 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3825⟩,⟨Z818,Z1782,(R u120 Z2888 120),Z818⟩⟩,⟨⟨Z139,(R u85 Z1104 85),(R Z2035 u56 56),Z3446⟩,⟨Z459,Z1328,(R Z2274 u124 124),Z3666⟩,⟨(R (R Z587 u16 16) u44 44),(R u32 Z1558 32),(R (R Z2563 u52 52) u58 58),Z3885⟩,⟨Z925,(R Z1817 u97 97),(R u121 Z2940 121),Z925⟩⟩,⟨⟨Z164,(R u21 Z1144 21),(R u57 Z2067 57),Z3515⟩,⟨Z479,Z1384,Z2347,Z3724⟩,⟨(R u15 Z619 15),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R Z2641 u116 116) u123 123),(R (R Z4130 u60 60) u124 124)⟩,⟨(R Z957 u17 17),(R Z1868 u116 116),(R u121 Z3150 121),(R Z957 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1017,(R u101 Z1935 101),Z3318⟩,⟨(R Z298 u69 69),(R u120 Z1218 120),(R (R Z2164 u110 110) u122 122),Z3578⟩,⟨Z512,(R u85 Z1481 85),Z2413,Z3787⟩,⟨Z709,Z1756,Z2826,Z709⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1062 85),(R u101 Z1986 101),Z3384⟩,⟨Z405,(R u121 Z1277 121),Z2250,Z3637⟩,⟨Z532,Z1532,Z2470,Z3841⟩,⟨(R (R Z827 u79 79) u96 96),Z1796,(R u120 (R Z2908 u116 116) 120),(R (R Z827 u79 79) u96 96)⟩⟩,⟨⟨Z150,(R u85 Z1109 85),(R u120 Z2047 120),Z3458⟩,⟨Z465,(R Z1338 u122 122),(R u37 Z2287 37),Z3689⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1562 32),(R (R Z2588 u116 116) u122 122),Z3929⟩,⟨(R Z932 u81 81),Z1825,(R u121 Z2944 121),(R Z932 u81 81)⟩⟩,⟨⟨Z176,(R u85 Z1159 85),(R u57 Z2080 57),Z3522⟩,⟨Z489,(R Z1392 u123 123),Z2383,Z3747⟩,⟨Z650,Z1712,(R Z2646 u123 123),(R (R Z4151 u60 60) u124 124)⟩,⟨Z968,(R u37 Z1879 37),(R u126 (R (R Z3209 u110 110) u122 122) 126),Z968⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1027,(R Z1957 u110 110),Z3323⟩,⟨(R Z323 u5 5),(R u120 Z1227 120),(R (R Z2169 u110 110) u122 122),Z3602⟩,⟨(R u15 Z517 15),(R u85 Z1490 85),Z2425,Z3810⟩,⟨(R Z722 u110 110),(R Z1761 u97 97),(R u120 Z2838 120),(R Z722 u110 110)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1077 21),(R u101 Z2000 101),Z3417⟩,⟨(R u1 Z421 1),(R (R Z1310 u28 28) u58 58),Z2256,Z3653⟩,⟨Z547,(R u126 Z1544 126),(R Z2486 u128 128),Z3868⟩,⟨Z898,Z1800,(R u57 Z2923 57),Z898⟩⟩,⟨⟨Z156,Z1129,(R u120 Z2051 120),Z3467⟩,⟨Z471,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),Z3712⟩,⟨Z611,(R u15 Z1572 15),(R (R Z2593 u116 116) u122 122),(R (R Z4031 u60 60) u124 124)⟩,⟨Z943,(R (R Z1843 u44 44) u52 52),(R u57 Z3118 57),Z943⟩⟩,⟨⟨Z181,(R u85 Z1170 85),(R u121 Z2100 121),Z3546⟩,⟨Z496,Z1428,Z2388,Z3759⟩,⟨(R (R Z668 u69 69) u79 79),Z1728,(R u126 (R u120 Z2790 120) 126),(R (R Z668 u69 69) u79 79)⟩,⟨Z972,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3233 u59 59) u64 64),Z972⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z989,(R u37 Z1910 37),Z3257⟩,⟨Z187,(R u32 Z1190 32),Z2117,Z3568⟩,⟨Z501,(R (R Z1446 u96 96) u124 124),Z2394,Z3775⟩,⟨Z681,Z1749,(R u120 Z2795 120),Z681⟩⟩,⟨⟨(R u65 Z70 65),(R Z1040 u116 116),(R u37 Z1962 37),Z3333⟩,⟨Z359,(R u57 Z1245 57),(R (R Z2195 u44 44) u59 59),Z3616⟩,⟨Z522,(R u32 Z1503 32),Z2437,Z3821⟩,⟨(R (R u15 Z749 15) u16 16),Z1773,Z2849,(R (R u15 Z749 15) u16 16)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1085 21),Z2026,Z3437⟩,⟨(R u65 Z447 65),Z1319,Z2267,Z3661⟩,⟨(R Z560 u79 79),(R u32 Z1554 32),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3882⟩,⟨Z922,Z1811,(R u57 Z2928 57),Z922⟩⟩,⟨⟨Z161,(R u21 Z1140 21),(R u120 Z2056 120),Z3509⟩,⟨Z476,Z1372,Z2340,Z3719⟩,⟨Z616,(R (R Z1603 u79 79) u96 96),(R (R Z2618 u52 52) u59 59),(R (R Z4111 u60 60) u124 124)⟩,⟨Z954,(R Z1865 u116 116),(R u126 (R u121 Z3138 121) 126),Z954⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1013 u28 28) u52 52),Z1931,(R (R Z3262 u123 123) u128 128)⟩,⟨Z287,(R u32 Z1199 32),(R (R Z2141 u44 44) u58 58),Z3574⟩,⟨Z505,Z1470,(R u15 Z2401 15),Z3783⟩,⟨(R Z697 u16 16),Z1753,Z2806,(R Z697 u16 16)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1050 21),(R u37 Z1972 37),Z3341⟩,⟨Z402,(R u121 Z1268 121),(R Z2220 u123 123),Z3620⟩,⟨(R u15 Z529 15),(R u32 Z1514 32),(R (R Z2459 u16 16) u64 64),Z3830⟩,⟨Z821,Z1785,(R u120 Z2895 120),Z821⟩⟩,⟨⟨Z141,(R u85 Z1106 85),Z2042,Z3449⟩,⟨Z460,Z1331,Z2276,Z3668⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u32 (R u15 Z1559 15) 32),(R (R Z2565 u52 52) u58 58),Z3886⟩,⟨Z927,Z1818,(R u121 Z2941 121),Z927⟩⟩,⟨⟨Z172,(R u21 Z1145 21),(R u57 Z2070 57),Z3517⟩,⟨Z484,(R Z1389 u123 123),(R Z2353 u62 62),Z3733⟩,⟨(R u15 Z621 15),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z2642 u116 116) u123 123),Z4132⟩,⟨(R Z959 u17 17),(R Z1869 u116 116),(R (R u126 (R (R Z3205 u110 110) u122 122) 126) u128 128),(R Z959 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1018,(R u101 Z1937 101),Z3319⟩,⟨(R u15 Z305 15),Z1220,(R (R Z2166 u110 110) u122 122),Z3579⟩,⟨(R u15 Z513 15),(R u85 Z1482 85),Z2414,Z3789⟩,⟨Z711,Z1757,(R (R Z2829 u53 53) u56 56),Z711⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1066 85),(R u101 Z1995 101),Z3385⟩,⟨(R u1 Z408 1),Z1288,Z2251,Z3641⟩,⟨Z541,(R u126 Z1533 126),(R (R Z2482 u110 110) u128 128),Z3854⟩,⟨Z883,Z1797,(R (R u120 Z2909 120) u128 128),Z883⟩⟩,⟨⟨Z151,(R u85 Z1111 85),Z2048,Z3460⟩,⟨Z466,(R Z1339 u122 122),Z2299,Z3707⟩,⟨Z596,(R u32 (R u15 Z1563 15) 32),(R (R Z2589 u116 116) u122 122),(R (R Z3937 u60 60) u124 124)⟩,⟨(R Z934 u81 81),Z1831,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z934 u81 81)⟩⟩,⟨⟨Z177,(R u85 Z1166 85),(R u57 Z2083 57),Z3524⟩,⟨Z491,(R Z1393 u123 123),Z2385,Z3749⟩,⟨Z651,Z1723,Z2753,(R (R Z4166 u60 60) u124 124)⟩,⟨Z969,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u126 (R (R Z3210 u110 110) u122 122) 126) u128 128),Z969⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1036,Z1958,Z3325⟩,⟨Z332,(R Z1229 u96 96),Z2170,Z3603⟩,⟨(R u15 Z518 15),(R u85 Z1493 85),(R Z2430 u79 79),Z3813⟩,⟨(R Z723 u110 110),(R Z1763 u97 97),(R u120 Z2839 120),(R Z723 u110 110)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1078 21),Z2011,Z3432⟩,⟨(R u65 Z434 65),(R (R Z1311 u28 28) u58 58),Z2258,Z3654⟩,⟨Z548,(R u126 Z1545 126),(R (R Z2487 u110 110) u128 128),Z3870⟩,⟨Z899,Z1801,(R u57 Z2924 57),Z899⟩⟩,⟨⟨Z157,(R u21 Z1130 21),Z2052,Z3500⟩,⟨Z472,(R (R Z1364 u28 28) u59 59),(R Z2325 u110 110),Z3713⟩,⟨Z612,(R u15 Z1573 15),Z2594,(R (R Z4047 u60 60) u124 124)⟩,⟨Z944,(R (R Z1844 u44 44) u52 52),(R u57 Z3124 57),Z944⟩⟩,⟨⟨Z182,(R u85 Z1171 85),(R u121 Z2102 121),Z3551⟩,⟨Z497,Z1434,(R u15 Z2389 15),Z3760⟩,⟨(R (R Z670 u69 69) u79 79),Z1729,(R u120 Z2791 120),(R (R Z670 u69 69) u79 79)⟩,⟨Z980,Z1905,(R (R Z3234 u59 59) u64 64),Z980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
